#!/usr/bin/env python3
from __future__ import annotations
"""=============================================================================
SMART ERROR DETECTION SYSTEM (SEDS) 2.0 - ALL-IN-ONE STANDALONE EDITION
Tagline: Detect. Fix. Run. Automatically.

This single file contains the complete SEDS application:
1. Error Detection Engine (Python AST, Tokenize, Traceback Parser)
   - Detects all 12 core errors: SyntaxError, NameError, TypeError, IndexError,
     ZeroDivisionError, IndentationError, TabError, KeyError, ValueError,
     AttributeError, ImportError, ModuleNotFoundError.
   - Detects missing brackets (), [], {}, unclosed quotes, missing colons,
     undefined variables, argument mismatches, and logical warnings.
2. 7-Point AI Error Explainer (What, Where, Why, Cause, Affected, How to Fix, Corrected Code)
   - Full offline heuristic explanation engine + optional OpenAI & Gemini integration.
3. Intelligent Auto-Fixer with AST syntax validation, Diff generator, and Undo stack.
4. Isolated Code Runner with scrubbed environment (no secret leakage) and watchdog timeout.
5. Multi-File Project Scanner (read-only AST scanner with pass/fail reports).
6. SQLite Database persistence for sessions, error history, and analytics.
7. Embedded Modern VS Code Dark Web UI (HTML, CSS, JS) served via built-in Flask server.
8. Optional Native Tkinter GUI Mode (run with --tkinter).

Usage:
    python SEDS.py             # Launches modern VS Code Dark Web IDE at http://127.0.0.1:5000
    python SEDS.py --tkinter   # Launches native Tkinter desktop interface
    python SEDS.py --no-browser# Starts web server without auto-opening browser
============================================================================="""

from __future__ import annotations

import ast
import builtins
import difflib
import io
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import base64
try:
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    import numpy as np
    import pandas as pd
    HAS_ANALYTICS_LIBS = True
except ImportError:
    matplotlib = None
    plt = None
    np = None
    pd = None
    HAS_ANALYTICS_LIBS = False
import tempfile
import time
import token
import tokenize
import webbrowser
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

from flask import Flask, Response, jsonify, request
from flask_cors import CORS

# Try to load .env if python-dotenv is installed
try:
    from dotenv import load_dotenv
    load_dotenv()
except ImportError:
    pass

# =============================================================================
# 1. ERROR DETECTION ENGINE (AST, TOKENIZE & TRACEBACK)
# =============================================================================

@dataclass
class DetectedError:
    error_type: str
    message: str
    line: int
    column: int = 1
    end_line: Optional[int] = None
    end_column: Optional[int] = None
    source_snippet: str = ""
    category: str = "syntax"  # 'token', 'syntax', 'ast_static', 'runtime', 'logical'
    severity: str = "error"   # 'error', 'warning', 'info'
    details: Optional[Dict[str, Any]] = None

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


class TokenAnalyzer:
    """Performs token-level inspection for unclosed brackets, quotes, and tabs."""

    BRACKET_PAIRS = {"(": ")", "[": "]", "{": "}"}
    REVERSE_BRACKET_PAIRS = {")": "(", "]": "[", "}": "{"}

    @classmethod
    def analyze(cls, code: str) -> List[DetectedError]:
        errors: List[DetectedError] = []
        lines = code.splitlines()

        # Check for mixed tabs and spaces first
        for idx, line in enumerate(lines, start=1):
            leading = line[: len(line) - len(line.lstrip())]
            if "\t" in leading and " " in leading:
                errors.append(
                    DetectedError(
                        error_type="TabError",
                        message="Inconsistent indentation: line mixes tabs and spaces.",
                        line=idx,
                        column=1,
                        source_snippet=line,
                        category="token",
                        severity="error",
                        details={"issue": "mixed_tabs_spaces"},
                    )
                )

        bracket_stack: List[Tuple[str, int, int]] = []  # (char, line, col)
        stream = io.StringIO(code)

        try:
            for tok in tokenize.generate_tokens(stream.readline):
                tok_type = tok.type
                tok_str = tok.string
                srow, scol = tok.start

                if tok_type == token.OP:
                    if tok_str in cls.BRACKET_PAIRS:
                        bracket_stack.append((tok_str, srow, scol + 1))
                    elif tok_str in cls.REVERSE_BRACKET_PAIRS:
                        expected_open = cls.REVERSE_BRACKET_PAIRS[tok_str]
                        if not bracket_stack:
                            line_content = lines[srow - 1] if srow <= len(lines) else ""
                            errors.append(
                                DetectedError(
                                    error_type="SyntaxError",
                                    message=f"Unmatched closing bracket '{tok_str}' with no matching opening '{expected_open}'.",
                                    line=srow,
                                    column=scol + 1,
                                    source_snippet=line_content,
                                    category="token",
                                    severity="error",
                                    details={"issue": "unmatched_closing", "bracket": tok_str},
                                )
                            )
                        else:
                            last_open, last_row, _ = bracket_stack.pop()
                            if last_open != expected_open:
                                line_content = lines[srow - 1] if srow <= len(lines) else ""
                                errors.append(
                                    DetectedError(
                                        error_type="SyntaxError",
                                        message=f"Mismatched bracket: expected '{cls.BRACKET_PAIRS[last_open]}' to close '{last_open}' from line {last_row}, but found '{tok_str}'.",
                                        line=srow,
                                        column=scol + 1,
                                        source_snippet=line_content,
                                        category="token",
                                        severity="error",
                                        details={
                                            "issue": "mismatched_brackets",
                                            "opened": last_open,
                                            "opened_line": last_row,
                                            "closed": tok_str,
                                        },
                                    )
                                )

            # If unclosed brackets remain in stack
            for unclosed, urow, ucol in bracket_stack:
                closing = cls.BRACKET_PAIRS[unclosed]
                bracket_name = {
                    "(": "parenthesis ')'",
                    "[": "square bracket ']'",
                    "{": "curly brace '}'",
                }.get(unclosed, f"'{closing}'")
                line_content = lines[urow - 1] if urow <= len(lines) else ""
                errors.append(
                    DetectedError(
                        error_type="SyntaxError",
                        message=f"Missing closing {bracket_name} opened at line {urow}, column {ucol}.",
                        line=urow,
                        column=ucol,
                        source_snippet=line_content,
                        category="token",
                        severity="error",
                        details={
                            "issue": "unclosed_bracket",
                            "bracket": unclosed,
                            "expected": closing,
                            "open_line": urow,
                            "open_col": ucol,
                        },
                    )
                )

        except tokenize.TokenError as exc:
            msg, (erow, ecol) = exc.args
            line_content = lines[erow - 1] if 1 <= erow <= len(lines) else ""
            if bracket_stack and "multi-line statement" in msg:
                for unclosed, urow, ucol in bracket_stack:
                    closing = cls.BRACKET_PAIRS[unclosed]
                    bracket_name = {
                        "(": "parenthesis ')'",
                        "[": "square bracket ']'",
                        "{": "curly brace '}'",
                    }.get(unclosed, f"'{closing}'")
                    err_snippet = lines[urow - 1] if urow <= len(lines) else ""
                    errors.append(
                        DetectedError(
                            error_type="SyntaxError",
                            message=f"Missing closing {bracket_name} opened at line {urow}, column {ucol}.",
                            line=urow,
                            column=ucol,
                            source_snippet=err_snippet,
                            category="token",
                            severity="error",
                            details={
                                "issue": "unclosed_bracket",
                                "bracket": unclosed,
                                "expected": closing,
                                "open_line": urow,
                                "open_col": ucol,
                            },
                        )
                    )
            elif (
                "unterminated string literal" in msg.lower()
                or "unterminated triple-quoted string" in msg.lower()
                or "eof in multi-line string" in msg.lower()
                or "eol while scanning string literal" in msg.lower()
            ):
                det_line = erow
                match_det = re.search(r"detected at line (\d+)", msg)
                if match_det:
                    det_line = int(match_det.group(1))

                target_line = lines[det_line - 1] if 1 <= det_line <= len(lines) else line_content

                quote_char = None
                open_col = ecol or 1
                i = 0
                while i < len(target_line):
                    ch = target_line[i]
                    if ch == "\\" and quote_char:
                        i += 2
                        continue
                    if ch in ('"', "'"):
                        if i + 2 < len(target_line) and target_line[i : i + 3] == ch * 3:
                            q = ch * 3
                            if quote_char == q:
                                quote_char = None
                            elif quote_char is None:
                                quote_char = q
                                open_col = i + 1
                            i += 3
                            continue
                        if quote_char == ch:
                            quote_char = None
                        elif quote_char is None:
                            quote_char = ch
                            open_col = i + 1
                    i += 1

                q_name = (
                    "double quote ('\"')"
                    if quote_char in ('"', '"""')
                    else ("single quote ('\\'')" if quote_char in ("'", "'''") else "quotation mark")
                )

                errors.append(
                    DetectedError(
                        error_type="SyntaxError",
                        message=f"Unterminated string literal: string opened with {q_name} at line {det_line}, column {open_col} was not closed.",
                        line=det_line,
                        column=open_col,
                        source_snippet=target_line,
                        category="token",
                        severity="error",
                        details={
                            "issue": "unclosed_string",
                            "quote": quote_char or ('"' if '"' in target_line else "'"),
                            "open_line": det_line,
                            "open_col": open_col,
                            "raw_message": msg,
                        },
                    )
                )
            elif "EOF in multi-line statement" in msg:
                errors.append(
                    DetectedError(
                        error_type="SyntaxError",
                        message="Unclosed bracket, parenthesis, or statement at end of code.",
                        line=erow,
                        column=ecol or 1,
                        source_snippet=line_content,
                        category="token",
                        severity="error",
                        details={"issue": "unclosed_statement", "raw_message": msg},
                    )
                )
            else:
                errors.append(
                    DetectedError(
                        error_type="SyntaxError",
                        message=f"Tokenization error: {msg}.",
                        line=erow,
                        column=ecol or 1,
                        source_snippet=line_content,
                        category="token",
                        severity="error",
                        details={"issue": "token_error", "raw_message": msg},
                    )
                )
        except IndentationError as exc:
            line_content = lines[exc.lineno - 1] if exc.lineno and 1 <= exc.lineno <= len(lines) else ""
            errors.append(
                DetectedError(
                    error_type="IndentationError",
                    message=f"Indentation error: {exc.msg}.",
                    line=exc.lineno or 1,
                    column=exc.offset or 1,
                    source_snippet=line_content,
                    category="token",
                    severity="error",
                    details={"issue": "indentation_error"},
                )
            )

        return errors


class StaticASTAnalyzer(ast.NodeVisitor):
    """Static AST visitor for semantic checks: undefined variables, bad operations, arg mismatches, logical issues."""

    BUILTIN_NAMES = set(dir(builtins))

    def __init__(self, code: str):
        self.code = code
        self.lines = code.splitlines()
        self.errors: List[DetectedError] = []
        self.scope_stack: List[Dict[str, Any]] = [{"defined": set(self.BUILTIN_NAMES), "assigned": set()}]
        self.function_defs: Dict[str, Tuple[List[str], int]] = {}

    def _get_line(self, lineno: int) -> str:
        return self.lines[lineno - 1] if 1 <= lineno <= len(self.lines) else ""

    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            name = alias.asname or alias.name.split(".")[0]
            self.scope_stack[-1]["defined"].add(name)
        self.generic_visit(node)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        for alias in node.names:
            name = alias.asname or alias.name
            self.scope_stack[-1]["defined"].add(name)
        self.generic_visit(node)

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self.scope_stack[-1]["defined"].add(node.name)
        arg_names = [a.arg for a in node.args.args]
        self.function_defs[node.name] = (arg_names, node.lineno)

        for default in node.args.defaults:
            if isinstance(default, (ast.List, ast.Dict, ast.Set)):
                self.errors.append(
                    DetectedError(
                        error_type="LogicalWarning",
                        message=f"Mutable default argument '{ast.unparse(default)}' in function '{node.name}'. Use None and default in body.",
                        line=node.lineno,
                        column=node.col_offset + 1,
                        source_snippet=self._get_line(node.lineno),
                        category="logical",
                        severity="warning",
                        details={"issue": "mutable_default", "function": node.name},
                    )
                )

        new_scope = {"defined": set(self.BUILTIN_NAMES) | set(arg_names), "assigned": set(arg_names)}
        self.scope_stack.append(new_scope)
        self.generic_visit(node)
        self.scope_stack.pop()

    def visit_Assign(self, node: ast.Assign) -> None:
        self.visit(node.value)
        for target in node.targets:
            if isinstance(target, ast.Name):
                self.scope_stack[-1]["defined"].add(target.id)
                self.scope_stack[-1]["assigned"].add(target.id)
            elif isinstance(target, (ast.Tuple, ast.List)):
                for elt in target.elts:
                    if isinstance(elt, ast.Name):
                        self.scope_stack[-1]["defined"].add(elt.id)
                        self.scope_stack[-1]["assigned"].add(elt.id)
            else:
                self.visit(target)

    def visit_AnnAssign(self, node: ast.AnnAssign) -> None:
        if node.value:
            self.visit(node.value)
        if isinstance(node.target, ast.Name):
            self.scope_stack[-1]["defined"].add(node.target.id)

    def visit_AugAssign(self, node: ast.AugAssign) -> None:
        self.visit(node.target)
        self.visit(node.value)

    def visit_Name(self, node: ast.Name) -> None:
        if isinstance(node.ctx, ast.Load):
            is_defined = any(node.id in s["defined"] for s in reversed(self.scope_stack))
            if not is_defined:
                self.errors.append(
                    DetectedError(
                        error_type="NameError",
                        message=f"Undefined variable or name '{node.id}' is used before definition.",
                        line=node.lineno,
                        column=node.col_offset + 1,
                        source_snippet=self._get_line(node.lineno),
                        category="ast_static",
                        severity="error",
                        details={"name": node.id, "issue": "undefined_variable"},
                    )
                )

    def visit_BinOp(self, node: ast.BinOp) -> None:
        if isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Mod)):
            if isinstance(node.right, ast.Constant) and node.right.value == 0:
                self.errors.append(
                    DetectedError(
                        error_type="ZeroDivisionError",
                        message="Division or modulo by literal zero detected.",
                        line=node.lineno,
                        column=node.col_offset + 1,
                        source_snippet=self._get_line(node.lineno),
                        category="ast_static",
                        severity="error",
                        details={"issue": "zero_division"},
                    )
                )

        if isinstance(node.op, ast.Add):
            left_val = node.left.value if isinstance(node.left, ast.Constant) else None
            right_val = node.right.value if isinstance(node.right, ast.Constant) else None
            if (isinstance(left_val, str) and isinstance(right_val, (int, float))) or (
                isinstance(left_val, (int, float)) and isinstance(right_val, str)
            ):
                self.errors.append(
                    DetectedError(
                        error_type="TypeError",
                        message=f"Cannot add mismatched literal types: '{type(left_val).__name__}' and '{type(right_val).__name__}'.",
                        line=node.lineno,
                        column=node.col_offset + 1,
                        source_snippet=self._get_line(node.lineno),
                        category="ast_static",
                        severity="error",
                        details={"issue": "mismatched_binary_operands", "types": [type(left_val).__name__, type(right_val).__name__]},
                    )
                )
        self.generic_visit(node)

    def visit_Compare(self, node: ast.Compare) -> None:
        for op, comp in zip(node.ops, node.comparators):
            if isinstance(op, (ast.Is, ast.IsNot)):
                if isinstance(comp, ast.Constant) and isinstance(comp.value, (int, float, str)):
                    self.errors.append(
                        DetectedError(
                            error_type="LogicalWarning",
                            message=f"Comparison with literal using '{'is' if isinstance(op, ast.Is) else 'is not'}'. Use '==' or '!=' instead.",
                            line=node.lineno,
                            column=node.col_offset + 1,
                            source_snippet=self._get_line(node.lineno),
                            category="logical",
                            severity="warning",
                            details={"issue": "is_literal_comparison"},
                        )
                    )
        self.generic_visit(node)

    def visit_Subscript(self, node: ast.Subscript) -> None:
        if isinstance(node.value, (ast.List, ast.Tuple)) and isinstance(node.slice, ast.Constant):
            if isinstance(node.slice.value, int):
                seq_len = len(node.value.elts)
                idx = node.slice.value
                if seq_len > 0 and (idx >= seq_len or idx < -seq_len):
                    self.errors.append(
                        DetectedError(
                            error_type="IndexError",
                            message=f"Index {idx} is out of range for sequence of length {seq_len}.",
                            line=node.lineno,
                            column=node.col_offset + 1,
                            source_snippet=self._get_line(node.lineno),
                            category="ast_static",
                            severity="error",
                            details={"issue": "index_out_of_range", "index": idx, "length": seq_len},
                        )
                    )
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        if isinstance(node.func, ast.Name) and node.func.id in self.function_defs:
            arg_names, def_line = self.function_defs[node.func.id]
            expected_count = len(arg_names)
            passed_count = len(node.args)
            if passed_count > expected_count:
                self.errors.append(
                    DetectedError(
                        error_type="TypeError",
                        message=f"Function '{node.func.id}' defined on line {def_line} expects {expected_count} argument(s), but {passed_count} were passed.",
                        line=node.lineno,
                        column=node.col_offset + 1,
                        source_snippet=self._get_line(node.lineno),
                        category="ast_static",
                        severity="error",
                        details={
                            "issue": "too_many_arguments",
                            "function": node.func.id,
                            "expected": expected_count,
                            "passed": passed_count,
                        },
                    )
                )
        self.generic_visit(node)


class ErrorDetector:
    """Primary Error Detection System combining AST, Tokenize, and Traceback parsing."""

    CONTROL_KEYWORDS = (
        "if", "elif", "else", "for", "while", "def", "class",
        "try", "except", "finally", "with", "async def", "async for", "async with", "match", "case"
    )

    @classmethod
    def detect_static(cls, code: str) -> List[DetectedError]:
        if not code or not code.strip():
            return []

        errors: List[DetectedError] = []
        token_errors = TokenAnalyzer.analyze(code)
        errors.extend(token_errors)

        lines = code.splitlines()
        try:
            tree = ast.parse(code, filename="<seds_editor>")
            visitor = StaticASTAnalyzer(code)
            visitor.visit(tree)
            errors.extend(visitor.errors)
        except SyntaxError as exc:
            line_no = exc.lineno or 1
            col_no = exc.offset or 1
            snippet = lines[line_no - 1] if 1 <= line_no <= len(lines) else (exc.text or "").strip()

            specific_message = exc.msg
            error_type = exc.__class__.__name__

            is_colon_issue = False
            stripped = snippet.strip()
            for kw in cls.CONTROL_KEYWORDS:
                if re.match(rf"^{kw}\b", stripped) and not stripped.endswith(":"):
                    specific_message = f"Missing colon ':' at the end of '{kw}' statement."
                    is_colon_issue = True
                    break

            has_matching_token_err = any(e.line == line_no and e.category == "token" for e in token_errors)
            if not has_matching_token_err:
                errors.append(
                    DetectedError(
                        error_type=error_type,
                        message=specific_message,
                        line=line_no,
                        column=col_no,
                        end_line=exc.end_lineno,
                        end_column=exc.end_offset,
                        source_snippet=snippet,
                        category="syntax",
                        severity="error",
                        details={
                            "issue": "missing_colon" if is_colon_issue else "syntax_error",
                            "raw_message": exc.msg,
                        },
                    )
                )

        return errors

    @classmethod
    def parse_runtime_traceback(cls, stderr: str, source_code: str = "") -> Optional[DetectedError]:
        if not stderr or not stderr.strip():
            return None

        lines = stderr.strip().splitlines()
        source_lines = source_code.splitlines() if source_code else []

        user_line_no: Optional[int] = None
        user_col_no: Optional[int] = None

        for line in lines:
            match = re.search(r'File ".*?", line (\d+)(?:, in .*)?', line)
            if match:
                user_line_no = int(match.group(1))

        for line in lines:
            if re.match(r"^\s*[\^~]+\s*$", line):
                user_col_no = line.find("^") + 1
                break

        last_line = lines[-1].strip()
        error_type = "RuntimeError"
        error_msg = last_line

        match = re.match(r"^([A-Za-z_][A-Za-z0-9_.]*):\s*(.*)$", last_line)
        if match:
            error_type = match.group(1)
            error_msg = match.group(2)
        elif "SyntaxError" in last_line:
            error_type = "SyntaxError"

        line_num = user_line_no or 1
        snippet = source_lines[line_num - 1] if source_lines and 1 <= line_num <= len(source_lines) else ""

        return DetectedError(
            error_type=error_type,
            message=error_msg,
            line=line_num,
            column=user_col_no or 1,
            source_snippet=snippet,
            category="runtime",
            severity="error",
            details={"raw_stderr": stderr},
        )

    @classmethod
    def detect_all(cls, code: str, runtime_stderr: Optional[str] = None) -> List[DetectedError]:
        errors = cls.detect_static(code)
        if runtime_stderr:
            runtime_err = cls.parse_runtime_traceback(runtime_stderr, code)
            if runtime_err:
                already_exists = any(
                    e.line == runtime_err.line and e.error_type == runtime_err.error_type for e in errors
                )
                if not already_exists:
                    errors.insert(0, runtime_err)
        return errors


# =============================================================================
# 2. AI SERVICE (OPENAI & GEMINI INTEGRATION)
# =============================================================================

class AIService:
    """Manages AI interactions with OpenAI and Gemini."""

    @classmethod
    def get_status(cls) -> Dict[str, Any]:
        openai_key = os.getenv("OPENAI_API_KEY", "").strip()
        gemini_key = os.getenv("GEMINI_API_KEY", "").strip()
        return {
            "openai_configured": bool(openai_key),
            "gemini_configured": bool(gemini_key),
            "active_provider": "openai" if openai_key else ("gemini" if gemini_key else "offline_heuristic"),
        }

    @classmethod
    def explain_and_fix(
        cls,
        error_info: Dict[str, Any],
        source_code: str,
        user_consent: bool = False,
        preferred_provider: str = "auto",
    ) -> Optional[Dict[str, Any]]:
        if not user_consent:
            return None

        status = cls.get_status()
        if not status["openai_configured"] and not status["gemini_configured"]:
            return None

        provider = status["active_provider"] if preferred_provider == "auto" else preferred_provider

        system_prompt = (
            "You are SEDS (Smart Error Detection System), an expert Python debugging assistant. "
            "Analyze the given Python error and source code, then respond strictly with a valid JSON object "
            "containing these exact keys:\n"
            "1. what: Simple summary of what the error is\n"
            "2. where: Exactly where the error starts (line & column)\n"
            "3. why: Why the error happened conceptually\n"
            "4. cause: What specifically in the code caused it\n"
            "5. affected: Which variables/statements/lines are affected\n"
            "6. how_to_fix: Clear step-by-step instructions in simple English for students\n"
            "7. corrected_code: Complete corrected Python code string\n"
            "8. confidence: High, Medium, or Low\n"
            "Never invent variable values or arbitrarily change program logic."
        )

        user_prompt = (
            f"Error Type: {error_info.get('error_type')}\n"
            f"Line: {error_info.get('line')}, Column: {error_info.get('column')}\n"
            f"Message: {error_info.get('message')}\n"
            f"Source Snippet: {error_info.get('source_snippet')}\n\n"
            f"Full Source Code:\n```python\n{source_code}\n```"
        )

        try:
            if provider == "openai" and status["openai_configured"]:
                import openai
                api_key = os.getenv("OPENAI_API_KEY", "").strip()
                model = os.getenv("OPENAI_MODEL", "gpt-4o-mini").strip()
                client = openai.OpenAI(api_key=api_key)
                response = client.chat.completions.create(
                    model=model,
                    messages=[
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": user_prompt},
                    ],
                    response_format={"type": "json_object"},
                    temperature=0.2,
                )
                content = response.choices[0].message.content
                return json.loads(content) if content else None

            elif provider == "gemini" and status["gemini_configured"]:
                from google import genai
                api_key = os.getenv("GEMINI_API_KEY", "").strip()
                model = os.getenv("GEMINI_MODEL", "gemini-2.5-flash").strip()
                client = genai.Client(api_key=api_key)
                prompt = f"{system_prompt}\n\n{user_prompt}\nRespond strictly with JSON."
                response = client.models.generate_content(model=model, contents=prompt)
                text = (response.text or "").strip()
                if text.startswith("```json"):
                    text = text[7:]
                if text.startswith("```"):
                    text = text[3:]
                if text.endswith("```"):
                    text = text[:-3]
                return json.loads(text.strip())
        except Exception as exc:
            return {
                "ai_error": f"AI provider request failed: {exc}. Using local rule-based engine.",
                "fallback": True,
            }

        return None


# =============================================================================
# 3. 7-POINT ERROR EXPLAINER
# =============================================================================

@dataclass
class ExplanationResult:
    what: str
    where: str
    why: str
    cause: str
    affected: str
    how_to_fix: str
    corrected_code: Optional[str] = None
    confidence: str = "High"
    provider: str = "local_heuristic"

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


class ErrorExplainer:
    """Explains Python errors with 7-point beginner-friendly diagnostics."""

    @classmethod
    def explain(
        cls,
        error: DetectedError,
        source_code: str,
        user_consent: bool = False,
        preferred_provider: str = "auto",
    ) -> ExplanationResult:
        if user_consent:
            ai_data = AIService.explain_and_fix(
                error.to_dict(), source_code, user_consent=True, preferred_provider=preferred_provider
            )
            if ai_data and not ai_data.get("fallback"):
                return ExplanationResult(
                    what=ai_data.get("what", "Error detected in program execution."),
                    where=ai_data.get("where", f"Line {error.line}, Column {error.column}"),
                    why=ai_data.get("why", "The Python interpreter encountered an invalid instruction."),
                    cause=ai_data.get("cause", error.message),
                    affected=ai_data.get("affected", error.source_snippet or f"Line {error.line}"),
                    how_to_fix=ai_data.get("how_to_fix", "Review the suggested code fix."),
                    corrected_code=ai_data.get("corrected_code"),
                    confidence=ai_data.get("confidence", "High"),
                    provider=preferred_provider if preferred_provider != "auto" else "ai",
                )

        return cls._explain_locally(error, source_code)

    @classmethod
    def _explain_locally(cls, error: DetectedError, source_code: str) -> ExplanationResult:
        err_type = error.error_type
        msg = error.message
        line = error.line
        col = error.column
        lines = source_code.splitlines()
        snippet = error.source_snippet or (lines[line - 1] if 1 <= line <= len(lines) else "")
        where = f"Line {line}, Column {col}"

        if err_type == "SyntaxError":
            if "bracket" in msg.lower() or "parenthesis" in msg.lower() or "brace" in msg.lower():
                return ExplanationResult(
                    what="SyntaxError: Unclosed or mismatched bracket/parenthesis.",
                    where=where,
                    why="Python needs matching opening and closing delimiters '()', '[]', or '{}'.",
                    cause=f"The bracket was opened but Python reached the end without finding the closing partner: {msg}",
                    affected=f"Expression on line {line}: `{snippet.strip()}`",
                    how_to_fix="Add the corresponding closing bracket at the end of the data structure or call.",
                    confidence="High",
                    provider="local_heuristic",
                )
            if "colon" in msg.lower() or "expected ':'" in msg.lower():
                return ExplanationResult(
                    what="SyntaxError: Missing colon (':') at the end of statement header.",
                    where=where,
                    why="In Python, compound statements (like if, for, while, def, class) must end with a colon ':' to introduce an indented block.",
                    cause=f"The line `{snippet.strip()}` is missing a ':' at the end.",
                    affected=f"Block header on line {line}: `{snippet.strip()}`",
                    how_to_fix="Add a colon ':' at the very end of this line.",
                    confidence="High",
                    provider="local_heuristic",
                )
            if "quotation mark" in msg.lower() or "string" in msg.lower() or (error.details and error.details.get("issue") == "unclosed_string"):
                q_char = error.details.get("quote", '"') if error.details else ('"' if '"' in snippet else "'")
                q_name = "double quote" if q_char in ('"', '"""') else "single quote"
                return ExplanationResult(
                    what="SyntaxError: Unterminated string literal.",
                    where=where,
                    why="String values must be enclosed in matching single ('') or double (\"\") quotes.",
                    cause=f"A string was opened with a {q_name} ({q_char}) but not properly closed.",
                    affected=f"String literal on line {line}: `{snippet.strip()}`",
                    how_to_fix=f"Add the closing {q_name} ({q_char}) before closing delimiters or at the end of the line.",
                    confidence="High",
                    provider="local_heuristic",
                )
            return ExplanationResult(
                what="SyntaxError: Invalid Python syntax.",
                where=where,
                why="The code violates Python grammar rules, so Python cannot parse or understand it.",
                cause=f"Python encountered an unexpected token or structure: {msg}",
                affected=f"Statement on line {line}: `{snippet.strip()}`",
                how_to_fix="Check for missing punctuation, improper operators, or misspelled keywords on this line.",
                confidence="High",
                provider="local_heuristic",
            )

        if err_type in ("IndentationError", "TabError"):
            return ExplanationResult(
                what=f"{err_type}: Indentation problem in code block.",
                where=where,
                why="Python uses indentation (spacing) to determine which statements belong to which block or function.",
                cause="Inconsistent spaces/tabs or unexpected indentation level: " + msg,
                affected=f"Line {line}: `{snippet}`",
                how_to_fix="Use consistent 4 spaces per indentation level and avoid mixing tabs and spaces.",
                confidence="High",
                provider="local_heuristic",
            )

        if err_type == "NameError":
            match = re.search(r"name ['\"]([^'\"]+)['\"]", msg)
            name = match.group(1) if match else "variable"
            tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", source_code))
            tokens.discard(name)
            closest = difflib.get_close_matches(name, list(tokens), n=1, cutoff=0.7)
            fix_tip = (
                f"Did you mean '{closest[0]}' instead of '{name}'?"
                if closest
                else f"Define '{name}' before using it (e.g. `{name} = ...`) or verify spelling."
            )
            return ExplanationResult(
                what=f"NameError: Name '{name}' is not defined.",
                where=where,
                why="Python tried to evaluate an identifier that has not been assigned a value or imported.",
                cause=f"The variable or function '{name}' does not exist in the current scope.",
                affected=f"Usage of '{name}' on line {line}: `{snippet.strip()}`",
                how_to_fix=fix_tip,
                confidence="High",
                provider="local_heuristic",
            )

        if err_type == "TypeError":
            return ExplanationResult(
                what="TypeError: Incompatible data types in operation or function call.",
                where=where,
                why="The operation or function was invoked with values whose types are incompatible.",
                cause=msg,
                affected=f"Operation on line {line}: `{snippet.strip()}`",
                how_to_fix="Convert the operands to compatible types (e.g. using str() or int()) or check argument count.",
                confidence="High",
                provider="local_heuristic",
            )

        if err_type == "IndexError":
            return ExplanationResult(
                what="IndexError: Sequence index out of range.",
                where=where,
                why="You attempted to access an item at an index number that exceeds the length of the list/sequence.",
                cause="The list does not have an element at this position: " + msg,
                affected=f"Index access on line {line}: `{snippet.strip()}`",
                how_to_fix="Check `len(sequence)` before accessing, or verify zero-based indexing (remember index starts at 0).",
                confidence="High",
                provider="local_heuristic",
            )

        if err_type == "ZeroDivisionError":
            return ExplanationResult(
                what="ZeroDivisionError: Division or modulo by zero.",
                where=where,
                why="In mathematics and computer science, dividing a number by zero is undefined.",
                cause="The denominator of a division ('/' or '//') or modulo ('%') evaluated to zero.",
                affected=f"Division expression on line {line}: `{snippet.strip()}`",
                how_to_fix="Check if the divisor is non-zero before dividing: `if divisor != 0: ...`",
                confidence="High",
                provider="local_heuristic",
            )

        if err_type == "KeyError":
            match = re.search(r"['\"]?([^'\"]+)['\"]?", msg)
            key = match.group(1) if match else "key"
            return ExplanationResult(
                what=f"KeyError: Dictionary key {key} not found.",
                where=where,
                why="You accessed a dictionary using a key that does not exist in the dictionary map.",
                cause=f"The key {key} is missing from the dictionary.",
                affected=f"Dictionary access on line {line}: `{snippet.strip()}`",
                how_to_fix=f"Use `dict.get({key}, default_value)` or verify that the key exists with `if {key} in dict:`.",
                confidence="High",
                provider="local_heuristic",
            )

        if err_type == "ValueError":
            return ExplanationResult(
                what="ValueError: Inappropriate argument value.",
                where=where,
                why="The function received an argument that has the right type but an inappropriate value.",
                cause=msg,
                affected=f"Call on line {line}: `{snippet.strip()}`",
                how_to_fix="Validate and sanitize user input before passing it into type-casting or parsing functions.",
                confidence="High",
                provider="local_heuristic",
            )

        if err_type == "AttributeError":
            return ExplanationResult(
                what="AttributeError: Object does not have requested attribute or method.",
                where=where,
                why="Python tried to access a property or method that is not defined on that object type.",
                cause=msg,
                affected=f"Attribute access on line {line}: `{snippet.strip()}`",
                how_to_fix="Check the object's actual type and check for misspellings in the method/attribute name.",
                confidence="High",
                provider="local_heuristic",
            )

        if err_type in ("ImportError", "ModuleNotFoundError"):
            return ExplanationResult(
                what=f"{err_type}: Cannot import required module or name.",
                where=where,
                why="Python could not find the specified package in the environment's search path.",
                cause=msg,
                affected=f"Import statement on line {line}: `{snippet.strip()}`",
                how_to_fix="Install the missing package via pip (e.g. `pip install <package>`) or check the module name.",
                confidence="High",
                provider="local_heuristic",
            )

        return ExplanationResult(
            what=f"{err_type}: Program encountered an error.",
            where=where,
            why="An exception interrupted normal execution.",
            cause=msg,
            affected=f"Line {line}: `{snippet.strip()}`",
            how_to_fix="Examine the traceback details and verify the operation logic on this line.",
            confidence="Medium",
            provider="local_heuristic",
        )


# =============================================================================
# 4. AUTOMATIC CODE REPAIR & VALIDATION ENGINE
# =============================================================================

@dataclass
class FixResult:
    is_valid: bool
    original_code: str
    fixed_code: Optional[str]
    diff: str
    changes_description: str
    requires_user_review: bool = False
    validation_notes: str = ""
    provider: str = "local_rule_engine"

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


class AutoFixer:
    """Intelligent repair engine that generates and validates code patches."""

    @classmethod
    def generate_fix(
        cls,
        error: DetectedError,
        source_code: str,
        user_consent: bool = False,
        preferred_provider: str = "auto",
    ) -> FixResult:
        if user_consent:
            ai_data = AIService.explain_and_fix(
                error.to_dict(), source_code, user_consent=True, preferred_provider=preferred_provider
            )
            if ai_data and ai_data.get("corrected_code") and not ai_data.get("fallback"):
                candidate = ai_data["corrected_code"].strip()
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    diff_text = cls._create_diff(source_code, candidate)
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=diff_text,
                        changes_description=ai_data.get("how_to_fix", "AI generated automatic fix."),
                        requires_user_review=ai_data.get("confidence") != "High",
                        validation_notes="Passed Python syntax and AST compilation checks.",
                        provider="ai",
                    )

        return cls._generate_local_fix(error, source_code)

    @classmethod
    def validate_candidate(cls, candidate: str) -> Tuple[bool, str]:
        if not candidate or not candidate.strip():
            return False, "Candidate code is empty."
        try:
            ast.parse(candidate, filename="<seds_candidate>")
            compile(candidate, "<seds_candidate>", "exec")
            return True, "Code passed AST and compile validation successfully."
        except (SyntaxError, ValueError) as exc:
            return False, f"Syntax validation failed: {exc}"

    @classmethod
    def _create_diff(cls, original: str, fixed: str) -> str:
        orig_lines = original.splitlines(keepends=True)
        fixed_lines = fixed.splitlines(keepends=True)
        diff = difflib.unified_diff(
            orig_lines,
            fixed_lines,
            fromfile="Original Code",
            tofile="Suggested Fix",
            lineterm="",
        )
        return "".join(diff)

    @classmethod
    def _fix_unclosed_string(
        cls,
        source_code: str,
        line_idx: int,
        quote_hint: Optional[str] = None,
    ) -> Optional[tuple[str, str]]:
        lines = source_code.splitlines()
        if not (0 <= line_idx < len(lines)):
            return None
        target = lines[line_idx]

        quotes_to_try: list[str] = []
        if quote_hint in ('"', "'", '"""', "'''"):
            quotes_to_try.append(quote_hint)
        if target.count('"') % 2 != 0:
            quotes_to_try.append('"')
        if target.count("'") % 2 != 0:
            quotes_to_try.append("'")
        for q in ('"', "'"):
            if q not in quotes_to_try:
                quotes_to_try.append(q)

        candidates: list[tuple[str, str]] = []
        for q in quotes_to_try:
            match_trailing = re.search(r"([\s,;:)}\]]+)$", target)
            if match_trailing:
                pos = match_trailing.start()
                cand_line = target[:pos] + q + target[pos:]
                candidates.append((cand_line, f"Closed string literal with {q} before trailing delimiter."))

            cand_line_end = target.rstrip() + q
            candidates.append((cand_line_end, f"Added missing closing quote {q} at end of statement."))

            open_parens = max(0, target.count("(") - target.count(")"))
            open_squares = max(0, target.count("[") - target.count("]"))
            open_curlies = max(0, target.count("{") - target.count("}"))
            brackets = (")" * open_parens) + ("]" * open_squares) + ("}" * open_curlies)
            if brackets:
                cand_combined = target.rstrip() + q + brackets
                candidates.append((cand_combined, f"Closed string with {q} and completed matching brackets."))

            for idx in range(len(target) - 1, -1, -1):
                if target[idx] in (")", "]", "}", ",", ":"):
                    cand_mid = target[:idx] + q + target[idx:]
                    candidates.append((cand_mid, f"Closed string with {q}."))

        for cand_line, desc in candidates:
            cand_lines = list(lines)
            cand_lines[line_idx] = cand_line
            candidate_code = "\n".join(cand_lines) + ("\n" if source_code.endswith("\n") else "")
            val_ok, note = cls.validate_candidate(candidate_code)
            if val_ok:
                return candidate_code, desc

        return None

    @classmethod
    def _generate_local_fix(cls, error: DetectedError, source_code: str) -> FixResult:
        lines = source_code.splitlines()
        line_idx = error.line - 1 if 1 <= error.line <= len(lines) else None

        # Case 1: Indentation / Tab normalization
        if error.error_type in ("IndentationError", "TabError") or (error.details and error.details.get("issue") == "mixed_tabs_spaces"):
            candidate = source_code.expandtabs(4)
            if candidate != source_code:
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description="Normalized tab indentation to consistent 4 spaces.",
                        requires_user_review=False,
                        validation_notes=note,
                    )

        # Case 2: Missing closing bracket
        if error.details and error.details.get("issue") in ("unclosed_bracket", "unclosed_statement") and line_idx is not None:
            expected_char = error.details.get("expected")
            if not expected_char and "bracket" in error.message.lower():
                if "square" in error.message.lower() or "[" in error.source_snippet:
                    expected_char = "]"
                elif "curly" in error.message.lower() or "{" in error.source_snippet:
                    expected_char = "}"
                else:
                    expected_char = ")"

            if expected_char:
                candidate_lines = list(lines)
                candidate_lines[line_idx] = candidate_lines[line_idx] + expected_char
                candidate = "\n".join(candidate_lines) + ("\n" if source_code.endswith("\n") else "")
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Appended missing closing bracket '{expected_char}' on line {error.line}.",
                        requires_user_review=False,
                        validation_notes=note,
                    )

        # Case 3: Missing colon on block header
        if (error.details and error.details.get("issue") == "missing_colon" or "colon" in error.message.lower()) and line_idx is not None:
            target = lines[line_idx].rstrip()
            if not target.endswith(":"):
                candidate_lines = list(lines)
                candidate_lines[line_idx] = target + ":"
                candidate = "\n".join(candidate_lines) + ("\n" if source_code.endswith("\n") else "")
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Added missing colon ':' to block header on line {error.line}.",
                        requires_user_review=False,
                        validation_notes=note,
                    )

        # Case 4: Missing closing quote in string literal (unterminated string literal)
        is_string_err = (
            (error.details and error.details.get("issue") == "unclosed_string")
            or "unterminated string" in error.message.lower()
            or "unclosed string" in error.message.lower()
            or "quotation mark" in error.message.lower()
            or (error.details and "unterminated string" in str(error.details.get("raw_message", "")).lower())
        )
        if is_string_err and line_idx is not None:
            quote_hint = error.details.get("quote") if error.details else None
            fix_res = cls._fix_unclosed_string(source_code, line_idx, quote_hint)
            if fix_res:
                fixed_code, desc = fix_res
                return FixResult(
                    is_valid=True,
                    original_code=source_code,
                    fixed_code=fixed_code,
                    diff=cls._create_diff(source_code, fixed_code),
                    changes_description=desc,
                    requires_user_review=False,
                    validation_notes="Code passed AST and compile validation successfully.",
                )

        # Case 5: NameError - missing import or misspelled identifier
        if error.error_type == "NameError" and line_idx is not None:
            unknown_name = None
            if error.details and "name" in error.details:
                unknown_name = error.details["name"]
            else:
                match = re.search(r"name ['\"]([^'\"]+)['\"]", error.message)
                if match:
                    unknown_name = match.group(1)

            COMMON_STDLIB = {
                "math", "sys", "os", "json", "random", "re", "time", "datetime",
                "pathlib", "collections", "itertools", "functools", "urllib", "sqlite3",
                "csv", "hashlib", "copy", "shutil", "io", "string", "subprocess", "logging"
            }
            if unknown_name in COMMON_STDLIB:
                candidate = f"import {unknown_name}\n" + source_code
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Added missing standard library import 'import {unknown_name}'.",
                        requires_user_review=False,
                        validation_notes=note,
                    )

            if unknown_name:
                identifiers = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", source_code))
                identifiers.update(dir(builtins))
                identifiers.discard(unknown_name)
                close_matches = difflib.get_close_matches(unknown_name, sorted(identifiers), n=1, cutoff=0.7)
                if close_matches:
                    replacement = close_matches[0]
                    target_line = lines[line_idx]
                    corrected_line = re.sub(rf"\b{re.escape(unknown_name)}\b", replacement, target_line, count=1)
                    candidate_lines = list(lines)
                    candidate_lines[line_idx] = corrected_line
                    candidate = "\n".join(candidate_lines) + ("\n" if source_code.endswith("\n") else "")
                    val_ok, note = cls.validate_candidate(candidate)
                    if val_ok:
                        return FixResult(
                            is_valid=True,
                            original_code=source_code,
                            fixed_code=candidate,
                            diff=cls._create_diff(source_code, candidate),
                            changes_description=f"Corrected likely misspelled name '{unknown_name}' to '{replacement}' on line {error.line}.",
                            requires_user_review=False,
                            validation_notes=note,
                        )

        # Case 6: SyntaxError - Assignment in condition (if x = 5 -> if x == 5)
        if error.error_type == "SyntaxError" and line_idx is not None:
            target = lines[line_idx]
            match_assign = re.search(r"^(?P<indent>\s*(?:if|elif|while)\s+)(?P<expr>[^=:\n]+)=(?P<rest>[^=:\n]+:.*)$", target)
            if match_assign:
                corrected_line = match_assign.group("indent") + match_assign.group("expr").rstrip() + " == " + match_assign.group("rest").lstrip()
                cand_lines = list(lines)
                cand_lines[line_idx] = corrected_line
                candidate = "\n".join(cand_lines) + ("\n" if source_code.endswith("\n") else "")
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Replaced assignment '=' with comparison '==' in condition on line {error.line}.",
                        requires_user_review=False,
                        validation_notes=note,
                    )

        # Case 7: SyntaxError - C-style logical operators (&&, ||, ===, !==, true, false, null)
        if error.error_type == "SyntaxError" and line_idx is not None:
            target = lines[line_idx]
            corrected = target
            corrected = re.sub(r"===+", "==", corrected)
            corrected = re.sub(r"!==+", "!=", corrected)
            corrected = re.sub(r"\s*&&\s*", " and ", corrected)
            corrected = re.sub(r"\s*\|\|\s*", " or ", corrected)
            corrected = re.sub(r"\btrue\b", "True", corrected)
            corrected = re.sub(r"\bfalse\b", "False", corrected)
            corrected = re.sub(r"\bnull\b", "None", corrected)
            if corrected != target:
                cand_lines = list(lines)
                cand_lines[line_idx] = corrected
                candidate = "\n".join(cand_lines) + ("\n" if source_code.endswith("\n") else "")
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Converted C-style logical operators to Python equivalents ('and', 'or', '==') on line {error.line}.",
                        requires_user_review=False,
                        validation_notes=note,
                    )

        # Case 8: SyntaxError - Python 2 style print statement without parens
        if error.error_type == "SyntaxError" and line_idx is not None:
            target = lines[line_idx]
            match_print = re.match(r"^(?P<indent>\s*)print\s+(?P<args>[^()]+)$", target)
            if match_print:
                corrected_line = f"{match_print.group('indent')}print({match_print.group('args').strip()})"
                cand_lines = list(lines)
                cand_lines[line_idx] = corrected_line
                candidate = "\n".join(cand_lines) + ("\n" if source_code.endswith("\n") else "")
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Wrapped print statement arguments in parentheses on line {error.line}.",
                        requires_user_review=False,
                        validation_notes=note,
                    )

        # Case 9: ZeroDivisionError
        if error.error_type == "ZeroDivisionError" and line_idx is not None:
            target_line = lines[line_idx]
            match = re.search(r"(?P<num>[A-Za-z0-9_.]+)\s*/\s*(?P<denom>[A-Za-z0-9_.]+)", target_line)
            if match:
                num = match.group("num")
                denom = match.group("denom")
                safe_expr = f"({num} / {denom} if {denom} != 0 else 0)"
                corrected_line = target_line[: match.start()] + safe_expr + target_line[match.end() :]
                candidate_lines = list(lines)
                candidate_lines[line_idx] = corrected_line
                candidate = "\n".join(candidate_lines) + ("\n" if source_code.endswith("\n") else "")
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Guarded division against zero on line {error.line} (returns 0 if denominator is 0).",
                        requires_user_review=True,
                        validation_notes="Please confirm whether returning 0 when divisor is zero matches your application logic.",
                    )

        # Case 10: TypeError - string concatenation with int/float
        if error.error_type == "TypeError" and line_idx is not None:
            target = lines[line_idx]
            if "can only concatenate str" in error.message or "unsupported operand type(s) for +" in error.message:
                match_plus = re.search(r"(\+\s*)([A-Za-z_][A-Za-z0-9_.]*)", target)
                if match_plus:
                    prefix = target[: match_plus.start()]
                    var = match_plus.group(2)
                    suffix = target[match_plus.end() :]
                    corrected_line = f"{prefix}+ str({var}){suffix}"
                    cand_lines = list(lines)
                    cand_lines[line_idx] = corrected_line
                    candidate = "\n".join(cand_lines) + ("\n" if source_code.endswith("\n") else "")
                    val_ok, note = cls.validate_candidate(candidate)
                    if val_ok:
                        return FixResult(
                            is_valid=True,
                            original_code=source_code,
                            fixed_code=candidate,
                            diff=cls._create_diff(source_code, candidate),
                            changes_description=f"Wrapped non-string variable '{var}' in str() for safe concatenation on line {error.line}.",
                            requires_user_review=False,
                            validation_notes=note,
                        )

        # Case 11: KeyError - dictionary key lookup
        if error.error_type == "KeyError" and line_idx is not None:
            target = lines[line_idx]
            match_key = re.search(r"(\b[A-Za-z_][A-Za-z0-9_.]*)\[(['\"][^'\"]+['\"])\]", target)
            if match_key:
                dict_name = match_key.group(1)
                key_expr = match_key.group(2)
                replacement = f"{dict_name}.get({key_expr})"
                corrected_line = target[: match_key.start()] + replacement + target[match_key.end() :]
                cand_lines = list(lines)
                cand_lines[line_idx] = corrected_line
                candidate = "\n".join(cand_lines) + ("\n" if source_code.endswith("\n") else "")
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Replaced direct dictionary key lookup {dict_name}[{key_expr}] with safe {dict_name}.get({key_expr}) on line {error.line}.",
                        requires_user_review=True,
                        validation_notes="Returns None instead of raising KeyError if key is missing.",
                    )

        # Case 12: IndexError - list index out of range
        if error.error_type == "IndexError" and line_idx is not None:
            target = lines[line_idx]
            match_idx = re.search(r"(\b[A-Za-z_][A-Za-z0-9_.]*)\[([A-Za-z0-9_.]+)\]", target)
            if match_idx:
                list_name = match_idx.group(1)
                idx_expr = match_idx.group(2)
                safe_expr = f"({list_name}[{idx_expr}] if len({list_name}) > {idx_expr} else None)"
                corrected_line = target[: match_idx.start()] + safe_expr + target[match_idx.end() :]
                cand_lines = list(lines)
                cand_lines[line_idx] = corrected_line
                candidate = "\n".join(cand_lines) + ("\n" if source_code.endswith("\n") else "")
                val_ok, note = cls.validate_candidate(candidate)
                if val_ok:
                    return FixResult(
                        is_valid=True,
                        original_code=source_code,
                        fixed_code=candidate,
                        diff=cls._create_diff(source_code, candidate),
                        changes_description=f"Added bounds check guard for {list_name}[{idx_expr}] on line {error.line}.",
                        requires_user_review=True,
                        validation_notes="Guards against IndexError by validating index against list length.",
                    )

        # Case 13: AttributeError - misspelled method or attribute
        if error.error_type == "AttributeError" and line_idx is not None:
            target = lines[line_idx]
            match_attr = re.search(r"object has no attribute ['\"]([^'\"]+)['\"]", error.message)
            if match_attr:
                unknown_attr = match_attr.group(1)
                KNOWN_METHODS = [
                    "append", "extend", "insert", "remove", "pop", "clear", "index", "count",
                    "sort", "reverse", "copy", "strip", "lstrip", "rstrip", "lower", "upper",
                    "capitalize", "title", "replace", "split", "rsplit", "join", "find",
                    "rfind", "startswith", "endswith", "isalpha", "isdigit", "isalnum",
                    "keys", "values", "items", "get", "update", "setdefault", "add", "discard"
                ]
                matches = difflib.get_close_matches(unknown_attr, KNOWN_METHODS, n=1, cutoff=0.6)
                if matches:
                    replacement = matches[0]
                    corrected_line = re.sub(rf"\b{re.escape(unknown_attr)}\b", replacement, target, count=1)
                    cand_lines = list(lines)
                    cand_lines[line_idx] = corrected_line
                    candidate = "\n".join(cand_lines) + ("\n" if source_code.endswith("\n") else "")
                    val_ok, note = cls.validate_candidate(candidate)
                    if val_ok:
                        return FixResult(
                            is_valid=True,
                            original_code=source_code,
                            fixed_code=candidate,
                            diff=cls._create_diff(source_code, candidate),
                            changes_description=f"Corrected misspelled method '.{unknown_attr}' to '.{replacement}' on line {error.line}.",
                            requires_user_review=False,
                            validation_notes=note,
                        )

        return FixResult(
            is_valid=False,
            original_code=source_code,
            fixed_code=None,
            diff="",
            changes_description="Automatic repair could not infer developer intent with 100% certainty.",
            requires_user_review=True,
            validation_notes="Please consult the 7-point AI Error Explanation to make the manual adjustment.",
        )


# =============================================================================
# 5. ISOLATED CODE EXECUTION SANDBOX
# =============================================================================

DEFAULT_TIMEOUT = float(os.getenv("EXECUTION_TIMEOUT_SECONDS", "5.0"))
MAX_OUTPUT_BYTES = int(os.getenv("MAX_OUTPUT_BYTES", "65536"))

SENSITIVE_PATTERNS = (
    "KEY", "SECRET", "TOKEN", "PASS", "CREDENTIAL", "API",
    "OPENAI", "GEMINI", "AUTH", "AWS", "SSH", "AGY", "SESSION"
)


@dataclass
class ExecutionResult:
    stdout: str
    stderr: str
    exit_code: int
    duration_ms: float
    timed_out: bool = False
    sandbox_mode: str = "restricted_local_process"
    security_notice: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


class CodeRunner:
    """Controls isolated code execution with scrubbed environment and resource boundaries."""

    @classmethod
    def _get_scrubbed_env(cls) -> Dict[str, str]:
        safe_keys = {
            "SYSTEMROOT", "WINDIR", "PATH", "TEMP", "TMP", "PATHEXT",
            "USERPROFILE", "LOCALAPPDATA", "LANG", "LC_ALL"
        }
        clean_env: Dict[str, str] = {}
        for k, v in os.environ.items():
            k_upper = k.upper()
            if any(token in k_upper for token in SENSITIVE_PATTERNS):
                continue
            if k_upper in safe_keys:
                clean_env[k] = v

        clean_env["PYTHONUNBUFFERED"] = "1"
        clean_env["PYTHONDONTWRITEBYTECODE"] = "1"
        return clean_env

    @classmethod
    def run_code(cls, source_code: str, timeout: float = DEFAULT_TIMEOUT) -> ExecutionResult:
        start_time = time.perf_counter()
        temp_dir = tempfile.mkdtemp(prefix="seds_sandbox_")
        script_path = Path(temp_dir) / "main.py"

        try:
            with open(script_path, "w", encoding="utf-8", newline="\n") as f:
                f.write(source_code)

            clean_env = cls._get_scrubbed_env()
            proc = subprocess.run(
                [sys.executable, "-I", str(script_path)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                cwd=temp_dir,
                env=clean_env,
                timeout=timeout,
            )
            elapsed = (time.perf_counter() - start_time) * 1000
            stdout = proc.stdout[:MAX_OUTPUT_BYTES]
            stderr = proc.stderr[:MAX_OUTPUT_BYTES]

            return ExecutionResult(
                stdout=stdout,
                stderr=stderr,
                exit_code=proc.returncode,
                duration_ms=round(elapsed, 2),
                timed_out=False,
                sandbox_mode="restricted_local_process",
                security_notice="Executed in isolated disposable directory with scrubbed environment (secrets stripped).",
            )
        except subprocess.TimeoutExpired:
            elapsed = (time.perf_counter() - start_time) * 1000
            return ExecutionResult(
                stdout="",
                stderr=f"Execution Timed Out: Program exceeded {timeout} seconds time limit.",
                exit_code=-1,
                duration_ms=round(elapsed, 2),
                timed_out=True,
                sandbox_mode="restricted_local_process",
                security_notice="Execution halted by watchdog timeout limit.",
            )
        except Exception as exc:
            elapsed = (time.perf_counter() - start_time) * 1000
            return ExecutionResult(
                stdout="",
                stderr=f"Execution Failed: {exc}",
                exit_code=-1,
                duration_ms=round(elapsed, 2),
                timed_out=False,
                sandbox_mode="restricted_local_process",
                security_notice=f"Runner encounter: {exc}",
            )
        finally:
            shutil.rmtree(temp_dir, ignore_errors=True)


# =============================================================================
# 6. MULTI-FILE PROJECT SCANNER
# =============================================================================

EXCLUDED_DIRS: Set[str] = {
    ".git", ".venv", "venv", "__pycache__", "node_modules",
    ".idea", ".vscode", "build", "dist", ".pytest_cache", ".ruff_cache"
}


@dataclass
class FileScanResult:
    file_path: str
    relative_path: str
    status: str  # "PASS" | "ERROR" | "WARNING"
    error_count: int
    errors: List[Dict[str, Any]]

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


class ProjectScanner:
    """Recursively scans Python projects for syntax, token, and semantic issues."""

    @classmethod
    def scan_directory(cls, folder_path: str) -> Dict[str, Any]:
        start_time = time.perf_counter()
        folder = Path(folder_path).resolve()

        if not folder.exists() or not folder.is_dir():
            raise ValueError(f"Directory not found or invalid: {folder_path}")

        file_results: List[FileScanResult] = []
        passed_count = 0
        failed_count = 0

        for root, dirs, filenames in os.walk(folder):
            dirs[:] = [d for d in dirs if d not in EXCLUDED_DIRS]

            for fname in filenames:
                if not fname.endswith(".py"):
                    continue

                full_path = Path(root) / fname
                rel_path = str(full_path.relative_to(folder))

                try:
                    with open(full_path, "r", encoding="utf-8", errors="replace") as f:
                        content = f.read()

                    detected_errors = ErrorDetector.detect_static(content)
                    has_errors = any(e.severity == "error" for e in detected_errors)

                    enriched_errors: List[Dict[str, Any]] = []
                    for err in detected_errors:
                        expl = ErrorExplainer.explain(err, content, user_consent=False)
                        item = err.to_dict()
                        item["explanation"] = expl.to_dict()
                        enriched_errors.append(item)

                    if has_errors:
                        failed_count += 1
                        status = "ERROR"
                    elif detected_errors:
                        passed_count += 1
                        status = "WARNING"
                    else:
                        passed_count += 1
                        status = "PASS"

                    file_results.append(
                        FileScanResult(
                            file_path=str(full_path),
                            relative_path=rel_path,
                            status=status,
                            error_count=len(enriched_errors),
                            errors=enriched_errors,
                        )
                    )
                except Exception as exc:
                    failed_count += 1
                    file_results.append(
                        FileScanResult(
                            file_path=str(full_path),
                            relative_path=rel_path,
                            status="ERROR",
                            error_count=1,
                            errors=[{
                                "error_type": "ReadError",
                                "message": f"Failed to read/scan file: {exc}",
                                "line": 1,
                                "column": 1,
                                "severity": "error",
                            }],
                        )
                    )

        duration = round((time.perf_counter() - start_time) * 1000, 2)
        return {
            "folder_path": str(folder),
            "total_files": len(file_results),
            "passed_files": passed_count,
            "failed_files": failed_count,
            "duration_ms": duration,
            "files": [f.to_dict() for f in file_results],
        }


# =============================================================================
# 7. SQLITE DATABASE PERSISTENCE
# =============================================================================

DB_PATH = Path(tempfile.gettempdir()) / "seds.db" if os.getenv("VERCEL") else Path(os.getenv("DATABASE_PATH", "seds.db"))


class Database:
    """SQLite database manager for SEDS."""

    @classmethod
    def get_connection(cls) -> sqlite3.Connection:
        conn = sqlite3.connect(str(DB_PATH))
        conn.row_factory = sqlite3.Row
        return conn

    @classmethod
    def init_db(cls) -> None:
        with cls.get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                """
                CREATE TABLE IF NOT EXISTS sessions (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    title TEXT NOT NULL,
                    source_code TEXT NOT NULL,
                    error_type TEXT,
                    error_line INTEGER,
                    error_message TEXT,
                    applied_fix TEXT,
                    execution_output TEXT,
                    created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
                )
                """
            )
            cursor.execute(
                """
                CREATE TABLE IF NOT EXISTS error_history (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    session_id INTEGER,
                    error_type TEXT NOT NULL,
                    error_message TEXT NOT NULL,
                    line INTEGER,
                    column INTEGER,
                    source_snippet TEXT,
                    fixed_successfully BOOLEAN DEFAULT 0,
                    provider_used TEXT,
                    created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
                    FOREIGN KEY(session_id) REFERENCES sessions(id)
                )
                """
            )
            cursor.execute(
                """
                CREATE TABLE IF NOT EXISTS project_scans (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    folder_path TEXT NOT NULL,
                    total_files INTEGER NOT NULL,
                    passed_files INTEGER NOT NULL,
                    failed_files INTEGER NOT NULL,
                    report_json TEXT NOT NULL,
                    created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
                )
                """
            )
            conn.commit()

    @classmethod
    def save_session(
        cls,
        title: str,
        source_code: str,
        error_type: Optional[str] = None,
        error_line: Optional[int] = None,
        error_message: Optional[str] = None,
        applied_fix: Optional[str] = None,
        execution_output: Optional[str] = None,
    ) -> int:
        with cls.get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                """
                INSERT INTO sessions (title, source_code, error_type, error_line, error_message, applied_fix, execution_output)
                VALUES (?, ?, ?, ?, ?, ?, ?)
                """,
                (title, source_code, error_type, error_line, error_message, applied_fix, execution_output),
            )
            conn.commit()
            return cursor.lastrowid

    @classmethod
    def log_error(
        cls,
        error_type: str,
        error_message: str,
        line: int,
        column: int = 1,
        source_snippet: str = "",
        session_id: Optional[int] = None,
        fixed_successfully: bool = False,
        provider_used: str = "local",
    ) -> int:
        with cls.get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                """
                INSERT INTO error_history (session_id, error_type, error_message, line, column, source_snippet, fixed_successfully, provider_used)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (session_id, error_type, error_message, line, column, source_snippet, 1 if fixed_successfully else 0, provider_used),
            )
            conn.commit()
            return cursor.lastrowid

    @classmethod
    def save_scan(cls, folder_path: str, total_files: int, passed_files: int, failed_files: int, report_data: Dict[str, Any]) -> int:
        with cls.get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                """
                INSERT INTO project_scans (folder_path, total_files, passed_files, failed_files, report_json)
                VALUES (?, ?, ?, ?, ?)
                """,
                (folder_path, total_files, passed_files, failed_files, json.dumps(report_data)),
            )
            conn.commit()
            return cursor.lastrowid

    @classmethod
    def get_recent_sessions(cls, limit: int = 25) -> List[Dict[str, Any]]:
        with cls.get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute("SELECT * FROM sessions ORDER BY created_at DESC LIMIT ?", (limit,))
            return [dict(row) for row in cursor.fetchall()]

    @classmethod
    def get_scan_history(cls, limit: int = 10) -> List[Dict[str, Any]]:
        with cls.get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute("SELECT id, folder_path, total_files, passed_files, failed_files, created_at FROM project_scans ORDER BY created_at DESC LIMIT ?", (limit,))
            return [dict(row) for row in cursor.fetchall()]

    @classmethod
    def get_analytics(cls) -> Dict[str, Any]:
        with cls.get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute("SELECT COUNT(*) FROM sessions")
            total_sessions = cursor.fetchone()[0]
            cursor.execute("SELECT COUNT(*) FROM error_history")
            total_errors = cursor.fetchone()[0]
            cursor.execute("SELECT COUNT(*) FROM error_history WHERE fixed_successfully = 1")
            fixed_errors = cursor.fetchone()[0]
            cursor.execute("SELECT error_type, COUNT(*) as count FROM error_history GROUP BY error_type ORDER BY count DESC LIMIT 5")
            top_errors = [dict(row) for row in cursor.fetchall()]
            return {
                "total_sessions": total_sessions,
                "total_errors_detected": total_errors,
                "fixes_applied": fixed_errors,
                "top_errors": top_errors,
            }


CATEGORY_MAP = {
    "SyntaxError": "Syntax & Parsing",
    "TabError": "Indentation & Spacing",
    "IndentationError": "Indentation & Spacing",
    "NameError": "Scope & Undefined Names",
    "TypeError": "Types & Arguments",
    "IndexError": "Sequence & Bounds",
    "KeyError": "Sequence & Bounds",
    "ZeroDivisionError": "Math & Calculations",
    "ValueError": "Math & Calculations",
    "AttributeError": "Attributes & Methods",
    "ImportError": "Modules & Imports",
    "ModuleNotFoundError": "Modules & Imports",
    "LogicalWarning": "Logical & Best Practices",
    "RuntimeError": "Runtime Exceptions",
}


FALLBACK_CHART = (
    "data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHdpZHRoPSI2MDAiIG"
    "hlaWdodD0iMzIwIj48cmVjdCB3aWR0aD0iMTAwJSIgaGVpZ2h0PSIxMDAlIiBmaWxsPSIjMWUxZTFlIi8+PHRleHQgeD0i"
    "NTAlIiB5PSI1MCUiIGRvbWluYW50LWJhc2VsaW5lPSJtaWRkbGUiIHRleHQtYW5jaG9yPSJtaWRkbGUiIGZpbGw9IiM5NGEz"
    "YjgiIGZvbnQtZmFtaWx5PSJzYW5zLXNlcmlmIiBmb250LXNpemU9IjE0Ij5DaGFydCBnZW5lcmF0aW9uIGluaXRpYWxpemlu"
    "Zy4uLjwvdGV4dD48L3N2Zz4="
)


class AnalyticsEngine:
    """Computes error analytics using Pandas & NumPy, and generates charts using Matplotlib."""

    @staticmethod
    def _style_axis(fig: Any, ax: Any, title: str) -> None:
        """Apply modern VS Code dark theme styling to Matplotlib axes."""
        if fig is None or ax is None:
            return
        fig.patch.set_facecolor("#1e1e1e")
        ax.set_facecolor("#181818")
        ax.set_title(title, color="#ffffff", fontsize=11, fontweight="bold", pad=12)
        ax.tick_params(colors="#94a3b8", labelsize=8)
        for spine in ax.spines.values():
            spine.set_color("#333333")
            spine.set_linewidth(1)
        ax.grid(True, linestyle="--", alpha=0.15, color="#ffffff")

    @staticmethod
    def _fig_to_base64(fig: Any) -> str:
        """Export Matplotlib figure to base64-encoded PNG data URL."""
        if fig is None or not HAS_ANALYTICS_LIBS or plt is None:
            return FALLBACK_CHART
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=110, bbox_inches="tight", facecolor=fig.get_facecolor(), edgecolor="none")
        plt.close(fig)
        buf.seek(0)
        b64 = base64.b64encode(buf.read()).decode("utf-8")
        return f"data:image/png;base64,{b64}"

    @classmethod
    def _create_empty_chart(cls, title: str, message: str = "No error records recorded yet.\nRun Python code in editor to generate analytics.") -> str:
        """Create an empty placeholder chart with dark theme."""
        if not HAS_ANALYTICS_LIBS or plt is None:
            return FALLBACK_CHART
        fig, ax = plt.subplots(figsize=(6, 3.2))
        cls._style_axis(fig, ax, title)
        ax.text(0.5, 0.5, message, ha="center", va="center", color="#94a3b8", fontsize=10, linespacing=1.6)
        ax.set_xticks([])
        ax.set_yticks([])
        return cls._fig_to_base64(fig)

    @classmethod
    def generate_chart_by_type(cls, df_errors: pd.DataFrame) -> str:
        """Chart 1: Errors by Type (Vertical Bar Chart)."""
        if df_errors.empty or "error_type" not in df_errors.columns:
            return cls._create_empty_chart("Errors by Type")

        type_counts = df_errors["error_type"].value_counts().head(7)
        if type_counts.empty:
            return cls._create_empty_chart("Errors by Type")

        labels = type_counts.index.tolist()
        counts = type_counts.values

        fig, ax = plt.subplots(figsize=(6.2, 3.4))
        cls._style_axis(fig, ax, "Errors by Type")

        colors = ["#38bdf8", "#60a5fa", "#818cf8", "#a78bfa", "#c084fc", "#e879f9", "#f472b6"][: len(labels)]
        bars = ax.bar(labels, counts, color=colors, width=0.55, edgecolor="#2d2d2d", linewidth=1)

        # Numerical labels above bars
        for bar in bars:
            height = bar.get_height()
            ax.annotate(
                f"{int(height)}",
                xy=(bar.get_x() + bar.get_width() / 2, height),
                xytext=(0, 3),
                textcoords="offset points",
                ha="center",
                va="bottom",
                color="#e2e8f0",
                fontsize=8,
                fontweight="bold",
            )

        ax.set_ylabel("Occurrences", color="#94a3b8", fontsize=9)
        ax.set_xticks(range(len(labels)))
        ax.set_xticklabels(labels, rotation=20, ha="right", color="#e2e8f0", fontsize=8)
        max_y = int(np.max(counts)) if len(counts) > 0 else 5
        ax.set_ylim(0, max_y * 1.25 + 1)

        return cls._fig_to_base64(fig)

    @classmethod
    def generate_chart_fixed_vs_unresolved(cls, df_errors: pd.DataFrame) -> str:
        """Chart 2: Fixed vs. Unresolved Errors (Donut Chart)."""
        if df_errors.empty or "fixed_successfully" not in df_errors.columns:
            return cls._create_empty_chart("Fixed vs. Unresolved Errors")

        fixed = int(np.sum(df_errors["fixed_successfully"] == 1))
        unresolved = int(np.sum(df_errors["fixed_successfully"] != 1))
        total = fixed + unresolved

        if total == 0:
            return cls._create_empty_chart("Fixed vs. Unresolved Errors")

        fig, ax = plt.subplots(figsize=(6.2, 3.4))
        fig.patch.set_facecolor("#1e1e1e")
        ax.set_facecolor("#181818")
        ax.set_title("Fixed vs. Unresolved Errors", color="#ffffff", fontsize=11, fontweight="bold", pad=12)

        data = [fixed, unresolved]
        labels = [f"Fixed ({fixed})", f"Unresolved ({unresolved})"]
        colors = ["#22c55e", "#ef4444"]

        wedges, texts, autotexts = ax.pie(
            data,
            labels=labels,
            colors=colors,
            autopct="%1.1f%%",
            pctdistance=0.75,
            startangle=140,
            textprops=dict(color="#e2e8f0", fontsize=8),
            wedgeprops=dict(width=0.48, edgecolor="#1e1e1e", linewidth=2),
        )

        for autotext in autotexts:
            autotext.set_color("#ffffff")
            autotext.set_fontweight("bold")
            autotext.set_fontsize(8)

        # Center summary badge
        pct_fixed = np.round((fixed / total) * 100, 1)
        ax.text(
            0,
            0,
            f"{pct_fixed}%\nResolved",
            ha="center",
            va="center",
            color="#ffffff",
            fontsize=10,
            fontweight="bold",
        )

        return cls._fig_to_base64(fig)

    @classmethod
    def generate_chart_timeline(cls, df_errors: pd.DataFrame, df_sessions: Optional[pd.DataFrame] = None) -> str:
        """Chart 3: Error History Over Time (Time Series Chart)."""
        if df_errors.empty or "created_at" not in df_errors.columns:
            return cls._create_empty_chart("Error History Over Time")

        df = df_errors.copy()
        df["dt"] = pd.to_datetime(df["created_at"], errors="coerce")
        df = df.dropna(subset=["dt"]).sort_values("dt")

        if df.empty:
            return cls._create_empty_chart("Error History Over Time")

        # Group by day if spanning days, or by hour/index if single day
        df["date_str"] = df["dt"].dt.strftime("%b %d")
        timeline_series = df.groupby("date_str", sort=False).size()

        if len(timeline_series) < 2:
            # Fallback to cumulative sequence of recent events
            x_vals = [f"#{i+1}" for i in range(min(15, len(df)))]
            y_vals = np.arange(1, len(x_vals) + 1)
        else:
            x_vals = timeline_series.index.tolist()
            y_vals = np.array(timeline_series.values)

        fig, ax = plt.subplots(figsize=(6.2, 3.4))
        cls._style_axis(fig, ax, "Error History Over Time")

        ax.plot(x_vals, y_vals, color="#38bdf8", marker="o", markersize=5, linewidth=2, label="Detected Errors")
        ax.fill_between(range(len(x_vals)), y_vals, color="#38bdf8", alpha=0.18)

        ax.set_ylabel("Error Count", color="#94a3b8", fontsize=9)
        ax.set_xticks(range(len(x_vals)))
        ax.set_xticklabels(x_vals, rotation=25, ha="right", color="#e2e8f0", fontsize=8)

        max_y = int(np.max(y_vals)) if len(y_vals) > 0 else 5
        ax.set_ylim(0, max_y * 1.3 + 1)

        return cls._fig_to_base64(fig)

    @classmethod
    def generate_chart_categories(cls, df_errors: pd.DataFrame) -> str:
        """Chart 4: Most Common Error Categories (Horizontal Bar Chart)."""
        if df_errors.empty or "error_type" not in df_errors.columns:
            return cls._create_empty_chart("Most Common Error Categories")

        df = df_errors.copy()
        df["category"] = df["error_type"].map(CATEGORY_MAP).fillna("Other Exceptions")

        cat_counts = df["category"].value_counts().sort_values(ascending=True)
        if cat_counts.empty:
            return cls._create_empty_chart("Most Common Error Categories")

        categories = cat_counts.index.tolist()
        counts = cat_counts.values

        fig, ax = plt.subplots(figsize=(6.2, 3.4))
        cls._style_axis(fig, ax, "Most Common Error Categories")

        palette = ["#f59e0b", "#3b82f6", "#10b981", "#ec4899", "#8b5cf6", "#06b6d4"]
        colors = [palette[i % len(palette)] for i in range(len(categories))]

        bars = ax.barh(categories, counts, color=colors, height=0.55, edgecolor="#2d2d2d", linewidth=1)

        for bar in bars:
            width = bar.get_width()
            ax.annotate(
                f" {int(width)}",
                xy=(width, bar.get_y() + bar.get_height() / 2),
                xytext=(3, 0),
                textcoords="offset points",
                ha="left",
                va="center",
                color="#e2e8f0",
                fontsize=8,
                fontweight="bold",
            )

        ax.set_xlabel("Count", color="#94a3b8", fontsize=9)
        ax.set_yticks(range(len(categories)))
        ax.set_yticklabels(categories, color="#e2e8f0", fontsize=8)
        max_x = int(np.max(counts)) if len(counts) > 0 else 5
        ax.set_xlim(0, max_x * 1.25 + 1)

        return cls._fig_to_base64(fig)

    @classmethod
    def generate_analytics_report(cls) -> Dict[str, Any]:
        """Aggregate data with Pandas, compute metrics with NumPy, and render Matplotlib charts."""
        if not HAS_ANALYTICS_LIBS or pd is None:
            with Database.get_connection() as conn:
                cur = conn.cursor()
                try:
                    cur.execute("SELECT COUNT(*) FROM sessions")
                    total_sessions = cur.fetchone()[0]
                except Exception:
                    total_sessions = 0
                try:
                    cur.execute("SELECT COUNT(*) FROM error_history")
                    total_errors = cur.fetchone()[0]
                except Exception:
                    total_errors = 0
                try:
                    cur.execute("SELECT COUNT(*) FROM error_history WHERE fixed_successfully = 1")
                    fixed_errors = cur.fetchone()[0]
                except Exception:
                    fixed_errors = 0
            unresolved = total_errors - fixed_errors
            fix_rate = round((fixed_errors / total_errors) * 100, 1) if total_errors > 0 else 0.0
            return {
                "metrics": {
                    "total_sessions": total_sessions,
                    "total_errors": total_errors,
                    "fixed_errors": fixed_errors,
                    "unresolved_errors": unresolved,
                    "fix_rate_percent": fix_rate,
                    "avg_errors_per_session": round(total_errors / max(1, total_sessions), 2),
                },
                "charts": {
                    "by_type": FALLBACK_CHART,
                    "fixed_vs_unresolved": FALLBACK_CHART,
                    "timeline": FALLBACK_CHART,
                    "categories": FALLBACK_CHART,
                },
                "top_errors": [],
                "top_categories": [],
            }

        with Database.get_connection() as conn:
            try:
                df_errors = pd.read_sql_query("SELECT * FROM error_history", conn)
            except Exception:
                df_errors = pd.DataFrame()

            try:
                df_sessions = pd.read_sql_query("SELECT * FROM sessions", conn)
            except Exception:
                df_sessions = pd.DataFrame()

        total_sessions = int(len(df_sessions))
        total_errors = int(len(df_errors))

        if not df_errors.empty:
            fixed_errors = int(np.sum(df_errors["fixed_successfully"] == 1))
            unresolved_errors = int(total_errors - fixed_errors)
            fix_rate_percent = float(np.round((fixed_errors / total_errors) * 100, 1)) if total_errors > 0 else 0.0

            # Error types breakdown
            type_counts = df_errors["error_type"].value_counts()
            top_errors = [
                {"error_type": str(k), "count": int(v), "percent": float(np.round((v / total_errors) * 100, 1))}
                for k, v in type_counts.head(6).items()
            ]

            # Category breakdown
            df_temp = df_errors.copy()
            df_temp["category"] = df_temp["error_type"].map(CATEGORY_MAP).fillna("Other Exceptions")
            cat_counts = df_temp["category"].value_counts()
            top_categories = [
                {"category": str(k), "count": int(v), "percent": float(np.round((v / total_errors) * 100, 1))}
                for k, v in cat_counts.items()
            ]

            # Average errors per session
            avg_errors_per_session = float(np.round(total_errors / max(1, total_sessions), 2))
        else:
            fixed_errors = 0
            unresolved_errors = 0
            fix_rate_percent = 0.0
            top_errors = []
            top_categories = []
            avg_errors_per_session = 0.0

        # Generate Matplotlib chart figures (base64 data URLs)
        chart_by_type = cls.generate_chart_by_type(df_errors)
        chart_fixed_vs_unresolved = cls.generate_chart_fixed_vs_unresolved(df_errors)
        chart_timeline = cls.generate_chart_timeline(df_errors, df_sessions)
        chart_categories = cls.generate_chart_categories(df_errors)

        return {
            "metrics": {
                "total_sessions": total_sessions,
                "total_errors": total_errors,
                "fixed_errors": fixed_errors,
                "unresolved_errors": unresolved_errors,
                "fix_rate_percent": fix_rate_percent,
                "avg_errors_per_session": avg_errors_per_session,
            },
            "top_errors": top_errors,
            "top_categories": top_categories,
            "charts": {
                "by_type": chart_by_type,
                "fixed_vs_unresolved": chart_fixed_vs_unresolved,
                "timeline": chart_timeline,
                "categories": chart_categories,
            },
        }




# =============================================================================
# 8. EMBEDDED WEB USER INTERFACE (HTML, CSS, JS)
# =============================================================================

HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>Smart Error Detection System (SEDS)</title>
  <link rel="stylesheet" href="style.css">
  <link rel="preconnect" href="https://fonts.googleapis.com">
  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
  <link href="https://fonts.googleapis.com/css2?family=Fira+Code:wght@400;500;600&family=Inter:wght@400;500;600;700&display=swap" rel="stylesheet">
</head>
<body class="vscode-dark">

  <!-- TOP HEADER / APP BAR -->
  <header class="app-header">
    <div class="header-left">
      <div class="logo-group">
        <svg class="logo-icon" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2">
          <path d="M12 2L2 7l10 5 10-5-10-5zM2 17l10 5 10-5M2 12l10 5 10-5"/>
        </svg>
        <div class="title-group">
          <h1>Smart Error Detection System <span class="badge-tag">SEDS 2.0</span></h1>
          <span class="tagline">Detect. Fix. Run. Automatically.</span>
        </div>
      </div>
    </div>

    <div class="header-center">
      <div id="statusBar" class="status-pill status-ready">
        <span class="status-dot"></span>
        <span id="statusText">System Ready</span>
      </div>
    </div>

    <div class="header-right">
      <!-- AI Consent and Provider Control -->
      <div class="ai-controls">
        <label class="toggle-control" title="Enable AI-powered explanations & repairs (OpenAI/Gemini)">
          <input type="checkbox" id="aiConsentToggle">
          <span class="slider round"></span>
          <span class="toggle-label">AI Cloud Assist</span>
        </label>
        <select id="aiProviderSelect" class="select-control" title="Select AI Provider">
          <option value="auto">Auto (OpenAI / Gemini / Local)</option>
          <option value="openai">OpenAI (GPT-4o-mini)</option>
          <option value="gemini">Google Gemini</option>
          <option value="local">Offline Heuristic (No API)</option>
        </select>
      </div>

      <button id="btnApiConfig" class="btn btn-secondary btn-sm" title="Configure Backend API URL (for Render/Vercel)">
        <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><path d="M18 10h-1.26A8 8 0 1 0 9 20h9a5 5 0 0 0 0-10z"/></svg>
        API Server
      </button>

      <button id="btnHeaderHistory" class="btn btn-secondary btn-sm" title="View Debugging History & Stats">
        <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><circle cx="12" cy="12" r="10"/><polyline points="12 6 12 12 16 14"/></svg>
        History
      </button>
    </div>
  </header>

  <!-- MAIN WORKSPACE -->
  <div class="workspace-container">
    
    <!-- LEFT PANEL: CODE EDITOR & TOOLBAR -->
    <section class="panel left-panel">
      <div class="panel-header">
        <div class="panel-title">
          <svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2"><polyline points="16 18 22 12 16 6"/><polyline points="8 6 2 12 8 18"/></svg>
          Python Code Editor
          <span id="currentFileName" class="file-name-tag">untitled.py</span>
        </div>
        <div class="editor-quick-info">
          <span id="cursorPos">Ln 1, Col 1</span>
        </div>
      </div>

      <!-- Left Action Toolbar -->
      <div class="toolbar">
        <button id="btnRun" class="btn btn-primary" title="Execute Python Code (Ctrl+Enter)">
          <svg viewBox="0 0 24 24" width="14" height="14" fill="currentColor"><polygon points="5 3 19 12 5 21 5 3"/></svg>
          Run Code
        </button>
        <button id="btnOpenFile" class="btn btn-dark" title="Open Python File">
          <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><path d="M22 19a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h5l2 3h9a2 2 0 0 1 2 2z"/></svg>
          Open
        </button>
        <input type="file" id="fileInput" accept=".py,.txt" style="display: none;">
        <button id="btnSaveFile" class="btn btn-dark" title="Save File to Disk">
          <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2z"/><polyline points="17 21 17 13 7 13 7 21"/><polyline points="7 3 7 8 15 8"/></svg>
          Save
        </button>
        <button id="btnClear" class="btn btn-dark" title="Clear Editor">
          <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><polyline points="3 6 5 6 21 6"/><path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"/></svg>
          Clear
        </button>
        <button id="btnScanProject" class="btn btn-purple" title="Scan Directory for Python Errors">
          <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><path d="M21 16V8a2 2 0 0 0-1-1.73l-7-4a2 2 0 0 0-2 0l-7 4A2 2 0 0 0 3 8v8a2 2 0 0 0 1 1.73l7 4a2 2 0 0 0 2 0l7-4A2 2 0 0 0 21 16z"/></svg>
          Scan Project
        </button>
        <button id="btnUndoFix" class="btn btn-dark" title="Undo Last Applied Fix" disabled>
          <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><path d="M3 7v6h6"/><path d="M21 17a9 9 0 0 0-9-9 9 9 0 0 0-6 2.3L3 13"/></svg>
          Undo Fix
        </button>
      </div>

      <!-- Editor Container with synchronized line numbers and real-time highlight overlay -->
      <div class="editor-wrapper">
        <div id="lineNumbers" class="line-numbers">1</div>
        <div class="editor-area-container">
          <div id="editorHighlightOverlay" class="editor-highlight-overlay" aria-hidden="true"></div>
          <textarea id="codeEditor" spellcheck="false" placeholder="Type or paste your Python code here...">numbers = [10, 20, 30
print(numbers)</textarea>
          <div id="editorErrorTooltip" class="editor-error-tooltip" style="display: none;"></div>
        </div>
      </div>

      <!-- Editor Footer Status -->
      <div class="editor-footer">
        <span id="footerLines">2 lines</span>
        <span>Python 3.13</span>
        <span>UTF-8</span>
        <span>Spaces: 4</span>
      </div>
    </section>

    <!-- RIGHT PANEL: AI ERROR EXPLANATION & AUTO FIX -->
    <section class="panel right-panel">
      
      <!-- Upper Section: AI Error Explanation -->
      <div class="panel-section explanation-section">
        <div class="panel-header">
          <div class="panel-title">
            <svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2"><circle cx="12" cy="12" r="10"/><line x1="12" y1="8" x2="12" y2="12"/><line x1="12" y1="16" x2="12.01" y2="16"/></svg>
            AI Error Explanation
          </div>
          <div class="error-badges">
            <span id="badgeErrorType" class="badge badge-error">SyntaxError</span>
            <span id="badgeLine" class="badge badge-neutral">Line 1</span>
            <span id="badgeCol" class="badge badge-neutral">Col 22</span>
            <span id="badgeProvider" class="badge badge-provider">Local Engine</span>
          </div>
        </div>

        <div id="explanationContainer" class="explanation-card">
          <!-- 7-point explanation structure -->
          <div class="expl-item">
            <div class="expl-label">1. What is the error?</div>
            <div id="explWhat" class="expl-value">Missing closing square bracket ']' on line 1.</div>
          </div>
          <div class="expl-item">
            <div class="expl-label">2. Where did it start?</div>
            <div id="explWhere" class="expl-value">Line 1, Column 11 at opening list '['.</div>
          </div>
          <div class="expl-item">
            <div class="expl-label">3. Why did it happen?</div>
            <div id="explWhy" class="expl-value">Python requires every opened delimiter '[]', '()', or '{}' to have a matching closing delimiter.</div>
          </div>
          <div class="expl-item">
            <div class="expl-label">4. Root Cause Analysis</div>
            <div id="explCause" class="expl-value">The list declaration on line 1 was not terminated before the newline.</div>
          </div>
          <div class="expl-item">
            <div class="expl-label">5. Affected Code</div>
            <div id="explAffected" class="expl-value code-snippet">numbers = [10, 20, 30</div>
          </div>
          <div class="expl-item">
            <div class="expl-label">6. How to fix it</div>
            <div id="explHow" class="expl-value">Append a closing square bracket ']' at the end of the numbers array on line 1.</div>
          </div>
        </div>
      </div>

      <!-- Lower Section: AI Suggested Fix & Diff -->
      <div class="panel-section fix-section">
        <div class="panel-header">
          <div class="panel-title">
            <svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2"><path d="M14.7 6.3a1 1 0 0 0 0 1.4l1.6 1.6a1 1 0 0 0 1.4 0l3.77-3.77a6 6 0 0 1-7.94 7.94l-6.91 6.91a2.12 2.12 0 0 1-3-3l6.91-6.91a6 6 0 0 1 7.94-7.94l-3.76 3.76z"/></svg>
            AI Suggested Fix & Code Diff
          </div>
          <div class="fix-actions">
            <button id="btnApplyFix" class="btn btn-success btn-sm">
              <svg viewBox="0 0 24 24" width="12" height="12" fill="none" stroke="currentColor" stroke-width="2"><polyline points="20 6 9 17 4 12"/></svg>
              Apply Fix
            </button>
            <button id="btnApplyAndRun" class="btn btn-accent btn-sm">
              <svg viewBox="0 0 24 24" width="12" height="12" fill="currentColor"><polygon points="5 3 19 12 5 21 5 3"/></svg>
              Apply and Run
            </button>
          </div>
        </div>

        <div class="diff-view-container">
          <div class="diff-tabs">
            <button class="diff-tab active" data-tab="preview">Fixed Code Preview</button>
            <button class="diff-tab" data-tab="unified">Unified Diff</button>
          </div>
          <div id="fixPreviewTab" class="diff-tab-content active">
            <pre id="fixedCodeDisplay" class="code-block">numbers = [10, 20, 30]
print(numbers)</pre>
          </div>
          <div id="fixDiffTab" class="diff-tab-content">
            <pre id="unifiedDiffDisplay" class="code-block diff-block">--- Original Code
+++ Suggested Fix
@@ -1,2 +1,2 @@
-numbers = [10, 20, 30
+numbers = [10, 20, 30]
 print(numbers)</pre>
          </div>
        </div>

        <div id="fixNotice" class="fix-validation-notice">
          <span class="notice-icon">✓</span>
          <span id="fixNoticeText">Candidate fix passed AST compilation and syntax validation.</span>
        </div>
      </div>
    </section>
  </div>

  <!-- BOTTOM PANEL: TERMINAL, LOGS, SCANNER, HISTORY -->
  <section class="bottom-panel">
    <div class="tab-bar">
      <button class="tab-btn active" data-bottom-tab="terminal">
        <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><polyline points="4 17 10 11 4 5"/><line x1="12" y1="19" x2="20" y2="19"/></svg>
        Terminal Output
      </button>
      <button class="tab-btn" data-bottom-tab="diagnostics">
        <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/></svg>
        Execution Status & Sandbox
      </button>
      <button class="tab-btn" data-bottom-tab="scanner">
        <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><path d="M22 19a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h5l2 3h9a2 2 0 0 1 2 2z"/></svg>
        Project Scan Report <span id="scannerCountBadge" class="tab-badge" style="display: none;">0</span>
      </button>
      <button class="tab-btn" data-bottom-tab="history">
        <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><line x1="18" y1="20" x2="18" y2="10"/><line x1="12" y1="20" x2="12" y2="4"/><line x1="6" y1="20" x2="6" y2="14"/></svg>
        Analytics Dashboard & History
      </button>

      <div class="bottom-panel-stats">
        <span id="bottomExecTime">Time: -- ms</span>
        <span id="bottomExitCode">Exit: --</span>
      </div>
    </div>

    <div class="tab-content-area">
      <!-- 1. Terminal Output Tab -->
      <div id="tabTerminal" class="bottom-tab-content active">
        <div id="terminalOutput" class="terminal-view">
          <div class="terminal-line system-line">[SEDS Terminal] System initialized. Write Python code and click 'Run Code' or press Ctrl+Enter.</div>
        </div>
      </div>

      <!-- 2. Execution Status & Sandbox Tab -->
      <div id="tabDiagnostics" class="bottom-tab-content">
        <div class="diagnostics-grid">
          <div class="diag-card">
            <h4>Sandbox Architecture</h4>
            <p><strong>Mode:</strong> <span id="diagMode">Restricted Subprocess Isolated Worker</span></p>
            <p><strong>Environment:</strong> Scrubbed (API keys, secrets & credentials filtered out)</p>
            <p><strong>Timeout watchdog:</strong> 5.0 seconds maximum runtime</p>
            <p><strong>Output buffer cap:</strong> 64 KB</p>
          </div>
          <div class="diag-card">
            <h4>Process Information</h4>
            <p><strong>Exit Code:</strong> <span id="diagExitCode">0</span></p>
            <p><strong>Duration:</strong> <span id="diagDuration">0 ms</span></p>
            <p><strong>Status:</strong> <span id="diagStatus">Clean</span></p>
          </div>
          <div class="diag-card">
            <h4>Security Disclosures</h4>
            <p class="security-text" id="diagNotice">SEDS executes scripts in disposable directories with isolated environment variables. Host filesystem secrets are not exposed to running code.</p>
          </div>
        </div>
      </div>

      <!-- 3. Project Scan Report Tab -->
      <div id="tabScanner" class="bottom-tab-content">
        <div class="scanner-controls">
          <input type="text" id="scanFolderInput" class="input-control" placeholder="Enter full project directory path (e.g. C:\Users\DELL\Downloads\SEDS_package)">
          <button id="btnStartScan" class="btn btn-purple">
            <svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2"><circle cx="11" cy="11" r="8"/><line x1="21" y1="21" x2="16.65" y2="16.65"/></svg>
            Scan Folder
          </button>
        </div>

        <div id="scanSummaryBar" class="scan-summary-bar" style="display: none;">
          <div class="scan-stat-card">Total Files: <strong id="scanTotalFiles">0</strong></div>
          <div class="scan-stat-card stat-success">Passed: <strong id="scanPassedFiles">0</strong></div>
          <div class="scan-stat-card stat-error">Failed: <strong id="scanFailedFiles">0</strong></div>
          <div class="scan-stat-card">Duration: <strong id="scanDuration">0 ms</strong></div>
        </div>

        <div id="scanResultsList" class="scan-results-list">
          <div class="empty-state">No project scan performed yet. Enter a path above to inspect all Python files.</div>
        </div>
      </div>

      <!-- 4. Session History & Analytics Dashboard Tab (Pandas + NumPy + Matplotlib) -->
      <div id="tabHistory" class="bottom-tab-content">
        <!-- Analytics Dashboard Header -->
        <div class="analytics-header">
          <div class="analytics-header-title">
            <svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2"><line x1="18" y1="20" x2="18" y2="10"/><line x1="12" y1="20" x2="12" y2="4"/><line x1="6" y1="20" x2="6" y2="14"/></svg>
            Error Intelligence & Analytics Dashboard
            <span class="analytics-tag">Pandas + NumPy + Matplotlib</span>
          </div>
          <div class="analytics-header-actions">
            <span id="analyticsLastUpdated" class="analytics-time">Updated: Just now</span>
            <button id="btnRefreshAnalytics" class="btn btn-dark btn-sm" title="Refresh Analytics & Visual Charts">
              <svg viewBox="0 0 24 24" width="12" height="12" fill="none" stroke="currentColor" stroke-width="2"><polyline points="23 4 23 10 17 10"/><polyline points="1 20 1 14 7 14"/><path d="M3.51 9a9 9 0 0 1 14.85-3.36L23 10M1 14l4.64 4.36A9 9 0 0 0 20.49 15"/></svg>
              Refresh Charts
            </button>
          </div>
        </div>

        <!-- Numerical KPI Metrics (NumPy & Pandas calculations) -->
        <div class="analytics-kpi-grid">
          <div class="kpi-card">
            <div class="kpi-label">Total Errors</div>
            <div id="statTotalErrors" class="kpi-value kpi-red">0</div>
            <div class="kpi-sub">Lifetime detected</div>
          </div>
          <div class="kpi-card">
            <div class="kpi-label">Fixed Errors</div>
            <div id="statFixedErrors" class="kpi-value kpi-green">0</div>
            <div class="kpi-sub">Auto-repaired</div>
          </div>
          <div class="kpi-card">
            <div class="kpi-label">Unresolved</div>
            <div id="statUnresolvedErrors" class="kpi-value kpi-amber">0</div>
            <div class="kpi-sub">Manual fix needed</div>
          </div>
          <div class="kpi-card">
            <div class="kpi-label">Fix Success Rate</div>
            <div id="statFixRate" class="kpi-value kpi-blue">0%</div>
            <div class="kpi-sub">Repair ratio</div>
          </div>
          <div class="kpi-card">
            <div class="kpi-label">Total Sessions</div>
            <div id="statTotalSessions" class="kpi-value">0</div>
            <div class="kpi-sub">Execution runs</div>
          </div>
          <div class="kpi-card">
            <div class="kpi-label">Avg Errors / Run</div>
            <div id="statAvgErrors" class="kpi-value">0.0</div>
            <div class="kpi-sub">Mean frequency</div>
          </div>
        </div>

        <!-- Matplotlib Generated Charts Grid (2x2) -->
        <div class="analytics-charts-grid">
          <div class="chart-card">
            <div class="chart-card-header">
              <span class="chart-title">📊 Errors by Type</span>
              <span class="chart-badge">Matplotlib Bar Chart</span>
            </div>
            <div class="chart-img-container">
              <img id="chartImgByType" class="analytics-chart-img" alt="Errors by Type Chart" src="" />
            </div>
          </div>
          <div class="chart-card">
            <div class="chart-card-header">
              <span class="chart-title">🍩 Fixed vs. Unresolved Errors</span>
              <span class="chart-badge">Matplotlib Donut Chart</span>
            </div>
            <div class="chart-img-container">
              <img id="chartImgFixedVsUnresolved" class="analytics-chart-img" alt="Fixed vs Unresolved Chart" src="" />
            </div>
          </div>
          <div class="chart-card">
            <div class="chart-card-header">
              <span class="chart-title">📈 Error History Over Time</span>
              <span class="chart-badge">Matplotlib Timeline</span>
            </div>
            <div class="chart-img-container">
              <img id="chartImgTimeline" class="analytics-chart-img" alt="Error History Timeline Chart" src="" />
            </div>
          </div>
          <div class="chart-card">
            <div class="chart-card-header">
              <span class="chart-title">🏷️ Most Common Error Categories</span>
              <span class="chart-badge">Pandas Categorical</span>
            </div>
            <div class="chart-img-container">
              <img id="chartImgCategories" class="analytics-chart-img" alt="Error Categories Chart" src="" />
            </div>
          </div>
        </div>

        <!-- Detailed Breakdown & Sessions List -->
        <div class="history-grid" style="margin-top: 14px;">
          <div class="history-list-section">
            <h4>Recent Debugging Sessions (Click to load into editor)</h4>
            <div id="sessionsList" class="history-list">
              <div class="empty-state">No previous sessions recorded.</div>
            </div>
          </div>
          <div class="analytics-section">
            <h4>Error Type & Category Statistics</h4>
            <div id="analyticsStats" class="analytics-card">
              <h5>Top Detected Error Types</h5>
              <ul id="statTopErrorsList" class="top-errors-list"></ul>
              <h5 style="margin-top: 10px;">Error Categories Breakdown</h5>
              <ul id="statCategoriesList" class="top-errors-list" style="color: #60a5fa;"></ul>
            </div>
          </div>
        </div>
      </div>
    </div>
  </section>

  <!-- MODAL: PROJECT SCANNER MODAL -->
  <div id="modalScan" class="modal-overlay" style="display: none;">
    <div class="modal-content">
      <div class="modal-header">
        <h3>Scan Python Project</h3>
        <button id="btnCloseModal" class="btn-close">&times;</button>
      </div>
      <div class="modal-body">
        <p>Enter the local path to the Python project folder you wish to inspect:</p>
        <input type="text" id="modalScanInput" class="input-control modal-input" placeholder="C:\Path\To\Python\Project">
      </div>
      <div class="modal-footer">
        <button id="btnModalCancel" class="btn btn-secondary">Cancel</button>
        <button id="btnModalRunScan" class="btn btn-purple">Run Scan</button>
      </div>
    </div>
  </div>

  <script src="script.js"></script>
</body>
</html>
"""

CSS_STYLES = r"""
/* SEDS VS Code Dark Theme Stylesheet */

:root {
  --bg-dark: #1e1e1e;
  --bg-editor: #181818;
  --panel-bg: #252526;
  --header-bg: #141414;
  --border-color: #383838;
  --text-primary: #cccccc;
  --text-bright: #ffffff;
  --text-muted: #858585;
  --text-code: #d4d4d4;
  --accent-blue: #0e639c;
  --accent-blue-hover: #1177bb;
  --success-green: #16a34a;
  --success-green-hover: #22c55e;
  --warning-orange: #f59e0b;
  --danger-red: #ef4444;
  --danger-bg: rgba(239, 68, 68, 0.15);
  --purple-accent: #7c3aed;
  --purple-accent-hover: #8b5cf6;
  --terminal-bg: #0c0c0c;
  --terminal-fg: #00ff66;
  --font-ui: 'Inter', -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
  --font-code: 'Fira Code', 'Consolas', 'Courier New', monospace;
}

* {
  box-sizing: border-box;
  margin: 0;
  padding: 0;
}

body {
  font-family: var(--font-ui);
  background-color: var(--bg-dark);
  color: var(--text-primary);
  height: 100vh;
  display: flex;
  flex-direction: column;
  overflow: hidden;
  user-select: none;
}

/* APP HEADER */
.app-header {
  height: 50px;
  background-color: var(--header-bg);
  border-bottom: 1px solid var(--border-color);
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0 16px;
  flex-shrink: 0;
}

.header-left .logo-group {
  display: flex;
  align-items: center;
  gap: 10px;
}

.logo-icon {
  width: 24px;
  height: 24px;
  color: #38bdf8;
}

.title-group h1 {
  font-size: 14px;
  font-weight: 700;
  color: var(--text-bright);
  display: flex;
  align-items: center;
  gap: 8px;
}

.badge-tag {
  font-size: 10px;
  background-color: #3b82f6;
  color: #ffffff;
  padding: 2px 6px;
  border-radius: 4px;
  font-weight: 600;
  letter-spacing: 0.5px;
}

.tagline {
  font-size: 11px;
  color: var(--text-muted);
}

.header-center {
  display: flex;
  align-items: center;
}

.status-pill {
  display: flex;
  align-items: center;
  gap: 8px;
  font-size: 12px;
  font-weight: 500;
  padding: 4px 12px;
  border-radius: 12px;
  background-color: rgba(255, 255, 255, 0.05);
  border: 1px solid var(--border-color);
}

.status-dot {
  width: 8px;
  height: 8px;
  border-radius: 50%;
  background-color: var(--success-green);
}

.status-pill.status-ready .status-dot { background-color: var(--success-green); }
.status-pill.status-running .status-dot { background-color: #38bdf8; animation: pulse 1s infinite; }
.status-pill.status-error .status-dot { background-color: var(--danger-red); }

@keyframes pulse {
  0%, 100% { opacity: 1; transform: scale(1); }
  50% { opacity: 0.4; transform: scale(1.2); }
}

.header-right {
  display: flex;
  align-items: center;
  gap: 14px;
}

.ai-controls {
  display: flex;
  align-items: center;
  gap: 10px;
  background-color: rgba(255, 255, 255, 0.03);
  padding: 3px 8px;
  border-radius: 6px;
  border: 1px solid var(--border-color);
}

.toggle-control {
  position: relative;
  display: inline-flex;
  align-items: center;
  gap: 8px;
  cursor: pointer;
  font-size: 12px;
  color: var(--text-bright);
}

.toggle-control input {
  opacity: 0;
  width: 0;
  height: 0;
}

.slider {
  position: relative;
  width: 28px;
  height: 16px;
  background-color: #4b5563;
  transition: 0.2s;
  border-radius: 16px;
}

.slider:before {
  position: absolute;
  content: "";
  height: 12px;
  width: 12px;
  left: 2px;
  bottom: 2px;
  background-color: white;
  transition: 0.2s;
  border-radius: 50%;
}

input:checked + .slider {
  background-color: var(--purple-accent);
}

input:checked + .slider:before {
  transform: translateX(12px);
}

.select-control {
  background-color: #2d2d2d;
  color: var(--text-bright);
  border: 1px solid var(--border-color);
  border-radius: 4px;
  padding: 3px 8px;
  font-size: 11px;
  outline: none;
}

/* BUTTONS */
.btn {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 6px 12px;
  border-radius: 4px;
  border: 1px solid transparent;
  font-size: 12px;
  font-weight: 500;
  cursor: pointer;
  transition: background 0.15s, border-color 0.15s;
  outline: none;
  font-family: var(--font-ui);
}

.btn-sm {
  padding: 4px 8px;
  font-size: 11px;
}

.btn-primary {
  background-color: var(--accent-blue);
  color: white;
}
.btn-primary:hover { background-color: var(--accent-blue-hover); }

.btn-dark {
  background-color: #333333;
  color: var(--text-bright);
}
.btn-dark:hover { background-color: #444444; }

.btn-purple {
  background-color: var(--purple-accent);
  color: white;
}
.btn-purple:hover { background-color: var(--purple-accent-hover); }

.btn-success {
  background-color: var(--success-green);
  color: white;
}
.btn-success:hover { background-color: var(--success-green-hover); }

.btn-accent {
  background: linear-gradient(135deg, #16a34a, #0e639c);
  color: white;
}
.btn-accent:hover { opacity: 0.9; }

.btn:disabled {
  opacity: 0.4;
  cursor: not-allowed;
}

/* MAIN WORKSPACE SPLIT */
.workspace-container {
  display: grid;
  grid-template-columns: 1fr 1fr;
  flex: 1;
  min-height: 0;
  background-color: var(--bg-dark);
}

.panel {
  display: flex;
  flex-direction: column;
  min-height: 0;
  overflow: hidden;
}

.left-panel {
  border-right: 1px solid var(--border-color);
}

.panel-header {
  height: 38px;
  background-color: var(--panel-bg);
  border-bottom: 1px solid var(--border-color);
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0 12px;
  flex-shrink: 0;
}

.panel-title {
  font-size: 12px;
  font-weight: 600;
  color: var(--text-bright);
  display: flex;
  align-items: center;
  gap: 8px;
  text-transform: uppercase;
  letter-spacing: 0.5px;
}

.file-name-tag {
  text-transform: none;
  font-weight: 400;
  color: #9cdcfe;
  background-color: rgba(156, 220, 254, 0.1);
  padding: 2px 6px;
  border-radius: 3px;
  font-size: 11px;
}

.toolbar {
  height: 42px;
  background-color: #1f1f1f;
  border-bottom: 1px solid var(--border-color);
  display: flex;
  align-items: center;
  gap: 8px;
  padding: 0 10px;
  flex-shrink: 0;
}

/* EDITOR WRAPPER & LINE NUMBERS */
.editor-wrapper {
  display: flex;
  flex: 1;
  min-height: 0;
  background-color: var(--bg-editor);
  overflow: hidden;
  position: relative;
}

.line-numbers {
  width: 48px;
  background-color: #1e1e1e;
  border-right: 1px solid #2d2d2d;
  color: var(--text-muted);
  font-family: var(--font-code);
  font-size: 13px;
  line-height: 20px;
  text-align: right;
  padding: 10px 6px 10px 0;
  user-select: none;
  overflow: hidden;
  white-space: pre;
  box-sizing: border-box;
  flex-shrink: 0;
}

.line-numbers .gutter-line {
  height: 20px;
  line-height: 20px;
  display: block;
  padding-right: 6px;
  box-sizing: border-box;
}

.line-numbers .gutter-line.error-marker {
  color: #ff5555 !important;
  font-weight: 700;
  background: rgba(255, 85, 85, 0.22);
  border-left: 3px solid #ff5555;
  padding-left: 3px;
  cursor: pointer;
}

.editor-area-container {
  position: relative;
  flex: 1;
  min-height: 0;
  height: 100%;
  overflow: hidden;
  background-color: var(--bg-editor);
}

.editor-highlight-overlay {
  position: absolute;
  top: 0;
  left: 0;
  width: 100%;
  height: 100%;
  z-index: 1;
  pointer-events: none;
  overflow: hidden;
  background-color: var(--bg-editor);
  font-family: var(--font-code);
  font-size: 13px;
  line-height: 20px;
  padding: 10px;
  margin: 0;
  border: none;
  white-space: pre;
  tab-size: 4;
  box-sizing: border-box;
}

.code-line-layer {
  height: 20px;
  line-height: 20px;
  min-width: 100%;
  white-space: pre;
  box-sizing: border-box;
  position: relative;
}

.code-line-layer.error-line-bar {
  background: rgba(255, 85, 85, 0.16);
  border-left: 3px solid #ff5555;
  box-shadow: inset 0 0 6px rgba(255, 85, 85, 0.18);
}

.error-wavy-underline {
  color: transparent;
  text-decoration: underline wavy #ff5555 2.5px;
  text-underline-offset: 4px;
  background-color: rgba(255, 85, 85, 0.22);
  border-radius: 2px;
  display: inline;
}

#codeEditor {
  position: absolute;
  top: 0;
  left: 0;
  width: 100%;
  height: 100%;
  z-index: 2;
  background-color: transparent;
  color: var(--text-code);
  caret-color: #ffffff;
  font-family: var(--font-code);
  font-size: 13px;
  line-height: 20px;
  padding: 10px;
  margin: 0;
  border: none;
  outline: none;
  resize: none;
  white-space: pre;
  overflow: auto;
  tab-size: 4;
  box-sizing: border-box;
}

/* ERROR TOOLTIP */
.editor-error-tooltip {
  position: absolute;
  z-index: 1000;
  max-width: 440px;
  min-width: 270px;
  background: #1e1e24;
  color: #e2e8f0;
  border: 1px solid #ff5555;
  box-shadow: 0 8px 24px rgba(0, 0, 0, 0.7), 0 0 12px rgba(255, 85, 85, 0.22);
  border-radius: 6px;
  padding: 10px 14px;
  font-family: var(--font-ui);
  font-size: 12px;
  line-height: 1.45;
  pointer-events: auto;
  transition: opacity 0.15s ease;
}

.tooltip-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 8px;
  margin-bottom: 6px;
  padding-bottom: 4px;
  border-bottom: 1px solid rgba(255, 255, 255, 0.1);
}

.tooltip-type-badge {
  background-color: #ff5555;
  color: #ffffff;
  font-weight: 700;
  font-size: 11px;
  padding: 2px 7px;
  border-radius: 3px;
  text-transform: uppercase;
  letter-spacing: 0.5px;
}

.tooltip-location {
  font-size: 11px;
  color: #94a3b8;
  font-family: var(--font-code);
}

.tooltip-message {
  font-size: 12px;
  font-weight: 600;
  color: #fca5a5;
  margin-bottom: 6px;
  word-break: break-word;
}

.tooltip-section {
  margin-top: 6px;
  font-size: 11px;
}

.tooltip-section-title {
  font-weight: 700;
  color: #cbd5e1;
  margin-bottom: 2px;
  display: flex;
  align-items: center;
  gap: 4px;
}

.tooltip-section-body {
  color: #94a3b8;
  word-break: break-word;
}

.tooltip-fix-chip {
  margin-top: 6px;
  padding: 4px 8px;
  background: #141416;
  border: 1px solid #334155;
  border-left: 3px solid #22c55e;
  border-radius: 4px;
  font-family: var(--font-code);
  font-size: 11px;
  color: #86efac;
  word-break: break-word;
}

.editor-footer {
  height: 24px;
  background-color: #141414;
  border-top: 1px solid var(--border-color);
  display: flex;
  align-items: center;
  justify-content: flex-end;
  gap: 16px;
  padding: 0 12px;
  font-size: 11px;
  color: var(--text-muted);
}

/* RIGHT PANEL SECTIONS */
.right-panel {
  display: flex;
  flex-direction: column;
  background-color: var(--bg-dark);
}

.panel-section {
  display: flex;
  flex-direction: column;
  flex: 1;
  min-height: 0;
}

.explanation-section {
  border-bottom: 1px solid var(--border-color);
}

.error-badges {
  display: flex;
  align-items: center;
  gap: 6px;
}

.badge {
  font-size: 11px;
  padding: 2px 8px;
  border-radius: 4px;
  font-weight: 600;
}

.badge-error {
  background-color: rgba(239, 68, 68, 0.2);
  color: #f87171;
  border: 1px solid rgba(239, 68, 68, 0.4);
}

.badge-neutral {
  background-color: #333333;
  color: #e5e5e5;
}

.badge-provider {
  background-color: rgba(124, 58, 237, 0.2);
  color: #c084fc;
  border: 1px solid rgba(124, 58, 237, 0.4);
}

.explanation-card {
  flex: 1;
  overflow-y: auto;
  padding: 12px;
  display: flex;
  flex-direction: column;
  gap: 10px;
  background-color: #1e1e1e;
}

.expl-item {
  background-color: #252526;
  border: 1px solid #333333;
  border-radius: 6px;
  padding: 8px 12px;
}

.expl-label {
  font-size: 11px;
  font-weight: 700;
  color: #60a5fa;
  margin-bottom: 4px;
  text-transform: uppercase;
  letter-spacing: 0.5px;
}

.expl-value {
  font-size: 12px;
  color: #e2e8f0;
  line-height: 18px;
}

.expl-value.code-snippet {
  font-family: var(--font-code);
  background-color: #181818;
  padding: 4px 8px;
  border-radius: 4px;
  border-left: 3px solid var(--danger-red);
}

/* FIX & DIFF SECTION */
.fix-actions {
  display: flex;
  gap: 8px;
}

.diff-view-container {
  flex: 1;
  display: flex;
  flex-direction: column;
  min-height: 0;
  padding: 8px 12px;
}

.diff-tabs {
  display: flex;
  gap: 4px;
  margin-bottom: 6px;
}

.diff-tab {
  background-color: #2b2b2b;
  border: 1px solid var(--border-color);
  color: var(--text-muted);
  font-size: 11px;
  padding: 4px 10px;
  border-radius: 4px 4px 0 0;
  cursor: pointer;
}

.diff-tab.active {
  background-color: #181818;
  color: var(--text-bright);
  border-bottom-color: transparent;
}

.diff-tab-content {
  display: none;
  flex: 1;
  min-height: 0;
  overflow: auto;
  background-color: #181818;
  border: 1px solid var(--border-color);
  border-radius: 0 4px 4px 4px;
  padding: 8px;
}

.diff-tab-content.active {
  display: block;
}

.code-block {
  font-family: var(--font-code);
  font-size: 12px;
  line-height: 18px;
  color: #ce9178;
  white-space: pre;
}

.diff-block {
  color: #d4d4d4;
}

.fix-validation-notice {
  display: flex;
  align-items: center;
  gap: 8px;
  background-color: rgba(22, 163, 74, 0.15);
  border-top: 1px solid rgba(22, 163, 74, 0.3);
  padding: 6px 12px;
  font-size: 11px;
  color: #4ade80;
}

.notice-icon {
  font-weight: bold;
}

/* BOTTOM PANEL */
.bottom-panel {
  height: 250px;
  background-color: var(--header-bg);
  border-top: 1px solid var(--border-color);
  display: flex;
  flex-direction: column;
  flex-shrink: 0;
}

.tab-bar {
  height: 36px;
  background-color: #1f1f1f;
  border-bottom: 1px solid var(--border-color);
  display: flex;
  align-items: center;
  padding: 0 10px;
  gap: 4px;
  position: relative;
}

.tab-btn {
  background: transparent;
  border: none;
  color: var(--text-muted);
  font-size: 12px;
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 6px 12px;
  cursor: pointer;
  border-radius: 4px 4px 0 0;
  transition: color 0.15s;
}

.tab-btn:hover {
  color: var(--text-bright);
}

.tab-btn.active {
  color: var(--text-bright);
  background-color: var(--terminal-bg);
  border-bottom: 2px solid #38bdf8;
}

.tab-badge {
  background-color: var(--danger-red);
  color: white;
  font-size: 10px;
  border-radius: 10px;
  padding: 1px 6px;
}

.bottom-panel-stats {
  margin-left: auto;
  display: flex;
  gap: 12px;
  font-size: 11px;
  color: var(--text-muted);
}

.tab-content-area {
  flex: 1;
  min-height: 0;
  overflow: hidden;
  background-color: var(--terminal-bg);
}

.bottom-tab-content {
  display: none;
  height: 100%;
  overflow-y: auto;
  padding: 10px 14px;
}

.bottom-tab-content.active {
  display: block;
}

/* TERMINAL VIEW */
.terminal-view {
  font-family: var(--font-code);
  font-size: 12px;
  line-height: 18px;
  color: var(--terminal-fg);
  white-space: pre-wrap;
  word-break: break-all;
}

.terminal-line.error-line {
  color: #ff6b6b;
}

.terminal-line.system-line {
  color: #38bdf8;
}

/* DIAGNOSTICS TAB */
.diagnostics-grid {
  display: grid;
  grid-template-columns: repeat(3, 1fr);
  gap: 12px;
}

.diag-card {
  background-color: #1e1e1e;
  border: 1px solid #333333;
  border-radius: 6px;
  padding: 12px;
  font-size: 12px;
  line-height: 20px;
}

.diag-card h4 {
  color: #60a5fa;
  font-size: 13px;
  margin-bottom: 8px;
}

.security-text {
  color: #fbbf24;
}

/* SCANNER TAB */
.scanner-controls {
  display: flex;
  gap: 10px;
  margin-bottom: 12px;
}

.input-control {
  flex: 1;
  background-color: #1e1e1e;
  border: 1px solid var(--border-color);
  border-radius: 4px;
  color: var(--text-bright);
  padding: 6px 10px;
  font-size: 12px;
  outline: none;
}

.input-control:focus {
  border-color: #38bdf8;
}

.scan-summary-bar {
  display: flex;
  gap: 12px;
  margin-bottom: 12px;
}

.scan-stat-card {
  background-color: #1e1e1e;
  border: 1px solid #333333;
  padding: 6px 12px;
  border-radius: 4px;
  font-size: 12px;
}

.scan-stat-card.stat-success strong { color: #4ade80; }
.scan-stat-card.stat-error strong { color: #f87171; }

.scan-results-list {
  display: flex;
  flex-direction: column;
  gap: 8px;
}

.scan-file-card {
  background-color: #1e1e1e;
  border: 1px solid #333;
  border-radius: 4px;
  padding: 8px 12px;
}

.scan-file-card.has-error {
  border-left: 4px solid var(--danger-red);
}

.scan-file-card.passed {
  border-left: 4px solid var(--success-green);
}

/* ANALYTICS & INTELLIGENCE DASHBOARD */
.analytics-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 8px 12px;
  background-color: #1a1a1e;
  border: 1px solid var(--border-color);
  border-radius: 6px;
  margin-bottom: 12px;
}

.analytics-header-title {
  font-size: 13px;
  font-weight: 600;
  color: var(--text-bright);
  display: flex;
  align-items: center;
  gap: 8px;
}

.analytics-tag {
  font-size: 10px;
  font-weight: 500;
  color: #38bdf8;
  background-color: rgba(56, 189, 248, 0.12);
  border: 1px solid rgba(56, 189, 248, 0.28);
  padding: 2px 7px;
  border-radius: 4px;
  letter-spacing: 0.3px;
}

.analytics-header-actions {
  display: flex;
  align-items: center;
  gap: 12px;
}

.analytics-time {
  font-size: 11px;
  color: var(--text-muted);
}

.analytics-kpi-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(130px, 1fr));
  gap: 10px;
  margin-bottom: 14px;
}

.kpi-card {
  background-color: #1e1e1e;
  border: 1px solid #333333;
  border-radius: 6px;
  padding: 10px 12px;
  display: flex;
  flex-direction: column;
  transition: transform 0.15s ease, border-color 0.15s ease;
}

.kpi-card:hover {
  border-color: #4b5563;
  transform: translateY(-1px);
}

.kpi-label {
  font-size: 10px;
  color: var(--text-muted);
  font-weight: 500;
  text-transform: uppercase;
  letter-spacing: 0.4px;
  margin-bottom: 4px;
}

.kpi-value {
  font-size: 20px;
  font-weight: 700;
  color: var(--text-bright);
  font-family: var(--font-ui);
}

.kpi-red { color: #f87171 !important; }
.kpi-green { color: #4ade80 !important; }
.kpi-blue { color: #38bdf8 !important; }
.kpi-amber { color: #fbbf24 !important; }

.kpi-sub {
  font-size: 10px;
  color: #64748b;
  margin-top: 2px;
}

.analytics-charts-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(320px, 1fr));
  gap: 12px;
  margin-bottom: 14px;
}

.chart-card {
  background-color: #181818;
  border: 1px solid #2d2d2d;
  border-radius: 6px;
  overflow: hidden;
  display: flex;
  flex-direction: column;
}

.chart-card-header {
  height: 32px;
  padding: 0 12px;
  background-color: #1f1f22;
  border-bottom: 1px solid #2d2d2d;
  display: flex;
  align-items: center;
  justify-content: space-between;
}

.chart-title {
  font-size: 12px;
  font-weight: 600;
  color: var(--text-bright);
}

.chart-badge {
  font-size: 10px;
  color: #94a3b8;
  background-color: rgba(255, 255, 255, 0.05);
  padding: 2px 6px;
  border-radius: 3px;
}

.chart-img-container {
  padding: 8px;
  display: flex;
  align-items: center;
  justify-content: center;
  min-height: 200px;
  background-color: #181818;
}

.analytics-chart-img {
  width: 100%;
  height: auto;
  max-height: 250px;
  object-fit: contain;
  border-radius: 4px;
}

#btnRefreshAnalytics.loading svg {
  animation: spin 0.8s linear infinite;
}

@keyframes spin {
  100% { transform: rotate(360deg); }
}

/* HISTORY TAB */
.history-grid {
  display: grid;
  grid-template-columns: 2fr 1fr;
  gap: 14px;
}

.history-list {
  display: flex;
  flex-direction: column;
  gap: 6px;
  max-height: 180px;
  overflow-y: auto;
}

.history-item {
  background-color: #1e1e1e;
  border: 1px solid #333;
  padding: 6px 10px;
  border-radius: 4px;
  font-size: 11px;
  display: flex;
  justify-content: space-between;
}

.analytics-card {
  background-color: #1e1e1e;
  border: 1px solid #333;
  border-radius: 6px;
  padding: 10px 14px;
  font-size: 12px;
  line-height: 22px;
}

.analytics-card h5 {
  margin-top: 8px;
  color: #94a3b8;
}

.top-errors-list {
  padding-left: 18px;
  color: #f87171;
}

.empty-state {
  color: var(--text-muted);
  font-size: 12px;
  font-style: italic;
  padding: 12px 0;
}

/* MODAL */
.modal-overlay {
  position: fixed;
  inset: 0;
  background-color: rgba(0, 0, 0, 0.6);
  display: flex;
  align-items: center;
  justify-content: center;
  z-index: 1000;
}

.modal-content {
  background-color: #252526;
  border: 1px solid var(--border-color);
  border-radius: 6px;
  width: 480px;
  box-shadow: 0 10px 25px rgba(0, 0, 0, 0.5);
}

.modal-header {
  padding: 12px 16px;
  border-bottom: 1px solid var(--border-color);
  display: flex;
  justify-content: space-between;
  align-items: center;
}

.modal-header h3 {
  font-size: 14px;
  color: var(--text-bright);
}

.btn-close {
  background: transparent;
  border: none;
  color: var(--text-muted);
  font-size: 18px;
  cursor: pointer;
}

.modal-body {
  padding: 16px;
  font-size: 13px;
  color: var(--text-primary);
}

.modal-body p {
  margin-bottom: 10px;
}

.modal-input {
  width: 100%;
}

.modal-footer {
  padding: 10px 16px;
  border-top: 1px solid var(--border-color);
  display: flex;
  justify-content: flex-end;
  gap: 8px;
}

/* SCROLLBARS */
::-webkit-scrollbar {
  width: 8px;
  height: 8px;
}
::-webkit-scrollbar-track {
  background: transparent;
}
::-webkit-scrollbar-thumb {
  background: #3a3a3a;
  border-radius: 4px;
}
::-webkit-scrollbar-thumb:hover {
  background: #555555;
}
"""

JS_SCRIPT = r"""
/**
 * SEDS 2.0 - Smart Error Detection System Client Controller
 * Connects VS Code-inspired frontend to Python Flask Backend REST API.
 */

document.addEventListener("DOMContentLoaded", () => {
  // DOM Elements
  const codeEditor = document.getElementById("codeEditor");
  const editorHighlightOverlay = document.getElementById("editorHighlightOverlay");
  const editorErrorTooltip = document.getElementById("editorErrorTooltip");
  const lineNumbers = document.getElementById("lineNumbers");
  const cursorPos = document.getElementById("cursorPos");
  const footerLines = document.getElementById("footerLines");
  const currentFileName = document.getElementById("currentFileName");
  const statusBar = document.getElementById("statusBar");
  const statusText = document.getElementById("statusText");

  // AI Controls
  const aiConsentToggle = document.getElementById("aiConsentToggle");
  const aiProviderSelect = document.getElementById("aiProviderSelect");

  // Toolbar Buttons
  const btnRun = document.getElementById("btnRun");
  const btnOpenFile = document.getElementById("btnOpenFile");
  const fileInput = document.getElementById("fileInput");
  const btnSaveFile = document.getElementById("btnSaveFile");
  const btnClear = document.getElementById("btnClear");
  const btnScanProject = document.getElementById("btnScanProject");
  const btnUndoFix = document.getElementById("btnUndoFix");

  // Right Panel Elements
  const badgeErrorType = document.getElementById("badgeErrorType");
  const badgeLine = document.getElementById("badgeLine");
  const badgeCol = document.getElementById("badgeCol");
  const badgeProvider = document.getElementById("badgeProvider");
  const explWhat = document.getElementById("explWhat");
  const explWhere = document.getElementById("explWhere");
  const explWhy = document.getElementById("explWhy");
  const explCause = document.getElementById("explCause");
  const explAffected = document.getElementById("explAffected");
  const explHow = document.getElementById("explHow");

  const fixedCodeDisplay = document.getElementById("fixedCodeDisplay");
  const unifiedDiffDisplay = document.getElementById("unifiedDiffDisplay");
  const fixNotice = document.getElementById("fixNotice");
  const fixNoticeText = document.getElementById("fixNoticeText");
  const btnApplyFix = document.getElementById("btnApplyFix");
  const btnApplyAndRun = document.getElementById("btnApplyAndRun");

  // Bottom Panel Elements
  const terminalOutput = document.getElementById("terminalOutput");
  const bottomExecTime = document.getElementById("bottomExecTime");
  const bottomExitCode = document.getElementById("bottomExitCode");
  const diagMode = document.getElementById("diagMode");
  const diagExitCode = document.getElementById("diagExitCode");
  const diagDuration = document.getElementById("diagDuration");
  const diagStatus = document.getElementById("diagStatus");
  const diagNotice = document.getElementById("diagNotice");

  // Scanner Elements
  const scanFolderInput = document.getElementById("scanFolderInput");
  const btnStartScan = document.getElementById("btnStartScan");
  const scanSummaryBar = document.getElementById("scanSummaryBar");
  const scanTotalFiles = document.getElementById("scanTotalFiles");
  const scanPassedFiles = document.getElementById("scanPassedFiles");
  const scanFailedFiles = document.getElementById("scanFailedFiles");
  const scanDuration = document.getElementById("scanDuration");
  const scanResultsList = document.getElementById("scanResultsList");
  const scannerCountBadge = document.getElementById("scannerCountBadge");

  // History & Analytics Elements
  const btnHeaderHistory = document.getElementById("btnHeaderHistory");
  const sessionsList = document.getElementById("sessionsList");
  const statTotalSessions = document.getElementById("statTotalSessions");
  const statTotalErrors = document.getElementById("statTotalErrors");
  const statFixRate = document.getElementById("statFixRate");
  const statTopErrorsList = document.getElementById("statTopErrorsList");

  // Modal Elements
  const modalScan = document.getElementById("modalScan");
  const modalScanInput = document.getElementById("modalScanInput");
  const btnCloseModal = document.getElementById("btnCloseModal");
  const btnModalCancel = document.getElementById("btnModalCancel");
  const btnModalRunScan = document.getElementById("btnModalRunScan");
  const btnApiConfig = document.getElementById("btnApiConfig");

  // Dynamic API Base URL resolution (supports Vercel frontend calling Render backend)
  const getApiUrl = (endpoint) => {
    const base = (window.SEDS_API_BASE || localStorage.getItem("SEDS_API_BASE") || "").replace(/\/+$/, "");
    return `${base}${endpoint}`;
  };

  // Application State
  let undoStack = [];
  let currentSuggestedFix = null;
  let currentErrors = [];
  let activeSelectedError = null;
  let detectDebounceTimer = null;
  let isTooltipHovered = false;
  let tooltipHideTimer = null;
  let monospaceCharWidth = 7.8;

  function measureCharWidth() {
    try {
      const testSpan = document.createElement("span");
      testSpan.style.fontFamily = "var(--font-code), monospace";
      testSpan.style.fontSize = "13px";
      testSpan.style.visibility = "hidden";
      testSpan.style.position = "absolute";
      testSpan.style.whiteSpace = "pre";
      testSpan.textContent = "123456789012345678901234567890";
      document.body.appendChild(testSpan);
      monospaceCharWidth = testSpan.getBoundingClientRect().width / 30 || 7.8;
      document.body.removeChild(testSpan);
    } catch (e) {
      monospaceCharWidth = 7.8;
    }
  }

  function escapeHtml(text) {
    if (!text) return "";
    return String(text)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#039;");
  }

  // 1. Line Numbers & Cursor Tracking
  function updateLineNumbers(errors = currentErrors) {
    const lines = codeEditor.value.split("\n");
    const count = lines.length;
    const errorLines = new Set((errors || []).map((e) => e.line));
    let html = "";
    for (let i = 1; i <= count; i++) {
      if (errorLines.has(i)) {
        html += `<span class="gutter-line error-marker" data-line="${i}" title="Click to view error on Line ${i}">&gt; ${i}</span>\n`;
      } else {
        html += `<span class="gutter-line" data-line="${i}">${i}</span>\n`;
      }
    }
    lineNumbers.innerHTML = html;
    footerLines.textContent = `${count} line${count > 1 ? "s" : ""}`;
  }

  function updateCursorPosition() {
    const text = codeEditor.value.substring(0, codeEditor.selectionStart);
    const lines = text.split("\n");
    const row = lines.length;
    const col = lines[lines.length - 1].length + 1;
    cursorPos.textContent = `Ln ${row}, Col ${col}`;
  }

  function highlightAndScrollToLine(lineNumber) {
    if (!lineNumber || lineNumber < 1) return;
    const lines = codeEditor.value.split("\n");
    let charOffset = 0;
    for (let i = 0; i < lineNumber - 1 && i < lines.length; i++) {
      charOffset += lines[i].length + 1;
    }
    const lineEnd = charOffset + (lines[lineNumber - 1] ? lines[lineNumber - 1].length : 0);
    codeEditor.focus();
    codeEditor.setSelectionRange(charOffset, lineEnd);
    const lineHeight = 20;
    codeEditor.scrollTop = Math.max(0, (lineNumber - 3) * lineHeight);
    if (editorHighlightOverlay) editorHighlightOverlay.scrollTop = codeEditor.scrollTop;
    lineNumbers.scrollTop = codeEditor.scrollTop;
  }

  // 2. Real-time Editor Highlighting Overlay
  function renderEditorHighlights(errors = currentErrors) {
    if (!editorHighlightOverlay) return;
    const lines = codeEditor.value.split("\n");
    const errorsByLine = {};
    (errors || []).forEach((err) => {
      const l = err.line;
      if (!errorsByLine[l]) errorsByLine[l] = [];
      errorsByLine[l].push(err);
    });

    let overlayHtml = "";

    for (let i = 1; i <= lines.length; i++) {
      const lineText = lines[i - 1];
      const lineErrors = errorsByLine[i];

      if (!lineErrors || lineErrors.length === 0) {
        overlayHtml += `<div class="code-line-layer">&nbsp;</div>`;
      } else {
        const err = lineErrors[0];
        const lineLen = lineText.length;
        let startCol = Math.max(0, (err.column || 1) - 1);
        let endCol = startCol + 1;

        if (err.end_column && err.end_line === i && err.end_column > err.column) {
          endCol = Math.min(lineLen, err.end_column - 1);
        } else if (err.details && err.details.name) {
          endCol = Math.min(lineLen, startCol + err.details.name.length);
        } else if (err.details && err.details.bracket) {
          endCol = Math.min(lineLen, startCol + err.details.bracket.length);
        } else if (err.details && err.details.quote) {
          endCol = Math.max(startCol + 1, lineLen);
        } else {
          const remaining = lineText.slice(startCol);
          const tokenMatch = remaining.match(/^([A-Za-z0-9_]+|[^\s\w]+)/);
          if (tokenMatch && tokenMatch[0].length > 0) {
            endCol = Math.min(lineLen, startCol + tokenMatch[0].length);
          } else {
            const trimmedEnd = lineText.trimEnd().length;
            const firstNonWs = lineText.search(/\S/);
            if (firstNonWs !== -1 && trimmedEnd > firstNonWs) {
              startCol = firstNonWs;
              endCol = trimmedEnd;
            } else {
              startCol = 0;
              endCol = Math.max(1, lineLen);
            }
          }
        }

        if (endCol <= startCol) {
          endCol = Math.min(lineLen, startCol + 1);
          if (endCol <= startCol) {
            startCol = 0;
            endCol = Math.max(1, lineLen);
          }
        }

        const prefix = escapeHtml(lineText.substring(0, startCol));
        const errContent = escapeHtml(lineText.substring(startCol, endCol)) || "&nbsp;";
        const suffix = escapeHtml(lineText.substring(endCol));

        overlayHtml += `<div class="code-line-layer error-line-bar" data-line="${i}"><span style="color:transparent">${prefix}</span><span class="error-wavy-underline" data-line="${i}">${errContent}</span><span style="color:transparent">${suffix}</span></div>`;
      }
    }

    editorHighlightOverlay.innerHTML = overlayHtml;
    editorHighlightOverlay.scrollTop = codeEditor.scrollTop;
    editorHighlightOverlay.scrollLeft = codeEditor.scrollLeft;
  }

  // 3. Tooltip Positioning and Display
  function showErrorTooltip(err, clientX, clientY) {
    if (!editorErrorTooltip) return;
    clearTimeout(tooltipHideTimer);

    const whyText = err.why || (err.explanation && err.explanation.why) || "Python grammar or runtime constraints were violated.";
    const fixText = err.how_to_fix || (err.explanation && err.explanation.how_to_fix) || (err.suggested_fix ? "Apply suggested code correction" : "Verify syntax and expression arguments.");

    editorErrorTooltip.innerHTML = `
      <div class="tooltip-header">
        <span class="tooltip-type-badge">${escapeHtml(err.error_type)}</span>
        <span class="tooltip-location">Line ${err.line}, Col ${err.column || 1}</span>
      </div>
      <div class="tooltip-message">${escapeHtml(err.message)}</div>
      <div class="tooltip-section">
        <div class="tooltip-section-title">
          <svg viewBox="0 0 24 24" width="12" height="12" fill="none" stroke="currentColor" stroke-width="2"><circle cx="12" cy="12" r="10"/><line x1="12" y1="8" x2="12" y2="12"/><line x1="12" y1="16" x2="12.01" y2="16"/></svg>
          Why it occurred:
        </div>
        <div class="tooltip-section-body">${escapeHtml(whyText)}</div>
      </div>
      <div class="tooltip-section">
        <div class="tooltip-section-title">
          <svg viewBox="0 0 24 24" width="12" height="12" fill="none" stroke="currentColor" stroke-width="2"><polyline points="20 6 9 17 4 12"/></svg>
          Suggested Correction:
        </div>
        <div class="tooltip-fix-chip">${escapeHtml(fixText)}</div>
      </div>
    `;

    const containerRect = codeEditor.parentElement.getBoundingClientRect();
    let top = clientY - containerRect.top + 18;
    let left = clientX - containerRect.left + 10;

    const maxLeft = containerRect.width - 450;
    if (left > maxLeft) left = Math.max(10, maxLeft);
    if (top > containerRect.height - 180) {
      top = Math.max(10, clientY - containerRect.top - 165);
    }

    editorErrorTooltip.style.top = `${top}px`;
    editorErrorTooltip.style.left = `${left}px`;
    editorErrorTooltip.style.display = "block";
  }

  function hideErrorTooltip(immediate = false) {
    if (!editorErrorTooltip) return;
    if (immediate) {
      editorErrorTooltip.style.display = "none";
    } else {
      tooltipHideTimer = setTimeout(() => {
        if (!isTooltipHovered) {
          editorErrorTooltip.style.display = "none";
        }
      }, 150);
    }
  }

  if (editorErrorTooltip) {
    editorErrorTooltip.addEventListener("mouseenter", () => {
      isTooltipHovered = true;
      clearTimeout(tooltipHideTimer);
    });

    editorErrorTooltip.addEventListener("mouseleave", () => {
      isTooltipHovered = false;
      hideErrorTooltip(false);
    });
  }

  // 4. Detailed Error Panel Synchronization
  function clearExplanationPanel() {
    badgeErrorType.textContent = "No Errors";
    badgeErrorType.className = "badge badge-neutral";
    badgeLine.textContent = "Clean";
    badgeCol.textContent = "--";
    badgeProvider.textContent = "Local Engine";
    explWhat.textContent = "No runtime or static errors detected!";
    explWhere.textContent = "All statements executed or validated successfully.";
    explWhy.textContent = "The code conforms to Python syntax and completed verification.";
    explCause.textContent = "None";
    explAffected.textContent = "None";
    explHow.textContent = "Your program is running smoothly.";
    currentSuggestedFix = null;
    btnApplyFix.disabled = true;
    btnApplyAndRun.disabled = true;
    fixedCodeDisplay.textContent = "No fix required - program has 0 errors.";
    unifiedDiffDisplay.textContent = "No diff available.";
    fixNotice.style.display = "none";
  }

  function displayErrorInPanel(primary, expl = null, fix = null) {
    if (!primary) {
      clearExplanationPanel();
      return;
    }
    badgeErrorType.textContent = primary.error_type;
    badgeErrorType.className = "badge badge-error";
    badgeLine.textContent = `Line ${primary.line}`;
    badgeCol.textContent = `Col ${primary.column || 1}`;

    const effectiveExpl = expl || primary.explanation || {};
    badgeProvider.textContent = effectiveExpl.provider === "ai" ? "Cloud AI" : "Local Engine";
    explWhat.textContent = effectiveExpl.what || primary.message;
    explWhere.textContent = effectiveExpl.where || `Line ${primary.line}, Col ${primary.column || 1}`;
    explWhy.textContent = effectiveExpl.why || primary.why || "Syntax or structural issue in code.";
    explCause.textContent = effectiveExpl.cause || primary.message;
    explAffected.textContent = effectiveExpl.affected || primary.source_snippet || `Line ${primary.line}`;
    explHow.textContent = effectiveExpl.how_to_fix || primary.how_to_fix || "Check line logic.";

    const effectiveFix = fix || (primary.suggested_fix ? { fixed_code: primary.suggested_fix, diff: primary.diff } : null);
    if (effectiveFix && effectiveFix.fixed_code) {
      currentSuggestedFix = effectiveFix.fixed_code;
      fixedCodeDisplay.textContent = currentSuggestedFix;
      unifiedDiffDisplay.textContent = effectiveFix.diff || "No line diff available.";
      btnApplyFix.disabled = false;
      btnApplyAndRun.disabled = false;
      fixNotice.style.display = "flex";
      fixNoticeText.textContent = effectiveFix.validation_notes || "Suggested fix validated via AST.";
    } else {
      currentSuggestedFix = null;
      btnApplyFix.disabled = true;
      btnApplyAndRun.disabled = true;
      fixedCodeDisplay.textContent = "Follow the diagnostic instructions above to resolve the error.";
      unifiedDiffDisplay.textContent = "No diff.";
      fixNotice.style.display = "none";
    }
  }

  // 5. Real-Time Detection
  async function performRealtimeDetection(isInitial = false) {
    const code = codeEditor.value;
    if (!code.trim()) {
      currentErrors = [];
      activeSelectedError = null;
      renderEditorHighlights([]);
      updateLineNumbers([]);
      hideErrorTooltip(true);
      clearExplanationPanel();
      setStatus("Ready", "ready");
      return;
    }

    try {
      const resp = await fetch(getApiUrl("/api/detect"), {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          code: code,
          user_consent: aiConsentToggle.checked,
          preferred_provider: aiProviderSelect.value,
        }),
      });

      if (!resp.ok) return;
      const data = await resp.json();

      currentErrors = data.errors || [];

      if (currentErrors.length === 0) {
        activeSelectedError = null;
        renderEditorHighlights([]);
        updateLineNumbers([]);
        hideErrorTooltip(true);
        clearExplanationPanel();
        setStatus("Ready - No Errors", "ready");
      } else {
        renderEditorHighlights(currentErrors);
        updateLineNumbers(currentErrors);

        const primary = data.primary_error || currentErrors[0];
        if (!activeSelectedError || !currentErrors.some((e) => e.line === activeSelectedError.line)) {
          activeSelectedError = primary;
        }

        displayErrorInPanel(activeSelectedError, data.explanation, data.fix);
        setStatus(`Error: ${primary.error_type} on Line ${primary.line}`, "error");
      }
    } catch (err) {
      console.warn("Real-time error detection check failed:", err);
    }
  }

  // Input & Typing Event Listeners
  codeEditor.addEventListener("input", () => {
    updateCursorPosition();
    updateLineNumbers();
    clearTimeout(detectDebounceTimer);
    detectDebounceTimer = setTimeout(() => {
      performRealtimeDetection();
    }, 350);
  });

  codeEditor.addEventListener("keyup", updateCursorPosition);

  // Click on Code Editor: Select error if clicked line has an error
  codeEditor.addEventListener("click", (e) => {
    updateCursorPosition();
    if (currentErrors.length === 0) return;

    const rect = codeEditor.getBoundingClientRect();
    const relY = e.clientY - rect.top - 10 + codeEditor.scrollTop;
    if (relY < 0) return;

    const line = Math.floor(relY / 20) + 1;
    const clickedErr = currentErrors.find((err) => err.line === line);

    if (clickedErr) {
      activeSelectedError = clickedErr;
      displayErrorInPanel(clickedErr);
      setStatus(`Selected Error: Line ${clickedErr.line} [${clickedErr.error_type}]`, "error");
    }
  });

  // Mousemove on Code Editor: Check hover over error line / wavy underline
  codeEditor.addEventListener("mousemove", (e) => {
    if (currentErrors.length === 0) {
      hideErrorTooltip();
      return;
    }

    const rect = codeEditor.getBoundingClientRect();
    const relY = e.clientY - rect.top - 10 + codeEditor.scrollTop;
    const relX = e.clientX - rect.left - 10 + codeEditor.scrollLeft;

    if (relY < 0 || relX < 0) {
      hideErrorTooltip();
      return;
    }

    const line = Math.floor(relY / 20) + 1;
    const matchingErr = currentErrors.find((err) => err.line === line);

    if (!matchingErr) {
      hideErrorTooltip();
      return;
    }

    showErrorTooltip(matchingErr, e.clientX, e.clientY);
  });

  codeEditor.addEventListener("mouseleave", () => {
    hideErrorTooltip(false);
  });

  // Line Numbers Click Handler
  lineNumbers.addEventListener("click", (e) => {
    const gutterLine = e.target.closest(".gutter-line");
    if (!gutterLine) return;
    const lineAttr = gutterLine.getAttribute("data-line");
    const line = parseInt(lineAttr || gutterLine.textContent.replace(/[^0-9]/g, ""));
    if (line) {
      highlightAndScrollToLine(line);
      const clickedErr = currentErrors.find((err) => err.line === line);
      if (clickedErr) {
        activeSelectedError = clickedErr;
        displayErrorInPanel(clickedErr);
        setStatus(`Selected Error on Line ${line}`, "error");
      }
    }
  });

  // Sync scroll between editor, overlay, and gutter
  codeEditor.addEventListener("scroll", () => {
    if (editorHighlightOverlay) {
      editorHighlightOverlay.scrollTop = codeEditor.scrollTop;
      editorHighlightOverlay.scrollLeft = codeEditor.scrollLeft;
    }
    lineNumbers.scrollTop = codeEditor.scrollTop;
    hideErrorTooltip(true);
  });

  // Support Tab key indentation in editor
  codeEditor.addEventListener("keydown", (e) => {
    if (e.key === "Tab") {
      e.preventDefault();
      const start = codeEditor.selectionStart;
      const end = codeEditor.selectionEnd;
      codeEditor.value = codeEditor.value.substring(0, start) + "    " + codeEditor.value.substring(end);
      codeEditor.selectionStart = codeEditor.selectionEnd = start + 4;
      updateLineNumbers();
      renderEditorHighlights();
      clearTimeout(detectDebounceTimer);
      detectDebounceTimer = setTimeout(() => performRealtimeDetection(), 350);
    } else if (e.ctrlKey && e.key === "Enter") {
      e.preventDefault();
      runCode();
    }
  });

  // 6. Status Updater
  function setStatus(text, type = "ready") {
    statusText.textContent = text;
    statusBar.className = `status-pill status-${type}`;
  }

  // 7. Terminal Logger
  function logTerminal(text, type = "normal") {
    const line = document.createElement("div");
    line.className = `terminal-line ${type === "error" ? "error-line" : type === "system" ? "system-line" : ""}`;
    line.textContent = text;
    terminalOutput.appendChild(line);
    terminalOutput.scrollTop = terminalOutput.scrollHeight;
  }

  function clearTerminal() {
    terminalOutput.innerHTML = "";
  }

  // 8. Run Code Endpoint Handler
  async function runCode() {
    const code = codeEditor.value;
    if (!code.trim()) {
      setStatus("Editor is empty", "ready");
      return;
    }

    setStatus("Executing in Sandbox...", "running");
    clearTerminal();
    logTerminal(`[SEDS Runner] Executing code with ${aiConsentToggle.checked ? "AI Cloud Assist" : "Local Engine"}...`, "system");

    const payload = {
      code: code,
      user_consent: aiConsentToggle.checked,
      preferred_provider: aiProviderSelect.value,
    };

    try {
      const response = await fetch(getApiUrl("/api/run"), {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify(payload),
      });

      if (!response.ok) {
        throw new Error(`HTTP error ${response.status}`);
      }

      const data = await response.json();

      // Update Bottom Stats
      bottomExecTime.textContent = `Time: ${data.duration_ms} ms`;
      bottomExitCode.textContent = `Exit: ${data.exit_code}`;
      diagExitCode.textContent = data.exit_code;
      diagDuration.textContent = `${data.duration_ms} ms`;
      diagStatus.textContent = data.exit_code === 0 ? "Success" : "Error Occurred";
      if (data.security_notice) {
        diagNotice.textContent = data.security_notice;
      }

      // Display stdout / stderr
      if (data.stdout) {
        logTerminal(data.stdout);
      }
      if (data.stderr) {
        logTerminal(data.stderr, "error");
      }

      // Handle Errors vs Success
      if (data.exit_code === 0 && (!data.errors || data.errors.length === 0)) {
        setStatus("Success", "ready");
        currentErrors = [];
        activeSelectedError = null;
        updateLineNumbers([]);
        renderEditorHighlights([]);
        hideErrorTooltip(true);
        clearExplanationPanel();
      } else {
        currentErrors = data.errors || [];
        const primary = data.primary_error || (currentErrors.length > 0 ? currentErrors[0] : null);
        if (primary && !currentErrors.some((e) => e.line === primary.line)) {
          currentErrors.unshift(primary);
        }
        activeSelectedError = primary;
        setStatus(`Error: ${primary ? primary.error_type : "Execution Failed"}`, "error");
        updateLineNumbers(currentErrors);
        renderEditorHighlights(currentErrors);
        if (primary) {
          highlightAndScrollToLine(primary.line);
          displayErrorInPanel(primary, data.explanation, data.fix);
        }
      }
      fetchAnalytics();
    } catch (err) {
      setStatus("Network / Server Error", "error");
      logTerminal(`[SEDS Error] Failed to connect to server: ${err.message}`, "error");
    }
  }

  // 9. Apply Fix & Apply and Run
  function applyFix() {
    if (!currentSuggestedFix) return;
    undoStack.push(codeEditor.value);
    btnUndoFix.disabled = false;
    codeEditor.value = currentSuggestedFix;
    updateLineNumbers();
    setStatus("Fix applied", "ready");
    logTerminal("[SEDS] Candidate fix applied to editor.", "system");
    performRealtimeDetection(true);
  }

  btnApplyFix.addEventListener("click", applyFix);

  btnApplyAndRun.addEventListener("click", async () => {
    applyFix();
    await runCode();
  });

  btnUndoFix.addEventListener("click", () => {
    if (undoStack.length > 0) {
      codeEditor.value = undoStack.pop();
      btnUndoFix.disabled = undoStack.length === 0;
      setStatus("Fix undone", "ready");
      logTerminal("[SEDS] Previous code state restored.", "system");
      performRealtimeDetection(true);
    }
  });

  // 10. File Operations (Open, Save, Clear)
  btnOpenFile.addEventListener("click", () => fileInput.click());

  fileInput.addEventListener("change", (e) => {
    const file = e.target.files[0];
    if (file) {
      const reader = new FileReader();
      reader.onload = (event) => {
        codeEditor.value = event.target.result;
        currentFileName.textContent = file.name;
        setStatus(`Loaded ${file.name}`, "ready");
        logTerminal(`[SEDS] File opened: ${file.name}`, "system");
        performRealtimeDetection(true);
      };
      reader.readAsText(file);
    }
  });

  btnSaveFile.addEventListener("click", () => {
    const blob = new Blob([codeEditor.value], { type: "text/x-python;charset=utf-8" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = currentFileName.textContent || "script.py";
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
    setStatus("File saved", "ready");
  });

  btnClear.addEventListener("click", () => {
    if (confirm("Clear code editor?")) {
      undoStack.push(codeEditor.value);
      btnUndoFix.disabled = false;
      codeEditor.value = "";
      currentErrors = [];
      activeSelectedError = null;
      renderEditorHighlights([]);
      updateLineNumbers([]);
      hideErrorTooltip(true);
      clearExplanationPanel();
      setStatus("Editor cleared", "ready");
    }
  });

  btnRun.addEventListener("click", runCode);

  // 7. Diff Tabs Switching
  document.querySelectorAll(".diff-tab").forEach((tab) => {
    tab.addEventListener("click", () => {
      document.querySelectorAll(".diff-tab").forEach((t) => t.classList.remove("active"));
      document.querySelectorAll(".diff-tab-content").forEach((c) => c.classList.remove("active"));
      tab.classList.add("active");
      const target = tab.getAttribute("data-tab");
      if (target === "preview") {
        document.getElementById("fixPreviewTab").classList.add("active");
      } else {
        document.getElementById("fixDiffTab").classList.add("active");
      }
    });
  });

  // 8. Bottom Tabs Switching
  document.querySelectorAll(".tab-btn").forEach((btn) => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".tab-btn").forEach((b) => b.classList.remove("active"));
      document.querySelectorAll(".bottom-tab-content").forEach((c) => c.classList.remove("active"));
      btn.classList.add("active");
      const tabName = btn.getAttribute("data-bottom-tab");
      const tabMap = {
        terminal: "tabTerminal",
        diagnostics: "tabDiagnostics",
        scanner: "tabScanner",
        history: "tabHistory",
      };
      const targetId = tabMap[tabName];
      if (targetId) {
        document.getElementById(targetId).classList.add("active");
      }
      if (tabName === "history") {
        fetchHistory();
      }
    });
  });

  // 9. Project Scanner Logic
  btnScanProject.addEventListener("click", () => {
    modalScan.style.display = "flex";
    modalScanInput.focus();
  });

  btnCloseModal.addEventListener("click", () => (modalScan.style.display = "none"));
  btnModalCancel.addEventListener("click", () => (modalScan.style.display = "none"));

  btnModalRunScan.addEventListener("click", () => {
    const path = modalScanInput.value.trim();
    if (!path) return;
    modalScan.style.display = "none";
    scanFolderInput.value = path;
    // Switch to scanner bottom tab
    document.querySelector('.tab-btn[data-bottom-tab="scanner"]').click();
    executeProjectScan(path);
  });

  btnStartScan.addEventListener("click", () => {
    const path = scanFolderInput.value.trim();
    if (path) {
      executeProjectScan(path);
    }
  });

  async function executeProjectScan(folderPath) {
    setStatus("Scanning Project...", "running");
    scanResultsList.innerHTML = `<div class="empty-state">Scanning Python files in ${folderPath}...</div>`;

    try {
      const resp = await fetch(getApiUrl("/api/scan"), {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ folder_path: folderPath }),
      });
      const data = await resp.json();

      if (!resp.ok) {
        throw new Error(data.error || "Failed to scan folder");
      }

      const report = data.report;
      scanSummaryBar.style.display = "flex";
      scanTotalFiles.textContent = report.total_files;
      scanPassedFiles.textContent = report.passed_files;
      scanFailedFiles.textContent = report.failed_files;
      scanDuration.textContent = `${report.duration_ms} ms`;

      scannerCountBadge.style.display = report.failed_files > 0 ? "inline-block" : "none";
      scannerCountBadge.textContent = report.failed_files;

      if (!report.files || report.files.length === 0) {
        scanResultsList.innerHTML = '<div class="empty-state">No Python files found in this directory.</div>';
        setStatus("Scan complete: 0 files", "ready");
        return;
      }

      let html = "";
      report.files.forEach((file) => {
        const isErr = file.status === "ERROR";
        html += `
          <div class="scan-file-card ${isErr ? "has-error" : "passed"}">
            <div style="display:flex; justify-content:space-between; font-weight:600; font-size:12px; margin-bottom:4px;">
              <span>${file.relative_path}</span>
              <span style="color: ${isErr ? "#f87171" : "#4ade80"}">${file.status}</span>
            </div>
            <div style="font-size:11px; color:#94a3b8;">${file.file_path}</div>
            ${
              file.errors && file.errors.length > 0
                ? file.errors
                    .map(
                      (err) => `
                <div style="margin-top:6px; padding:4px 8px; background:#141414; border-radius:4px; font-size:11px; color:#f87171;">
                  Line ${err.line}: [${err.error_type}] ${err.message}
                </div>
              `
                    )
                    .join("")
                : ""
            }
          </div>
        `;
      });
      scanResultsList.innerHTML = html;
      setStatus(`Scan complete: ${report.failed_files} error(s)`, report.failed_files > 0 ? "error" : "ready");
    } catch (err) {
      scanResultsList.innerHTML = `<div class="empty-state" style="color:#f87171;">Scan Error: ${err.message}</div>`;
      setStatus("Scan failed", "error");
    }
  }

  // 10. Analytics & History Fetcher (Pandas, NumPy & Matplotlib)
  async function fetchAnalytics() {
    const btn = document.getElementById("btnRefreshAnalytics");
    if (btn) btn.classList.add("loading");

    try {
      const [analyticsResp, historyResp] = await Promise.all([
        fetch(getApiUrl("/api/analytics")),
        fetch(getApiUrl("/api/history")),
      ]);

      if (analyticsResp.ok) {
        const data = await analyticsResp.json();
        const m = data.metrics || {};

        // KPIs (NumPy & Pandas calculations)
        const elTotalSessions = document.getElementById("statTotalSessions");
        const elTotalErrors = document.getElementById("statTotalErrors");
        const elFixedErrors = document.getElementById("statFixedErrors");
        const elUnresolvedErrors = document.getElementById("statUnresolvedErrors");
        const elFixRate = document.getElementById("statFixRate");
        const elAvgErrors = document.getElementById("statAvgErrors");

        if (elTotalSessions) elTotalSessions.textContent = m.total_sessions || 0;
        if (elTotalErrors) elTotalErrors.textContent = m.total_errors || 0;
        if (elFixedErrors) elFixedErrors.textContent = m.fixed_errors || 0;
        if (elUnresolvedErrors) elUnresolvedErrors.textContent = m.unresolved_errors || 0;
        if (elFixRate) elFixRate.textContent = `${m.fix_rate_percent || 0}%`;
        if (elAvgErrors) elAvgErrors.textContent = m.avg_errors_per_session || 0;

        // Charts (Matplotlib generated figures)
        const c = data.charts || {};
        const imgByType = document.getElementById("chartImgByType");
        const imgFixedVsUnresolved = document.getElementById("chartImgFixedVsUnresolved");
        const imgTimeline = document.getElementById("chartImgTimeline");
        const imgCategories = document.getElementById("chartImgCategories");

        if (imgByType && c.by_type) imgByType.src = c.by_type;
        if (imgFixedVsUnresolved && c.fixed_vs_unresolved) imgFixedVsUnresolved.src = c.fixed_vs_unresolved;
        if (imgTimeline && c.timeline) imgTimeline.src = c.timeline;
        if (imgCategories && c.categories) imgCategories.src = c.categories;

        // Top categories list
        const catList = document.getElementById("statCategoriesList");
        if (catList && data.top_categories && data.top_categories.length > 0) {
          catList.innerHTML = data.top_categories
            .map((cat) => `<li><strong>${cat.category}</strong>: ${cat.count} (${cat.percent}%)</li>`)
            .join("");
        } else if (catList) {
          catList.innerHTML = "<li>No category data recorded yet.</li>";
        }

        const timeSpan = document.getElementById("analyticsLastUpdated");
        if (timeSpan) {
          timeSpan.textContent = `Updated: ${new Date().toLocaleTimeString()}`;
        }
      }

      if (historyResp.ok) {
        const histData = await historyResp.json();
        if (statTopErrorsList && histData.analytics && histData.analytics.top_errors && histData.analytics.top_errors.length > 0) {
          statTopErrorsList.innerHTML = histData.analytics.top_errors
            .map((e) => `<li><strong>${e.error_type}</strong>: ${e.count} occurrence(s)</li>`)
            .join("");
        } else if (statTopErrorsList) {
          statTopErrorsList.innerHTML = "<li>No error history recorded yet.</li>";
        }

        // Sessions list
        if (sessionsList && histData.sessions && histData.sessions.length > 0) {
          sessionsList.innerHTML = "";
          histData.sessions.forEach((s) => {
            const item = document.createElement("div");
            item.className = "history-item";
            item.innerHTML = `
              <span><strong>${s.title}</strong> (${s.error_type || "Success"})</span>
              <span style="color:#858585;">${s.created_at}</span>
            `;
            item.addEventListener("click", () => {
              codeEditor.value = s.source_code;
              updateLineNumbers();
              setStatus(`Loaded past session #${s.id}`, "ready");
            });
            sessionsList.appendChild(item);
          });
        } else if (sessionsList) {
          sessionsList.innerHTML = '<div class="empty-state">No previous sessions found.</div>';
        }
      }
    } catch (err) {
      console.warn("Failed to load analytics dashboard:", err);
    } finally {
      if (btn) btn.classList.remove("loading");
    }
  }

  function fetchHistory() {
    return fetchAnalytics();
  }

  const btnRefreshAnalytics = document.getElementById("btnRefreshAnalytics");
  if (btnRefreshAnalytics) {
    btnRefreshAnalytics.addEventListener("click", () => fetchAnalytics());
  }

  btnHeaderHistory.addEventListener("click", () => {
    document.querySelector('.tab-btn[data-bottom-tab="history"]').click();
  });

  // Check initial system status
  async function initStatus() {
    try {
      const resp = await fetch(getApiUrl("/api/status"));
      const data = await resp.json();
      if (data.ai) {
        if (data.ai.openai_configured || data.ai.gemini_configured) {
          aiConsentToggle.checked = true;
          logTerminal("[SEDS] AI API key detected in environment. AI Cloud Assist active upon consent.", "system");
        } else {
          logTerminal("[SEDS] Running in offline heuristic mode (No external API keys required).", "system");
        }
      }
    } catch (e) {
      console.warn("Status check failed:", e);
    }
  }

  if (btnApiConfig) {
    btnApiConfig.addEventListener("click", () => {
      const current = localStorage.getItem("SEDS_API_BASE") || "";
      const input = prompt("Enter your Render Backend URL (or leave blank for default / Vercel proxy):", current);
      if (input !== null) {
        const clean = input.trim().replace(/\/+$/, "");
        if (clean) {
          localStorage.setItem("SEDS_API_BASE", clean);
          logTerminal(`[SEDS Config] Backend API URL set to: ${clean}`, "system");
        } else {
          localStorage.removeItem("SEDS_API_BASE");
          logTerminal("[SEDS Config] Backend API URL reset to default relative proxy.", "system");
        }
        initStatus();
      }
    });
  }

  // Initialize
  measureCharWidth();
  window.addEventListener("resize", () => {
    measureCharWidth();
    if (editorHighlightOverlay) {
      editorHighlightOverlay.scrollTop = codeEditor.scrollTop;
      editorHighlightOverlay.scrollLeft = codeEditor.scrollLeft;
    }
  });
  updateCursorPosition();
  initStatus();
  performRealtimeDetection(true);
});
"""

# =============================================================================
# 9. FLASK APPLICATION SERVER
# =============================================================================

app = Flask("SEDS_Standalone")
cors_origins_env = os.getenv("CORS_ORIGINS", "*").strip()
if cors_origins_env == "*":
    CORS(app, resources={r"/api/*": {"origins": "*"}, r"/healthz": {"origins": "*"}})
else:
    allowed_list = [origin.strip() for origin in cors_origins_env.split(",") if origin.strip()]
    CORS(app, resources={r"/api/*": {"origins": allowed_list}, r"/healthz": {"origins": allowed_list}})

Database.init_db()


@app.route("/healthz", methods=["GET"])
def api_health():
    return jsonify({"status": "healthy", "service": "SEDS Standalone", "version": "2.0.0"}), 200


@app.route("/")
def serve_index():
    return Response(HTML_PAGE, mimetype="text/html")


@app.route("/style.css")
def serve_css():
    return Response(CSS_STYLES, mimetype="text/css")


@app.route("/script.js")
def serve_js():
    return Response(JS_SCRIPT, mimetype="application/javascript")


@app.route("/api/status", methods=["GET"])
def api_status():
    return jsonify({
        "status": "online",
        "system": "Smart Error Detection System (SEDS) Standalone Edition",
        "version": "2.0.0",
        "ai": AIService.get_status(),
        "sandbox": {
            "timeout_seconds": float(os.getenv("EXECUTION_TIMEOUT_SECONDS", "5.0")),
            "secrets_scrubbed": True,
        },
    })


@app.route("/api/detect", methods=["POST"])
def api_detect():
    data = request.get_json(force=True, silent=True) or {}
    code = data.get("code", "")
    consent = bool(data.get("user_consent", False))
    provider = data.get("preferred_provider", "auto")

    errors = ErrorDetector.detect_static(code)
    error_list = []
    for err in errors:
        d = err.to_dict()
        local_expl = ErrorExplainer._explain_locally(err, code)
        d["why"] = local_expl.why
        d["how_to_fix"] = local_expl.how_to_fix
        d["explanation"] = local_expl.to_dict()
        error_list.append(d)

    primary_error = None
    explanation = None
    fix = None

    if errors:
        primary_error = errors[0]
        explanation = ErrorExplainer.explain(primary_error, code, user_consent=consent, preferred_provider=provider).to_dict()
        fix = AutoFixer.generate_fix(primary_error, code, user_consent=consent, preferred_provider=provider).to_dict()

    return jsonify({
        "errors": error_list,
        "count": len(error_list),
        "primary_error": primary_error.to_dict() if primary_error else None,
        "explanation": explanation,
        "fix": fix,
    })



@app.route("/api/run", methods=["POST"])
def api_run():
    data = request.get_json(force=True, silent=True) or {}
    code = data.get("code", "")
    timeout = float(data.get("timeout", os.getenv("EXECUTION_TIMEOUT_SECONDS", "5.0")))
    consent = bool(data.get("user_consent", False))
    provider = data.get("preferred_provider", "auto")

    static_errors = ErrorDetector.detect_static(code)
    if any(e.severity == "error" for e in static_errors):
        primary_err = static_errors[0]
        expl = ErrorExplainer.explain(primary_err, code, user_consent=consent, preferred_provider=provider)
        fix = AutoFixer.generate_fix(primary_err, code, user_consent=consent, preferred_provider=provider)

        session_id = Database.save_session(
            title="Static Error Detected",
            source_code=code,
            error_type=primary_err.error_type,
            error_line=primary_err.line,
            error_message=primary_err.message,
            applied_fix=fix.fixed_code if fix.is_valid else None,
            execution_output=f"Static Syntax Check Failed on Line {primary_err.line}",
        )
        Database.log_error(
            error_type=primary_err.error_type,
            error_message=primary_err.message,
            line=primary_err.line,
            column=primary_err.column,
            source_snippet=primary_err.source_snippet,
            session_id=session_id,
            fixed_successfully=fix.is_valid,
            provider_used=expl.provider,
        )

        return jsonify({
            "stdout": "",
            "stderr": f"Static Error Detected: {primary_err.error_type} on Line {primary_err.line}: {primary_err.message}",
            "exit_code": 1,
            "duration_ms": 0.0,
            "timed_out": False,
            "errors": [e.to_dict() for e in static_errors],
            "primary_error": primary_err.to_dict(),
            "explanation": expl.to_dict(),
            "fix": fix.to_dict(),
            "security_notice": "Static syntax check caught issue prior to execution.",
            "session_id": session_id,
        })

    run_result = CodeRunner.run_code(code, timeout=timeout)
    detected_errors = []
    primary_err = None
    explanation = None
    fix = None

    if run_result.exit_code != 0:
        detected_errors = ErrorDetector.detect_all(code, runtime_stderr=run_result.stderr)
        if detected_errors:
            primary_err = detected_errors[0]
            expl = ErrorExplainer.explain(primary_err, code, user_consent=consent, preferred_provider=provider)
            explanation = expl.to_dict()
            fix_obj = AutoFixer.generate_fix(primary_err, code, user_consent=consent, preferred_provider=provider)
            fix = fix_obj.to_dict()

    session_id = Database.save_session(
        title="Code Execution Run",
        source_code=code,
        error_type=primary_err.error_type if primary_err else None,
        error_line=primary_err.line if primary_err else None,
        error_message=primary_err.message if primary_err else None,
        applied_fix=fix.get("fixed_code") if fix and fix.get("is_valid") else None,
        execution_output=run_result.stdout or run_result.stderr,
    )

    if primary_err:
        Database.log_error(
            error_type=primary_err.error_type,
            error_message=primary_err.message,
            line=primary_err.line,
            column=primary_err.column,
            source_snippet=primary_err.source_snippet,
            session_id=session_id,
            fixed_successfully=fix.get("is_valid", False) if fix else False,
            provider_used=explanation.get("provider", "local") if explanation else "local",
        )

    return jsonify({
        "stdout": run_result.stdout,
        "stderr": run_result.stderr,
        "exit_code": run_result.exit_code,
        "duration_ms": run_result.duration_ms,
        "timed_out": run_result.timed_out,
        "errors": [e.to_dict() for e in detected_errors],
        "primary_error": primary_err.to_dict() if primary_err else None,
        "explanation": explanation,
        "fix": fix,
        "security_notice": run_result.security_notice,
        "session_id": session_id,
    })


@app.route("/api/fix", methods=["POST"])
def api_fix():
    data = request.get_json(force=True, silent=True) or {}
    code = data.get("code", "")
    err_dict = data.get("error", {})
    consent = bool(data.get("user_consent", False))
    provider = data.get("preferred_provider", "auto")

    if not err_dict:
        errs = ErrorDetector.detect_static(code)
        if not errs:
            return jsonify({"error": "No error provided or detected to fix."}), 400
        error_obj = errs[0]
    else:
        error_obj = DetectedError(
            error_type=err_dict.get("error_type", "SyntaxError"),
            message=err_dict.get("message", ""),
            line=err_dict.get("line", 1),
            column=err_dict.get("column", 1),
            source_snippet=err_dict.get("source_snippet", ""),
            category=err_dict.get("category", "syntax"),
            details=err_dict.get("details", {}),
        )

    fix = AutoFixer.generate_fix(error_obj, code, user_consent=consent, preferred_provider=provider)
    return jsonify({"fix": fix.to_dict()})


@app.route("/api/scan", methods=["POST"])
def api_scan():
    data = request.get_json(force=True, silent=True) or {}
    folder_path = data.get("folder_path", "").strip()
    if not folder_path:
        return jsonify({"error": "folder_path is required."}), 400

    try:
        report_data = ProjectScanner.scan_directory(folder_path)
        scan_id = Database.save_scan(
            folder_path=report_data["folder_path"],
            total_files=report_data["total_files"],
            passed_files=report_data["passed_files"],
            failed_files=report_data["failed_files"],
            report_data=report_data,
        )
        report_data["scan_id"] = scan_id
        return jsonify({"report": report_data})
    except ValueError as val_err:
        return jsonify({"error": str(val_err)}), 404
    except Exception as exc:
        return jsonify({"error": f"Scan failed: {exc}"}), 500


@app.route("/api/analytics", methods=["GET"])
def api_analytics():
    """Generate and return comprehensive analytics metrics and Matplotlib visual charts."""
    try:
        report = AnalyticsEngine.generate_analytics_report()
        return jsonify(report), 200
    except Exception as exc:
        return jsonify({"error": f"Failed to generate analytics: {exc}"}), 500


@app.route("/api/history", methods=["GET"])
def api_history():
    return jsonify({
        "sessions": Database.get_recent_sessions(limit=25),
        "scans": Database.get_scan_history(limit=10),
        "analytics": Database.get_analytics(),
    })


# =============================================================================
# 10. OPTIONAL TKINTER DESKTOP MODE
# =============================================================================

def run_tkinter_gui():
    """Native Tkinter desktop window mode (like original SEDS_fixed.py, upgraded)."""
    import tkinter as tk
    from tkinter import filedialog, messagebox, scrolledtext

    root = tk.Tk()
    root.title("Smart Error Detection System (SEDS) - Desktop Mode")
    root.geometry("1280x800")
    root.configure(bg="#1e1e1e")

    # Build Tkinter UI
    top = tk.Frame(root, bg="#1e1e1e")
    top.pack(fill=tk.X, padx=8, pady=8)
    tk.Label(top, text="Smart Error Detection System", bg="#1e1e1e", fg="white", font=("Arial", 14, "bold")).pack(side=tk.LEFT)
    status_lbl = tk.Label(top, text="Ready", bg="#1e1e1e", fg="#9cdcfe", font=("Arial", 11))
    status_lbl.pack(side=tk.RIGHT)

    panes = tk.PanedWindow(root, orient=tk.HORIZONTAL, bg="#1e1e1e", sashwidth=6)
    panes.pack(fill=tk.BOTH, expand=True, padx=8, pady=4)

    left = tk.Frame(panes, bg="#1e1e1e")
    right = tk.Frame(panes, bg="#1e1e1e")
    panes.add(left, width=650)
    panes.add(right, width=600)

    tk.Label(left, text="Python Code Editor", bg="#1e1e1e", fg="white", font=("Arial", 11, "bold")).pack(anchor="w")
    editor = scrolledtext.ScrolledText(left, wrap=tk.NONE, bg="#101010", fg="#d4d4d4", insertbackground="white", font=("Consolas", 11), undo=True)
    editor.pack(fill=tk.BOTH, expand=True, pady=4)
    editor.insert("1.0", "numbers = [10, 20, 30\\nprint(numbers)\\n")

    tk.Label(right, text="AI Error Explanation (7 Dimensions)", bg="#1e1e1e", fg="white", font=("Arial", 11, "bold")).pack(anchor="w")
    expl_box = scrolledtext.ScrolledText(right, height=10, wrap=tk.WORD, bg="#252526", fg="#9cdcfe", font=("Consolas", 10))
    expl_box.pack(fill=tk.X, pady=4)

    tk.Label(right, text="AI Suggested Fix / Candidate Code", bg="#1e1e1e", fg="white", font=("Arial", 11, "bold")).pack(anchor="w")
    fix_box = scrolledtext.ScrolledText(right, height=8, wrap=tk.NONE, bg="#252526", fg="#ce9178", font=("Consolas", 10))
    fix_box.pack(fill=tk.X, pady=4)

    last_fix: List[Optional[str]] = [None]

    def on_apply_fix():
        if last_fix[0]:
            editor.delete("1.0", tk.END)
            editor.insert("1.0", last_fix[0])
            status_lbl.config(text="Fix applied - click Run to execute")
        else:
            messagebox.showinfo("SEDS", "No candidate fix to apply.")

    fix_btns = tk.Frame(right, bg="#1e1e1e")
    fix_btns.pack(fill=tk.X, pady=4)
    tk.Button(fix_btns, text="Apply Fix", command=on_apply_fix, bg="#16a34a", fg="white", padx=10, pady=4).pack(side=tk.LEFT, padx=2)

    tk.Label(right, text="Terminal Output", bg="#1e1e1e", fg="white", font=("Arial", 11, "bold")).pack(anchor="w")
    term_box = scrolledtext.ScrolledText(right, wrap=tk.WORD, bg="#0c0c0c", fg="#00ff66", font=("Consolas", 10))
    term_box.pack(fill=tk.BOTH, expand=True, pady=4)

    def on_run():
        code = editor.get("1.0", "end-1c")
        term_box.delete("1.0", tk.END)
        expl_box.delete("1.0", tk.END)
        fix_box.delete("1.0", tk.END)
        last_fix[0] = None

        # Check static
        static_errs = ErrorDetector.detect_static(code)
        if any(e.severity == "error" for e in static_errs):
            err = static_errs[0]
            expl = ErrorExplainer.explain(err, code)
            fix = AutoFixer.generate_fix(err, code)
            status_lbl.config(text=f"Error: {err.error_type}")
            expl_box.insert(tk.END, f"1. WHAT: {expl.what}\\n2. WHERE: {expl.where}\\n3. WHY: {expl.why}\\n4. CAUSE: {expl.cause}\\n5. AFFECTED: {expl.affected}\\n6. HOW TO FIX: {expl.how_to_fix}\\n")
            if fix.fixed_code:
                last_fix[0] = fix.fixed_code
                fix_box.insert(tk.END, fix.fixed_code)
            term_box.insert(tk.END, f"Static Check Failed on Line {err.line}: {err.message}\\n")
            return

        res = CodeRunner.run_code(code)
        if res.stdout:
            term_box.insert(tk.END, res.stdout)
        if res.stderr:
            term_box.insert(tk.END, res.stderr)

        if res.exit_code == 0:
            status_lbl.config(text="Success (Exit 0)")
            expl_box.insert(tk.END, "Program executed successfully with 0 errors.\\n")
        else:
            all_errs = ErrorDetector.detect_all(code, runtime_stderr=res.stderr)
            if all_errs:
                err = all_errs[0]
                expl = ErrorExplainer.explain(err, code)
                fix = AutoFixer.generate_fix(err, code)
                status_lbl.config(text=f"Error: {err.error_type}")
                expl_box.insert(tk.END, f"1. WHAT: {expl.what}\\n2. WHERE: {expl.where}\\n3. WHY: {expl.why}\\n4. CAUSE: {expl.cause}\\n5. AFFECTED: {expl.affected}\\n6. HOW TO FIX: {expl.how_to_fix}\\n")
                if fix.fixed_code:
                    last_fix[0] = fix.fixed_code
                    fix_box.insert(tk.END, fix.fixed_code)

    def on_open():
        p = filedialog.askopenfilename(filetypes=[("Python files", "*.py"), ("All", "*.*")])
        if p:
            with open(p, "r", encoding="utf-8", errors="replace") as f:
                editor.delete("1.0", tk.END)
                editor.insert("1.0", f.read())

    def on_save():
        p = filedialog.asksaveasfilename(defaultextension=".py")
        if p:
            with open(p, "w", encoding="utf-8") as f:
                f.write(editor.get("1.0", "end-1c"))

    btn_bar = tk.Frame(left, bg="#1e1e1e")
    btn_bar.pack(fill=tk.X, pady=4)
    tk.Button(btn_bar, text="Run", command=on_run, bg="#0e639c", fg="white", padx=12, pady=4).pack(side=tk.LEFT, padx=2)
    tk.Button(btn_bar, text="Open", command=on_open, bg="#333", fg="white", padx=10, pady=4).pack(side=tk.LEFT, padx=2)
    tk.Button(btn_bar, text="Save", command=on_save, bg="#333", fg="white", padx=10, pady=4).pack(side=tk.LEFT, padx=2)
    tk.Button(btn_bar, text="Clear", command=lambda: editor.delete("1.0", tk.END), bg="#333", fg="white", padx=10, pady=4).pack(side=tk.LEFT, padx=2)

    root.mainloop()


# =============================================================================
# 11. MAIN LAUNCHER ENTRY POINT
# =============================================================================

def main():
    if "--tkinter" in sys.argv:
        print("[*] Starting SEDS in Native Tkinter Desktop Mode...")
        run_tkinter_gui()
        return

    print("=" * 65)
    print(" SMART ERROR DETECTION SYSTEM (SEDS) 2.0 - STANDALONE ALL-IN-ONE")
    print(" Tagline: Detect. Fix. Run. Automatically.")
    print("=" * 65)

    Database.init_db()
    port = int(os.getenv("PORT", os.getenv("SEDS_PORT", "5000")))
    host = os.getenv("SEDS_HOST", "0.0.0.0")
    url = f"http://127.0.0.1:{port}"

    print("[*] SQLite Database ready at seds.db")
    print(f"[*] SEDS Web IDE accessible at: {url}")
    print("[*] Press Ctrl+C in terminal to stop server.\\n")

    if "--no-browser" not in sys.argv:
        try:
            webbrowser.open(url)
        except Exception:
            pass

    app.run(host=host, port=port, debug=False)


if __name__ == "__main__":
    main()
