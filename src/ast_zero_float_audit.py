#!/usr/bin/env python3
"""AST zero-float audit for PerronSliceVacuum exact verification suite.

Verifies that zero floating-point literals, float conversions, numerical evaluation
routines, or floating-point libraries appear in `src/exact_verify.py` or
`tests/test_perron_slice_vacuum.py`.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "math", "decimal", "matplotlib", "cmath"}
FORBIDDEN_CALLS = {"float", "Float", "evalf", "n", "N", "nroots", "nsolve", "complex"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path}:{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"{path}:{node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden attribute call .{node.func.attr}()")
    return violations


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    targets = [
        root / "src" / "exact_verify.py",
        root / "tests" / "test_perron_slice_vacuum.py",
    ]
    all_violations: list[str] = []
    for target in targets:
        if not target.exists():
            all_violations.append(f"Missing target file: {target}")
        else:
            all_violations.extend(audit_file(target))
    if all_violations:
        for v in all_violations:
            print("VIOLATION:", v)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASS: 0 violations across {len(targets)} files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
