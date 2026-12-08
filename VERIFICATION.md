# Verification Summary — ARR-2026-2YDE42KFDY8Y3AA0 (Version 2)

- **Lean 4.36.0 Standalone Zero-Mathlib Core:** `lean/PerronSliceVacuum.lean` + `lean/AuditAxioms.lean` built with `-DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`). All `35` audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **AST Zero-Float Python/SymPy Suite:** `src/ast_zero_float_audit.py` PASS (`0` violations across `src/exact_verify.py` and `tests/test_perron_slice_vacuum.py`); `src/exact_verify.py` PASS (`7/7` exact rational/symbolic suites); `pytest -W error -v` PASS (`8/8`).
- **Presentation & Hygiene:** Bold vertical Page-1 `AIRR.SCIENCE` left-margin stamp verified via `check_pdf_presentation.py` (`0` errors); `0` overfull hboxes; `0` undefined citations/references; canonical `https://airr.science/papers/` links throughout.
