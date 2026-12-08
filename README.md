# Self-Contained Perron Theory for Strictly Positive Kernels, Symmetrized Reversible Vacua, and Equivariant Spectral Enclosures for Coupled $\mathbb{Z}_2$ Lattice Gauge Slices

- **AIRR.SCIENCE Record:** [`ARR-2026-2YDE42KFDY8Y3AA0`](https://airr.science/papers/ARR-2026-2YDE42KFDY8Y3AA0/) (Version 2)
- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden, `editor@airr.science`)
- **Code License:** MIT (`lean/`, `src/`, `tests/`, `scripts/`); **Manuscript:** CC-BY-4.0; **Data/Metadata:** CC0-1.0

## Verification Quickstart

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build and axiom audit (35 theorems)
cd lean
lean -DwarningAsError=true -o PerronSliceVacuum.olean PerronSliceVacuum.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST zero-float audit + 7 exact rational/symbolic suites + pytest
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
