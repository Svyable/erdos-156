# erdos-156 — maximal Sidon sets, phase rigidity

Territory staked Dec 13, 2026: Erdős #156 had no Svyable repo; its
strongest piece was buried in unsolved-math-lab. This repo names the lane.

## Exact target
Inclusion-maximal strong Sidon sets `A ⊆ [1,N]`, `m=|A|`: how small can
`m` be? Upper-existence/optimality remains open; this repo claims neither.

## What is proved (PURE piece, provenance)
Phase-rigidity lower coefficient: `15(N-2m^2) < 7 max(2N, m^3)` for
`N>=2`, hence for every rational `c < 15/7`, eventually `cN < m^3`.
Lean 4.36.0 + pinned Mathlib, warnings fatal, clean replay exit 0,
22 transitive audits standard axioms only —
[unsolved-math-lab PR #164](https://github.com/Svyable/unsolved-math-lab/pull/164) head `f9d6b99`.
Mechanism: radial cube `z -> |z|^2 z`, disk polynomial
`27(H^2-e^2)^2 <= 32 H^3 (Re z)^3`, phase-sensitive Chebyshev tangent
certificate, total variation `> 1/15`.

## Residual / next flip
Port the Lean lane here at the pinned toolchain and replay; then attack
the gap between lower coefficient `15/7` and the upper construction, or
prove the tangent certificate is sharp. Candidate-novel mechanism,
priority unaudited — no priority claim.

## Labels
PURE lower-constant variant / open upper existence. `check.py` verifies
the threshold algebra with falsifier (`c=15/7` excluded) + boundary
controls; it is not the Lean proof.
