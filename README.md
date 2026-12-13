# erdos-156 — maximal Sidon sets, phase rigidity

Inclusion-maximal strong Sidon sets `A ⊆ [1,N]`, `m = |A|`: how small
can `m` be? Upper-existence/optimality for Erdős #156 remains open;
this repo claims neither. Label: **PURE lower-constant variant**,
candidate-novel mechanism, priority unaudited — no priority claim.

## What is proved

Phase-rigidity lower coefficient, in eventual rational quantifier form
(`sharp_eventual_lower_constant`): for every rational `c < 144/67`
there exists `N0` such that every maximal strong Sidon `A ⊆ [1,N]`
with `N ≥ N0` has `cN < m^3`. Finite form
(`maximalStrongSidon_sharp_gap`), for `N ≥ 2`:

```
144 (N - 2m^2) < 67 max(2N, m^3)
```

with cubic branch for `N ≥ 108000` and effective coefficients
`144 L N < (67L + 288) m^3` (`sharp_gap_cubic_branch`,
`sharp_effective_coefficient`). This improves the ported
`15/7 = 2.142857…` coefficient (below) to `144/67 = 2.149253…`.

Mechanism: radial cube `z ↦ |z|²z`, phase-sensitive Chebyshev tangent
certificate between the first and third centered-grid harmonics,
total variation `> 5/72`. The gain over `15/7` is one exact step:
the disk inequality `27(H²-e²)² ≤ 32H³(Re z)³` does not use
`‖z‖² ≥ (Re z)²`. In the regime `3e ≤ H` (the first harmonic:
`H ≥ 0.6366`, `e = 5/36`) that constraint is active and the sharp
bound is `(Re z)³ ≥ H - e` (`radial_disk_sharp_large`, equality at
the real point: `radial_disk_sharp_large_eq`). The third harmonic
(`K ≥ 0.2122 < 3e`) stays on the disk inequality, whose polynomial
certificate equality branches are `A = 3q²` / `4A = 3q²`
(`cubic_disk_polynomial_eq_iff`). The tangent certificate is sharp
as a function of the first real moment alone
(`third_harmonic_tangent_sharp`).

Certificate ceiling: with exact `H = 2/π`, `K = 2/(3π)`, sharp disk
bounds and the tangent certificate, the largest provable TV gap is
`δ* ≈ 0.069602`, coefficient `2/(1-δ*) ≈ 2.14961` (float diagnostic
in `check_sharp.py`). `5/72` sits within `0.02%` of that ceiling;
further gain needs joint harmonics / Toeplitz positivity, not
certificate tuning.

## Provenance / port

The `15/7` lane (`PhaseRigidity`, `PhaseGrid`, `PhaseSidon` and their
dependency closure, `PHASE-PROOF.md`, `check_phase.py`,
`audit_phase.py`, `PhaseAudit.lean`) is ported byte-identical from
[unsolved-math-lab PR #164](https://github.com/Svyable/unsolved-math-lab/pull/164)
head `f9d6b9978d90c09325f1bd6e31a95fe0317002d0`, at the same pinned
toolchain (Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
warnings fatal). `PhaseSharp.lean` is new here and imports the ported
lane unchanged; the original `15/7` theorems remain available.

## Replay

```
lake exe cache get Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Data.Rat.Cast.Order Mathlib.Data.Finset.Card Mathlib.Data.Finset.Prod Mathlib.Data.Int.Interval Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Tactic.FieldSimp Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Analysis.SpecialFunctions.Complex.Log Mathlib.Analysis.Real.Pi.Bounds Mathlib.Algebra.Ring.GeomSum
lake build PhaseRigidity PhaseGrid PhaseSidon PhaseSharp
lake env lean -DwarningAsError=true PhaseAudit.lean | tee phase-audit.log
python3 audit_phase.py phase-audit.log        # 22 audits, standard axioms
lake env lean -DwarningAsError=true PhaseSharpAudit.lean | tee phase-sharp-audit.log
python3 audit_sharp.py phase-sharp-audit.log  # 10 audits, standard axioms
python3 check.py && python3 -O check.py
python3 check_phase.py && python3 -O check_phase.py
python3 check_sharp.py && python3 -O check_sharp.py
```

CI (`.github/workflows/verify.yml`) replays the same at exact head.
Checkers are independent exact-rational controls (positive, boundary
falsifier, essential-hypothesis falsifier), not proofs.

## Residual / next flip

Upper existence and optimality remain open. Next attack: joint
first/second/third Toeplitz positivity or further odd harmonics to
break the two-harmonic ceiling `≈2.14961`, or close the gap toward
the upper construction. No Palomar/upstream submission; Sven's click.
