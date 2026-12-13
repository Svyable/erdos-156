module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators ComplexConjugate
open Complex

noncomputable section

variable {α : Type*}

/-- The complex expectation uses exact rational probability weights. -/
def cExpect (s : Finset α) (w : α → ℚ) (z : α → ℂ) : ℂ :=
  ∑ a ∈ s, (w a : ℂ) * z a

theorem cExpect_mass (s : Finset α) (w : α → ℚ)
    (hm : ∑ a ∈ s, w a = 1) : ∑ a ∈ s, (w a : ℂ) = 1 := by
  exact_mod_cast hm

/-- The first and second unit-circle moments cannot be chosen independently. -/
theorem two_harmonic_constraint (s : Finset α) (w : α → ℚ) (z : α → ℂ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hm : ∑ a ∈ s, w a = 1)
    (hz : ∀ a ∈ s, ‖z a‖ = 1) :
    2 * ‖cExpect s w z‖ ^ 2 - 1 ≤ ‖cExpect s w (fun a => z a ^ 2)‖ := by
  let m := cExpect s w z
  let v := cExpect s w (fun a => z a ^ 2)
  have hmass := cExpect_mass s w hm
  have hmassR : ∑ a ∈ s, (w a : ℝ) = 1 := by exact_mod_cast hm
  have hcenter : cExpect s w (fun a => (z a - m)^2) = v - m^2 := by
    calc
      _ = ∑ a ∈ s, ((w a : ℂ)*z a^2 - 2*m*((w a : ℂ)*z a) + (w a : ℂ)*m^2) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = v - 2*m*m + 1*m^2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hmass, v, m, cExpect]
      _ = _ := by ring
  have hv : ∑ a ∈ s, (w a : ℝ) * ‖z a - m‖^2 = 1 - ‖m‖^2 := by
    have hcross : ∑ a ∈ s, (w a : ℝ) * (z a * conj m).re = Complex.normSq m := by
      have hcomplex : ∑ a ∈ s, (w a : ℂ) * (z a * conj m) = m * conj m := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        rfl
      have he := congrArg Complex.re hcomplex
      rw [Complex.mul_conj] at he
      change Complex.reCLM (∑ a ∈ s, (w a : ℂ) * (z a * conj m)) = _ at he
      rw [map_sum] at he
      simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, zero_mul, sub_zero, Complex.ofReal_re] using he
    calc
      _ = ∑ a ∈ s, ((w a : ℝ)*1 + (w a : ℝ)*Complex.normSq m -
          2*((w a : ℝ)*(z a * conj m).re)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq (z a), hz a ha]
        ring
      _ = 1 - ‖m‖^2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
          hcross, hmassR, Complex.normSq_eq_norm_sq]
        ring
  have hdev : ‖v - m^2‖ ≤ 1 - ‖m‖^2 := by
    rw [← hcenter, ← hv]
    unfold cExpect
    calc
      _ ≤ ∑ a ∈ s, ‖(w a : ℂ) * (z a-m)^2‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [norm_mul, Complex.norm_ratCast, norm_pow,
          abs_of_nonneg (by exact_mod_cast hw a ha)]
  have htri := norm_sub_le v (v - m^2)
  have he : v - (v - m^2) = m^2 := by ring
  rw [he, norm_pow] at htri
  change 2*‖m‖^2 - 1 ≤ ‖v‖
  linarith only [hdev, htri]

/-- Exact scalar gap. The two harmonic lower/upper constraints at TV <=1/35
are incompatible; constants do not rely on floating point. -/
theorem two_harmonic_scalar_gap (u v p q δ : ℝ)
    (hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hC : 2*u^2-1 ≤ v)
    (hP : p = u^3) (hQ : q = v^3)
    (hfirst : (125/216 : ℝ) + 2/35 < p + 2*δ)
    (hsecond : q ≤ 2*δ) : (1/35 : ℝ) < δ := by
  by_contra! hδ
  have hu' : 5/6 < u := by
    by_contra! h
    have hc := pow_le_pow_left₀ hu h 3
    rw [← hP] at hc
    norm_num at hc
    linarith only [hc,hfirst,hδ]
  have hv' : 7/18 < v := by
    have hs := pow_lt_pow_left₀ hu' (by norm_num : (0:ℝ) ≤ 5/6) (by decide : (2:ℕ) ≠ 0)
    norm_num at hs
    linarith only [hs,hC]
  have hc := pow_lt_pow_left₀ hv' (by norm_num : (0:ℝ) ≤ 7/18) (by decide : (3:ℕ) ≠ 0)
  rw [← hQ] at hc
  norm_num at hc
  linarith only [hc,hsecond,hδ]

/-- The character of the additive rational line, with real frequency k. -/
def phase (k : ℝ) (x : ℚ) : ℂ :=
  Complex.exp (Complex.I * ((k * (x : ℝ) : ℝ) : ℂ))

theorem phase_norm (k : ℝ) (x : ℚ) : ‖phase k x‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_add (k : ℝ) (x y : ℚ) :
    phase k (x+y) = phase k x * phase k y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg (k : ℝ) (x : ℚ) :
    phase k (-x) = conj (phase k x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [Rat.cast_neg, mul_neg, Complex.ofReal_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  ring

theorem phase_double (k : ℝ) (x : ℚ) :
    phase (2*k) x = phase k x ^ 2 := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Character tests pay exactly the half-L1 convention's factor two. -/
theorem complex_tv_bound (s : Finset α) (p q : α → ℚ) (z : α → ℂ)
    (hz : ∀ a ∈ s, ‖z a‖=1) :
    ‖cExpect s p z-cExpect s q z‖ ≤
      ∑ a ∈ s, ((|p a-q a| : ℚ) : ℝ) := by
  have he : cExpect s p z-cExpect s q z =
      ∑ a ∈ s, ((p a-q a : ℚ) : ℂ)*z a := by
    simp only [cExpect, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ a ∈ s, ‖((p a-q a : ℚ) : ℂ)*z a‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [norm_mul, hz a ha, mul_one, Complex.norm_ratCast, Rat.cast_abs]

end
end Erdos156MomentDeficit
