module
public import FiniteMoments
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite total variation, test functions, and coverage overlap

All sums and weights are rational. Total variation uses half the L1 distance.
The test-function estimate only needs equal normalized masses; the coverage
comparison additionally assumes nonnegative weights. No probability or
asymptotic theorem is imported.
-/

namespace Erdos156MomentDeficit

open scoped BigOperators

variable {α : Type*}

/-- Total variation on a common finite support, with the half-L1 convention. -/
def totalVariation (s : Finset α) (p q : α → ℚ) : ℚ :=
  (∑ a ∈ s, |p a - q a|) / 2

theorem tv_nonneg (s : Finset α) (p q : α → ℚ) :
    0 ≤ totalVariation s p q := by
  unfold totalVariation
  exact div_nonneg (Finset.sum_nonneg fun a _ ↦ abs_nonneg (p a - q a))
    (by norm_num)

theorem tv_comm (s : Finset α) (p q : α → ℚ) :
    totalVariation s p q = totalVariation s q p := by
  unfold totalVariation
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ abs_sub_comm (p a) (q a)

/-- A bounded test function changes expectation by at most its range times TV.
Nonnegativity of the two weight functions is not required for this algebraic
estimate; their normalized masses make the centered constant cancel. -/
theorem expect_sub_le_osc_mul_tv
    (s : Finset α) (p q f : α → ℚ) (lo hi : ℚ)
    (hp : ∑ a ∈ s, p a = 1) (hq : ∑ a ∈ s, q a = 1)
    (_hlohi : lo ≤ hi)
    (hf : ∀ a ∈ s, lo ≤ f a ∧ f a ≤ hi) :
    expect s p f - expect s q f ≤ (hi - lo) * totalVariation s p q := by
  let c : ℚ := (lo + hi) / 2
  let R : ℚ := (hi - lo) / 2
  have hcenter :
      (∑ a ∈ s, (p a - q a) * (f a - c)) =
        expect s p f - expect s q f := by
    simp only [expect, mul_sub, sub_mul, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp, hq]
    ring
  rw [← hcenter]
  calc
    (∑ a ∈ s, (p a - q a) * (f a - c))
        ≤ ∑ a ∈ s, |p a - q a| * R := by
      apply Finset.sum_le_sum
      intro a ha
      have hfc : |f a - c| ≤ R := by
        apply abs_le.mpr
        dsimp [c, R]
        constructor <;> linarith [(hf a ha).1, (hf a ha).2]
      calc
        (p a - q a) * (f a - c)
            ≤ |(p a - q a) * (f a - c)| := le_abs_self _
        _ = |p a - q a| * |f a - c| := abs_mul _ _
        _ ≤ |p a - q a| * R :=
          mul_le_mul_of_nonneg_left hfc (abs_nonneg _)
    _ = (hi - lo) * totalVariation s p q := by
      rw [← Finset.sum_mul]
      dsimp [R, totalVariation]
      ring

/-- Symmetric bounded-test comparison. -/
theorem abs_expect_sub_le_osc_mul_tv
    (s : Finset α) (p q f : α → ℚ) (lo hi : ℚ)
    (hp : ∑ a ∈ s, p a = 1) (hq : ∑ a ∈ s, q a = 1)
    (hlohi : lo ≤ hi)
    (hf : ∀ a ∈ s, lo ≤ f a ∧ f a ≤ hi) :
    |expect s p f - expect s q f| ≤ (hi - lo) * totalVariation s p q := by
  apply abs_le.mpr
  constructor
  · have h := expect_sub_le_osc_mul_tv s q p f lo hi hq hp hlohi hf
    rw [tv_comm s q p] at h
    linarith
  · exact expect_sub_le_osc_mul_tv s p q f lo hi hp hq hlohi hf

/-- For normalized masses, total variation equals one minus the shared mass.
The identity itself is algebraic and does not require nonnegative weights. -/
theorem tv_eq_one_sub_overlap
    (s : Finset α) (p q : α → ℚ)
    (hp : ∑ a ∈ s, p a = 1) (hq : ∑ a ∈ s, q a = 1) :
    totalVariation s p q = 1 - ∑ a ∈ s, min (p a) (q a) := by
  have hpoint : ∀ a ∈ s,
      |p a - q a| = p a + q a - 2 * min (p a) (q a) := by
    intro a _
    rcases le_total (p a) (q a) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hsum := Finset.sum_congr rfl hpoint
  unfold totalVariation
  rw [hsum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp, hq]
  ring

/-- Every good support point contributes at least the smaller of two certified
mass lower bounds. Outside the good set, nonnegative weights prevent loss. -/
theorem overlap_ge_card_mul_min
    (s good : Finset α) (p q : α → ℚ) (lp lq : ℚ)
    (hsub : good ⊆ s)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hq : ∀ a ∈ s, 0 ≤ q a)
    (hgood : ∀ a ∈ good, lp ≤ p a ∧ lq ≤ q a) :
    (good.card : ℚ) * min lp lq ≤ ∑ a ∈ s, min (p a) (q a) := by
  calc
    (good.card : ℚ) * min lp lq = ∑ _a ∈ good, min lp lq := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ good, min (p a) (q a) := by
      apply Finset.sum_le_sum
      intro a ha
      exact min_le_min (hgood a ha).1 (hgood a ha).2
    _ ≤ ∑ a ∈ s, min (p a) (q a) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun a ha _ ↦ le_min (hp a ha) (hq a ha))

/-- Finite coverage gives an explicit upper bound on TV. This is the bridge
from arithmetic representation counts to a distributional obstruction. -/
theorem tv_le_one_sub_card_mul_min
    (s good : Finset α) (p q : α → ℚ) (lp lq : ℚ)
    (hsub : good ⊆ s)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hq : ∀ a ∈ s, 0 ≤ q a)
    (hpMass : ∑ a ∈ s, p a = 1) (hqMass : ∑ a ∈ s, q a = 1)
    (hgood : ∀ a ∈ good, lp ≤ p a ∧ lq ≤ q a) :
    totalVariation s p q ≤ 1 - (good.card : ℚ) * min lp lq := by
  rw [tv_eq_one_sub_overlap s p q hpMass hqMass]
  exact sub_le_sub_left (overlap_ge_card_mul_min s good p q lp lq
    hsub hp hq hgood) 1

end Erdos156MomentDeficit
