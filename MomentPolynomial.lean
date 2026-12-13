module
public import FiniteMoments
public import FiniteTV
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A quartic certificate separating finite signed-sum laws

The certificate theorem has explicit reference-law moment hypotheses. It does
not assert that a uniform grid or a maximal Sidon set satisfies those hypotheses;
those adapters are separate proof obligations.
-/

namespace Erdos156MomentDeficit

open scoped BigOperators

variable {α : Type*}

/-- A polynomial nonnegative in expectation for signed triple laws with
the required fourth-moment inequality. -/
def quarticWitness (z : ℚ) : ℚ :=
  z ^ 4 - (7 / 18) * z ^ 2 + 7 / 432

theorem quartic_scalar_nonneg (v k : ℚ) (hk : 7 * v ^ 2 ≤ 3 * k) :
    0 ≤ k - (7 / 18) * v + 7 / 432 := by
  nlinarith [sq_nonneg (v - 1 / 12)]

theorem expect_quartic (s : Finset α) (w f : α → ℚ)
    (hw : ∑ a ∈ s, w a = 1) :
    expect s w (fun a ↦ quarticWitness (f a)) =
      expect s w (fun a ↦ f a ^ 4) -
        (7 / 18) * expect s w (fun a ↦ f a ^ 2) + 7 / 432 := by
  simp only [quarticWitness, expect_add, expect_sub, expect_const_mul,
    expect_const s w hw]

theorem expect_quartic_nonneg (s : Finset α) (w f : α → ℚ)
    (hw : ∑ a ∈ s, w a = 1)
    (hk : 7 * (expect s w (fun a ↦ f a ^ 2)) ^ 2 ≤
      3 * expect s w (fun a ↦ f a ^ 4)) :
    0 ≤ expect s w (fun a ↦ quarticWitness (f a)) := by
  rw [expect_quartic s w f hw]
  exact quartic_scalar_nonneg _ _ hk

theorem iid_quartic_nonneg (s : Finset α) (w f : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hmass : ∑ a ∈ s, w a = 1) :
    0 ≤ tripleExpect s w s w s w
      (fun a b c ↦ quarticWitness (f a + f b - f c - expect s w f)) := by
  have hk := iid_signed_triple_central_kurtosis s w f hw hmass
  have hid : tripleExpect s w s w s w
      (fun a b c ↦ quarticWitness (f a + f b - f c - expect s w f)) =
      tripleExpect s w s w s w
        (fun a b c ↦ (f a + f b - f c - expect s w f) ^ 4) -
      (7 / 18) * tripleExpect s w s w s w
        (fun a b c ↦ (f a + f b - f c - expect s w f) ^ 2) + 7 / 432 := by
    simp only [tripleExpect, quarticWitness, expect_add, expect_sub,
      expect_const_mul, expect_const s w hmass]
  rw [hid]
  exact quartic_scalar_nonneg _ _ hk

theorem quartic_lower (z : ℚ) : -(7 / 324) ≤ quarticWitness z := by
  unfold quarticWitness
  nlinarith [sq_nonneg (z ^ 2 - 7 / 36)]

/-- A rational bound for the oscillation on the centered common support. -/
theorem quartic_range (z : ℚ)
    (hzlo : -(377 / 250) ≤ z) (hzhi : z ≤ 377 / 250) :
    -(7 / 324) ≤ quarticWitness z ∧
      quarticWitness z ≤ 13 / 3 - 7 / 324 := by
  constructor
  · exact quartic_lower z
  · have hzsq : z ^ 2 ≤ (377 / 250 : ℚ) ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr hzhi)
        (show 0 ≤ (377 / 250 : ℚ) + z by linarith)
      nlinarith
    have hf : 0 ≤ ((377 / 250 : ℚ) ^ 2 - z ^ 2) *
        ((377 / 250 : ℚ) ^ 2 + z ^ 2 - 7 / 18) := by
      apply mul_nonneg (sub_nonneg.mpr hzsq)
      nlinarith [sq_nonneg z]
    have hconst : quarticWitness (377 / 250) < 13 / 3 - 7 / 324 := by
      norm_num [quarticWitness]
    unfold quarticWitness at *
    nlinarith [hf]

theorem quartic_rational_margin :
    (13 / 3600 : ℚ) <
      1 / 270 - 1 / (9 * 400 ^ 2) - 1 / 400 ^ 4 := by
  norm_num

/-- A center-shift identity; zero first and third centered moments are exact. -/
theorem expect_quartic_shift (s : Finset α) (q y : α → ℚ)
    (hq : ∑ a ∈ s, q a = 1) (μ : ℚ)
    (hthird : expect s q (fun a ↦ (y a - expect s q y) ^ 3) = 0) :
    expect s q (fun a ↦ quarticWitness (y a - μ)) =
      expect s q (fun a ↦ quarticWitness (y a - expect s q y)) +
      6 * (μ - expect s q y) ^ 2 *
        expect s q (fun a ↦ (y a - expect s q y) ^ 2) -
      (7 / 18) * (μ - expect s q y) ^ 2 + (μ - expect s q y) ^ 4 := by
  have hcenter := expect_center s q y hq
  have he : (fun a ↦ quarticWitness (y a - μ)) =
      (fun a ↦ quarticWitness (y a - expect s q y) -
        (4 * (μ - expect s q y)) * (y a - expect s q y) ^ 3 +
        (6 * (μ - expect s q y) ^ 2) * (y a - expect s q y) ^ 2 +
        ((7 / 9) * (μ - expect s q y) - 4 * (μ - expect s q y) ^ 3) *
          (y a - expect s q y) -
        (7 / 18) * (μ - expect s q y) ^ 2 + (μ - expect s q y) ^ 4) := by
    funext a
    unfold quarticWitness
    ring
  rw [he]
  simp only [expect_add, expect_sub, expect_const_mul, expect_const s q hq,
    hthird, hcenter, mul_zero, sub_zero, add_zero]

theorem expect_quartic_shift_upper (s : Finset α) (q y : α → ℚ)
    (hq : ∑ a ∈ s, q a = 1) (μ : ℚ)
    (hthird : expect s q (fun a ↦ (y a - expect s q y) ^ 3) = 0)
    (hvar : expect s q (fun a ↦ (y a - expect s q y) ^ 2) ≤ 1 / 12)
    (hpoly : expect s q (fun a ↦ quarticWitness (y a - expect s q y)) ≤ -(1 / 270))
    (hmeanlo : -(1 / 400) ≤ μ - expect s q y)
    (hmeanhi : μ - expect s q y ≤ 1 / 400) :
    expect s q (fun a ↦ quarticWitness (y a - μ)) ≤
      -(1 / 270) + 1 / (9 * 400 ^ 2) + 1 / 400 ^ 4 := by
  let d : ℚ := μ - expect s q y
  have hd2 : d ^ 2 ≤ (1 / 400 : ℚ) ^ 2 := by
    have hh := mul_nonneg (show 0 ≤ (1 / 400 : ℚ) - d by dsimp [d]; linarith)
      (show 0 ≤ (1 / 400 : ℚ) + d by dsimp [d]; linarith)
    nlinarith
  have hd4 : d ^ 4 ≤ (1 / 400 : ℚ) ^ 4 := by
    have hh := mul_nonneg (sub_nonneg.mpr hd2)
      (add_nonneg (sq_nonneg (1 / 400 : ℚ)) (sq_nonneg d))
    nlinarith
  have hv := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hvar)
  rw [expect_quartic_shift s q y hq μ hthird]
  change _ ≤ _
  dsimp [d] at hd2 hd4 hv
  nlinarith

/-- Core separation certificate with a fixed support. Hypotheses about the
reference law are explicit and must be supplied by any uniform-grid adapter. -/
theorem finiteMomentSeparation
    (s : Finset α) (p q y : α → ℚ)
    (hp : ∑ a ∈ s, p a = 1) (hq : ∑ a ∈ s, q a = 1)
    (hy : ∀ a ∈ s, (-1 : ℚ) ≤ y a ∧ y a ≤ 2)
    (huLo : (1 / 2 : ℚ) ≤ expect s q y)
    (huHi : expect s q y ≤ 101 / 200)
    (hk : 7 * (expect s p (fun a ↦ (y a - expect s p y) ^ 2)) ^ 2 ≤
      3 * expect s p (fun a ↦ (y a - expect s p y) ^ 4))
    (hthird : expect s q (fun a ↦ (y a - expect s q y) ^ 3) = 0)
    (hvar : expect s q (fun a ↦ (y a - expect s q y) ^ 2) ≤ 1 / 12)
    (hpoly : expect s q
      (fun a ↦ quarticWitness (y a - expect s q y)) ≤ -(1 / 270)) :
    (1 / 1200 : ℚ) < totalVariation s p q := by
  by_contra h
  have htv : totalVariation s p q ≤ 1 / 1200 := le_of_not_gt h
  have hmup := expect_sub_le_osc_mul_tv s p q y (-1) 2 hp hq (by norm_num) hy
  have hmlo := expect_sub_le_osc_mul_tv s q p y (-1) 2 hq hp (by norm_num) hy
  rw [← tv_comm s p q] at hmlo
  have hdhi : expect s p y - expect s q y ≤ 1 / 400 := by linarith
  have hdlo : -(1 / 400 : ℚ) ≤ expect s p y - expect s q y := by linarith
  have hlow : 0 ≤ expect s p (fun a ↦ quarticWitness (y a - expect s p y)) :=
    expect_quartic_nonneg s p (fun a ↦ y a - expect s p y) hp hk
  have hupp := expect_quartic_shift_upper s q y hq (expect s p y)
    hthird hvar hpoly hdlo hdhi
  have hbound : ∀ a ∈ s,
      -(7 / 324 : ℚ) ≤ quarticWitness (y a - expect s p y) ∧
        quarticWitness (y a - expect s p y) ≤ 13 / 3 - 7 / 324 := by
    intro a ha
    apply quartic_range
    · linarith [(hy a ha).1]
    · linarith [(hy a ha).2]
  have htest := expect_sub_le_osc_mul_tv s p q
    (fun a ↦ quarticWitness (y a - expect s p y))
    (-(7 / 324)) (13 / 3 - 7 / 324) hp hq (by norm_num) hbound
  have hgap := quartic_rational_margin
  nlinarith

end Erdos156MomentDeficit
