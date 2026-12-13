module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite independent signed-sum moments

All expectations are finite rational sums. Independence is represented by
iterating three separately normalized weighted sums. No measure-theoretic,
asymptotic, or unproved analytic input is used.

The main inequality only requires centered independent variables with equal
second moments. Identical distributions are a sufficient special case.
-/

namespace Erdos156MomentDeficit

open scoped BigOperators

variable {α β γ : Type*}

/-- Expectation with respect to a finite rational weight function. -/
def expect (s : Finset α) (w f : α → ℚ) : ℚ :=
  ∑ a ∈ s, w a * f a

theorem expect_add (s : Finset α) (w f g : α → ℚ) :
    expect s w (fun a ↦ f a + g a) = expect s w f + expect s w g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (s : Finset α) (w f g : α → ℚ) :
    expect s w (fun a ↦ f a - g a) = expect s w f - expect s w g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_const (s : Finset α) (w f : α → ℚ) (c : ℚ) :
    expect s w (fun a ↦ f a * c) = expect s w f * c := by
  simp [expect, ← mul_assoc, Finset.sum_mul]

theorem expect_const_mul (s : Finset α) (w f : α → ℚ) (c : ℚ) :
    expect s w (fun a ↦ c * f a) = c * expect s w f := by
  simp_rw [mul_comm c, expect_mul_const]

theorem expect_const (s : Finset α) (w : α → ℚ)
    (hw : ∑ a ∈ s, w a = 1) (c : ℚ) : expect s w (fun _ ↦ c) = c := by
  simp [expect, ← Finset.sum_mul, hw]

theorem expect_nonneg (s : Finset α) (w f : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ expect s w f :=
  Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha) (hf a ha)

theorem expect_center (s : Finset α) (w f : α → ℚ)
    (hmass : ∑ a ∈ s, w a = 1) :
    expect s w (fun a ↦ f a - expect s w f) = 0 := by
  rw [expect_sub, expect_const s w hmass, sub_self]

/-- Jensen's square inequality, proved by the nonnegative squared deviation. -/
theorem expect_sq_ge_sq_expect (s : Finset α) (w f : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hmass : ∑ a ∈ s, w a = 1) :
    (expect s w f) ^ 2 ≤ expect s w (fun a ↦ (f a) ^ 2) := by
  have hn := expect_nonneg s w (fun a ↦ (f a - expect s w f) ^ 2)
    hw (fun _ _ ↦ sq_nonneg _)
  have he : (fun a ↦ (f a - expect s w f) ^ 2) =
      (fun a ↦ f a ^ 2 - 2 * expect s w f * f a + (expect s w f) ^ 2) := by
    funext a
    ring
  rw [he] at hn
  simp only [expect_add, expect_sub, expect_const_mul, expect_const s w hmass] at hn
  nlinarith [hn]

/-- The fourth moment dominates the square of the second moment. -/
theorem expect_fourth_ge_sq_second (s : Finset α) (w f : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hmass : ∑ a ∈ s, w a = 1) :
    (expect s w (fun a ↦ f a ^ 2)) ^ 2 ≤ expect s w (fun a ↦ f a ^ 4) := by
  have h := expect_sq_ge_sq_expect s w (fun a ↦ f a ^ 2) hw hmass
  simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 from rfl] using h

/-- Product expectation. Three separate weight functions encode independence. -/
def tripleExpect (s : Finset α) (w : α → ℚ) (t : Finset β) (v : β → ℚ)
    (u : Finset γ) (r : γ → ℚ) (F : α → β → γ → ℚ) : ℚ :=
  expect s w (fun a ↦ expect t v (fun b ↦ expect u r (F a b)))

theorem independent_signed_mean
    (s : Finset α) (w f : α → ℚ) (t : Finset β) (v g : β → ℚ)
    (u : Finset γ) (r h : γ → ℚ)
    (hs : ∑ a ∈ s, w a = 1) (ht : ∑ b ∈ t, v b = 1)
    (hu : ∑ c ∈ u, r c = 1) :
    tripleExpect s w t v u r (fun a b c ↦ f a + g b - h c) =
      expect s w f + expect t v g - expect u r h := by
  simp only [tripleExpect, expect_add, expect_sub,
    expect_const s w hs, expect_const t v ht, expect_const u r hu]

theorem independent_signed_second
    (s : Finset α) (w f : α → ℚ) (t : Finset β) (v g : β → ℚ)
    (u : Finset γ) (r h : γ → ℚ)
    (hs : ∑ a ∈ s, w a = 1) (ht : ∑ b ∈ t, v b = 1)
    (hu : ∑ c ∈ u, r c = 1)
    (_hf : expect s w f = 0) (hg : expect t v g = 0) (hh : expect u r h = 0) :
    tripleExpect s w t v u r (fun a b c ↦ (f a + g b - h c) ^ 2) =
      expect s w (fun a ↦ f a ^ 2) + expect t v (fun b ↦ g b ^ 2) +
        expect u r (fun c ↦ h c ^ 2) := by
  have he : (fun a b c ↦ (f a + g b - h c) ^ 2) =
      (fun a b c ↦ f a ^ 2 + g b ^ 2 + h c ^ 2 +
        2 * f a * g b - 2 * f a * h c - 2 * g b * h c) := by
    funext a b c
    ring
  rw [he]
  simp [tripleExpect, expect_add, expect_sub, expect_const_mul,
    expect_const s w hs, expect_const t v ht, expect_const u r hu, hg, hh]

theorem independent_signed_fourth
    (s : Finset α) (w f : α → ℚ) (t : Finset β) (v g : β → ℚ)
    (u : Finset γ) (r h : γ → ℚ)
    (hs : ∑ a ∈ s, w a = 1) (ht : ∑ b ∈ t, v b = 1)
    (hu : ∑ c ∈ u, r c = 1)
    (hf : expect s w f = 0) (hg : expect t v g = 0) (hh : expect u r h = 0) :
    tripleExpect s w t v u r (fun a b c ↦ (f a + g b - h c) ^ 4) =
      expect s w (fun a ↦ f a ^ 4) + expect t v (fun b ↦ g b ^ 4) +
        expect u r (fun c ↦ h c ^ 4) +
        6 * (expect s w (fun a ↦ f a ^ 2) * expect t v (fun b ↦ g b ^ 2) +
          expect s w (fun a ↦ f a ^ 2) * expect u r (fun c ↦ h c ^ 2) +
          expect t v (fun b ↦ g b ^ 2) * expect u r (fun c ↦ h c ^ 2)) := by
  have he : (fun a b c ↦ (f a + g b - h c) ^ 4) =
      (fun a b c ↦
        f a ^ 4 + g b ^ 4 + h c ^ 4 +
        4 * f a ^ 3 * g b - 4 * f a ^ 3 * h c +
        4 * f a * g b ^ 3 - 4 * g b ^ 3 * h c -
        4 * f a * h c ^ 3 - 4 * g b * h c ^ 3 +
        6 * f a ^ 2 * g b ^ 2 + 6 * f a ^ 2 * h c ^ 2 +
        6 * g b ^ 2 * h c ^ 2 -
        12 * f a ^ 2 * g b * h c - 12 * f a * g b ^ 2 * h c +
        12 * f a * g b * h c ^ 2) := by
    funext a b c
    ring
  rw [he]
  simp only [tripleExpect, expect_add, expect_sub, expect_const_mul, expect_mul_const,
    expect_const s w hs, expect_const t v ht, expect_const u r hu, hf, hg, hh,
    mul_zero, zero_mul, add_zero, sub_zero]
  ring

/-- Without equal variances, the exact penalty is the sum of squared variances. -/
theorem independent_signed_fourth_lower
    (s : Finset α) (w f : α → ℚ) (t : Finset β) (v g : β → ℚ)
    (u : Finset γ) (r h : γ → ℚ)
    (hws : ∀ a ∈ s, 0 ≤ w a) (hvt : ∀ b ∈ t, 0 ≤ v b)
    (hru : ∀ c ∈ u, 0 ≤ r c)
    (hs : ∑ a ∈ s, w a = 1) (ht : ∑ b ∈ t, v b = 1)
    (hu : ∑ c ∈ u, r c = 1)
    (hf : expect s w f = 0) (hg : expect t v g = 0) (hh : expect u r h = 0) :
    3 * (tripleExpect s w t v u r (fun a b c ↦ (f a + g b - h c) ^ 2)) ^ 2 -
        2 * ((expect s w (fun a ↦ f a ^ 2)) ^ 2 +
          (expect t v (fun b ↦ g b ^ 2)) ^ 2 +
          (expect u r (fun c ↦ h c ^ 2)) ^ 2) ≤
      tripleExpect s w t v u r (fun a b c ↦ (f a + g b - h c) ^ 4) := by
  rw [independent_signed_second s w f t v g u r h hs ht hu hf hg hh,
    independent_signed_fourth s w f t v g u r h hs ht hu hf hg hh]
  have hs4 := expect_fourth_ge_sq_second s w f hws hs
  have ht4 := expect_fourth_ge_sq_second t v g hvt ht
  have hu4 := expect_fourth_ge_sq_second u r h hru hu
  nlinarith

/-- Independent equal-variance centered inputs have kurtosis at least 7 / 3.
No equality of their laws or of their fourth moments is assumed. -/
theorem independent_equal_variance_kurtosis
    (s : Finset α) (w f : α → ℚ) (t : Finset β) (v g : β → ℚ)
    (u : Finset γ) (r h : γ → ℚ)
    (hws : ∀ a ∈ s, 0 ≤ w a) (hvt : ∀ b ∈ t, 0 ≤ v b)
    (hru : ∀ c ∈ u, 0 ≤ r c)
    (hs : ∑ a ∈ s, w a = 1) (ht : ∑ b ∈ t, v b = 1)
    (hu : ∑ c ∈ u, r c = 1)
    (hf : expect s w f = 0) (hg : expect t v g = 0) (hh : expect u r h = 0)
    (hv : expect t v (fun b ↦ g b ^ 2) = expect s w (fun a ↦ f a ^ 2))
    (hr : expect u r (fun c ↦ h c ^ 2) = expect s w (fun a ↦ f a ^ 2)) :
    7 * (tripleExpect s w t v u r (fun a b c ↦ (f a + g b - h c) ^ 2)) ^ 2 ≤
      3 * tripleExpect s w t v u r (fun a b c ↦ (f a + g b - h c) ^ 4) := by
  rw [independent_signed_second s w f t v g u r h hs ht hu hf hg hh,
    independent_signed_fourth s w f t v g u r h hs ht hu hf hg hh, hv, hr]
  have hs4 := expect_fourth_ge_sq_second s w f hws hs
  have ht4 := expect_fourth_ge_sq_second t v g hvt ht
  have hu4 := expect_fourth_ge_sq_second u r h hru hu
  rw [hv] at ht4
  rw [hr] at hu4
  nlinarith

/-- Identically distributed centered variables satisfy the moment obstruction. -/
theorem iid_signed_triple_kurtosis (s : Finset α) (w f : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hmass : ∑ a ∈ s, w a = 1)
    (hcenter : expect s w f = 0) :
    7 * (tripleExpect s w s w s w (fun a b c ↦ (f a + f b - f c) ^ 2)) ^ 2 ≤
      3 * tripleExpect s w s w s w (fun a b c ↦ (f a + f b - f c) ^ 4) :=
  independent_equal_variance_kurtosis s w f s w f s w f hw hw hw
    hmass hmass hmass hcenter hcenter hcenter rfl rfl

/-- The original variables need not be centered: centering is proved inside the theorem. -/
theorem iid_signed_triple_central_kurtosis (s : Finset α) (w f : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hmass : ∑ a ∈ s, w a = 1) :
    7 * (tripleExpect s w s w s w
      (fun a b c ↦ (f a + f b - f c - expect s w f) ^ 2)) ^ 2 ≤
      3 * tripleExpect s w s w s w
        (fun a b c ↦ (f a + f b - f c - expect s w f) ^ 4) := by
  have h := iid_signed_triple_kurtosis s w (fun a ↦ f a - expect s w f)
    hw hmass (expect_center s w f hmass)
  have he : ∀ a b c,
      (f a - expect s w f) + (f b - expect s w f) - (f c - expect s w f) =
        f a + f b - f c - expect s w f := by
    intros
    ring
  simpa only [he] using h

end Erdos156MomentDeficit
