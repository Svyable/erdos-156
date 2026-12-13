module

public import FiniteMoments
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Product and pushforward laws for the signed triple

This module connects the iterated expectation used by the moment proof to a
finite probability mass function. Pushforward weights are sums over fibers;
collisions are retained, rather than discarded by taking an image.
-/

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators

variable {α β γ : Type*}

def jointSupport (s : Finset α) (t : Finset β) (u : Finset γ) : Finset (α × β × γ) :=
  s.product (t.product u)

def jointWeight (w : α → ℚ) (v : β → ℚ) (r : γ → ℚ) (p : α × β × γ) : ℚ :=
  w p.1 * v p.2.1 * r p.2.2

theorem product_expect_eq (s : Finset α) (w : α → ℚ)
    (t : Finset β) (v : β → ℚ) (u : Finset γ) (r : γ → ℚ)
    (F : α → β → γ → ℚ) :
    expect (jointSupport s t u) (jointWeight w v r)
      (fun p ↦ F p.1 p.2.1 p.2.2) = tripleExpect s w t v u r F := by
  calc
    _ = ∑ a ∈ s, ∑ bc ∈ t.product u,
        w a * v bc.1 * r bc.2 * F a bc.1 bc.2 :=
      Finset.sum_product' s (t.product u)
        (fun a bc ↦ w a * v bc.1 * r bc.2 * F a bc.1 bc.2)
    _ = ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, w a * v b * r c * F a b c := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact Finset.sum_product' t u (fun b c ↦ w a * v b * r c * F a b c)
    _ = tripleExpect s w t v u r F := by
      simp only [tripleExpect, expect, Finset.mul_sum, mul_assoc]

theorem jointWeight_nonneg (s : Finset α) (w : α → ℚ)
    (t : Finset β) (v : β → ℚ) (u : Finset γ) (r : γ → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hv : ∀ b ∈ t, 0 ≤ v b)
    (hr : ∀ c ∈ u, 0 ≤ r c) :
    ∀ p ∈ jointSupport s t u, 0 ≤ jointWeight w v r p := by
  intro p hp
  rcases Finset.mem_product.mp hp with ⟨ha, hbc⟩
  rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
  exact mul_nonneg (mul_nonneg (hw p.1 ha) (hv p.2.1 hb)) (hr p.2.2 hc)

theorem jointWeight_mass (s : Finset α) (w : α → ℚ)
    (t : Finset β) (v : β → ℚ) (u : Finset γ) (r : γ → ℚ)
    (hs : ∑ a ∈ s, w a = 1) (ht : ∑ b ∈ t, v b = 1)
    (hu : ∑ c ∈ u, r c = 1) :
    ∑ p ∈ jointSupport s t u, jointWeight w v r p = 1 := by
  have he : expect (jointSupport s t u) (jointWeight w v r) (fun _ ↦ 1) = 1 := by
    rw [product_expect_eq s w t v u r (fun _ _ _ ↦ 1)]
    simp only [tripleExpect, expect_const u r hu, expect_const t v ht, expect_const s w hs]
  simpa only [expect, mul_one] using he

/-- A pushforward atom includes every source point in its fiber. -/
def pushWeight [DecidableEq β] (s : Finset α) (w : α → ℚ)
    (g : α → β) (b : β) : ℚ :=
  ∑ a ∈ s.filter (fun a ↦ g a = b), w a

theorem pushWeight_nonneg [DecidableEq β] (s : Finset α) (w : α → ℚ)
    (g : α → β) (hw : ∀ a ∈ s, 0 ≤ w a) (b : β) :
    0 ≤ pushWeight s w g b := by
  exact Finset.sum_nonneg fun a ha ↦ hw a (Finset.mem_filter.mp ha).1

theorem pushWeight_mass_of_maps_to [DecidableEq β]
    (s : Finset α) (t : Finset β) (w : α → ℚ) (g : α → β)
    (hmap : ∀ a ∈ s, g a ∈ t) :
    ∑ b ∈ t, pushWeight s w g b = ∑ a ∈ s, w a :=
  Finset.sum_fiberwise_of_maps_to hmap w

theorem pushWeight_mass [DecidableEq β] (s : Finset α) (w : α → ℚ) (g : α → β) :
    ∑ b ∈ s.image g, pushWeight s w g b = ∑ a ∈ s, w a :=
  pushWeight_mass_of_maps_to s (s.image g) w g
    (fun _ ha ↦ Finset.mem_image_of_mem g ha)

/-- A common ambient support may include points of zero pushforward mass. -/
theorem pushWeight_expect_of_maps_to [DecidableEq β]
    (s : Finset α) (t : Finset β) (w : α → ℚ) (g : α → β) (F : β → ℚ)
    (hmap : ∀ a ∈ s, g a ∈ t) :
    expect t (pushWeight s w g) F = expect s w (fun a ↦ F (g a)) := by
  unfold expect pushWeight
  simp_rw [Finset.sum_mul]
  calc
    ∑ b ∈ t, ∑ a ∈ s.filter (fun a ↦ g a = b), w a * F b =
        ∑ b ∈ t, ∑ a ∈ s.filter (fun a ↦ g a = b), w a * F (g a) := by
      apply Finset.sum_congr rfl
      intro b _hb
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ a ∈ s, w a * F (g a) := Finset.sum_fiberwise_of_maps_to hmap _

theorem pushWeight_expect [DecidableEq β] (s : Finset α) (w : α → ℚ)
    (g : α → β) (F : β → ℚ) :
    expect (s.image g) (pushWeight s w g) F = expect s w (fun a ↦ F (g a)) :=
  pushWeight_expect_of_maps_to s (s.image g) w g F
    (fun _ ha ↦ Finset.mem_image_of_mem g ha)

def signedValue (f : α → ℚ) (p : α × α × α) : ℚ :=
  f p.1 + f p.2.1 - f p.2.2

def signedSupport (s : Finset α) (f : α → ℚ) : Finset ℚ :=
  (jointSupport s s s).image (signedValue f)

def signedWeight (s : Finset α) (w f : α → ℚ) : ℚ → ℚ :=
  pushWeight (jointSupport s s s) (jointWeight w w w) (signedValue f)

theorem signedWeight_nonneg (s : Finset α) (w f : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (y : ℚ) : 0 ≤ signedWeight s w f y :=
  pushWeight_nonneg (jointSupport s s s) (jointWeight w w w) (signedValue f)
    (jointWeight_nonneg s w s w s w hw hw hw) y

theorem signedWeight_mass (s : Finset α) (w f : α → ℚ)
    (hmass : ∑ a ∈ s, w a = 1) :
    ∑ y ∈ signedSupport s f, signedWeight s w f y = 1 := by
  unfold signedSupport signedWeight
  rw [pushWeight_mass]
  exact jointWeight_mass s w s w s w hmass hmass hmass

theorem signedLaw_expect (s : Finset α) (w f : α → ℚ) (F : ℚ → ℚ) :
    expect (signedSupport s f) (signedWeight s w f) F =
      tripleExpect s w s w s w (fun a b c ↦ F (f a + f b - f c)) := by
  unfold signedSupport signedWeight
  rw [pushWeight_expect]
  exact product_expect_eq s w s w s w (fun a b c ↦ F (f a + f b - f c))

theorem signedLaw_mean (s : Finset α) (w f : α → ℚ)
    (hmass : ∑ a ∈ s, w a = 1) :
    expect (signedSupport s f) (signedWeight s w f) (fun y ↦ y) = expect s w f := by
  rw [signedLaw_expect]
  simpa only [add_sub_cancel_right] using
    independent_signed_mean s w f s w f s w f hmass hmass hmass

/-- The moment obstruction applies to the actual finite pushforward law. -/
theorem signedLaw_central_kurtosis (s : Finset α) (w f : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hmass : ∑ a ∈ s, w a = 1) :
    7 * (expect (signedSupport s f) (signedWeight s w f)
      (fun y ↦ (y - expect s w f) ^ 2)) ^ 2 ≤
      3 * expect (signedSupport s f) (signedWeight s w f)
        (fun y ↦ (y - expect s w f) ^ 4) := by
  rw [signedLaw_expect, signedLaw_expect]
  exact iid_signed_triple_central_kurtosis s w f hw hmass


/-- Normalization on any ambient support containing the signed values. -/
theorem signedWeight_mass_on (s : Finset α) (w f : α → ℚ)
    (T : Finset ℚ) (hT : signedSupport s f ⊆ T)
    (hmass : ∑ a ∈ s, w a = 1) :
    ∑ y ∈ T, signedWeight s w f y = 1 := by
  unfold signedWeight
  rw [pushWeight_mass_of_maps_to (jointSupport s s s) T (jointWeight w w w)
    (signedValue f) (fun _ hp ↦ hT (Finset.mem_image_of_mem (signedValue f) hp))]
  exact jointWeight_mass s w s w s w hmass hmass hmass

theorem signedLaw_expect_on (s : Finset α) (w f : α → ℚ)
    (T : Finset ℚ) (hT : signedSupport s f ⊆ T) (F : ℚ → ℚ) :
    expect T (signedWeight s w f) F =
      tripleExpect s w s w s w (fun a b c ↦ F (f a + f b - f c)) := by
  unfold signedWeight
  rw [pushWeight_expect_of_maps_to (jointSupport s s s) T (jointWeight w w w)
    (signedValue f) F (fun _ hp ↦ hT (Finset.mem_image_of_mem (signedValue f) hp))]
  exact product_expect_eq s w s w s w (fun a b c ↦ F (f a + f b - f c))

theorem signedLaw_central_kurtosis_on (s : Finset α) (w f : α → ℚ)
    (T : Finset ℚ) (hT : signedSupport s f ⊆ T)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hmass : ∑ a ∈ s, w a = 1) :
    7 * (expect T (signedWeight s w f) (fun y ↦ (y - expect s w f) ^ 2)) ^ 2 ≤
      3 * expect T (signedWeight s w f) (fun y ↦ (y - expect s w f) ^ 4) := by
  rw [signedLaw_expect_on s w f T hT, signedLaw_expect_on s w f T hT]
  exact iid_signed_triple_central_kurtosis s w f hw hmass

theorem signedSupport_bounds (s : Finset α) (f : α → ℚ)
    (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) :
    ∀ y ∈ signedSupport s f, -1 ≤ y ∧ y ≤ 2 := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨⟨a, b, c⟩, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨ha, hbc⟩
  rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
  dsimp [signedValue]
  constructor <;> linarith [(hf a ha).1, (hf a ha).2, (hf b hb).1,
    (hf b hb).2, (hf c hc).1, (hf c hc).2]

/-- Uniform source weights, used for finite integer sets after normalization. -/
def uniformWeight (s : Finset α) (_ : α) : ℚ := 1 / (s.card : ℚ)

theorem uniformWeight_nonneg (s : Finset α) (a : α) : 0 ≤ uniformWeight s a :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem uniformWeight_mass (s : Finset α) (hs : s.Nonempty) :
    ∑ a ∈ s, uniformWeight s a = 1 := by
  have hm : (s.card : ℚ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  simp only [uniformWeight, Finset.sum_const, nsmul_eq_mul]
  rw [mul_one_div, div_self hm]

/-- Fiber multiplicity divided by the number of ordered triples is the atom mass. -/
theorem uniform_signedWeight_eq_count (s : Finset α) (f : α → ℚ) (y : ℚ) :
    signedWeight s (uniformWeight s) f y =
      (((jointSupport s s s).filter (fun p ↦ signedValue f p = y)).card : ℚ) /
        (s.card : ℚ) ^ 3 := by
  have hw : ∀ p, jointWeight (uniformWeight s) (uniformWeight s) (uniformWeight s) p =
      1 / (s.card : ℚ) ^ 3 := by
    intro p
    dsimp [jointWeight, uniformWeight]
    calc
      (1 / (s.card : ℚ)) * (1 / (s.card : ℚ)) * (1 / (s.card : ℚ)) =
          (1 / (s.card : ℚ)) ^ 3 := by ring
      _ = 1 / (s.card : ℚ) ^ 3 := by rw [div_pow, one_pow]
  simp only [signedWeight, pushWeight, hw, Finset.sum_const, nsmul_eq_mul, mul_one_div]

end Erdos156MomentDeficit
