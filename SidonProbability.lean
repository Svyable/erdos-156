module

public import ProductLaw
public import SidonCoverage

/-!
# Arithmetic representation counts become probability masses

Positive normalization is injective. Hence each normalized signed-sum atom
has exactly the original number of integer ordered-triple representations.
This bridge imports the certified combinatorial coverage theorem and the
finite product/pushforward law; it makes no asymptotic or density assumption.
-/

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators

def normalizedInt (N : ℕ) (a : ℤ) : ℚ := (a : ℚ) / (N : ℚ)

theorem normalizedInt_injective (N : ℕ) (hN : 0 < N) :
    Function.Injective (normalizedInt N) := by
  intro a b hab
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have heq : (a : ℚ) = (b : ℚ) := (div_left_inj₀ hn).mp hab
  exact_mod_cast heq

theorem normalizedInt_eq_iff (N : ℕ) (hN : 0 < N) (a b : ℤ) :
    normalizedInt N a = normalizedInt N b ↔ a = b :=
  ⟨fun h ↦ normalizedInt_injective N hN h, fun h ↦ congrArg (normalizedInt N) h⟩

theorem normalized_signedValue (N : ℕ) (p : ℤ × ℤ × ℤ) :
    signedValue (normalizedInt N) p = normalizedInt N (p.1 + p.2.1 - p.2.2) := by
  simp only [signedValue, normalizedInt, Int.cast_sub, Int.cast_add]
  ring

theorem normalizedSignedFiber_eq (N : ℕ) (hN : 0 < N) (A : Finset ℤ) (x : ℤ) :
    (jointSupport A A A).filter
        (fun p ↦ signedValue (normalizedInt N) p = normalizedInt N x) =
      representationTriples A x := by
  change (jointSupport A A A).filter
      (fun p ↦ signedValue (normalizedInt N) p = normalizedInt N x) =
    (jointSupport A A A).filter (fun p ↦ p.1 + p.2.1 - p.2.2 = x)
  apply Finset.filter_congr
  intro p _hp
  rw [normalized_signedValue, normalizedInt_eq_iff N hN]

theorem normalized_signed_mass_eq (N : ℕ) (hN : 0 < N) (A : Finset ℤ) (x : ℤ) :
    signedWeight A (uniformWeight A) (normalizedInt N) (normalizedInt N x) =
      ((representationTriples A x).card : ℚ) / (A.card : ℚ) ^ 3 := by
  rw [uniform_signedWeight_eq_count, normalizedSignedFiber_eq N hN A x]

theorem normalizedInt_bounds {N : ℕ} (hN : 0 < N) {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 (N : ℤ)) :
    ∀ a ∈ A, 0 ≤ normalizedInt N a ∧ normalizedInt N a ≤ 1 := by
  intro a ha
  have hb := Finset.mem_Icc.mp (hA ha)
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have ha0 : (0 : ℚ) ≤ a := by
    exact_mod_cast (le_trans (by decide : (0 : ℤ) ≤ 1) hb.1)
  have haN : (a : ℚ) ≤ (N : ℚ) := by exact_mod_cast hb.2
  constructor
  · exact div_nonneg ha0 hNq.le
  · apply (div_le_iff₀ hNq).mpr
    simpa only [one_mul] using haN

theorem normalized_signed_support_bounds {N : ℕ} (hN : 0 < N) {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 (N : ℤ)) :
    ∀ y ∈ signedSupport A (normalizedInt N), -1 ≤ y ∧ y ≤ 2 :=
  signedSupport_bounds A (normalizedInt N) (normalizedInt_bounds hN hA)

theorem maximal_card_pos {N : ℕ} {A : Finset ℤ}
    (hN : 0 < N) (hA : MaximalStrongSidon (N : ℤ) A) : 0 < A.card := by
  have hNz : (1 : ℤ) ≤ N := by omega
  exact Finset.card_pos.mpr (maximalStrongSidon_nonempty hNz hA)

/-- Each genuine good grid point receives at least two ordered triples. -/
theorem normalized_signed_mass_lower {N : ℕ} {A : Finset ℤ} {x : ℤ}
    (hN : 0 < N) (hA : MaximalStrongSidon (N : ℤ) A)
    (hxN : x ∈ Finset.Icc 1 (N : ℤ)) (hxE : x ∉ coverageExceptions A) :
    2 / (A.card : ℚ) ^ 3 ≤
      signedWeight A (uniformWeight A) (normalizedInt N) (normalizedInt N x) := by
  rw [normalized_signed_mass_eq N hN A x]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) 3)
  exact_mod_cast two_le_card_representationTriples hA hxN hxE

end Erdos156MomentDeficit
