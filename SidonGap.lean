module

public import SidonProbability
public import UniformGrid
public import MomentPolynomial
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An unconditional finite maximal-Sidon covering deficit

The signed triple and uniform grid are represented on one finite rational
support. Every moment and mass hypothesis of the separation certificate is
discharged here for these concrete laws. Maximality supplies the representation
multiplicity, and the finite overlap estimate gives the final cardinal bound.

The asymptotic liminf passage and a bridge to the Formal Conjectures predicate
are separate statements and are not asserted in this module.
-/

namespace Erdos156MomentDeficit

open scoped BigOperators

variable {α : Type*}

/-- The actual uniform grid pushed to rational coordinates. -/
def gridLaw (N : ℕ) : ℚ → ℚ :=
  pushWeight (Finset.range N) (gridWeight N) (gridPoint N)

/-- One ambient support contains both laws, including their zero-mass points. -/
def comparisonSupport (s : Finset α) (f : α → ℚ) (N : ℕ) : Finset ℚ :=
  signedSupport s f ∪ (Finset.range N).image (gridPoint N)

theorem gridLaw_nonneg (N : ℕ) (y : ℚ) : 0 ≤ gridLaw N y :=
  pushWeight_nonneg (Finset.range N) (gridWeight N) (gridPoint N)
    (fun i _ ↦ grid_weight_nonneg N i) y

theorem gridLaw_mass_on (N : ℕ) (T : Finset ℚ)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) (hN : 0 < N) :
    ∑ y ∈ T, gridLaw N y = 1 := by
  unfold gridLaw
  rw [pushWeight_mass_of_maps_to (Finset.range N) T (gridWeight N)
    (gridPoint N) (fun _ hi ↦ hT (Finset.mem_image_of_mem (gridPoint N) hi))]
  exact grid_mass N hN

theorem gridLaw_expect_on (N : ℕ) (T : Finset ℚ)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) (F : ℚ → ℚ) :
    expect T (gridLaw N) F =
      expect (Finset.range N) (gridWeight N) (fun i ↦ F (gridPoint N i)) :=
  pushWeight_expect_of_maps_to (Finset.range N) T (gridWeight N) (gridPoint N) F
    (fun _ hi ↦ hT (Finset.mem_image_of_mem (gridPoint N) hi))

theorem comparisonSupport_bounds
    (s : Finset α) (f : α → ℚ) (N : ℕ) (hN : 0 < N)
    (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) :
    ∀ y ∈ comparisonSupport s f N, (-1 : ℚ) ≤ y ∧ y ≤ 2 := by
  intro y hy
  rcases Finset.mem_union.mp hy with hs | hg
  · exact signedSupport_bounds s f hf y hs
  · rcases Finset.mem_image.mp hg with ⟨i, hi, rfl⟩
    have hb := gridPoint_bounds N hN i hi
    constructor <;> linarith [hb.1, hb.2]

/-- Any finite signed iid law in [0,1] stays away from the actual uniform grid.
There are no reference-moment hypotheses: the grid adapter proves them. -/
theorem signed_grid_tv_separation
    (s : Finset α) (w f : α → ℚ) (N : ℕ)
    (hw : ∀ a ∈ s, 0 ≤ w a)
    (hmass : ∑ a ∈ s, w a = 1)
    (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1)
    (hN : 100 ≤ N) :
    (1 / 1200 : ℚ) <
      totalVariation (comparisonSupport s f N) (signedWeight s w f) (gridLaw N) := by
  have hNpos : 0 < N := by omega
  let T := comparisonSupport s f N
  have hTs : signedSupport s f ⊆ T := Finset.subset_union_left
  have hTg : (Finset.range N).image (gridPoint N) ⊆ T := Finset.subset_union_right
  have hpMass := signedWeight_mass_on s w f T hTs hmass
  have hqMass := gridLaw_mass_on N T hTg hNpos
  have hpMean :
      expect T (signedWeight s w f) (fun y ↦ y) = expect s w f := by
    rw [signedLaw_expect_on s w f T hTs (fun y ↦ y)]
    simpa only [add_sub_cancel_right] using
      independent_signed_mean s w f s w f s w f hmass hmass hmass
  have hqMean :
      expect T (gridLaw N) (fun y ↦ y) =
        expect (Finset.range N) (gridWeight N) (gridPoint N) :=
    gridLaw_expect_on N T hTg (fun y ↦ y)
  change (1 / 1200 : ℚ) < totalVariation T (signedWeight s w f) (gridLaw N)
  apply finiteMomentSeparation T (signedWeight s w f) (gridLaw N) (fun y ↦ y)
    hpMass hqMass (comparisonSupport_bounds s f N hNpos hf)
  · rw [hqMean]
    exact (grid_mean_bounds N hN).1
  · rw [hqMean]
    exact (grid_mean_bounds N hN).2
  · rw [hpMean]
    exact signedLaw_central_kurtosis_on s w f T hTs hw hmass
  · rw [hqMean, gridLaw_expect_on N T hTg]
    exact grid_centered_third N hNpos
  · rw [hqMean, gridLaw_expect_on N T hTg]
    exact grid_variance_le N hNpos
  · rw [hqMean, gridLaw_expect_on N T hTg]
    exact grid_quartic_le N (by omega)

/-- A nonnegative pushforward atom dominates every individual source mass. -/
theorem pushWeight_lower_at_mem
    (s : Finset α) (w : α → ℚ) (g : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (a : α) (ha : a ∈ s) :
    w a ≤ pushWeight s w g (g a) := by
  unfold pushWeight
  apply Finset.single_le_sum
  · intro b hb
    exact hw b (Finset.mem_filter.mp hb).1
  · exact Finset.mem_filter.mpr ⟨ha, rfl⟩

theorem gridLaw_atom_lower (N : ℕ) (y : ℚ)
    (hy : y ∈ (Finset.range N).image (gridPoint N)) :
    1 / (N : ℚ) ≤ gridLaw N y := by
  rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
  simpa only [gridWeight, gridLaw] using
    pushWeight_lower_at_mem (Finset.range N) (gridWeight N) (gridPoint N)
      (fun j _ ↦ grid_weight_nonneg N j) i hi

/-- Normalizing an integer interval point gives an actual grid atom. -/
theorem normalizedInt_mem_grid_image (N : ℕ) (x : ℤ)
    (hx : x ∈ Finset.Icc 1 (N : ℤ)) :
    normalizedInt N x ∈ (Finset.range N).image (gridPoint N) := by
  have hxlo := (Finset.mem_Icc.mp hx).1
  have hxhi := (Finset.mem_Icc.mp hx).2
  have hi : (x - 1).toNat < N := by omega
  have hcastInt : ((x - 1).toNat : ℤ) + 1 = x := by omega
  have hcast : ((x - 1).toNat : ℚ) + 1 = (x : ℚ) := by
    exact_mod_cast hcastInt
  apply Finset.mem_image.mpr
  refine ⟨(x - 1).toNat, Finset.mem_range.mpr hi, ?_⟩
  simp only [gridPoint, normalizedInt, hcast]

/-- Finite #156 variant: a strict deficit in the cubic covering coefficient.
Every hypothesis is structural; no moment, density, or analytic hypothesis remains. -/
theorem maximalStrongSidon_finite_gap
    (N : ℕ) (A : Finset ℤ)
    (hN : 100 ≤ N) (hA : MaximalStrongSidon (N : ℤ) A) :
    2400 * ((N : ℚ) - 2 * (A.card : ℚ) ^ 2) <
      1199 * max (2 * (N : ℚ)) ((A.card : ℚ) ^ 3) := by
  have hNpos : 0 < N := by omega
  have hcard : 0 < A.card := maximal_card_pos hNpos hA
  have hAne : A.Nonempty := Finset.card_pos.mp hcard
  let f := normalizedInt N
  let w := uniformWeight A
  let T := comparisonSupport A f N
  let G : Finset ℤ := Finset.Icc 1 (N : ℤ) \ coverageExceptions A
  let good : Finset ℚ := G.image f
  let p := signedWeight A w f
  let q := gridLaw N
  let M : ℚ := max (2 * (N : ℚ)) ((A.card : ℚ) ^ 3)
  have hn : (0 : ℚ) < N := by exact_mod_cast hNpos
  have hm : (0 : ℚ) < A.card := by exact_mod_cast hcard
  have hm3 : (0 : ℚ) < (A.card : ℚ) ^ 3 := pow_pos hm 3
  have hMleft : 2 * (N : ℚ) ≤ M := le_max_left _ _
  have hMright : (A.card : ℚ) ^ 3 ≤ M := le_max_right _ _
  have hMpos : 0 < M := by linarith only [hn, hMleft]
  have hTs : signedSupport A f ⊆ T := Finset.subset_union_left
  have hTg : (Finset.range N).image (gridPoint N) ⊆ T := Finset.subset_union_right
  have hw : ∀ a ∈ A, 0 ≤ w a := fun a _ ↦ uniformWeight_nonneg A a
  have hmass : ∑ a ∈ A, w a = 1 := uniformWeight_mass A hAne
  have hf : ∀ a ∈ A, 0 ≤ f a ∧ f a ≤ 1 :=
    normalizedInt_bounds hNpos hA.2.1
  have hp : ∀ y ∈ T, 0 ≤ p y := fun y _ ↦ signedWeight_nonneg A w f hw y
  have hq : ∀ y ∈ T, 0 ≤ q y := fun y _ ↦ gridLaw_nonneg N y
  have hpMass : ∑ y ∈ T, p y = 1 := signedWeight_mass_on A w f T hTs hmass
  have hqMass : ∑ y ∈ T, q y = 1 := gridLaw_mass_on N T hTg hNpos
  have hsep : (1 / 1200 : ℚ) < totalVariation T p q :=
    signed_grid_tv_separation A w f N hw hmass hf hN
  have hgoodT : good ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hTg (normalizedInt_mem_grid_image N x (Finset.mem_sdiff.mp hx).1)
  have hgp : (2 : ℚ) / M ≤ 2 / (A.card : ℚ) ^ 3 := by
    apply (div_le_div_iff₀ hMpos hm3).mpr
    nlinarith only [hMright]
  have hgq : (2 : ℚ) / M ≤ 1 / (N : ℚ) := by
    apply (div_le_div_iff₀ hMpos hn).mpr
    nlinarith only [hMleft]
  have hgood : ∀ y ∈ good, 2 / M ≤ p y ∧ 2 / M ≤ q y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxE⟩
    constructor
    · exact hgp.trans (normalized_signed_mass_lower hNpos hA hxN hxE)
    · exact hgq.trans (gridLaw_atom_lower N (normalizedInt N x)
        (normalizedInt_mem_grid_image N x hxN))
  have htv := tv_le_one_sub_card_mul_min T good p q (2 / M) (2 / M)
    hgoodT hp hq hpMass hqMass hgood
  simp only [min_self] at htv
  have hcredit : (good.card : ℚ) * (2 / M) < 1199 / 1200 := by
    linarith only [hsep, htv]
  have hpaid := mul_lt_mul_of_pos_right hcredit hMpos
  have hcancel : (2 / M) * M = (2 : ℚ) := div_mul_cancel₀ 2 hMpos.ne'
  rw [mul_assoc, hcancel] at hpaid
  have hpaid' : 2400 * (good.card : ℚ) < 1199 * M := by
    nlinarith only [hpaid]
  have hgcard : good.card = G.card := by
    exact Finset.card_image_of_injective G (normalizedInt_injective N hNpos)
  have hinterval : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
    simp [Int.card_Icc]
  have hcount := card_sdiff_coverage (Finset.Icc 1 (N : ℤ)) A
  rw [hinterval] at hcount
  have hcountQ : (N : ℚ) ≤ (G.card : ℚ) + 2 * (A.card : ℚ) ^ 2 := by
    exact_mod_cast hcount
  rw [← hgcard] at hcountQ
  have hfinal :
      2400 * ((N : ℚ) - 2 * (A.card : ℚ) ^ 2) < 1199 * M := by
    nlinarith only [hpaid', hcountQ]
  exact hfinal

end Erdos156MomentDeficit
