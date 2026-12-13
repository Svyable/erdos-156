module

public import PhaseGrid

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators

/-- Finite #156 variant: a phase-sensitive first/third harmonic deficit in the cubic covering coefficient.
Every hypothesis is structural; no moment, density, or analytic hypothesis remains. -/
theorem maximalStrongSidon_phase_gap
    (N : ℕ) (A : Finset ℤ)
    (hN : 2 ≤ N) (hA : MaximalStrongSidon (N : ℤ) A) :
    15 * ((N : ℚ) - 2 * (A.card : ℚ) ^ 2) <
      7 * max (2 * (N : ℚ)) ((A.card : ℚ) ^ 3) := by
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
  have hp : ∀ y ∈ T, 0 ≤ p y := fun y _ ↦ signedWeight_nonneg A w f hw y
  have hq : ∀ y ∈ T, 0 ≤ q y := fun y _ ↦ gridLaw_nonneg N y
  have hpMass : ∑ y ∈ T, p y = 1 := signedWeight_mass_on A w f T hTs hmass
  have hqMass : ∑ y ∈ T, q y = 1 := gridLaw_mass_on N T hTg hNpos
  have hsep : (1 / 15 : ℚ) < totalVariation T p q :=
    signed_grid_tv_phase A w f N hw hmass hN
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
  have hcredit : (good.card : ℚ) * (2 / M) < 14 / 15 := by
    linarith only [hsep, htv]
  have hpaid := mul_lt_mul_of_pos_right hcredit hMpos
  have hcancel : (2 / M) * M = (2 : ℚ) := div_mul_cancel₀ 2 hMpos.ne'
  rw [mul_assoc, hcancel] at hpaid
  have hpaid' : 15 * (good.card : ℚ) < 7 * M := by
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
      15 * ((N : ℚ) - 2 * (A.card : ℚ) ^ 2) < 7 * M := by
    nlinarith only [hpaid', hcountQ]
  exact hfinal


/-- Above an explicit threshold the covering inequality cannot use the
2N branch of the maximum. The bound is crude but fully effective. -/
theorem phase_gap_cubic_branch (N : ℕ) (A : Finset ℤ)
    (hN : 108000≤N) (hA : MaximalStrongSidon (N:ℤ) A) :
    2*(N:ℚ)<(A.card:ℚ)^3 ∧
      15*(N:ℚ)<7*(A.card:ℚ)^3+30*(A.card:ℚ)^2 := by
  have hn : 2≤N := by omega
  have hg := maximalStrongSidon_phase_gap N A hn hA
  let m : ℚ := A.card
  have hmpos : 0<m := by
    dsimp [m]
    exact_mod_cast maximal_card_pos (by omega : 0<N) hA
  have hnQ : (108000:ℚ)≤N := by exact_mod_cast hN
  change 15*((N:ℚ)-2*m^2)<7*max (2*(N:ℚ)) (m^3) at hg
  have hbig : 2*(N:ℚ)<m^3 := by
    by_contra! hbad
    rw [max_eq_left hbad] at hg
    have hNsmall : (N:ℚ)<30*m^2 := by linarith only [hg]
    have hm3 : m^3<60*m^2 := by linarith only [hbad,hNsmall]
    have hms : m<60 := by
      by_contra! h
      have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg m)
      nlinarith only [hmul,hm3]
    have hsq := pow_lt_pow_left₀ hms hmpos.le (by decide : (2:ℕ)≠0)
    norm_num at hsq
    linarith only [hsq,hNsmall,hnQ]
  rw [max_eq_right hbig.le] at hg
  exact ⟨hbig,by linarith only [hg]⟩

/-- An explicit family of eventual cubic coefficients tending to 15/7.
The result quantifies every maximal strong Sidon set at the same endpoint. -/
theorem phase_effective_coefficient (L N : ℕ) (A : Finset ℤ)
    (hL : 0<L) (hN : max 108000 (L^3+2*L^2)≤N)
    (hA : MaximalStrongSidon (N:ℤ) A) :
    15*(L:ℚ)*(N:ℚ)<(7*(L:ℚ)+30)*(A.card:ℚ)^3 := by
  have hn : 108000≤N := (le_max_left _ _).trans hN
  have hNbig : L^3+2*L^2≤N := (le_max_right _ _).trans hN
  have hNQ : (L:ℚ)^3+2*(L:ℚ)^2≤(N:ℚ) := by exact_mod_cast hNbig
  have hLQ : (0:ℚ)<L := by exact_mod_cast hL
  have hcard : (0:ℚ)≤A.card := Nat.cast_nonneg _
  obtain ⟨_,hg⟩ := phase_gap_cubic_branch N A hn hA
  have hm : (L:ℚ)<A.card := by
    by_contra! hbad
    have h2 := pow_le_pow_left₀ hcard hbad 2
    have h3 := pow_le_pow_left₀ hcard hbad 3
    nlinarith only [hg,hNQ,h2,h3,show 0≤(L:ℚ)^3 by positivity]
  have hmul := mul_le_mul_of_nonneg_right hm.le (sq_nonneg (A.card:ℚ))
  have hg' := mul_lt_mul_of_pos_left hg hLQ
  nlinarith only [hmul,hg']

/-- Exact asymptotic lower-constant formulation, with all quantifiers.
This is equivalent to the liminf lower bound for the minimum maximal
strong Sidon cardinality, whenever that minimum is used. No filter
calculus or assumed existence of a limiting ratio is needed. -/
theorem phase_eventual_lower_constant (c : ℚ) (hc : c<15/7) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → ∀ A : Finset ℤ,
      MaximalStrongSidon (N:ℤ) A → c*(N:ℚ)<(A.card:ℚ)^3 := by
  have hden : 0<(15-7*c:ℚ) := by linarith only [hc]
  obtain ⟨L,hL⟩ := exists_nat_gt (max (1:ℚ) (30*c/(15-7*c)))
  have hLone : (1:ℚ)<L := lt_of_le_of_lt (le_max_left _ _) hL
  have hLpos : 0<L := by
    have hp : (0:ℚ)<L := by linarith only [hLone]
    exact_mod_cast hp
  have hLq : (0:ℚ)<L := by exact_mod_cast hLpos
  have hrat : 30*c/(15-7*c)<(L:ℚ) := lt_of_le_of_lt (le_max_right _ _) hL
  have hmul := (div_lt_iff₀ hden).mp hrat
  have hcL : c*(7*(L:ℚ)+30)<15*(L:ℚ) := by nlinarith only [hmul]
  refine ⟨max 108000 (L^3+2*L^2),?_⟩
  intro N hN A hA
  have hNpos : 0<N := by
    have hh : 108000≤N := (le_max_left _ _).trans hN
    omega
  have hNq : (0:ℚ)<N := by exact_mod_cast hNpos
  have hh := phase_effective_coefficient L N A hLpos hN hA
  have hcN := mul_lt_mul_of_pos_right hcL hNq
  by_contra! hbad
  have hbad' := mul_le_mul_of_nonneg_left hbad
    (show 0≤7*(L:ℚ)+30 by positivity)
  nlinarith only [hh,hcN,hbad']

end Erdos156MomentDeficit
