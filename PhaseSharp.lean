module

public import PhaseSidon

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators ComplexConjugate
open Complex

noncomputable section

variable {α : Type*}

/-!
# Sharp disk bound and the improved coefficient 144/67

The disk inequality `27(H^2-e^2)^2 ≤ 32 H^3 (Re z)^3` of
`PhaseRigidity.lean` does not use `‖z‖^2 ≥ (Re z)^2`.  In the regime
`3e ≤ H` that unused constraint is active: the exact minimum of
`Re z` over the disk `‖radialCube z - H‖ ≤ e` is `(H-e)^(1/3)`,
attained at the real point, and `H - e ≤ (Re z)^3` is the sharp
bound.  The first grid harmonic (`H ≥ 0.6366`, `e = 5/36`) is in
this regime; the third (`K ≥ 0.2122`) is not, and there the disk
inequality itself is sharp.  Feeding the sharp first-harmonic bound
into the same tangent certificate raises the total-variation gap
from `1/15` to `5/72` and the eventual lower coefficient from
`15/7 = 2.142857…` to `144/67 = 2.149253…`.  The exact ceiling of
this two-harmonic certificate (exact `H = 2/π`, `K = 2/(3π)`,
sharp disk bounds, tangent) is `δ* ≈ 0.069602`, coefficient
`2/(1-δ*) ≈ 2.14961`; see `check_sharp.py`.  This is a lower-constant
variant only: upper existence/optimality for Erdős #156 remains open
and no priority claim is made.
-/

/-- Sharp disk bound in the large-target regime `3e ≤ H`: the
constraint `‖z‖^2 ≥ (Re z)^2`, unused by `radial_disk_inequality`,
forces `(Re z)^3 ≥ H - e`.  Certificate:
`x^3(2H-x^3) - q(2Hx-q^2) = (q-x^2)(q^2+x^2q+x^4-2Hx)` with
`q = ‖z‖^2`, `x = Re z`, and the second factor is at least
`x(3x^3-2H) ≥ 0` because the disk inequality plus `H^2 ≥ 9e^2`
gives `3x^3 ≥ 2H`. -/
theorem radial_disk_sharp_large (z : ℂ) (H e : ℝ) (he : 0 ≤ e)
    (hH : e < H) (hlarge : 3 * e ≤ H)
    (hd : ‖radialCube z - (H : ℂ)‖ ≤ e) : H - e ≤ z.re ^ 3 := by
  obtain ⟨hx, hineq⟩ := radial_disk_inequality z H e he hH hd
  have hH0 : 0 < H := lt_of_le_of_lt he hH
  have h9 : 9 * e ^ 2 ≤ H ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hlarge) (show (0:ℝ) ≤ H + 3 * e by linarith)
    nlinarith only [h]
  have hcube : 2 * H ≤ 3 * z.re ^ 3 := by
    have hcert : (0:ℝ) ≤ (H ^ 2 - 9 * e ^ 2) * (17 * H ^ 2 - 9 * e ^ 2) :=
      mul_nonneg (sub_nonneg.mpr h9) (by nlinarith only [h9, sq_nonneg H])
    have hmul : 32 * H ^ 3 * (2 * H) ≤ 32 * H ^ 3 * (3 * z.re ^ 3) := by
      nlinarith only [hineq, hcert]
    have hpos : (0:ℝ) < 32 * H ^ 3 := by positivity
    exact le_of_mul_le_mul_left hmul hpos
  set q := Complex.normSq z with hqdef
  have hq : 0 ≤ q := Complex.normSq_nonneg z
  have hqx : z.re ^ 2 ≤ q := by
    rw [hqdef, Complex.normSq_apply]
    nlinarith only [sq_nonneg z.im]
  have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Complex.sq_norm] at hd2
  have hEq : Complex.normSq (radialCube z - (H : ℂ)) =
      q ^ 3 + H ^ 2 - 2 * H * q * z.re := by
    unfold radialCube
    change Complex.normSq ((q : ℂ) * z - (H : ℂ)) = _
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal, Complex.conj_ofReal]
    change q * q * q + H * H - 2 * ((q : ℂ) * z * (H : ℂ)).re = _
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  rw [hEq] at hd2
  have hX : H ^ 2 - e ^ 2 ≤ q * (2 * H * z.re - q ^ 2) := by
    nlinarith only [hd2]
  have hfactor : q * (2 * H * z.re - q ^ 2) ≤ z.re ^ 3 * (2 * H - z.re ^ 3) := by
    have h2 : (0:ℝ) ≤ q ^ 2 + z.re ^ 2 * q + z.re ^ 4 - 2 * H * z.re := by
      have ha : (0:ℝ) ≤ (q - z.re ^ 2) * (q + z.re ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hqx) (by positivity)
      have hb : (0:ℝ) ≤ z.re ^ 2 * (q - z.re ^ 2) :=
        mul_nonneg (sq_nonneg z.re) (sub_nonneg.mpr hqx)
      have hc : (0:ℝ) ≤ z.re * (3 * z.re ^ 3 - 2 * H) :=
        mul_nonneg hx (by linarith only [hcube])
      nlinarith only [ha, hb, hc]
    have hprod := mul_nonneg (sub_nonneg.mpr hqx) h2
    nlinarith only [hprod]
  have hsq : (H - z.re ^ 3) ^ 2 ≤ e ^ 2 := by
    nlinarith only [hX, hfactor]
  have habs : |H - z.re ^ 3| ≤ e := abs_le_of_sq_le_sq hsq he
  linarith only [(abs_le.mp habs).2]

/-- The sharp bound is attained: a real point `t ≥ 0` with
`H = t^3 + e` lies exactly on the disk boundary and has
`(Re t)^3 = H - e`.  So no bound of the form `(Re z)^3 ≥ H - e'`
with `e' < e` holds in this regime. -/
theorem radial_disk_sharp_large_eq (t e : ℝ) (_ht : 0 ≤ t) (he : 0 ≤ e) :
    ‖radialCube (t : ℂ) - ((t ^ 3 + e : ℝ) : ℂ)‖ = e ∧
      (t ^ 3 + e) - e = (t : ℂ).re ^ 3 := by
  have hrad : radialCube (t : ℂ) = ((t ^ 3 : ℝ) : ℂ) := by
    unfold radialCube
    rw [Complex.normSq_ofReal]
    push_cast
    ring
  constructor
  · rw [hrad]
    have : ((t ^ 3 : ℝ) : ℂ) - ((t ^ 3 + e : ℝ) : ℂ) = ((-e : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg he]
  · simp

/-- Equality case of the cubic disk polynomial certificate:
`4A^3 - 27q^2(A-q^2)^2 = (A-3q^2)^2(4A-3q^2)`.  The optimizing
branch `A = 3q^2` is feasible for `q = ‖z‖^2`, `A = 2H Re z` only
when `(Re z)^2 ≤ q` permits it, i.e. in the regime `H ≤ 3e`;
for `H > 3e` the sharp bound above replaces it. -/
theorem cubic_disk_polynomial_eq_iff (A q : ℝ) :
    27 * (q * (A - q ^ 2)) ^ 2 = 4 * A ^ 3 ↔ A = 3 * q ^ 2 ∨ 4 * A = 3 * q ^ 2 := by
  constructor
  · intro h
    have hfact : (A - 3 * q ^ 2) ^ 2 * (4 * A - 3 * q ^ 2) = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp hfact with h1 | h1
    · left
      have := sq_eq_zero_iff.mp h1
      linarith only [this]
    · right
      linarith only [h1]
  · rintro (rfl | h)
    · ring
    · linear_combination (-(A - 3 * q ^ 2) ^ 2) * h

/-- The tangent certificate is sharp as a function of `r` alone:
for every `r ∈ [0,1]` a unit point with `Re z = r` attains
`Re z^3 = 4r^3 - 3r`.  Any further gain must use more than the
first real moment (joint harmonics / Toeplitz positivity). -/
theorem third_harmonic_tangent_sharp (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = r ∧ (z ^ 3).re = 4 * r ^ 3 - 3 * r := by
  have hsq : Complex.normSq (⟨r, Real.sqrt (1 - r ^ 2)⟩ : ℂ) = 1 := by
    rw [Complex.normSq_apply]
    simp only
    rw [Real.mul_self_sqrt (by nlinarith only [hr0, hr1, sq_nonneg (r - 1)])]
    ring
  have hz : ‖(⟨r, Real.sqrt (1 - r ^ 2)⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, hsq, Real.sqrt_one]
  refine ⟨⟨r, Real.sqrt (1 - r ^ 2)⟩, hz, rfl, ?_⟩
  have h := unit_re_cube _ hz
  simpa using h

/-- Exact rational terminal certificate at TV `5/72`: sharp disk
bound on the first harmonic, disk inequality on the third,
tangent certificate between them. -/
theorem phase_scalar_gap_sharp (s : Finset α) (w : α → ℚ) (z : α → ℂ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hm : ∑ a ∈ s, w a = 1)
    (hz : ∀ a ∈ s, ‖z a‖ = 1) (H K : ℝ)
    (hH : (6366/10000 : ℝ) ≤ H) (hK : (2122/10000 : ℝ) ≤ K)
    (h1 : ‖radialCube (cExpect s w z) - (H : ℂ)‖ ≤ 5/36)
    (h3 : ‖radialCube (-(cExpect s w (fun a => z a ^ 3))) - (K : ℂ)‖ ≤ 5/36) :
    False := by
  have hfirst3 := radial_disk_sharp_large (cExpect s w z) H (5/36)
    (by norm_num) (by linarith only [hH]) (by linarith only [hH]) h1
  have hr3 : (7924/10000 : ℝ) ^ 3 < (cExpect s w z).re ^ 3 := by
    have hmargin : (7924/10000 : ℝ) ^ 3 < 6366/10000 - 5/36 := by norm_num
    linarith only [hfirst3, hmargin, hH]
  have hfirst : (7924/10000 : ℝ) ≤ (cExpect s w z).re := by
    by_contra! hbad
    have hfac : (0:ℝ) < ((7924/10000 : ℝ) - (cExpect s w z).re) *
        ((7924/10000 : ℝ) ^ 2 + (7924/10000 : ℝ) * (cExpect s w z).re +
          (cExpect s w z).re ^ 2) :=
      mul_pos (by linarith only [hbad])
        (by nlinarith only [sq_nonneg ((7924/10000 : ℝ) + (cExpect s w z).re / 2),
          sq_nonneg (cExpect s w z).re])
    nlinarith only [hr3, hfac]
  have hthird := radial_real_lower (-(cExpect s w (fun a => z a ^ 3))) K
    (2122/10000) (5/36) (388/1000)
    (by norm_num) (by norm_num) hK h3 (by norm_num)
  have htan := third_harmonic_tangent s w z hw hm hz (7924/10000)
    (by norm_num) hfirst
  rw [Complex.neg_re] at hthird
  norm_num at htan hthird
  linarith only [htan, hthird]

theorem signed_grid_tv_sharp
    (s : Finset α) (w f : α → ℚ) (N : ℕ)
    (hw : ∀ a ∈ s,0≤w a) (hmass : ∑ a ∈ s,w a=1) (hN : 2≤N) :
    (5/72:ℚ) < totalVariation (comparisonSupport s f N)
      (signedWeight s w f) (gridLaw N) := by
  let T := comparisonSupport s f N
  let p := signedWeight s w f
  let q := gridLaw N
  let z := fun a => centeredPhase N Real.pi (f a)
  have hTs : signedSupport s f ⊆ T := Finset.subset_union_left
  have hTg : (Finset.range N).image (gridPoint N) ⊆ T := Finset.subset_union_right
  obtain ⟨H,hH,hfirst⟩ := centered_grid_first N T hN hTg
  obtain ⟨K,hK,hthird⟩ := centered_grid_third N T hN hTg
  change (5/72:ℚ)<totalVariation T p q
  by_contra! hbad
  have hδ' : ((totalVariation T p q : ℚ):ℝ)≤((5/72:ℚ):ℝ) :=
    Rat.cast_le.mpr hbad
  have hδ : ((totalVariation T p q : ℚ):ℝ)≤5/72 := by
    norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hδ'
    exact hδ'
  have hTV (k : ℝ) :
      ‖cExpect T p (centeredPhase N k)-cExpect T q (centeredPhase N k)‖≤5/36 := by
    have hh := complex_tv_bound T p q (centeredPhase N k) (fun a _ => centeredPhase_norm _ _ _)
    have he : (∑ a ∈ T, ((|p a-q a| : ℚ):ℝ))=2*((totalVariation T p q : ℚ):ℝ) := by
      unfold totalVariation
      push_cast
      ring
    rw [he] at hh
    linarith only [hh,hδ]
  have hp1 : cExpect T p (centeredPhase N Real.pi) = radialCube (cExpect s w z) :=
    signed_centered_factor s w f T hTs N Real.pi
  have hp3 : cExpect T p (centeredPhase N (3*Real.pi)) =
      radialCube (cExpect s w (fun a => z a^3)) := by
    rw [signed_centered_factor s w f T hTs N (3*Real.pi)]
    simp only [z,centeredPhase_triple]
  have h1 := hTV Real.pi
  change ‖cExpect T p (centeredPhase N Real.pi)-cExpect T (gridLaw N) (centeredPhase N Real.pi)‖≤5/36 at h1
  rw [hp1,hfirst] at h1
  have h3 := hTV (3*Real.pi)
  change ‖cExpect T p (centeredPhase N (3*Real.pi))-cExpect T (gridLaw N) (centeredPhase N (3*Real.pi))‖≤5/36 at h3
  rw [hp3,hthird] at h3
  have h3' : ‖radialCube (-(cExpect s w (fun a => z a^3)))-(K:ℂ)‖≤5/36 := by
    rw [radialCube_neg,show -radialCube (cExpect s w (fun a => z a^3))-(K:ℂ) =
      -(radialCube (cExpect s w (fun a => z a^3))-(-(K:ℂ))) by ring,norm_neg]
    exact h3
  exact phase_scalar_gap_sharp s w z hw hmass (fun a _ => centeredPhase_norm _ _ (f a))
    H K hH hK h1 h3'


theorem maximalStrongSidon_sharp_gap
    (N : ℕ) (A : Finset ℤ)
    (hN : 2 ≤ N) (hA : MaximalStrongSidon (N : ℤ) A) :
    144 * ((N : ℚ) - 2 * (A.card : ℚ) ^ 2) <
      67 * max (2 * (N : ℚ)) ((A.card : ℚ) ^ 3) := by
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
  have hsep : (5 / 72 : ℚ) < totalVariation T p q :=
    signed_grid_tv_sharp A w f N hw hmass hN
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
  have hcredit : (good.card : ℚ) * (2 / M) < 67 / 72 := by
    linarith only [hsep, htv]
  have hpaid := mul_lt_mul_of_pos_right hcredit hMpos
  have hcancel : (2 / M) * M = (2 : ℚ) := div_mul_cancel₀ 2 hMpos.ne'
  rw [mul_assoc, hcancel] at hpaid
  have hpaid' : 144 * (good.card : ℚ) < 67 * M := by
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
      144 * ((N : ℚ) - 2 * (A.card : ℚ) ^ 2) < 67 * M := by
    nlinarith only [hpaid', hcountQ]
  exact hfinal


/-- Above an explicit threshold the covering inequality cannot use the
2N branch of the maximum. The bound is crude but fully effective. -/

theorem sharp_gap_cubic_branch (N : ℕ) (A : Finset ℤ)
    (hN : 108000≤N) (hA : MaximalStrongSidon (N:ℤ) A) :
    2*(N:ℚ)<(A.card:ℚ)^3 ∧
      144*(N:ℚ)<67*(A.card:ℚ)^3+288*(A.card:ℚ)^2 := by
  have hn : 2≤N := by omega
  have hg := maximalStrongSidon_sharp_gap N A hn hA
  let m : ℚ := A.card
  have hmpos : 0<m := by
    dsimp [m]
    exact_mod_cast maximal_card_pos (by omega : 0<N) hA
  have hnQ : (108000:ℚ)≤N := by exact_mod_cast hN
  change 144*((N:ℚ)-2*m^2)<67*max (2*(N:ℚ)) (m^3) at hg
  have hbig : 2*(N:ℚ)<m^3 := by
    by_contra! hbad
    rw [max_eq_left hbad] at hg
    have hm2 : (0:ℚ)<m^2 := pow_pos hmpos 2
    have hNsmall : (N:ℚ)<30*m^2 := by linarith only [hg,hm2]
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

/-- An explicit family of eventual cubic coefficients tending to 144/67.
The result quantifies every maximal strong Sidon set at the same endpoint. -/

theorem sharp_effective_coefficient (L N : ℕ) (A : Finset ℤ)
    (hL : 0<L) (hN : max 108000 (L^3+2*L^2)≤N)
    (hA : MaximalStrongSidon (N:ℤ) A) :
    144*(L:ℚ)*(N:ℚ)<(67*(L:ℚ)+288)*(A.card:ℚ)^3 := by
  have hn : 108000≤N := (le_max_left _ _).trans hN
  have hNbig : L^3+2*L^2≤N := (le_max_right _ _).trans hN
  have hNQ : (L:ℚ)^3+2*(L:ℚ)^2≤(N:ℚ) := by exact_mod_cast hNbig
  have hLQ : (0:ℚ)<L := by exact_mod_cast hL
  have hcard : (0:ℚ)≤A.card := Nat.cast_nonneg _
  obtain ⟨_,hg⟩ := sharp_gap_cubic_branch N A hn hA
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

theorem sharp_eventual_lower_constant (c : ℚ) (hc : c<144/67) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → ∀ A : Finset ℤ,
      MaximalStrongSidon (N:ℤ) A → c*(N:ℚ)<(A.card:ℚ)^3 := by
  have hden : 0<(144-67*c:ℚ) := by linarith only [hc]
  obtain ⟨L,hL⟩ := exists_nat_gt (max (1:ℚ) (288*c/(144-67*c)))
  have hLone : (1:ℚ)<L := lt_of_le_of_lt (le_max_left _ _) hL
  have hLpos : 0<L := by
    have hp : (0:ℚ)<L := by linarith only [hLone]
    exact_mod_cast hp
  have hLq : (0:ℚ)<L := by exact_mod_cast hLpos
  have hrat : 288*c/(144-67*c)<(L:ℚ) := lt_of_le_of_lt (le_max_right _ _) hL
  have hmul := (div_lt_iff₀ hden).mp hrat
  have hcL : c*(67*(L:ℚ)+288)<144*(L:ℚ) := by nlinarith only [hmul]
  refine ⟨max 108000 (L^3+2*L^2),?_⟩
  intro N hN A hA
  have hNpos : 0<N := by
    have hh : 108000≤N := (le_max_left _ _).trans hN
    omega
  have hNq : (0:ℚ)<N := by exact_mod_cast hNpos
  have hh := sharp_effective_coefficient L N A hLpos hN hA
  have hcN := mul_lt_mul_of_pos_right hcL hNq
  by_contra! hbad
  have hbad' := mul_le_mul_of_nonneg_left hbad
    (show 0≤67*(L:ℚ)+288 by positivity)
  nlinarith only [hh,hcN,hbad']

end
end Erdos156MomentDeficit
