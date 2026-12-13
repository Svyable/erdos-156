module

public import FourierCore
public import SidonGap

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators ComplexConjugate
open Complex

noncomputable section

variable {α β : Type*}

/-- Transport a complex character through the actual finite pushforward. -/
theorem pushWeight_cExpect [DecidableEq β]
    (s : Finset α) (T : Finset β) (w : α → ℚ)
    (f : α → β) (z : β → ℂ) (hmap : ∀ a ∈ s, f a ∈ T) :
    cExpect T (pushWeight s w f) z = cExpect s w (fun a => z (f a)) := by
  unfold cExpect pushWeight
  simp_rw [Rat.cast_sum,Finset.sum_mul]
  calc
    _ = ∑ b ∈ T, ∑ a ∈ s.filter (fun a => f a=b), (w a : ℂ)*z (f a) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap _

/-- The signed convolution cubes each character magnitude.
The factorization concerns the actual pushforward law, not a surrogate. -/
theorem signed_character_factor (s : Finset α) (w f : α → ℚ)
    (T : Finset ℚ) (hT : signedSupport s f ⊆ T) (k : ℝ) :
    cExpect T (signedWeight s w f) (phase k) =
      (cExpect s w (fun a => phase k (f a)))^2 *
        conj (cExpect s w (fun a => phase k (f a))) := by
  unfold signedWeight
  rw [pushWeight_cExpect (jointSupport s s s) T (jointWeight w w w)
    (signedValue f) (phase k) (fun a ha => hT (Finset.mem_image_of_mem _ ha))]
  have hc : conj (cExpect s w (fun a => phase k (f a))) =
    ∑ a ∈ s, (w a : ℂ)*conj (phase k (f a)) := by
    simp [cExpect,map_sum,map_mul]
  rw [hc]
  unfold cExpect jointSupport jointWeight signedValue
  simp only [Rat.cast_mul,sub_eq_add_neg,phase_add,phase_neg]
  let g : α → ℂ := fun a => (w a : ℂ)*phase k (f a)
  let h : α → ℂ := fun a => (w a : ℂ)*conj (phase k (f a))
  calc
    _ = ∑ p ∈ s.product (s.product s), g p.1 * g p.2.1 * h p.2.2 := by
      apply Finset.sum_congr rfl
      intro p _
      unfold g h
      ring
    _ = ∑ a ∈ s, ∑ bc ∈ s.product s, g a * g bc.1 * h bc.2 :=
      Finset.sum_product' s (s.product s) (fun a bc => g a * g bc.1 * h bc.2)
    _ = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, g a * g b * h c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_product' s s (fun b c => g a * g b * h c)
    _ = ∑ a ∈ s, ∑ b ∈ s, (g a * g b) * (∑ c ∈ s, h c) := by
      simp only [Finset.mul_sum]
    _ = ∑ a ∈ s, (g a * (∑ b ∈ s, g b)) * (∑ c ∈ s, h c) := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = (∑ b ∈ s, g a * g b) * (∑ c ∈ s, h c) :=
          (Finset.sum_mul s (fun b => g a * g b) (∑ c ∈ s, h c)).symm
        _ = _ := by rw [← Finset.mul_sum s g (g a)]
    _ = (∑ a ∈ s, g a)^2 * (∑ c ∈ s, h c) := by
      rw [pow_two,Finset.sum_mul,Finset.sum_mul]

theorem signed_character_norm (s : Finset α) (w f : α → ℚ)
    (T : Finset ℚ) (hT : signedSupport s f ⊆ T) (k : ℝ) :
    ‖cExpect T (signedWeight s w f) (phase k)‖ =
      ‖cExpect s w (fun a => phase k (f a))‖^3 := by
  rw [signed_character_factor s w f T hT k,norm_mul,norm_pow,Complex.norm_conj]
  ring

/-- Exact geometric-sum evaluation of the finite reference grid. -/
def gridBase (N : ℕ) (k : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k/(N : ℝ) : ℝ) : ℂ))

theorem gridBase_norm (N : ℕ) (k : ℝ) : ‖gridBase N k‖=1 := by
  unfold gridBase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem grid_phase_pow (N i : ℕ) (k : ℝ) :
    phase k (gridPoint N i) = (gridBase N k)^(i+1) := by
  unfold phase gridPoint gridBase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem grid_character_geometric (N : ℕ) (T : Finset ℚ)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) (k : ℝ) :
    cExpect T (gridLaw N) (phase k) =
      (1 / (N : ℂ)) * gridBase N k * ∑ i ∈ Finset.range N, (gridBase N k)^i := by
  unfold gridLaw
  rw [pushWeight_cExpect (Finset.range N) T (gridWeight N) (gridPoint N)
    (phase k) (fun i hi => hT (Finset.mem_image_of_mem _ hi))]
  unfold cExpect gridWeight
  simp_rw [grid_phase_pow,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,pow_succ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gridBase_pow (N : ℕ) (hN : 0<N) (k : ℝ) :
    (gridBase N k)^N = Complex.exp (Complex.I * (k : ℂ)) := by
  unfold gridBase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  have hne : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  field_simp

/-- The first grid harmonic is larger than the exact rational threshold
needed for the two-harmonic obstruction. No limiting grid argument. -/
theorem grid_first_harmonic (N : ℕ) (T : Finset ℚ) (hN : 0<N)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) :
    (125/216 : ℝ) + 2/35 < ‖cExpect T (gridLaw N) (phase Real.pi)‖ := by
  let z := gridBase N Real.pi
  let S := ∑ i ∈ Finset.range N, z^i
  have hz : ‖z‖=1 := gridBase_norm N Real.pi
  have hpow : z^N = -1 := by
    rw [show z^N=(gridBase N Real.pi)^N by rfl,gridBase_pow N hN,mul_comm]
    exact Complex.exp_pi_mul_I
  have hgeom : S*(z-1)=(-2:ℂ) := by
    have h := geom_sum_mul z N
    change S*(z-1)=z^N-1 at h
    rw [hpow] at h
    convert h using 1; ring
  have hnrm := congrArg (fun z : ℂ => ‖z‖) hgeom
  rw [norm_mul,norm_neg,Complex.norm_two] at hnrm
  have hNreal : (0:ℝ)<N := by exact_mod_cast hN
  have hbound : ‖z-1‖ ≤ Real.pi/(N:ℝ) := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=Real.pi/(N:ℝ))
    simpa only [z,gridBase,Real.norm_eq_abs,abs_of_nonneg (div_nonneg Real.pi_pos.le hNreal.le)] using h
  have h2 : 2 ≤ ‖S‖*(Real.pi/(N:ℝ)) := by
    rw [← hnrm]
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  have hg : ‖cExpect T (gridLaw N) (phase Real.pi)‖ = ‖S‖/(N:ℝ) := by
    rw [grid_character_geometric N T hT Real.pi]
    change ‖(1/(N:ℂ))*z*S‖ = _
    rw [norm_mul,norm_mul,norm_div,norm_one,Complex.norm_natCast,hz,mul_one]
    ring
  rw [hg]
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_right hbad Real.pi_pos.le
  have hlt := mul_lt_mul_of_pos_left Real.pi_lt_d4
    (by norm_num : (0:ℝ) < 125/216+2/35)
  have hn : ‖S‖/(N:ℝ)*Real.pi=‖S‖*(Real.pi/(N:ℝ)) := by ring
  rw [hn] at hmul
  linarith only [h2,hmul,hlt]

/-- The second harmonic of the same grid is exactly zero for N>=2. -/
theorem grid_second_harmonic (N : ℕ) (T : Finset ℚ) (hN : 2≤N)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) :
    cExpect T (gridLaw N) (phase (2*Real.pi))=0 := by
  let z := gridBase N (2*Real.pi)
  have hn : 0<N := by omega
  have hp : z^N=1 := by
    rw [show z^N=(gridBase N (2*Real.pi))^N by rfl,gridBase_pow N hn]
    rw [show Complex.I * ((2*Real.pi : ℝ):ℂ)=2*(Real.pi:ℂ)*Complex.I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have hz : z≠1 := by
    intro he
    have hform : z=Complex.exp (2*(Real.pi:ℂ)*Complex.I*(1:ℕ)/(N:ℂ)) := by
      unfold z gridBase
      congr 1
      push_cast
      ring
    rw [hform] at he
    have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k:=1) (N:=N) hn.ne').mp he
    have hh := Nat.le_of_dvd (by decide : 0<1) hd
    omega
  have hgeom := geom_sum_mul z N
  rw [hp,sub_self] at hgeom
  have hS : (∑ i ∈ Finset.range N,z^i)=0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz)
  rw [grid_character_geometric N T hT]
  change (1/(N:ℂ))*z*(∑ i ∈ Finset.range N,z^i)=0
  rw [hS,mul_zero]

/-- A finite signed iid law cannot approximate the genuine uniform grid.
No support restriction on the source is needed by the harmonic argument. -/
theorem signed_grid_tv_fourier
    (s : Finset α) (w f : α → ℚ) (N : ℕ)
    (hw : ∀ a ∈ s,0≤w a) (hmass : ∑ a ∈ s,w a=1) (hN : 2≤N) :
    (1/35:ℚ) < totalVariation (comparisonSupport s f N)
      (signedWeight s w f) (gridLaw N) := by
  let T := comparisonSupport s f N
  let p := signedWeight s w f
  let q := gridLaw N
  let δ : ℝ := (totalVariation T p q : ℚ)
  let u := ‖cExpect s w (fun a => phase Real.pi (f a))‖
  let v := ‖cExpect s w (fun a => phase (2*Real.pi) (f a))‖
  have hTs : signedSupport s f ⊆ T := Finset.subset_union_left
  have hTg : (Finset.range N).image (gridPoint N) ⊆ T := Finset.subset_union_right
  have hC : 2*u^2-1≤v := by
    unfold u v
    have h := two_harmonic_constraint s w (fun a => phase Real.pi (f a)) hw hmass
      (fun a _ => phase_norm _ _)
    simpa only [phase_double] using h
  have hP : ‖cExpect T p (phase Real.pi)‖=u^3 :=
    signed_character_norm s w f T hTs Real.pi
  have hQ : ‖cExpect T p (phase (2*Real.pi))‖=v^3 :=
    signed_character_norm s w f T hTs (2*Real.pi)
  have hTV (k : ℝ) : ‖cExpect T p (phase k)-cExpect T q (phase k)‖≤2*δ := by
    have hh := complex_tv_bound T p q (phase k) (fun a _ => phase_norm _ _)
    have he : (∑ a ∈ T, ((|p a-q a| : ℚ) : ℝ))=2*δ := by
      unfold δ totalVariation
      push_cast
      ring
    rwa [he] at hh
  have hg1 := grid_first_harmonic N T (by omega) hTg
  have hg2 := grid_second_harmonic N T hN hTg
  have ht1 : ‖cExpect T q (phase Real.pi)‖≤‖cExpect T p (phase Real.pi)‖+2*δ := by
    have h := norm_sub_le (cExpect T p (phase Real.pi))
      (cExpect T p (phase Real.pi)-cExpect T q (phase Real.pi))
    rw [sub_sub_cancel] at h
    linarith only [h,hTV Real.pi]
  have hfirst : (125/216:ℝ)+2/35 < ‖cExpect T p (phase Real.pi)‖+2*δ :=
    hg1.trans_le ht1
  have hsecond : ‖cExpect T p (phase (2*Real.pi))‖≤2*δ := by
    have hh := hTV (2*Real.pi)
    change ‖cExpect T p (phase (2*Real.pi))-cExpect T (gridLaw N) (phase (2*Real.pi))‖≤2*δ at hh
    simpa only [hg2,sub_zero] using hh
  have h := two_harmonic_scalar_gap u v _ _ δ
    (norm_nonneg _) (norm_nonneg _) hC hP hQ hfirst hsecond
  change (1/35:ℚ)<totalVariation T p q
  have hh : (((1/35:ℚ):ℝ)) < ((totalVariation T p q : ℚ):ℝ) := by
    norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact h
  exact Rat.cast_lt.mp hh

end
end Erdos156MomentDeficit
