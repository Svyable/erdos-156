module

public import PhaseRigidity

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators ComplexConjugate
open Complex

noncomputable section

variable {α : Type*}

/-- Use the actual midpoint of the finite grid, not its limiting midpoint. -/
def gridCenter (N : ℕ) : ℚ := ((N:ℚ)+1)/(2*(N:ℚ))

def centeredPhase (N : ℕ) (k : ℝ) (x : ℚ) : ℂ :=
  phase k (x-gridCenter N)

theorem centeredPhase_norm (N : ℕ) (k : ℝ) (x : ℚ) :
    ‖centeredPhase N k x‖=1 := phase_norm _ _

theorem phase_triple (k : ℝ) (x : ℚ) :
    phase (3*k) x = phase k x ^ 3 := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem centeredPhase_triple (N : ℕ) (k : ℝ) (x : ℚ) :
    centeredPhase N (3*k) x = centeredPhase N k x ^ 3 :=
  phase_triple _ _

/-- Translation commutes with the finite expectation. -/
theorem centered_character_mul (s : Finset α) (w f : α → ℚ) (N : ℕ) (k : ℝ) :
    cExpect s w (fun a => centeredPhase N k (f a)) =
      phase k (-gridCenter N) * cExpect s w (fun a => phase k (f a)) := by
  unfold cExpect centeredPhase
  simp only [sub_eq_add_neg,phase_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The signed product law has net translation one, hence the exact
centered convolution is the radial cube of the centered source. -/
theorem signed_centered_factor (s : Finset α) (w f : α → ℚ)
    (T : Finset ℚ) (hT : signedSupport s f ⊆ T) (N : ℕ) (k : ℝ) :
    cExpect T (signedWeight s w f) (centeredPhase N k) =
      radialCube (cExpect s w (fun a => centeredPhase N k (f a))) := by
  have h := centered_character_mul T (signedWeight s w f) (fun y => y) N k
  change cExpect T (signedWeight s w f) (centeredPhase N k) =
    phase k (-gridCenter N) * cExpect T (signedWeight s w f) (phase k) at h
  rw [h,signed_character_factor s w f T hT k,centered_character_mul s w f N k]
  let z := phase k (-gridCenter N)
  let m := cExpect s w (fun a => phase k (f a))
  have hz : z*conj z=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]
    norm_num
  calc
    _ = (z*m)^2*conj (z*m) := by
      rw [map_mul]
      calc
        z*(m^2*conj m) = z*(m^2*conj m)*1 := by ring
        _ = z*(m^2*conj m)*(z*conj z) := by rw [hz]
        _ = _ := by ring
    _ = _ := radialCube_factor _

private theorem exp_half_turn (θ : ℝ) :
    Complex.exp (Complex.I*(θ:ℂ)) - Complex.exp (Complex.I*(-(θ:ℂ))) =
      2*(Real.sin θ:ℂ)*Complex.I := by
  rw [show Complex.I*(θ:ℂ)=(θ:ℂ)*Complex.I by ring,
    show Complex.I*(-(θ:ℂ))=(-(θ:ℂ))*Complex.I by ring,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  simp only [← Complex.ofReal_sin]
  ring

/-- Exact centered geometric sum at any odd half-turn frequency.
The sign premise is evaluated at pi and 3*pi below. -/
theorem centered_grid_sine (N : ℕ) (T : Finset ℚ) (k σ : ℝ)
    (hN : 0<N) (hT : (Finset.range N).image (gridPoint N) ⊆ T)
    (hpow : Complex.exp (Complex.I*(k:ℂ)) = -1)
    (hrot : Complex.exp (Complex.I*((-k/2:ℝ):ℂ)) = -(σ:ℂ)*Complex.I)
    (hsin : 0<Real.sin (k/(2*(N:ℝ)))) :
    cExpect T (gridLaw N) (centeredPhase N k) =
      ((σ/((N:ℝ)*Real.sin (k/(2*(N:ℝ)))):ℝ):ℂ) := by
  let θ := k/(2*(N:ℝ))
  let z := gridBase N k
  let E := Complex.exp (Complex.I*(θ:ℂ))
  let F := Complex.exp (Complex.I*(-(θ:ℂ)))
  let S := ∑ i ∈ Finset.range N,z^i
  let R := Complex.exp (Complex.I*((-k/2:ℝ):ℂ))
  have hN0 : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have hNreal : (0:ℝ)<N := by exact_mod_cast hN
  have hR : R=-(σ:ℂ)*Complex.I := hrot
  have hzN : z^N=-1 := by
    change (gridBase N k)^N=-1
    rw [gridBase_pow N hN k,hpow]
  have hgeom : S*(z-1)=(-2:ℂ) := by
    have hh := geom_sum_mul z N
    change S*(z-1)=z^N-1 at hh
    rw [hzN] at hh
    convert hh using 1; ring
  have hE2 : E*E=z := by
    unfold E z gridBase θ
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hEF : E*F=1 := by
    unfold E F
    rw [← Complex.exp_add]
    have he : Complex.I*(θ:ℂ)+Complex.I*(-(θ:ℂ))=0 := by ring
    rw [he,Complex.exp_zero]
  have hES : E*(2*(Real.sin θ:ℂ)*Complex.I)=z-1 := by
    rw [← exp_half_turn θ]
    change E*(E-F)=z-1
    rw [mul_sub,hE2,hEF]
  have hphase : phase k (-gridCenter N)*z=R*E := by
    unfold phase gridCenter z gridBase R E θ
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hC : cExpect T (gridLaw N) (centeredPhase N k) =
      (1/(N:ℂ))*R*E*S := by
    have h := centered_character_mul T (gridLaw N) (fun y => y) N k
    change cExpect T (gridLaw N) (centeredPhase N k) =
      phase k (-gridCenter N)*cExpect T (gridLaw N) (phase k) at h
    rw [h,grid_character_geometric N T hT]
    change phase k (-gridCenter N)*((1/(N:ℂ))*z*S)=_
    calc
      _ = (1/(N:ℂ))*(phase k (-gridCenter N)*z)*S := by ring
      _ = _ := by rw [hphase]; ring
  have hprod : cExpect T (gridLaw N) (centeredPhase N k) *
      (2*(Real.sin θ:ℂ)*Complex.I) = (1/(N:ℂ))*R*(-2) := by
    rw [hC]
    calc
      _ = (1/(N:ℂ))*R*S*(E*(2*(Real.sin θ:ℂ)*Complex.I)) := by ring
      _ = (1/(N:ℂ))*R*(S*(z-1)) := by rw [hES]; ring
      _ = _ := by rw [hgeom]
  change cExpect T (gridLaw N) (centeredPhase N k) =
    ((σ/((N:ℝ)*Real.sin θ):ℝ):ℂ)
  have hs : (Real.sin θ:ℂ)≠0 := by
    intro h
    have hh := congrArg Complex.re h
    change Real.sin θ=0 at hh
    exact (show 0<Real.sin θ from hsin).ne' hh
  have hI : Complex.I≠0 := Complex.I_ne_zero
  have hnz : (2*(Real.sin θ:ℂ)*Complex.I)≠0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) hs) hI
  apply mul_right_cancel₀ hnz
  rw [hprod,hR]
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  field_simp [hN0,hs]

private theorem negative_half_turn :
    Complex.exp (Complex.I*((-Real.pi/2:ℝ):ℂ)) = -Complex.I := by
  rw [show Complex.I*((-Real.pi/2:ℝ):ℂ)=-( (Real.pi:ℂ)/2*Complex.I) by push_cast; ring,
    Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  exact Complex.inv_I

private theorem negative_full_half_turn :
    Complex.exp (Complex.I*(-(Real.pi:ℂ)))=(-1:ℂ) := by
  rw [show Complex.I*(-(Real.pi:ℂ))=-((Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num

/-- First harmonic of the actual finite midpoint-centered grid is positive. -/
theorem centered_grid_first (N : ℕ) (T : Finset ℚ) (hN : 2≤N)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) :
    ∃ H : ℝ, (6366/10000:ℝ) ≤ H ∧
      cExpect T (gridLaw N) (centeredPhase N Real.pi)=(H:ℂ) := by
  have hn : 0<N := by omega
  have hnR : (2:ℝ)≤N := by exact_mod_cast hN
  have hθ0 : 0<Real.pi/(2*(N:ℝ)) := by positivity
  have hθpi : Real.pi/(2*(N:ℝ)) < Real.pi := by
    apply (div_lt_iff₀ (by positivity : 0<2*(N:ℝ))).mpr
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (show 0≤(N:ℝ)-2 by linarith)]
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  let H := 1/((N:ℝ)*Real.sin (Real.pi/(2*(N:ℝ))))
  refine ⟨H,?_,?_⟩
  · have hd : 0<(N:ℝ)*Real.sin (Real.pi/(2*(N:ℝ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (Real.sin_le hθ0.le) (show 0≤(N:ℝ) by positivity)
    have hden : (N:ℝ)*(Real.pi/(2*(N:ℝ)))=Real.pi/2 := by field_simp
    rw [hden] at hmul
    change (6366/10000:ℝ)≤1/((N:ℝ)*Real.sin (Real.pi/(2*(N:ℝ))))
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hmul,Real.pi_lt_d4]
  · exact centered_grid_sine N T Real.pi 1 hn hT
      (by rw [mul_comm]; exact Complex.exp_pi_mul_I)
      (by rw [negative_half_turn]; norm_num) hs

/-- Third harmonic of the same grid is NEGATIVE, including N=2. -/
theorem centered_grid_third (N : ℕ) (T : Finset ℚ) (hN : 2≤N)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) :
    ∃ K : ℝ, (2122/10000:ℝ) ≤ K ∧
      cExpect T (gridLaw N) (centeredPhase N (3*Real.pi))=(- (K:ℂ)) := by
  have hn : 0<N := by omega
  have hnR : (2:ℝ)≤N := by exact_mod_cast hN
  have hθ0 : 0<(3*Real.pi)/(2*(N:ℝ)) := by positivity
  have hθpi : (3*Real.pi)/(2*(N:ℝ)) < Real.pi := by
    apply (div_lt_iff₀ (by positivity : 0<2*(N:ℝ))).mpr
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (show 0≤(N:ℝ)-2 by linarith)]
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hp : Complex.exp (Complex.I*((3*Real.pi:ℝ):ℂ)) = -1 := by
    rw [show Complex.I*((3*Real.pi:ℝ):ℂ)=(3:ℕ)*((Real.pi:ℂ)*Complex.I) by push_cast; ring,
      Complex.exp_nat_mul,Complex.exp_pi_mul_I]
    norm_num
  have hr : Complex.exp (Complex.I*((-(3*Real.pi)/2:ℝ):ℂ)) = Complex.I := by
    rw [show Complex.I*((-(3*Real.pi)/2:ℝ):ℂ)=
        Complex.I*(-(Real.pi:ℂ))+Complex.I*((-Real.pi/2:ℝ):ℂ) by push_cast; ring,
      Complex.exp_add,negative_full_half_turn,negative_half_turn]
    ring
  let K := 1/((N:ℝ)*Real.sin ((3*Real.pi)/(2*(N:ℝ))))
  refine ⟨K,?_,?_⟩
  · have hd : 0<(N:ℝ)*Real.sin ((3*Real.pi)/(2*(N:ℝ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (Real.sin_le hθ0.le) (show 0≤(N:ℝ) by positivity)
    have hden : (N:ℝ)*((3*Real.pi)/(2*(N:ℝ)))=3*Real.pi/2 := by field_simp
    rw [hden] at hmul
    change (2122/10000:ℝ)≤1/((N:ℝ)*Real.sin ((3*Real.pi)/(2*(N:ℝ))))
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hmul,Real.pi_lt_d4]
  · have h := centered_grid_sine N T (3*Real.pi) (-1) hn hT hp
      (by rw [hr]; norm_num) hs
    rw [h]
    unfold K
    push_cast
    ring

/-- The phase-sensitive finite signed-iid obstruction.
No source support bound, no limit or numerical root approximation. -/
theorem signed_grid_tv_phase
    (s : Finset α) (w f : α → ℚ) (N : ℕ)
    (hw : ∀ a ∈ s,0≤w a) (hmass : ∑ a ∈ s,w a=1) (hN : 2≤N) :
    (1/15:ℚ) < totalVariation (comparisonSupport s f N)
      (signedWeight s w f) (gridLaw N) := by
  let T := comparisonSupport s f N
  let p := signedWeight s w f
  let q := gridLaw N
  let z := fun a => centeredPhase N Real.pi (f a)
  have hTs : signedSupport s f ⊆ T := Finset.subset_union_left
  have hTg : (Finset.range N).image (gridPoint N) ⊆ T := Finset.subset_union_right
  obtain ⟨H,hH,hfirst⟩ := centered_grid_first N T hN hTg
  obtain ⟨K,hK,hthird⟩ := centered_grid_third N T hN hTg
  change (1/15:ℚ)<totalVariation T p q
  by_contra! hbad
  have hδ' : ((totalVariation T p q : ℚ):ℝ)≤((1/15:ℚ):ℝ) :=
    Rat.cast_le.mpr hbad
  have hδ : ((totalVariation T p q : ℚ):ℝ)≤1/15 := by
    norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hδ'
    exact hδ'
  have hTV (k : ℝ) :
      ‖cExpect T p (centeredPhase N k)-cExpect T q (centeredPhase N k)‖≤2/15 := by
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
  change ‖cExpect T p (centeredPhase N Real.pi)-cExpect T (gridLaw N) (centeredPhase N Real.pi)‖≤2/15 at h1
  rw [hp1,hfirst] at h1
  have h3 := hTV (3*Real.pi)
  change ‖cExpect T p (centeredPhase N (3*Real.pi))-cExpect T (gridLaw N) (centeredPhase N (3*Real.pi))‖≤2/15 at h3
  rw [hp3,hthird] at h3
  have h3' : ‖radialCube (-(cExpect s w (fun a => z a^3)))-(K:ℂ)‖≤2/15 := by
    rw [radialCube_neg,show -radialCube (cExpect s w (fun a => z a^3))-(K:ℂ) =
      -(radialCube (cExpect s w (fun a => z a^3))-(-(K:ℂ))) by ring,norm_neg]
    exact h3
  exact phase_scalar_gap s w z hw hmass (fun a _ => centeredPhase_norm _ _ (f a))
    H K hH hK h1 h3'

end
end Erdos156MomentDeficit
