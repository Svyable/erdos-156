module

public import FourierGap

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators ComplexConjugate
open Complex

noncomputable section

variable {α : Type*}

/-- The complex signed-iid convolution map, retaining phase as well as modulus. -/
def radialCube (z : ℂ) : ℂ := (Complex.normSq z : ℂ) * z

theorem radialCube_neg (z : ℂ) : radialCube (-z) = - radialCube z := by
  simp [radialCube,Complex.normSq_neg,mul_neg]

theorem radialCube_factor (z : ℂ) : z^2 * conj z = radialCube z := by
  calc
    _ = z * (z * conj z) := by ring
    _ = _ := by rw [Complex.mul_conj]; unfold radialCube; ring

/-- Nonnegative polynomial certificate for the maximum of q(A-q²).
Unlike a floating cube-root calculation, this identity applies at all q. -/
theorem cubic_disk_polynomial (A q : ℝ) (_hq : 0 ≤ q) (hA : q^2 ≤ A) :
    27 * (q*(A-q^2))^2 ≤ 4*A^3 := by
  have h : 0 ≤ (A-3*q^2)^2*(4*A-3*q^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith only [hA,sq_nonneg q])
  nlinarith only [h]

/-- A disk around a positive real target forces a positive real part
of its radial cube root; no phase branch or root choice is assumed. -/
theorem radial_disk_inequality (z : ℂ) (H e : ℝ) (he : 0≤e) (hH : e<H)
    (hd : ‖radialCube z-(H:ℂ)‖ ≤ e) :
    0 ≤ z.re ∧ 27*(H^2-e^2)^2 ≤ 32*H^3*z.re^3 := by
  let q := Complex.normSq z
  let A := 2*H*z.re
  have hq : 0≤q := Complex.normSq_nonneg _
  have hH0 : 0<H := lt_of_le_of_lt he hH
  have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Complex.sq_norm] at hd2
  have hEq : Complex.normSq (radialCube z-(H:ℂ)) =
      q^3+H^2-2*H*q*z.re := by
    unfold radialCube
    change Complex.normSq ((q:ℂ)*z-(H:ℂ)) = _
    rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_ofReal,
      Complex.normSq_ofReal,Complex.conj_ofReal]
    change q*q*q+H*H-2*((q:ℂ)*z*(H:ℂ)).re = _
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    ring
  rw [hEq] at hd2
  have hX : H^2-e^2 ≤ q*(A-q^2) := by
    dsimp [A]
    nlinarith only [hd2]
  have hpos : 0<H^2-e^2 := by
    have hh := mul_pos (sub_pos.mpr hH) (by linarith : 0<H+e)
    nlinarith only [hh]
  have hp : 0<q*(A-q^2) := lt_of_lt_of_le hpos hX
  have hA : q^2≤A := by
    by_contra! hbad
    have hnon := mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr hbad.le)
    linarith only [hp,hnon]
  have hz : 0≤z.re := by
    by_contra! hbad
    have hneg := mul_neg_of_pos_of_neg (by positivity : 0<2*H) hbad
    have hA0 : 0≤A := le_trans (sq_nonneg q) hA
    exact (not_lt_of_ge hA0) hneg
  have hpoly := cubic_disk_polynomial A q hq hA
  have hs := pow_le_pow_left₀ hpos.le hX 2
  refine ⟨hz,?_⟩
  dsimp [A] at hpoly
  nlinarith only [hpoly,hs]

/-- The disk certificate can use a rational LOWER bound on the target
harmonic. No upper bound on the grid's first or third amplitude is needed. -/
theorem radial_real_lower (z : ℂ) (H h e r : ℝ) (he : 0≤e)
    (hh : e<h) (hH : h≤H) (hd : ‖radialCube z-(H:ℂ)‖ ≤ e)
    (hm : 32*r^3 < 27*h*(1-(e/h)^2)^2) : r<z.re := by
  have hh0 : 0<h := lt_of_le_of_lt he hh
  have hH0 : 0<H := lt_of_lt_of_le hh0 hH
  have hEH : e<H := lt_of_lt_of_le hh hH
  obtain ⟨hz,hineq⟩ := radial_disk_inequality z H e he hEH hd
  have hrat : e/H ≤ e/h := div_le_div_of_nonneg_left he hh0 hH
  have hp : 0≤e/H := div_nonneg he hH0.le
  have hs := pow_le_pow_left₀ hp hrat 2
  have heh : e/h ≤ 1 := (div_le_iff₀ hh0).mpr (by linarith)
  have heh2 := pow_le_pow_left₀ (div_nonneg he hh0.le) heh 2
  have h0 : 0≤1-(e/h)^2 := by linarith
  have hle : 1-(e/h)^2 ≤ 1-(e/H)^2 := by linarith
  have hmon : h*(1-(e/h)^2)^2 ≤ H*(1-(e/H)^2)^2 :=
    mul_le_mul hH (pow_le_pow_left₀ h0 hle 2) (sq_nonneg _) hH0.le
  have hscaled : 27*(H*(1-(e/H)^2)^2) ≤ 32*z.re^3 := by
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad (pow_pos hH0 3)
    have heq : (27*(H*(1-(e/H)^2)^2))*H^3 = 27*(H^2-e^2)^2 := by
      field_simp
    rw [heq] at hbad'
    nlinarith only [hbad',hineq]
  have hbound : 32*r^3 < 32*z.re^3 := by linarith only [hm,hmon,hscaled]
  by_contra! hbad
  have hpow := pow_le_pow_left₀ hz hbad 3
  linarith only [hbound,hpow]

/-- Real projection of a unit-circle cube is the Chebyshev cubic. -/
theorem unit_re_cube (z : ℂ) (hz : ‖z‖=1) :
    (z^3).re = 4*z.re^3-3*z.re := by
  have h := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at h
  have he : z.re^2+z.im^2=1 := by nlinarith only [h]
  calc
    _ = z.re^3-3*z.re*z.im^2 := by
      simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
      ring
    _ = _ := by
      have hh := congrArg (fun x : ℝ => 3*z.re*x) he
      nlinarith only [hh]

theorem real_cExpect (s : Finset α) (w : α → ℚ) (z : α → ℂ) :
    (cExpect s w z).re = ∑ a ∈ s, (w a : ℝ)*(z a).re := by
  unfold cExpect
  change Complex.reCLM (∑ a ∈ s, (w a : ℂ)*z a) = _
  rw [map_sum]
  simp only [Complex.reCLM_apply,Complex.mul_re,Complex.ratCast_re,
    Complex.ratCast_im,zero_mul,sub_zero]

/-- A tangent polynomial nonnegative on the WHOLE unit circle gives
a real first/third harmonic inequality. No symmetry of the input law. -/
theorem third_harmonic_tangent (s : Finset α) (w : α → ℚ) (z : α → ℂ)
    (hw : ∀ a ∈ s,0≤w a) (hm : ∑ a ∈ s,w a=1)
    (hz : ∀ a ∈ s,‖z a‖=1) (r : ℝ) (hr : 1/2≤r)
    (hfirst : r≤(cExpect s w z).re) :
    4*r^3-3*r ≤ (cExpect s w (fun a => z a^3)).re := by
  have hmassR : ∑ a ∈ s,(w a : ℝ)=1 := by exact_mod_cast hm
  have hslope : 0≤12*r^2-3 := by
    have h := mul_nonneg (show 0≤r-1/2 by linarith) (show 0≤r+1/2 by linarith)
    nlinarith only [h]
  have hp : ∀ a ∈ s, (12*r^2-3)*(z a).re-8*r^3 ≤ (z a^3).re := by
    intro a ha
    have hreal := Complex.abs_re_le_norm (z a)
    rw [hz a ha] at hreal
    have hlow := (abs_le.mp hreal).1
    have hpoly : 0≤((z a).re-r)^2*(4*(z a).re+8*r) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hlow,hr])
    rw [unit_re_cube _ (hz a ha)]
    nlinarith only [hpoly]
  have hsum := Finset.sum_le_sum (s:=s) (fun a ha =>
    mul_le_mul_of_nonneg_left (hp a ha) (show 0≤(w a : ℝ) by exact_mod_cast hw a ha))
  have he : (∑ a ∈ s,(w a : ℝ)*((12*r^2-3)*(z a).re-8*r^3)) =
      (12*r^2-3)*(cExpect s w z).re-8*r^3 := by
    rw [real_cExpect]
    calc
      _ = ∑ a ∈ s, ((12*r^2-3)*((w a : ℝ)*(z a).re)-(w a : ℝ)*(8*r^3)) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hmassR,one_mul]
  rw [he,← real_cExpect] at hsum
  have hs := mul_le_mul_of_nonneg_left hfirst hslope
  nlinarith only [hsum,hs]

/-- Exact rational terminal certificate at TV 1/15. The two radii
are bounded from below by 2/pi and 2/(3pi), respectively. -/
theorem phase_scalar_gap (s : Finset α) (w : α → ℚ) (z : α → ℂ)
    (hw : ∀ a ∈ s,0≤w a) (hm : ∑ a ∈ s,w a=1)
    (hz : ∀ a ∈ s,‖z a‖=1) (H K : ℝ)
    (hH : (6366/10000:ℝ) ≤ H) (hK : (2122/10000:ℝ) ≤ K)
    (h1 : ‖radialCube (cExpect s w z)-(H:ℂ)‖ ≤ 2/15)
    (h3 : ‖radialCube (-(cExpect s w (fun a => z a^3)))-(K:ℂ)‖ ≤ 2/15) :
    False := by
  have hfirst := radial_real_lower (cExpect s w z) H (6366/10000) (2/15)
    (78892/100000) (by norm_num) (by norm_num) hH h1 (by norm_num)
  have hthird := radial_real_lower (-(cExpect s w (fun a => z a^3))) K
    (2122/10000) (2/15) (40325/100000)
    (by norm_num) (by norm_num) hK h3 (by norm_num)
  have htan := third_harmonic_tangent s w z hw hm hz (78892/100000)
    (by norm_num) hfirst.le
  rw [Complex.neg_re] at hthird
  norm_num at htan hthird
  linarith only [htan,hthird]

end
end Erdos156MomentDeficit
