module
public import MomentPolynomial
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact finite uniform-grid moments

The reference law is uniform on `i = 0,...,N-1`, with value `(i+1)/N`.
All statements are finite rational identities. The four power sums are proved
by induction, rather than supplied as analytic or asymptotic hypotheses.
This is the known algebra adapter for the signed-sum separation certificate.
-/

namespace Erdos156MomentDeficit

open scoped BigOperators

/-- Unnormalized power sums for the integers `1,...,N`. -/
def gridPowerSum (N k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, ((i : ℚ) + 1) ^ k

theorem gridPowerSum_succ (N k : ℕ) :
    gridPowerSum (N + 1) k = gridPowerSum N k + ((N : ℚ) + 1) ^ k := by
  simp only [gridPowerSum, Finset.sum_range_succ]

theorem grid_power_sum_one (N : ℕ) :
    gridPowerSum N 1 = (N : ℚ) * (N + 1) / 2 := by
  induction N with
  | zero => norm_num [gridPowerSum]
  | succ N ih =>
      rw [gridPowerSum_succ, ih]
      simp only [Nat.cast_succ]
      ring

theorem grid_power_sum_two (N : ℕ) :
    gridPowerSum N 2 = (N : ℚ) * (N + 1) * (2 * N + 1) / 6 := by
  induction N with
  | zero => norm_num [gridPowerSum]
  | succ N ih =>
      rw [gridPowerSum_succ, ih]
      simp only [Nat.cast_succ]
      ring

theorem grid_power_sum_three (N : ℕ) :
    gridPowerSum N 3 = (N : ℚ) ^ 2 * (N + 1) ^ 2 / 4 := by
  induction N with
  | zero => norm_num [gridPowerSum]
  | succ N ih =>
      rw [gridPowerSum_succ, ih]
      simp only [Nat.cast_succ]
      ring

theorem grid_power_sum_four (N : ℕ) :
    gridPowerSum N 4 =
      (N : ℚ) * (N + 1) * (2 * N + 1) * (3 * N ^ 2 + 3 * N - 1) / 30 := by
  induction N with
  | zero => norm_num [gridPowerSum]
  | succ N ih =>
      rw [gridPowerSum_succ, ih]
      simp only [Nat.cast_succ]
      ring

def gridWeight (N : ℕ) (_ : ℕ) : ℚ := 1 / (N : ℚ)

def gridPoint (N i : ℕ) : ℚ := ((i : ℚ) + 1) / (N : ℚ)

def gridMean (N : ℕ) : ℚ := ((N : ℚ) + 1) / (2 * (N : ℚ))

theorem grid_weight_nonneg (N i : ℕ) : 0 ≤ gridWeight N i := by
  exact div_nonneg (by norm_num) (Nat.cast_nonneg N)

theorem grid_mass (N : ℕ) (hN : 0 < N) :
    ∑ i ∈ Finset.range N, gridWeight N i = 1 := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [gridWeight, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn]

theorem gridPoint_bounds (N : ℕ) (hN : 0 < N) (i : ℕ)
    (hi : i ∈ Finset.range N) :
    0 ≤ gridPoint N i ∧ gridPoint N i ≤ 1 := by
  have hnpos : (0 : ℚ) < N := by exact_mod_cast hN
  have hisucc : i + 1 ≤ N := Finset.mem_range.mp hi
  have hiq : (i : ℚ) + 1 ≤ N := by exact_mod_cast hisucc
  constructor
  · exact div_nonneg (by have hh := (Nat.cast_nonneg i : (0 : ℚ) ≤ i); linarith)
      hnpos.le
  · apply (div_le_iff₀ hnpos).mpr
    simpa using hiq

/-- Scaling is exact even at N=0; normalization is asserted separately. -/
theorem grid_raw_moment (N k : ℕ) :
    expect (Finset.range N) (gridWeight N) (fun i ↦ (gridPoint N i) ^ k) =
      gridPowerSum N k / (N : ℚ) ^ (k + 1) := by
  have hterm (i : ℕ) :
      gridWeight N i * (gridPoint N i) ^ k =
        ((i : ℚ) + 1) ^ k / (N : ℚ) ^ (k + 1) := by
    simp only [gridWeight, gridPoint, div_pow, div_mul_div_comm, one_mul]
    rw [pow_succ, mul_comm (N : ℚ) ((N : ℚ) ^ k)]
  unfold expect
  simp_rw [hterm]
  simp only [gridPowerSum, div_eq_mul_inv, Finset.sum_mul]

theorem grid_mean (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N) (gridPoint N) = gridMean N := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  calc
    expect (Finset.range N) (gridWeight N) (gridPoint N) =
        expect (Finset.range N) (gridWeight N) (fun i ↦ gridPoint N i ^ 1) := by
      simp only [pow_one]
    _ = gridPowerSum N 1 / (N : ℚ) ^ 2 := grid_raw_moment N 1
    _ = gridMean N := by
      rw [grid_power_sum_one]
      unfold gridMean
      field_simp [hn]

theorem grid_raw_second (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N) (fun i ↦ gridPoint N i ^ 2) =
      ((N : ℚ) + 1) * (2 * N + 1) / (6 * N ^ 2) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [grid_raw_moment N 2, grid_power_sum_two]
  field_simp [hn]

theorem grid_raw_third (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N) (fun i ↦ gridPoint N i ^ 3) =
      ((N : ℚ) + 1) ^ 2 / (4 * N ^ 2) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [grid_raw_moment N 3, grid_power_sum_three]
  field_simp [hn]

theorem grid_raw_fourth (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N) (fun i ↦ gridPoint N i ^ 4) =
      ((N : ℚ) + 1) * (2 * N + 1) * (3 * N ^ 2 + 3 * N - 1) /
        (30 * N ^ 4) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [grid_raw_moment N 4, grid_power_sum_four]
  field_simp [hn]
  ring

theorem grid_centered_second (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N)
      (fun i ↦ (gridPoint N i -
        expect (Finset.range N) (gridWeight N) (gridPoint N)) ^ 2) =
      ((N : ℚ) ^ 2 - 1) / (12 * N ^ 2) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [grid_mean N hN]
  have he : (fun i ↦ (gridPoint N i - gridMean N) ^ 2) =
      (fun i ↦ gridPoint N i ^ 2 - (2 * gridMean N) * gridPoint N i +
        gridMean N ^ 2) := by
    funext i
    ring
  rw [he]
  simp only [expect_add, expect_sub, expect_const_mul,
    expect_const (Finset.range N) (gridWeight N) (grid_mass N hN)]
  rw [grid_raw_second N hN, grid_mean N hN]
  unfold gridMean
  field_simp [hn]
  ring

theorem grid_centered_third (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N)
      (fun i ↦ (gridPoint N i -
        expect (Finset.range N) (gridWeight N) (gridPoint N)) ^ 3) = 0 := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [grid_mean N hN]
  have he : (fun i ↦ (gridPoint N i - gridMean N) ^ 3) =
      (fun i ↦ gridPoint N i ^ 3 - (3 * gridMean N) * gridPoint N i ^ 2 +
        (3 * gridMean N ^ 2) * gridPoint N i - gridMean N ^ 3) := by
    funext i
    ring
  rw [he]
  simp only [expect_add, expect_sub, expect_const_mul,
    expect_const (Finset.range N) (gridWeight N) (grid_mass N hN)]
  rw [grid_raw_third N hN, grid_raw_second N hN, grid_mean N hN]
  unfold gridMean
  field_simp [hn]
  ring

theorem grid_centered_fourth (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N)
      (fun i ↦ (gridPoint N i -
        expect (Finset.range N) (gridWeight N) (gridPoint N)) ^ 4) =
      ((N : ℚ) ^ 2 - 1) * (3 * N ^ 2 - 7) / (240 * N ^ 4) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [grid_mean N hN]
  have he : (fun i ↦ (gridPoint N i - gridMean N) ^ 4) =
      (fun i ↦ gridPoint N i ^ 4 - (4 * gridMean N) * gridPoint N i ^ 3 +
        (6 * gridMean N ^ 2) * gridPoint N i ^ 2 -
        (4 * gridMean N ^ 3) * gridPoint N i + gridMean N ^ 4) := by
    funext i
    ring
  rw [he]
  simp only [expect_add, expect_sub, expect_const_mul,
    expect_const (Finset.range N) (gridWeight N) (grid_mass N hN)]
  rw [grid_raw_fourth N hN, grid_raw_third N hN,
    grid_raw_second N hN, grid_mean N hN]
  unfold gridMean
  field_simp [hn]
  ring

theorem grid_variance_le (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N)
      (fun i ↦ (gridPoint N i -
        expect (Finset.range N) (gridWeight N) (gridPoint N)) ^ 2) ≤ 1 / 12 := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hden : (0 : ℚ) < 12 * (N : ℚ) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hn)
  rw [grid_centered_second N hN, div_le_iff₀ hden]
  nlinarith

theorem grid_quartic_exact (N : ℕ) (hN : 0 < N) :
    expect (Finset.range N) (gridWeight N)
      (fun i ↦ quarticWitness (gridPoint N i -
        expect (Finset.range N) (gridWeight N) (gridPoint N))) =
      -(1 / 270) - 1 / (108 * (N : ℚ) ^ 2) + 7 / (240 * N ^ 4) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [expect_quartic (Finset.range N) (gridWeight N) _
      (grid_mass N hN), grid_centered_fourth N hN, grid_centered_second N hN]
  field_simp [hn]
  ring

theorem grid_quartic_le (N : ℕ) (hN : 2 ≤ N) :
    expect (Finset.range N) (gridWeight N)
      (fun i ↦ quarticWitness (gridPoint N i -
        expect (Finset.range N) (gridWeight N) (gridPoint N))) ≤ -(1 / 270) := by
  have hpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) hN
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  have hNq : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have hn2 : (4 : ℚ) ≤ (N : ℚ) ^ 2 := by nlinarith
  have hprod : 0 ≤ (N : ℚ) ^ 2 * ((N : ℚ) ^ 2 - 4) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hn2)
  have hden2 : (0 : ℚ) < 108 * (N : ℚ) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hn)
  have hden4 : (0 : ℚ) < 240 * (N : ℚ) ^ 4 :=
    mul_pos (by norm_num) (pow_pos (by linarith : (0 : ℚ) < N) 4)
  have hfrac : (7 : ℚ) / (240 * (N : ℚ) ^ 4) ≤
      1 / (108 * (N : ℚ) ^ 2) := by
    apply (div_le_div_iff₀ hden4 hden2).mpr
    nlinarith [sq_nonneg (N : ℚ)]
  rw [grid_quartic_exact N hpos]
  linarith

theorem grid_mean_bounds (N : ℕ) (hN : 100 ≤ N) :
    (1 / 2 : ℚ) ≤ expect (Finset.range N) (gridWeight N) (gridPoint N) ∧
      expect (Finset.range N) (gridWeight N) (gridPoint N) ≤ 101 / 200 := by
  have hpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 100) hN
  have hnpos : (0 : ℚ) < N := by exact_mod_cast hpos
  have hNq : (100 : ℚ) ≤ N := by exact_mod_cast hN
  have hden : (0 : ℚ) < 2 * (N : ℚ) := mul_pos (by norm_num) hnpos
  rw [grid_mean N hpos]
  unfold gridMean
  constructor
  · apply (le_div_iff₀ hden).mpr
    linarith
  · apply (div_le_iff₀ hden).mpr
    linarith

/-- The N≥2 hypothesis on the negative quartic expectation is essential. -/
theorem grid_singleton_quartic :
    expect (Finset.range 1) (gridWeight 1)
      (fun i ↦ quarticWitness (gridPoint 1 i -
        expect (Finset.range 1) (gridWeight 1) (gridPoint 1))) = 7 / 432 := by
  rw [grid_quartic_exact 1 (by decide)]
  norm_num


theorem gridPoint_injective (N : ℕ) (hN : 0 < N) :
    Function.Injective (gridPoint N) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  intro i j hij
  unfold gridPoint at hij
  have hcast : (i : ℚ) = j := add_right_cancel ((div_left_inj₀ hn).mp hij)
  exact_mod_cast hcast

end Erdos156MomentDeficit
