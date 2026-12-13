module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Maximal strong Sidon sets force double signed-triple coverage

The Sidon predicate below includes repeated summands: equality of two pair sums
must be equality of the unordered pairs. No density or probability hypothesis
is used. The exceptions deliberately include rounded midpoints; this harmless
enlargement makes their finite cardinal bound independent of parity.

The predicate agrees, after reordering its four arguments, with Formal
Conjectures' `IsSidon` in `FormalConjecturesForMathlib/Combinatorics/Basic.lean`
at commit 2f313cb05af25fe66b01b2e665291b4dd89dd345. This is an independent
finite-integer implementation. The explicit cast bridge to FC's natural-number
maximality predicate is not proved in this file.
-/

namespace Erdos156MomentDeficit

open Finset

/-- Strong Sidon, including diagonal sums `a + a`. -/
def StrongSidon (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Inclusion-maximal strong Sidon in the integer interval `[1,N]`. -/
def MaximalStrongSidon (N : ℤ) (A : Finset ℤ) : Prop :=
  StrongSidon A ∧ A ⊆ Finset.Icc 1 N ∧
    ∀ x ∈ Finset.Icc 1 N, x ∉ A → ¬ StrongSidon (insert x A)

/-- Every insertion obstruction is a signed triple or an integral midpoint. -/
theorem insertionCollision {A : Finset ℤ} {x : ℤ}
    (hA : StrongSidon A)
    (hbad : ¬ StrongSidon (insert x A)) :
    (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x + a = b + c) ∨
      (∃ b ∈ A, ∃ c ∈ A, 2 * x = b + c) := by
  classical
  apply Classical.byContradiction
  intro h
  have htriple : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, x + a ≠ b + c := by
    intro a ha b hb c hc heq
    exact h (Or.inl ⟨a, ha, b, hb, c, hc, heq⟩)
  have hmid : ∀ b ∈ A, ∀ c ∈ A, 2 * x ≠ b + c := by
    intro b hb c hc heq
    exact h (Or.inr ⟨b, hb, c, hc, heq⟩)
  apply hbad
  intro a ha b hb c hc d hd habcd
  simp only [Finset.mem_insert] at ha hb hc hd
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
    rcases hc with rfl | hc <;> rcases hd with rfl | hd
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inl ⟨by omega, by omega⟩
    | exact Or.inr ⟨by omega, by omega⟩
    | exact False.elim (hmid _ hc _ hd (by omega))
    | exact False.elim (hmid _ ha _ hb (by omega))
    | exact False.elim (htriple _ hb _ hc _ hd habcd)
    | exact False.elim (htriple _ ha _ hc _ hd (by omega))
    | exact False.elim (htriple _ hd _ ha _ hb (by omega))
    | exact False.elim (htriple _ hc _ ha _ hb (by omega))
    | exact hA _ ha _ hb _ hc _ hd habcd

/-- Points represented by a diagonal triple `a + a - b`. -/
def diagonalExceptions (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image fun p => 2 * p.1 - p.2

/-- Rounded midpoints, including every genuine integral midpoint. -/
def midpointExceptions (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image fun p => (p.1 + p.2) / 2

/-- At most `2 * |A|²` positions can fail the double-coverage argument. -/
def coverageExceptions (A : Finset ℤ) : Finset ℤ :=
  diagonalExceptions A ∪ midpointExceptions A

theorem subset_diagonalExceptions (A : Finset ℤ) :
    A ⊆ diagonalExceptions A := by
  intro a ha
  apply Finset.mem_image.mpr
  exact ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, by dsimp; omega⟩

theorem card_coverageExceptions_le (A : Finset ℤ) :
    (coverageExceptions A).card ≤ 2 * A.card ^ 2 := by
  have hdiag : (diagonalExceptions A).card ≤ A.card * A.card := by
    calc
      _ ≤ (A ×ˢ A).card := Finset.card_image_le
      _ = _ := Finset.card_product _ _
  have hmid : (midpointExceptions A).card ≤ A.card * A.card := by
    calc
      _ ≤ (A ×ˢ A).card := Finset.card_image_le
      _ = _ := Finset.card_product _ _
  calc
    (coverageExceptions A).card ≤ (diagonalExceptions A).card +
        (midpointExceptions A).card :=
      Finset.card_union_le _ _
    _ ≤ A.card * A.card + A.card * A.card := Nat.add_le_add hdiag hmid
    _ = 2 * A.card ^ 2 := by simp [two_mul, pow_two]

/-- Outside the explicit exceptions, maximality forces a triple with distinct
positive summands. -/
theorem distinctTriple_of_maximal {N x : ℤ} {A : Finset ℤ}
    (hA : MaximalStrongSidon N A) (hxN : x ∈ Finset.Icc 1 N)
    (hxE : x ∉ coverageExceptions A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ x + a = b + c := by
  have hx : x ∉ A := by
    intro hx
    apply hxE
    exact Finset.mem_union_left _ (subset_diagonalExceptions A hx)
  rcases insertionCollision hA.1 (hA.2.2 x hxN hx) with htriple | hmid
  · obtain ⟨a, ha, b, hb, c, hc, heq⟩ := htriple
    refine ⟨a, ha, b, hb, c, hc, ?_, heq⟩
    intro hbc
    apply hxE
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, by dsimp; omega⟩
  · obtain ⟨b, hb, c, hc, heq⟩ := hmid
    exfalso
    apply hxE
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨(b, c), Finset.mem_product.mpr ⟨hb, hc⟩, by dsimp; omega⟩

/-- Ordered triples `(b,c,a)` representing `x = b + c - a`. -/
def representationTriples (A : Finset ℤ) (x : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (A ×ˢ (A ×ˢ A)).filter fun t => t.1 + t.2.1 - t.2.2 = x

theorem mem_representationTriples {A : Finset ℤ} {x a b c : ℤ} :
    (b, c, a) ∈ representationTriples A x ↔
      b ∈ A ∧ c ∈ A ∧ a ∈ A ∧ b + c - a = x := by
  simp only [representationTriples, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Every nonexceptional interval point receives two genuinely distinct ordered
triples. This is the combinatorial multiplicity used by the probability bridge. -/
theorem two_le_card_representationTriples {N x : ℤ} {A : Finset ℤ}
    (hA : MaximalStrongSidon N A) (hxN : x ∈ Finset.Icc 1 N)
    (hxE : x ∉ coverageExceptions A) :
    2 ≤ (representationTriples A x).card := by
  obtain ⟨a, ha, b, hb, c, hc, hbc, heq⟩ := distinctTriple_of_maximal hA hxN hxE
  have h1 : (b, c, a) ∈ representationTriples A x :=
    mem_representationTriples.mpr ⟨hb, hc, ha, by omega⟩
  have h2 : (c, b, a) ∈ representationTriples A x :=
    mem_representationTriples.mpr ⟨hc, hb, ha, by omega⟩
  have hne : (b, c, a) ≠ (c, b, a) := by
    intro heq
    exact hbc (congrArg Prod.fst heq)
  exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, hne⟩


instance decidableStrongSidon (A : Finset ℤ) : Decidable (StrongSidon A) := by
  unfold StrongSidon
  infer_instance

instance decidableMaximalStrongSidon (N : ℤ) (A : Finset ℤ) :
    Decidable (MaximalStrongSidon N A) := by
  unfold MaximalStrongSidon
  infer_instance

theorem singletonStrongSidon (a : ℤ) : StrongSidon {a} := by
  simp [StrongSidon]

theorem maximalStrongSidon_nonempty {N : ℤ} {A : Finset ℤ}
    (hN : 1 ≤ N) (hA : MaximalStrongSidon N A) : A.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hE
  subst A
  have hbad := hA.2.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) (by simp)
  exact hbad (by simpa using singletonStrongSidon 1)

/-- No truncated subtraction: every test set is good apart from at most 2m² points. -/
theorem card_sdiff_coverage (S A : Finset ℤ) :
    S.card ≤ (S \ coverageExceptions A).card + 2 * A.card ^ 2 := by
  have hsub : S ⊆ (S \ coverageExceptions A) ∪ coverageExceptions A := by
    intro x hx
    by_cases hE : x ∈ coverageExceptions A
    · exact Finset.mem_union_right _ hE
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hE⟩)
  calc
    S.card ≤ ((S \ coverageExceptions A) ∪ coverageExceptions A).card :=
      Finset.card_le_card hsub
    _ ≤ (S \ coverageExceptions A).card + (coverageExceptions A).card :=
      Finset.card_union_le _ _
    _ ≤ (S \ coverageExceptions A).card + 2 * A.card ^ 2 :=
      Nat.add_le_add_left (card_coverageExceptions_le A) _

theorem midpointCoverageControl :
    MaximalStrongSidon 3 {1, 3} ∧
    2 ∉ diagonalExceptions {1, 3} ∧
    2 ∈ midpointExceptions {1, 3} ∧
    (representationTriples {1, 3} 2).card = 0 := by
  decide

theorem diagonalCoverageControl :
    MaximalStrongSidon 3 {1, 2} ∧
    3 ∈ diagonalExceptions {1, 2} ∧
    3 ∉ midpointExceptions {1, 2} ∧
    (representationTriples {1, 2} 3).card = 1 := by
  decide

theorem doubleCoverageControl :
    MaximalStrongSidon 5 {1, 2, 4} ∧
    5 ∉ coverageExceptions {1, 2, 4} ∧
    (representationTriples {1, 2, 4} 5).card = 2 := by
  decide

end Erdos156MomentDeficit
