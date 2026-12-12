import Simultaneous.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Lemmas

/-!
Inclusion-exclusion for the three permutations.
No distributivity, associativity or cancellation assumption is needed.
-/

namespace Simultaneous
open Function Finset
open scoped Classical

/-- Delete values from each of the three output columns independently. -/
noncomputable def signedCount (R : Type*) [Fintype R] [Add R] [Mul R] : ℤ :=
  ∑ A : Finset R, ∑ B : Finset R, ∑ C : Finset R,
    (-1 : ℤ) ^ (A.card + B.card + C.card) *
      ∏ x : R, ((univ.filter fun y : R => y ∉ A ∧ x + y ∉ B ∧ x * y ∉ C).card : ℤ)

private noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0

private lemma bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p <;> simp [bit, hp]

private lemma bit_prod {ι : Type*} (s : Finset ι) (P : ι → Prop) :
    (∏ i ∈ s, bit (P i)) = bit (∀ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => simp [bit]
  | @insert i s hi ih => rw [prod_insert hi, ih, Finset.forall_mem_insert, bit_and]

private lemma bit_sum {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∑ i : ι, bit (P i)) = ((univ.filter P).card : ℤ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [bit, h]

variable {R : Type*} [Fintype R]

/-- A permutation has no missing values. Each missing value contributes a factor zero. -/
private lemma signed_column (g : R → R) :
    bit (Bijective g) =
      ∑ A : Finset R, (-1 : ℤ) ^ A.card * bit (∀ x, g x ∉ A) := by
  let negMiss := fun a : R => -bit (∀ x, g x ≠ a)
  have test (a : R) : negMiss a + 1 = bit (∃ x, g x = a) := by
    by_cases h : ∃ x, g x = a
    · have hn : ¬∀ x, g x ≠ a := by simpa using h
      simp [negMiss, bit, hn, h]
    · have hn : ∀ x, g x ≠ a := by simpa using h
      simp [negMiss, bit, hn, h]
  calc
    bit (Bijective g) = ∏ a : R, (negMiss a + 1) := by
      simp only [test, bit_prod, mem_univ, forall_true_left, ← Finite.surjective_iff_bijective]
      rfl
    _ = _ := by
      rw [Fintype.prod_add negMiss (fun _ => (1 : ℤ))]
      refine sum_congr rfl fun A _ => ?_
      simp only [negMiss, prod_const_one, mul_one, prod_neg, bit_prod]
      congr 2
      exact propext ⟨fun h x hx => h (g x) hx x rfl,
        fun h a ha x hx => h x (hx.symm ▸ ha)⟩

variable [Add R] [Mul R]

/-- For fixed deletions, choices are independent across input rows. -/
private lemma rows (A B C : Finset R) :
    (∏ x : R, ((univ.filter fun y : R => y ∉ A ∧ x + y ∉ B ∧ x * y ∉ C).card : ℤ)) =
    ∑ f : R → R, bit (∀ x, f x ∉ A) * bit (∀ x, x + f x ∉ B) *
      bit (∀ x, x * f x ∉ C) := by
  let w := fun x y : R => bit (y ∉ A ∧ x + y ∉ B ∧ x * y ∉ C)
  calc
    _ = ∏ x : R, ∑ y : R, w x y := by
      refine prod_congr rfl fun x _ => ?_
      exact (bit_sum (fun y : R => y ∉ A ∧ x + y ∉ B ∧ x * y ∉ C)).symm
    _ = _ := by
      rw [Fintype.prod_sum w]
      refine sum_congr rfl fun f _ => ?_
      simp only [w, bit_and, prod_mul_distrib, bit_prod, mem_univ, forall_true_left, mul_assoc]

/-- Exact count for the original two operations, including on noncommutative rings. -/
theorem count_formula (R : Type*) [Fintype R] [Add R] [Mul R] :
    (Fintype.card {f : R → R // Bijective f ∧ Bijective (fun x => x + f x) ∧
      Bijective (fun x => x * f x)} : ℤ) = signedCount R := by
  rw [Fintype.card_subtype, ← bit_sum]
  simp only [bit_and, signed_column, sum_mul]
  simp only [mul_sum]
  unfold signedCount
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  rw [rows, mul_sum, pow_add, pow_add]
  refine sum_congr rfl fun f _ => ?_
  ac_rfl

/-- A decision criterion using only the two operation tables. -/
theorem hasBoth_iff_signedCount_ne_zero (R : Type*) [Fintype R] [Add R] [Mul R] :
    HasBoth R ↔ signedCount R ≠ 0 := by
  rw [← count_formula, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
  exact ⟨fun ⟨f, h⟩ => ⟨⟨f, h⟩⟩, fun ⟨⟨f, h⟩⟩ => ⟨f, h⟩⟩

end Simultaneous
