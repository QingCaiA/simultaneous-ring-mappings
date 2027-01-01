import Return
import Mathlib.Data.Finset.Max

/-! A deficient family has a small subfamily whose union is hit often by every row.
    Applied directly to the menus of the completed endpoint matching. -/
namespace Packed
open Finset Function Joint Reserve OddPart
set_option maxHeartbeats 1600000
variable {I D : Type*} [DecidableEq I] [DecidableEq D]
variable {v : I → Finset D} {k a b : ℕ}

theorem compress (A : Finset I) (h : ∀ i ∈ A, 2*k ≤ (v i).card) :
    ∃ B ⊆ A, k * B.card ≤ (A.biUnion v).card ∧
      ∀ i ∈ A, k ≤ (v i ∩ B.biUnion v).card := by
  let choices := A.powerset.filter (fun B => k * B.card ≤ (B.biUnion v).card)
  have ne : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image choices Finset.card ne
  obtain ⟨sub,cost⟩ := mem_filter.mp hB
  have bs := mem_powerset.mp sub
  have inc : B.biUnion v ⊆ A.biUnion v := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,bs hi,hx⟩
  refine ⟨B,bs,cost.trans (card_le_card inc),?_⟩
  intro i hi
  have low := h i hi
  by_cases hb : i ∈ B
  · have le : v i ⊆ B.biUnion v := fun _ hx => mem_biUnion.mpr ⟨i,hb,hx⟩
    rw [inter_eq_left.mpr le]
    omega
  by_contra! small
  have adm : insert i B ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hi bs),?_⟩
    rw [card_insert_of_not_mem hb, Nat.mul_add, Nat.mul_one, biUnion_insert]
    have eqn := card_union_add_card_inter (v i) (B.biUnion v)
    omega
  have bad := hmax _ adm
  rw [card_insert_of_not_mem hb] at bad
  omega

variable [Fintype I] [Fintype D]
structure Evidence (v : I → Finset D) (k a b : ℕ) : Prop where
  size : Fintype.card I = Fintype.card D
  low : ∀ i, 2*k ≤ (v i).card
  few : ∀ t, 2*k ≤ t → t ≤ a → ∀ B : Finset I, k * B.card < t →
    (univ.filter (fun i => k ≤ (v i ∩ B.biUnion v).card)).card < t
  right : ∀ W : Finset D, W.card ≤ b → W.card ≤ (touch v W).card
  misses : ∀ W : Finset D, W.card = b → ((touch v W)ᶜ).card ≤ a

theorem expand (e : Evidence v k a b) : Expansion v a b := by
  refine ⟨e.size,?_,e.right,?_⟩
  · intro A ha
    by_contra! bad
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt bad)
    have sub : v i ⊆ A.biUnion v := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
    have low := (e.low i).trans (card_le_card sub)
    obtain ⟨B,_,cost,rich⟩ := compress (v := v) A (fun j _ => e.low j)
    have ct := e.few A.card (by omega) ha B (cost.trans_lt bad)
    exact (not_le.mpr ct) (card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ j,rich j hj⟩))
  · intro A W ha hw
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq hw.le
    by_contra! bad
    have sub : A ⊆ (touch v U)ᶜ := by
      intro i hi
      apply mem_compl.mpr
      intro hit
      obtain ⟨x,hx⟩ := (mem_filter.mp hit).2
      exact bad i hi x (hu (mem_inter.mp hx).2) (mem_inter.mp hx).1
    exact (not_le.mpr ha) ((card_le_card sub).trans (e.misses U he))

variable {K : Type*} [Field K] [Fintype K] {X : I × Bool → M K}
  {E : M K → M K → Prop} {label : D → M K} {u : ℕ}

theorem extend (d : Outer (roots K u) X E v label)
    (sym : ∀ x z, E x z → E z x) (e : Evidence v k a b) :
    ∃ (f : I → D) (r : I → K) (F : M K → M K), Bijective f ∧
      (∀ i, f i ∈ v i ∧ r i ∈ roots K u ∧
        ∀ z, fibre (roots K u) (label (f i)) z → both (roots K u) X i (r i) sumC z) ∧
      solves (roots K u) F ∧ paired F ∧
      ∀ x z, edges (roots K u) X E r x z → F x = z.adjugate := by
  have o : Joint.Odd (roots K u) := rootsOdd u
  have dat := dataFrom o d
  obtain ⟨f,hf,hm⟩ := transversal (expand e)
  have cm (i : I) : f i ∈ copies id (v i) := mem_filter.mpr ⟨mem_univ _,hm i⟩
  choose r hr he using fun i => dat.real i (f i) (cm i)
  have hit (w : D) : ∃ i, ∀ z, fibre (roots K u) (label w) z →
      both (roots K u) X i (r i) sumC z := by
    obtain ⟨i,rfl⟩ := hf.2 w
    exact ⟨i,he i⟩
  obtain ⟨F,hF,eq⟩ := complete o dat hr hit
  refine ⟨f,r,F,hf,fun i => ⟨hm i,hr i,he i⟩,hF,?_,eq⟩
  intro x
  obtain ⟨z,g⟩ := total o dat hr x
  change (F (F x).adjugate).adjugate = x
  simp [eq _ _ g, eq _ _ (symmetricEdges sym g), Matrix.adjugate_adjugate']

theorem original (d : Outer (roots K u) X E v label)
    (sym : ∀ x z, E x z → E z x) (e : Evidence v k a b) :
    Simultaneous.HasBoth (M K) := by
  obtain ⟨_,_,F,_,_,⟨_,f,g,s⟩,_⟩ := extend d sym e
  exact ⟨F,f,s,g⟩

noncomputable def lin (x : M K) := x 0 0 + x 1 1
noncomputable def quad (x : M K) := lin (x*x)

omit [Fintype K] in
theorem tracePair (x : M K) :
    lin x.adjugate = lin x ∧ quad x.adjugate = quad x := by
  simp [quad, lin, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

omit [Fintype K] in
theorem traceRow (x z : M K) :
    lin (sumC x z) = lin x + lin z ∧
    quad (sumC x z) = quad x + quad z + 2 * lin (prodC x z) := by
  simp [quad, lin, prodC, sumC, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

omit [Fintype K] in
theorem traceTable {R : Type*} (A : Finset R) (x z : R → M K) :
    (∑ i ∈ A, lin (sumC (x i) (z i))) =
      (∑ i ∈ A, lin (x i)) + ∑ i ∈ A, lin (z i) ∧
    (∑ i ∈ A, quad (sumC (x i) (z i))) =
      (∑ i ∈ A, quad (x i)) + (∑ i ∈ A, quad (z i)) +
        2 * ∑ i ∈ A, lin (prodC (x i) (z i)) := by
  simp only [(traceRow _ _).1, (traceRow _ _).2, sum_add_distrib, mul_sum, and_self]

end Packed
