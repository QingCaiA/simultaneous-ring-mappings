import Compressed
namespace Repair
open Finset Function Joint Reserve OddPart
variable {I D : Type*} [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype D]
variable {v : I → Finset D} {R : Finset I} {W : Finset D} {a b L k : ℕ}

set_option maxHeartbeats 1800000

noncomputable def nb (v : I → Finset D) (R : Finset I) (U : Finset D) :=
  touch v U ∩ R

def Best (v : I → Finset D) (R : Finset I) (W : Finset D) (b : ℕ) : Prop :=
  W.card ≤ b ∧ ∀ U : Finset D, U.card ≤ 2*b →
    U.card + (nb v R W).card ≤ W.card + (nb v R U).card

theorem selectBlock (v : I → Finset D) (R : Finset I) (b : ℕ)
    (large : ∀ U : Finset D, U.card = b → 2*b ≤ (nb v R U).card) :
    ∃ W : Finset D, Best v R W b := by
  let P := (univ : Finset D).powerset.filter (fun U => U.card ≤ 2*b)
  let f := fun U => ((U : Finset D).card : ℤ) - ((nb v R U).card : ℤ)
  have he : ∅ ∈ P := by simp [P]
  obtain ⟨A,hA,hm⟩ := exists_max_image P f ⟨∅,he⟩
  have ha := (mem_filter.mp hA).2
  by_cases h : A.card ≤ b
  · refine ⟨A,h,?_⟩
    intro U hu
    have t := hm U (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hu⟩)
    dsimp [f] at t
    omega
  · obtain ⟨V,hV,hc⟩ := exists_subset_card_eq (Nat.le_of_not_ge h)
    have sub : nb v R V ⊆ nb v R A := by
      intro i hi
      obtain ⟨hp,hr⟩ := mem_inter.mp hi
      obtain ⟨z,hz⟩ := (mem_filter.mp hp).2
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,z,mem_inter.mpr
        ⟨(mem_inter.mp hz).1,hV (mem_inter.mp hz).2⟩⟩,hr⟩
    have bound := (large V hc).trans (card_le_card sub)
    refine ⟨∅,by simp,?_⟩
    intro U hu
    have t := hm U (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hu⟩)
    dsimp [f] at t
    have ee : nb v R ∅ = ∅ := by simp [nb,touch]
    rw [ee,card_empty,card_empty]
    omega

omit [Fintype D] in
theorem right (h : Best v R W b)
    (fix : ∀ U ⊆ W, U.card ≤ (touch v U \ R).card)
    (T : Finset D) (ht : T.card ≤ b) : T.card ≤ (touch v T).card := by
  have hu : (T ∪ W).card ≤ 2*b := by
    have := card_union_le T W
    have hw := h.1
    omega
  have hi := h.2 _ hu
  have sub : nb v R (T ∪ W) ⊆ nb v R T ∪ nb v R W := by
    intro i h0
    obtain ⟨hp,hr⟩ := mem_inter.mp h0
    obtain ⟨z,hz⟩ := (mem_filter.mp hp).2
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
    rcases mem_union.mp hz2 with g|g
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,z,mem_inter.mpr ⟨hz1,g⟩⟩,hr⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,z,mem_inter.mpr ⟨hz1,g⟩⟩,hr⟩)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  have extra := fix (T ∩ W) inter_subset_right
  have sub' : touch v (T ∩ W) \ R ⊆ touch v T \ R := by
    intro i h0
    obtain ⟨hp,hr⟩ := mem_sdiff.mp h0
    obtain ⟨z,hz⟩ := (mem_filter.mp hp).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,z,mem_inter.mpr
      ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩⟩,hr⟩
  have lower := extra.trans (card_le_card sub')
  have sum1 := card_union_add_card_inter T W
  have sum2 : (touch v T \ R).card + (nb v R T).card = (touch v T).card :=
    card_sdiff_add_card_inter _ _
  omega

structure Record (v : I → Finset D) (R : Finset I) (W : Finset D) (a b L k : ℕ) : Prop where
  size : Fintype.card I = Fintype.card D
  best : Best v R W b
  fix : ∀ U ⊆ W, U.card ≤ (touch v U \ R).card
  misses : ∀ U : Finset D, U.card = b → ((touch v U)ᶜ).card ≤ a
  thin : ∀ A : Finset I, A.card ≤ a → (A.biUnion v).card < A.card →
    ∃ S : Finset D, L * S.card ≤ A.card ∧
      A.card ≤ 2 * (A.filter (fun i => k ≤ (v i ∩ S).card)).card
  few : ∀ t, 0 < t → t ≤ a → ∀ S : Finset D, L * S.card ≤ t →
    2 * (univ.filter (fun i => k ≤ (v i ∩ S).card)).card < t

theorem left (e : Record v R W a b L k)
    (A : Finset I) (ha : A.card ≤ a) : A.card ≤ (A.biUnion v).card := by
  by_contra! bad
  obtain ⟨S,hs,heavy⟩ := e.thin A ha bad
  have few := e.few _ (Nat.zero_le _ |>.trans_lt bad) ha S hs
  have sub : (A.filter (fun i => k ≤ (v i ∩ S).card)) ⊆
      univ.filter (fun i => k ≤ (v i ∩ S).card) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have le := card_le_card sub
  omega

theorem expand (e : Record v R W a b L k) : Expansion v a b := by
  refine ⟨e.size,left e,right e.best e.fix,?_⟩
  intro A W' ha hw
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

theorem solve (d : Outer (roots K u) X E v label)
    (sym : ∀ x z, E x z → E z x) (e : Record v R W a b L k) :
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
    (sym : ∀ x z, E x z → E z x) (e : Record v R W a b L k) :
    Simultaneous.HasBoth (M K) := by
  obtain ⟨_,_,F,_,_,⟨_,f,g,s⟩,_⟩ := solve d sym e
  exact ⟨F,f,s,g⟩

end Repair
