import Main
namespace Reserve
open Finset Function Joint
set_option maxHeartbeats 1800000
variable {I D T V : Type*} [Fintype I] [DecidableEq I] [DecidableEq D]
  [Fintype T] [DecidableEq T] [DecidableEq V]

noncomputable def copies (π : T → D) (W : Finset D) : Finset T :=
  univ.filter (fun t => π t ∈ W)

noncomputable def damaged (raw v : I → Finset D) (d : D) :=
  univ.filter (fun i => d ∈ raw i ∧ d ∉ v i)

noncomputable def innerRows (R : Finset I) (loc : I → Finset V) (S : Finset V) :=
  R.filter (fun i => loc i ⊆ S)

structure Tests (R : Finset I) (B : Finset V) (loc : I → Finset V)
    (mark : I → V) (zone : ℕ → Finset (Finset V)) (raw : I → Finset D)
    (a p y : ℕ) (supply : ℕ → ℕ) : Prop where
  anchor : ∀ i ∉ R, mark i ∈ B ∩ loc i
  unique : Set.InjOn mark ↑(Rᶜ)
  cover : ∀ t, p ≤ t → t ≤ a → ∀ W : Finset D, W.card < t →
    ∃ S ∈ zone t, ∀ i, p ≤ (raw i ∩ W).card → loc i ⊆ S
  spread : ∀ t, p ≤ t → t ≤ a → ∀ S ∈ zone t,
    (innerRows R loc S).card + (B ∩ S).card < t
  sample : ∀ W : Finset D, W.card ≤ y →
    supply W.card ≤ (R ∩ touch raw W).card

structure Budget (π : T → D) (raw v : I → Finset D) (a p y b loss : ℕ)
    (supply : ℕ → ℕ) : Prop where
  size : Fintype.card I = Fintype.card T
  sub : ∀ i, v i ⊆ raw i
  active : ∀ i, p ≤ (v i).card ∧ ∀ d ∈ v i, ∃ t, π t = d
  lossCap : ∀ d, (damaged raw v d).card ≤ loss
  pay : ∀ W : Finset D, W.card ≤ y →
    (copies π W).card + W.card * loss ≤ supply W.card ∧ (copies π W).card ≤ b
  endCap : Fintype.card I + y * loss ≤ supply y + a
  gap : b + a ≤ Fintype.card I

variable {R : Finset I} {B : Finset V} {loc : I → Finset V} {mark : I → V}
  {zone : ℕ → Finset (Finset V)} {raw v : I → Finset D} {π : T → D}
  {a p y b loss : ℕ} {supply : ℕ → ℕ}


theorem localBound (h : Tests R B loc mark zone raw a p y supply)
    (k : Budget π raw v a p y b loss supply)
    (A : Finset I) (hA : A.card ≤ a) :
    A.card ≤ (A.biUnion (fun i => copies π (v i))).card := by
  let W := A.biUnion v
  have hw : W.card ≤ (A.biUnion (fun i => copies π (v i))).card := by
    apply card_le_card_of_surjOn π
    intro d hd
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp (show d ∈ W from hd)
    obtain ⟨t,ht⟩ := (k.active i).2 d hv
    exact ⟨t,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,ht.symm ▸ hv⟩⟩,ht⟩
  by_contra! bad
  have small := lt_of_le_of_lt hw bad
  have rich (i) (hi : i ∈ A) : p ≤ (raw i ∩ W).card :=
    (k.active i).1.trans (card_le_card (fun d hd =>
      mem_inter.mpr ⟨k.sub i hd,mem_biUnion.mpr ⟨i,hi,hd⟩⟩))
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt small)
  have hp : p ≤ A.card :=
    le_trans ((rich j hj).trans (card_le_card inter_subset_right)) small.le
  obtain ⟨S,hs,hc⟩ := h.cover A.card hp hA W small
  have hR : (A ∩ R).card ≤ (innerRows R loc S).card := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_inter.mp hi).2,hc i (rich i (mem_inter.mp hi).1)⟩
  have hB : (A \ (A ∩ R)).card ≤ (B ∩ S).card := by
    have out (i) (hi : i ∈ A \ (A ∩ R)) : i ∉ R :=
      fun hr => (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,hr⟩)
    apply card_le_card_of_injOn mark
    · intro i hi
      obtain ⟨hb,hl⟩ := mem_inter.mp (h.anchor i (out i hi))
      exact mem_inter.mpr ⟨hb,hc i (rich i (mem_sdiff.mp hi).1) hl⟩
    · intro i hi j hj
      exact h.unique (mem_compl.mpr (out i hi)) (mem_compl.mpr (out j hj))
  have he := card_sdiff_add_card_eq_card (show A ∩ R ⊆ A from inter_subset_left)
  have hr := h.spread A.card hp hA S hs
  omega

theorem survive (h : Tests R B loc mark zone raw a p y supply)
    (k : Budget π raw v a p y b loss supply)
    (W : Finset D) (U : Finset T) (hw : W.card ≤ y) (hu : W ⊆ U.image π) :
    supply W.card ≤ (touch (fun i => copies π (v i)) U).card + W.card * loss := by
  have sub : R ∩ touch raw W ⊆ touch (fun i => copies π (v i)) U ∪
      W.biUnion (damaged raw v) := by
    intro i hi
    obtain ⟨d,hd⟩ := (mem_filter.mp (mem_inter.mp hi).2).2
    obtain ⟨hr,hw'⟩ := mem_inter.mp hd
    by_cases hv : d ∈ v i
    · obtain ⟨t,ht,e⟩ := mem_image.mp (hu hw')
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,t,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,e.symm ▸ hv⟩,ht⟩⟩))
    · exact mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨d,hw',mem_filter.mpr ⟨mem_univ _,hr,hv⟩⟩))
  exact (h.sample W hw).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul _ _ _ (fun d _ => k.lossCap d)) _)))

theorem thresholds (h : Tests R B loc mark zone raw a p y supply)
    (k : Budget π raw v a p y b loss supply) :
    Expansion (fun i => copies π (v i)) a b := by
  have many (U : Finset T) (hu : y ≤ (U.image π).card) :
      Fintype.card I ≤ (touch (fun i => copies π (v i)) U).card + a := by
    obtain ⟨W,hW,e⟩ := exists_subset_card_eq hu
    have hl := survive h k W U e.le hW
    rw [e] at hl
    have := k.endCap
    omega
  have copy_bound (U : Finset T) : U.card ≤ (copies π (U.image π)).card :=
    card_le_card (fun t ht => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ ht⟩)
  refine ⟨k.size,localBound h k,?_,?_⟩
  · intro U hu
    by_cases small : (U.image π).card ≤ y
    · have hz := survive h k (U.image π) U small (Subset.refl _)
      have h₁ := (k.pay _ small).1
      have h₂ := copy_bound U
      omega
    · have hz := many U (le_of_not_ge small)
      have hg := k.gap
      omega
  · intro A U ha hu
    have large : y ≤ (U.image π).card := by
      by_contra! sm
      exact (not_le_of_gt hu) ((copy_bound U).trans (k.pay _ sm.le).2)
    have upper := many U large
    by_contra! hn
    have sub : touch (fun i => copies π (v i)) U ⊆ Aᶜ := by
      intro i hi
      obtain ⟨t,ht⟩ := (mem_filter.mp hi).2
      exact mem_compl.mpr (fun hia => hn i hia t (mem_inter.mp ht).2 (mem_inter.mp ht).1)
    have c := card_le_card sub
    rw [card_compl] at c
    have := card_le_univ A
    omega

theorem allocate (h : Tests R B loc mark zone raw a p y supply)
    (k : Budget π raw v a p y b loss supply) :
    ∃ f : I → T, Bijective f ∧ ∀ i, π (f i) ∈ v i := by
  obtain ⟨f,hf,hm⟩ := transversal (thresholds h k)
  exact ⟨f,hf,fun i => (mem_filter.mp (hm i)).2⟩
end Reserve
