
import Cover
import Exhaust
namespace Eight
open Finset Function
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {sc : Bool} {E : Finset Arc} {l : List Arc}

theorem map_nd {g : Arc → ℕ} (i : Set.InjOn g E) (n : l.Nodup) (m : l.toFinset ⊆ E) :
    (l.map g).Nodup :=
  (List.nodup_map_iff_inj_on n).mpr fun _ ha _ hb =>
    i (m (List.mem_toFinset.mpr ha)) (m (List.mem_toFinset.mpr hb))

theorem mapset (t : List Arc) : (t.map pr).toFinset = t.toFinset.image pr := by
  ext; simp

theorem noentry {α : Type} [BEq α] [LawfulBEq α] {a : α} {t : List α} :
    t.contains a = false ↔ a ∉ t := by simp

theorem Law.seedpool (d : Law sc E) (n : l.Nodup) (m : l.toFinset ⊆ E) :
    Pool E (E \ l.toFinset) ((l.map pr).filter fun p => !((l.map pr).contains (jn p))) := by
  have e : (E \ l.toFinset).image pr = E.image pr \ (l.map pr).toFinset := by
    rw [mapset]
    ext u
    simp only [mem_sdiff,mem_image]
    constructor
    · rintro ⟨a,⟨b,c⟩,rfl⟩
      refine ⟨⟨a,b,rfl⟩,?_⟩
      rintro ⟨t,ht,eq⟩
      exact c (d.product (m ht) b eq ▸ ht)
    · rintro ⟨⟨a,b,rfl⟩,c⟩
      exact ⟨a,⟨b,fun h => c ⟨a,h,rfl⟩⟩,rfl⟩
  have sub : (l.map pr).toFinset ⊆ E.image pr := by rw [mapset]; exact image_mono (f:=pr) m
  refine ⟨(map_nd d.product n m).filter _,fun p => ?_⟩
  rw [e]
  simp only [List.mem_filter,Bool.not_eq_true',noentry,mem_sdiff,List.mem_toFinset]
  constructor
  · rintro ⟨a,b⟩
    have c := sub (List.mem_toFinset.mpr a)
    exact ⟨c,⟨d.mates _ c,b⟩,fun j => j.2 a⟩
  · rintro ⟨a,b,c⟩
    exact ⟨by_contradiction (fun h => c ⟨a,h⟩),b.2⟩

theorem Law.endgame (d : Law sc E) (n : l.Nodup) (m : l.toFinset ⊆ E) :
    Endgame (E \ l.toFinset) l := by
  intro t nd e
  have b : (t++l).Nodup := by
    refine List.nodup_append.mpr ⟨nd,n,?_⟩
    intro a ha hb
    have u := List.mem_toFinset.mpr ha
    rw [e] at u
    exact (mem_sdiff.mp u).2 (List.mem_toFinset.mpr hb)
  have c : (t++l).toFinset = E := by
    rw [List.toFinset_append,e,sdiff_union_of_subset m]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨distinct_iff.mpr (map_nd d.source b (by rw [c])),distinct_iff.mpr (map_nd d.product b (by rw [c]))⟩,
    d.test _ b c⟩

theorem Law.fl (d : Law sc E) (z : ℕ) : Flow E z z := by
  intro t
  let u := fun i : ℕ => if i = t then 1 else 0
  have e := congrArg (fun s => (s : Finset ℕ).sum u) d.perm
  dsimp only at e
  rw [sum_image d.source,sum_image d.target] at e
  exact congrArg (· + (if z = t then 1 else 0)) e

theorem Law.start_ok (d : Law sc E) (a b : ℕ)
    (m : (seed sc a b).toFinset ⊆ E)
    (r : ℕ) (hp : 0 < r) (hr : E.card = r + (seed sc a b).length) :
    start sc r a b = true := by
  have t : (a,b) ∈ E := m (by cases sc <;> simp [seed])
  have n : (seed sc a b).Nodup := by
    cases sc
    · have k := (d.longer _ _ (show (28,a) ∈ E from m (by simp [seed]))).1
      simp [seed,k.symm]
    · have z : (56,a) ∈ E := m (by simp [seed])
      have c := d.longer _ _ z
      have j : a ≠ 28 := by
        intro e
        subst a
        exact c.2 (m (by simp [seed]))
      simp [seed,j,c.1.symm]
  have f : Flow (E \ (seed sc a b).toFinset) b 28 := by
    cases sc
    · have u : (28,a) ∈ E := m (by simp [seed])
      have i : (a,b) ∈ E.erase (28,a) :=
        mem_erase.mpr ⟨fun g => (d.longer _ _ u).1.symm (congrArg Prod.fst g),t⟩
      have eq : E \ (seed false a b).toFinset = (E.erase (28,a)).erase (a,b) := by
        ext; simp [seed]; tauto
      rw [eq]
      exact ((d.fl 28).peel u).peel i
    · have u : (28,56) ∈ E := m (by simp [seed])
      have v : (56,a) ∈ E := m (by simp [seed])
      have i : (56,a) ∈ E.erase (28,56) := mem_erase.mpr ⟨by simp,v⟩
      have j : (a,b) ∈ (E.erase (28,56)).erase (56,a) := by
        have nn := (List.nodup_cons.mp n).1
        simp [seed] at nn
        simp [t]; exact nn
      have eq : E \ (seed true a b).toFinset = ((E.erase (28,56)).erase (56,a)).erase (a,b) := by
        ext; simp [seed]; tauto
      rw [eq]
      exact (((d.fl 28).peel u).peel i).peel j
  have size : (E \ (seed sc a b).toFinset).card = r := by
    have c := card_sdiff_add_card_eq_card m
    rw [List.toFinset_card_of_nodup n,hr] at c
    omega
  have q : Prior E (seed sc a b) b 28 := by
    intro _
    cases sc <;> exact t
  have run := d.tour_ok sdiff_subset (d.seedpool n m) (d.endgame n m) f q size hp
  unfold start
  dsimp only
  simp only [Bool.and_eq_true,distinct_iff]
  refine ⟨⟨⟨⟨map_nd d.source n m,map_nd d.target n m⟩,map_nd d.product n m⟩,?_⟩,run⟩
  apply List.all_eq_true.mpr
  rintro ⟨u,v⟩ e
  have w := m (List.mem_toFinset.mpr e)
  have z := d.longer _ _ w
  have ne : (v,u) ∉ seed sc a b := fun j => z.2 (m (List.mem_toFinset.mpr j))
  have rule := d.rules _ _ w
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,noentry,
    Bool.or_eq_true,pr]
  refine ⟨⟨z.1,ne⟩,or_iff_not_imp_right.mpr ?_⟩
  intro j
  apply rule.2.2.2.2
  rw [← rule.1]
  exact (not_ne_iff.mp j).symm

theorem Law.exclude (d : Law sc E) {a b : ℕ} (pair : (a,b) ∈ reps)
    (m : (seed sc a b).toFinset ⊆ E)
    (lo : 4 ≤ E.card) (hi : E.card ≤ 7) (ev : sc = false → Even E.card) : False := by
  have t := List.all_eq_true.mp exhausted _ pair
  cases sc
  · obtain ⟨j,hj⟩ := ev rfl
    have z : E.card = 4 ∨ E.card = 6 := by omega
    rcases z with c|c
    · have h := d.start_ok a b m 2 (by decide) (by rw [c];rfl)
      simp only [check,h,Bool.not_true,Bool.false_and] at t
      contradiction
    · have h := d.start_ok a b m 4 (by decide) (by rw [c];rfl)
      simp [check,h] at t
  · have z : E.card = 4 ∨ E.card = 5 ∨ E.card = 6 ∨ E.card = 7 := by omega
    rcases z with c|c|c|c
    · have h := d.start_ok a b m 1 (by decide) (by rw [c];rfl)
      simp [check,h] at t
    · have h := d.start_ok a b m 2 (by decide) (by rw [c];rfl)
      simp [check,h] at t
    · have h := d.start_ok a b m 3 (by decide) (by rw [c];rfl)
      simp [check,h] at t
    · have h := d.start_ok a b m 4 (by decide) (by rw [c];rfl)
      simp [check,h] at t
end
end Eight
