import Cert
import Patterns
open Matrix Function Finset Nineteen
namespace Sharp
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

noncomputable def prior (t : Table) (X : M) : M := mat (vec (rd t (slot (en X))))
noncomputable def allBad := (univ : Finset M).filter fun X => R10.sigma F (R10.sigma F X) ≠ X

theorem hom : ScalarOrbit.Homog H F := homogeneous tab
theorem fen (X : M) : en (F X) = value (en X) := rfl
theorem pen (X : M) : en (R10.sigma F X) = partner (en X) := adj_eq (F X)
theorem twice_eq (X : M) : twice (en X) = en (R10.sigma F (R10.sigma F X)) := by
  rw [pen,pen]; rfl

theorem readout (X : M) (h : Canon (en X) = true) :
    F (prior backF X) = X ∧ prior backP X * F (prior backP X) = X ∧
    prior backS X + F (prior backS X) = X ∧
    (R10.sigma F (R10.sigma F X) ≠ X →
      slot (en X) ∈ E ∧ (X.det = 0 ∨ slot (en X) ∈ G)) ∧
    (X.det = 0 → (X + F X).det ≠ 0 → slot (en X) ∈ W) := by
  have a := slot_spec (en X) h
  have e := checked _ a.1
  simp only [ok,a.2,h,if_true,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,List.contains_iff] at e
  refine ⟨en_inj e.1.1.1.1, en_inj ?_, en_inj e.1.1.2, ?_, ?_⟩
  · rw [prod_eq]
    exact e.1.1.1.2
  · intro ne
    have b := e.1.2
    rw [twice_eq,det_eq] at b
    exact b.resolve_left (fun g => ne (en_inj g))
  · intro s ns
    have b := e.2
    have u : detT (en X + value (en X)) ≠ 0 := by
      change detT (en (X + F X)) ≠ 0
      rwa [det_eq]
    rw [det_eq,s] at b
    simpa [u] using b

theorem function_perm : Bijective F := by
  apply Finite.surjective_iff_bijective.mp
  intro Y
  obtain ⟨a,ha,X,h,rfl⟩ := represent Y
  exact ⟨a • prior backF X,by rw [hom _ ha,(readout X h).1]⟩

theorem product_perm : Bijective (fun X => X * F X) := by
  apply Finite.surjective_iff_bijective.mp
  intro Y
  obtain ⟨a,ha,X,h,rfl⟩ := represent Y
  obtain ⟨b,hb,rfl⟩ := ScalarOrbit.roots regular a ha
  refine ⟨b • prior backP X,?_⟩
  dsimp only
  rw [hom _ hb,Matrix.smul_mul,Matrix.mul_smul,smul_smul,(readout X h).2.1]

theorem sum_perm : Bijective (fun X => X + F X) := by
  apply Finite.surjective_iff_bijective.mp
  intro Y
  obtain ⟨a,ha,X,h,rfl⟩ := represent Y
  refine ⟨a • prior backS X,?_⟩
  dsimp only
  rw [hom _ ha,← smul_add,(readout X h).2.2.1]

theorem simultaneous : Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) (ZMod 19)) :=
  ⟨F,function_perm,sum_perm,product_perm⟩

theorem bound {A : Finset M} (L : List ℕ) (n : ℕ) (hm : H.card * L.toFinset.card ≤ n)
    (p : ∀ a ∈ H, ∀ X : M, Canon (en X) = true → a • X ∈ A → slot (en X) ∈ L) :
    A.card ≤ n := by
  let Y := H ×ˢ L.toFinset
  have sub : A ⊆ Y.image (fun z => z.1 • mat (unpack z.2)) := by
    intro x hx
    obtain ⟨a,ha,X,h,rfl⟩ := represent x
    exact mem_image.mpr ⟨(a,slot (en X)),mem_product.mpr
      ⟨ha,List.mem_toFinset.mpr (p a ha X h hx)⟩,by rw [(slot_spec _ h).2,undo]⟩
  exact (card_le_card sub).trans (card_image_le.trans (by rwa [show Y.card = _ from card_product _ _]))

theorem descend (a : K) (ha : a ∈ H) (X : M) (h : Canon (en X) = true)
    (ne : R10.sigma F (R10.sigma F (a • X)) ≠ a • X) :
    slot (en X) ∈ E ∧ (X.det = 0 ∨ slot (en X) ∈ G) := by
  apply (readout X h).2.2.2.1
  intro he
  have r (Y : M) : R10.sigma F (a • Y) = a • R10.sigma F Y := by
    rw [R10.sigma,hom a ha,R10.js];rfl
  exact ne (by rw [r,r,he])

theorem det_scale (a : K) (ha : a ∈ H) (X : M) : (a • X).det = 0 ↔ X.det = 0 := by
  rw [Matrix.det_smul]
  simp [(regular.1 a ha).1]

theorem units : (R10.bad (R10.sigma F)).card = 36 := by
  refine le_antisymm (bound G _ (by decide +kernel) ?_) (required hom function_perm product_perm).2
  intro a ha X h he
  obtain ⟨d,ne⟩ := R10.bad_mem.mp he
  exact (descend a ha X h ne).2.resolve_left (fun w => d ((det_scale a ha X).mpr w))

noncomputable def rawBad : List ℕ := [8336, 8650, 9100, 12201, 17132, 19910, 22259, 26426, 29484, 33306, 33498, 34003, 34764, 34928, 38565, 39345, 43081, 43217, 44326, 47646, 49288, 49507, 51398, 51506, 59006, 61270, 66109, 67669, 68051, 68065, 71163, 72038, 76432, 77784, 77826, 78972, 85070, 88276, 91586, 93422, 98102, 98549, 103315, 104618, 110298, 112332, 112590, 115397, 119379, 120378, 120621, 120907, 124166, 125555]
theorem ring_count : allBad.card = 54 := by
  refine le_antisymm (bound E _ (by decide +kernel) ?_) ?_
  · intro a ha X h he
    exact (descend a ha X h (mem_filter.mp he).2).1
  · have valid : rawBad.all (fun i => (num (vec i) == i) && !(twice (vec i) == vec i)) = true := by
      decide +kernel
    have pass (i) (hi : i ∈ rawBad.toFinset) :
        num (vec i) = i ∧ mat (vec i) ∈ allBad := by
      have e := List.all_eq_true.mp valid i (List.mem_toFinset.mp hi)
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at e
      refine ⟨e.1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro w
      exact e.2 ((twice_eq (mat (vec i))).trans (congrArg en w))
    have sub : rawBad.toFinset.image (fun i => mat (vec i)) ⊆ allBad := by
      intro X h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (pass i hi).2
    apply le_trans _ (card_le_card sub)
    rw [card_image_of_injOn]
    · decide +kernel
    · intro i hi j hj h
      exact (pass i hi).1.symm.trans ((congrArg (fun X => num (en X)) h).trans (pass j hj).1)

theorem crossing_lower (f : M → M) (hf : Bijective f) (hp : Bijective (fun x => x*f x)) :
    180 ≤ (Crossing.crossings f).card := by
  have t := Crossing.lower hf hp
  rw [ZMod.card] at t
  omega

theorem cross_count : (Crossing.crossings F).card = 180 := by
  refine le_antisymm (bound W _ (by decide +kernel) ?_) (crossing_lower _ function_perm product_perm)
  intro a ha X h he
  obtain ⟨d,u⟩ := (mem_filter.mp he).2
  rw [hom a ha,← smul_add] at u
  exact (readout X h).2.2.2.2 ((det_scale a ha X).mp d) (fun w => u ((det_scale a ha _).mpr w))

theorem joint :
    ScalarOrbit.Homog H F ∧ Bijective F ∧ Bijective (fun x => x * F x) ∧
    Bijective (fun x => x + F x) ∧ (R10.bad (R10.sigma F)).card = 36 ∧
    allBad.card = 54 ∧ (Crossing.crossings F).card = 180 :=
  ⟨hom,function_perm,product_perm,sum_perm,units,ring_count,cross_count⟩
end
end Sharp
