
import Scanner
import FieldInstance
import R10Consequences
import Optimal

namespace Eight
open A1 Matrix Finset Function
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 3000

noncomputable def allBad (s : M → M) := Finset.univ.filter fun x => s (s x) ≠ x

theorem all_mem {s : M → M} {x : M} : x ∈ allBad s ↔ s (s x) ≠ x := by simp [allBad]

theorem qcard : Fintype.card K % 4 = 3 := by rw [ZMod.card]
theorem qodd : Odd (Fintype.card K) := R10.odd_three qcard

theorem no_loop {s : M → M} {x : M} (h : s (s x) ≠ x) : s x ≠ x := by
  intro e
  exact h (by rw [e,e])

theorem cut {f : M → M} (hf : Bijective f) (hp : Bijective (fun x => x * f x))
    (hi : (allBad (R10.sigma f)).card ≤ 7) :
    allBad (R10.sigma f) = R10.bad (R10.sigma f) := by
  let s := R10.sigma f
  have hs : Bijective s := R10.sigma_bij hf
  have he : Bijective (R10.edge s) := by unfold s; rw [R10.edge_sigma]; exact hp
  have z : s 0 = 0 := by
    have e := (R10.layers hf hp 0).1.1.mpr rfl
    simp [s,R10.sigma,e]
  have preserve : ∀ u ∈ R10.rankOne K, s u ∈ R10.rankOne K := by
    intro u hu
    obtain ⟨a,b⟩ := R10.mem_rankOne.mp hu
    exact R10.mem_rankOne.mpr ⟨fun e => a (hs.1 (e.trans z.symm)),
      by_contradiction (fun h => (R10.s_gl hs he u).mp h b)⟩
  have nf : ∀ u ∈ R10.rankOne K, s u ≠ u := by
    intro u hu e
    obtain ⟨a,b⟩ := R10.mem_rankOne.mp hu
    apply a
    apply he.1
    simp [R10.edge,e,mul_adjugate,b]
  let r := (R10.rankOne K).filter (fun x => s (s x) = x)
  have cl : ∀ x ∈ r, s x ∈ r := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨preserve _ a,congrArg s b⟩
  obtain ⟨n,hn,_⟩ := R10.pairing (S:=r) s cl (fun _ h => (mem_filter.mp h).2)
    (fun _ h => nf _ (mem_filter.mp h).1) (fun _ => (1:K)) 1 (by simp)
  let t := R10.rankOne K \ r
  have len : t.card + r.card = 32 := by
    unfold t r
    rw [card_sdiff_add_card_eq_card (filter_subset _ _),R10.card_rankOne,ZMod.card]
  have sub : R10.bad s ∪ t ⊆ allBad s := by
    intro x hx
    apply all_mem.mpr
    rcases mem_union.mp hx with a|b
    · exact (R10.bad_mem.mp a).2
    · exact fun e => (mem_sdiff.mp b).2 (mem_filter.mpr ⟨(mem_sdiff.mp b).1,e⟩)
  have dj : Disjoint (R10.bad s) t := disjoint_left.mpr fun _ h u =>
    (R10.bad_mem.mp h).1 (R10.mem_rankOne.mp (mem_sdiff.mp u).1).2
  have h := (card_le_card sub).trans hi
  rw [card_union_of_disjoint dj] at h
  have low : 4 ≤ (R10.bad s).card := (R10.four_required qcard hf hp).2
  change allBad s = R10.bad s
  ext x
  rw [all_mem,R10.bad_mem]
  refine ⟨fun e => ⟨fun bx => ?_,e⟩,fun u => u.2⟩
  have a : x ∈ R10.rankOne K := R10.mem_rankOne.mpr
    ⟨fun b => e (by rw [b,z,z]),bx⟩
  have t0 : x ∈ t := mem_sdiff.mpr ⟨a,fun m => e (mem_filter.mp m).2⟩
  have next : ∀ y ∈ t, s y ∈ t := by
    intro y hy
    obtain ⟨b,c⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨preserve _ b, fun m => c (mem_filter.mpr ⟨b,hs.1 (mem_filter.mp m).2⟩)⟩
  have t1 := next _ t0
  have t2 := next _ t1
  have nb := nf x a
  have le : 3 ≤ t.card := by
    have b : ({x,s x,s (s x)} : Finset M) ⊆ t := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨t0,t1,t2⟩
    have c : ({x,s x,s (s x)} : Finset M).card = 3 := by
      simp [Ne.symm nb,Ne.symm e,hs.1.ne (Ne.symm nb)]
    exact c ▸ card_le_card b
  omega

theorem jsum {α : Type} (d : Finset α) (g : α → M) :
    (∑ x ∈ d,g x).adjugate = ∑ x ∈ d,(g x).adjugate := by
  classical
  induction d using Finset.induction_on with
  | empty => simp
  | @insert a d ha ih => rw [sum_insert ha,sum_insert ha,R10.jadd,ih]

theorem fixed_sum {α : Type} (d : Finset α) (g : α → M) (ig : Injective g)
    (cl : ∀ u ∈ d.image g, u.adjugate ∈ d.image g) :
    (∑ x ∈ d,g x * g x).adjugate = ∑ x ∈ d,g x * g x := by
  have cx : (d.image g).image Matrix.adjugate = d.image g :=
    eq_of_subset_of_card_le (image_subset_iff.mpr cl)
      (by rw [card_image_of_injective _ (show Injective (fun y : M => y.adjugate) from
        (show Involutive (fun x : M => x.adjugate) from R10.jj).injective)])
  have e := congrArg (fun t => (t : Finset M).sum fun u => u*u) cx
  dsimp only at e
  rw [sum_image (show Set.InjOn Matrix.adjugate (d.image g : Set M) from
    (show Involutive (fun x : M => x.adjugate) from R10.jj).injective.injOn),
    sum_image ig.injOn,sum_image ig.injOn] at e
  rw [jsum]
  simpa only [adjugate_mul_distrib] using e

theorem perm_closed {s : M → M} (hs : Bijective s) (hp : Bijective (R10.edge s)) :
    (R10.bad s).image s = R10.bad s :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ a => R10.bad_closed hs hp a)
    (by rw [card_image_of_injective _ hs.1])

theorem sum_closed {s : M → M} (he : allBad s = R10.bad s)
    {g : M → M} (hg : Bijective g) (pair : ∀ y, s (s y) = y → g (s y) = (g y).adjugate)
    {u : M} (a : u ∈ (R10.bad s).image g) : u.adjugate ∈ (R10.bad s).image g := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp a
  obtain ⟨y,hy⟩ := hg.2 (g x).adjugate
  refine mem_image.mpr ⟨y,?_,hy⟩
  rw [← he,all_mem]
  intro e
  have b := hg.1 (show g (s y) = g x by rw [pair y e,hy,R10.jj])
  exact (R10.bad_mem.mp hx).2 (by rw [← b,e])

/-- The square of the sum recovers the missing reversed product. -/
theorem reverse_sum {s : M → M} (hs : Bijective s) (hp : Bijective (R10.edge s))
    (hd : Bijective (fun x => x + (s x).adjugate))
    (he : allBad s = R10.bad s) :
    (∑ x ∈ R10.bad s,(s x).adjugate * x).adjugate =
      ∑ x ∈ R10.bad s,(s x).adjugate * x := by
  let g := fun x => x + (s x).adjugate
  have h := fixed_sum (R10.bad s) g hd.1
    (fun _ hx => sum_closed he hd (by intro y e;rw [e,R10.jadd,R10.jj,add_comm]) hx)
  dsimp only [g] at h
  simp only [add_mul,mul_add,sum_add_distrib] at h
  have ps : (∑ x ∈ R10.bad s, R10.edge s x).adjugate = ∑ x ∈ R10.bad s,R10.edge s x := by
    have i : Injective (fun u : M => u.adjugate) :=
      (show Involutive (fun u : M => u.adjugate) from R10.jj).injective
    have a : ((R10.bad s).image (R10.edge s)).image Matrix.adjugate =
        (R10.bad s).image (R10.edge s) := eq_of_subset_of_card_le
      (image_subset_iff.mpr (fun _ hx => R10.edge_closed hp hx))
      (by rw [card_image_of_injective _ i])
    have t := congrArg (fun r => (r : Finset M).sum id) a
    dsimp only at t
    rw [sum_image i.injOn,sum_image hp.1.injOn,sum_image hp.1.injOn] at t
    rw [jsum]
    exact t
  have xj : (∑ x ∈ R10.bad s,x*x).adjugate = ∑ x ∈ R10.bad s,(s x).adjugate*(s x).adjugate := by
    have e := congrArg (fun t => (t : Finset M).sum fun x => x.adjugate*x.adjugate)
      (perm_closed hs hp)
    dsimp only at e
    rw [sum_image hs.1.injOn] at e
    rw [jsum, e]
    simp [adjugate_mul_distrib]
  have jx := congrArg Matrix.adjugate xj
  rw [R10.jj] at jx
  unfold R10.edge at ps
  simp only [R10.jadd,xj,← jx,ps] at h
  have aux (a b c d r : M) (e : (d+r)+(b+a)=(a+c)+(b+d)) : r=c := by
    have i : r + ((a+b)+d) = c + ((a+b)+d) := calc
      _ = (d+r)+(b+a) := by abel
      _ = (a+c)+(b+d) := e
      _ = _ := by abel
    exact add_right_cancel i
  exact aux (∑ x ∈ R10.bad s,x*x) (∑ x ∈ R10.bad s,x*(s x).adjugate)
    (∑ x ∈ R10.bad s,(s x).adjugate*x)
    (∑ x ∈ R10.bad s,(s x).adjugate*(s x).adjugate)
    (∑ x ∈ R10.bad s,(s x).adjugate*x).adjugate h

end
end Eight
