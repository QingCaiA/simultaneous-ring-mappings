
import Weight
import Seed
namespace Eight
open A1 Matrix Function Finset
noncomputable section
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
variable {s : M → M} {a b : M}

noncomputable def mx (n : ℕ) := A1.matrix (A1.readCode n)
theorem mx_id (x : M) : mx (idn x) = x := code.symm_apply_apply x

theorem fold_rev {l : List Arc} (h : ∀ e ∈ l, idn (mx (rv e)) = rv e) :
    (l.map rv).foldr an 0 = idn (∑ e ∈ l.toFinset,mx (rv e)) ∨ ¬l.Nodup := by
  by_cases n : l.Nodup
  · left
    rw [List.sum_toFinset _ n]
    clear n
    induction l with
    | nil => exact id_zero.symm
    | cons x t ih =>
      simp only [List.map_cons,List.foldr_cons,List.sum_cons,id_add,h x (by simp),
        ih (fun e he => h e (by simp [he]))]
  exact Or.inr n

theorem rev_list (ha : a.det ≠ 0) (hb : b.det ≠ 0)
    (hs : Bijective s) (hp : Bijective (R10.edge s))
    (hd : Bijective (fun x => x + (s x).adjugate)) (he : allBad s = R10.bad s)
    {l : List Arc} (n : l.Nodup) (m : l.toFinset = graph a b s) :
    (l.map rv).foldr an 0 = jn ((l.map rv).foldr an 0) := by
  have h : ∀ e ∈ l, idn (mx (rv e)) = rv e := by
    intro e v
    have q := List.mem_toFinset.mpr v
    rw [m] at q
    obtain ⟨x,_,rfl⟩ := mem_image.mp q
    rw [arc_R,mx_id]
  rw [(fold_rev h).resolve_right (not_not.mpr n),m,graph,sum_image (arc_inj ha hb).injOn]
  simp only [arc_R,mx_id]
  rw [← id_j,mov_rsum ha hs hp hd he]

theorem sum_list (ha : a.det ≠ 0) (hb : b.det ≠ 0)
    (hd : Bijective (fun x => x + (s x).adjugate)) (he : allBad s = R10.bad s) (hz : s 0 = 0)
    {l : List Arc} (n : l.Nodup) (m : l.toFinset = graph a b s) :
    units.any (fun h => sumOK (l.map (sm h))) = true := by
  let g := fun x => x + (s x).adjugate
  let H := idn (conj a b⁻¹)
  have mem (x : M) (hx : x ∈ R10.bad s) : arc a b s x ∈ l :=
    List.mem_toFinset.mp (m.symm ▸ mem_image_of_mem (arc a b s) hx)
  have elem (e : Arc) (u : e ∈ l) : ∃ x ∈ R10.bad s, arc a b s x = e :=
    mem_image.mp (show e ∈ graph a b s by rw [← m]; exact List.mem_toFinset.mpr u)
  refine List.any_eq_true.mpr ⟨H,id_mem (by rw [cj_det ha];exact det_inv hb),?_⟩
  simp only [sumOK,Bool.and_eq_true,Bool.not_eq_true',noentry,distinct_iff,List.all_eq_true,
    List.contains_iff_mem]
  refine ⟨⟨?_,(List.nodup_map_iff_inj_on n).mpr ?_⟩,?_⟩
  · intro u
    obtain ⟨e,ee,r⟩ := List.mem_map.mp u
    obtain ⟨x,hx,rfl⟩ := elem e ee
    have eq : conj a (g x) = conj a (g 0) := by
      apply inj
      rw [show idn (conj a (g x)) = _ from (arc_S ha hb s x).symm,r]
      simp [g,hz,conj,id_zero]
    have q := hd.1 (cj_inj ha eq)
    exact (R10.unit (R10.bad_mem.mp hx).1).ne_zero q
  · intro e u t v j
    obtain ⟨x,_,rfl⟩ := elem e u
    obtain ⟨y,_,rfl⟩ := elem t v
    unfold H at j
    rw [arc_S ha hb,arc_S ha hb] at j
    rw [hd.1 (cj_inj ha (inj j))]
  · intro p u
    obtain ⟨e,ee,rfl⟩ := List.mem_map.mp u
    obtain ⟨x,hx,rfl⟩ := elem e ee
    have q : (g x).adjugate ∈ (R10.bad s).image g :=
      sum_closed he hd (by intro y j;rw [j,R10.jadd,R10.jj,add_comm]) (mem_image_of_mem _ hx)
    obtain ⟨y,hy,ey⟩ := mem_image.mp q
    refine List.mem_map.mpr ⟨_,mem _ hy,?_⟩
    unfold H
    rw [arc_S ha hb,arc_S ha hb,← id_j,cj_j ha]
    exact congrArg (fun t => idn (conj a t)) ey

theorem makeLaw (ha : a.det ≠ 0) (hb : b.det ≠ 0) (hs : Bijective s)
    (hp : Bijective (R10.edge s)) (hd : Bijective (fun x => x + (s x).adjugate))
    (he : allBad s = R10.bad s) (hz : s 0 = 0)
    (sc : Bool) (hc : ∀ x ∈ R10.bad s, (R10.edge s x).adjugate = R10.edge s x → sc = true) :
    Law sc (graph a b s) := by
  have ins : Injective (fun x => idn (move a b x)) := fun _ _ e => mov_inj ha hb (inj e)
  have valid : ∀ x ∈ R10.bad s, idn (move a b x) ∈ units := fun x hx =>
    id_mem (by rw [mov_det ha]; exact mul_ne_zero (R10.bad_mem.mp hx).1 hb)
  have unpack : ∀ e ∈ graph a b s, ∃ x ∈ R10.bad s, arc a b s x = e :=
    fun _ h => mem_image.mp h
  constructor
  · intro u hu v hv
    obtain ⟨x,_,rfl⟩ := unpack _ hu
    obtain ⟨y,_,rfl⟩ := unpack _ hv
    exact fun e => congrArg (arc a b s) (ins e)
  · intro u hu v hv
    obtain ⟨x,_,rfl⟩ := unpack _ hu
    obtain ⟨y,_,rfl⟩ := unpack _ hv
    exact fun e => congrArg (arc a b s) (hs.1 (ins e))
  · intro u hu v hv
    obtain ⟨x,_,rfl⟩ := unpack _ hu
    obtain ⟨y,_,rfl⟩ := unpack _ hv
    intro e
    rw [arc_P ha,arc_P ha] at e
    rw [hp.1 (act_inj ha hb (inj e))]
  · intro x y e
    obtain ⟨u,h,r⟩ := unpack _ e
    obtain ⟨ex,ey⟩ := Prod.mk.inj r
    subst x; subst y
    exact ⟨valid _ h,valid _ (R10.bad_closed hs hp h)⟩
  · intro x y e
    obtain ⟨u,h,r⟩ := unpack _ e
    obtain ⟨ex,ey⟩ := Prod.mk.inj r
    subst x;subst y
    have n := (R10.bad_mem.mp h).2
    refine ⟨ins.ne (no_loop n).symm,fun g => ?_⟩
    obtain ⟨v,_,ev⟩ := unpack _ g
    obtain ⟨i,j⟩ := Prod.mk.inj ev
    exact n (by rw [← show v = s u from ins i,show s v = u from ins j])
  · intro x y e
    obtain ⟨u,h,r⟩ := unpack _ e
    obtain ⟨ex,ey⟩ := Prod.mk.inj r
    subst x; subst y
    let X := move a b u
    let Y := move a b (s u)
    have t : jn (pn (idn X) (idn Y)) = pn (idn Y) (idn X) := by
      rw [← id_p,← id_j,adjugate_mul_distrib,R10.jj,id_p]
    have t' : jn (pn (idn Y) (idn X)) = pn (idn X) (idn Y) := by
      rw [← id_p,← id_j,adjugate_mul_distrib,R10.jj,id_p]
    have ne : idn (move a b u) ≠ idn (move a b (s u)) := ins.ne (no_loop (R10.bad_mem.mp h).2).symm
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (List.all_eq_true.mp unit_trial _ (valid _ h)) _ (valid _ (R10.bad_closed hs hp h)))
    refine ⟨t,t',beq_iff_eq.mp i,?_,?_⟩
    · change (pn (idn Y) (idn X) = pn (idn X) (idn Y) ↔ neg (idn X) = idn Y)
      have u1 := beq_iff_eq.mp j
      rw [eq_comm]
      simpa only [beq_iff_eq,ne,false_or,Bool.or_eq_true] using
        (congrArg (fun z => z = true) u1).to_iff
    · intro j
      apply hc _ h
      apply act_inj ha hb
      apply inj
      rw [← act_j ha,id_j,← arc_P ha]
      exact t.trans j
  · intro p e
    obtain ⟨i,m,rfl⟩ := mem_image.mp e
    obtain ⟨x,h,rfl⟩ := unpack _ m
    obtain ⟨y,hy,ey⟩ := mem_image.mp (R10.edge_closed hp (mem_image_of_mem _ h))
    refine mem_image.mpr ⟨_,mem_image_of_mem (arc a b s) hy,?_⟩
    rw [arc_P ha,arc_P ha,ey,← act_j ha,id_j]
  · rw [graph,image_image,image_image]
    have h := congrArg (fun r : Finset M => r.image fun x => idn (move a b x)) (perm_closed hs hp)
    dsimp only at h
    rw [image_image] at h
    exact h.symm
  · intro l n m
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (term_list ha hb hs hp n m),beq_iff_eq.mpr (rev_list ha hb hs hp hd he n m)⟩,
      sum_list ha hb hd he hz n m⟩

end
end Eight
