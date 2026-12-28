
import Graph
namespace Eight
open A1 Matrix Function Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

noncomputable def total (F : M → M) := Finset.univ.filter fun x => (F (F x).adjugate).adjugate ≠ x

theorem scalarStep {s : M → M} (hs : Bijective s) (hp : Bijective (R10.edge s))
    {x : M} (hx : x ∈ R10.bad s) (e : (R10.edge s x).adjugate = R10.edge s x) :
    s x = -x := by
  have b := R10.bad_mem.mp hx
  have c := (R10.bad_mem.mp (R10.bad_closed hs hp hx)).1
  have u := List.all_eq_true.mp (List.all_eq_true.mp unit_trial _ (id_mem b.1)) _ (id_mem c)
  have v := congrArg idn e
  rw [R10.edge,adjugate_mul_distrib,R10.jj,id_p,id_p] at v
  have w := beq_iff_eq.mp (Bool.and_eq_true_iff.mp u).2
  have k := inj.ne (no_loop b.2).symm
  rw [beq_iff_eq.mpr v.symm] at w
  have i := Bool.or_eq_true_iff.mp w.symm
  exact inj ((beq_iff_eq.mp (i.resolve_left (fun a => k (beq_iff_eq.mp a)))).symm.trans
    (id_opposite x).symm)

theorem lower (F : M → M) (hf : Bijective F) (ha : Bijective (fun x => x + F x))
    (hm : Bijective (fun x => x * F x)) : 8 ≤ (total F).card := by
  let s := R10.sigma F
  have hs : Bijective s := R10.sigma_bij hf
  have hp : Bijective (R10.edge s) := by unfold s;rw [R10.edge_sigma];exact hm
  have hd : Bijective (fun x => x + (s x).adjugate) := by simpa only [s,R10.sigma,R10.jj] using ha
  have hz : s 0 = 0 := by simp [s,R10.sigma,(R10.layers hf hm 0).1.1.mpr rfl]
  have lo : 4 ≤ (R10.bad s).card := (R10.four_required qcard hf hm).2
  change 8 ≤ (allBad s).card
  by_contra! lt
  have he := cut hf hm (show (allBad s).card ≤ 7 by omega)
  change allBad s = R10.bad s at he
  rw [he] at lt
  have pick : ∃ (sc : Bool) (x : M), x ∈ R10.bad s ∧
      (sc = true → s x = -x) ∧
      (∀ y ∈ R10.bad s, (R10.edge s y).adjugate = R10.edge s y → sc = true) ∧
      (sc = false → Even (R10.bad s).card) := by
    by_cases e : ∃ x ∈ R10.bad s, (R10.edge s x).adjugate = R10.edge s x
    · obtain ⟨x,h,t⟩ := e
      exact ⟨true,x,h,fun _ => scalarStep hs hp h t,fun _ _ _ => rfl,by simp⟩
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < (R10.bad s).card by omega)
    refine ⟨false,x,h,by simp,fun y hy t => (e ⟨y,hy,t⟩).elim,fun _ => ?_⟩
    have eq : R10.other s = (R10.bad s).image (R10.edge s) := by
      ext u
      rw [R10.other_mem]
      refine and_iff_left_of_imp ?_
      intro hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact fun t => e ⟨v,hv,t⟩
    have q := R10.other_even hp
    rw [eq,card_image_of_injective _ hp.1] at q
    exact q
  obtain ⟨sc,x,hx,hneg,hc,ev⟩ := pick
  let z := if sc then s x else x
  have hz' : z ∈ R10.bad s := by
    unfold z
    split
    · exact R10.bad_closed hs hp hx
    · exact hx
  have u := R10.bad_closed hs hp hz'
  have v := R10.bad_closed hs hp u
  have dx := (R10.bad_mem.mp hx).1
  have db := det_inv dx
  obtain ⟨a,da,ab⟩ := representatives
    (show (s z * x⁻¹).det ≠ 0 by rw [det_mul];exact mul_ne_zero (R10.bad_mem.mp u).1 db)
    (show (s (s z) * x⁻¹).det ≠ 0 by rw [det_mul];exact mul_ne_zero (R10.bad_mem.mp v).1 db)
  have d := makeLaw da db hs hp hd he hz sc hc
  have m : (graph a x⁻¹ s).card = (R10.bad s).card :=
    card_image_of_injective _ (arc_inj da db)
  refine d.exclude ab ?_ (by rw [m];exact lo) (by rw [m];omega) (by rw [m];exact ev)
  let c := fun t => idn (move a x⁻¹ t)
  have step : ∀ t ∈ R10.bad s, (c t,c (s t)) ∈ graph a x⁻¹ s :=
    fun t e => mem_image_of_mem (arc a x⁻¹ s) e
  have one : c x = 28 := by
    rw [show c x = idn (conj a (x*x⁻¹)) from rfl,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dx),cj_one da,id_one]
  change (seed sc (c (s z)) (c (s (s z)))).toFinset ⊆ graph a x⁻¹ s
  have w := step x hx
  rw [one] at w
  have u1 := step z hz'
  have u2 := step (s z) u
  cases sc
  · change (seed false (c (s x)) (c (s (s x)))).toFinset ⊆ _
    simp only [seed,Bool.false_eq_true,if_false,List.toFinset_cons,List.toFinset_nil,
      insert_subset_iff,empty_subset,and_true]
    exact ⟨u2,w⟩
  · have neg : c (s x) = 56 := by
      rw [hneg rfl]
      unfold c move
      rw [neg_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dx),conj,mul_neg,neg_mul,mul_one,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr da),id_neg]
    have cz : c z = 56 := neg
    rw [cz] at u1
    rw [neg] at w
    simp only [seed,if_true,List.toFinset_cons,List.toFinset_nil,insert_subset_iff,empty_subset,and_true]
    exact ⟨u2,u1,w⟩

noncomputable def step (x : T) : T :=
  let v := lookup values x
  (v.2.2.2,-v.2.1,-v.2.2.1,v.1)

theorem attained : (total A1.f).card = 8 := by
  let p := fun x : M => if (A1.f (A1.f x).adjugate).adjugate ≠ x then 1 else (0 : ℕ)
  let b := fun i : Fin 81 => if step (step (readCode i.val)) ≠ readCode i.val then 1 else (0 : ℕ)
  have eq (x : M) : coord (A1.f x).adjugate = step (coord x) := by rw [adjugate_fin_two];rfl
  have h : ∑ i, b i = 8 := by rw [← List.sum_ofFn];unfold b;decide +kernel
  have t : (∑ i, b i) = ∑ x, p x := by
    apply Fintype.sum_equiv code.symm
    intro i
    unfold p b
    refine if_congr ?_ rfl rfl
    exact (show _ ↔ coord (A1.f (A1.f (code.symm i)).adjugate).adjugate ≠ coord (code.symm i) by
      rw [eq,eq];rfl).trans coord.injective.ne_iff
  rw [t] at h
  unfold p at h
  rw [Finset.sum_boole] at h
  exact h

theorem sharp :
    (∀ F : M → M, Bijective F → Bijective (fun x => x + F x) →
      Bijective (fun x => x * F x) → 8 ≤ (total F).card) ∧
    (∃ F : M → M, Bijective F ∧ Bijective (fun x => x + F x) ∧
      Bijective (fun x => x * F x) ∧ (total F).card = 8) :=
  ⟨lower, A1.f,A1.f_spec.1,A1.f_spec.2.1,A1.f_spec.2.2,attained⟩

end
end Eight
