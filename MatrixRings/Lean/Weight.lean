
import Transport
namespace Eight
open A1 Matrix Function Finset
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

noncomputable def W (u : M) : K :=
  if u.adjugate = u then u 0 0 else if idn u < idn u.adjugate then u.det else 1

theorem Wval (u : M) : (W u).val = wt (idn u) := by
  have dig : ∀ v : T, v.1.val = number v / 27 := by decide +kernel
  have w : (u 0 0).val = idn u / 27 := dig (coord u)
  unfold W wt
  rw [← id_j,← id_d]
  by_cases h : u.adjugate = u
  · simpa [h] using w
  have j := (inj.ne h).symm
  simp only [h,if_false,beq_iff_eq,j]
  split
  · rfl
  · exact ZMod.val_one 3

theorem Wfixed {u : M} (e : u.adjugate = u) : W u = u 0 0 := if_pos e
theorem Wpair (u : M) : W u * W u.adjugate = u.det := by
  by_cases e : u.adjugate = u
  · rw [e,Wfixed e]
    have h := congrArg Matrix.det (R10.jfix qodd e)
    simpa [det_smul,sq] using h.symm
  have n := inj.ne e
  rcases lt_or_gt_of_ne n with a|a
  · simp [W,e,Ne.symm e,a,not_lt_of_ge a.le]
  · simp [W,e,Ne.symm e,a,not_lt_of_ge a.le]

variable {s : M → M} {a b : M}

theorem Wtransport (ha : a.det ≠ 0) (u : M) (t : u.adjugate = u) :
    W (actP a b u) = b.det * R10.weight u := by
  rw [R10.jfix qodd t,R10.weight_scalar,actP,cj_smul,cj_one ha,smul_smul,
    Wfixed (R10.ji _)]
  simp

theorem weighted (ha : a.det ≠ 0) (hb : b.det ≠ 0)
    (hs : Bijective s) (hp : Bijective (R10.edge s)) :
    (∏ x ∈ R10.bad s,W (actP a b (R10.edge s x)) * (move a b x).det) = -1 := by
  let P := (R10.bad s).image (R10.edge s)
  let w := fun u : M => W (actP a b u)/(b.det * R10.weight u)
  have d : ∀ u ∈ P, u.det ≠ 0 := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact (R10.edge_gl hp x).mpr (R10.bad_mem.mp hx).1
  have nz : ∀ u ∈ P, b.det * R10.weight u ≠ 0 := fun u h =>
    mul_ne_zero hb (R10.weight_ne qodd (d u h))
  have hw : (∏ u ∈ P,w u) = 1 := by
    refine prod_involution (fun u _ => u.adjugate) ?_ ?_
      (fun _ h => R10.edge_closed hp h) (fun u _ => R10.jj u)
    · intro u hu
      change w u * w u.adjugate = 1
      unfold w
      rw [div_mul_div_comm,← act_j ha,Wpair,mul_mul_mul_comm b.det _ b.det,
        R10.weight_pair qodd,actP,det_smul,cj_det ha,Fintype.card_fin,sq,unit_sq _ hb,
        one_mul,div_self (d _ hu)]
    · intro u hu q e
      apply q
      exact (div_eq_one_iff_eq (nz u hu)).mpr (Wtransport ha u e)
  unfold P at hw
  rw [prod_image hp.1.injOn] at hw
  have hm := R10.master qodd hs hp
  rw [R10.sign_three qcard] at hm
  rw [← one_mul (-1 : K),← hm,← hw,← prod_mul_distrib]
  apply prod_congr rfl
  intro x hx
  have dx := (R10.bad_mem.mp hx).1
  have dw := R10.weight_ne qodd ((R10.edge_gl hp x).mpr dx)
  have ix : x.det⁻¹ = x.det := by
    exact (inv_eq_of_mul_eq_one_right (unit_sq _ dx))
  have ib : b.det⁻¹ = b.det := by
    exact (inv_eq_of_mul_eq_one_right (unit_sq _ hb))
  rw [mov_det ha]
  unfold w
  rw [div_eq_mul_inv,div_eq_mul_inv,_root_.mul_inv_rev,ib,ix]
  calc
    _ = W (actP a b (R10.edge s x)) * (x.det * b.det) *
        ((R10.weight (R10.edge s x))⁻¹ * R10.weight (R10.edge s x)) := by
          rw [inv_mul_cancel₀ dw,mul_one]
    _ = _ := by ac_rfl

theorem residue (l : List ℕ) : ((l.prod : ℕ) : K) = (l.map (fun t : ℕ => (t:K))).prod := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih]
theorem term_value (ha : a.det ≠ 0) (b : M) (s : M → M) (x : M) :
    (term (arc a b s x) : K) = W (actP a b (R10.edge s x)) * (move a b x).det := by
  have e : term (arc a b s x) =
      (W (actP a b (R10.edge s x)) * (move a b x).det).val := by
    rw [term,arc_P ha,ZMod.val_mul,Wval,id_d]; rfl
  rw [e,ZMod.natCast_zmod_val]
theorem term_list (ha : a.det ≠ 0) (hb : b.det ≠ 0)
    (hs : Bijective s) (hp : Bijective (R10.edge s))
    {l : List Arc} (n : l.Nodup) (m : l.toFinset = graph a b s) :
    (l.map term).prod % 3 = 2 := by
  have h : (((l.map term).prod : ℕ) : K) = -1 := by
    rw [residue,List.map_map,← List.prod_toFinset _ n,m,graph,
      prod_image (arc_inj ha hb).injOn]
    simp only [Function.comp_apply,term_value ha,weighted ha hb hs hp]
  have u : (-1:K) = (↑(2 : ℕ):K) := by decide +kernel
  rw [u] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ 3).mp h

end
end Eight
