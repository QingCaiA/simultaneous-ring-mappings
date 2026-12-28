
import Book
import Balance

namespace Eight
open A1 Matrix Function Finset
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 3500

variable {a b : M} {s : M → M}

theorem det_inv {x : M} (hx : x.det ≠ 0) : x⁻¹.det ≠ 0 := by
  have u := congrArg Matrix.det (mul_nonsing_inv x (isUnit_iff_ne_zero.mpr hx))
  rw [det_mul,det_one] at u
  exact right_ne_zero_of_mul (u ▸ one_ne_zero : x.det * x⁻¹.det ≠ 0)

theorem cj_inj (ha : a.det ≠ 0) : Injective (conj a) :=
  fun _ _ e => (R10.unit ha).mul_left_cancel ((R10.unit (det_inv ha)).mul_right_cancel e)
theorem cj_one (ha : a.det ≠ 0) : conj a 1 = 1 := by
  rw [conj,mul_one,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]
theorem cj_smul (t : K) (u : M) : conj a (t • u) = t • conj a u := by
  rw [conj,conj,Matrix.mul_smul, Matrix.smul_mul]
theorem cj_add (u v : M) : conj a (u+v) = conj a u + conj a v := by
  simp only [conj,mul_add,add_mul]
theorem cj_mul (ha : a.det ≠ 0) (u v : M) : conj a (u*v) = conj a u * conj a v := by
  unfold conj
  rw [← mul_assoc,← mul_assoc, ← mul_assoc (a*u*a⁻¹) a v, mul_assoc (a*u) a⁻¹ a,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),mul_one,mul_assoc a u v]
theorem cj_det (ha : a.det ≠ 0) (u : M) : (conj a u).det = u.det := by
  have h := congrArg Matrix.det (mul_nonsing_inv a (isUnit_iff_ne_zero.mpr ha))
  rw [det_mul,det_one] at h
  rw [conj,det_mul,det_mul,mul_comm a.det, mul_assoc,h,mul_one]
theorem cj_j (ha : a.det ≠ 0) (u : M) : (conj a u).adjugate = conj a u.adjugate := by
  rw [conj_def ha,conj_def ha,mul_adjugate,Matrix.smul_mul,Matrix.smul_mul,one_mul,one_mul,
    R10.js,adjugate_mul_distrib,adjugate_mul_distrib,R10.jj,mul_assoc]

noncomputable def move (a b x : M) := conj a (x*b)
noncomputable def actP (a b u : M) := b.det • conj a u
noncomputable def arc (a b : M) (s : M → M) (x : M) : Arc :=
  (idn (move a b x),idn (move a b (s x)))
noncomputable def graph (a b : M) (s : M → M) := (R10.bad s).image (arc a b s)
noncomputable def actS (h x y : M) := x*h + (y*h).adjugate

theorem mov_inj (ha : a.det ≠ 0) (hb : b.det ≠ 0) : Injective (move a b) :=
  fun _ _ e => (R10.unit hb).mul_right_cancel (cj_inj ha e)
theorem mov_det (ha : a.det ≠ 0) (x : M) : (move a b x).det = x.det*b.det := by
  rw [move,cj_det ha,det_mul]
theorem act_inj (ha : a.det ≠ 0) (hb : b.det ≠ 0) : Injective (actP a b) := by
  intro u v h
  apply cj_inj ha
  have e := congrArg (fun y : M => b.det • y) h
  simpa only [actP,smul_smul,unit_sq _ hb,one_smul] using e
theorem act_j (ha : a.det ≠ 0) (u : M) : (actP a b u).adjugate = actP a b u.adjugate := by
  rw [actP,actP,R10.js,cj_j ha]
theorem mov_prod (ha : a.det ≠ 0) (x y : M) :
    move a b x * (move a b y).adjugate = actP a b (x*y.adjugate) := by
  rw [move,move,cj_j ha,← cj_mul ha,adjugate_mul_distrib,← mul_assoc,mul_assoc x b b.adjugate,
    mul_adjugate, Matrix.mul_smul,mul_one, Matrix.smul_mul,cj_smul,actP]
theorem mov_rev (ha : a.det ≠ 0) (x y : M) :
    (move a b y).adjugate * move a b x = conj a (b.adjugate*(y.adjugate*x)*b) := by
  rw [move,move,cj_j ha,← cj_mul ha,adjugate_mul_distrib]
  simp only [mul_assoc]
theorem mov_sum (ha : a.det ≠ 0) (hb : b.det ≠ 0) (x y : M) :
    actS (conj a b⁻¹) (move a b x) (move a b y) = conj a (x+y.adjugate) := by
  simp only [actS,move,← cj_mul ha, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),
    mul_one,cj_j ha,cj_add]
theorem mov_rsum (ha : a.det ≠ 0) (hs : Bijective s)
    (hp : Bijective (R10.edge s)) (hd : Bijective (fun x => x + (s x).adjugate))
    (he : allBad s = R10.bad s) :
    (∑ x ∈ R10.bad s,(move a b (s x)).adjugate * move a b x).adjugate =
      ∑ x ∈ R10.bad s,(move a b (s x)).adjugate * move a b x := by
  have z := R10.jfix qodd (reverse_sum hs hp hd he)
  simp only [mov_rev ha,conj,← Finset.sum_mul,← Finset.mul_sum]
  rw [z,Matrix.mul_smul,mul_one,Matrix.smul_mul,adjugate_mul,Matrix.mul_smul,
    Matrix.mul_smul,mul_one,Matrix.smul_mul,Matrix.smul_mul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),R10.js,R10.ji]

theorem arc_inj (ha : a.det ≠ 0) (hb : b.det ≠ 0) : Injective (arc a b s) :=
  fun _ _ e => mov_inj ha hb (inj (congrArg Prod.fst e))
theorem arc_P (ha : a.det ≠ 0) (s : M → M) (x : M) :
    pr (arc a b s x) = idn (actP a b (R10.edge s x)) := by
  rw [R10.edge,← mov_prod ha,id_p];rfl
theorem arc_R (a b : M) (s : M → M) (x : M) :
    rv (arc a b s x) = idn ((move a b (s x)).adjugate * move a b x) := by
  rw [id_mul,id_j]; rfl
theorem arc_S (ha : a.det ≠ 0) (hb : b.det ≠ 0) (s : M → M) (x : M) :
    sm (idn (conj a b⁻¹)) (arc a b s x) = idn (conj a (x+(s x).adjugate)) := by
  rw [← mov_sum ha hb,actS,id_add,id_j,id_mul,id_mul];rfl

end
end Eight
