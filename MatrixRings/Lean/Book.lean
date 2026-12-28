
import Scanner
import FieldInstance

namespace Eight
open A1 Matrix Finset Function
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem combineAll {l r : List ℕ} {p : ℕ → Bool}
    (a : l.all p = true) (b : r.all p = true) : (l++r).all p = true := by
  rw [List.all_append,a,b];rfl

theorem inj : Injective idn := fun _ _ h => code.injective (Fin.ext h)
theorem id_zero : idn 0 = 0 := rfl
theorem id_one : idn 1 = 28 := rfl
theorem id_neg : idn (-1) = 56 := rfl
theorem id_j (x : M) : idn x.adjugate = jn (idn x) := by
  have h : ∀ v : T, number (v.2.2.2, -v.2.1, -v.2.2.1, v.1) = jn (number v) := by decide +kernel
  rw [adjugate_fin_two]
  exact h (coord x)
theorem id_d (x : M) : x.det.val = dn (idn x) := by
  have h : ∀ v : T, (v.1 * v.2.2.2 - v.2.1 * v.2.2.1).val = dn (number v) := by decide +kernel
  rw [det_fin_two]
  exact h (coord x)
private noncomputable def tab_mul (i : ℕ) := (List.range 81).all (fun j =>
      number (prodT (readCode i) (readCode j)) == mn i j)
private theorem tab_mul_0 : [0,1,2,3,4,5,6,7,8].all tab_mul = true := by decide +kernel
private theorem tab_mul_9 : [9,10,11,12,13,14,15,16,17].all tab_mul = true := by decide +kernel
private theorem tab_mul_18 : [18,19,20,21,22,23,24,25,26].all tab_mul = true := by decide +kernel
private theorem tab_mul_27 : [27,28,29,30,31,32,33,34,35].all tab_mul = true := by decide +kernel
private theorem tab_mul_36 : [36,37,38,39,40,41,42,43,44].all tab_mul = true := by decide +kernel
private theorem tab_mul_45 : [45,46,47,48,49,50,51,52,53].all tab_mul = true := by decide +kernel
private theorem tab_mul_54 : [54,55,56,57,58,59,60,61,62].all tab_mul = true := by decide +kernel
private theorem tab_mul_63 : [63,64,65,66,67,68,69,70,71].all tab_mul = true := by decide +kernel
private theorem tab_mul_72 : [72,73,74,75,76,77,78,79,80].all tab_mul = true := by decide +kernel
private theorem tab_mul_all : (List.range 81).all tab_mul = true := by
  exact combineAll tab_mul_0 (combineAll tab_mul_9 (combineAll tab_mul_18 (combineAll tab_mul_27 (combineAll tab_mul_36 (combineAll tab_mul_45 (combineAll tab_mul_54 (combineAll tab_mul_63 (tab_mul_72))))))))
theorem id_mul (x y : M) : idn (x*y) = mn (idn x) (idn y) := by
  have h := tab_mul_all
  unfold tab_mul at h
  have q := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr
    (code x).isLt)) _ (List.mem_range.mpr (code y).isLt))
  have rd (z : M) : readCode (code z).val = coord z := congrArg coord (code.symm_apply_apply z)
  rw [rd,rd] at q
  change number (coord (x * y)) = _
  rw [coord_prod]
  exact q
private noncomputable def tab_add (i : ℕ) := (List.range 81).all (fun j =>
      number (sumT (readCode i) (readCode j)) == an i j)
private theorem tab_add_0 : [0,1,2,3,4,5,6,7,8].all tab_add = true := by decide +kernel
private theorem tab_add_9 : [9,10,11,12,13,14,15,16,17].all tab_add = true := by decide +kernel
private theorem tab_add_18 : [18,19,20,21,22,23,24,25,26].all tab_add = true := by decide +kernel
private theorem tab_add_27 : [27,28,29,30,31,32,33,34,35].all tab_add = true := by decide +kernel
private theorem tab_add_36 : [36,37,38,39,40,41,42,43,44].all tab_add = true := by decide +kernel
private theorem tab_add_45 : [45,46,47,48,49,50,51,52,53].all tab_add = true := by decide +kernel
private theorem tab_add_54 : [54,55,56,57,58,59,60,61,62].all tab_add = true := by decide +kernel
private theorem tab_add_63 : [63,64,65,66,67,68,69,70,71].all tab_add = true := by decide +kernel
private theorem tab_add_72 : [72,73,74,75,76,77,78,79,80].all tab_add = true := by decide +kernel
private theorem tab_add_all : (List.range 81).all tab_add = true := by
  exact combineAll tab_add_0 (combineAll tab_add_9 (combineAll tab_add_18 (combineAll tab_add_27 (combineAll tab_add_36 (combineAll tab_add_45 (combineAll tab_add_54 (combineAll tab_add_63 (tab_add_72))))))))
theorem id_add (x y : M) : idn (x+y) = an (idn x) (idn y) := by
  have h := tab_add_all
  unfold tab_add at h
  have q := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr
    (code x).isLt)) _ (List.mem_range.mpr (code y).isLt))
  have rd (z : M) : readCode (code z).val = coord z := congrArg coord (code.symm_apply_apply z)
  rw [rd,rd] at q
  change number (coord (x + y)) = _
  rw [coord_sum]
  exact q
theorem id_mem {x : M} (hx : x.det ≠ 0) : idn x ∈ units := by
  have h : ∀ v : T, (v.1 * v.2.2.2 - v.2.1 * v.2.2.1) ≠ 0 → number v ∈ units := by decide +kernel
  rw [det_fin_two] at hx
  exact h (coord x) hx
theorem real_unit {x : ℕ} (h : x ∈ units) : ∃ X : M, X.det ≠ 0 ∧ idn X = x := by
  let v := readCode x
  have b : units.all (fun i =>
    let w := readCode i
    decide (w.1*w.2.2.2-w.2.1*w.2.2.1 ≠ 0 ∧ number w = i)) = true := by decide +kernel
  refine ⟨coord.symm v,?_⟩
  rw [det_fin_two]
  exact of_decide_eq_true (List.all_eq_true.mp b x h)
theorem id_p (x y : M) : idn (x*y.adjugate) = pn (idn x) (idn y) := by
  rw [id_mul,id_j]; rfl
theorem id_jj (x : M) : jn (jn (idn x)) = idn x := by rw [← id_j,← id_j,R10.jj]
theorem id_opposite (x : M) : idn (-x) = neg (idn x) := by
  rw [neg,← id_neg,← id_mul,neg_one_mul]
theorem d_alt (t : K) (h : t ≠ 0) : t = 1 ∨ t = -1 :=
  (show ∀ a : K, a ≠ 0 → a = 1 ∨ a = -1 by decide +kernel) t h
theorem unit_sq (t : K) (h : t ≠ 0) : t*t = 1 := by
  rcases d_alt t h with rfl|rfl <;> simp
theorem unit_trial :
    units.all (fun x => units.all (fun y =>
      (follow x (pn y x) == y) &&
      ((pn x y == pn y x) == ((x == y) || (neg x == y))))) = true := by decide +kernel

noncomputable def conj (a x : M) : M := a * x * a⁻¹

theorem conj_def {a : M} (ha : a.det ≠ 0) (x : M) :
    conj a x = (a*a.adjugate)*(a*x*a.adjugate) := by
  have t : a⁻¹ = a.det • a.adjugate := by
    apply (R10.unit ha).mul_left_cancel
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.mul_smul,mul_adjugate,
      smul_smul,unit_sq _ ha, one_smul]
  rw [conj,t, Matrix.mul_smul, mul_adjugate, Matrix.smul_mul,one_mul]
theorem id_cj {a : M} (ha : a.det ≠ 0) (x : M) :
    idn (conj a x) = cj (idn a) (idn x) := by
  rw [conj_def ha,id_mul,id_p,id_mul,id_mul,id_j]; rfl

private noncomputable def canonRow (i : ℕ) := units.all (fun v =>
      let a := rota i v
      units.contains a && reps.contains (cj a i, cj a v))
private theorem canonRow_0 : [12,13,14,15].all canonRow = true := by decide +kernel
private theorem canonRow_4 : [16,17,21,22].all canonRow = true := by decide +kernel
private theorem canonRow_8 : [23,24,25,26].all canonRow = true := by decide +kernel
private theorem canonRow_12 : [28,29,31,32].all canonRow = true := by decide +kernel
private theorem canonRow_16 : [34,35,37,38].all canonRow = true := by decide +kernel
private theorem canonRow_20 : [39,41,42,43].all canonRow = true := by decide +kernel
private theorem canonRow_24 : [46,47,48,49].all canonRow = true := by decide +kernel
private theorem canonRow_28 : [51,53,55,56].all canonRow = true := by decide +kernel
private theorem canonRow_32 : [58,59,61,62].all canonRow = true := by decide +kernel
private theorem canonRow_36 : [64,65,66,67].all canonRow = true := by decide +kernel
private theorem canonRow_40 : [69,71,73,74].all canonRow = true := by decide +kernel
private theorem canonRow_44 : [75,77,78,79].all canonRow = true := by decide +kernel
private theorem canonRow_all : units.all canonRow = true := by
  exact combineAll canonRow_0 (combineAll canonRow_4 (combineAll canonRow_8 (combineAll canonRow_12 (combineAll canonRow_16 (combineAll canonRow_20 (combineAll canonRow_24 (combineAll canonRow_28 (combineAll canonRow_32 (combineAll canonRow_36 (combineAll canonRow_40 (canonRow_44)))))))))))
theorem representatives {x y : M} (hx : x.det ≠ 0) (hy : y.det ≠ 0) :
    ∃ a : M, a.det ≠ 0 ∧ (idn (conj a x),idn (conj a y)) ∈ reps := by
  have test := canonRow_all
  unfold canonRow at test
  obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp test _ (id_mem hx)) _ (id_mem hy))
  obtain ⟨a,ha,eq⟩ := real_unit (List.contains_iff_mem.mp e)
  refine ⟨a,ha,?_⟩
  rw [id_cj ha,id_cj ha,eq]
  exact List.contains_iff_mem.mp f

end
end Eight
