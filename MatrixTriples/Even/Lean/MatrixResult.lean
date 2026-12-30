import Quadratic
/- Transfer the twisted multiplication back to ordinary matrix multiplication.
   The two columns are the values of a*x+b*bar(x) at 1 and at the chosen basis root. -/
open Function
namespace Singer
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharP K 2]

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
noncomputable def elt (d r s : K) : M K := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then r else d*s) else (if j = 0 then s else r+s)
namespace Quad
variable {d : K} [ok : Fact (Suitable d)]
abbrev Pair (d : K) := Quad d × Quad d
noncomputable def mat (X : Pair d) : M K := Matrix.of fun i j =>
  if i = 0 then
    (if j = 0 then X.1.a + X.2.a else d*(X.1.b+X.2.b)+X.2.a)
  else (if j = 0 then X.1.b + X.2.b else X.1.a + X.2.a + X.1.b)

theorem mat_inj : Injective (mat (d := d)) := by
  intro X Y h
  have e (i j : Fin 2) : mat X i j = mat Y i j := congrArg (fun Z : M K => Z i j) h
  have a : X.1.a + X.2.a = Y.1.a + Y.2.a := e 0 0
  have b : X.1.b + X.2.b = Y.1.b + Y.2.b := e 1 0
  have c : d*(X.1.b+X.2.b)+X.2.a = d*(Y.1.b+Y.2.b)+Y.2.a := e 0 1
  have f : X.1.a + X.2.a + X.1.b = Y.1.a + Y.2.a + Y.1.b := e 1 1
  rw [b] at c
  rw [a] at f
  have t := add_left_cancel c
  have u := add_left_cancel f
  rw [t] at a
  rw [u] at b
  exact Prod.ext (ext (add_right_cancel a) u) (ext t (add_left_cancel b))

noncomputable def unmat (d : K) (X : M K) : Pair d :=
  let c := X 0 1 - d * X 1 0
  let b := X 1 1 - X 0 0
  (⟨X 0 0 - c,b⟩,⟨c,X 1 0 - b⟩)
theorem mat_unmat (d : K) (X : M K) : mat (unmat d X) = X := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat,unmat]

noncomputable def coord (d : K) [Fact (Suitable d)] : Pair d ≃ M K where
  toFun := mat
  invFun := unmat d
  left_inv _ := mat_inj (mat_unmat _ _)
  right_inv := mat_unmat _

theorem mat_add (X Y : Pair d) : mat (Frame.addPair X Y) = mat X + mat Y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat,Frame.addPair,a_add,b_add] <;> ring
theorem mat_mul (X Y : Pair d) :
    mat ((frame d).mulPair X Y) = mat X * mat Y := by
  have h3 : (3:K) = 1 := by rw [show (3:K)=2+1 by ring,CharTwo.two_eq_zero,zero_add]
  have h4 : (4:K) = 0 := by rw [show (4:K)=2+2 by ring,CharTwo.two_eq_zero,zero_add]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,Frame.mulPair,show (frame d).s = bar from rfl,Matrix.mul_apply,
      Fin.sum_univ_two,a_add,b_add,a_mul,b_mul,abar,bbar] <;>
    ring_nf <;> simp only [CharTwo.two_eq_zero,h3,h4,mul_one,mul_zero,zero_mul,add_zero,zero_add]
theorem mat_zero (a : Quad d) : mat (a,0) = elt d a.a a.b := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat,elt,a_zero,b_zero]
theorem mat_one (d : K) [Fact (Suitable d)] : mat (d := d) (1,0) = 1 := by
  rw [mat_zero]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [elt,a_one,b_one,Matrix.one_apply]
theorem mat_smul (k : K) (X : Pair d) :
    mat (Frame.twist (incl k) (incl k) X) = k • mat X := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Frame.twist,mat,a_mul,b_mul,incl] <;> ring

variable [Finite K]
noncomputable def solution (d : K) [Fact (Suitable d)] : M K → M K :=
  (coord d) ∘ (frame d).F ∘ (coord d).symm
theorem eval (X : Pair d) : solution d (mat X) = mat ((frame d).F X) := by
  change (coord d) ((frame d).F ((coord d).symm ((coord d) X))) = _
  rw [Equiv.symm_apply_apply]; rfl
theorem three (d : K) [Fact (Suitable d)] :
    Bijective (solution d) ∧ Bijective (fun X => X + solution d X) ∧
    Bijective (fun X => X * solution d X) := by
  refine ⟨(coord d).bijective.comp ((frame d).F_bij.comp (coord d).symm.bijective),?_,?_⟩
  · have h : (fun X => X + solution d X) =
        (coord d) ∘ (fun Z => Frame.addPair Z ((frame d).F Z)) ∘ (coord d).symm := by
      funext X
      obtain ⟨Z,rfl⟩ := (coord d).surjective X
      simp only [comp_apply,Equiv.symm_apply_apply]
      exact ((congrArg (mat Z + ·) (eval Z)).trans (mat_add _ _).symm)
    rw [h]
    exact (coord d).bijective.comp ((frame d).add_bij.comp (coord d).symm.bijective)
  · have h : (fun X => X * solution d X) =
        (coord d) ∘ (fun Z => (frame d).mulPair Z ((frame d).F Z)) ∘ (coord d).symm := by
      funext X
      obtain ⟨Z,rfl⟩ := (coord d).surjective X
      simp only [comp_apply,Equiv.symm_apply_apply]
      exact ((congrArg (mat Z * ·) (eval Z)).trans (mat_mul _ _).symm)
    rw [h]
    exact (coord d).bijective.comp ((frame d).mul_bij.comp (coord d).symm.bijective)

theorem homogeneous (k : K) (X : M K) :
    solution d (k • X) = k • solution d X := by
  obtain ⟨Z,rfl⟩ := (coord d).surjective X
  change solution d (k • mat Z) = k • solution d (mat Z)
  rw [← mat_smul,eval,eval,← mat_smul]
  exact congrArg mat ((frame d).natural (by
    have q : (frame d).s (incl k) = incl k := by apply ext; exact add_zero _; rfl
    rw [q,sq]) Z)

theorem field_rule (a b : K) : solution d (elt d a b) = d⁻¹ • elt d a b := by
  let A : Quad d := ⟨a,b⟩
  change solution d (elt d A.a A.b) = d⁻¹ • elt d A.a A.b
  rw [← mat_zero,eval,← mat_smul]
  apply congrArg mat
  change (frame d).F (A,0) = _
  simp only [Frame.F,Frame.column,if_true,Frame.twist,mul_zero]
  rfl

theorem sandwich (a b : Quad d) (X : Pair d) :
    mat (a,0) * mat X * mat (b,0) = mat (Frame.twist (a*b) (a*bar b) X) := by
  rw [← mat_mul,← mat_mul]
  apply congrArg mat
  simp [Frame.twist,Frame.mulPair,show (frame d).s = bar from rfl]
  constructor <;> ring

theorem conjugate (a b c e : K) (h : elt d a b * elt d c e = 1) (X : M K) :
    solution d (elt d a b * X * elt d c e) = elt d a b * solution d X * elt d c e := by
  let A : Quad d := ⟨a,b⟩
  let B : Quad d := ⟨c,e⟩
  have ha : elt d a b = mat (A,0) := (mat_zero A).symm
  have hb : elt d c e = mat (B,0) := (mat_zero B).symm
  rw [ha,hb,← mat_mul,← mat_one d] at h
  have m := congrArg Prod.fst (mat_inj h)
  have p : A * B = 1 := by simpa [Frame.mulPair] using m
  obtain ⟨Z,rfl⟩ := (coord d).surjective X
  change solution d (elt d a b * mat Z * elt d c e) = elt d a b * solution d (mat Z) * elt d c e
  rw [ha,hb,sandwich,eval,eval,sandwich]
  apply congrArg mat
  apply (frame d).natural
  change A * (frame d).s B * (frame d).s (A * (frame d).s B) = (A*B)^2
  rw [map_mul,(frame d).ss]
  calc
    _ = (A*B) * (frame d).s (A*B) := by rw [map_mul];ring
    _ = _ := by rw [p,map_one,mul_one,one_pow]
end Quad

theorem joint (K : Type*) [Field K] [CharP K 2] [Fintype K] (big : 2 < Fintype.card K) :
    ∃ d : K, Suitable d ∧ ∃ F : M K → M K,
      (Bijective F ∧ Bijective (fun X => X + F X) ∧ Bijective (fun X => X * F X)) ∧
      (∀ (k : K) X, F (k • X) = k • F X) ∧
      (∀ a b c e : K, elt d a b * elt d c e = 1 → ∀ X,
        F (elt d a b * X * elt d c e) = elt d a b * F X * elt d c e) ∧
      (∀ a b : K, F (elt d a b) = d⁻¹ • elt d a b) := by
  obtain ⟨d,hd⟩ := exists_suitable big
  letI : Fact (Suitable d) := ⟨hd⟩
  exact ⟨d,hd,Quad.solution d,Quad.three d,Quad.homogeneous,Quad.conjugate,Quad.field_rule⟩

theorem simultaneous (K : Type*) [Field K] [CharP K 2] [Fintype K] (big : 2 < Fintype.card K) :
    ∃ F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K,
      Bijective F ∧ Bijective (fun X => X + F X) ∧ Bijective (fun X => X * F X) := by
  obtain ⟨_,_,F,h,_⟩ := joint K big
  exact ⟨F,h⟩

#print axioms simultaneous
#print axioms joint
end
end Singer
