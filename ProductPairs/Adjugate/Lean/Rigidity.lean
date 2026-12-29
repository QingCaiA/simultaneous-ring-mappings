import SumFive
import Mathlib.Tactic.LinearCombination

open Matrix Function R10
namespace Polar
variable {K : Type*} [Field K]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
structure Pairing (A : M K →ₗ[K] M K) : Prop where
  flip : ∀ X Y, A (X * Y) = A Y * A X
  twice : ∀ X, A (A X) = X
  unit : A 1 = 1
  preserve : ∀ X, (A X).det = X.det

variable {A : M K →ₗ[K] M K} {f : M K → M K} {n : K}
theorem determinant (X : M K) : (1 + X).det = 1 + X.trace + X.det := by
  simp [det_fin_two,Matrix.trace,Fin.sum_univ_two]
  ring
theorem keeps (a : Pairing A) (X : M K) : (A X).trace = X.trace := by
  have e := a.preserve (1+X)
  rw [map_add,a.unit,determinant,determinant,a.preserve] at e
  exact add_left_cancel (add_right_cancel e)

theorem fixed (a : Pairing A) (p : Bijective (fun X => X * f X))
    (s : Involutive (fun X => A (f X))) (Y : M K) (h : A Y = Y) :
    ∃ b : K, b*b = Y.det := by
  obtain ⟨X,e⟩ := p.surjective Y
  change X * f X = Y at e
  have k := congrArg A (s X)
  change A (A (f (A (f X)))) = A X at k
  rw [a.twice] at k
  have z : A (f X) = X := by
    apply p.injective
    change A (f X) * f (A (f X)) = X * f X
    rw [k,← a.flip,e,h]
  have x := congrArg A z
  rw [a.twice] at x
  exact ⟨X.det,by rw [← e,det_mul,x,a.preserve]⟩

theorem singular (a : Pairing A) (p : Bijective (fun X => X * f X))
    (s : Involutive (fun X => A (f X))) (ns : ∀ b : K, b*b ≠ n)
    (X : M K) (d : X.det = 0) : (X * A X).trace = 0 := by
  by_contra bad
  let t := (n-1)/(X*A X).trace
  have z : A (1+t • (X*A X)) = 1+t • (X*A X) := by
    rw [map_add,a.unit,map_smul,a.flip,a.twice]
  obtain ⟨b,e⟩ := fixed a p s _ z
  apply ns b
  rw [e,determinant,trace_smul,smul_eq_mul,det_smul,det_mul,d,zero_mul,mul_zero,add_zero]
  unfold t
  rw [div_mul_cancel₀ _ bad]
  ring

theorem separates (X : M K) (h : ∀ Y : M K, (Y * X).trace = 0) : X = 0 := by
  have a := h !![1,0;0,0]
  have b := h !![0,0;1,0]
  have c := h !![0,1;0,0]
  have d := h !![0,0;0,1]
  simp [Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,Matrix.vecMul,dotProduct] at a b c d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a,b,c,d]

theorem vanish (a : Pairing A) (p : Bijective (fun X => X * f X))
    (s : Involutive (fun X => A (f X))) (ns : ∀ b : K, b*b ≠ n)
    (odd : (2:K) ≠ 0) (X : M K) (d : X.det = 0) : X * A X = 0 := by
  apply separates
  intro Y
  have l := singular a p s ns X d
  have r := singular a p s ns (Y*X) (by rw [det_mul,d,mul_zero])
  have q := singular a p s ns (Y*X+X) (by rw [← one_mul X,← mul_assoc,mul_one,← add_mul,det_mul,d,mul_zero])
  have t := keeps a (Y * X * A X)
  rw [a.flip,a.twice] at t
  rw [map_add,mul_add,add_mul,add_mul,trace_add,trace_add,trace_add,t,l,r] at q
  rw [← mul_assoc]
  apply (mul_eq_zero.mp (show (2:K)*(Y*X*A X).trace=0 by linear_combination q)).resolve_left odd

theorem proj (a : Pairing A) (p : Bijective (fun X => X * f X))
    (s : Involutive (fun X => A (f X))) (ns : ∀ b : K, b*b ≠ n)
    (odd : (2:K) ≠ 0) (X : M K) (d : X.det = 0) (t : X.trace = 1) (h : X*X=X) :
    A X = 1-X := by
  have l := vanish a p s ns odd X d
  have r := vanish a p s ns odd (A X) (by rw [a.preserve,d])
  rw [a.twice] at r
  have z : (X+A X)*(X+A X) = X+A X := by
    rw [mul_add,add_mul,add_mul,h,r,l,← a.flip,h,add_zero,zero_add]
  have tr : (X+A X).trace = 2 := by rw [trace_add,keeps a,t];ring
  have det : (X+A X).det = 1 := by
    let U := X+A X
    have f1 : (U*U).trace + 2*U.det = U.trace*U.trace := by
      simp only [trace,Matrix.diag_apply,det_fin_two,mul_apply,Fin.sum_univ_two]
      ring
    change ((X+A X)*(X+A X)).trace + 2*(X+A X).det = (X+A X).trace*(X+A X).trace at f1
    rw [z,tr] at f1
    apply mul_left_cancel₀ odd
    linear_combination f1
  have e : X+A X = 1 := by
    have g := congrArg (fun Z : M K => (X+A X)⁻¹*Z) z
    dsimp only at g
    rwa [← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [det];exact one_ne_zero)),one_mul] at g
  exact eq_sub_of_add_eq (by rwa [add_comm])
theorem rigid (a : Pairing A) (p : Bijective (fun X => X * f X))
    (s : Involutive (fun X => A (f X))) (ns : ∀ b : K, b*b ≠ n)
    (odd : (2:K) ≠ 0) (X : M K) : A X = X.adjugate := by
  let U : M K := !![1,0;0,0]
  let V : M K := !![0,0;0,1]
  let B : M K := !![1,1;0,0]
  let C : M K := !![1,0;1,0]
  have hu : A U = 1-U := by
    apply proj a p s ns odd
    · simp [U,det_fin_two]
    · simp [U,trace,Fin.sum_univ_two]
    ext i j;fin_cases i <;> fin_cases j <;> simp [U,mul_apply,Fin.sum_univ_two]
  have hv : A V = 1-V := by
    apply proj a p s ns odd
    · simp [V,det_fin_two]
    · simp [V,trace,Fin.sum_univ_two]
    ext i j;fin_cases i <;> fin_cases j <;> simp [V,mul_apply,Fin.sum_univ_two]
  have hb : A B = 1-B := by
    apply proj a p s ns odd
    · simp [B,det_fin_two]
    · simp [B,trace,Fin.sum_univ_two]
    ext i j;fin_cases i <;> fin_cases j <;> simp [B,mul_apply,Fin.sum_univ_two]
  have hc : A C = 1-C := by
    apply proj a p s ns odd
    · simp [C,det_fin_two]
    · simp [C,trace,Fin.sum_univ_two]
    ext i j;fin_cases i <;> fin_cases j <;> simp [C,mul_apply,Fin.sum_univ_two]
  have expand : X = X 0 0 • U + X 1 1 • V + X 0 1 • (B-U) + X 1 0 • (C-U) := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [U,V,B,C]
  conv => lhs; rw [expand]
  simp only [map_add,map_smul,map_sub,hu,hv,hb,hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U,V,B,C,adjugate_fin_two,Matrix.one_apply]

theorem automatic (flip : ∀ X Y, A (X * Y) = A Y * A X)
    (twice : ∀ X, A (A X) = X) (odd : (2:K) ≠ 0) : Pairing A := by
  have unit : A 1 = 1 := by
    have k := flip (A 1) 1
    rw [mul_one,twice,mul_one] at k
    exact k.symm
  refine ⟨flip,twice,unit,?_⟩
  have cycle (X Y : M K) : (A (X*Y-Y*X)).trace = 0 := by
    rw [map_sub,flip,flip,trace_sub,trace_mul_comm,sub_self]
  have tr (X : M K) : (A X).trace = X.trace := by
    let U : M K := !![1,0;0,0]
    let B : M K := !![0,X 0 1; -X 1 0,0]
    let C : M K := !![0,0;X 1 1-X 0 0,0]
    let D : M K := !![0,1;0,0]
    have e : (2:K) • X = X.trace • (1 : M K) +
        (2:K) • (U*B-B*U) + (C*D-D*C) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U,B,C,D,Matrix.one_apply,Matrix.trace,Fin.sum_univ_two,mul_apply] <;> ring
    have y := congrArg (fun T => (A T).trace) e
    dsimp only at y
    rw [map_smul,trace_smul,map_add,trace_add,map_add,trace_add,map_smul,unit,trace_smul,
      map_smul,trace_smul,cycle,cycle,smul_eq_mul,smul_eq_mul,smul_zero,add_zero,add_zero,
      show (1:M K).trace = 2 by simp [trace,Fin.sum_univ_two],mul_comm X.trace] at y
    exact mul_left_cancel₀ odd y
  have sq (Y : M K) : (Y*Y).trace + 2*Y.det = Y.trace*Y.trace := by
    simp only [trace,Matrix.diag_apply,det_fin_two,mul_apply,Fin.sum_univ_two]
    ring
  intro X
  have t := sq (A X)
  rw [← flip,tr,tr,← sq] at t
  exact mul_left_cancel₀ odd (add_left_cancel t)

/-- Over every finite field of characteristic different from two, the
linear anti-involution is forced, even with no sum requirement. -/
theorem uniqueAnti [Fintype K] (odd : (2:K) ≠ 0)
    (flip : ∀ X Y, A (X * Y) = A Y * A X)
    (twice : ∀ X, A (A X) = X) (p : Bijective (fun X => X * f X))
    (s : Involutive (fun X => A (f X))) :
    ∀ X, A X = X.adjugate := by
  have ns : ∃ n : K, ∀ b : K, b*b ≠ n := by
    by_contra no
    push_neg at no
    have sur : Surjective (fun x : K => x*x) := no
    have inj := (Finite.surjective_iff_bijective.mp sur).1
    have e : (1:K) = -1 := inj (by simp)
    exact odd (by linear_combination e)
  obtain ⟨n,h⟩ := ns
  exact rigid (automatic flip twice odd) p s h odd

#print axioms uniqueAnti
#print axioms SumFive.achieved
end Polar
