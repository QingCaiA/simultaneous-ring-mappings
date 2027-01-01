import OddPart
import Adjust

namespace Return
open Function Joint Matrix
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2400000

abbrev V (K : Type*) := Fin 2 → K
noncomputable def wedge (v w : V K) := v 0 * w 1 - v 1 * w 0
noncomputable def lineMat (v w : V K) : M K :=
  !![-v 0 * w 1, v 0 * w 0; -v 1 * w 1, v 1 * w 0]

theorem adjLine (v w : V K) : (lineMat v w).adjugate = -lineMat w v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lineMat,Matrix.adjugate_fin_two] <;> ring

theorem rankProduct (i j k l : V K) (a b : K) :
    prodC (a • lineMat i j) (b • lineMat k l) =
      (-a*b*wedge j l) • lineMat i k := by
  rw [prodC,scale_adj,adjLine]
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [lineMat,wedge,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem rankSum (i j k l : V K) (a b : K) :
    (sumC (a • lineMat i j) (b • lineMat k l)).det =
      -a*b*wedge i l*wedge j k := by
  rw [sumC,scale_adj,adjLine]
  simp [Matrix.det_fin_two,lineMat,wedge]
  ring

theorem rankDirections (i j k l : V K) (a b : K) :
    let S := sumC (a • lineMat i j) (b • lineMat k l)
    S *ᵥ k = (a * wedge j k) • i ∧
      S *ᵥ j = (b * wedge j k) • l := by
  dsimp only [sumC]
  rw [scale_adj,adjLine]
  constructor <;> ext t <;> fin_cases t <;>
    simp [lineMat,wedge,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem noNeg [NeZero (2:K)] (F : M K → M K)
    (inj : Injective (fun X => X * F X)) :
    F (-1) ≠ -F 1 := by
  intro bad
  have e : (-1:M K) = 1 := inj (by simp [bad])
  have h : (-1:K) = 1 := by simpa using congrArg (fun A : M K => A 0 0) e
  have hh : (2:K) = 0 := by calc
    (2:K) = 1+1 := one_add_one_eq_two.symm
    _ = -1 + 1 := congrArg (fun a : K => a + 1) h.symm
    _ = 0 := neg_add_cancel 1
  exact two_ne_zero hh

theorem question :
    Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) K) ↔
    ∃ F : M K → M K, Bijective F ∧
      Bijective (fun X => X * F X) ∧ Bijective (fun X => X + F X) := by
  unfold Simultaneous.HasBoth
  constructor <;> rintro ⟨F,f,u,v⟩ <;> exact ⟨F,f,v,u⟩

end
end Return


