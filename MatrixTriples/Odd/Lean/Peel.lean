import R10Core
open R10 Matrix Finset
namespace Prescribed
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 720000

theorem identity (S X : M K) (t : K) (h : X.trace = t) :
    X * (S-X) * (S-t • (1 : M K)).adjugate =
    (S-t • (1 : M K)).det • X + X.det • (S-t • (1 : M K)).adjugate := by
  have r : S-X = S-t • (1 : M K) + X.adjugate := by
    rw [← h, ← R10.trI, sub_add_eq_sub_sub, sub_add_cancel]
  rw [r,mul_add,add_mul,Matrix.mul_adjugate,mul_assoc,Matrix.mul_adjugate,
      Matrix.mul_smul,mul_one,Matrix.smul_mul,one_mul]

theorem inject (S : M K) (t : K)
    (d : (S-t • (1 : M K)).det ≠ 0) (r : S.trace ≠ t+t) :
    Set.InjOn (fun X : M K => X * (S-X)) {X | X.trace = t} := by
  intro X h Y k e
  change X.trace = t at h
  change Y.trace = t at k
  change X * (S-X) = Y * (S-Y) at e
  let D := S-t • (1 : M K)
  have f : D.det • X + X.det • D.adjugate = D.det • Y + Y.det • D.adjugate :=
    (identity S X t h).symm.trans ((congrArg (fun A => A * D.adjugate) e).trans (identity S Y t k))
  have u : D.adjugate.trace ≠ 0 := by
    have w : D.adjugate.trace = S.trace - (t+t) := by
      simp [D,Matrix.adjugate_fin_two,Matrix.trace,Fin.sum_univ_two]
      ring
    exact w.symm ▸ sub_ne_zero.mpr r
  have g := congrArg Matrix.trace f
  simp only [trace_add,trace_smul,h,k,smul_eq_mul] at g
  have a : X.det = Y.det := mul_right_cancel₀ u (add_left_cancel g)
  rw [a] at f
  exact (smul_right_injective (M K) d) (add_right_cancel f)

theorem avoid (S : M K) (t : K)
    (d : (S-t • (1 : M K)).det ≠ 0) (r : S.trace ≠ t+t)
    (A B T P : Finset (M K)) (h : ∀ X ∈ A, X.trace = t)
    (room : B.card+T.card+P.card < A.card) :
    ∃ X ∈ A, X ∉ B ∧ (S-X).adjugate ∉ T ∧ X*(S-X) ∉ P := by
  let C := A.filter fun X => (S-X).adjugate ∈ T
  let E := A.filter fun X => X*(S-X) ∈ P
  have hc : C.card ≤ T.card := by
    refine card_le_card_of_injOn (fun X => (S-X).adjugate)
      (fun X hx => (mem_filter.mp hx).2) ?_
    intro X _ Y _ e
    have z := congrArg Matrix.adjugate e
    rw [R10.jj,R10.jj] at z
    simpa using (congrArg (fun R => S-R) z)
  have he : E.card ≤ P.card := by
    refine card_le_card_of_injOn (fun X => X*(S-X))
      (fun X hx => (mem_filter.mp hx).2) ?_
    intro X hx Y hy e
    exact inject S t d r (h X (mem_filter.mp hx).1) (h Y (mem_filter.mp hy).1) e
  have v := card_union_le (B ∪ C) E
  have w := card_union_le B C
  have room' : (B ∪ C ∪ E).card < A.card := by omega
  have ns : ¬ (∀ X ∈ A, X ∈ B ∪ C ∪ E) :=
    fun u => (not_le_of_gt room') (card_le_card (fun {_} h => u _ h))
  obtain ⟨X,n⟩ := not_forall.mp ns
  obtain ⟨hx,g⟩ := _root_.not_imp.mp n
  exact ⟨X,hx,fun hb => g (mem_union_left _ (mem_union_left _ hb)),
    fun cc => g (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,cc⟩))),
    fun ee => g (mem_union_right _ (mem_filter.mpr ⟨hx,ee⟩))⟩
end
end Prescribed
