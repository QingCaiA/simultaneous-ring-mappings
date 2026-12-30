import R10Core
open Matrix Function Finset
namespace OrbitBalance
open R10
variable {K : Type*} [Field K]

noncomputable def Q (x : M K) := x.trace ^ 2 - 2 * x.det

theorem pair (x y : M K) :
    (x + y.adjugate).trace = x.trace + y.trace ∧
    Q (x + y.adjugate) = Q x + Q y + 2 * (x * y.adjugate).trace := by
  have e : ∀ z : M K, z.trace = z 0 0 + z 1 1 := by
    intro z
    simp [Matrix.trace, Fin.sum_univ_two]
  simp only [Q,e, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.adjugate_fin_two]
  constructor <;> simp <;> ring

/-- Each representative may be replaced independently by any matrix
with the same trace and determinant. Each orbit is counted just once. -/
noncomputable def same (x y : M K) : Prop := x.trace = y.trace ∧ x.det = y.det

theorem sameQ {x y : M K} (h : same x y) : Q x = Q y := by rw [Q,Q,h.1,h.2]

theorem compressed {ι : Type*} [Fintype ι] (x y p s : ι → M K)
    (h : ∀ i, ∃ a b : M K, same (x i) a ∧ same (y i) b ∧
      same (p i) (a * b.adjugate) ∧ same (s i) (a + b.adjugate)) :
    (∑ i, (s i).trace) = (∑ i, (x i).trace) + ∑ i, (y i).trace ∧
    (∑ i, Q (s i)) = (∑ i, Q (x i)) + (∑ i, Q (y i)) + 2 * ∑ i, (p i).trace := by
  constructor
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨a,b,u,v,_,w⟩ := h i
    rw [u.1,v.1,w.1,(pair a b).1]
  · rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨a,b,u,v,r,w⟩ := h i
    rw [sameQ u,sameQ v,sameQ w,r.1,(pair a b).2]
#print axioms compressed
end OrbitBalance
