import Original
import Criterion
import Boundary

namespace Singer
open Function

/-- This is the original definition with no restriction on the witness. -/
theorem exact_statement (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) K) ↔ 2 < Fintype.card K :=
  even_iff K

theorem homogeneous_classification (K : Type*) [Field K] [Fintype K] :
    (∃ F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K,
       (∀ (r : K) X, F (r • X) = r • F X) ∧ Bijective F ∧
       Bijective (fun X => X + F X) ∧ Bijective (fun X => X * F X)) ↔
    CharP K 2 ∧ 2 < Fintype.card K := scalar_iff K

#print axioms exact_statement
#print axioms homogeneous_classification
#print axioms Frame.criterion
end Singer
