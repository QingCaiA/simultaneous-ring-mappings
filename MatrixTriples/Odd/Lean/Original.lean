import Mathlib.Algebra.Ring.Defs
import Mathlib.Logic.Function.Basic

namespace Simultaneous

/-- The same permutation must work for both basic operations. -/
def HasBoth (R : Type*) [Add R] [Mul R] : Prop :=
  ∃ f : R → R, Function.Bijective f ∧ Function.Bijective (fun x => x + f x) ∧
    Function.Bijective (fun x => x * f x)

end Simultaneous
