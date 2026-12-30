import Minimum
import Peel

open Matrix Function Finset
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
abbrev Mat19 := Matrix (Fin 2) (Fin 2) (ZMod 19)
example : Simultaneous.HasBoth Mat19 := Sharp.simultaneous
example : ∀ a : ZMod 19, a ∈ Nineteen.H ↔ a ≠ 0 ∧ ∃ b : ZMod 19, b*b = a := by
  decide +kernel
example : ∃ f : Mat19 → Mat19,
    (∀ a ∈ ({1,4,5,6,7,9,11,16,17} : Finset (ZMod 19)), ∀ X, f (a • X) = a • f X) ∧
    Bijective f ∧ Bijective (fun X => X*f X) ∧ Bijective (fun X => X+f X) ∧
    ((univ.filter fun X : Mat19 => X.det ≠ 0).filter fun X => (f (f X).adjugate).adjugate ≠ X).card = 36 ∧
    (univ.filter fun X : Mat19 => (f (f X).adjugate).adjugate ≠ X).card = 54 ∧
    (univ.filter fun X : Mat19 => X.det = 0 ∧ (X+f X).det ≠ 0).card = 180 := ⟨Sharp.F, Sharp.joint⟩
example : ∀ f : Mat19 → Mat19, Bijective f → Bijective (fun X => X*f X) →
    180 ≤ (univ.filter fun X : Mat19 => X.det = 0 ∧ (X+f X).det ≠ 0).card := Sharp.crossing_lower

#print Simultaneous.HasBoth
#print R10.sigma
#print R10.gl
#print R10.bad
#print Nineteen.H
#print Nineteen.fn
#print Nineteen.read
#print Sharp.F
#print Sharp.ok
#print Projective.legal
#print Projective.good
#check Sharp.joint
#check Nineteen.required
#check Sharp.crossing_lower
#check Projective.templates
#check Prescribed.inject
#check Prescribed.avoid
#print axioms Sharp.joint
#print axioms Sharp.simultaneous
#print axioms Nineteen.required
#print axioms Sharp.crossing_lower
#print axioms Projective.templates
#print axioms Prescribed.inject
#print axioms Prescribed.avoid
