import Accepted
#check Eleven.complete
#print axioms Eleven.complete
#check Eleven.tight
#print axioms Eleven.tight
#check Eleven.sharp
#print axioms Eleven.sharp
#check Eleven.two_witnesses
#print axioms Eleven.two_witnesses
#check Eleven.classes
#print axioms Eleven.classes
#check Eleven.required
#print axioms Eleven.required
#check Eleven.spec
#print axioms Eleven.spec
#check Eleven.invert
#print axioms Eleven.invert
#check Eleven.digits
#print axioms Eleven.digits
#check Eleven.undo
#print axioms Eleven.undo
#check Eleven.prod_eq
#print axioms Eleven.prod_eq
#check Eleven.det_eq
#print axioms Eleven.det_eq
#check Eleven.adj_eq
#print axioms Eleven.adj_eq
#check Eleven.homog
#print axioms Eleven.homog
#check Eleven.regular
#print axioms Eleven.regular
#check Eleven.cardH
#print axioms Eleven.cardH
#check ScalarOrbit.lower
#print axioms ScalarOrbit.lower
#check ScalarOrbit.noncommuting
#print axioms ScalarOrbit.noncommuting
#check ScalarOrbit.compress
#print axioms ScalarOrbit.compress
#check R10.four_required
#print axioms R10.four_required
#check R10.layers
#print axioms R10.layers
#check Record.simultaneous
#print axioms Record.simultaneous
#check Record.homogeneous
#print axioms Record.homogeneous
#check Record.function_perm
#print axioms Record.function_perm
#check Record.product_perm
#print axioms Record.product_perm
#check Record.sum_perm
#print axioms Record.sum_perm
#check Record.counts
#print axioms Record.counts
#check Record.twice_eq
#print axioms Record.twice_eq
#check Record.checked
#print axioms Record.checked
#check Repair.simultaneous
#print axioms Repair.simultaneous
#check Repair.homogeneous
#print axioms Repair.homogeneous
#check Repair.function_perm
#print axioms Repair.function_perm
#check Repair.product_perm
#print axioms Repair.product_perm
#check Repair.sum_perm
#print axioms Repair.sum_perm
#check Repair.checked
#print axioms Repair.checked
#print Simultaneous.HasBoth
#print R10.M
#print R10.sigma
#print R10.bad
#print R10.gl
#print ScalarOrbit.Homog
#print ScalarOrbit.Triple
#print Eleven.H
#print Eleven.M
#print Eleven.K
#print Eleven.rd
#print Eleven.en
#print Eleven.mat
#print Eleven.num
#print Eleven.vec
#print Eleven.test
#print Eleven.mulT
#print Eleven.adjT
#print Record.F
#print Record.value
#print Record.ok
#print Record.allBad
#print Record.twice
#print Record.partner
#print Record.E
#print Record.G
#print Repair.F
#print Repair.value
#print Repair.ok

open Function Finset
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 11)
example : Simultaneous.HasBoth Mat := Eleven.complete
example : Simultaneous.HasBoth Mat := Repair.simultaneous
example : ∃ f : Mat → Mat,
    (∀ a ∈ ({1,3,4,5,9} : Finset (ZMod 11)), ∀ x, f (a • x) = a • f x) ∧
    Bijective f ∧ Bijective (fun x => x * f x) ∧ Bijective (fun x => x + f x) ∧
    ((Finset.univ : Finset Mat).filter fun x => x.det ≠ 0 ∧ (f ((f x).adjugate)).adjugate ≠ x).card = 20 ∧
    ((Finset.univ : Finset Mat).filter fun x => (f ((f x).adjugate)).adjugate ≠ x).card = 30 := by
  simpa only [R10.bad,R10.gl,filter_filter,R10.sigma] using Eleven.sharp.2
example : ∀ f : Mat → Mat, (∀ a ∈ ({1,3,4,5,9} : Finset (ZMod 11)), ∀ x, f (a • x) = a • f x) →
    Bijective f → Bijective (fun x => x * f x) →
    20 ≤ ((Finset.univ : Finset Mat).filter fun x => x.det ≠ 0 ∧ (f ((f x).adjugate)).adjugate ≠ x).card := by
  simpa only [R10.bad,R10.gl,filter_filter,R10.sigma] using Eleven.sharp.1
