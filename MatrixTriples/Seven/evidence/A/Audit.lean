import Accepted
#check Seven.sharp
#print axioms Seven.sharp
#check Seven.required
#print axioms Seven.required
#check Seven.simultaneous
#print axioms Seven.simultaneous
#check Seven.function_perm
#print axioms Seven.function_perm
#check Seven.product_perm
#print axioms Seven.product_perm
#check Seven.sum_perm
#print axioms Seven.sum_perm
#check Seven.homogeneous
#print axioms Seven.homogeneous
#check Seven.exact_count
#print axioms Seven.exact_count
#check Seven.upper
#print axioms Seven.upper
#check Seven.classes
#print axioms Seven.classes
#check Seven.fixed_dets
#print axioms Seven.fixed_dets
#check Seven.regular
#print axioms Seven.regular
#check Seven.double
#print axioms Seven.double
#check Seven.invert
#print axioms Seven.invert
#check Seven.spec
#print axioms Seven.spec
#check Seven.digits
#print axioms Seven.digits
#check Seven.prod_eq
#print axioms Seven.prod_eq
#check Seven.adj_eq
#print axioms Seven.adj_eq
#check Seven.det_eq
#print axioms Seven.det_eq
#check R10.four_required
#print axioms R10.four_required
#check R10.layers
#print axioms R10.layers
#check ScalarOrbit.lower
#print axioms ScalarOrbit.lower
#check ScalarOrbit.noncommuting
#print axioms ScalarOrbit.noncommuting
#check ScalarOrbit.cancel
#print axioms ScalarOrbit.cancel
#check ScalarOrbit.separate
#print axioms ScalarOrbit.separate
#check ScalarOrbit.roots
#print axioms ScalarOrbit.roots
#check ScalarOrbit.stable_other
#print axioms ScalarOrbit.stable_other
#check ScalarOrbit.compress
#print axioms ScalarOrbit.compress
#check ScalarOrbit.lift
#print axioms ScalarOrbit.lift
#check ScalarOrbit.criterion
#print axioms ScalarOrbit.criterion
#check ScalarOrbit.product_iff
#print axioms ScalarOrbit.product_iff
#check ScalarOrbit.classify_two
#print axioms ScalarOrbit.classify_two
#check ScalarOrbit.exists_two
#print axioms ScalarOrbit.exists_two
#check ScalarOrbit.exponent
#print axioms ScalarOrbit.exponent
#check ScalarOrbit.unit_solution
#print axioms ScalarOrbit.unit_solution
#check ScalarOrbit.unit_hom
#print axioms ScalarOrbit.unit_hom
#check ScalarOrbit.rank_solution
#print axioms ScalarOrbit.rank_solution
#check ScalarOrbit.scale_rank
#print axioms ScalarOrbit.scale_rank
#check Tight.simultaneous
#print axioms Tight.simultaneous
#check Tight.function_perm
#print axioms Tight.function_perm
#check Tight.product_perm
#print axioms Tight.product_perm
#check Tight.sum_perm
#print axioms Tight.sum_perm
#check Tight.double
#print axioms Tight.double
#check Tight.homogeneous
#print axioms Tight.homogeneous
#check Tight.twice_eq
#print axioms Tight.twice_eq
#check Tight.exceptions
#print axioms Tight.exceptions
#check Seven.tight
#print axioms Seven.tight
#print Simultaneous.HasBoth
#print R10.M
#print R10.sigma
#print R10.bad
#print R10.gl
#print R10.other
#print R10.edge
#print Seven.H
#print Seven.F
#print Seven.value
#print Seven.code
#print Seven.partner
#print Seven.en
#print Seven.mat
#print Seven.num
#print Seven.vec
#print Seven.mulT
#print Seven.adjT
#print Seven.rd
#print Seven.test
#print Seven.K
#print Seven.M
#print ScalarOrbit.Regular
#print ScalarOrbit.Homog
#print ScalarOrbit.Covers
#print ScalarOrbit.Frame
#print ScalarOrbit.Triple
#print ScalarOrbit.unitMap
#print ScalarOrbit.D
#print ScalarOrbit.rankOut
#print ScalarOrbit.dest
#print ScalarOrbit.tag
#print Tight.allBad
#print Tight.F
#print Tight.value
#print Tight.E
#print Tight.G
#print Tight.twice
#print Tight.partner
open Function
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 7)
example : Simultaneous.HasBoth Mat := Seven.simultaneous
example : ∃ f : Mat → Mat, Bijective f ∧ Bijective (fun x => x * f x) ∧ Bijective (fun x => x + f x) := ⟨Seven.F, Seven.function_perm, Seven.product_perm, Seven.sum_perm⟩
example : ∀ f : Mat → Mat, (∀ a ∈ ({1,2,4} : Finset (ZMod 7)), ∀ x, f (a • x) = a • f x) → Bijective f → Bijective (fun x => x * f x) → 12 ≤ (R10.bad (R10.sigma f)).card := Seven.sharp.1
example : ∃ f : Mat → Mat, (∀ a ∈ ({1,2,4} : Finset (ZMod 7)), ∀ x, f (a • x) = a • f x) ∧ Bijective f ∧ Bijective (fun x => x * f x) ∧ Bijective (fun x => x + f x) ∧ (R10.bad (R10.sigma f)).card = 12 := Seven.sharp.2
example : ((Finset.univ : Finset Mat).filter fun x => (Tight.F ((Tight.F x).adjugate)).adjugate ≠ x).card = 18 := Tight.exceptions.1
