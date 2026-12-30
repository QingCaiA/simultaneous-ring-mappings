import Minimum
#check Crossing.polar
#print axioms Crossing.polar
#check Crossing.nil_zero
#print axioms Crossing.nil_zero
#check Crossing.point
#print axioms Crossing.point
#check Crossing.seed_injective
#print axioms Crossing.seed_injective
#check Crossing.many
#print axioms Crossing.many
#check Crossing.lower
#print axioms Crossing.lower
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
#check R10.layers
#print axioms R10.layers
#check Minimum.joint
#print axioms Minimum.joint
#check Minimum.crossing_lower
#print axioms Minimum.crossing_lower
#check Minimum.cross_count
#print axioms Minimum.cross_count
#check Minimum.simultaneous
#print axioms Minimum.simultaneous
#check Minimum.homogeneous
#print axioms Minimum.homogeneous
#check Minimum.function_perm
#print axioms Minimum.function_perm
#check Minimum.product_perm
#print axioms Minimum.product_perm
#check Minimum.sum_perm
#print axioms Minimum.sum_perm
#check Minimum.counts
#print axioms Minimum.counts
#check Minimum.checked
#print axioms Minimum.checked
#print Simultaneous.HasBoth
#print R10.M
#print R10.sigma
#print R10.bad
#print R10.gl
#print ScalarOrbit.Homog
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
#print Minimum.F
#print Minimum.value
#print Minimum.ok
#print Minimum.allBad
#print Minimum.twice
#print Minimum.partner
#print Minimum.E
#print Minimum.G
#print Minimum.W
#print Crossing.N
#print Crossing.C
#print Crossing.mark
#print Crossing.crossings

open Function Finset
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 11)
example : Simultaneous.HasBoth Mat := Minimum.simultaneous
example : ∀ g : Mat → Mat, Bijective g → Bijective (fun x => x * g x) →
    60 ≤ ((univ : Finset Mat).filter fun x => x.det = 0 ∧ (x+g x).det ≠ 0).card :=
  Minimum.crossing_lower
example : ∃ g : Mat → Mat, (∀ a ∈ ({1,3,4,5,9} : Finset (ZMod 11)), ∀ x, g (a • x) = a • g x) ∧
    Bijective g ∧ Bijective (fun x => x*g x) ∧ Bijective (fun x => x+g x) ∧
    (R10.bad (R10.sigma g)).card = 20 ∧
    ((univ : Finset Mat).filter fun x => (g ((g x).adjugate)).adjugate ≠ x).card = 30 ∧
    ((univ : Finset Mat).filter fun x => x.det = 0 ∧ (x+g x).det ≠ 0).card = 60 :=
  ⟨Minimum.F, Minimum.joint⟩
