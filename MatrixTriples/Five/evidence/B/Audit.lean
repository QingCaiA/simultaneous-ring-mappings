import Blocks
#check FullFive.simultaneous
#print axioms FullFive.simultaneous
#check FullFive.witness
#print axioms FullFive.witness
#check FullFive.function_perm
#print axioms FullFive.function_perm
#check FullFive.product_perm
#print axioms FullFive.product_perm
#check FullFive.sum_perm
#print axioms FullFive.sum_perm
#check FullFive.pairing
#print axioms FullFive.pairing
#check FullFive.size
#print axioms FullFive.size
#check FullFive.optimum
#print axioms FullFive.optimum
#check FullFive.agreement
#print axioms FullFive.agreement
#check FullFive.distance
#print axioms FullFive.distance
#check Blocks.joint
#print axioms Blocks.joint
#check Blocks.inputs
#print axioms Blocks.inputs
#check Blocks.rows
#print axioms Blocks.rows
#check Blocks.conjugation
#print axioms Blocks.conjugation
#check Shear.lower
#print axioms Shear.lower
#check Shear.no_pair
#print axioms Shear.no_pair
#check Shear.singular_fixed
#print axioms Shear.singular_fixed
#check R10.layers
#print axioms R10.layers
#check Improved.achieved
#print axioms Improved.achieved
#check Improved.invert
#print axioms Improved.invert
#check Improved.spec
#print axioms Improved.spec
#check Improved.digits
#print axioms Improved.digits
#check Improved.prod_eq
#print axioms Improved.prod_eq
#check Improved.adj_eq
#print axioms Improved.adj_eq
#check Frozen.peel
#print axioms Frozen.peel
#check Frozen.touch
#print axioms Frozen.touch
#check Frozen.duplicates
#print axioms Frozen.duplicates
#check Frozen.size
#print axioms Frozen.size
#check Frozen.blocked
#print axioms Frozen.blocked
#check Frozen.rigid
#print axioms Frozen.rigid
#check Frozen.sharp
#print axioms Frozen.sharp
#print FullFive.F
#print FullFive.value
#print FullFive.code
#print FullFive.partner
#print Blocks.expand
#print Blocks.input
#print Blocks.output
#print Blocks.spin
#print Shear.turn
#print Shear.breaks
#print Improved.f
#print Improved.ft
#print Improved.en
#print Improved.mat
#print Improved.num
#print Improved.vec
#print Improved.mulT
#print Improved.adjT
#print Improved.rd
#print Improved.test
#print Improved.K
#print Improved.M
#print R10.M
#print Frozen.inside
#print Frozen.sameSum
#print Frozen.check
#print Frozen.pick
#print Frozen.side
#print Frozen.row
open Function
example : ∃ F : Matrix (Fin 2) (Fin 2) (ZMod 5) → Matrix (Fin 2) (Fin 2) (ZMod 5), Bijective F ∧ Bijective (fun X => X * F X) ∧ Bijective (fun X => X + F X) := FullFive.simultaneous
