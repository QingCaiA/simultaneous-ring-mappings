import Total
#check TotalSeven.witness
#print axioms TotalSeven.witness
#check TotalSeven.count
#print axioms TotalSeven.count
#check TotalSeven.units
#print axioms TotalSeven.units
#check TotalSeven.bad_codes
#print axioms TotalSeven.bad_codes
#print TotalSeven.total
#print TotalSeven.F
#print TotalSeven.indices
#check Seven.original
#print axioms Seven.original
#check Seven.simultaneous
#print axioms Seven.simultaneous
#check Seven.function_perm
#print axioms Seven.function_perm
#check Seven.product_perm
#print axioms Seven.product_perm
#check Seven.sum_perm
#print axioms Seven.sum_perm
#check Seven.exceptions
#print axioms Seven.exceptions
#check Seven.strata
#print axioms Seven.strata
#check Seven.gl_eq
#print axioms Seven.gl_eq
#check Seven.low_eq
#print axioms Seven.low_eq
#check Seven.sharp
#print axioms Seven.sharp
#check Seven.fixed_data
#print axioms Seven.fixed_data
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
#check R10.rank_lower
#print axioms R10.rank_lower
#check R10.forced
#print axioms R10.forced
#check R10.nonscalar_cross
#print axioms R10.nonscalar_cross
#check R10.opposite_forbidden
#print axioms R10.opposite_forbidden
#check R10.consecutive_forbidden
#print axioms R10.consecutive_forbidden
#check R10.trace_bijection
#print axioms R10.trace_bijection
#check R10.plus_remainder
#print axioms R10.plus_remainder
#check R10.four_required
#print axioms R10.four_required
#check R10.equality_shape
#print axioms R10.equality_shape
#check R10.layers
#print axioms R10.layers
#check OrbitBalance.pair
#print axioms OrbitBalance.pair
#check OrbitBalance.compressed
#print axioms OrbitBalance.compressed
#print Simultaneous.HasBoth
#print Seven.F
#print Seven.ft
#print Seven.sig
#print Seven.test
#print Seven.en
#print Seven.mat
#print Seven.rd
#print Seven.num
#print Seven.vec
#print Seven.decode
#print Seven.mulT
#print Seven.adjT
#print Seven.up
#print Seven.low
#print Seven.K
#print Seven.M
#print R10.bad
#print R10.fixed
#print R10.gl
#print R10.rankOne
#print R10.lowBad
#print R10.sigma
#print R10.plus
#print OrbitBalance.Q
#print OrbitBalance.same
open Function
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
example : Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) (ZMod 7)) := Seven.original
example : ∃ f : Matrix (Fin 2) (Fin 2) (ZMod 7) → Matrix (Fin 2) (Fin 2) (ZMod 7),
  Bijective f ∧ Bijective (fun x => x * f x) ∧ Bijective (fun x => x + f x) ∧
  (R10.bad (R10.sigma f)).card = 4 ∧ (R10.lowBad (R10.sigma f)).card = 4 := Seven.simultaneous
example {K : Type*} [Field K] [Fintype K] [DecidableEq K] {f : R10.M K → R10.M K}
    (h : Fintype.card K % 4 = 3) (a : Bijective f)
    (b : Bijective fun x => x * f x) (c : Bijective fun x => x + f x)
    (d : (R10.bad (R10.sigma f)).card = 4) :
    4 ≤ (R10.lowBad (R10.sigma f)).card := R10.rank_lower h a b c d
