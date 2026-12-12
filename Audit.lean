import Simultaneous
import Lean

open Lean

set_option pp.funBinderTypes true
#print Simultaneous.HasBoth
#print Simultaneous.Works
#print Simultaneous.Allowed
#print Simultaneous.FieldProduct
#print Simultaneous.TwoSided
#print Simultaneous.NonzeroIdeal
#print Simultaneous.MinimalIdeal
#print Simultaneous.remainder
#print Simultaneous.signedCount
#print Simultaneous.NoMultiplier
#print Simultaneous.K4
#print Simultaneous.Mat4
#print Simultaneous.matrixPermutation

-- Applications.lean
#check Simultaneous.scalar_search
#print axioms Simultaneous.scalar_search
#check Simultaneous.minimal_count_iff
#print axioms Simultaneous.minimal_count_iff
#check Simultaneous.no_multiplier
#print axioms Simultaneous.no_multiplier
#check Simultaneous.matrix_powers
#print axioms Simultaneous.matrix_powers
#check Simultaneous.mat4_no_multiplier
#print axioms Simultaneous.mat4_no_multiplier

-- Basic.lean

-- Classification.lean
#check Simultaneous.nonunital_iff
#print axioms Simultaneous.nonunital_iff

-- Count.lean
#check Simultaneous.count_formula
#print axioms Simultaneous.count_formula
#check Simultaneous.hasBoth_iff_signedCount_ne_zero
#print axioms Simultaneous.hasBoth_iff_signedCount_ne_zero

-- Fields.lean
#check Simultaneous.field_obstruction
#print axioms Simultaneous.field_obstruction
#check Simultaneous.axis
#print axioms Simultaneous.axis
#check Simultaneous.transfer_mul
#print axioms Simultaneous.transfer_mul

-- Ideals.lean
#check Simultaneous.change_ring
#print axioms Simultaneous.change_ring
#check Simultaneous.product
#print axioms Simultaneous.product
#check Simultaneous.restrict_ideal
#print axioms Simultaneous.restrict_ideal
#check Simultaneous.split_ideal
#print axioms Simultaneous.split_ideal
#check Simultaneous.minimal_iff
#print axioms Simultaneous.minimal_iff

-- Matrix.lean
#check Simultaneous.k4_card
#print axioms Simultaneous.k4_card
#check Simultaneous.mat4_noncommutative
#print axioms Simultaneous.mat4_noncommutative
#check Simultaneous.mat4_card
#print axioms Simultaneous.mat4_card
#check Simultaneous.mat4_square_zero
#print axioms Simultaneous.mat4_square_zero
#check Simultaneous.matrixPermutation_spec
#print axioms Simultaneous.matrixPermutation_spec
#check Simultaneous.mat4_hasBoth
#print axioms Simultaneous.mat4_hasBoth

-- Regular.lean
#check Simultaneous.regularity
#print axioms Simultaneous.regularity

-- Split.lean
#check Simultaneous.ideal_identity_central
#print axioms Simultaneous.ideal_identity_central
#check Simultaneous.regularity_noncomm
#print axioms Simultaneous.regularity_noncomm

-- Support.lean
#check Simultaneous.invariant
#print axioms Simultaneous.invariant
#check Simultaneous.ideal_invariance
#print axioms Simultaneous.ideal_invariance
#check Simultaneous.form_divisibility
#print axioms Simultaneous.form_divisibility

-- Weighted.lean
#check Simultaneous.obstruction
#print axioms Simultaneous.obstruction
#check Simultaneous.allowed_at_one
#print axioms Simultaneous.allowed_at_one
#check Simultaneous.scalar_works
#print axioms Simultaneous.scalar_works
#check Simultaneous.scalar_replacement
#print axioms Simultaneous.scalar_replacement
#check Simultaneous.forms_iff
#print axioms Simultaneous.forms_iff
#check Simultaneous.both_iff
#print axioms Simultaneous.both_iff

run_cmd do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Simultaneous).isPrefixOf name then
      for n in data.constNames do names := names.insert n
  if names.size == 0 then throwError "No local declarations"
  let visit : CollectAxioms.M Unit := names.toArray.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo m!"PASS transitive axiom audit for {names.size} declarations, union {state.axioms}"
