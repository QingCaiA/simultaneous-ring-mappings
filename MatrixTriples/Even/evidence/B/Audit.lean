import Accepted
open Function
#check Singer.exact_statement
#print axioms Singer.exact_statement
#check Singer.homogeneous_classification
#print axioms Singer.homogeneous_classification
#check Singer.joint
#print axioms Singer.joint
#check Singer.simultaneous
#print axioms Singer.simultaneous
#check Singer.even_iff
#print axioms Singer.even_iff
#check Singer.scalar_iff
#print axioms Singer.scalar_iff
#check Singer.Endpoint.no_two
#print axioms Singer.Endpoint.no_two
#check Singer.Endpoint.tables
#print axioms Singer.Endpoint.tables
#check Singer.Quad.three
#print axioms Singer.Quad.three
#check Singer.Quad.homogeneous
#print axioms Singer.Quad.homogeneous
#check Singer.Quad.field_rule
#print axioms Singer.Quad.field_rule
#check Singer.Quad.conjugate
#print axioms Singer.Quad.conjugate
#check Singer.Quad.mat_mul
#print axioms Singer.Quad.mat_mul
#check Singer.Quad.mat_add
#print axioms Singer.Quad.mat_add
#check Singer.Quad.mat_inj
#print axioms Singer.Quad.mat_inj
#check Singer.Quad.mat_unmat
#print axioms Singer.Quad.mat_unmat
#check Singer.Quad.norm_ne
#print axioms Singer.Quad.norm_ne
#check Singer.exists_suitable
#print axioms Singer.exists_suitable
#check Singer.Frame.criterion
#print axioms Singer.Frame.criterion
#check Singer.Frame.column_test
#print axioms Singer.Frame.column_test
#check Singer.Frame.natural
#print axioms Singer.Frame.natural
#check Singer.Frame.mul_rule
#print axioms Singer.Frame.mul_rule
#check Singer.Frame.add_rule
#print axioms Singer.Frame.add_rule
#check Singer.Frame.rad_inj
#print axioms Singer.Frame.rad_inj
#check Singer.Frame.column_bij
#print axioms Singer.Frame.column_bij
#check Singer.Frame.valid
#print axioms Singer.Frame.valid
#check Singer.Frame.ordinary
#print axioms Singer.Frame.ordinary
#check Singer.Frame.one_row
#print axioms Singer.Frame.one_row
#check Singer.Frame.zero_row
#print axioms Singer.Frame.zero_row
#check Singer.Frame.u_row
#print axioms Singer.Frame.u_row
#check Singer.Frame.w_row
#print axioms Singer.Frame.w_row
#check Singer.Frame.base_trace
#print axioms Singer.Frame.base_trace
#check Singer.Frame.base_inj
#print axioms Singer.Frame.base_inj
#check Singer.Frame.y_inj
#print axioms Singer.Frame.y_inj
#check Singer.Frame.sum_inj
#print axioms Singer.Frame.sum_inj
#check Singer.Frame.prod_inj
#print axioms Singer.Frame.prod_inj
#print Simultaneous.HasBoth
#print Singer.M
#print Singer.Suitable
#print Singer.elt
#print Singer.Quad.mat
#print Singer.Quad.coord
#print Singer.Quad.solution
#print Singer.Quad.frame
#print Singer.Quad.bar
#print Singer.Frame.mulPair
#print Singer.Frame.addPair
#print Singer.Frame.Compatible
#print Singer.Frame.Tests
#print Singer.Frame.tag
#print Singer.Frame.mag
#print Singer.Frame.rad
#print Singer.Frame.column
#print Singer.Frame.F
#print Singer.Frame.Valid
#print Singer.Frame.Hit
#print Singer.Frame.row
#print Singer.Frame.prodLabel
#print Singer.Frame.sumLabel
#print Singer.Frame.y
#print Singer.Frame.base
#print Singer.Frame.mix
#print Singer.Frame.line
#print Singer.Frame.k
#print Singer.Frame.c
#print Singer.Frame.w
#print Singer.Frame.j

example (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) K) ↔ 2 < Fintype.card K :=
  Singer.exact_statement K
example (K : Type*) [Field K] [Fintype K] [CharP K 2] (big : 2 < Fintype.card K) :
    ∃ F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K,
       Bijective F ∧ Bijective (fun X => X * F X) ∧ Bijective (fun X => X + F X) := by
  obtain ⟨F,f,s,p⟩ := (Singer.exact_statement K).mpr big
  exact ⟨F,f,p,s⟩
example (K : Type*) [Field K] [Fintype K] [CharP K 2] (h : Fintype.card K = 8) :
    Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) K) :=
  (Singer.exact_statement K).mpr (by rw [h]; decide)
example (K : Type*) [Field K] [Fintype K] :
    (∃ F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K,
       (∀ (k : K) X, F (k • X) = k • F X) ∧ Bijective F ∧
       Bijective (fun X => X + F X) ∧ Bijective (fun X => X * F X)) ↔
       CharP K 2 ∧ 2 < Fintype.card K := Singer.homogeneous_classification K
