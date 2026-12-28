
import Sharp
import Binary

open Function Matrix Finset
noncomputable section
local notation "R" => Matrix (Fin 2) (Fin 2) (ZMod 3)
local notation "U" => Matrix (Fin 3) (Fin 3) (ZMod 2)

example (f : R → R) : Eight.total f =
    univ.filter fun x : R => (f (f x).adjugate).adjugate ≠ x := rfl
example (f : R → R) (hf : Bijective f) (hs : Bijective (fun x => x + f x))
    (hp : Bijective (fun x => x * f x)) :
    8 ≤ (univ.filter fun x : R => (f (f x).adjugate).adjugate ≠ x).card :=
  Eight.lower f hf hs hp
example : (univ.filter fun x : R => (A1.f (A1.f x).adjugate).adjugate ≠ x).card = 8 :=
  Eight.attained
example : Bijective A1.f ∧ Bijective (fun x : R => x + A1.f x) ∧
    Bijective (fun x : R => x * A1.f x) := A1.f_spec
example :
    (∀ f : R → R, Bijective f → Bijective (fun x => x + f x) → Bijective (fun x => x * f x) →
      8 ≤ (univ.filter fun x => (f (f x).adjugate).adjugate ≠ x).card) ∧
    (∃ f : R → R, Bijective f ∧ Bijective (fun x => x + f x) ∧ Bijective (fun x => x * f x) ∧
      (univ.filter fun x => (f (f x).adjugate).adjugate ≠ x).card = 8) := Eight.sharp

example {s : R → R} (hs : Bijective s) (hp : Bijective (fun x => x * (s x).adjugate))
    (hd : Bijective (fun x => x + (s x).adjugate))
    (he : (univ.filter fun x => s (s x) ≠ x) =
          ((univ.filter fun x : R => x.det ≠ 0).filter fun x => s (s x) ≠ x)) :
    (∑ x ∈ (univ.filter fun x : R => x.det ≠ 0).filter (fun x => s (s x) ≠ x),
      (s x).adjugate * x).adjugate =
      ∑ x ∈ (univ.filter fun x : R => x.det ≠ 0).filter (fun x => s (s x) ≠ x),
      (s x).adjugate * x := Eight.reverse_sum hs hp hd he
example : Eight.reps.all Eight.check = true := Eight.exhausted
example (x : U) : Binary.num (Binary.entries (Binary.f x)) =
    (Binary.values >>> (9*Binary.num (Binary.entries x))) % 512 := Binary.index_f x
example : Bijective Binary.f ∧ Bijective (fun x : U => x + Binary.f x) ∧
    Bijective (fun x : U => x * Binary.f x) := Binary.witness
example : ∃ f : U → U, Bijective f ∧ Bijective (fun x => x + f x) ∧ Bijective (fun x => x * f x) :=
  Binary.simultaneous
local instance : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
example (n : ℕ) :
    (∃ f : Matrix (Fin 2) (Fin 2) (ZMod 5) → Matrix (Fin 2) (Fin 2) (ZMod 5),
        Bijective f ∧ Bijective (fun x => x * f x) ∧ (R10.bad (R10.sigma f)).card = n) ↔
    ∃ g : Matrix (Fin 2) (Fin 2) (ZMod 5) → Matrix (Fin 2) (Fin 2) (ZMod 5),
        R10.layer (R10.gl (ZMod 5)) g ∧ (R10.bad (R10.sigma g)).card = n :=
  R10.same_values (by rw [ZMod.card];exact ⟨2,rfl⟩) n
end

#print A1.M
#print A1.f
#print A1.number
#print A1.values
#print R10.sigma
#print R10.bad
#print R10.gl
#print R10.layer
#print Eight.total
#print Eight.allBad
#print Eight.move
#print Eight.graph
#print Eight.Law
#print Eight.Prior
#print Eight.units
#print Eight.reps
#check Eight.id_mul
#check Eight.id_add
#check Eight.id_j
#check Eight.id_d
#check Eight.unit_trial
#check Eight.representatives
#check Eight.weighted
#check Eight.mov_sum
#check Eight.mov_rsum
#check Eight.Law.start_ok
#check Eight.Law.seedpool
#check Eight.Law.endgame
#print Eight.Pool
#print Eight.Flow
#print Eight.tour
#print Eight.advance
#print Eight.check
#print Eight.done
#print Eight.sharp
#print Binary.M
#print Binary.f
#print Binary.num
#print Binary.lookup
#print Binary.readAt
#print Binary.values
#print Binary.simultaneous
#check R10.same_values
#check R10.master
#check A1.f_spec
#check Eight.exhausted
#check Eight.Law.tour_ok
#check Eight.Law.exclude
#check Eight.makeLaw
#check Eight.cut
#check Eight.reverse_sum
#check Eight.lower
#check Eight.attained
#check Eight.sharp
#check Binary.index_f
#check Binary.witness
#check Binary.simultaneous

#print axioms A1.number_lt
#print axioms A1.code_val
#print axioms A1.coord_sum
#print axioms A1.coord_prod
#print axioms A1.values_length
#print axioms A1.code_f
#print axioms A1.f_spec
#print axioms A1.simultaneous
#print axioms A1.four_required
#print axioms A1.four_attained
#print axioms A1.optimal
#print axioms R10.pairing
#print axioms R10.two_ne
#print axioms R10.ne_neg
#print axioms R10.mem_gl
#print axioms R10.mem_nz
#print axioms R10.card_nz
#print axioms R10.prod_nz
#print axioms R10.unit
#print axioms R10.jj
#print axioms R10.dj
#print axioms R10.js
#print axioms R10.ji
#print axioms R10.jadd
#print axioms R10.trI
#print axioms R10.jfix
#print axioms R10.scal_inj
#print axioms R10.edge_sigma
#print axioms R10.sigma_bij
#print axioms R10.de
#print axioms R10.pair_edge
#print axioms R10.stable
#print axioms R10.edge_gl
#print axioms R10.s_gl
#print axioms R10.layers
#print axioms R10.bad_mem
#print axioms R10.bad_closed
#print axioms R10.edge_closed
#print axioms R10.fiber_mem
#print axioms R10.count_fiber
#print axioms R10.orient_pair
#print axioms R10.weight_scalar
#print axioms R10.weight_pair
#print axioms R10.weight_ne
#print axioms R10.scalar_nz
#print axioms R10.fixed_card
#print axioms R10.twist_fixed
#print axioms R10.dtwist
#print axioms R10.tt
#print axioms R10.tn
#print axioms R10.aux_pair
#print axioms R10.aux_ne
#print axioms R10.fiber_total
#print axioms R10.weight_total
#print axioms R10.sign_three
#print axioms R10.sign_one
#print axioms R10.odd_three
#print axioms R10.odd_one
#print axioms R10.master
#print axioms R10.determinant_identity
#print axioms R10.other_mem
#print axioms R10.other_closed
#print axioms R10.other_even
#print axioms R10.other_le
#print axioms R10.other_gl
#print axioms R10.fixed_det
#print axioms R10.fixed_size
#print axioms R10.single_cycle
#print axioms R10.path_product
#print axioms R10.cycle_product
#print axioms R10.letter_fix
#print axioms R10.letter_pair
#print axioms R10.letter_noncentral
#print axioms R10.word_prod
#print axioms R10.cycle_word
#print axioms R10.cycle_rest
#print axioms R10.join_lists
#print axioms R10.word_append
#print axioms R10.ordered
#print axioms R10.word_set
#print axioms R10.ratio_prod
#print axioms R10.neg_one_matrix
#print axioms R10.len_two
#print axioms R10.len_four
#print axioms R10.at_least
#print axioms R10.four_required
#print axioms R10.tr_zero
#print axioms R10.zero_j
#print axioms R10.anti_trace
#print axioms R10.letter_swap
#print axioms R10.alternate
#print axioms R10.cannot_split
#print axioms R10.two_pairs
#print axioms R10.rigid
#print axioms R10.translated_edge
#print axioms R10.shape_core
#print axioms R10.shape
#print axioms R10.equality_shape
#print axioms R10.no_alternating
#print axioms R10.sqrt_neg
#print axioms R10.enough
#print axioms R10.entry_spec
#print axioms R10.line_count
#print axioms R10.antidiagonal_count
#print axioms R10.card_gl
#print axioms R10.mem_rankOne
#print axioms R10.card_rankOne
#print axioms R10.layer_of_inj
#print axioms R10.dup
#print axioms R10.dbig
#print axioms R10.up_inj
#print axioms R10.big_inj
#print axioms R10.charts
#print axioms R10.group_up
#print axioms R10.group_big
#print axioms R10.prod_up
#print axioms R10.prod_big
#print axioms R10.recover
#print axioms R10.separate
#print axioms R10.group_solution
#print axioms R10.beta_nonzero
#print axioms R10.block_mul
#print axioms R10.block_mem
#print axioms R10.block_injective
#print axioms R10.block_cover
#print axioms R10.nonsquare
#print axioms R10.side_ne
#print axioms R10.bump_nz
#print axioms R10.mix_inj
#print axioms R10.flip_ne
#print axioms R10.flip_inj
#print axioms R10.rank_prod
#print axioms R10.rank_out_inj
#print axioms R10.rank_solution
#print axioms R10.to_gl
#print axioms R10.glue_bij
#print axioms R10.from_gl
#print axioms R10.same_values
#print axioms R10.multiplicative_exists
#print axioms R10.minimum_exists
#print axioms R10.no_inverse_scale
#print axioms R10.no_odd
#print axioms R10.unit_obstruction
#print axioms R10.no_coset
#print axioms R10.no_sigma_coset
#print axioms R10.det_perm
#print axioms R10.no_det_factor
#print axioms R10.three_scalar
#print axioms R10.plus_pair
#print axioms R10.plus_fixed
#print axioms R10.trace_injection
#print axioms R10.trace_bijection
#print axioms R10.plus_remainder
#print axioms R10.no_isolated_four
#print axioms R10.chart_inj
#print axioms R10.chart_cover
#print axioms R10.chart_mul
#print axioms R10.chart_solution
#print axioms R10.scalar_preserved
#print axioms R10.rank_counterexample
#print axioms R10.minus_nonsquare
#print axioms R10.rho_inv
#print axioms R10.rho_opp
#print axioms R10.signed_zero
#print axioms R10.special_sum
#print axioms R10.special_opp
#print axioms R10.special_cross
#print axioms R10.table3_symm
#print axioms R10.table3_positive
#print axioms R10.table3_diag
#print axioms R10.table3_row
#print axioms R10.table3_anti
#print axioms R10.size_gap
#print axioms R10.count_partition
#print axioms R10.same_product
#print axioms R10.no_square_classes
#print axioms R10.scalar_step
#print axioms R10.scalar_upper
#print axioms Eight.distinct_iff
#print axioms Eight.Law.jjm
#print axioms Eight.Flow.peel
#print axioms Eight.Flow.out
#print axioms Eight.Flow.three
#print axioms Eight.Endgame.peel
#print axioms Eight.Pool.bound
#print axioms Eight.Law.remove
#print axioms Eight.Pool.take
#print axioms Eight.Pool.stay
#print axioms Eight.Pool.push
#print axioms Eight.Law.finalStep
#print axioms Eight.Law.tour_ok
#print axioms Eight.exhausted
#print axioms Eight.map_nd
#print axioms Eight.mapset
#print axioms Eight.noentry
#print axioms Eight.Law.seedpool
#print axioms Eight.Law.endgame
#print axioms Eight.Law.fl
#print axioms Eight.Law.start_ok
#print axioms Eight.Law.exclude
#print axioms Eight.all_mem
#print axioms Eight.qcard
#print axioms Eight.qodd
#print axioms Eight.no_loop
#print axioms Eight.cut
#print axioms Eight.jsum
#print axioms Eight.fixed_sum
#print axioms Eight.perm_closed
#print axioms Eight.sum_closed
#print axioms Eight.reverse_sum
#print axioms Eight.inj
#print axioms Eight.id_zero
#print axioms Eight.id_one
#print axioms Eight.id_neg
#print axioms Eight.id_j
#print axioms Eight.id_d
#print axioms Eight.id_mul
#print axioms Eight.id_add
#print axioms Eight.id_mem
#print axioms Eight.real_unit
#print axioms Eight.id_p
#print axioms Eight.id_jj
#print axioms Eight.id_opposite
#print axioms Eight.d_alt
#print axioms Eight.unit_sq
#print axioms Eight.unit_trial
#print axioms Eight.conj_def
#print axioms Eight.id_cj
#print axioms Eight.representatives
#print axioms Eight.det_inv
#print axioms Eight.cj_inj
#print axioms Eight.cj_one
#print axioms Eight.cj_smul
#print axioms Eight.cj_add
#print axioms Eight.cj_mul
#print axioms Eight.cj_det
#print axioms Eight.cj_j
#print axioms Eight.mov_inj
#print axioms Eight.mov_det
#print axioms Eight.act_inj
#print axioms Eight.act_j
#print axioms Eight.mov_prod
#print axioms Eight.mov_rev
#print axioms Eight.mov_sum
#print axioms Eight.mov_rsum
#print axioms Eight.arc_inj
#print axioms Eight.arc_P
#print axioms Eight.arc_R
#print axioms Eight.arc_S
#print axioms Eight.Wval
#print axioms Eight.Wfixed
#print axioms Eight.Wpair
#print axioms Eight.Wtransport
#print axioms Eight.weighted
#print axioms Eight.residue
#print axioms Eight.term_value
#print axioms Eight.term_list
#print axioms Eight.mx_id
#print axioms Eight.fold_rev
#print axioms Eight.rev_list
#print axioms Eight.sum_list
#print axioms Eight.makeLaw
#print axioms Eight.scalarStep
#print axioms Eight.lower
#print axioms Eight.attained
#print axioms Eight.sharp
#print axioms Binary.matrix_sum
#print axioms Binary.matrix_prod
#print axioms Binary.digits
#print axioms Binary.index_f
#print axioms Binary.invert
#print axioms Binary.witness
#print axioms Binary.simultaneous
