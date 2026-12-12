# Statement and verification index

[Problem 15.12, p. 61](https://arxiv.org/pdf/2608.25092v1#page=61) asks for criteria for a single permutation tested under each operation in a family. The ring specialization uses $T=\{+,\cdot\}$. [`HasBoth`](Simultaneous/Basic.lean#L7) has one existential binder for $f:R\to R$, followed by bijectivity of $f$, $x\mapsto x+f(x)$ and $x\mapsto xf(x)$. It uses the entire ring, including zero. None of these functions is assumed to preserve either operation.

All identifiers below are in namespace `Simultaneous`. The [actual signatures, definitions and individual axiom reports](verification/check.txt#L94) come from Lean. Each item in the following tables passed. [Proof guide](NOTE.md) sections use the same ordering.

## Main results and extensions

| Written claim | Lean theorem | Quantifiers checked |
|---|---|---|
| §1. Structural classification | [`nonunital_iff`](Simultaneous/Classification.lean#L45) | Every finite `NonUnitalCommRing`, both directions. [`FieldProduct`](Simultaneous/Classification.lean#L10) includes the finite index type, every finite field structure, $1+1=0$, cardinality strictly greater than two and a ring equivalence. No nonemptiness condition on the index. |
| §1. Intrinsic test with an identity | [`both_iff`](Simultaneous/Weighted.lean#L92) | Every finite `CommRing`. Reducedness, $1+1=0$ and one $a$ with both $a$ and $1+a$ units. |
| §2. Scalar search without a given identity | [`scalar_search`](Simultaneous/Applications.lean#L12) | Every finite `NonUnitalCommRing`. The three maps with $f(x)=ax$ occur explicitly in the equivalence. |
| §2. Arbitrary family of linear forms and multiplication | [`forms_iff`](Simultaneous/Weighted.lean#L82) | Every finite commutative ring with identity and every set of coefficient pairs, including the empty set. [`Works` and `Allowed`](Simultaneous/Weighted.lean#L13) quantify the same witness over all pairs. |
| §2. Replacement of any successful permutation | [`scalar_replacement`](Simultaneous/Weighted.lean#L78) | For every successful $f$ the specified function $x\mapsto f(1)x$ works for the identical coefficient set. |
| §3. All finite associative rings | [`minimal_iff`](Simultaneous/Ideals.lean#L110) | Every finite `NonUnitalRing`. [`MinimalIdeal`](Simultaneous/Ideals.lean#L30) quantifies over additive subgroups closed under multiplication on both sides by all ambient elements. Nonzero and inclusion minimality are explicit. Each ideal has its own existential permutation. |
| §4. Number of permutations | [`count_formula`](Simultaneous/Count.lean#L81) | Every finite type with two binary operations. Integer equality with the cardinality of the subtype of functions satisfying all three bijections. The three deletion sets in [`signedCount`](Simultaneous/Count.lean#L17) vary independently. |
| §4. Existence by counting | [`hasBoth_iff_signedCount_ne_zero`](Simultaneous/Count.lean#L99), [`minimal_count_iff`](Simultaneous/Applications.lean#L28) | Nonvanishing of the whole-set count for two tables, or separate nonvanishing on all minimal nonzero two-sided ideals for finite associative rings. |
| §5. Obstruction to multipliers | [`no_multiplier`](Simultaneous/Applications.lean#L42) | Any associative ring with a nonzero square-zero element. [`NoMultiplier`](Simultaneous/Applications.lean#L38) rules out both left and right multiplication even without testing the sum. |
| §5. Field and matrix model | [`k4_card`](Simultaneous/Matrix.lean#L57), [`mat4_card`](Simultaneous/Matrix.lean#L102), [`mat4_noncommutative`](Simultaneous/Matrix.lean#L96), [`mat4_square_zero`](Simultaneous/Matrix.lean#L106) | The explicit [`Field K4` instance](Simultaneous/Matrix.lean#L31) supplies the field laws. The two cardinalities are 4 and 256. Both inequalities have concrete witnesses. |
| §5. Specific common permutation | [`matrixPermutation_spec` and `mat4_hasBoth`](Simultaneous/Matrix.lean#L258), [`mat4_no_multiplier`](Simultaneous/Applications.lean#L77) | All three maps for the very same table on `Matrix (Fin 2) (Fin 2) K4`, the existential conclusion and failure of both multiplier types. |
| §5. Family | [`matrix_powers`](Simultaneous/Applications.lean#L64) | Every nonempty index type, with pointwise operations. The conclusion includes existence, noncommutativity, a nonzero square-zero element and the multiplier obstruction. |

## Supporting results

| Scope and content | Checked theorems |
|---|---|
| Finite injections reflect preserved predicates. A complete permutation for a binary operation preserves absorbing subsets, and so does its product column. Bijective linear forms in the finite commutative case preserve divisibility by every fixed element. | [`invariant`, `ideal_invariance`, `form_divisibility`](Simultaneous/Support.lean) |
| Multiplicative completeness in finite commutative rings gives regularity, an identity and absence of nonzero square-zero elements. | [`regularity`](Simultaneous/Regular.lean#L68) |
| Multiplicative completeness transfers across isomorphisms, restricts to field axes, and forces $1+1=0$ in a finite field. | [`transfer_mul`, `axis`, `field_obstruction`](Simultaneous/Fields.lean) |
| In a finite unital commutative ring, multiplication forces reducedness and $1+1=0$. Evaluation at one gives the required units. Under the structural conditions every permitted scalar works. | [`obstruction`, `allowed_at_one`, `scalar_works`](Simultaneous/Weighted.lean) |
| Any finite associative ring with a simultaneous permutation is regular and has a two-sided identity. The identity of a two-sided ideal is central in its ambient ring. | [`regularity_noncomm`, `ideal_identity_central`](Simultaneous/Split.lean) |
| Existence transfers across ring equivalences and combines on products. It descends to every two-sided ideal of a finite ring. A nonzero ideal with its own identity splits off inside a containing ideal with a strictly smaller complementary ambient ideal. | [`change_ring`, `product`, `restrict_ideal`, `split_ideal`](Simultaneous/Ideals.lean) |

## Verification

The [record](verification/check.txt) was produced in a separate tree with no local build artifacts. Only dependency checkouts and caches were reused. The script checked each of the nine pinned Git revisions and tracked dependency status. Lean 4.19.0 on Windows, commit `6caaee842e94`, ran the following commands. See [setup](README.md#reproduce-the-proofs) for cache retrieval.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
~~~

* [`verify.py`](verify.py) also scans the proof sources, checks coverage of public theorem names and prints SHA-256 digests of all verification inputs. With `--record` it writes the transcript after the checks pass.
* [`Audit.lean`](Audit.lean) displays every public theorem and its axioms. It computes transitive dependencies across **all** local declarations, including private proofs and generated declarations. The union was `propext`, `Classical.choice` and `Quot.sound`.
* [`Replay.lean`](Replay.lean) rejects axioms, unsafe and partial declarations in project modules. It imports the external dependencies into a new environment, checks that local names are absent and uses Lean's kernel replay to submit all project declarations. The recorded run found **178 declarations, 135 theorem declarations, 34 public theorems and zero repeats** across 12 modules. The public count is smaller because private and generated theorems also undergo replay.
* The matrix certificate uses `decide +kernel` on finite left-inverse identities. The explicit tables and operations are definitions. Their correctness is proved in Lean. The search program is outside the proof. `noncomputable` suppresses executable-code generation where unnecessary.

This replays the project under the same Lean kernel and trusted external dependencies. It is not a second kernel implementation or a source rebuild of mathlib. The correspondence to the paper was checked manually against the displayed signatures. Priority, dates, provenance and search coverage are historical assessments outside the mathematical proof.

The verification scripts adapt [the earlier QingCaiA audit infrastructure](https://github.com/QingCaiA/infinite-complete-mappings/tree/31ae92f15a9f50e2100881b326443da220796659). No theorems from that project are imported.
