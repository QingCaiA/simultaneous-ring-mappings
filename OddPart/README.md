# Simultaneous complete mappings of two-by-two matrix rings with a constant lower bound on the odd part

## Abstract

Write $q-1=dm$ with $d$ a power of two and $m$ odd. We give a written proof that for all sufficiently large prime powers $q\equiv1\pmod4$, an absolute constant lower bound on $m$ suffices for a single permutation of the full matrix ring to be complete for both addition and multiplication. The proof pairs scalar orbits, matches input pairs to product pairs, and assigns sums by Hall's theorem. One maximum-deficiency set identifies which sums need extra rows. This avoids requiring a preliminary random matching to reach every individual sum.

## Theorem and scope

There are absolute constants $M,q_0$ such that, whenever $q\ge q_0$, $q\equiv1\pmod4$ and $m\ge M$, there exists a map $F$ on $M_2(\mathbb F_q)$ for which **all three maps are permutations of the entire ring**, including zero and the singular matrices.

$$
X\longmapsto F(X),\qquad X\longmapsto XF(X),\qquad X\longmapsto X+F(X).
$$

The same witness can satisfy the following three conditions.

* $F(hX)=hF(X)$ for every scalar in the subgroup $H$ of order $m$.
* The map $X\mapsto\operatorname{adj}(F(X))$ is an involution with exactly $q$ fixed points.
* All $(q-1)(q+1)^2$ rank-one inputs have invertible sums.

The [earlier theorem in this repository](https://github.com/QingCaiA/simultaneous-ring-mappings/blob/71d7e471c0cb4ad7f5860cf6598d7779a0b5fdf3/OddMatrices/One/README.md) required $d\le q^{1/20000}$. That hypothesis implies $m\ge(q-1)q^{-1/20000}$, which eventually exceeds every fixed constant. The present argument allows $m$ to remain bounded above as long as $m\ge M$. It gives no numerical values of $M,q_0$ and makes no assertion about the infinitude of primes with a prescribed odd part. The earlier minimum and full spectrum for rank changes retain their own hypotheses. For $m=1$ the boundary construction still applies for large $q$, but the proof of completion does not.

## Proof in Chinese

The four files below contain the argument. No other repository files are needed. Throughout, $J$ is the linear two-by-two adjugate, $[X]=HX$ and $\langle X\rangle$ denotes the pair of orbits of $X$ and $JX$.

1. [Statement, proof outline and assembly](theorem.md) explains how a choice of actual coefficients on paired orbits produces the same function in all three columns.
2. [Singular inputs and prescribed singular sums](boundary.md) accounts for the fixed points, the rank-one layer and the determinant balance. For the six-solution bound and martingale estimate used here, see sections 1 and 4 of the next file.
3. [Covering the invertible remainder](cover.md) proves the dense remainder criterion. Sections 1–3 set up the counting and probability estimates needed in the reserve argument. Sections 4–7 finish the random matching, deficiency repair and sum assignment.
4. [Reserves, switches and integer correction](reserve.md) constructs the reserve used in the preceding proof. The procedure controls all candidate edges of each switch before choosing the final matching.

## Related work and search limits

* [Araújo, Bentz, Cameron, Hendrey and Kinyon, *Complete Mappings of Semigroups*](https://arxiv.org/pdf/2608.25092), Theorem 8.2, classifies full linear monoids for multiplication. Problem 15.12 explicitly asks about simultaneous completeness for several operations, including the finite-ring case. The theorem here concerns one family in that broader question.
* [Müyesser and Pokrovskiy, *A random Hall-Paige conjecture*](https://arxiv.org/pdf/2204.09666), Theorem 1.1, treats equal-size sets close to random group subsets under an abelianization constraint. [Lu, Wang and Zhang, *A dense Hall–Paige conjecture*](https://arxiv.org/pdf/2612.44549), Theorems 1.3 and 1.5, treat dense subsets and sufficiently quasirandom groups. Both studies seek a bijection between prescribed sets with a prescribed product set. In the present problem, two endpoints draw from a shared pool, products are paired under adjugation, and distinct sums must be realized simultaneously. The singular matrices also lie outside the group of units.
* A targeted search of public web and arXiv materials through 1 January 2027 used the semigroup paper and its problem number, simultaneous completeness for finite rings, common transversals of addition and multiplication, matrix monoids, and random and dense Hall–Paige results. It found no independent source establishing the statement above. Terminology and indexing vary, and the search cannot establish priority.

## Reproducible finite checks

Run the following commands in this directory with Python 3.10 or later. Both programs use only the standard library.

~~~text
python verify.py
python check_identities.py
~~~

[verify.py](verify.py) reads [outer17.json](outer17.json). The four row-major entries of a matrix are its base-17 digits, most significant first. Zero and the listed fixed points are fixed by the involution. Each pair in the rank and bridge lists gives one transposition. The program checks 83,521 possible inputs, verifying a **partial** table of size 10,385 with 5,184 rank-one inputs. It checks both remaining pair counts of 36,568 and the determinant and trace constraints. It also enumerates the small Hall repair test with four initial rows, five labels and cutoffs 1 and 2.

[check_identities.py](check_identities.py) exhaustively checks fibres of the matrix product at fixed sum over the fields of sizes 3 and 5. Imposing the determinant condition gives maxima of 4 and 6, respectively. Removing it gives 14 and 32. The script also samples switch identities at field sizes 3, 5 and 13 and tests signed integer corrections for five cyclic orders.

## Lean supplement

[Finish.lean](Lean/Finish.lean) proves **Repair.oneBlock** for arbitrary finite row and label sets. A lower expansion condition on the main rows allows one block of at most b labels to be chosen before the remaining menus are determined. Every completion that preserves the main rows, repairs that block outside them and satisfies the stated left and middle conditions admits a bijective choice. This proves the finite selection step in Sections 6 and 7 of [the covering argument](cover.md).

[Repair.original](Lean/Repair.lean) concludes the original simultaneous-permutation statement given the outer construction, symmetry and the finite expansion record. Those inputs, including their probabilistic existence for the claimed range, are still required. The finite selection result by itself supplies no quantitative bound on the field order.

Use Lean 4.19.0 with [this mathlib revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Include the Lean directory in LEAN_PATH alongside the built dependencies. From that directory compile each file to the matching .olean in this order.

~~~text
Original  FiniteHall  Switch  Main  Bridge  Fibres  OddPart
Adjust  Return  Compressed  Repair  Finish
~~~

The final module reports the axioms used by the main declarations. [FiniteHall.lean](Lean/FiniteHall.lean) is from mathlib. Its authorship notice and [Apache 2.0 license](Lean/LICENSE.mathlib) apply to that source.

AI tools assisted the mathematical development, drafting, proof review and computational checks. The asymptotic argument is a written proof. The scripts test finite statements only. This supplement makes no claim of a complete machine verification, human peer review or priority.
