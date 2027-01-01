# [Simultaneous complete mappings of two-by-two matrix rings with a constant lower bound on the odd part](OddPart/README.md)

二阶全矩阵环上的三列置换。充分大的 1 模 4 素数幂只需其减一后的奇数部分达到某个绝对常数。

For all sufficiently large prime powers q congruent to 1 modulo 4, an absolute constant lower bound on the odd part of q-1 suffices for a single map F on the full two-by-two matrix ring over the field of order q such that F(X), XF(X) and X+F(X) are permutations. Neither threshold is explicit. The case of odd part one remains outside the completion theorem. The probabilistic argument is written.

Research report and verification materials. AI systems assisted with research, writing and review. No claim of human peer review, end-to-end formalization or priority is made.

[Proofs, sources and verification](OddPart/README.md) · [Previous version](https://github.com/QingCaiA/simultaneous-ring-mappings/tree/71d7e471c0cb4ad7f5860cf6598d7779a0b5fdf3) · [Previous archive](https://doi.org/10.5281/zenodo.25859017)

---

# [Simultaneous complete mappings of full two-by-two matrix rings in odd characteristic](OddMatrices/README.md)

奇特征二阶全矩阵环的同一函数三列置换。两种同余类的域阶限制不同，另附有限整表和复算工具。

A single map F on the full two-by-two matrix ring makes F(X), X F(X) and X+F(X) permutations for all sufficiently large prime powers q congruent to 3 modulo 4, and for sufficiently large q congruent to 1 modulo 4 when the largest power of two dividing q−1 is at most q^(1/20000). There is no explicit starting threshold. Written proofs, finite certificates and selected Lean proofs have separate scopes.

Research software and technical report. AI systems assisted with research, drafting and review. No claim of priority or human peer review is made.

[Report, source and verification](OddMatrices/README.md) · [Previous revision](https://github.com/QingCaiA/simultaneous-ring-mappings/tree/7efeaf075a71e0371f240f3ff554f5e514cad879)

---

# Simultaneous permutations on finite rings

[中文](README.zh-CN.md)

The three maps F(X), XF(X) and X + F(X) must permute the entire ring, including singular matrices in the matrix case. A separate study of adjugate defects imposes only the first two permutation conditions.

| Study | Result and scope |
| --- | --- |
| [Classification and reduction](#base-results) | Classification for finite commutative rings and reduction to minimal nonzero two-sided ideals for finite associative rings. |
| [Two-by-two matrices](MatrixTriples/README.md) | For full two-by-two matrix rings over finite fields of order q, in characteristic two the three permutations exist exactly for q > 2. Constructions also cover odd field orders 5, 7, 11, 19 and 23 without full scalar homogeneity. The general odd case remains open. Some arguments and table checks are outside Lean. |
| [Two permutation conditions](ProductPairs/README.md) | For two-by-two matrices over fields of orders 3, 5 and 7, the minimum numbers of failures of s(s(X)) = X with s(X) = adj(F(X)) are 4, 0 and 4 respectively. |
| [Two finite constructions](MatrixRings/README.md) | Three simultaneous permutations on two-by-two matrices over the field of order 3 and three-by-three matrices over the binary field. In the former case, the minimum adjugate defect count under all three conditions is 8. |

<details>
<summary>Study notes, verification scope and version history</summary>

## [Simultaneous permutations under addition and multiplication on full two-by-two matrix rings](MatrixTriples/README.md)

二阶全矩阵环三列同时双射的偶特征分类与五个奇阶域构造

We seek one map F on all two-by-two matrices over a finite field such that F(X), XF(X) and X + F(X) are permutations, including singular matrices. In characteristic two this is possible exactly for field orders greater than two. Over all finite fields, the additional condition F(aX) = aF(X) for every nonzero scalar a is compatible with the three permutations if and only if the characteristic is two and the field order exceeds two. Without requiring full scalar homogeneity we supply explicit solutions for field orders 5, 7, 11, 19 and 23. The general odd case is open. Some optimality arguments and finite table checks lie outside Lean.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

[Report and source](MatrixTriples/README.md) · [Previous snapshot](https://github.com/QingCaiA/simultaneous-ring-mappings/tree/c3c536c4e40a1106ed82dd4a2a721c6dd8ec81bb)

---

## [Product permutations and adjugate defects on two-by-two matrix rings](ProductPairs/README.md)

二阶矩阵环上 F 与 X ↦ XF(X) 同时双射时伴随复合迭代两次的最小例外数

On M₂(F_q) require F and X ↦ XF(X) to be permutations. Put s(X) = adj(F(X)). For q = 3, 5 and 7 the minimum counts of inputs with s(s(X)) ≠ X are 4, 0 and 4, respectively. A separate example for q = 5 satisfies both permutation conditions and s(s(X)) = X everywhere, with 597 distinct sums X + F(X). Lean proofs establish the minima and the example. We do not claim 597 is maximal. The later [three-permutation construction](MatrixTriples/README.md) establishes existence for all three permutations at q = 5 without imposing the involution condition.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

[Report and source](ProductPairs/README.md) · [Previous snapshot](https://github.com/QingCaiA/simultaneous-ring-mappings/tree/7e026f98445bc9859b0940f51c1e6d6f9cf6ac3b)

---

## [Simultaneous complete mappings of two finite matrix rings](MatrixRings/README.md)

两种有限矩阵环上函数、和与积同时为双射的构造

We require a single function F on a finite matrix ring to make the maps X ↦ F(X), X ↦ X + F(X) and X ↦ X F(X) each a bijection on the whole ring, with multiplication in the displayed order. On the 2 by 2 matrices over the field with three elements (81 inputs), put s(X) = adj(F(X)), where adj is the classical adjugate. Among all such functions F, the minimum number of inputs with s(s(X)) ≠ X is eight, and this minimum is attained. On the 3 by 3 matrices over the binary field, we exhibit a solution on all 512 inputs. The archive includes both witness tables and a verification procedure for replaying the Lean declarations.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[数学报告](MatrixRings/研究结论.md) · [Verification](MatrixRings/复现说明.md) · [Previous snapshot](https://github.com/QingCaiA/simultaneous-ring-mappings/tree/90a9bd31eb1a37ba94a8bca073b19db37d994769)

</details>

## Base results

**Simultaneous complete mappings of finite rings**

[中文说明](README.zh-CN.md) · [Proof guide](NOTE.md) · [Claim index](CLAIMS.md) · [Priority review](PRIORITY.md) · [Lean transcript](verification/check.txt)

Can one permute a ring so that **both the sums and the products are permutations**? More precisely, for a single function $f:R\to R$ we require bijectivity of all three maps

$$
x\longmapsto f(x),\qquad x\longmapsto x+f(x),\qquad x\longmapsto x f(x).
$$

This is the two-operation ring case of [Araújo, Bentz, Cameron, Hendrey and Kinyon, Problem 15.12, p. 61](https://arxiv.org/pdf/2608.25092v1#page=61). We use associative rings and allow the absence of a specified identity. The permutation is arbitrary. It need not be additive or given by a polynomial.

## Classification and reduction

**Finite commutative rings.** [Such a permutation exists exactly for finite direct products of finite fields of characteristic two with more than two elements each](Simultaneous/Classification.lean#L45). The empty product includes the one-element ring. In this entire class [one can restrict the search to maps $x\mapsto ax$](Simultaneous/Applications.lean#L12).

**Arbitrary finite associative rings.** [It suffices and is necessary to test the minimal nonzero two-sided ideals](Simultaneous/Ideals.lean#L110), using the addition and multiplication inherited from the original ring. The test needs no prior assumption of semisimplicity or of an identity. It is a structural reduction. For a simple ring it can return the original problem. [An exact inclusion–exclusion test](Simultaneous/Applications.lean#L28) uses just the two tables on each minimal ideal.

**Where scalar search fails.** The [256-element ring $M_2(\mathbb F_4)$](Simultaneous/Matrix.lean#L258) has an explicit solution, yet no fixed left or right multiplier works. [This separation holds on every nonempty direct power](Simultaneous/Applications.lean#L64). A nonzero square-zero element obstructs either kind of multiplier.

## Two extensions

* For a finite commutative ring with identity, require multiplication and any family of forms $ux+vy$. [Every successful $f$ can be replaced by $x\mapsto f(1)x$](Simultaneous/Weighted.lean#L78). The same scalar works for the entire family, even with nonunit coefficients. See the [exact unit criterion](Simultaneous/Weighted.lean#L82).
* For **any two binary operations** on a finite set, [an integer formula counts all successful permutations](Simultaneous/Count.lean#L81). This is an application of an earlier general exact-cover formula. It counts all witnesses on the whole set, including those outside the scalar family.

The results address the ring case and give a general two-table count. The other algebra classes of Problem 15.12 and a uniform classification by matrix size and field size remain outside this work. The [prior QingCaiA project](https://github.com/QingCaiA/infinite-complete-mappings) addresses one operation on infinite semigroups in Problem 15.2.

## Reproduce the proofs

Use Git, Python 3.10+ and Lean via [elan](https://github.com/leanprover/elan). The pinned toolchain is Lean **4.19.0** and [mathlib is fixed at `c44e0c8`](lakefile.toml). The [manifest](lake-manifest.json) fixes the whole dependency graph.

~~~sh
git clone https://github.com/QingCaiA/simultaneous-ring-mappings.git
cd simultaneous-ring-mappings
lake exe cache get Mathlib.RingTheory.Artinian.Module Mathlib.FieldTheory.Finite.Basic Mathlib.Data.Matrix.Basic Mathlib.Data.Matrix.Mul Mathlib.Tactic.Ring Mathlib.Tactic.FinCases Mathlib.Data.Fintype.BigOperators Mathlib.Tactic.NormNum
python verify.py
~~~

[The recorded clean run](verification/check.txt) built 12 local modules, checked 34 public theorem signatures and their individual axiom lists, and replayed all 178 local declarations in a fresh Lean kernel environment. The transitive axiom union is `propext`, `Classical.choice` and `Quot.sound`. [Verification details and trust boundary](CLAIMS.md#verification).

Prepared with OpenAI Codex, 12 December 2026. This is an AI-assisted research note with kernel-checked proofs. It has not undergone peer review. [Priority is assessed separately for each result](PRIORITY.md). No worldwide priority or first formalization is claimed.
