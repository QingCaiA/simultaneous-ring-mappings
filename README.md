## [Simultaneous complete mappings of two finite matrix rings](MatrixRings/README.md)

两种有限矩阵环上函数、和与积同时为双射的构造

We require a single function F on a finite matrix ring to make the maps X ↦ F(X), X ↦ X + F(X) and X ↦ X F(X) each a bijection on the whole ring, with multiplication in the displayed order. On the 2 by 2 matrices over the field with three elements (81 inputs), put s(X) = adj(F(X)), where adj is the classical adjugate. Among all such functions F, the minimum number of inputs with s(s(X)) ≠ X is eight, and this minimum is attained. On the 3 by 3 matrices over the binary field, we exhibit a solution on all 512 inputs. The archive includes both witness tables and a verification procedure for replaying the Lean declarations.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[数学报告](MatrixRings/研究结论.md) · [Verification](MatrixRings/复现说明.md) · [Previous snapshot](https://github.com/QingCaiA/simultaneous-ring-mappings/tree/90a9bd31eb1a37ba94a8bca073b19db37d994769)

---

# Simultaneous complete mappings of finite rings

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
