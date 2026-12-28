# Simultaneous complete mappings of two finite matrix rings

两种有限矩阵环上函数、和与积同时为双射的构造

We require a single function F on a finite matrix ring to make the maps X ↦ F(X), X ↦ X + F(X) and X ↦ X F(X) each a bijection on the whole ring, with multiplication in the displayed order. On the 2 by 2 matrices over the field with three elements (81 inputs), put s(X) = adj(F(X)), where adj is the classical adjugate. Among all such functions F, the minimum number of inputs with s(s(X)) ≠ X is eight, and this minimum is attained. On the 3 by 3 matrices over the binary field, we exhibit a solution on all 512 inputs. The archive includes both witness tables and a verification procedure for replaying the Lean declarations.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[Araújo et al., Theorem 8.2 and Problem 15.12](https://arxiv.org/pdf/2608.25092#page=37) distinguish a complete mapping for multiplication alone from a common permutation for both operations.

[数学报告](研究结论.md) · [复现和验收](复现说明.md) · [Previous archive](https://zenodo.org/records/25114675)

Extract into a clean directory with file bytes preserved. The Lean sources match the checked versions. Public packaging omits private correspondence and local records. Paths, notes, checksums and offline packaging checks have been adapted for distribution. Historical module names identify earlier work. Existing notices are retained.
