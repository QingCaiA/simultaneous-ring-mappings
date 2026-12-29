# Product permutations and adjugate defects on two-by-two matrix rings

二阶矩阵环上 F 与 X ↦ XF(X) 同时双射时伴随复合迭代两次的最小例外数

On M₂(F_q) require F and X ↦ XF(X) to be permutations. Put s(X) = adj(F(X)). For q = 3, 5 and 7 the minimum counts of inputs with s(s(X)) ≠ X are 4, 0 and 4, respectively. A separate example for q = 5 satisfies both permutation conditions and s(s(X)) = X everywhere, with 597 distinct sums X + F(X). Lean proofs establish the minima and the example. We do not claim 597 is maximal. Whether F, X ↦ XF(X) and X ↦ X + F(X) can all be permutations for q = 5 remains open here.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

QingCaiA · [Previous archive](https://zenodo.org/records/25711323)

## Reading guide

The q = 5 tables serve different purposes. Defects has 401 distinct sums. Adjugate has 597. Set LEAN_EXE to the Lean 4.19.0 executable and LEAN_PATH to the compiled dependency paths, including mathlib. The original receipts record the original verifier. In Adjugate the portable driver is checked against public-driver.sha256. [Theorem 8.2](https://arxiv.org/pdf/2608.25092#page=37) concerns existence of multiplicative complete mappings.

### 三个有限域上的极值

[Report](Defects/研究结论.md) · [Lean](Defects/Lean/Gap7.lean) · [Verification or companion evidence](Defects/核验说明.md)

From `Defects/` with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 recheck.py
~~~

### 伴随唯一性与 597 个和

[Report](Adjugate/研究结论.md) · [Lean](Adjugate/Lean/Rigidity.lean) · [Verification or companion evidence](Adjugate/Lean/SumFive.lean)

From `Adjugate/` with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 independent.py
~~~

## Scope and reuse

This archive contains the new module or modules of the series. The links above point to the relevant verification instructions and inherited inputs. Archived Lean checks refer to the supplied formal statements and their assumptions. Rechecking the archive does not rerun every Lean build. Where used, LEAN_BIN denotes the selected distribution’s bin directory and LEAN_PACKAGES the directory of prebuilt Lake packages. Paths in the verification guides have been made portable. The original Lean files are unchanged.

Earlier and third-party materials retain their notices. See the associated Zenodo record for licensing.
