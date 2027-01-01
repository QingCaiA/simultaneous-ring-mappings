# Simultaneous complete mappings of full two-by-two matrix rings in odd characteristic

Let $q$ be an odd prime power. On the whole matrix ring $M_2(\mathbb F_q)$, including singular matrices, we require a single function $F$ for which all three maps below are permutations.

$$
X \longmapsto F(X),\qquad X \longmapsto X F(X),\qquad X \longmapsto X+F(X).
$$

The two reports cover different ranges. Neither gives a numerical starting threshold. A small-field certificate is a separate finite result.

| Domain | Main result and proof | Finite certificates |
|---|---|---|
| All sufficiently large $q\equiv 3\pmod 4$ | [Joint covering and the sharp construction](Three/README.md) | $q=43,47$ |
| All sufficiently large $q\equiv 1\pmod 4$ with $2^{v_2(q-1)}\le q^{1/20000}$ | [Odd-order scalar symmetry and the crossing spectrum](One/README.md) | $q=13,29$ |

The [semigroup complete-mapping problem](https://arxiv.org/abs/2608.25092) concerns the multiplicative requirement. The additional sum column here uses the same function. [The previous release](https://doi.org/10.5281/zenodo.25796499) includes characteristic two and small odd examples. The asymptotic arguments in this release are written proofs, with finite template checks where indicated. Lean covers selected statements. No general claim is made about all odd prime powers.

## 中文阅读顺序

先按同余类选择分册。两篇各用一套记号，附录编号在各篇内生效。三模四分册给出可逆余表判据、例外轨道与整环拼接。一模四分册要求额外的二进赋值界，并区分跨秩数的全局极值与指定对称类内的完整谱。两册的有限实例都能脱离渐近论证逐点检验。复算命令见各册首页。
