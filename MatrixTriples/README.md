# Simultaneous permutations under addition and multiplication on full two-by-two matrix rings

二阶全矩阵环三列同时双射的偶特征分类与五个奇阶域构造

We seek one map F on all two-by-two matrices over a finite field such that F(X), XF(X) and X + F(X) are permutations, including singular matrices. In characteristic two this is possible exactly for field orders greater than two. Over all finite fields, the additional condition F(aX) = aF(X) for every nonzero scalar a is compatible with the three permutations if and only if the characteristic is two and the field order exceeds two. Without requiring full scalar homogeneity we supply explicit solutions for field orders 5, 7, 11, 19 and 23. The general odd case is open. Some optimality arguments and finite table checks lie outside Lean.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

QingCaiA · [Previous version](https://zenodo.org/records/25748774)

The [semigroup complete mapping problem](https://arxiv.org/abs/2608.25092) involves the multiplication column. Here the same map must work simultaneously for the addition column. Read the modules in order. The small-field examples refine earlier intermediate constructions.

## 报告与复算

每个目录可单独阅读。进入对应目录后运行表中的命令。软件包保留各阶段的记号，后续章节更新的结论优先。

|专题|正文|核验范围|离线检查|
|---|---|---|---|
|五元域 625 行|[正文](Five/研究结论与证明.md)|[核验](Five/验收报告.md)|`python -B -X utf8 check.py`|
|整个偶特征分类|[正文](Even/数学证明.md)|[核验](Even/验收与复算.md)|`python -B -X utf8 recover4.py` · `python -B -X utf8 construct.py` · `python -B -X utf8 verify8.py` · `python -B -X utf8 basis8.py` · `python -B -X utf8 compare.py`|
|七元域的标量作用|[正文](Seven/研究结论与证明.md)|[核验](Seven/验收与复现.md)|`python -B -X utf8 check.py --lean`|
|七元域的例外数|[正文](SevenLocal/研究结论与证明.md)|[核验](SevenLocal/验收与复现.md)|`python -B -X utf8 check.py` · `python -B -X utf8 compare.py`|
|十一元域|[正文](Eleven/研究结论与证明.md)|[核验](Eleven/验收与复现.md)|`python -B -X utf8 check.py --lean`|
|十九元与二十三元域|[正文](Odd/研究结论与证明.md)|[核验](Odd/验收与复现.md)|`python -B -X utf8 verify_lean.py` · `python -B -X utf8 check.py` · `python -B -X utf8 pattern_compare.py` · `python -B -X utf8 next19.py` · `python -B -X utf8 check.py --all`|

表中命令复算有限数据或检查随附记录。完整 Lean 重编请按核验章节操作。原始报告内的验收次数指研究阶段。此版逐文件核对所附 Lean 源码，未重新执行全部内核重放。原始验收日志中的本机路径已作替换。涉及脚本默认值与日志路径变动时，PublicNormalization.json 给出变更前后的散列。内部审查对话不随包分发。

For Lean drivers that use a JSON configuration, provide lean-config.json with "lean" set to the Lean executable and "packages" set to the list of compiled package paths. Use --config where available or QUARTIC_CONFIG in the nine-colour project. Use the specified Lean version and the exact dependencies in each lock file.

Upstream notices and licences are retained in their respective directories. See also the licence information in the associated Zenodo record.
