# 奇数阶有限域上二阶矩阵环的同时完全映射

[正文及全部证明的阅读顺序](研究结论与证明.md) · [签名附表](patterns.md) · [逐点结果](verification.json) · [文件摘要](SHA256SUMS.txt)

本文证明对每个充分大的 $q\equiv3\pmod4$ 素数幂，存在同一个平方群齐次置换 $F$ 使 $XF(X)$ 和 $X+F(X)$ 也置换整个二阶矩阵环。纸笔部分与有限证书一起给出论证。以下区分一般证明里的有限模板、具体小域证明和条件形式化。

## 1　有限模板和局部公式

用 Python 3.11 以上版本的标准库，在本目录运行下列命令。

~~~text
python -B check_patterns.py
python -B check_cores.py
python -B parameters.py
~~~

第一条读取 [templates.json](data/templates.json)，从投影、幂零矩阵和行列式符号规则独立核验全部 52 个同组配置及 64 个组间配置。每种同组配置以 32 个输入、16 个积对和至多 16 个奇异和对为可用集合，预先移去核心所占资源及禁用和，再逐项检查并删除。任何重用都会失败，最后输入、积必须为空。这里特别检查规则 (ii) 的和迹同号。组间四栏也须分别用尽。文本附表与 JSON 表达相同选择。

第二条对 $q=19,23,31,43,47$ 枚举两种构造的允许参数，检查六个轨道、四圈顺序、实际矩阵积和配对、符号约束及相对配对中的两个有序根。五域相邻构造参数记录数分别为 192、400、1176、3600、4840，相对构造分别为 16、0、32、56、112。第三条在 18 个小域比较直接求根与曲线计数中的代换、二对一和例外。43、47 元域的局部 $(h,t)$ 对数分别为 28、56。后两种复算不替代一般恒等式。

## 2　恢复整环函数并逐点复算

~~~text
python -B pointwise.py bulk43 sharp43 sharp47
~~~

使用小端、无符号整型数组元素宽度四字节的 Python。无需搜索器。按行序把矩阵 $(a,b,c,d)$ 存成 $((aq+b)q+c)q+d$。素域使用标准余数，补充的 27 元域使用 $\mathbb F_3[T]/(T^3-T-1)$，低位对应常数项。`core` 中每对是 $s(X)=Z$ 的有向箭头，首四条和接下来两条分别检查回绕，最后两条为不动点。`rank`、`boundary` 是普通二圈的两端。`bulk` 中的每个端点对按所有 $\left(\begin{smallmatrix}h&u\\0&1\end{smallmatrix}\right)$ 同时共轭，其中 $h$ 为非零平方，$u$ 任意。`blocks` 中的 $(a,b,c,d)$ 给出两个上三角矩阵，对角分别为 $(a,b)$ 和 $(c,d)$，右上元为 $v$ 和 $kv$。这里 $v$ 遍历域，$k$ 按编码顺序取第一个不为零、一且 $ak\ne c$ 的域元。

对每个普通二圈写下正反两个箭头，令零固定。将全部箭头扩张到平方倍数并取伴随，得到 $F$。程序先查输入无缺无重，再以 $q^4$ 个输入直接检查三列、一个平方群生成元下的齐次性和三个计数。例外检查使用 $F(JF(X))\ne JX$，与实际矩阵上 $s^2(X)\ne X$ 等价。`F_sha256` 是展开后 $F$ 数组的 SHA-256，JSON 本身的文件摘要另列。可选参数 `bulk19 bulk23 bulk27 bulk31` 及 `seed19` 为补充数据，后一个直接给全部二圈，不用于证明大域结论。

## 3　Lean 的前提和复算

[Main.lean](Lean/Main.lean) 的 `Joint.joint` 和 `Joint.original` 仅形式化条件恢复。输入包括有限域与负一非平方、基础端点、实际外部箭头、菜单和纤维，并显式要求 `DataOK` 和 `Expansion`。前者要求外表为封闭的齐次函数关系，外表和自由端点分开并覆盖全部输入，积对的每种相对标量都能覆盖未由外围给出的实际积，和栏由外围及纤维覆盖，且每个菜单项可由某个相对标量实际实现。后者要求行列等大、小行集的邻集不亏、小和集的邻行不亏及没有两侧都大的空矩形。阈值可分别取 $\lfloor\alpha n\rfloor$ 与 $\lceil Lq^2\rceil$。行索引在此指补齐后的普通二圈。取余表中实际的两向端点和各和对所含的矩阵为数据，第 3 节的缩放公式验证积与和纤维。纸笔证明里的概率选择、例外下界、有限模板和曲线计数均未由这两个条件定理推出。

[Switch.lean](Lean/Switch.lean) 单独检查三行乘法恒等式及扩张到相异代表的推论。[Original.lean](Lean/Original.lean) 定义同一个函数同时满足三项双射。[FiniteHall.lean](Lean/FiniteHall.lean) 为 Mathlib 的有限 Hall 定理源码，保留原作者及[Apache 2.0 许可](Lean/LICENSE.mathlib)。

以 Lean 4.19.0、Mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b` 和[依赖版本](Lean/dependencies.json)为准。准备好相应的已编译 Lake 包后，将下行的两个路径换为 Lean 可执行文件和包目录。程序只用已有缓存，在临时目录依次构建四个模块，并输出两个入口的公理依赖。

~~~text
python -B check_lean.py --lean LEAN_EXECUTABLE --packages LAKE_PACKAGES_DIRECTORY
~~~

四个模块重编译通过，两个入口分别只显示 `propext`、`Classical.choice` 和 `Quot.sound`。脚本核对 Lean 版本，不自动切换依赖提交，复算者可按依赖清单比对。
