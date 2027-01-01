# 六个例外轨道的两种构造

[主文](研究结论与证明.md) · [下界与正规形](lower.md)

以下取 $q\equiv3\pmod4,\ H=(K^\times)^2,\ m=(q-1)/2$。要求三列置换，$H$ 齐次，并同时有 $4m$ 个可逆例外和 $6m$ 个全环例外。根据[四圈形状与例外下界](lower.md)，可取
$$
 A=\operatorname{diag}(r,-r),\quad B=(0,1,d,0),\quad C=(0,-v,vd,0),
 \qquad r,v,h\in H,\ d\ne0,
$$
$$
 (X_0,X_1,X_2,X_3)=(AT,BT,T,CT),\quad X_4=hX_0.
$$
此处 $B,C$ 的四元组按行序读成二阶矩阵。写 $S_i=X_i+JX_{i+1}$。四个和中恰有一对内部伴随轨道，余下两项记为 $U,V$。它们要由秩一例外 $x\to z\to tx$ 补足，$1\ne t\in H$。

此处的 $C$ 与下文的 $C_0$ 为同一矩阵，记 $D=\det T$。所有输入按上述顺序取实际连续代表，规定 $sX_i=X_{i+1}$，再按平方倍数扩张。因 $I,A,B,C$ 构成基，这四个输入轨道互异。由 $J(MT)=JT\,JM$，四个乘积 **依循环次序** 正好是
$$
(P_0,P_1,P_2,P_3)=D(-AB,\ B,\ -C,\ -hvrB).
$$
特别地，$C=-(v/r)AB$，四项均无迹，$P_2=(v/r)JP_0$，$P_3=hvr\,JP_1$。两个方向 $AB,B$ 不成比例，故恰为两对。和的公式是
$$
(S_0,S_1,S_2,S_3)=(AT+J(BT),\ BT+JT,\ T+J(CT),\ CT+hJ(AT)).
$$
记另外两个秩一箭头为 $sx=z,\ sz=tx$。它们的积为 $xJz,\ tJ(xJz)$，只要前者非零就给完整的一对。以下两种构造分别检查非零性和所有和的配对。记 $x+Jz=JU,\ z+tJx=b_0JV$，其中 $b_0\in H$。于是六个和中，两项配成内部的一对，另两项 $U,V$ 各与一个秩一输入的和配成一对。所有配对均按 $H$ 轨道计。

**局部判据**　存在这样的六个例外轨道，积、和各自无重且按伴随封闭，积与和都非标量，并且例外秩一行满足[下界篇第 5 节](lower.md)的逐行等号，当且仅当存在 $\lambda\in H$，满足
$$
 R=-\frac{1+\lambda}{\lambda(h+\lambda)}\ \in H, \tag{2}
$$
且下列二次式有两个不同的根 $\alpha,\beta\in H$，可按次序使 $\beta/\alpha=t$。
$$
 \begin{split}
 Q(y)&=a y^2-b y+c,\\
 a&=\frac{2(1+\lambda^2)}{\lambda},\qquad b=\frac{8h(1+\lambda)}{h+\lambda},\\
 c&=\frac{2h(1+\lambda)^2(h^2+\lambda^2)}{\lambda(h+\lambda)^2}.
 \end{split} \tag{3}
$$
特别地，$h=1$ 时式 (2) 右边是 $-1/\lambda$，所以任何这样的全表都必须 $h\ne1$。

## 1　和的内部配对必须在相对位置

将四圈循环移位后重新归一化，不改变 $h,t$。模去标量直线，$S_i$ 等于 $X_i-X_{i+1}$，故内部配对等式使两个差的非零线性组合成为标量。四个输入是基，任意两差独立，该标量非零。若相应等式写为 $LT=c_0 I$，则 $L$ 可逆，$T$ 是 $JL$ 的非零倍数。这里可将全部输入同时乘以同一非零常数，并把 $s$ 以该变换共轭。和列同比变化，积列按常数平方变化，故齐次关系、秩与配对条件都不变。记 $D=\det T$，四个输入的行列式分别为 $-r^2D,-dD,D,dv^2D$。设 $t_i=\operatorname{tr}X_i$，这些输入对 $\operatorname{tr}(XJY)$ 两两正交。

若配对相邻，置 $S_1=\lambda JS_0$。此时
$$
 T=I+\lambda A-(\lambda-1)B,\quad t_2=2,\quad t_3=0.
$$
剩下 $U=S_2,V=S_3$，于是 $\operatorname{tr}U=2,\ \operatorname{tr}(UV)=2dv^2D\ne0$。

若配对相对，置 $S_2=\lambda JS_0$。算得
$$
 T=I+C-\lambda A+\lambda B,\quad
 (t_0,t_1,t_2,t_3)=(-2\lambda r^2,2\lambda d,2,-2v^2d).
$$
剩下 $U=S_1,V=S_3$。正交性给出
$$
 \operatorname{tr}(UV)=t_1t_3+h t_2t_0=-4\lambda(d^2v^2+hr^2)\ne0
$$
因为 $-1$ 是非平方。

两种情形都得到 $\operatorname{tr}(UV)\ne0$。若秩一例外和为奇异，$x+Jz$ 奇异使 $\det(yx+Jz)$ 对所有标量 $y$ 恒为零，因为两端的二次项和常数项已经为零。由 $x+Jz=JU,\ z+tJx=b_0JV$ 知 $JU,V$ 都在 $x,Jz$ 的张成空间内。于是 $\det(yJU-V)$ 恒为零，然而其一次项是 $-\operatorname{tr}(UV)$，矛盾。故两个秩一例外和都可逆，跨秩下界取等要求 $x,z$ 都幂零，两项和均无迹。相邻位置的 $\operatorname{tr}U=2$ 不允许这一点，只能相对配对。

## 2　消去矩阵参数

相对配对时，$(I-C+\lambda(A-B))T=(\lambda t_0-t_3)I$。取上式的 $T$，即有
$$
 D=1-\lambda^2r^2+(v^2-\lambda^2)d
   =-2\lambda^2r^2+2v^2d.
$$
$U,V$ 迹为零分别给出 $d=-1/\lambda,\ v^2=h\lambda^2r^2$。代回得 $r^2=R,\ D=2(1+\lambda)$。所以式 (2) 必要。所有分母均非零，因为 $H$ 中没有相反元素。

用 $\det(X+JY)=\det X+\det Y+\operatorname{tr}(XY)$ 和上述正交性，可算出 $\det U=a,\ \operatorname{tr}(UV)=b,\ \det V=c$，恰是式 (3) 的系数。这里 $a,c\ne0$，因为 $-1$ 非平方。于是 $Q(y)=\det(yJU-V)$。由
$$
 x=(b_0V-JU)/(t-1),\qquad Jz=(tJU-b_0V)/(t-1)
$$
及 $x,z$ 奇异，$1/b_0,t/b_0$ 正是所需两根。

反过来，给定 $\lambda,\alpha,\beta$，取 $H$ 内唯一的平方根 $r^2=R,\ v^2=h\lambda^2R$，再取上述 $d,T$，令 $b_0=\alpha^{-1}$。此时 $\lambda R+1=(h-1)/(h+\lambda)$，而 $h=1$ 已被式 (2) 排除。直接代回得到内部和对、无迹的 $U,V$ 及奇异无迹的 $x,z$。$U,V$ 不能成比例，否则 $Q$ 只有重根。又有 $\operatorname{tr}(xJz)=-\det U\ne0$，所以 $x,z$ 非零且不同轨道，两个秩一积成伴随对。$S_0$ 的迹是 $-2(\lambda R+1)\ne0$，故它与 $S_2$ 不会挤占无迹的和。$S_0$ 不是标量，因为 $X_0-X_1$ 不在 $(\lambda,-\lambda,1,-1)$ 张成的标量直线上。可逆积的四个轨道按本篇开头的乘法式两两分离。由此完成充分性。进一步
$$
\det S_0=D(1/\lambda-R)+4\lambda R
=\frac{2(1+\lambda)(h+1)}{\lambda(h+\lambda)}\ne0.
$$
故内部配对也给可逆和，满足下篇的甲型假设。把这里的 $Q(y)$ 乘以 $\lambda(h+\lambda)^2/2$，就得到[参数计数篇](回绕与三重取等.md)的式 (1)。



## 3　相邻配对实现任意回绕量

对 $q\ge19$、$h\in H$、$t\in H\setminus\{1\}$，以下构造使两个扭转输入具有非零迹。沿用前文 $A,B$，改记 $C_0=C$。置 $r=h^{-1},\ w=(1+t)/(1-t)$，选择
$$
 e\in H\setminus\{1,r,t^{-1},t\},\qquad w/(e^2-1)\in H.
$$
因为 $e^{-2}-1=-(e^2-1)/e^2$，$H\setminus\{1\}$ 中每对互逆元恰有一个合格，去掉 $r,t^{-1},t$ 前有 $(q-3)/4\ge4$ 个。定义
$$
 \lambda=eh,\quad d=(e^2-1)/(\lambda-1)^2,\quad
 v\in H,\ v^2=w/d,\quad T=I+\lambda A-(\lambda-1)B.
$$
于是 $D=2(1-e^2)\ne0$，四个积依次为 $D$ 乘
$$
 -AB,\quad B,\quad -C_0,\quad -hvrB .
$$
两条不同的无迹方向上，比例都属 $-H$，因此正好两对。内部配对为 $S_1=\lambda JS_0$，取 $U=S_2,V=S_3,b_0=1$。模去标量线，三个和的方向分别由 $X_0-X_1,X_2-X_3,X_3-hX_0$ 给出，标量方向在该基下为 $(-\lambda,\lambda-1,1,0)$。比较坐标知三个方向非零且两两不成比例。例如，若两个差的投影成比例，则相应的非平凡线性组合落在标量方向。对涉及 $X_2-X_3$ 而另一项不是 $X_3-hX_0$ 的组合，第四个坐标立即排除，涉及 $X_3-hX_0$ 而另一项不是 $X_2-X_3$ 时同理。只剩这两项彼此比较，此时第二个坐标为零，而 $\lambda-1\ne0$。因此三个不同方向互不挤占。由正交性或矩阵代入，
$$
 \det(yJU-V)=D(1+w)(y-1)(y-t),
\quad
 \operatorname{tr}(xJz)=\frac{2D(et-1)}{(e+1)(t-1)^2}\ne0.
$$
这里沿用 $x=(V-JU)/(t-1)$ 与 $Jz=(tJU-V)/(t-1)$。因 $w\ne-1$ 且 $t\ne0$，$U,V$ 都可逆。因此 $x,z$ 秩一，积非零，所求两项例外和分别配到 $U,V$。$\operatorname{tr}U=2,\operatorname{tr}V=2e$，故
$$
 \operatorname{tr}x=2(e-1)/(t-1),\qquad
 \operatorname{tr}z=2(t-e)/(t-1).
$$
这就是加上 $e\ne t$ 的用途。内部和还满足
$$
 \det S_0=D\,\frac{1-r^2}{(\lambda-1)^2}.
$$
若 $h\ne1$ 它可逆。若 $h=1$，代入 $r=1,\lambda=e$ 得
$$
 JS_0=\begin{pmatrix}-2&0\\2d&0\end{pmatrix},
 \qquad x=-\frac{e-1}{t-1}JS_0.
$$
从而必禁的奇异和对与 $x$ 共用无序线对。比例未必在 $H$，两种迹符号都须保留。这正好满足[乙型补全](lines.md)。

## 4　补上标量与零

任一核心都可用两个迹、行列式分别同为 $1$ 和同为 $-1$ 的可逆矩阵作 $s$ 不动点。每种用 $(a,b,(a(\tau-a)-\delta)/b,\tau-a)$ 给出 $q(q-1)$ 个选择，其中 $a\in K$、$b\in K^\times$，矩阵按行序列出，$\tau,\delta$ 是指定的迹、行列式，按迹非零知分别落在不同轨道，可以避开核心。在不动点 $X$ 处，积为 $(\det X)I$，和为 $(\operatorname{tr}X)I$。由于 $-1\notin H$ 且平方置换 $H$，这两轨道填满全部非零标量积与和。零固定。
