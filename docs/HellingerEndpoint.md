# 可行内指数集一定非空

记 $S(\alpha,\beta)$ 为式 (24) 的全称不等式。本文先从 KL 收缩系数的定义证明

$$
H_{\Phi_{1/2}}\le s^\ast.
$$

这里 $H_{\Phi_{1/2}}$ 指仓库中的后验函数熵，即后验的 $\Phi_{1/2}$ 均值减去先验的 $\Phi_{1/2}$ 值，且 $\Phi_{1/2}(p)=1-2\sqrt{p(1-p)}$。由逆函数恒等式，这正是 $S(1/2,1/2)$。定理 [admissible_half_half](../BinaryPair/HellingerKL.lean) 的证明只用 Lean 和 mathlib。

## 1. 只需取两个备选输入

记 $s=\Pr(X=1)$，$P_0,P_1$ 为 $X=0,1$ 时的条件输出分布，$Q=(1-s)P_0+sP_1$。若 $s=0$ 或 $1$，两边均为零。以下取 $0<s<1$。在 $s^\ast$ 的定义中分别代入备选输入概率 $0,1$，将两条不等式乘回分母后相加，得到

$$
D(P_0\Vert Q)+D(P_1\Vert Q)\le -\log(s(1-s))\,s^\ast.
$$

这里的对数是自然对数。对应代码见 [EndpointKL.lean](../BinaryPair/EndpointKL.lean)。

## 2. 对单个输出作分解

固定一个输出符号，令它在 $P_0,P_1,Q$ 下的概率分别为 $x,y,q$。当 $x+y>0$ 时，定义

$$
p=\frac{x}{x+y},\quad z=2p-1,\quad b=1-2s,\quad r=bz.
$$

因为 $2q=(x+y)(1+r)$，有下式，其中 $h_2$ 是以比特计的二元 Shannon 熵。

$$
x\log\frac{x}{q}+y\log\frac{y}{q}+b(x-y)
=(x+y)\big[\log 2\,(1-h_2(p))+r-\log(1+r)\big].
$$

[EndpointIdentity.lean](../BinaryPair/EndpointIdentity.lean) 也处理了 $x,y$ 之一为零时的加权对数。两者同时为零时，该输出对最终两边的贡献都为零。

## 3. 三条标量不等式

令 $k=1-\log 2$，$K=-\sqrt{s(1-s)}\log(s(1-s))$。需要的三个估计为

$$
h_2(p)\le 2\sqrt{p(1-p)},\qquad
r-\log(1+r)\ge kr^2,\qquad
K\le\log 2+kb^2 .
$$

- [EntropyHellinger.lean](../BinaryPair/EntropyHellinger.lean) 利用对称性取 $p=u/2$，$0\le u\le1$。设 $w=\sqrt{u(2-u)}$。差函数 $f(u)=\log 2\,(w-h_2(u/2))$ 满足 $f(0)=f(1)=f'(1)=0$，且 $f''(u)=(w-\log 2)/w^3$。它的二阶导数只能从负变正。如果区间内某处函数值为负，均值定理会先给出一个负的一阶导数，再给出一个正的一阶导数。结合 $f'(1)=0$，二阶导数必然先正后负，产生矛盾。这个通用论证在 [HellingerShape.lean](../BinaryPair/HellingerShape.lean)。
- [HellingerEndpoint.lean](../BinaryPair/HellingerEndpoint.lean) 考察 $g(r)=r-\log(1+r)-kr^2$ 在 $(-1,1]$ 上的导数 $r(1-2k(1+r))/(1+r)$。结合 $g(0)=g(1)=0$ 即得第二条。
- 同一模块令 $v=2\sqrt{s(1-s)}$。由 $-v\log v\le1-v$ 和 $1-v\le1-v^2=b^2$ 得 $K=v(\log 2-\log v)\le\log 2+kb^2$。

## 4. 将两个输出的贡献相加

记 $H=1-2\sqrt{p(1-p)}=1-\sqrt{1-z^2}$。由 $0\le H\le z^2$ 和上面的估计可得

$$
\log 2\,(1-h_2(p))+r-\log(1+r)
\ge (\log 2+kb^2)H\ge K H.
$$

乘以 $x+y$ 后右侧为 $K(x+y-2\sqrt{xy})$。对输出求和，线性项 $b(x-y)$ 抵消，于是

$$
D(P_0\Vert Q)+D(P_1\Vert Q)
\ge 2K\Big(1-\sum_j\sqrt{P_0(j)P_1(j)}\Big)
=-\log(s(1-s))\,H_{\Phi_{1/2}} .
$$

最后一步使用 [Hellinger.lean](../BinaryPair/Hellinger.lean) 的后验恒等式。与第一节合并，消去正因子 $-\log(s(1-s))$ 即得结论。

## 5. 式 (24) 的可行区域

[FeasibleRegion.lean](../BinaryPair/FeasibleRegion.lean) 用定理 3 把左下角的结论传递到每个外指数。此步使用 Chen–Nair 的两条复合性质。对所有 $1/2\le\alpha\le2$ 都有

$$
\{\beta\in[1/2,2]:S(\alpha,\beta)\}=[1/2,\beta_c(\alpha)] .
$$

因此 $\beta_c(\alpha)$ 总能取到。[猜想 1 的证明](Conjecture1.md) 给出 $\alpha<1$ 时 $\beta_c(\alpha)<2$，而 $1\le\alpha\le2$ 时由定理 1 得 $\beta_c(\alpha)=2$。

[OuterContinuity.lean](../BinaryPair/OuterContinuity.lean) 对固定内指数证明可行外指数集也是闭区间。由此 $\beta_c$ 的各个上水平集闭，所以它上半连续。再由单调性得到右连续性。把这个上半连续函数的下方区域限制在参数方块内，就得到紧的可行区域（`admissibleRegion_compact`）。这些结论没有用到论文中的数值表格。
