# 猜想 1 的非对称弱信道证明

固定 $1/2\leq\alpha<1$。我们构造输入均匀、输出分布固定的二元信道，使得对所有充分小的 $t>0$ 都有

$$
H_{\Phi_\alpha} > \Phi_\alpha\!\left(\frac{1-\sqrt{s^\ast}}2\right).
$$

这里“充分小”的范围可以依赖于 $\alpha$。这个量词顺序正好给出论文猜想 1。它与命题 3 中只使用一个固定 Z 信道得到的阈值不同。

## 1. 固定输出分布

取 $0<t<1/12$，按仓库的信道约定令

$$
s=\tfrac12,\qquad c=\tfrac34(1-t),\qquad d=\tfrac14(1-3t).
$$

于是 $k=1-c-d=3t/2$，$q=c+ks=3/4$。两个后验概率分别为 $(1+t)/2$ 和 $(1-3t)/2$。记 $f(z)=\Phi_\alpha((1-z)/2)$。由于 $f(0)=0$，

$$
H_{\Phi_\alpha}=\tfrac34 f(-t)+\tfrac14 f(3t).
$$

因此两个带符号偏差的二阶矩为 $3t^2$，四阶矩为 $21t^4$。

## 2. 在整个备选输入区间控制 KL 商

设 $D(x\Vert y)$ 是使用自然对数的 Bernoulli KL 散度。备选输入 $x=(1+z)/2$ 对应输出 $3(1+tz)/4$。对所有 $|z|\leq1$ 和 $|w|\leq1/6$ 有

$$
\begin{aligned}
 D((1+z)/2\Vert 1/2)&\ge z^2/2+z^4/12,\\
 D(3(1+w)/4\Vert 3/4)&\le 3w^2/2+w^3+12w^4.
\end{aligned}
$$

[ConjectureKL.lean](../BinaryPair/ConjectureKL.lean) 通过一阶导数给出这两个有限区间上的不等式。第一条包括 $z=\pm1$。设

$$
d_t=1-48t^2,\qquad S(t)=3t^2+\frac{2t^4}{d_t}.
$$

关键的平方分解为

$$
\begin{aligned}
&S(t)(z^2/2+z^4/12)-\bigl(3(tz)^2/2+(tz)^3+12(tz)^4\bigr)\\
&\hspace{1cm}=\frac{t^2z^2(d_t z-2t)^2/4+t^4z^4/6}{d_t}\geq0.
\end{aligned}
$$

当 $z\ne0$ 时分母散度为正，因此取所有备选输入的上确界得到 $0\le s^\ast\le S(t)\le 4t^2$。这一步允许 $z$ 随 $t$ 改变，包括 $z\to0$。它避免了对最优备选输入位置的假设。详见 [ConjectureChannel.lean](../BinaryPair/ConjectureChannel.lean) 中的 **sstar_bounds**。

## 3. 计算四阶项

令 $v=\log_2(\alpha)/(\alpha-1)$。把幂和的中心值提出后，有

$$
f(z)=\frac{1}{\alpha-1}
\left[\left(\frac{(1+z)^\alpha+(1-z)^\alpha}{2}\right)^v-1\right].
$$

[ConjectureTaylor.lean](../BinaryPair/ConjectureTaylor.lean) 在 1 处展开两个内层实幂至四阶，奇次项相消。再对外层实幂作二阶展开，[ConjecturePhi.lean](../BinaryPair/ConjecturePhi.lean) 得到

$$
\begin{aligned}
f(z)&=Az^2+ATz^4+o(z^4),\\
A&=\alpha v/2>0,\\
T&=(\alpha-2)(\alpha-3)/12+\alpha(\alpha-1)(v-1)/4.
\end{aligned}
$$

利用 $\alpha\log\alpha\geq\alpha-1$ 和 $\log2>3/5$ 可知

$$
12T-2
=2(1-\alpha)(\alpha+2)+3\alpha\log_2\alpha
\ge (1-\alpha)\left(2(\alpha+2)-\frac3{\log2}\right)>0.
$$

当 $\alpha=1$ 时严格间隙消失，这与 Shannon 边界一致。

## 4. 将严格间隙转化为反例

令 $\varepsilon=A(12T-2)/60$。对充分小的 $|z|$，展开式的余项绝对值不超过 $\varepsilon z^4$。把它分别用于 $-t,3t,\sqrt{s^\ast}$，并利用 $\sqrt{s^\ast}\le 2t$，得到

$$
\begin{aligned}
H_{\Phi_\alpha}&\ge 3At^2+21(AT-\varepsilon)t^4,\\
f(\sqrt{s^\ast})&\le A S(t)+(AT+\varepsilon)S(t)^2 .
\end{aligned}
$$

将下界减去上界后除以 $t^4$，极限为 $A(12T-2)-30\varepsilon>0$。这给出 [Conjecture.lean](../BinaryPair/Conjecture.lean) 的 **AsymmetricChannel.eventually_violation**。最后利用 [Quadratic.lean](../BinaryPair/Quadratic.lean) 从定义证明的 $\Phi_2^{-1}(u)=(1-\sqrt u)/2$，即得 **conjecture1**。

## 5. 对可行指数的推论

[Admissibility.lean](../BinaryPair/Admissibility.lean) 将上述反例与原来的定理 1 结合，得到在 $[1/2,2]$ 上 $S(\alpha,2)\iff\alpha\geq1$。其中 $\alpha\geq1$ 时的上界使用参考文献的结果。

对固定的 $\alpha$，令 $\beta_c$ 为 $[1/2,2]$ 内所有可行内指数的上确界。为证明闭性，对每一个二元对取 $p=\Phi_\alpha^{-1}(\max(0,H_{\Phi_\alpha}))$，则原不等式等价于 $\Phi_\beta(p)\leq s^\ast$。此时 $p$ 与 $\beta$ 无关，可直接用参数连续性。可行集因此闭且向下封闭。[Hellinger 端点证明](HellingerEndpoint.md) 与定理 3 保证了论文范围内该集合含有 $1/2$，所以最大值一定属于集合。于是

$$
S(\alpha,\beta)\iff \beta\leq\beta_c(\alpha)
\qquad (1/2\leq \beta\leq2).
$$

由定理 3 得 $\beta_c$ 非递减，而且 $\beta_c(\alpha)=2$ 当且仅当 $\alpha\geq1$。在 $1/2\leq\alpha<1$ 时，严格界 $\beta_c(\alpha)<2$ 单独由闭性和反例推出，未使用任何文献假设。

还可以固定任意 $a_0\in[1/2,1)$。由 [FeasibleRegion.lean](../BinaryPair/FeasibleRegion.lean) 中的 `exists_uniform_violation`，存在同一个二元对和 $2$ 的一个邻域，使该二元对对所有 $1/2\leq\alpha\leq a_0$ 以及邻域中的所有 $\beta$ 都违反式 (24)。这里先用前述固定自变量的等价形式在 $a_0$ 处保留严格不等式，再用转移定理的逆否命题将违反范围延伸到更小的外指数。此结论并未把 $a_0$ 取成 $1$。
