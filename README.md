# Sharp Rényi Φ-Entropy Bounds for Binary Pairs — Lean 4

对所提供的五页论文 *Sharp Rényi Φ-Entropy Bounds for Binary Pairs*
（Zijie Chen、Qianmian Guo、Chandra Nair）的 Lean 4 形式化源码。

**状态：主要定理的证明源码已写出；按用户要求，没有运行 Lean/Lake，也没有构建或内核验证。
这不是“全篇已通过 Lean 验证”的声明。命题 3 仍未证明，文稿中若干错误和数值/猜想内容另行标注。**

## 使用的可信前提

按用户授权，仅把以下两篇文献的结果作为外部数学假设，不重新形式化它们的证明：

1. Q. Guo, [A Sharp Mutual Information Bound for Binary Pairs](https://arxiv.org/abs/2611.02392v1), 2026。
2. Z. Chen and C. Nair, [On the Optimality of Dictator Functions and Isoperimetric Inequalities on Boolean Hypercubes](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BF-conj.pdf), ISIT 2024，extended author version。

全部外部假设集中在 [`BinaryPair/Trusted.lean`](BinaryPair/Trusted.lean)，共 18 个声明。
Chen–Nair 的归一化、对称性、区间范围、逆函数约定和两段复合凸性采用等价的 Φ 坐标包装；
跨越参数 1 的拼接、Jensen 转移、不等式和取等推导在本项目证明。
Guo 的 KL 系数范围、锐界及其取等条件、独立/DSBS 特例和 Z-channel 公式显式列出。
没有把本文的主定理、Hellinger 恒等式、反例或命题 3 作为公理。

`phi`、`phiInv`、`bernoulliKL`、`Pair.sstar` 均有具体数学定义，
没有用一个未解释的符号替代原来的熵或收缩系数。
可信假设的来源和适用范围见 [信任边界说明](docs/TrustBoundary.md)。

## 论文与代码对应

以下“证明”指已经写出证明项的源码，尚未通过编译验证。

| 论文内容 | 源码入口 | 状态 |
| --- | --- | --- |
| 二元信道、后验、期望、方差 | `Model.lean` | 包括确定输入和零概率输出 |
| 式 (3)、(5)、(9) 的函数 | `Functions.lean`、`Trusted.lean` | 具体定义 |
| 引理 1 与原文两段复合性质 | `Trusted.lean` | 授权的外部假设 |
| 引理 2：凹性、弦界、次可加性 | `Transfer.lean`、`Family.lean` | 证明源码 |
| 命题 1：Shannon、方差、Hellinger 端点 | `Main.lean`、`Endpoints.lean` | 证明源码 |
| 定理 1 及全部取等条件 | `theorem1`、`theorem1_eq_iff` | 证明源码 |
| 式 (13) 的达到最大值 | `sharp_maximum` | `IsGreatest`，包括区间端点 |
| 推论 1：后验方差界、取等及有理式 | `variance_bound`、`variance_eq_iff`、`Endpoints.lean` | 证明源码；χ² 的独立定义未展开 |
| 引理 3、命题 2 | `Examples.lean`、`Counterexample.lean` | 精确根式和对数反例 |
| 引理 4 | `Hellinger.lean`、`lemma4` | 不增加可信假设的代数证明 |
| 引理 5 | `extended_transfer` | 从两段结果证明跨段拼接 |
| 定理 2 | `theorem2`、`theorem2_dsbs_equality` | 全区间界及 DSBS 饱和 |
| Remark 3：均匀输入的半指数等号、η 最优 | `theorem2_half_equality`、`eta_optimal` | 对所有输入有效的替代系数必须 ≥ η |
| 定理 3、推论 2 | `theorem3`、`corollary2` | 显式补全参数范围 |
| 命题 3 | `Proposition3Statement` | **仅命题定义，未证明、未假设** |
| 猜想 1 | `Conjecture1Statement` | **仅命题定义** |
| 数值表格、优化搜索、临界指数小数 | 文稿审查记录 | 不作为形式证明 |
| 第 V-C 节局部展开和第 VI-A 节非退化分析 | 文稿审查记录 | 原文有错误；未形式化完整修正版 |

`OpenStatements.lean` 里的 `def ... : Prop` 仅描述问题，不提供该命题的证明。
其中 `violation_below_root` 显式要求严格单调性前提，不能当作命题 3 已完成。

## 为保证陈述正确所做的修正

- 当输入和超过 1 时，转移证明直接使用期望 ≤ 1，不在区间外调用转移性质。
- 推论 2 使用正确的逆函数方向 `Φβ⁻¹(t) ≤ Φ₂⁻¹(t)`。
- 定理 3 补全源指数范围。
- 后验使用两原子混合的期望；相同后验值和零输出概率均有定义。
- 不接受原文一般情形下的 `O(k⁴)` 余项，也不接受没有非退化条件的
  `s* = η ↔ s = s₀`。

完整说明见 [`docs/ManuscriptAudit.md`](docs/ManuscriptAudit.md)。
上述问题属于本文，不属于用户要求信任的两篇参考文献。

## 项目与检查

工具链固定为 Lean `v4.19.0`，mathlib 同一版本标签。没有自动构建的 CI。

本次只运行不调用 Lean 的静态检查：

```sh
python3 scripts/check_sources.py
```

它检查内部 import 完整性、循环依赖、证明占位符和外部公理白名单。
**该检查不检查 Lean 语法、类型、证明项或内核正确性。**

将来需要内核验证时，可以另行执行以下命令；本次没有执行：

```sh
lake update
lake exe cache get
lake build
lake env lean BinaryPair/AxiomAudit.lean
```

`AxiomAudit.lean` 提供各主结论的 `#print axioms` 命令，便于核查实际依赖。
未生成依赖锁文件或声称已成功编译。
