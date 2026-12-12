# Sharp Rényi Φ-Entropy Bounds for Binary Pairs — Lean 4

论文 *Sharp Rényi Φ-Entropy Bounds for Binary Pairs*
（Zijie Chen、Qianmian Guo、Chandra Nair）的 Lean 4 形式化。

**验证状态**　Lean 4.19.0 全库构建 `lake build` 已通过，包括命题 3 的全部区间证书。
核心公理检查和全库 98 项公理报告均已通过。猜想 1 和 `S(1/2,1/2)` 的证明仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。
全库仍显式使用两篇参考文献的 6 条假设，详见[信任边界](docs/TrustBoundary.md)。

**猜想 1 已证明。** 对每个固定的 `1/2 ≤ α < 1`，沿同一条非对称弱信道路径，
所有充分小的正参数都给出反例。结合定理 1，论文范围内有 **`S(α,2) ↔ 1 ≤ α`**。
证明使用全输入区间上的 KL 商界和中心四阶展开，详见[数学推导与代码对应](docs/Conjecture1.md)。

另一方面，直接比较两个端点输入下的 KL 散度得到 **`S(1/2,1/2)`**。
由定理 3，每个 `α ∈ [1/2,2]` 的可行内指数集都恰为闭区间 `[1/2, βc(α)]`。
临界值总能取到，非递减且右连续。详见[端点证明和可行区域](docs/HellingerEndpoint.md)。

[核心模块](BinaryPair/Core.lean) 与[完整入口](BinaryPair.lean) 分开构建。
命题 3 的八位小数界可通过 `BinaryPair.DecimalBracket` 单独检查。原始超额全区间严格递减还要检查导数证书。
构建和检查范围见[项目与检查](#项目与检查)。

## 使用的可信前提

外部数学假设来自以下两篇文献：

1. Q. Guo, [A Sharp Mutual Information Bound for Binary Pairs](https://arxiv.org/abs/2611.02392v1), 2026。
2. Z. Chen and C. Nair, [On the Optimality of Dictator Functions and Isoperimetric Inequalities on Boolean Hypercubes](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BF-conj.pdf), ISIT 2024，extended author version。

全部外部假设集中在 [Trusted.lean](BinaryPair/Trusted.lean)，由 20 个减至 6 个。
Chen–Nair 的两段复合性质各保留一条。Guo 的 Shannon 锐界、取等条件、Z 信道公式和
带原始非退化条件的内部信道比较各保留一条。
归一化、对称性、严格单调性、逆函数、Shannon 极限、KL 数据处理及系数范围均已写出直接证明。
DSBS 的 KL 系数由 Shannon 取等条件推出。

[Conjecture.lean](BinaryPair/Conjecture.lean) 和 [HellingerKL.lean](BinaryPair/HellingerKL.lean)
的依赖图均不含 `Trusted.lean`。前者给出反例族，后者证明 Hellinger 熵不超过输入相关的 KL 收缩系数。
[CoreAudit.lean](BinaryPair/CoreAudit.lean) 检查传递依赖，区分 Lean 基础公理与上述文献假设。

`phi`、`phiInv`、`bernoulliKL`、`Pair.sstar` 均有具体数学定义，
没有用一个未解释的符号替代原来的熵或收缩系数。
可信假设的来源和适用范围见 [信任边界说明](docs/TrustBoundary.md)。

## 论文与代码对应

下表列出各项证明的入口。核心模块覆盖主定理及定性分析，完整入口另外包含数值证书及其推论。

| 论文内容 | 源码入口 | 状态 |
| --- | --- | --- |
| 二元信道、后验、期望、方差 | `Model.lean` | 包括确定输入和零概率输出 |
| 式 (3)、(5)、(9) 的函数 | `Functions.lean`、`Definitions.lean` | 具体定义 |
| 引理 1、逆函数和参数 1 的可去奇点 | `Quadratic.lean`、`SpatialOrder.lean`、`Inverse.lean`、`ShannonLimit.lean` | 从具体定义推导 |
| KL 系数取值范围 | `bernoulliKL_data_processing`、`sstar_mem_formula` | 包括零概率输出 |
| 原文两段复合性质 | `Trusted.lean` | 文献假设 |
| 引理 2：凹性、弦界、次可加性 | `Transfer.lean`、`Family.lean` | 已证明 |
| 命题 1：Shannon、方差、Hellinger 端点 | `Main.lean`、`Endpoints.lean` | 已证明 |
| 定理 1 及全部取等条件 | `theorem1`、`theorem1_eq_iff` | 已证明 |
| 式 (13) 的最大值及其达到性 | `sharp_maximum` | `IsGreatest`，包括区间端点 |
| 推论 1：后验方差界、取等及有理式 | `variance_bound`、`variance_eq_iff`、`Endpoints.lean` | 已证明 |
| 推论 1 的 χ² 表述 | `ChiSquare.lean` | 四格 Pearson 散度、方差与局部系数恒等式、锐界及取等条件 |
| 引理 3、命题 2 | `Examples.lean`、`Counterexample.lean` | 精确根式和对数反例 |
| 引理 4 | `Hellinger.lean`、`lemma4` | 不增加可信假设的代数证明 |
| 引理 5 | `extended_transfer` | 从两段结果证明跨段拼接 |
| 定理 2 | `theorem2`、`theorem2_dsbs_equality` | 全区间界及 DSBS 饱和 |
| Remark 3：均匀输入的半指数等号、η 最优 | `theorem2_half_equality`、`eta_optimal` | 对所有输入有效的替代系数必须 ≥ η |
| 定理 3、推论 2 | `theorem3`、`corollary2` | 显式补全参数范围 |
| 命题 3：连续性与唯一零点 | `Continuity.lean`、`AnalyticExcess.lean` | 已证明，唯一零点位于 `(1/2,1)` |
| 命题 3：精确失效区间 | `Threshold.lean` | `E(a)>0 ↔ a<criticalIndex`，没有小数阈值假设 |
| 命题 3：归一化超额严格递减 | `StrictExcess.lean` | 已证明在 `[1/2,1)` 上严格递减 |
| 命题 3：原始超额全区间严格递减 | `counterexampleExcess_strictAnti`、`proposition3` | 已核验，无额外数值假设 |
| 命题 3：零点的有理数包围 | `criticalIndex_decimal_bracket` | 已核验 `0.87301452 < criticalIndex < 0.87301453` |
| 区间证书的解析正确性 | `CertificateInterval.lean` 至 `CertificateReplay.lean` | 运算舍入、幂级数、指数余项、对数检查、真实函数导数及 362 段重放的完整证明 |
| 猜想 1 | `AsymmetricChannel.eventually_violation`、`conjecture1` | 整个 `[1/2,1)` 的反例族 |
| 式 (24) 的 Hellinger 端点 | `HellingerKL.lean` | 从 KL 两个端点测试证明 `S(1/2,1/2)` |
| 式 (24) 的临界内指数 | `Admissibility.lean`、`FeasibleRegion.lean` | 每个可行内指数集均有最大值，且 βc = 2 当且仅当 α ≥ 1 |
| 式 (24) 的可行区域 | `OuterContinuity.lean`、`admissibleRegion_compact` | 可行区域紧，βc 非递减、上半连续、右连续 |
| 数值表格、优化搜索 | 文稿审查记录 | 不作为形式证明 |
| 第 V-C 节局部展开 | `LocalAnalysis.lean` | 精确三/四阶矩、Taylor 分解、Shannon 三阶导数和非零三次系数 |
| 一般弱信道的实际二阶展开 | `WeakChannel.lean` | 任意内部 `s,c₀`，实际熵为精确 `q(k)` 二次项加 `o(k²)`；给出熵除以 `k²` 的极限 |
| 原文 `O(k⁴)` 断言的实际 Shannon 反例 | `ShannonAsymptotic.lean` | 余项除以 `k³` 趋于 `-27/(256 log 2)`，右侧不是 `O(k⁴)` |
| 式 (18) 的 Shannon 例外 | `shannon_curvature_ratio` | 精确证明 `ρ₁(s)=1`，不能声称唯一取等输入 |
| 一般参数二阶导数与中心曲率 | `Curvature.lean` | `κₐ = 4a log₂(a)/(a-1)`；所有正参数下 `κₐ>0` |
| 实际 Φ 函数的二阶 Taylor 极限 | `CurvatureTaylor.lean` | 内部光滑性、`o((p-s)²)` 余项及 `Φₐ/Φ₁→κₐ/κ₁` 的中心极限 |
| 式 (18) 的下半区间 | `CurvatureBoundary.lean` | 所有 `0<a<1` 的 `ρₐ(p)p^(1-a)→a`、无界性及单位界失败 |
| 曲率上界的端点 | `curvatureRatio_one_maximum`、`curvatureRatio_two_maximum` | `a=1,2` 最大值为 1；`a=2` 唯一在均匀输入取等 |
| 式 (18) 的完整最大值分类 | `CurvatureUpper.lean`、`CurvatureClassification.lean` | 对 `0<a≤2`，曲率比有界（等价于最大值为 1）当且仅当 `a≥1` |
| 式 (18) 的完整取等分类 | `CurvatureStrict.lean`、`curvatureRatio_eq_one_iff_shannon_or_half` | 对 `1≤a≤2`，`ρₐ(p)=1 ↔ a=1 ∨ p=1/2` |
| 第 VI-A 节局部系数最大值 | `ChannelCoefficient.lean` | 平方差恒等式、局部界、内部信道唯一最大输入和最大值 |
| 第 VI-A 节 KL 系数比较 | `interior_sstar_le_eta`、`interior_sstar_eq_eta_iff` | 保留 Guo 原始非退化条件 |
| 删除非退化条件的反例 | `constantChannelExample_equality_nonunique` | 精确反例 |

`Definitions.lean` 中的 `Conjecture1Statement` 在 `Conjecture.lean` 中证明。
早期 `violation_below_root` 保留其显式前提；后续 `failure_below_criticalIndex` 已独立证明失效区间，
不使用原始超额严格单调性的假设。`Proposition3.lean` 使用已证明正确的区间求值器，
进一步证明了原始超额在整个 `[1/2,2]` 上严格递减。

Lean 通过 `decide +kernel` 逐行核验了 **362 段导数区间和 4 个端点**，检查了分区覆盖性、
记录顺序及其与真实函数的对应关系。参数 1 处通过收敛级数处理可去奇点。
Python 的独立有理数复核也已通过。Python 输出和 JSON 均不作为公理。
详见[区间证书说明](docs/IntervalCertificate.md)。

## 为保证陈述正确所做的修正

- 当输入和超过 1 时，转移证明直接使用期望 ≤ 1，不在区间外调用转移性质。
- 推论 2 使用正确的逆函数方向 `Φβ⁻¹(t) ≤ Φ₂⁻¹(t)`。
- 定理 3 补全源指数范围。
- 后验使用两原子混合的期望；相同后验值和零输出概率均有定义。
- 不接受原文一般情形下的 `O(k⁴)` 余项，也不接受没有非退化条件的
  `s* = η ↔ s = s₀`。

连续性、解析性和归一化单调性如何给出唯一阈值，见 [后续证明说明](docs/FollowupProofs.md)。
完整文稿审查见 [`docs/ManuscriptAudit.md`](docs/ManuscriptAudit.md)。
上述问题属于本文，不属于用户要求信任的两篇参考文献。

## 项目与检查

工具链固定为 Lean `v4.19.0`，mathlib 同一版本标签。没有自动构建的 CI。

静态检查和外部区间证书复核可独立运行：

```sh
python3 scripts/check_sources.py
python3 scripts/certify_counterexample.py --verify docs/counterexample_certificate.json
python3 scripts/export_interval_certificate.py --check
python3 scripts/export_analytic_certificate.py --check
```

第一个检查内部 import 完整性、循环依赖、证明占位符和外部公理白名单；
第二个只用整数与 `Fraction` 算术重新计算所有区间包围。
第三个检查 Lean 中的有理数证书与 JSON 确定性导出一致。
第四个重放新的解析检查算法，并核对程序及带证明字段的数据导出一致。
**这些 Python 命令不调用 Lean，证明项由下方的 Lean 构建检查。**

依赖版本记录在 `lake-manifest.json`。以下命令可分别复核两个独立证明、核心模块和公理边界。
`lake exe cache get` 为可选的 mathlib 加速步骤，无法获取预编译缓存时 Lake 可从源码构建。

```sh
lake build BinaryPair.Conjecture
lake build BinaryPair.HellingerKL
lake build BinaryPair.Core
lake env lean BinaryPair/CoreAudit.lean
```

只检查小数界可运行 `lake build BinaryPair.DecimalBracket`。完整构建会核验所有导数区间，
首次计算较慢，后续运行可以复用已完成的批次。

```sh
lake build
lake env lean BinaryPair/AxiomAudit.lean
```
