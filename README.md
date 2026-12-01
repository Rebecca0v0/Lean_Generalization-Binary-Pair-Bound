# Sharp Rényi Φ-Entropy Bounds for Binary Pairs — Lean 4

对所提供的五页论文 *Sharp Rényi Φ-Entropy Bounds for Binary Pairs*
（Zijie Chen、Qianmian Guo、Chandra Nair）的 Lean 4 形式化源码。

**状态：主要定理的证明源码已写出；按用户要求，没有运行 Lean/Lake，也没有构建或内核验证。
这不是“全篇已通过 Lean 验证”的声明。命题 3 的连续性、全区间严格递减、唯一零点及八位小数区间界已补齐证明源码。
区间算法的解析正确性已接到实际函数和导数；最终定理不再要求额外的证书 soundness 前提。**

## 使用的可信前提

按用户授权，仅把以下两篇文献的结果作为外部数学假设，不重新形式化它们的证明：

1. Q. Guo, [A Sharp Mutual Information Bound for Binary Pairs](https://arxiv.org/abs/2611.02392v1), 2026。
2. Z. Chen and C. Nair, [On the Optimality of Dictator Functions and Isoperimetric Inequalities on Boolean Hypercubes](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BF-conj.pdf), ISIT 2024，extended author version。

全部外部假设集中在 [`BinaryPair/Trusted.lean`](BinaryPair/Trusted.lean)，共 20 个声明。
Chen–Nair 的归一化、对称性、区间范围、逆函数约定和两段复合凸性采用等价的 Φ 坐标包装；
跨越参数 1 的拼接、Jensen 转移、不等式和取等推导在本项目证明。
Guo 的 KL 系数范围、锐界及其取等条件、独立/DSBS 特例、Z-channel 公式和带原始条件的内部信道比较显式列出。
原有连续性证明在参数 1 处使用 Chen–Nair Remark 6；新增证书公式层还通过幂级数直接证明了该处的可微性。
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
| 命题 3：连续性与唯一零点 | `Continuity.lean`、`AnalyticExcess.lean` | 证明源码，唯一零点位于 `(1/2,1)` |
| 命题 3：精确失效区间 | `Threshold.lean` | `E(a)>0 ↔ a<criticalIndex`，没有小数阈值假设 |
| 命题 3：归一化超额严格递减 | `StrictExcess.lean` | 在 `[1/2,1)` 的证明源码 |
| 命题 3：原始超额全区间严格递减 | `counterexampleExcess_strictAnti`、`proposition3` | 无额外 soundness 前提的证明源码 |
| 命题 3：小数零点 | `criticalIndex_decimal_bracket` | `0.87301452 < criticalIndex < 0.87301453` 的证明源码 |
| 区间证书的解析正确性 | `CertificateInterval.lean` 至 `CertificateReplay.lean` | 运算舍入、幂级数、指数余项、对数检查、真实函数导数及 362 段重放的完整源码链 |
| 猜想 1 | `Conjecture1Statement` | **仅命题定义** |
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
| 删除非退化条件的反例 | `constantChannelExample_equality_nonunique` | 精确反例源码 |

`OpenStatements.lean` 里的 `def ... : Prop` 仅描述问题，不提供该命题的证明。
早期 `violation_below_root` 保留其显式前提；后续 `failure_below_criticalIndex` 已独立证明失效区间，
不使用原始超额严格单调性的假设。`Proposition3.lean` 则通过经过解析证明的区间求值器，
补齐整个 `[1/2,2]` 上的严格递减。

新求值器的 Python 镜像已逐段复核，全部结果落在原有 362 段导数包围及 4 个端点包围内，
包括参数 1 的可去奇点。Lean 中每条记录使用普通 `by decide` 的有限有理数检查源码；
Python 输出和 JSON 都不作为公理。解析论证和重现方法见
[区间证书说明](docs/IntervalCertificate.md)。这些 `decide` 证明尚未执行。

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

本次运行不调用 Lean 的静态检查和外部区间证书复核：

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
**这些检查不检查 Lean 语法、类型、证明项或内核正确性。**

将来需要内核验证时，可以另行执行以下命令；本次没有执行：

```sh
lake update
lake exe cache get
lake build
lake env lean BinaryPair/AxiomAudit.lean
```

`AxiomAudit.lean` 提供各主结论的 `#print axioms` 命令，便于核查实际依赖。
未生成依赖锁文件或声称已成功编译。
