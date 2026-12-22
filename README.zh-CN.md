# 实子环上移位等价类的本原矩阵代表

[English](README.md) | **简体中文**

本仓库包含论文 *Primitive representatives of shift equivalence classes over real subrings* 及配套的 Boyle–Handelman 广义谱猜想（Generalized Spectral Conjecture，简称 GSC）的完整、自洽 Lean 4 形式化证明，涵盖任意含幺实子环 $S \subset \mathbb{R}$ 上的弱形式（移位等价）与强形式（强移位等价）。

论文所陈述的全部编号结果与实现结论均在 18 个 Lean 4 模块中具有闭合证明（共 34,253 行 Lean 源码、3,538 条受审计的项目自有声明（含 3,001 个定理证明体）、38 条规范论文声明集中导出于 [`GeneralizedSpectralConjecture/PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean)）。部分辅助恒等式与见证构造位于证明体中；论文附录 A 与下方状态表逐项列明了公开声明覆盖范围，并清晰区分证明体内部构造与归档脚本中的补充核验。全库在 `warningAsError = true`（`lake --wfail build`）下零错误、零警告通过编译，20 个 Lean 文件的去注释/去字符串词法扫描零违规（全部 18 个库模块及 `tools/StatementCheck.lean` 中零出现 `sorry`、`admit`、自定义 `axiom`、`unsafe`、`opaque`、`partial`、`native_decide`、`implemented_by`、`extern`，`tools/Audit.lean` 仅在安全枚举模式匹配中使用 `.partial`），[`tools/StatementCheck.lean`](tools/StatementCheck.lean) 与 [`tools/Audit.lean`](tools/Audit.lean) 均通过结构化 `Name.isPrefixOf` 与 `!isPrivateName` 直接遍历真实环境 `env.constants.map₁` 执行 `PaperStatements.*` 公开导出集合（含嵌套与下划线前缀公开名）的双向精确比对，同时将全部 38 条规范声明与显式重述签名执行对齐宇宙参数后的完整类型 `Meta.isDefEq` 校验，且全部项目自有声明均严格归约到 Lean 4 三大标准公理 `propext`、`Classical.choice` 与 `Quot.sound`。[形式化状态与验证记录](docs/FORMALIZATION_STATUS.zh-CN.md)

## 问题背景与论文

Boyle 与 Handelman（*The spectra of nonnegative matrices via symbolic dynamics*, *Ann. of Math.* **133** (1991), p. 253；亦见 *Trans. Amer. Math. Soc.* **336** (1993), p. 124）提出了移位等价层面的广义谱猜想，Boyle 与 Handelman 进一步提出了强移位等价版本（见 Boyle, *Symbolic dynamics and matrices*, IMA Vol. Math. Appl. **50**, 1993, Section 8.4）：刻画含幺实子环 $S \subset \mathbb{R}$ 上有限方阵 $B$ 何时在 $S$ 上移位等价（或强移位等价）于 $S$ 上的本原矩阵。Kim、Ormes 与 Roush（*J. Amer. Math. Soc.* **13** (2000), 773–806）解决了非零谱层面的整数谱猜想；Boyle 与 Schmieding（*Groups and Graphs, Designs and Dynamics*, LMS Lecture Note Ser. 491, 2024, Section 4.11）将弱/强广义谱猜想分列，并将二维整数二次情形单列为 Problem 4.11.6。

论文完整证明了定理 1.1 在任意含幺实子环 $S \subset \mathbb{R}$ 上弱/强移位等价的必要性与充分性，在第 7 节给出了不依赖一般插值引理的二维整数二次直接证明及显式阶数界 $\le 9L + 27$（$O(\sqrt{b}\log(2b))$），并在第 8 节给出区分谱实现与移位等价实现的精确矩阵族与实现证书。

| 文件 | 内容 |
| --- | --- |
| [论文 PDF](paper/generalized-spectral-conjecture.pdf) | 含附录 A Lean 对应表的完整英文论文，27 页 |
| [LaTeX 源码](paper/generalized-spectral-conjecture.tex) | 可单文件编译的 arXiv 规范 LaTeX 源码（四边距均 $> 1$ 英寸、零警告） |
| [补充复算脚本](supplementary/checks/) | 归档 Python 数值抽检与辅助诊断脚本 |
| [回归测试套件](tests/) | 解析器单测（48 组用例）与 3 类隔离导出反例测试 |

## 主要命题与范围

下表所有 `PaperStatements.*` 声明均位于命名空间 `GeneralizedSpectralConjecture.PaperStatements`（[`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean)）。

| 论文条目 | Lean 声明 | 所属模块与范围 |
| --- | --- | --- |
| 定理 1.1（充分性） | `PaperStatements.theorem_1_1_sufficiency`、`PaperStatements.theorem_1_1_integer_sufficiency` | [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean) — 任意含幺 $S \subset \mathbb{R}$ 及 $\mathbb{Z}$ 上的弱/强 GSC 充分性。 |
| 定理 1.1（必要性与充要等价） | `PaperStatements.theorem_1_1_necessity`、`PaperStatements.theorem_1_1_iff`、`PaperStatements.theorem_1_1_integer_iff` | [`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) — Perron–Frobenius 主特征值与迹/Möbius 反演必要性及完整等价。 |
| 命题 2.1 | `PaperStatements.proposition_2_1_dense`、`PaperStatements.proposition_2_1_integer` | [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) — 具有单主极点 $\delta$ 的标量有理返回级数 $R_* = 1 - p/D$（稠密情形与整数情形）。 |
| 引理 2.2 | `PaperStatements.lemma_2_2_scalar_peeling` | [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) — 沿 $D$ 的 $m$ 个因子的有限多项式尾分解。 |
| 命题 3.1 | `PaperStatements.proposition_3_1_polynomial_normalization_seq`、`PaperStatements.proposition_3_1_polynomial_normalization` | [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) — 矩阵束多项式幺模正规化的逐字 `Tendsto` 序列形式与 $\varepsilon$-逼近形式 $P_L = U_L (I - tB) V_L \to \operatorname{diag}(p, 1, \ldots, 1)$。 |
| 引理 3.2 与 3.3 | `PaperStatements.lemma_3_2_integer_unit_interpolation_pointSet`、`PaperStatements.lemma_3_2_integer_unit_interpolation_openUnitDisk`、`PaperStatements.lemma_3_2_integer_unit_interpolation`、`PaperStatements.lemma_3_3_integer_two_entry` | [`IntegerInterpolation.lean`](GeneralizedSpectralConjecture/IntegerInterpolation.lean)、[`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) — 整个开单位圆盘 $\mathbb{D}$ 上无零点整系数全纯单位插值（及闭子圆盘 $\mathcal{A}_r(\mathbb{Z})$ 推论）与二元列约化。 |
| 引理 4.1 与 5.1 | `PaperStatements.lemma_4_1_graph_mixing_eventually`、`PaperStatements.lemma_4_1_graph_mixing`、`PaperStatements.lemma_5_1_graph_assembly_abstract`、`PaperStatements.lemma_5_1_graph_assembly` | [`GraphAssembly.lean`](GeneralizedSpectralConjecture/GraphAssembly.lean) — 幺模混合矩阵 $T$（逐字 `∀ᶠ L` 序列与打包见证）及共享辅助链加权延迟图装配（纯系数抽象形式与打包形式）。 |
| 命题 6.1、6.3 与引理 6.2 | `PaperStatements.proposition_6_1_graph_module_privatePath`、`PaperStatements.proposition_6_1_graph_module`、`PaperStatements.lemma_6_2_shiftEquivalent_of_dimModule`、`PaperStatements.strongShiftEquivalent_of_elemPolyEquiv` | [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean)、[`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean)、[`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) — 基于保留 `hK_def` 的同阶 `GraphMixingData` 的 Laurent/多项式表示保持（私有路径细分与终点后缀共享）、维数模判据及自洽 Higman 线性化（由 `IsElemPoly` 提升至强移位等价）。 |
| 命题 7.1 与 7.2 | `PaperStatements.proposition_7_1_quadratic_direct`、`PaperStatements.proposition_7_2_quadratic_size_bound`、`PaperStatements.proposition_7_2_quadratic_asymptotic_bound` | [`QuadraticDirect.lean`](GeneralizedSpectralConjecture/QuadraticDirect.lean) — 二维整数直接证明（Problem 4.11.6）、显式 $\le 9L + 27$ 阶数上界与显式渐近 $O(\sqrt{b}\log(2b))$ 阶数上界。 |
| 命题 8.1、8.2、8.3 与最优见证 | `PaperStatements.proposition_8_1_order_three_family`、`PaperStatements.proposition_8_1_order_three_all_mod3`、`PaperStatements.proposition_8_2_rank_two_trace_bound`、`PaperStatements.example_bh1993_optimal_order4`、`PaperStatements.proposition_8_3_minimum_order_four_family`、`PaperStatements.example_M_optimal_order3` | [`Examples.lean`](GeneralizedSpectralConjecture/Examples.lean) — 谱实现与移位等价最小阶数分离（$h = 9q + 5$ 及一般正 $h \equiv 2 \pmod 3$）、秩二迹上界（$M \le d + 2 \le \operatorname{tr} B + 2$）、1993 年 $B_0$ 的 4 阶最优解（含 $A_0^3$ 的最小元等于 2 与下界证明）、最小阶 4 无穷族（显式公开 $X, Y$ 与滞后 2 四式）及基准矩阵 $M$ 的 3 阶最优解。 |
| 具体内核证书（第 8 节） | `PaperStatements.example_uniform_family_order31`、`PaperStatements.example_B33_order31_lag29`、`PaperStatements.example_B313_order31_lag29`、`PaperStatements.example_M_order31_from_family`、`PaperStatements.example_forward_diag8_J2_order33`、`PaperStatements.example_nonfield_Z_sqrt2_half_order20`、`PaperStatements.example_laurent_two_hub_two_stage_order23` | [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) — 显式规范 31 阶矩阵 `fam31Mat`（$B_{u,v}$ 族及 $B_{3,3}$、$B_{3,13}$、$M$ 的滞后 29 四式证书，并公开锁定 `fam31Mat 3 3` 恰有 67 个非零元以及 $I + \mathrm{fam31Mat}\,3\,3$ 的整数 Smith 标准型 $\operatorname{diag}(1^{[29]}, 3, 3)$）；显式规范 33 阶矩阵 $A = \mathrm{fwd33Mat}$（$\operatorname{diag}(8, J_2(-1))$、$A$ 恰有 102 个非零元、特征多项式、$I + A$ 的整数 Smith 标准型 $\operatorname{diag}(1^{[31]}, 9, 0)$、$(I+A)^k$ 在 $k=1$ 与 $k\ge 2$ 时的有理零度 $1, 2$ 及滞后 21 四式证书）；$\mathbb{Z}[\sqrt{2}, 1/2]$ 上 20 阶非域证书（含非域证明、显式 $B$、$B$ 与 $A$ 共同的 Jordan 块 2,1,1、经清分母 PLU 恒等式验证的 $\det P = 2^{28}$、SSE 与滞后 3 SE）；以及 23 顶点双枢纽 Laurent 链证书（公开锁定 $A^{11} > 0$ 与 $\det C_{23} = 1$）。 |

### 自洽强移位等价证明

在 Lean 形式化中，任意含幺实子环 $S \subset \mathbb{R}$ 上的强移位等价结论完全自洽，不依赖外部比较定理：私有路径消元与辅助阶段消元均直接在 $S[t]$ 上通过初等行列剪切完成（因为每个阶段关系 $(-t, Q(t))$ 满足 $Q(0) = 1$，即 $Q(t) = 1 - tq(t)$，无需对 $t$ 求逆或状态分裂），从而直接得到 $(I - tA) \oplus I$ 与 $(I - tB) \oplus I$ 在 $S[t]$ 上的初等多项式等价；随后 [`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) 中的 `strongShiftEquivalent_of_elemPolyEquiv` 通过 Higman 线性化与换位子分解直接将其提升为 $S$ 上的强移位等价（论文命题 6.3 给出完全自洽的证明；参见 Boyle–Schmieding, *J. Reine Angew. Math.* **752** (2019), 63–104 / arXiv:1501.04695v2, 定理 7.2；本文的 `IsElemPoly` 生成群同时包含常可逆矩阵 $\mathrm{GL}_n(S)$）。

## 模块结构

| 模块 | 行数 | 功能说明 |
| --- | ---: | --- |
| [`GeneralizedSpectralConjecture.lean`](GeneralizedSpectralConjecture.lean) | 30 | 根入口模块，汇总导入全部 17 个子模块 |
| [`Defs.lean`](GeneralizedSpectralConjecture/Defs.lean) | 345 | 核心定义（`IsPrimitive`、`ShiftEquivalent`、`StrongShiftEquivalent`、`HasDominantSimplePositiveEigenvalue`、`DenseTraceCondition`、`IntegerTraceCondition`） |
| [`SubringDichotomy.lean`](GeneralizedSpectralConjecture/SubringDichotomy.lean) | 672 | 含幺实子环二分法（$S = \mathbb{Z}$ 或在 $\mathbb{R}$ 中稠密）与 $\rho = 1$ 幂等边界情形 |
| [`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean) | 1,228 | 维数模 $\mathcal{D}_C$ 构造与引理 6.2 |
| [`WeightedSeries.lean`](GeneralizedSpectralConjecture/WeightedSeries.lean) | 1,132 | 加权幂级数范数 $\|\cdot\|_\beta$ 与部分分式系数界 |
| [`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) | 2,047 | 初等多项式等价与强移位等价的 Higman 线性化桥梁 |
| [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) | 2,756 | 命题 2.1（稠密情形与整数情形）与引理 2.2（标量剥离） |
| [`HolomorphicRing.lean`](GeneralizedSpectralConjecture/HolomorphicRing.lean) | 1,358 | 解析环 $\mathcal{A}_r(S)$、Cauchy 截断序列（`Tendsto`）与矩阵束范数收敛 |
| [`DenseNormalization.lean`](GeneralizedSpectralConjecture/DenseNormalization.lean) | 1,800 | 实分块三角化、$\mathrm{SL}_\ell(S)$ 稠密逼近与 Schur 补对角化 |
| [`IntegerInterpolation.lean`](GeneralizedSpectralConjecture/IntegerInterpolation.lean) | 3,516 | 引理 3.2（整个开单位圆盘无零点整系数全纯单位插值及闭子圆盘推论） |
| [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) | 2,211 | 引理 3.3（二元列约化）、整系数矩阵束正规化与命题 3.1（`Tendsto` 序列与 $\varepsilon$-形式） |
| [`GraphAssembly.lean`](GeneralizedSpectralConjecture/GraphAssembly.lean) | 2,455 | 引理 4.1 与 5.1（含纯系数抽象形式）、加权延迟图装配、路径细分与本原性证明 |
| [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean) | 2,538 | 命题 6.1 与定理 1.1 充分性（任意含幺 $S \subset \mathbb{R}$ 及 $\mathbb{Z}$ 上的弱/强 GSC） |
| [`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) | 1,689 | Perron–Frobenius 谱支配、闭路 Möbius 反演与定理 1.1 必要性及充要等价 |
| [`QuadraticDirect.lean`](GeneralizedSpectralConjecture/QuadraticDirect.lean) | 2,935 | 命题 7.1 与 7.2（二维整数直接证明、$\le 9L + 27$ 显式界与 $O(\sqrt{b}\log(2b))$ 渐近界） |
| [`Examples.lean`](GeneralizedSpectralConjecture/Examples.lean) | 1,447 | 命题 8.1（$h = 9q + 5$ 及一般正 $h \equiv 2 \pmod 3$）、8.2（$M \le d + 2 \le \operatorname{tr} B + 2$）、8.3（显式 $X, Y$ 与滞后 2 四式），1993 年 $B_0$ 的 4 阶最优解与 $M$ 的 3 阶最优解 |
| [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) | 5,948 | 内核检验的显式 `fam31Mat`（$B_{u,v}$ 与 $B_{3,3}, B_{3,13}, M$ 滞后 29，含 $B_{3,3}$ 的 67 非零元与整数 Smith 标准型）、显式 `fwd33Mat`（Smith 标准型、零度 $1, 2$、滞后 21）、20 阶（$\mathbb{Z}[\sqrt{2}, 1/2]$）及 23 阶 Laurent 链证书 |
| [`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean) | 146 | 与论文附录 A 一一对应的 38 条规范导出声明 |
| **合计（18 个模块）** | **34,253** | **3,538 条受审计的项目自有声明（含 3,001 个定理证明体）** |

## 复现编译与审计

环境在 [`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json) 中固定为 Lean `4.33.1`（`leanprover/lean4:v4.33.1`，编译器提交 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`）及 Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。

```bash
git clone https://github.com/intern233/generalized-spectral-conjecture.git
cd generalized-spectral-conjecture
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify_release.py
```

[`tools/verify_release.py`](tools/verify_release.py) 自动执行六项门禁校验：
1. **源码清单与导入闭包预检**：对照 [`source_inventory.json`](source_inventory.json) 逐项校验 18 个模块的 SHA-256 哈希、字节数/行数，以及工具链、`lakefile.toml`、`lake-manifest.json`、`tools/Audit.lean`、`tools/StatementCheck.lean` 与 `tools/verify_release.py` 哈希。
2. **去注释/去字符串词法扫描**：扫描全部 20 个 `.lean` 文件（18 个项目模块 + `tools/StatementCheck.lean` + `tools/Audit.lean`），按规则零违规（18 个库模块与 `tools/StatementCheck.lean` 中 `sorry`、`admit`、`axiom`、`unsafe`、`opaque`、`partial`、`native_decide`、`implemented_by`、`extern`、`sorryAx`、`ofReduceBool`、`trustCompiler` 均为 0 命中，`tools/Audit.lean` 仅在安全枚举模式匹配中豁免 `.partial`）。
3. **严格构建**：在 [`lakefile.toml`](lakefile.toml) 启用 `warningAsError = true` 条件下执行 `lake --wfail build`。
4. **显式重述、`Meta.isDefEq` 与真实导出集合核验**：执行 `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean`，将全部 38 条 `PaperStatements.*` 规范声明对照显式重述签名执行对齐宇宙参数后的完整类型 `Meta.isDefEq` 等价检查（`STATEMENT_CHECK_DEFEQ_PASSED 38`），并通过结构化 `Name.isPrefixOf` 与 `!isPrivateName` 直接遍历 `env.constants.map₁` 执行双向导出集合守卫（覆盖嵌套与下划线前缀公开名、排除私有名，输出 `STMT_EXPORTS ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`），由 `tools/verify_release.py` 严格校验精确结束标记、签名行格式与唯一守卫行。
5. **模块归属三大公理审计与真实导出集合守卫**：执行 `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean`，通过结构化 `Name.isPrefixOf` 与 `!isPrivateName` 直接遍历 `env.constants.map₁` 验证真实 `PaperStatements.*` 公开声明集合（`ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`，无缺项、重名或多余项），并由 `tools/verify_release.py` 严格校验计数行格式、公理列表、唯一结束标记以及守卫行与五类汇总行各恰出现一次，并核验全部 18 个模块的 3,538 条项目自有声明（含通过 `ConstantInfo.getUsedConstantsAsSet` 与递归器规则扫描全部 3,001 个定理证明体；检查零 `@[extern]`/`@[implemented_by]`/手写 `partial`，并由 `verify_release.py` 严格解析校验 `compiler_partial_aux = 3 (self_edges=3, nonself_refs=0)`）与全部 38 条 `PaperStatements.*` 声明仅依赖 `[propext, Classical.choice, Quot.sound]`。
6. **内核重放**：执行 `LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture`，对全部 18 个模块中的可重放声明执行内核重放（按 Lean 源码 `Lean/Replay.lean`，内核重放跳过上述 3 个运行时 `._unsafe_rec` 辅助常量）。

服务器端完整验证回执保存在 [`docs/validation-2026-12-21.json`](docs/validation-2026-12-21.json)。

## 许可协议

本项目采用 [Apache 2.0 许可协议](LICENSE)发布。第三方依赖保留各自许可协议。
