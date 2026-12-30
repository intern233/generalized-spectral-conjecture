# 实子环上移位等价类的本原矩阵代表

[English](README.md) | **简体中文**

Mingfang Ji、Tao Xie 和 Wei Yang 的[论文](paper/generalized-spectral-conjecture.pdf)证明了任意含幺实子环上的 Boyle–Handelman 广义谱猜想的弱形式与强形式。论文在指定的移位等价类中构造本原矩阵，并对同一个本原矩阵证明强移位等价。

[Lean 4 形式化](GeneralizedSpectralConjecture/PaperStatements.lean)使用 Mathlib。18 个主库模块覆盖主定理的两个方向、支撑结论、二阶矩阵的阶数界和附录 A 列出的算例。主库有 38 个规范公开声明。[两条补充证明](extra/ExactExtras.lean)另外给出第 8 节的精确数值。详见[论文对应与验证记录](docs/FORMALIZATION_STATUS.zh-CN.md)。

## 问题背景与论文

Boyle 与 Handelman 在 1991 年和 1993 年提出移位等价的广义谱问题，Boyle 在 1993 年记录了强形式。Kim、Ormes 与 Roush 于 2000 年解决了整数上的普通谱问题。Boyle 与 Schmieding 在[正式出版章节的第 4.5.11 节](https://doi.org/10.1017/9781009465939.005)讨论广义谱猜想。二阶整数矩阵问题的编号 4.11.6 见[预印本第 61 页](https://arxiv.org/pdf/2006.01051v3#page=61)。

定理 1.1 给出了弱形式与强形式的充要条件。第 7 节给出二阶整数矩阵的直接构造及 $O(\sqrt b\log(2b))$ 阶数界，其中 $b$ 为行列式绝对值。第 8 节的例子说明，即使非零谱相同，最小实现阶数仍可能依赖于整数移位等价类。

| 文件 | 内容 |
| --- | --- |
| [论文 PDF](paper/generalized-spectral-conjecture.pdf) | 英文论文，附录 A 给出 Lean 对应表 |
| [LaTeX 源码](paper/generalized-spectral-conjecture.tex) | 可独立编译的 pdfLaTeX 源码 |
| [补充证明与复算](extra/) | 精确最小值、枢纽子矩阵行列式及显式见证与 Lean 数表的核对 |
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

### 原环上的强移位等价

第 6 节在 $S[t]$ 上消去路径和各辅助阶段。[StrongShiftEquiv.lean](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) 中命题 6.3 的证明再将矩阵铅笔的稳定初等等价转化为 $S$ 上的强移位等价。相应的理论见 [Boyle 与 Schmieding 预印本定理 7.2](https://arxiv.org/pdf/1501.04695v2#page=36)。这里的命题允许常数可逆矩阵作为生成元。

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
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false extra/ExactExtras.lean
```

[`tools/verify_release.py`](tools/verify_release.py) 自动执行六项门禁校验：
1. **源码清单与导入闭包预检**：对照 [`source_inventory.json`](source_inventory.json) 逐项校验 18 个模块的 SHA-256 哈希、字节数/行数，以及工具链、`lakefile.toml`、`lake-manifest.json`、`tools/Audit.lean`、`tools/StatementCheck.lean` 与 `tools/verify_release.py` 哈希。
2. **去注释/去字符串词法扫描**：扫描全部 20 个 `.lean` 文件（18 个项目模块 + `tools/StatementCheck.lean` + `tools/Audit.lean`），按规则零违规（18 个库模块与 `tools/StatementCheck.lean` 中 `sorry`、`admit`、`axiom`、`unsafe`、`opaque`、`partial`、`native_decide`、`implemented_by`、`extern`、`sorryAx`、`ofReduceBool`、`trustCompiler` 均为 0 命中，`tools/Audit.lean` 仅在安全枚举模式匹配中豁免 `.partial`）。
3. **严格构建**：在 [`lakefile.toml`](lakefile.toml) 启用 `warningAsError = true` 条件下执行 `lake --wfail build`。
4. **显式重述、`Meta.isDefEq` 与真实导出集合核验**：执行 `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean`，将全部 38 条 `PaperStatements.*` 规范声明对照显式重述签名执行对齐宇宙参数后的完整类型 `Meta.isDefEq` 等价检查（`STATEMENT_CHECK_DEFEQ_PASSED 38`），并通过结构化 `Name.isPrefixOf` 与 `!isPrivateName` 直接遍历 `env.constants.map₁` 执行双向导出集合守卫（覆盖嵌套与下划线前缀公开名、排除私有名，输出 `STMT_EXPORTS ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`），由 `tools/verify_release.py` 严格校验精确结束标记、签名行格式与唯一守卫行。
5. **模块归属三大公理审计与真实导出集合守卫**：执行 `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean`，通过结构化 `Name.isPrefixOf` 与 `!isPrivateName` 直接遍历 `env.constants.map₁` 验证真实 `PaperStatements.*` 公开声明集合（`ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`，无缺项、重名或多余项），并由 `tools/verify_release.py` 严格校验计数行格式、公理列表、唯一结束标记以及守卫行与五类汇总行各恰出现一次，并核验全部 18 个模块的 3,538 条项目自有声明（含通过 `ConstantInfo.getUsedConstantsAsSet` 与递归器规则扫描全部 3,001 个定理证明体；检查零 `@[extern]`/`@[implemented_by]`/手写 `partial`，并由 `verify_release.py` 严格解析校验 `compiler_partial_aux = 3 (self_edges=3, nonself_refs=0)`）与全部 38 条 `PaperStatements.*` 声明仅依赖 `[propext, Classical.choice, Quot.sound]`。
6. **内核重放**：执行 `LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture`，对全部 18 个模块中的可重放声明执行内核重放（按 Lean 源码 `Lean/Replay.lean`，内核重放跳过上述 3 个运行时 `._unsafe_rec` 辅助常量）。

[发布验证回执](docs/validation-2026-12-30.json)覆盖主库的 18 个模块。最后一条命令单独检查 [ExactExtras.lean](extra/ExactExtras.lean)。两条补证均只依赖 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理。

### 可选的显式矩阵复算

从仓库根目录运行以下命令，保持 Python 断言开启。

```bash
python3 -m pip install -r supplementary/checks/requirements.txt
python3 -B extra/witnesses.py
PYTHONPATH="$PWD/supplementary/checks" python3 -B extra/bridge.py GeneralizedSpectralConjecture/ConcreteCertificates.lean
```

第一个脚本核对 20 阶与 23 阶的矩阵。第二个脚本核对两组 31 阶例子和一组 33 阶例子的交织矩阵。这些比较独立于 Lean 证明。

## 许可协议

本项目采用 [Apache 2.0 许可协议](LICENSE)发布。第三方依赖保留各自许可协议。
