# 论文对应与形式化验证状态

[English](FORMALIZATION_STATUS.md) | **简体中文**

[配套英文论文](../paper/generalized-spectral-conjecture.pdf)（[LaTeX 源码](../paper/generalized-spectral-conjecture.tex)）所陈述的全部编号结果与实现结论均已在本 Lean 4 工程中给出闭合证明。部分辅助恒等式与见证构造位于证明体中；下方范围说明明确区分公开类型、证明体内部构造与归档脚本中的补充数值核验。全部 18 个源码模块在 `warningAsError = true` 条件下零警告通过编译，词法扫描零违规，全部 38 条规范论文声明由 [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) 对照显式重述签名执行对齐宇宙参数后的完整类型 `Meta.isDefEq` 校验，并由 [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) 与 [`tools/Audit.lean`](../tools/Audit.lean) 通过结构化 `Name.isPrefixOf` + `!isPrivateName` 遍历 `env.constants.map₁` 执行真实公开导出集合守卫，且全部项目自有声明严格归约至 Lean 4 三大标准公理 `propext`、`Classical.choice`、`Quot.sound`。

## 规范论文声明清单（38 条）

[`GeneralizedSpectralConjecture/PaperStatements.lean`](../GeneralizedSpectralConjecture/PaperStatements.lean) 导出的全部 38 条规范声明均由 [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) 对照显式重述签名执行完整类型 `Meta.isDefEq` 核验，并由 [`tools/Audit.lean`](../tools/Audit.lean) 与 [`tools/verify_release.py`](../tools/verify_release.py) 按真实环境公开声明集合（结构化 `Name.isPrefixOf` + `!isPrivateName` 遍历 `env.constants.map₁`，且强制守卫行与五类汇总行唯一出现）直接审计：

| 章节 | 论文条目 | `PaperStatements.*` 声明 | 所在模块 | 状态 |
| --- | --- | --- | --- | --- |
| 1 | 定理 1.1（充分性，任意 $S \subset \mathbb{R}$） | `theorem_1_1_sufficiency` | `MainTheorem.lean` | 已闭合（弱/强 GSC） |
| 1 | 定理 1.1（充分性，$\mathbb{Z}$） | `theorem_1_1_integer_sufficiency` | `MainTheorem.lean` | 已闭合（弱/强 GSC） |
| 1 | 定理 1.1（必要性） | `theorem_1_1_necessity` | `Necessity.lean` | 已闭合（Perron–Frobenius 与 Möbius 反演） |
| 1 | 定理 1.1（完整充要等价，任意 $S \subset \mathbb{R}$） | `theorem_1_1_iff` | `Necessity.lean` | 已闭合 |
| 1 | 定理 1.1（完整充要等价，$\mathbb{Z}$） | `theorem_1_1_integer_iff` | `Necessity.lean` | 已闭合 |
| 2 | 命题 2.1（稠密子环 $S$） | `proposition_2_1_dense` | `ScalarRenewal.lean` | 已闭合 |
| 2 | 命题 2.1（整数 $S = \mathbb{Z}$） | `proposition_2_1_integer` | `ScalarRenewal.lean` | 已闭合 |
| 2 | 引理 2.2 | `lemma_2_2_scalar_peeling` | `ScalarRenewal.lean` | 已闭合 |
| 3 | 命题 3.1（逐字 `Tendsto` 序列形式） | `proposition_3_1_polynomial_normalization_seq` | `IntegerNormalization.lean` | 已闭合 |
| 3 | 命题 3.1（$\varepsilon$-逼近形式） | `proposition_3_1_polynomial_normalization` | `IntegerNormalization.lean` | 已闭合 |
| 3 | 引理 3.2（逐字点集 Taylor jet 形式） | `lemma_3_2_integer_unit_interpolation_pointSet` | `IntegerInterpolation.lean` | 已闭合 |
| 3 | 引理 3.2（整个开单位圆盘 $\mathbb{D}$） | `lemma_3_2_integer_unit_interpolation_openUnitDisk` | `IntegerInterpolation.lean` | 已闭合 |
| 3 | 引理 3.2（闭子圆盘 $\mathcal{A}_r(\mathbb{Z})$） | `lemma_3_2_integer_unit_interpolation` | `IntegerInterpolation.lean` | 已闭合 |
| 3 | 引理 3.3 | `lemma_3_3_integer_two_entry` | `IntegerNormalization.lean` | 已闭合 |
| 4 | 引理 4.1（逐字 `∀ᶠ L` 序列形式） | `lemma_4_1_graph_mixing_eventually` | `GraphAssembly.lean` | 已闭合 |
| 4 | 引理 4.1（打包见证形式） | `lemma_4_1_graph_mixing` | `GraphAssembly.lean` | 已闭合 |
| 5 | 引理 5.1（纯系数抽象形式） | `lemma_5_1_graph_assembly_abstract` | `GraphAssembly.lean` | 已闭合（与 $U_L, V_L, T$ 及阶数 $k$ 解耦） |
| 5 | 引理 5.1（打包 `GraphMixingData` 形式） | `lemma_5_1_graph_assembly` | `GraphAssembly.lean` | 已闭合 |
| 6 | 命题 6.1（私有路径细分） | `proposition_6_1_graph_module_privatePath` | `MainTheorem.lean` | 已闭合（基于保留 `hK_def` 的同阶 `GraphMixingData`） |
| 6 | 命题 6.1（终点后缀共享） | `proposition_6_1_graph_module` | `MainTheorem.lean` | 已闭合（基于保留 `hK_def` 的同阶 `GraphMixingData`） |
| 6 | 引理 6.2 | `lemma_6_2_shiftEquivalent_of_dimModule` | `ShiftEquivAlgebra.lean` | 已闭合 |
| 6 | 命题 6.3（强 GSC Higman 桥梁） | `strongShiftEquivalent_of_elemPolyEquiv` | `StrongShiftEquiv.lean` | 已闭合（对任意交换含幺环 $S$ 自洽成立） |
| 7 | 命题 7.1 | `proposition_7_1_quadratic_direct` | `QuadraticDirect.lean` | 已闭合 |
| 7 | 命题 7.2（显式上界） | `proposition_7_2_quadratic_size_bound` | `QuadraticDirect.lean` | 已闭合（$\le 9L + 27$） |
| 7 | 命题 7.2（渐近上界） | `proposition_7_2_quadratic_asymptotic_bound` | `QuadraticDirect.lean` | 已闭合（$O(\sqrt{b}\log(2b))$，显式常数 $K = 468$） |
| 8 | 命题 8.1（$h = 9q + 5$） | `proposition_8_1_order_three_family` | `Examples.lean` | 已闭合 |
| 8 | 命题 8.1（全体正 $h \equiv 2 \pmod 3$） | `proposition_8_1_order_three_all_mod3` | `Examples.lean` | 已闭合（一般 3 阶最小性注记） |
| 8 | 命题 8.2 | `proposition_8_2_rank_two_trace_bound` | `Examples.lean` | 已闭合（公开 $M \le d + 2 \le \operatorname{tr} B + 2$ 中间不等式） |
| 8 | 1993 年矩阵 $B_0$ | `example_bh1993_optimal_order4` | `Examples.lean` | 已闭合（最优 4 阶、$A_0^3$ 的最小元等于 2、最小阶下界） |
| 8 | 命题 8.3 | `proposition_8_3_minimum_order_four_family` | `Examples.lean` | 已闭合（公开显式 $X, Y$ 与滞后 2 四式） |
| 8 | 基准矩阵 $M$ | `example_M_optimal_order3` | `Examples.lean` | 已闭合（最优 3 阶） |
| 8 | 一致族 $B_{u,v}$（$u,v \ge 3$） | `example_uniform_family_order31` | `ConcreteCertificates.lean` | 已闭合（直接锁定于显式 `fam31Mat u v`、`fam31VertMap`，含 39/35/35/35 正项计数） |
| 8 | 1993 年 $B_{3,3}$ 的 31 阶滞后 29 证书 | `example_B33_order31_lag29` | `ConcreteCertificates.lean` | 已闭合（$A = \mathrm{fam31Mat}\,3\,3$、$A$ 恰有 67 个非零元、$I + A$ 的整数 Smith 标准型 $\operatorname{diag}(1^{[29]}, 3, 3)$、精确 `charpoly`、显式 `R_B33, V_B33` 与滞后 29 四式） |
| 8 | $B_{3,13}$ 的 31 阶滞后 29 证书 | `example_B313_order31_lag29` | `ConcreteCertificates.lean` | 已闭合（`fam31Mat 3 13`、精确 `charpoly`、显式 `R_B313, V_B313` 与滞后 29 四式） |
| 8 | 由 $B_{3,13}$ 导出 $M$ | `example_M_order31_from_family` | `ConcreteCertificates.lean` | 已闭合（`fam31Mat 3 13`、显式 `H, Hi`、`R_M = R_B313 * Hi`、`V_M = H * V_B313` 与滞后 29 四式） |
| 8 | 正向构造 $\operatorname{diag}(8, J_2(-1))$ | `example_forward_diag8_J2_order33` | `ConcreteCertificates.lean` | 已闭合（直接锁定于显式 $A = \mathrm{fwd33Mat}$、`fwd33VertMap`，$A$ 恰有 102 个非零元、精确 `revCharPoly` 与 `charpoly`、$I + A$ 的整数 Smith 标准型 $\operatorname{diag}(1^{[31]}, 9, 0)$、$I + A$ 有理零度 $1$ 及 $(I + A)^k$（$k \ge 2$）有理零度 $2$、显式 `R_fwd33, V_fwd33` 与滞后 21 四式） |
| 8 | 非域 $\mathbb{Z}[\sqrt{2}, 1/2]$ | `example_nonfield_Z_sqrt2_half_order20` | `ConcreteCertificates.lean` | 已闭合（20 阶、非域证明、显式 $B$、经清分母 PLU 恒等式验证的 $\det P = 2^{28}$、$B$ 与 $A$ 共同的精确广义核维数 3,4,4,… [Jordan 块 2,1,1]、SSE 与滞后 3 SE） |
| 8 | 双枢纽双阶段 Laurent 链 | `example_laurent_two_hub_two_stage_order23` | `ConcreteCertificates.lean` | 已闭合（23 阶本原图，公开锁定 $A^{11} > 0$ 与 $\det C_{23} = 1$、$\mathrm{SL}_{23}(\mathbb{Z}[t])$ 消元与 Laurent 乘子） |

### 范围说明

论文第 1–8 节陈述的全部编号结果与实现结论均锁定于上述 38 条 Lean 4 公开类型中，涵盖命题 7.2 的 $O(\sqrt{b}\log(2b))$ 渐近阶数界、命题 8.2 的中间迹不等式、命题 8.3 的显式滞后 2 见证四式、显式规范矩阵 `fam31Mat` 与 `fwd33Mat`、$B_{3,3}/B_{3,13}/M$ 的滞后 29 整数证书（其中 $A = \mathrm{fam31Mat}\,3\,3$ 恰有 67 个非零元、$I + A$ 的整数 Smith 标准型为 $\operatorname{diag}(1^{[29]}, 3, 3)$），以及 33 阶矩阵 $A = \mathrm{fwd33Mat}$ 的证书（其中 $A$ 恰有 102 个非零元、$I + A$ 的整数 Smith 标准型为 $\operatorname{diag}(1^{[31]}, 9, 0)$、$(I + A)^k$ 在 $k = 1$ 时有理零度为 $1$ 且在 $k \ge 2$ 时有理零度为 $2$，并附显式滞后 21 整数见证）。部分内部见证构造（例如 20 阶非域例的清分母 PLU 矩阵、`fam31Mat 3 3` 的幺模 Smith 变换矩阵，以及 33 阶滞后 21 证明所用的 Krylov 幂零基）位于对应 Lean 证明体中。补充 Python 脚本（收录于 [`supplementary/checks/`](../supplementary/checks/)）在 38 条公开 Lean 类型之外还执行若干补充数值与代数复算，包括 56 组二次网格抽检（`verify_quadratic_grid.py`）、命题 8.1 三阶族的 1,000 组参数特例 $q = 0, \dots, 999$（$h = 9q + 5$，`verify_quadratic_family.py`，其一般命题已在 `proposition_8_1_order_three_family` 中严格证明）、320 位高精度复插值数值测试（`verify_interpolation.py`）、一致 31 阶族的符号恒等式与两例特化检验（`verify_gsc_bh1993_family.py`），以及若干辅助精确诊断计算（例如 `verify_gsc_bh1993.py` 与 `verify_gsc_forward.py` 中的选定子式行列式核验，以及 `verify_gsc_jordan.py` 中的特定矩阵公分母核验）。

## 服务器验证记录

服务器完整验证回执保存在 [`docs/validation-2026-12-21.json`](validation-2026-12-21.json)：

- **工具链**：`leanprover/lean4:v4.33.1`（`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`）
- **Mathlib**：`0df444a360eaa60ab8c11dca51a86af692955474`
- **源码清单**：18 个模块、34,253 行、2,025,645 字节（`inventory_sha256: 480dff4b6be4065384561aedfbe197b6721fb57c1af4fa89c3e91af3ff266ef5`，`audit_lean_sha256: 2b8b1f4d85d5f7c6d0ad222f80b3190c71ccc4df9f6b1a73d955250cd7059922`，`statement_check_lean_sha256: 509b7618cba08427bb7348a143db4639bdd42293afbbbad46a544159e64a7fc2`，`verify_release_py_sha256: 9b31ea60e44861a2b26e59b3a5b12e138cf9ca3c86428342036dd0d3203f117f`）
- **词法扫描**：扫描全部 20 个文件（18 个项目模块 + `tools/StatementCheck.lean` + `tools/Audit.lean`），按规则 0 违规（18 个库模块与 `tools/StatementCheck.lean` 禁用词 0 命中；`tools/Audit.lean` 仅在安全枚举模式匹配中豁免 `.partial`）
- **严格构建**：`lake --wfail build`（`warningAsError = true`），退出码 0
- **显式重述、`Meta.isDefEq` 与真实导出集合核验**：`lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean`，退出码 0 — `STATEMENT_CHECK_DEFEQ_PASSED 38`（全部 38/38 对齐宇宙参数后完整类型 `Meta.isDefEq = true`；36/38 原始 `Expr ==`，2/38 在 `proposition_2_1_dense` 与 `proposition_2_1_integer` 为可定义相等；通过结构化 `Name.isPrefixOf` 与 `!isPrivateName` 遍历 `env.constants.map₁` 输出 `STMT_EXPORTS ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`，并由 `tools/verify_release.py` 严格校验精确结束标记、签名行格式与唯一守卫行）
- **模块归属三大公理审计与真实导出集合守卫**：`lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean`，退出码 0 — 通过结构化 `Name.isPrefixOf` 与 `!isPrivateName` 遍历 `env.constants.map₁`（覆盖嵌套及下划线前缀公开名、排除私有名）输出 `ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`、`audited_modules = 18`、`audited_owned_declarations = 3538`、`audited_theorem_bodies = 3001`、精确解析 `compiler_partial_aux = 3 (self_edges=3, nonself_refs=0)`（通过 `getUsedConstantsAsSet` 与递归器规则全量扫描类型、定义值、定理证明体与递归规则，并由 `tools/verify_release.py` 严格校验计数行格式、去重允许公理集、唯一结束标记以及守卫行与五类汇总行各恰出现一次；完整 48 组解析器单测与 3 类隔离反例测试位于 [`tests/`](../tests/)）、`audited_paper_declarations = 38`（真实公开声明集合双向精确一致，无缺项/重名/多余项），全部仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `unsafe`/`opaque`/`axiom`/`@[extern]`/`@[implemented_by]`/手写 `partial` 声明。
- **内核重放**：`LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture`，退出码 0（对全部 18 个模块的可重放声明执行内核重放；按 Lean `Lean/Replay.lean`，重放跳过 3 个编译器生成的 `._unsafe_rec` 运行时辅助常量）。

## 复现验证

拉取 Mathlib 缓存（`lake exe cache get`）后，在仓库根目录运行 [`tools/verify_release.py`](../tools/verify_release.py)：

```bash
python3 tools/verify_release.py --receipt /tmp/gsc-receipt.json
```

验证通过后输出 `RELEASE_VERIFICATION_PASSED`（退出码 0），生成回执中的 `sources.inventory_sha256`、`sources.audit_lean_sha256`、`sources.statement_check_lean_sha256` 与 `sources.verify_release_py_sha256` 应与 [`docs/validation-2026-12-21.json`](validation-2026-12-21.json) 完全一致。
