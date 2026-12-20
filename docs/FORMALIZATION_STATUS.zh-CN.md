# 论文对应与形式化验证状态

[English](FORMALIZATION_STATUS.md) | **简体中文**

[配套英文论文](../paper/generalized-spectral-conjecture.pdf)（[LaTeX 源码](../paper/generalized-spectral-conjecture.tex)）中的每一条编号定理、命题、引理与具体实现证书均已在本 Lean 4 工程中完整闭合。全部 18 个源码模块在 `warningAsError = true` 条件下零警告通过编译，不含任何禁用语法或逃逸机制，全部 33 条规范论文声明由 [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) 逐字核验类型，且全部项目自有声明严格归约至 Lean 4 三大标准公理 `propext`、`Classical.choice`、`Quot.sound`。

## 规范论文声明清单（31 条）

[`GeneralizedSpectralConjecture/PaperStatements.lean`](../GeneralizedSpectralConjecture/PaperStatements.lean) 导出的全部 33 条规范声明均由 [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) 逐字核验，并由 [`tools/Audit.lean`](../tools/Audit.lean) 直接审计：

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
| 5 | 引理 5.1 | `lemma_5_1_graph_assembly` | `GraphAssembly.lean` | 已闭合 |
| 6 | 命题 6.1（私有路径细分） | `proposition_6_1_graph_module_privatePath` | `MainTheorem.lean` | 已闭合 |
| 6 | 命题 6.1（终点后缀共享） | `proposition_6_1_graph_module` | `MainTheorem.lean` | 已闭合 |
| 6 | 引理 6.2 | `lemma_6_2_shiftEquivalent_of_dimModule` | `ShiftEquivAlgebra.lean` | 已闭合 |
| 6 | 强 GSC Higman 桥梁 | `strongShiftEquivalent_of_elemPolyEquiv` | `StrongShiftEquiv.lean` | 已闭合（对任意含幺 $S$ 自洽成立） |
| 7 | 命题 7.1 | `proposition_7_1_quadratic_direct` | `QuadraticDirect.lean` | 已闭合 |
| 7 | 命题 7.2 | `proposition_7_2_quadratic_size_bound` | `QuadraticDirect.lean` | 已闭合（$\le 9L + 27$） |
| 8 | 命题 8.1 | `proposition_8_1_order_three_family` | `Examples.lean` | 已闭合 |
| 8 | 命题 8.2 | `proposition_8_2_rank_two_trace_bound` | `Examples.lean` | 已闭合 |
| 8 | 1993 年矩阵 $B_0$ | `example_bh1993_optimal_order4` | `Examples.lean` | 已闭合（最优 4 阶、最小元 = 2 + 最小阶下界） |
| 8 | 命题 8.3 | `proposition_8_3_minimum_order_four_family` | `Examples.lean` | 已闭合 |
| 8 | 基准矩阵 $M$ | `example_M_optimal_order3` | `Examples.lean` | 已闭合（最优 3 阶） |
| 8 | 一致族 $B_{u,v}$（$u,v \ge 3$） | `example_uniform_family_order31` | `ConcreteCertificates.lean` | 已闭合（31 阶，含 39/35/35/35 正项计数） |
| 8 | 由 $B_{3,13}$ 导出 $M$ | `example_M_order31_from_family` | `ConcreteCertificates.lean` | 已闭合（31 阶内核证书） |
| 8 | 正向构造 $\operatorname{diag}(8, J_2(-1))$ | `example_forward_diag8_J2_order33` | `ConcreteCertificates.lean` | 已闭合（33 阶、102 非零元、精确 `revCharPoly` 与 `charpoly`） |
| 8 | 非域 $\mathbb{Z}[\sqrt{2}, 1/2]$ | `example_nonfield_Z_sqrt2_half_order20` | `ConcreteCertificates.lean` | 已闭合（20 阶、非域证明、显式 $B$、$\det P = 2^{28}$、$B$ 与 $A$ 的精确广义核维数 3,4,4,… [Jordan 块 2,1,1]、SSE 与滞后 3 SE） |
| 8 | 双枢纽双阶段 Laurent 链 | `example_laurent_two_hub_two_stage_order23` | `ConcreteCertificates.lean` | 已闭合（23 阶本原图、$\mathrm{SL}_{23}(\mathbb{Z}[t])$ 消元与 Laurent 乘子） |

## 服务器验证记录

服务器完整验证回执保存在 [`docs/validation-2026-12-21.json`](validation-2026-12-21.json)：

- **工具链**：`leanprover/lean4:v4.33.1`（`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`）
- **Mathlib**：`0df444a360eaa60ab8c11dca51a86af692955474`
- **源码清单**：18 个模块、32,167 行、1,894,792 字节（`inventory_sha256: 35f59aed65e459e26c2faf70fd02b1d65143ae03ea0c39b8671d8c977e8e6f14`，`audit_lean_sha256: 5ac9057b2f3a6c2b8c1f91359e976ad4aa37d916897e0669969d90680e67981c`，`statement_check_lean_sha256: 24af7007f8031996917ae497d88827d4dda119d35fa08b46c04bd1566e665a20`，`verify_release_py_sha256: 1325a9755ab44948f9f2cf8b06746ae69e752128eadc374ba2cb05c13f37d93a`）
- **词法扫描**：扫描全部 20 个文件（18 个项目模块 + `tools/StatementCheck.lean` + `tools/Audit.lean`），禁用词 0 命中
- **严格构建**：`lake --wfail build`（`warningAsError = true`），退出码 0
- **逐字声明类型核验**：`lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean`，退出码 0（全部 33 条规范声明）
- **模块归属三大公理审计**：`lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean`，退出码 0 — `audited_modules = 18`、`audited_owned_declarations = 3238`、`compiler_partial_aux = 3 (incoming_refs=0)`、`audited_paper_declarations = 33`，全部仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `unsafe`/`opaque`/`axiom`/`@[extern]`/`@[implemented_by]`/手写 `partial` 声明。
- **内核重放**：`LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture`，退出码 0。

## 复现验证

拉取 Mathlib 缓存（`lake exe cache get`）后，在仓库根目录运行 [`tools/verify_release.py`](../tools/verify_release.py)：

```bash
python3 tools/verify_release.py --receipt /tmp/gsc-receipt.json
```

验证通过后输出 `RELEASE_VERIFICATION_PASSED`（退出码 0），生成回执中的 `sources.inventory_sha256`、`sources.audit_lean_sha256` 与 `sources.statement_check_lean_sha256` 应与 [`docs/validation-2026-12-21.json`](validation-2026-12-21.json) 完全一致。
