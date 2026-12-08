# 论文对应与形式化验证状态

[English](FORMALIZATION_STATUS.md) | **简体中文**

[配套英文论文](../paper/generalized-spectral-conjecture.pdf)（[LaTeX 源码](../paper/generalized-spectral-conjecture.tex)）中的每一条编号定理、命题、引理与具体实现证书均已在本 Lean 4 工程中完整闭合。全部 18 个源码模块在 `warningAsError = true` 条件下零警告通过编译，不含任何禁用语法或逃逸机制，且全部项目自有声明严格归约至 Lean 4 三大标准公理 `propext`、`Classical.choice`、`Quot.sound`。

## 规范论文声明清单（27 条）

[`GeneralizedSpectralConjecture/PaperStatements.lean`](../GeneralizedSpectralConjecture/PaperStatements.lean) 导出的全部 27 条规范声明均由 [`tools/Audit.lean`](../tools/Audit.lean) 直接审计：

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
| 3 | 命题 3.1 | `proposition_3_1_polynomial_normalization` | `IntegerNormalization.lean` | 已闭合 |
| 3 | 引理 3.2 | `lemma_3_2_integer_unit_interpolation` | `IntegerInterpolation.lean` | 已闭合 |
| 3 | 引理 3.3 | `lemma_3_3_integer_two_entry` | `IntegerNormalization.lean` | 已闭合 |
| 4 | 引理 4.1 | `lemma_4_1_graph_mixing` | `GraphAssembly.lean` | 已闭合 |
| 5 | 引理 5.1 | `lemma_5_1_graph_assembly` | `GraphAssembly.lean` | 已闭合 |
| 6 | 命题 6.1 | `proposition_6_1_graph_module` | `MainTheorem.lean` | 已闭合 |
| 6 | 引理 6.2 | `lemma_6_2_shiftEquivalent_of_dimModule` | `ShiftEquivAlgebra.lean` | 已闭合 |
| 6 | 强 GSC Higman 桥梁 | `strongShiftEquivalent_of_elemPolyEquiv` | `StrongShiftEquiv.lean` | 已闭合（对任意含幺 $S$ 自洽成立） |
| 7 | 命题 7.1 | `proposition_7_1_quadratic_direct` | `QuadraticDirect.lean` | 已闭合 |
| 7 | 命题 7.2 | `proposition_7_2_quadratic_size_bound` | `QuadraticDirect.lean` | 已闭合（$\le 9L + 27$） |
| 8 | 命题 8.1 | `proposition_8_1_order_three_family` | `Examples.lean` | 已闭合 |
| 8 | 命题 8.2 | `proposition_8_2_rank_two_trace_bound` | `Examples.lean` | 已闭合 |
| 8 | 1993 年矩阵 $B_0$ | `example_bh1993_optimal_order4` | `Examples.lean` | 已闭合（最优 4 阶） |
| 8 | 命题 8.3 | `proposition_8_3_minimum_order_four_family` | `Examples.lean` | 已闭合 |
| 8 | 基准矩阵 $M$ | `example_M_optimal_order3` | `Examples.lean` | 已闭合（最优 3 阶） |
| 8 | 一致族 $B_{u,v}$（$u,v \ge 3$） | `example_uniform_family_order31` | `ConcreteCertificates.lean` | 已闭合（31 阶内核证书） |
| 8 | 由 $B_{3,13}$ 导出 $M$ | `example_M_order31_from_family` | `ConcreteCertificates.lean` | 已闭合（31 阶内核证书） |
| 8 | 正向构造 $\operatorname{diag}(8, J_2(-1))$ | `example_forward_diag8_J2_order33` | `ConcreteCertificates.lean` | 已闭合（33 阶内核证书） |
| 8 | 非域 $\mathbb{Z}[\sqrt{2}, 1/2]$ | `example_nonfield_Z_sqrt2_half_order20` | `ConcreteCertificates.lean` | 已闭合（20 阶内核证书） |

## 服务器验证记录

服务器完整验证回执保存在 [`docs/validation-2026-12-09.json`](validation-2026-12-09.json)：

- **工具链**：`leanprover/lean4:v4.33.1`（`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`）
- **Mathlib**：`0df444a360eaa60ab8c11dca51a86af692955474`
- **源码清单**：18 个模块、28,394 行、1,671,059 字节（`inventory_sha256: bbc131088968127e5a6b81319a44ae8cf79daf76a734307beb2128e6ec793c35`，`audit_lean_sha256: b6a76aaa3e994764ddeeb4e2cecfe24adc247f568333912c50a938e0e77a3e9b`）
- **词法扫描**：扫描全部 18 个文件，禁用词 0 命中
- **严格构建**：`lake --wfail build`（`warningAsError = true`），退出码 0
- **模块归属三大公理审计**：`lake env lean -DwarningAsError=true tools/Audit.lean`，退出码 0 — `audited_modules = 18`、`audited_owned_declarations = 2766`、`audited_paper_declarations = 27`，全部仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `unsafe`/`opaque`/`axiom` 声明。

## 复现验证

拉取 Mathlib 缓存（`lake exe cache get`）后，在仓库根目录运行 [`tools/verify_release.py`](../tools/verify_release.py)：

```bash
python3 tools/verify_release.py --receipt /tmp/gsc-receipt.json
```

验证通过后输出 `RELEASE_VERIFICATION_PASSED`（退出码 0），生成回执中的 `sources.inventory_sha256` 与 `sources.audit_lean_sha256` 应与 [`docs/validation-2026-12-09.json`](validation-2026-12-09.json) 完全一致。
