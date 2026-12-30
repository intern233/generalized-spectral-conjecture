# 广义谱猜想

[English](README.md) | **简体中文**

本仓库包含论文 *Primitive representatives of shift equivalence classes over real subrings* 及配套 Lean 4 代码。

论文证明了任意含幺实子环上的 Boyle–Handelman 广义谱猜想的弱形式与强形式。Lean 证明使用 Mathlib，公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。[命题索引](docs/FORMALIZATION_STATUS.zh-CN.md)列出附录 A 中全部 38 条声明及其对应源码。

## 问题背景与论文

给定一个移位等价类，其中何时存在本原矩阵？定理 1.1 给出的充要条件是存在一个按模严格占优的正单特征值，且满足相应环上的迹条件。这一判据也适用于强移位等价类。论文构造出一个本原矩阵，它在原环上与给定矩阵既移位等价，又强移位等价。

广义谱猜想的弱形式与强形式见[综述正式出版版第 4.5.11 节](https://doi.org/10.1017/9781009465939.005)。论文第 7 节讨论[该综述预印本中的问题 4.11.6](https://arxiv.org/pdf/2006.01051v3#page=61)。对于 Perron 根为无理数的二阶整数矩阵 $B$，直接构造给出的本原矩阵阶数为 $O(\sqrt b\log(2b))$，其中 $b=|\det B|$。

第 8 节说明了指定移位等价类如何影响最小实现阶数。文中给出的两个整数矩阵具有相同的特征多项式 $z^2-z-11$。其中一个本身就是二阶本原矩阵，另一个的整数移位等价类中，非负代表的最小阶数为 4。

| 文件 | 内容 |
| --- | --- |
| [论文 PDF](paper/generalized-spectral-conjecture.pdf) | 英文全文，附录 A 列出论文命题与 Lean 声明的对应关系 |
| [LaTeX 源码](paper/generalized-spectral-conjecture.tex) | 可用 pdfLaTeX 独立编译的源码 |

论文引用的 Lean 源码固定在[提交 `aaf1730`](https://github.com/intern233/generalized-spectral-conjecture/tree/aaf173081907823491d11dd5ec3c7cd6a3609144)。

## 主要命题与范围

下表中的声明均位于 `GeneralizedSpectralConjecture.PaperStatements` 命名空间。[`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean) 列出全部别名，表中的声明链接直接指向对应证明。

| 论文命题 | 形式化声明 | 覆盖范围 |
| --- | --- | --- |
| 定理 1.1 | [`theorem_1_1_iff`](GeneralizedSpectralConjecture/Necessity.lean#L1600) | Perron 条件与迹条件是两种实现形式各自的充要条件。 |
| 定理 1.1 | [`theorem_1_1_integer_iff`](GeneralizedSpectralConjecture/Necessity.lean#L1629) | 整数情形要求各阶 Möbius 净迹非负。 |
| 定理 1.1 | [`theorem_1_1_sufficiency`](GeneralizedSpectralConjecture/MainTheorem.lean#L2305) | 在原环上，同一个本原矩阵同时满足两种等价关系。 |
| 命题 6.3 | [`strongShiftEquivalent_of_elemPolyEquiv`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean#L1780) | 由矩阵铅笔的稳定初等等价推出强移位等价。 |
| 命题 7.2 | [`proposition_7_2_quadratic_asymptotic_bound`](GeneralizedSpectralConjecture/QuadraticDirect.lean#L2837) | 给出 Perron 根为无理数的二阶整数矩阵的实现阶数上界。 |
| 第 8 节 | [`example_bh1993_optimal_order4`](GeneralizedSpectralConjecture/Examples.lean#L1273) | $B_0$ 的最小实现阶数为 4。 |
| 第 8 节 | [`example_M_optimal_order3`](GeneralizedSpectralConjecture/Examples.lean#L1319) | $M$ 的最小实现阶数为 3。 |
| 附录 A | [全部 38 条声明](docs/FORMALIZATION_STATUS.zh-CN.md) | 主定理、第 2 至 7 节的支撑结论及第 8 节的算例。 |

### 范围、证明顺序与忠实性说明

- **原环上的等价关系。** [形式化定义](GeneralizedSpectralConjecture/Defs.lean)允许连接矩阵含负元素。本原矩阵本身逐项非负，且某个正整数次幂逐项严格为正。
- **迹条件。** 记 $T_n=\operatorname{tr}(B^n)$。当 $S\ne\mathbb Z$ 时，要求各阶 $T_n$ 非负，且对任意正整数 $m,n$，由 $T_n>0$ 可推出 $T_{mn}>0$。当 $S=\mathbb Z$ 时，要求对每个 $n\ge 1$ 都有 $\sum_{d\mid n}\mu(n/d)T_d\ge 0$。
- **必要性。** 论文用 Fitting 分解比较非零谱，[`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) 用迹和插值完成这一步。
- **强移位等价。** 第 6 节先在 $S[t]$ 上消去路径和辅助阶段，再由[命题 6.3](GeneralizedSpectralConjecture/StrongShiftEquiv.lean#L1780)得到 $S$ 上的强移位等价。该命题允许常数可逆矩阵作为生成元。相关结果见[强移位等价预印本中的定理 7.2](https://arxiv.org/pdf/1501.04695v2#page=36)。
- **整数环上的边界情形。** 在整数环上，移位等价可推出强移位等价。Lean 在 Perron 根为 1 的情形使用了 [`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean#L1208) 中的这一结论。
- **算例。** [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) 给出 20、23、31 和 33 阶实现的证明。[`ExactExtras.lean`](extra/ExactExtras.lean) 另证 23 阶矩阵的 11 次幂中最小元素为 8，并算出三个枢纽子矩阵的行列式。这两条补充定理单独核验，未计入上述 38 条声明。

## 复现编译与审计

[`lean-toolchain`](lean-toolchain) 固定 Lean 版本为 `4.33.1`，[`lake-manifest.json`](lake-manifest.json) 固定 Mathlib 提交为 `0df444a360eaa60ab8c11dca51a86af692955474`。

```bash
git clone https://github.com/intern233/generalized-spectral-conjecture.git
cd generalized-spectral-conjecture
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify_release.py
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false extra/ExactExtras.lean
```

[`verify_release.py`](tools/verify_release.py) 校验源码哈希和导入关系，扫描禁用构造，运行 `lake --wfail build`，核对声明类型和公理依赖，并用 `leanchecker` 重放主库证明。最后一条命令单独核验两条补充证明。

编译完成后，也可分别运行以下检查。

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture
```

[`StatementCheck.lean`](tools/StatementCheck.lean) 逐项检查每个公开声明的类型与独立写出的 Lean 命题是否定义相等。[`Audit.lean`](tools/Audit.lean) 审计主库全部声明的公理依赖，包括私有声明。两项检查都要求 `PaperStatements` 的公开名称集合与 38 条清单完全一致。[回归测试](tests/README.md)包含 48 个解析器用例和 3 类隔离测试，后者检查能否发现额外的公开声明。

<details>
<summary>可选的显式矩阵复算</summary>

在仓库根目录运行以下命令，并保持 Python 断言开启。

```bash
python3 -m pip install -r supplementary/checks/requirements.txt
python3 -B extra/witnesses.py
PYTHONPATH="$PWD/supplementary/checks" python3 -B extra/bridge.py GeneralizedSpectralConjecture/ConcreteCertificates.lean
```

[`witnesses.py`](extra/witnesses.py) 核对 20 阶与 23 阶矩阵。[`bridge.py`](extra/bridge.py) 将两组 31 阶算例和一组 33 阶算例中重建的交织矩阵与 Lean 数表逐项比较。[补充脚本](supplementary/checks/)提供其他数值和代数检查。

</details>

## 源码与验证记录

[`GeneralizedSpectralConjecture.lean`](GeneralizedSpectralConjecture.lean) 导入 17 个子模块。[源码清单](source_inventory.json)记录这 18 个模块的导入关系、大小和 SHA-256 哈希。

<details>
<summary>按主题查看 Lean 模块</summary>

| 主题 | 模块 |
| --- | --- |
| 基本定义与实子环分类 | [`Defs.lean`](GeneralizedSpectralConjecture/Defs.lean)、[`SubringDichotomy.lean`](GeneralizedSpectralConjecture/SubringDichotomy.lean) |
| 更新级数与解析估计 | [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean)、[`WeightedSeries.lean`](GeneralizedSpectralConjecture/WeightedSeries.lean)、[`HolomorphicRing.lean`](GeneralizedSpectralConjecture/HolomorphicRing.lean) |
| 多项式规范化 | [`DenseNormalization.lean`](GeneralizedSpectralConjecture/DenseNormalization.lean)、[`IntegerInterpolation.lean`](GeneralizedSpectralConjecture/IntegerInterpolation.lean)、[`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) |
| 图的构造与等价关系 | [`GraphAssembly.lean`](GeneralizedSpectralConjecture/GraphAssembly.lean)、[`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean)、[`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) |
| 定理 1.1 | [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean)、[`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) |
| 二阶情形与算例 | [`QuadraticDirect.lean`](GeneralizedSpectralConjecture/QuadraticDirect.lean)、[`Examples.lean`](GeneralizedSpectralConjecture/Examples.lean)、[`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) |
| 附录 A 中的命题 | [`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean) |

</details>

[2026 年 12 月 30 日的验证记录](docs/validation-2026-12-30.json)涵盖 34,253 行 Lean 源码、3,538 条项目声明和 3,001 个定理证明体。38 条声明的类型检查全部通过。内核重放跳过了编译器生成的 3 个运行时辅助函数。[早期验证记录](docs/validation-2026-12-21.json)也保留在仓库中。

## 发布信息

本项目采用 [Apache 2.0 许可协议](LICENSE)。第三方依赖保留各自的许可协议。
