# The Generalized Spectral Conjecture

**English** | [简体中文](README.zh-CN.md)

This repository contains the paper *Primitive representatives of shift equivalence classes over real subrings* and its Lean 4 development.

The paper proves the weak and strong forms of the Boyle–Handelman Generalized Spectral Conjecture over every unital subring of $\mathbb R$. The Lean proofs use Mathlib and depend only on `propext`, `Classical.choice` and `Quot.sound`. The [statement index](docs/FORMALIZATION_STATUS.md) maps all 38 declarations in Appendix A to the source.

## Background and paper

When does a prescribed shift equivalence class contain a primitive matrix? Theorem 1.1 answers this question for both shift equivalence and strong shift equivalence. In each case the criterion is a simple positive eigenvalue strictly dominant in modulus together with the trace condition for the ring. The construction produces a single primitive matrix satisfying both relations over the original ring.

The weak and strong conjectures are discussed in [Section 4.5.11 of the published survey](https://doi.org/10.1017/9781009465939.005). Section 7 treats [Problem 4.11.6 in the preprint](https://arxiv.org/pdf/2006.01051v3#page=61). For an integral $2\times 2$ matrix $B$ with an irrational Perron root, the direct construction gives a representative of order $O(\sqrt b\log(2b))$, where $b=|\det B|$.

Section 8 illustrates why the class matters. Two integer matrices with characteristic polynomial $z^2-z-11$ have different minimum orders for nonnegative representatives in their integral shift equivalence classes. One is already primitive of order two. The other requires order four.

| File | Contents |
| --- | --- |
| [Paper PDF](paper/generalized-spectral-conjecture.pdf) | Full paper with the Lean correspondence in Appendix A |
| [LaTeX source](paper/generalized-spectral-conjecture.tex) | Standalone pdfLaTeX source |

The paper cites [the Lean sources at `aaf1730`](https://github.com/intern233/generalized-spectral-conjecture/tree/aaf173081907823491d11dd5ec3c7cd6a3609144).

## Main statements and scope

The names below belong to `GeneralizedSpectralConjecture.PaperStatements`. [`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean) lists the aliases. Each linked Lean name opens the corresponding proof.

| Paper statement | Formal declaration | Current scope |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1_iff`](GeneralizedSpectralConjecture/Necessity.lean#L1600) | The Perron and trace conditions characterize each form of realization. |
| Theorem 1.1 | [`theorem_1_1_integer_iff`](GeneralizedSpectralConjecture/Necessity.lean#L1629) | Over the integers the trace condition is nonnegativity of all Möbius net traces. |
| Theorem 1.1 | [`theorem_1_1_sufficiency`](GeneralizedSpectralConjecture/MainTheorem.lean#L2305) | One primitive matrix witnesses both equivalences over the original ring. |
| Proposition 6.3 | [`strongShiftEquivalent_of_elemPolyEquiv`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean#L1780) | Stable elementary equivalence of the pencils gives strong shift equivalence. |
| Proposition 7.2 | [`proposition_7_2_quadratic_asymptotic_bound`](GeneralizedSpectralConjecture/QuadraticDirect.lean#L2837) | Order bound for integral $2\times 2$ matrices with an irrational Perron root. |
| Section 8 | [`example_bh1993_optimal_order4`](GeneralizedSpectralConjecture/Examples.lean#L1273) | The least order for $B_0$ is four. |
| Section 8 | [`example_M_optimal_order3`](GeneralizedSpectralConjecture/Examples.lean#L1319) | The least order for $M$ is three. |
| Appendix A | [All 38 declarations](docs/FORMALIZATION_STATUS.md) | The main theorem, supporting results in Sections 2–7 and examples in Section 8. |

### Scope, proof-order, and faithfulness notes

- **Equivalence over the original ring.** The [definitions](GeneralizedSpectralConjecture/Defs.lean) allow connecting matrices with signed entries. The primitive representative has nonnegative entries and a strictly positive power.
- **Trace conditions.** Write $T_n=\operatorname{tr}(B^n)$. For $S\ne\mathbb Z$ all $T_n$ must be nonnegative, and $T_n>0$ implies $T_{mn}>0$ for all positive integers $m,n$. Over $\mathbb Z$ the requirement is $\sum_{d\mid n}\mu(n/d)T_d\ge 0$ for every $n\ge 1$.
- **Necessity.** The paper uses the Fitting decomposition to compare nonzero spectra. [`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) uses traces and interpolation.
- **Strong shift equivalence.** Section 6 eliminates paths and auxiliary stages over $S[t]$. [Proposition 6.3](GeneralizedSpectralConjecture/StrongShiftEquiv.lean#L1780) then gives strong shift equivalence over $S$. Its generators include invertible constant matrices. See also [Theorem 7.2 in the preprint on strong shift equivalence](https://arxiv.org/pdf/1501.04695v2#page=36).
- **Integer boundary case.** For $S=\mathbb Z$ and Perron root one, Lean uses the implication from shift equivalence to strong shift equivalence over $\mathbb Z$ proved in [`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean#L1208).
- **Examples.** [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) proves realizations of orders 20, 23, 31 and 33. Two further proofs in [`ExactExtras.lean`](extra/ExactExtras.lean) verify that the minimum entry of the eleventh power of the order-23 matrix is 8 and compute three hub determinants. These two results are separate from the 38 declarations.

## Reproduce the build and audits

[`lean-toolchain`](lean-toolchain) pins Lean `4.33.1` and [`lake-manifest.json`](lake-manifest.json) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

```bash
git clone https://github.com/intern233/generalized-spectral-conjecture.git
cd generalized-spectral-conjecture
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify_release.py
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false extra/ExactExtras.lean
```

[`verify_release.py`](tools/verify_release.py) checks source hashes and imports, scans for forbidden constructs, runs `lake --wfail build`, checks statement types and axiom dependencies, and replays the library with `leanchecker`. The last command checks the two additional proofs separately.

After the build, the individual checks can also be run directly.

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture
```

[`StatementCheck.lean`](tools/StatementCheck.lean) compares each exported type with an explicit Lean restatement by definitional equality. [`Audit.lean`](tools/Audit.lean) checks axiom dependencies across the library, including private declarations. Both checks require the public names in `PaperStatements` to match the list of 38 exactly. The [regression tests](tests/README.md) cover 48 parser cases and three isolated tests for unexpected exports.

<details>
<summary>Optional checks of the explicit matrices</summary>

Run these commands from the repository root with Python assertions enabled.

```bash
python3 -m pip install -r supplementary/checks/requirements.txt
python3 -B extra/witnesses.py
PYTHONPATH="$PWD/supplementary/checks" python3 -B extra/bridge.py GeneralizedSpectralConjecture/ConcreteCertificates.lean
```

[`witnesses.py`](extra/witnesses.py) checks the order-20 and order-23 matrices. [`bridge.py`](extra/bridge.py) compares reconstructed intertwiners with the Lean tables for two order-31 cases and the order-33 case. The [supplementary scripts](supplementary/checks/) provide additional numerical and algebraic checks.

</details>

## Source and validation record

[`GeneralizedSpectralConjecture.lean`](GeneralizedSpectralConjecture.lean) imports 17 submodules. The [source inventory](source_inventory.json) records the 18 modules, their imports, sizes and SHA-256 hashes.

<details>
<summary>Lean modules by topic</summary>

| Topic | Modules |
| --- | --- |
| Definitions and subrings | [`Defs.lean`](GeneralizedSpectralConjecture/Defs.lean), [`SubringDichotomy.lean`](GeneralizedSpectralConjecture/SubringDichotomy.lean) |
| Renewal series and analytic estimates | [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean), [`WeightedSeries.lean`](GeneralizedSpectralConjecture/WeightedSeries.lean), [`HolomorphicRing.lean`](GeneralizedSpectralConjecture/HolomorphicRing.lean) |
| Polynomial normalization | [`DenseNormalization.lean`](GeneralizedSpectralConjecture/DenseNormalization.lean), [`IntegerInterpolation.lean`](GeneralizedSpectralConjecture/IntegerInterpolation.lean), [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) |
| Graph construction and equivalences | [`GraphAssembly.lean`](GeneralizedSpectralConjecture/GraphAssembly.lean), [`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean), [`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) |
| Theorem 1.1 | [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean), [`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) |
| Quadratic case and examples | [`QuadraticDirect.lean`](GeneralizedSpectralConjecture/QuadraticDirect.lean), [`Examples.lean`](GeneralizedSpectralConjecture/Examples.lean), [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) |
| Statements in Appendix A | [`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean) |

</details>

The [30 December 2026 validation record](docs/validation-2026-12-30.json) covers 34,253 lines of Lean, 3,538 project declarations and 3,001 theorem bodies. All 38 statement checks passed. Kernel replay skips three compiler-generated runtime helpers. The [earlier validation record](docs/validation-2026-12-21.json) is retained for reference.

## Publication metadata

The project is released under the [Apache License 2.0](LICENSE). Third-party dependencies retain their respective licenses.
