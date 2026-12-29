# Exact Border Rank of the Exterior Product Tensor wedge_n Over Every Field of Characteristic Not 2: ceil(n^2/2), Characteristic-2 Koszul Kernel, and Linear Rank Separation

- **Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205), Independent Researcher)
- **Version:** `1.0.1` · **Date:** December 29, 2026 · **License:** Apache-2.0
- **DOI:** [10.5281/zenodo.25737912](https://doi.org/10.5281/zenodo.25737912) · **Concept DOI:** [10.5281/zenodo.25728689](https://doi.org/10.5281/zenodo.25728689) *(v1.0.1 attribution erratum superseding v1.0.0 `10.5281/zenodo.25728690`; zero Lean files, theorems, or verification receipts changed)*
- **Repository:** [https://github.com/Keven-Crick/exterior-product-exact-border-rank](https://github.com/Keven-Crick/exterior-product-exact-border-rank)

**Contribution Classification:**
- **Original Discovery:** (1) **Theorem 3 (for all `n >= 6`):** exact algebraic border rank `R_bar_F(wedge_n) = ceil(n^2 / 2) = floor((n^2 + 1) / 2)` over every field `F` with `char F != 2`, closing every open interval left in Derek Wu (`arXiv:2405.05895v1`, Section 5.2) via a closed-form `Z[1/2][t]` half-split monomial degeneration of linear degree `D = 2 * floor(n / 2)` (with denominators dividing `2`; dividing output curves by `t` reduces the degree to `2 * floor(n / 2) - 1` for every `n >= 2` as a desk/Python remark not mechanized in Lean); and (2) **Theorem 4:** exact linear rank-minus-border-rank separation `R_F(wedge_n) - R_bar_F(wedge_n) = floor(n / 2) - 1` for all `n >= 2` (strict for all `n >= 4`). No counterpart to Theorems 3 (`n >= 6`) or 4 was found in our updated dated literature search as of December 29, 2026 across arXiv, Crossref, OpenAlex, Zenodo (including targeted Koszul, Smith normal form, and border-rank re-sweeps), Hexagon, and GitHub; MathSciNet, zbMATH, paywalled journal full-text archives, and unindexed private repositories were not exhaustively searched, and no claim of priority is made.
- **Rediscovery + Extension + Formalization:** **Theorem 2a** (`R_bar_F(wedge_n) >= ceil(n^2 / 2)` for `char F != 2`, crediting Derek Wu `arXiv:2405.05895v1` Cor. 1, Suhas Vadan Gondi `arXiv:2508.17845v2` Rem. 6.1.2, Derksen and Makam 2019 Lem. 1.11 at `n = 3`, and **M. Drake Stapleton `doi:10.5281/zenodo.25219672` / Concept `25219671`, December 15, 2026, Theorem 1**, whose exact integral Smith normal form of the signed-Hodge Koszul flattening of `det_n` at split `(1, n - 2)` coincides with `wedge_n` via Hodge duality and already establishes both `char F != 2` full rank and `char F = 2` nullity `C(n, 3)` / rank `n * C(n, 2) - C(n, 3)`); **Theorem 2b** (rebadged in `v1.0.1` from `Original Discovery` to credit **Stapleton `doi:10.5281/zenodo.25219672` Theorem 1** for the all-`n` characteristic-2 nullity `C(n, 3)` and rank `n * C(n, 2) - C(n, 3)`, alongside Derksen-Makam 2019 Lem. 1.11 and Krishna-Makam 2021 Sec. 3.1 at `n = 3`; adding the explicit integer left inverse `C_n K_n = 2 I_N`, formal `F[[t]]` DVR right-kernel proof over finite fields, explicit coordinatewise characterization and triple-indicator basis of `ker K_n`, and pure-`Init` Lean 4.37.0 formalization since Stapleton reports Lean 4 not run); and **Theorem 3 for `n = 3, 4, 5`** (crediting Derksen-Makam 2019 Cor. 1.12, Wu 2024 Props. 5-6 & Cor. 2, Austin Conner's `Z[1/4]` `T_4` curve, CGLV 2022, and Strassen 1983).
- **Formalization:** **Theorem 1** (`R_F(wedge_n) = C(n, 2) + n - 1` over every field `F` of arbitrary characteristic and every `n >= 2`), previously proved mathematically by Yilin Liu (`hexagon:2611.01113v1`, Thm. 6.1) and Mohammad Arab (`doi:10.5281/zenodo.24876544`, Concept `24876543`, Thm. 2) after Ye-Lim (2018), Krishna-Makam (2021), and Fawzi et al. (2022), is formalized end-to-end together with Theorems 2a, 2b, 3, and 4 in zero-dependency pure-`Init` Lean `4.37.0` (`169/169` public theorems audited in `Audit.lean` under standard kernel axioms only).
- **Independent Verification:** Dual-ISA (`x86_64` and `aarch64`) `lake env leanchecker -v --fresh Audit` replays on both the exact final `9e0357db...` public `repro/lean/` folder (`169/169` public theorems, byte-identical digest `caa6dd4a27974fe6...`) and the pre-comment-edit reference archive (`a8e9739f...`, byte-identical digest `837d268817ec87db...`), `x86_64`-only `lean4export 3.1.0` comparison (`384,883,025` bytes, `f45c5c555a4d22d7...`) and `x86_64`-only Rust type checker `nanoda` (`63,316` declarations, `0` type errors) on the `35`-edit intermediate snapshot (`81634cf8...`), exact zero-float Python verification (`repro/checks.py`), and `19 + 1` adversarial/singularity controls plus `22` damaged-copy refusals and `2` `leanchecker` tamper controls.
- **Compounding Leverage:** The monomial weight reduction (`hasBorderRank_of_weighted`) plus half-split `Z[1/2][t]` shifts collapse formal-power-series border-rank proofs over arbitrary fields of characteristic not `2` to finite scalar identities, while explicit integer-entry block-diagonal left inverses `C_n K_n = c I_N` paired with the `F[[t]]` DVR right-kernel theorem (`fps_exists_nonzero_kernel`) provide a representation-theory-free template for structured tensors with prime-characteristic obstructions.

## Main Results

Let `F` be a commutative field and `wedge_n : F^n x F^n -> Lambda^2(F^n)` the canonical bilinear exterior product tensor (`n >= 2`), with coordinates `u_i v_j - u_j v_i` for `0 <= i < j < n`. Write `R_F(wedge_n)` for ordinary tensor rank over `F` and `R_bar_F(wedge_n)` for algebraic border rank over formal power series `F[[t]]`.

| Theorem | Statement (all `n >= 2`, except 2b for all `n >= 0`) | Field Scope | Lean 4.37.0 Theorem |
| :--- | :--- | :--- | :--- |
| **Theorem 1** | `R_F(wedge_n) = C(n, 2) + n - 1` | Every field `F` | `WedgeRank.wedge_exact_rank_all_fields` |
| **Theorem 2a** | `R_bar_F(wedge_n) >= ceil(n^2 / 2) = floor((n^2 + 1) / 2)` | `char F != 2` | `WedgeRank.koszul_border_lb_all_n` |
| **Theorem 2b** | `v in ker K_n` iff `v = 0` on repeated indices and `v` is constant on every triple block `(x,(y,z)), (y,(x,z)), (z,(x,y))` | `char F = 2` | `WedgeRank.koszul_wedge_char2_kernel_iff` |
| **Theorem 3** | `R_bar_F(wedge_n) = ceil(n^2 / 2) = floor((n^2 + 1) / 2)` via explicit `Z[1/2][t]` half-split degeneration (`D = 2 * floor(n / 2)`; degree reduction to `2 * floor(n / 2) - 1` is a desk/Python remark) | `char F != 2` | `WedgeRank.ExactBorderUB.wedge_exact_border_rank_all_n` |
| **Theorem 4** | `R_F(wedge_n) - R_bar_F(wedge_n) = floor(n / 2) - 1` (strict for all `n >= 4`) | `char F != 2` | `WedgeRank.wedge_complete_rank_and_border_rank` |

### Exact Values (`n = 2..10`)

| `n` | `R_F(wedge_n)` (all `F`) | `R_bar_F(wedge_n)` (`char F != 2`) | Gap `floor(n/2) - 1` | Wu (2024) over `C` | `char F = 2` border rank |
| ---: | ---: | ---: | ---: | :--- | :--- |
| 2 | 2 | 2 | 0 | — | 2 (exact, all char) |
| 3 | 5 | 5 | 0 | 5 | 4 < 5 (sharp; Pullagurla Prop. 1.4 + Derksen-Makam + Krishna-Makam) |
| 4 | 9 | 8 | 1 | 8 | in `{7, 8}` (open) |
| 5 | 14 | 13 | 1 | 13 | in `[10, 13]` (open) |
| 6 | 20 | 18 | 2 | 18 to 19 | in `[14, 19]` (open) |
| 7 | 27 | 25 | 2 | 25 to 26 | in `[19, 26]` (open) |
| 8 | 35 | 32 | 3 | 32 to 34 | in `[24, 34]` (open) |
| 9 | 44 | 41 | 3 | 41 to 43 | in `[30, 43]` (open) |
| 10 | 54 | 50 | 4 | 50 to 53 | in `[37, 53]` (open) |

### Characteristic-2 Sharpness at `n = 3` and Open Problems

- **Sharpness at `n = 3`:** Over every field `F` of characteristic `2`, `wedge_3` is isomorphic to `det_3 = per_3`. Pullagurla (`doi:10.5281/zenodo.25594955`, Concept `25594954`, Prop. 1.4) states the geometric direct-sum result `R_bar_F(det_3^(oplus k)) = 4k` over algebraically closed fields of characteristic `2`; extracting its `{0, 1}`-coefficient four-cube identity and combining it with the rank-8 Koszul flattening lower bound (Derksen and Makam 2019, Lemma 1.11 / Lemma 1.13; Krishna and Makam 2021, Section 3.1, Proposition 3.5) yields `R_bar_F(wedge_3) = 4 < 5 = ceil(3^2 / 2) = R_F(wedge_3)` over arbitrary characteristic-2 fields (checked over `F_2` in `repro/checks.py` `S01`, including exhaustive verification over all `343 = 7^3` nonzero rank-1 products over `F_2`). Thus the `char F != 2` hypothesis in Theorems 2a and 3 is sharp already at `n = 3`.
- **Open Problem 1 (`char F = 2`, `n >= 4`):** Exact algebraic border rank in characteristic `2` remains open for `n >= 4`, bounded between `ceil(n(n + 1) / 3)` (from Corollary 1.1 / Theorem 2b) and `C(n, 2) + n - 2` (from the four-cube `n = 3` witness plus Wu's denominator-free `Z[t]` step, narrowing `n = 4` from `{7, 8, 9}` to `{7, 8}`).
- **Open Problem 2 (Higher exterior products `wedge^k`, `k >= 3`):** Exact border ranks for `k >= 3` remain open (complex lower bounds for `V x Lambda^r V -> Lambda^(r+1) V`, `r < n - 1`, are given in Gondi, `arXiv:2508.17845v2`, Remark 6.1.2, Eq. (6.1.3)).
- **Open Problem 3 (Finite-field cactus and smoothable rank):** Algebraic (`F[[t]]`) border rank is formalized here; comparison with scheme-theoretic cactus and smoothable rank over finite fields remains open.

## Three-Tier Verification Boundary

1. **Tier 1 — Machine-Checked Pure-`Init` Lean `4.37.0` (`repro/lean/`):**
   - `10` files (`7` `.lean` files, `5,752` Lean LOC / `5,770` total lines, `310,295` bytes), `packages = []`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, zero `unsafe`.
   - **`169/169` public theorems audited in `Audit.lean`** (`100` in `Field.lean` including `@[simp] theorem WedgeRank.finSum_zero`, `11` in `LinAlg.lean`, `9` in `ExactRank.lean`, `33` in `KoszulBorderLB.lean`, `12` in `ExactBorderUB.lean`, `4` in `WedgeRank.lean`) plus `32` private lemmas; standard kernel axioms `{propext, Classical.choice, Quot.sound}` only (`63` zero-axiom theorems).
   - **Exact public-folder Dual-ISA `leanchecker -v --fresh Audit` PASS:** `x86_64` (AMD EPYC 7B12: `lake --wfail build` `24.6 s`, `leanchecker --fresh` `84.7 s`, total `129.5 s`) and `aarch64` (Arm Cortex-A720/X4: `lake --wfail build` `24.8 s`, `leanchecker --fresh` `65.1 s`, total `120.4 s`), verifying the final `9e0357db...` `repro/lean/` tree with bit-identical digest `caa6dd4a27974fe64742fa189de99dbad284728d12a3a66144d892544cd27a8f`.
   - **Pre-comment-edit Dual-ISA reference runs & `x86_64`-only Rust `nanoda` cross-check:** Pre-edit archive `a8e9739f...` passed Dual-ISA `--fresh Audit` (`x86_64` `126.5 s` / `aarch64` `174.4 s`, byte-identical digest `837d268817ec87db...`, `168` theorems in the earlier `Audit.lean`; noting transparently that `M04/M05/M07` in the reference runs failed on missing `Decidable` synthesis and were replaced in `repro/lean_mutants.json` by paired `GF3`-accepted / `GF2`-refuted controls). On `x86_64` only, `local_run`, `lean4export 3.1.0`, and the Rust type checker `nanoda` ran on the `35`-edit intermediate snapshot (`81634cf8...`, differing from the final `9e0357db...` tree only by `2` comment lines in `KoszulBorderLB.lean` and the added `#print axioms` line in `Audit.lean`): `lean4export` produced a byte-identical `384,883,025`-byte (`7,187,650`-line) export (`f45c5c555a4d22d7...`) before and after those comment edits, verified with `0` type errors across `63,316` declarations by `nanoda` (`x86_64`-only).
   - **Lean adversarial controls (`10/10` refused):** `9` false statements (`M01`--`M06`, `M08`--`M10`) plus `M07` (whose statement `HasBorderRank 4 (wedgeTensor (F := GF2) 4) 8` is true over `F_2`, while Lean refuses deriving it from Theorem 3's `char F != 2` proof); `8/8` paired right-constant controls accepted + `2/2` module-source mutations (`M08`, `M09`), plus `2/2` `leanchecker` tamper controls (planted `debug.skipKernelTC` false theorem and damaged `KoszulBorderLB.olean`).
2. **Tier 2 — Independent Zero-Float Exact Python (`repro/checks.py`):**
   - `10/10` positive checks (`P01`--`P10`), `1/1` char-2 sharpness check (`S01`), `9/9` mutated-input rejections (`N01`--`N05`, `N07`--`N10`), `1` unmutated char-2 singularity confirmation (`N06`: `rank_{F_2}(K_3) = 8 < 9`, `rank_{F_2}(K_4) = 20 < 24`), and `22/22` in-memory damaged-copy refusals in `repro/verify_all.py`; deterministic output SHA-256 `afeab0d1d2f92f51...`.
3. **Tier 3 — Explicit Desk-Only Remarks (Not Mechanized in Lean):**
   - Equivalence of `F[[t]]` algebraic border rank with Zariski-closure border rank over `C`; counting `dim_F(ker K_n) = C(n, 3)` and `rank_F(K_n) = n * C(n, 2) - C(n, 3)` from Theorem 2b's coordinatewise characterization; degree reduction from `D = 2 * floor(n / 2)` to `2 * floor(n / 2) - 1`; and characteristic-2 sharpness (`n = 3`) / open-regime bounds (`n >= 4`).

## Offline Reproduction

The `repro/` directory contains `20` files (`19` listed in `repro/SHA256SUMS` plus `SHA256SUMS`, `453,040` bytes total; `repro/SHA256SUMS` SHA-256 `e1e42bc88b1cc357...`). All checks run strictly offline on read-only copies with Python 3.12+ standard library (and Lean `4.37.0` for kernel replay):

```bash
python3 -I -B repro/verify_all.py
python3 -I -B repro/checks.py
python3 -I -B repro/verify.py --with-lean
python3 -I -B repro/verify.py --with-lean --toolchain /path/to/lean-4.37.0-linux
```

`repro/verify_all.py` completes in ~1 second; `repro/verify.py --with-lean` requires up to `2.5 GB` RAM and `2-4` minutes on an idle machine.

## Repository Contents

- `latex/main.tex`, `latex/references.bib`, `latex/main.pdf` — full self-contained manuscript with inline TikZ figures and `60` verified references (`1:1` BibTeX parity).
- `repro/` — offline verification package (`lean/` pure-`Init` Lean `4.37.0` package, `checks.py`, `expected_output.json`, `verify_all.py`, `verify.py`, `lean_mutants.json`, `lean_verification_receipt.json`, `source_edits.json`, `README.md`, `LICENSE`, `SHA256SUMS`).
- `CITATION.cff`, `.zenodo.json`, `README.md`, `LICENSE`, `SHA256SUMS`.
