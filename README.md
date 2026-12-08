# Structural Obstructions to Nowhere-Dense Weak Tiles

**Author:** Josh Roberts  
**Formalization:** Lean 4 (`v4.33.1`) + Mathlib (`1,309` LOC, `11` audited theorems, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only)  
**Manuscript:** [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf) (`math.CA` / `math.FA`)

---

## Plain-English Overview

A bounded measurable set $\Omega \subset \mathbb{R}^d$ of positive Lebesgue measure is called a **spectral set** if $L^2(\Omega)$ has an orthogonal basis of complex exponentials. Lev and Matolcsi (2022) proved that every spectral set must **weakly tile** its complement: there exists a positive locally finite Borel measure $\nu$ on $\mathbb{R}^d$ such that $\mathbf{1}_\Omega * \nu = \mathbf{1}_{\Omega^c}$ almost everywhere. Kolountzakis, Lev, and Matolcsi (2023, Problem 7.1) asked whether a bounded measurable **nowhere dense** set $\Omega \subset \mathbb{R}^d$ of positive measure can be spectral in dimension $d \ge 2$.

This repository establishes and machine-checks four sharp structural obstructions to nowhere-dense weak tiles in **every dimension $d \ge 1$**:

1. **Compact Boundary Nullity (Theorem 1 & Corollary 1):** Any compact set $E \subset \mathbb{R}^d$ that weakly tiles $E^c$ has Lebesgue-null boundary, $m(\partial E) = 0$ — the exact compact-set dual of Lev–Matolcsi's open-set boundary theorem. Consequently, **no compact nowhere-dense set of positive measure** (symmetric or asymmetric, in any dimension $d \ge 1$) can weakly tile its complement or be spectral. This subsumes Theorem 1.8 of Kolountzakis–Lev–Matolcsi (2023) for symmetric Cantor sets in $\mathbb{R}$ and the compact/Jordan-boundary case of their Theorem 1.9.
2. **Essential-Closure Half-Density Obstruction (Theorems 2 & 2'):** For *any* bounded measurable nowhere-dense set $\Omega \subset \mathbb{R}^d$ (compact or non-compact) weakly tiling $\Omega^c$ via a symmetric locally finite $\sigma$-finite measure $\nu$ (which includes the canonical weak-tiling measure of every spectral set), at least half the measure of the closure — and even of the smaller **essential closure** $\Omega^* = \{x : \forall r > 0,\; m(\Omega \cap B(x,r)) > 0\}$ — must lie outside $\Omega$:
   $$2\,m(\Omega) \le m(\Omega^*) \le m(\overline{\Omega}).$$
3. **Elimination of Purely Atomic Weak Tilings (Theorem 3A & Corollary 3B):** For *any* bounded nowhere-dense set $\Omega \subset \mathbb{R}^d$ and any weak-tiling measure $\nu = \nu_d + \nu_c$ with $\nu_d = \sum_{n=0}^\infty c_n \delta_{t_n}$ locally finite (atoms may accumulate or even be dense), the continuous part satisfies $\nu_c(x - \overline{\Omega}) \ge 1$ for every $x \in \mathbb{R}^d$. In particular, no purely atomic measure can weakly tile $\Omega^c$.
4. **Mandatory Singular-Continuous Component (Theorem 3C & Corollary 3D):** Decomposing $\nu = \nu_d + \nu_{\mathrm{ac}} + \nu_{\mathrm{sc}}$ with $\nu_{\mathrm{ac}} \ll m$, convolution continuity of $\mathbf{1}_\Omega * \nu_{\mathrm{ac}}$ together with Tonelli null-set invariance forces
   $$\forall x_0 \in \Omega^*,\qquad \nu_{\mathrm{sc}}(x_0 - \Omega^*) \ge 1.$$
   Therefore, **no measure of the form $\nu_d + \nu_{\mathrm{ac}}$ can weakly tile the complement of any bounded measurable nowhere-dense set of positive measure** in any dimension $d \ge 1$: every weak-tiling measure $\nu$ must carry a substantial singular-continuous component $\nu_{\mathrm{sc}} \neq 0$.

---

## Scope & Anti-Overclaim Boundary

These results **do not** resolve the full open problem of Kolountzakis–Lev–Matolcsi (2023, Problem 7.1) for general non-closed bounded measurable nowhere-dense sets in $d \ge 2$. Instead, they isolate the exact remaining obstruction to a single narrow regime:

- $\Omega \subset \mathbb{R}^d$ must be **non-closed** (indeed not equal a.e. to any compact set), with essential-closure gap $m(\Omega^* \setminus \Omega) \ge m(\Omega) > 0$; **and**
- its weak-tiling measure $\nu$ must possess a **nonzero singular-continuous component** satisfying $\nu_{\mathrm{sc}}(x_0 - \Omega^*) \ge 1$ for every $x_0 \in \Omega^*$.

In dimension $d = 1$, spectral sets are already ruled out because every spectrum of a bounded measurable set is periodic (Iosevich–Kolountzakis 2013), which makes the associated weak-tiling measure purely atomic (ruled out by Corollary 3B). Whether a non-closed bounded measurable nowhere-dense set can weakly tile its complement with a singular-continuous measure $\nu_{\mathrm{sc}} \neq 0$ remains open even in $\mathbb{R}^1$, and whether such a set can be spectral in $\mathbb{R}^d$ ($d \ge 2$) remains open.

---

## Verified Lean 4 Theorem Inventory

All 11 declarations below are checked by [`scripts/audit_axioms.lean`](scripts/audit_axioms.lean) with zero `sorry`, zero warnings, and strictly the three standard Lean/Mathlib axioms `[propext, Classical.choice, Quot.sound]`:

| Paper Result | Lean 4 Declaration (`namespace CompactWeakTile`) | Module |
| :--- | :--- | :--- |
| Lemma (USC) | `usc_measure_sub_preimage` | [`NowhereDenseWeakTiles/CompactWeakTile.lean`](NowhereDenseWeakTiles/CompactWeakTile.lean) |
| Theorem 1 | `compact_weakTile_measure_frontier_eq_zero` | [`NowhereDenseWeakTiles/CompactWeakTile.lean`](NowhereDenseWeakTiles/CompactWeakTile.lean) |
| Corollary 1 | `not_weakTile_of_isCompact_isNowhereDense` | [`NowhereDenseWeakTiles/CompactWeakTile.lean`](NowhereDenseWeakTiles/CompactWeakTile.lean) |
| Lemma (Closure bound) | `one_le_closure_conv_of_nowhereDense_weakTile` | [`NowhereDenseWeakTiles/CompactWeakTile.lean`](NowhereDenseWeakTiles/CompactWeakTile.lean) |
| Theorem 2 | `half_density_of_nowhereDense_symmetric_weakTile` | [`NowhereDenseWeakTiles/CompactWeakTile.lean`](NowhereDenseWeakTiles/CompactWeakTile.lean) |
| Theorem 3A | `one_le_cont_closure_conv_of_nowhereDense_weakTile` | [`NowhereDenseWeakTiles/CompactWeakTile.lean`](NowhereDenseWeakTiles/CompactWeakTile.lean) |
| Corollary 3B | `not_purelyAtomic_weakTile_of_isNowhereDense` | [`NowhereDenseWeakTiles/CompactWeakTile.lean`](NowhereDenseWeakTiles/CompactWeakTile.lean) |
| Theorem 2' | `half_density_essClosure_of_nowhereDense_symmetric_weakTile` | [`NowhereDenseWeakTiles/SingularContinuousObstruction.lean`](NowhereDenseWeakTiles/SingularContinuousObstruction.lean) |
| Lemma (AC continuity) | `continuousAt_ac_sub_preimage` | [`NowhereDenseWeakTiles/SingularContinuousObstruction.lean`](NowhereDenseWeakTiles/SingularContinuousObstruction.lean) |
| Theorem 3C | `one_le_singCont_essClosure_conv_of_nowhereDense_weakTile` | [`NowhereDenseWeakTiles/SingularContinuousObstruction.lean`](NowhereDenseWeakTiles/SingularContinuousObstruction.lean) |
| Corollary 3D | `not_atomicPlusAC_weakTile_of_isNowhereDense` | [`NowhereDenseWeakTiles/SingularContinuousObstruction.lean`](NowhereDenseWeakTiles/SingularContinuousObstruction.lean) |

---

## Reproducible Verification

Requires Lean 4 (`v4.33.1`, pinned in [`lean-toolchain`](lean-toolchain)) and Lake/Mathlib (`lake-manifest.json`).

```bash
lake build
lake env lean scripts/audit_axioms.lean
```

Expected output: `Build completed successfully`, followed by 11 lines confirming each declaration depends only on `[propext, Classical.choice, Quot.sound]`.

To rebuild the manuscript PDF from source:

```bash
cd paper
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

---

## AI-Assistance and Formal Verification Disclosure

Portions of the proof exploration, Lean 4 formalization, and manuscript preparation were assisted by custom locally trained reasoning models and an automated formal-verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude). All mathematical definitions, theorem statements, and proofs in this repository are independently machine-checked by the Lean 4 kernel (`v4.33.1`) against Mathlib using only the standard axioms `[propext, Classical.choice, Quot.sound]`; none of these models or tools are required to verify any result in the paper.

---

## License

Dual-licensed: Apache-2.0 for Lean 4 code and scripts; CC-BY-4.0 for the manuscript in `paper/`. See [`LICENSE`](LICENSE).
