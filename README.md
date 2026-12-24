# Turán exponents of layered graphs with bounded parent sets

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25581231.svg)](https://doi.org/10.5281/zenodo.25581231)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25581231`](https://doi.org/10.5281/zenodo.25581231) · **certXiv:** [certxiv:2612.00181](https://certxiv.org/abs/certxiv:2612.00181) · **Hexagon:** [hexagon:2612.06823](https://hexagonmath.org/abs/hexagon:2612.06823) · 23 December 2026

[Read the paper](degeneracy.pdf) · [LaTeX source](degeneracy.tex) · [Cite this work](CITATION.cff) · [Repository](https://github.com/king-tero/layered-graph-turan-exponents)

Fix an integer $r\ge2$. All edges join consecutive layers. Each vertex has at most $r$ neighbours in the preceding layer.

With three layers the supremum of the extremal exponents is $2-1/(r+1)$, even for connected graphs of minimum degree $r$ with any prescribed lower bound on girth. The example can depend on the accuracy and the girth. Attainment by one fixed graph remains open.

For four or more layers at any fixed depth the upper exponent is $2-1/(r+2)$. The restriction to consecutive layers is essential to this argument. A separate construction gives a lower exponent of $3/2+1/192$ at degeneracy two and maximum degree five.

## Reproduce the finite checks

Run these commands in the repository root on Linux with Python 3.10 or newer. The checks use only the standard library.

```sh
sha256sum --strict -c SHA256SUMS
python3 -B verify.py
```

The driver compares each program's output with the corresponding JSON file in [checks](checks/). The expected summary is in [verify.log](verify.log). Running `python3 -BO verify.py` repeats the tests with Python optimizations enabled.

- `transition.py` computes conditional probabilities on finite examples of one sampling step.
- `layers.py` checks star counts, Boolean selectors and rational exponent identities.
- `degrees.py` tests the scalar estimates in Section 4 for all 2,079 pairs with $2\le r\le64$ and $1\le l\le r$, using exact rational arithmetic.

The written proofs of the asymptotic results are in [degeneracy.pdf](degeneracy.pdf) (unchanged from v1). The Python programs check finite instances and arithmetic; in addition, the [lean](lean/) directory contains a complete Lean 4 (`v4.34.1`) / Mathlib formalization (`TCB-0`).

## Verify the Lean 4 formalization (`TCB-0`)

The [lean](lean/) project (19,847 lines across `Layered.lean`, `Checks.lean`, and `Layered/{Defs,Upper,Binary,Degree,Extra}.lean`) is checked with `Lean 4 (v4.34.1)` and Mathlib `v4.34.1` (`autoImplicit = false`, `warningAsError = true`, no `sorry`, no custom axioms beyond `[propext, Classical.choice, Quot.sound]`, no `native_decide`, and no `MeasureTheory`).

- **Unconditionally proved:** Theorem 1 (`Layered.theorem_upper`), Theorem 2 (`Layered.theorem_lower`, including exact `r` parents, connectivity, minimum degree and degeneracy `r`, girth at least `g`, maximum degree at most `C`, and order at most `C^g`), the three-layer supremum display (`Layered.three_layer_supremum`), Theorem 3 (`Layered.theorem_rect` and anchor-free `Layered.theorem_rect_orig`), Lemmas 4–6 (`Layered.lemma_alphabet`, `Layered.lemma_regular`, `Layered.lemma_criterion`), Corollary 7 (`Layered.corollary_rectangle` and `Layered.doubleJoin_props`), Theorem 8 (`Layered.theorem_degree`, both the uniform `1/16` bound and the asymptotic `(1 - ε)/8` bound for large `r` uniformly in `l`), complete subset towers (`Layered.subset_towers` for `d = 2` and the `d ≥ 3` interval `[2 - 1/(r+1), 2 - 1/(r+2)]` in `Layered.subset_towers_high_depth`), the blown-up tree obstruction (`Layered.tower_obstruction`), `r`-degeneracy (`Layered.isDegenerate_of_inClass`), and the non-layered 2-degenerate example (`Layered.non_layered_two_degenerate`).
- **Anchor sharpness:** `Layered.sharp_with_anchors_k_st` proves unconditionally that the constructed `H^+` graphs contain `K_{r+1,t}` (for `d = 2`) and `K_{r+2,t}` (for `d = 3`). `Layered.sharp_with_anchors_of_norm_graph` deduces the matching `Ω(n^{2-1/(r+1)})` and `Ω(n^{2-1/(r+2)})` lower bounds conditionally on an explicit theorem parameter `hARS` recording the cited projective norm-graph theorem of Alon, Rónyai, and Szabó (never declared as an axiom).
- **Signature and axiom guards:** [lean/Checks.lean](lean/Checks.lean) is listed in `defaultTargets` and checks both the exact top-level signatures and `#print axioms` for 18 exported declarations.

```sh
cd lean
lake exe cache get
lake build
lake env leanchecker --fresh Layered
```

## Build the paper

Use pdfLaTeX with the standard TeX Live packages for English, Latin Modern, AMS mathematics, microtype and hyperref. A separate output directory keeps the original PDF available for comparison.

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build degeneracy.tex || exit 1
done
```

The bibliography is included in the source. A different TeX distribution can change the PDF bytes.

## Authorship and license

AI assisted with mathematical exploration, literature checks, programming and exposition. The author is responsible for the results and presentation.

The repository is distributed under the [Apache License 2.0](LICENSE).
