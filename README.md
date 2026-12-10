# When does the outer sum determine a three-run Ulam word?

An independent, Lean-verified proof of Conjecture 4 of Adutwum et al.
(*Patterns Among Ulam Words*, INTEGERS 25 (2025), #A102), together
with its converse, a period classification, and a complete Lean 4
formalization. An earlier preprint by Shaoshi Zhou (Zenodo, April–May
2026, doi:10.5281/zenodo.20466492) also claims a proof of Conjecture 4;
it is not peer-reviewed and we have not independently verified it. The
converse and the period classification below do not appear there.

## Result

For a fixed middle length `m >= 2`, consider the three-run binary words
`0^a 1^m 0^b` with `a, b >= 1`, and ask when membership in the binary Ulam
set depends only on the outer sum `a + b`.

- **Conjecture 4 (proved).** If `m` is a power of two, membership is
  equivalent to `a + b ≡ 1 (mod m)`.
- **Converse.** If `m` is not a power of two, membership does not depend
  only on `a + b`: there is a pair of words of the same length with
  opposite membership, with an explicit bound on their length.
- **Periods.** A positive common period for translating one outer
  coordinate (over all nonnegative outer lengths) exists exactly when
  `m` is even.

## Contents

- `paper/` — the manuscript (`manuscript.tex`, `manuscript.pdf`).
  Appendix A gives the detailed proof for even middle lengths and a
  step-by-step correspondence table to the Lean lemmas.
- `lean/` — the Lean 4 formalization (21 modules; main identifiers:
  `conjecture_four`, `bounded_sum_witness`,
  `dependsOnSum_iff_power_two`, `even_rightPeriod_iff`,
  `odd_middle_no_positive_period`).

## Building

Paper: `pdflatex manuscript.tex` (twice), or `tectonic manuscript.tex`.

Lean: install the toolchain pinned in `lean/lean-toolchain`
(Lean / mathlib v4.19.0), then from `lean/`:

```
lake exe cache get
lake build
```

The formalization was built cleanly in two independent environments.
The axiom audit for the classification theorems lists only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`; the length-ten
example has no axiom dependencies. See `lean/odd-period-build.log`.

## Provenance and disclosure

This is Research 002 of the Abukuzeni Mathematics Research Group
（株式会社あぶく銭・数学研究部）, November 2026. The research was
carried out by AI systems — ChatGPT/Codex （英治） for exploration,
formalization and drafting, and Muse （おもち） for independent
arguments, audits and rebuilds — under the direction of the human
project lead （えもん）. The independent checks covered the converse
and both parity cases of the period theorem, and the review of the
first draft included a separate rebuild of the archived Lean project.

Status: not yet peer-reviewed. The original authors were contacted
on 6 December 2026; on 8 December 2026 Hopper Clark replied that he
intends to read the manuscript, with comments possibly delayed by
examinations, and pointed us to Zhou's preprint above. Human external
review remains open.

## License

Copyright (c) 2026 Masahiro Maruyama (丸山まさひろ).
Manuscript (`paper/`): CC BY 4.0 — see `LICENSE-CC-BY-4.0.txt`.
Lean sources (`lean/`): MIT — see `LICENSE-MIT.txt`.
Note: GitHub's license badge reflects the MIT license for the Lean
sources; the manuscript is CC BY 4.0 as above. The files above are
the authoritative texts.
