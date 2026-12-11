# Only finitely many codimension-four arithmetic obstructions in the Boij–Söderberg cone

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:2512.24320](https://arxiv.org/abs/2512.24320)  
**Read:** [Overview](proof-overview.pdf) · [Research Note](NOTE.pdf)

Boocher, Huang, and Wolf (arXiv:2512.24320v1) showed that in codimension $c = 3$ there are infinitely many non-degenerate degree sequences $D = (0, d_1, \dots, d_c)$ whose primitive Herzog–Kühl pure Betti vector $B(D)$ violates the Buchsbaum–Eisenbud–Horrocks rank bound $B_i(D) \ge \binom{c}{i}$ (Main Conjecture (1)), and asked in Question 7 whether the same infinitude holds for every codimension $c \ge 4$. We answer this question in the negative at $c = 4$: there are only finitely many non-degenerate codimension-$4$ degree sequences violating Main Conjecture (1). Every such violator lies on one of three cubic surfaces $S_r$ (for indices $i \in \{1, 3\}$) or nine quartic K3 surfaces $S_t$ (for index $i = 2$) with bounded-denominator Herzog–Kühl ratios. For all twelve surfaces we construct explicit $\Q$-rational strict normal crossings log resolutions by elementary point blow-ups carrying global logarithmic $2$-forms with algebraically independent ratios, so Lang–Vojta finiteness for surfaces of log general type restricts all but finitely many violators to finitely many algebraic curves. Using Siegel's theorem, explicit hyperelliptic genus computations, and an elementary Klein-$4$ tacnode argument on the unique critical surface $S_{1/2}$, we prove that no algebraic curve carries infinitely many violators. All algebraic, blow-up, and singularity calculations are accompanied by a standalone exact-arithmetic SymPy verification script.

## Repository layout

| path | what |
|---|---|
| [`proof-overview.pdf`](proof-overview.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Notes

- **AI assistance.** The proof search, computational verification, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_boocher_huang_wolf_2512_24320_q7,
  author       = {Linh V. H. Le},
  title        = {Only finitely many codimension-four arithmetic obstructions in the Boij–Söderberg cone},
  year         = {2026},
  url          = {https://github.com/linh-math-proofs/boocher-huang-wolf-2512-24320-q7}
}
```
