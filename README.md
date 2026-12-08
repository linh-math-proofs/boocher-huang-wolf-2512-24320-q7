# Only finitely many codimension-four arithmetic obstructions in the Boij–Söderberg cone

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

We prove that in codimension $c = 4$, only finitely many non-degenerate degree sequences $D = (0, d_1, d_2, d_3, d_4)$ ($\gcd(d_1, d_2, d_3, d_4) = 1$) have primitive Herzog–Kühl pure Betti vectors $B(D)$ violating Main Conjecture (1) ($B_i(D) < \binom{4}{i}$ for some $i$). This gives a negative answer at $c = 4$ to Question 7 (first bullet) of Boocher, Huang, and Wolf, *Arithmetic in the Boij Söderberg Cone* (`arXiv:2512.24320v1`), and establishes the finiteness regime posited in their Question 8.

## Verification

Every polynomial identity, discriminant, singularity classification, blow-up chart, logarithmic $2$-form calculation, and Klein-$4$ invariant check in the paper is independently verified in exact rational arithmetic using SymPy (zero floating-point approximations):

```bash
python3 verify_alt.py
```

Requires Python 3 and `sympy`. Runs in roughly 30–35 seconds and exits `0` if and only if every check passes.

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
