# A reversible observation law that rules out equilibrium

A stationary observer records one of six labels from a ten-state continuous-time Markov chain. The observed paths have the same law read forwards or backwards. Even the joint probability matrix of matched past and future observations always factors into a sum of outer products of nonnegative vectors. Could some hidden chain in detailed balance produce the same observations?

The example in Theorem 3.3 rules out every finite detailed-balance chain with instantaneous deterministic labels on the same clock. Theorem 3.5 gives a way to distinguish the example using seven observation times. A bounded score on seven-letter words has a provably larger mean for this law than for any such equilibrium law.

## Run the certificate

Use Python 3.10 or later with the standard library. Run from the repository root.

```sh
python -B paper/anc/check_certificate.py
```

The [checker](paper/anc/check_certificate.py) prints 68 checks and ends with `ALL CHECKS PASSED`. It also runs under `python -B -O`. The manuscript [source](paper/main.tex) gives the construction in Appendix C and the separation argument in Appendix E.

| Calculation | What to look for |
| --- | --- |
| Rational model data | Generator, stationary distribution and reflected geometry for the ten-state example |
| Seven-time moments | Two evaluations, one using the restricted adjoint and one using the actual reversed chain. Rational intervals bound the matrix exponentials. |
| Score normalization | Every one of the $6^7 = 279{,}936$ possible words receives a score in $[0,1]$. |
| Separation and dissipation | The margin $\eta$ is approximately $1.2398\times 10^{-26}$. The resulting entropy-production floor $8\eta^2/T$ is approximately $6.1475\times10^{-49}$ in the paper's units. |

The separation is mathematically positive and extremely small. The entropy-production bound assumes a finite, irreducible, stationary reciprocal chain giving exactly the same law with the same observation rule and clock. The checker verifies the numerical ingredients. The proof that the inequality applies across hidden dimensions and all admissible dynamics is in the paper. No Lean formalization is included.

## Source and attribution

Samuil Petkov, Department of Physics, École normale supérieure, Université PSL. [*Complete positivity and equilibrium realizations of reversible observations*](https://hexagonmath.org/abs/2611.00658v1), Hexagon 2611.00658v1, November 2026. [PDF](https://hexagonmath.org/pdf/2611.00658v1) · [Deposited source](https://hexagonmath.org/src/2611.00658v1) · [ORCID](https://orcid.org/0009-0009-9889-253X)

The files under [paper/](paper/) reproduce the published source without changes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Verify these files against [SHA256SUMS](SHA256SUMS) with `sha256sum -c SHA256SUMS` from the repository root. The hashes match the [Hexagon file record](https://hexagonmath.org/api/v1/works/2611.00658v1/source).
