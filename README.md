# A reversible observation law that rules out equilibrium

[Hexagon 2611.00658v1](https://hexagonmath.org/2611.00658v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

[Lean proofs](lean/) · [Scope and assumptions](lean/SCOPE.md) · [Axiom checks for 66 declarations](lean/VERIFICATION.md) · [Replay instructions](lean/REPLAY.md)

A stationary observer records one of six labels from a ten-state continuous-time Markov chain. The observed paths have the same law read forwards or backwards. Even the joint probability matrix of matched past and future observations always factors into a sum of outer products of nonnegative vectors. Could some hidden chain in detailed balance produce the same observations?

The example in Theorem 3.3 rules out every finite detailed-balance chain with instantaneous deterministic labels on the same clock. Theorem 3.5 gives a way to distinguish the example using seven observation times. A bounded score on seven-letter words has a provably larger mean for this law than for any such equilibrium law.

<!-- mathematical-illustration -->
## What disappears when five states share one label?

Watch a system twice, a short time apart. If you see state 0 followed by state 1 more often than the reverse pair, you have a clue to which way the film runs. Now display the same letter A for states 0 through 4. Both orders read AA. In the paper’s ten-state example, the symmetry goes much further. Every sequence of visible labels has the same probability as its time reversal when the observation times are reversed too.

Could a different hidden model explain this symmetry by balancing every microscopic flow with its reverse? Even though the example passes every matrix test based on factoring mirrored observations into nonnegative vectors, the paper rules out **every finite equilibrium model** with instantaneous deterministic labels on the same clock. A statistic using seven observation times proves the separation, with a margin too small for practical detection.

![Two grids compare ordered pairs at changing time lags. Merging five states into A removes all visible differences between a pair and its reverse.](docs/intuition/motion.gif)

Circle areas give the numerically computed probabilities of ordered pairs with distinct entries, and each gap is the largest difference between a pair and its reverse at that lag.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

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

The separation is mathematically positive and extremely small. The entropy-production bound assumes a finite, irreducible, stationary reciprocal chain giving exactly the same law with the same observation rule and clock. The checker verifies the numerical ingredients. The proof that the inequality applies across hidden dimensions and all admissible dynamics is in the paper.

## Source and attribution

Samuil Petkov, Department of Physics, École normale supérieure, Université PSL. [*Complete positivity and equilibrium realizations of reversible observations*](https://hexagonmath.org/2611.00658v1), Hexagon 2611.00658v1, November 2026. [PDF](https://hexagonmath.org/pdf/2611.00658v1) · [Deposited source](https://hexagonmath.org/src/2611.00658v1) · [ORCID](https://orcid.org/0009-0009-9889-253X)

The files under [paper/](paper/) reproduce the published source without changes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Verify these files against [SHA256SUMS](SHA256SUMS) with `sha256sum -c SHA256SUMS` from the repository root. The hashes match the [Hexagon file record](https://hexagonmath.org/api/v1/works/2611.00658v1/source).
