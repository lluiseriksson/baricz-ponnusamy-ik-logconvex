# Complete Resolution of the Baricz-Ponnusamy Conjecture and Sharp Weighted Correction of Theorem 2 for $I_\nu(u) K_\nu(u)$

Author: **Lluis Eriksson**

This repository contains the complete paper, zero-float FLINT/Arb interval arithmetic certificates, 50-digit independent high-precision verification, adversarial pytest suite, and `Init`-only Lean 4.36.0 formalization resolving the 2013 conjecture and Theorem 2 of Baricz and Ponnusamy (*Proc. Amer. Math. Soc.* 141(2), 523-532) on the convexity and log-convexity of $\nu \mapsto P_\nu(u) = I_\nu(u) K_\nu(u)$.

## Main Results

1. **Refutation and sharp weighted repair of Baricz-Ponnusamy Theorem 2 (eq. (3.1)):**
   For every fixed $\nu \ge 1/2$, the unweighted inequality $P_{\nu-1}(u) + P_{\nu+1}(u) \ge 2 P_\nu(u)$ fails for all sufficiently large $u > 0$, including closed-form $\nu = 1/2, u = 1$ ($(7 e^{-2} - 1)/2 < 0$, sign change at $u_{\mathrm{disc}}(1/2) = 0.8966410664\ldots$) and integer orders $(\nu, u) = (1, 2)$ and $(2, 5)$. For every $\nu \ge 1/2$, $(\frac{1}{2} + c) P_{\nu-1}(u) + (\frac{1}{2} - c) P_{\nu+1}(u) \ge P_\nu(u)$ holds for all $u > 0$ if and only if $c \ge 1/(4\nu)$, in which case it is strict.
2. **Universal refutation of the conjecture on $(-1, \infty)$:**
   For every $u > 0$, $P_{-1}(u) = P_1(u) < P_0(u)$ and $\partial_\nu P_\nu(u)|_{\nu=0} = -K_0(u)^2 < 0$, so $\nu \mapsto P_\nu(u)$ is neither log-convex nor convex on $(-1, \infty)$ for any $u > 0$.
3. **Complete global if-and-only-if resolution on $[0, \infty)$:**
   $\nu \mapsto P_\nu(u)$ is log-convex on $[0, \infty)$ if and only if $0 < u \le u_*$, where
   $$u_* = 0.3403203351316797129600735426152923646\ldots$$
   is the unique positive zero of $\Phi_0(u) := \partial_\nu^2 \log P_\nu(u)|_{\nu=0}$.
4. **Spectral variance identity, global hyperbola, and exact inflection curves:**
   $\nu^2 \partial_\nu^2 \log P_\nu(u) = 2(4 \mathrm{Var}(Y) + \mathbb{E}[Y](2\mathbb{E}[Y] - 1))$ via the Kontorovich-Lebedev resolvent representation, global analytic log-convexity on $2\nu \operatorname{arsinh}(j_{0,1}/(2u)) \ge 6$ (and on $\nu \ge \frac{5}{2}\sqrt{u^2 + \frac{3}{2}}$), ordinary convexity threshold $u_{\mathrm{conv}} = 0.63910667857325957754\ldots$, and asymptotic inflection curves $\nu_*(u)^2 = u^2 - \frac{13}{16} + O(u^{-2})$ and $\nu_{\mathrm{conv}}(u)^2 = \frac{1}{2} u^2 - \frac{5}{6} + O(u^{-2})$.

## Repository Structure

- `paper/main.tex` and `paper/main.pdf`: Full paper (zero LaTeX warnings).
- `verify/verify_zero_float.py`: AST `(0,0,0)` zero-float exact rational and FLINT/Arb verification of Stages 0 to 6.
- `verify/hp_check.py`: Independent 50-digit `mpmath` verification (`HP_ALL_PASS`).
- `tests/test_verification.py`: `pytest -W error` suite including AST zero-float gate and 6 adversarial negative controls.
- `lean/BariczPonnusamy.lean` and `lean/AuditAxioms.lean`: `Init`-only Lean 4.36.0 formalization of 14 exact algebraic, polynomial, and structural theorems (`-DwarningAsError=true`, axioms within `{propext, Quot.sound}`).

## Reproducing All Verification Layers

```bash
pip install -r requirements.txt
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License. See [LICENSE](LICENSE).
