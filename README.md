# End-to-End 3D $C^2$ and Rough $C^{1,\alpha}$ Calderón Uniqueness & Log-Stability from Weak $H^1(Q_L)$ DtN Data in Lean 4

Standalone Lean 4 (`v4.36.0`) + Mathlib end-to-end formalization of the **3D Calderón inverse
conductivity problem** directly from the non-vacuous Hilbert Sobolev weak conormal
Dirichlet-to-Neumann (DtN) pairing on $Q_L = (-L/2, L/2]^3$ — covering both **$C^2$ conductivities**
(Sylvester–Uhlmann 1987, Alessandrini 1988) and **genuine rough $C^{1,\alpha}$ conductivities**
($1/2 < \alpha \le 1$, strictly rougher than $C^2$, zero second derivatives; Brown 1996,
Caro–García–Reyes 2013), with zero `sorry`, zero assumed scattering transforms, zero globally $C^2$
Dirichlet solver hypotheses, and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Theorems (`Palomar/Challenge.lean`)

1. `exists_unique_weakIsoDirichletLift` — Unconditional Lax–Milgram weak $H^1(Q_L)$ Dirichlet solvability for every continuous uniformly elliptic conductivity $0 < c_{\min} \le \gamma(x) \le C_{\max}$ and every trace $G \in H^1(Q_L)$.
2. `calderon_end_to_end_uniqueness_3D_H1` — Sylvester–Uhlmann (1987) global uniqueness $\gamma_1 = \gamma_2$ for $C^2$ conductivities directly from equal weak $H^1(Q_L)$ conormal DtN pairings.
3. `calderon_end_to_end_log_stability_3D_H1` — Alessandrini (1988) explicit closed-form logarithmic stability $\|\gamma_1 - \gamma_2\|_{L^2(Q_L)} \le C (\log(1/\delta))^{-\frac{2\alpha}{2\alpha+3}}$ directly from $\|\Lambda_{\gamma_1} - \Lambda_{\gamma_2}\|_{H^1 \to (H^1)^*} \le \delta$.
4. `rough_c1_alpha_calderon_uniqueness_3D_H1` — Brown (1996) / rough $C^{1,\alpha}$ ($1/2 < \alpha \le 1$, zero second derivatives) global uniqueness $\gamma_1 = \gamma_2$ directly from equal weak $H^1(Q_L)$ conormal DtN pairings.
5. `rough_c1_alpha_calderon_log_stability_3D_H1` — Caro–García–Reyes (2013) / rough $C^{1,\alpha}$ ($1/2 < \alpha \le 1$, zero second derivatives, zero external $H^\alpha$ assumption) explicit closed-form logarithmic stability $\|\gamma_1 - \gamma_2\|_{L^2(Q_L)} \le C_{\mathrm{rough}} (\log(1/\delta))^{-\frac{\alpha(2\alpha-1)}{2\alpha+7}}$ directly from $\|\Lambda_{\gamma_1} - \Lambda_{\gamma_2}\|_{H^1 \to (H^1)^*} \le \delta$.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```

## References

1. J. Sylvester and G. Uhlmann, *A global uniqueness theorem for an inverse boundary value problem*, Annals of Mathematics **125** (1987), no. 1, 153–169, [doi:10.2307/1971291](https://doi.org/10.2307/1971291).
2. G. Alessandrini, *Stable determination of conductivity by boundary measurements*, Applicable Analysis **27** (1988), no. 1–3, 153–172, [doi:10.1080/00036818808839730](https://doi.org/10.1080/00036818808839730).
3. R. M. Brown, *Global uniqueness in the impedance-imaging problem for less regular conductivities*, SIAM J. Math. Anal. **27** (1996), no. 4, 1049–1056, [doi:10.1137/S0036141094271132](https://doi.org/10.1137/S0036141094271132).
4. P. Caro, A. García, and J. M. Reyes, *Stability of the Calderón problem for less regular conductivities*, Journal of Differential Equations **254** (2013), no. 2, 469–492, [doi:10.1016/j.jde.2012.08.031](https://doi.org/10.1016/j.jde.2012.08.031).

## License

Apache License 2.0 (see `LICENSE`, `NOTICE`, and `LICENSE.atlas`). Author: Skyler Niedzielski.
