# Quantum Tensor QEC Limits (`QTEQECLimits`)

**Author:** Edwin Jongsma  
**Lean Toolchain:** `leanprover/lean4:v4.35.0-rc2`  
**Mathlib Revision:** `065356127b1dc0016f66b7283ce0ce2c4055aa55`  
**Axioms:** `[propext, Quot.sound, Classical.choice]` (0 `sorry`, 0 `admit`, 0 `native_decide`, `-DwarningAsError=true`)

A standalone Lean 4 + Mathlib formalization and companion manuscript (`paper/main.tex`) proving **6 standalone theorems** under `namespace QTEQECLimits` unifying two fundamental limits of finite-dimensional quantum error correction:

- **Part I — Approximate QEC, Single-Angle Rotated-Petz Recovery, Non-Commuting JLMS & Finite-$N$ Approximate Eastin–Knill (Theorems 3.1–3.3):**
  - Elementary, zero-Bochner-integral, zero-SVD scalar Hadamard three-lines proof ($g(z) = \mathrm{Tr}(\rho^{1-z/2}\sigma^{z/2}\mathcal{N}^\dagger(\mathcal{N}(\sigma)^{-z/2}\mathcal{N}(\rho)^{z/2}))$ + projective-measurement Bhattacharyya–Fuchs–van de Graaf) of the general full-rank mixed-state rotated-Petz–Pinsker bound in Wilde (2015)'s state-dependent setting (distinct from JRSWW 2018's $\rho$-independent universal integral recovery map), yielding a **$\rho$-dependent single finite rotation angle $t_0 \in \mathbb{R}$**:
    $$\tfrac{1}{2}\,\|\mathcal{R}^{[t_0]}_{\sigma,\mathcal{N}}(\mathcal{N}(\rho)) - \rho\|_F^2 \le D(\rho\|\sigma) - D(\mathcal{N}(\rho)\|\mathcal{N}(\sigma)).$$
  - Full-rank quantum Pinsker–Klein rigidity and exact isometric invariance of Umegaki relative entropy; explicit non-commuting phase-flip witness at $\sigma = \mathrm{diag}(3/4, 1/4)$, $\rho = |+\rangle\langle+|$, $t^* = -\pi / (4 \log 3)$ proving strict rotated-Petz improvement over the unrotated ($t = 0$) Petz map: $\|\mathcal{R}^{[t^*]}(\mathcal{N}(\rho)) - \rho\|_F^2 = \tfrac{13}{16} - \tfrac{\sqrt{6}}{4} < \tfrac{13}{16} - \tfrac{\sqrt{3}}{4}$.
  - Quantitative Bény–Oreshkov recovery-vs-leakage trade-off, exact CPTP dephasing/depolarizing channel realization of the non-commuting JLMS defects with phase-boundary crossover $p_c \in (0, 1)$ and unbounded multiplicative separation, exact Petz recovery of the CPTP qubit erasure channel $\mathcal{E}_{p_e}$, and finite-$N$ $U(1)$-covariant Approximate Eastin–Knill $\Omega(1/N^2)$ complementary-channel leakage lower bound.
- **Part II — Non-Planar BPT qLDPC Wiring Walls, Graph Expansion, Explicit Super-Planar `SimplexHGP` & Circulant Lifted-Product CSS Codes (Theorems 4.1–4.3):**
  - Sharp non-asymptotic quadratic non-planar BPT wiring wall $k d^2 \le 320 r^4 L^2 + 4 E_{\mathrm{cross}} d^2$, single-qubit super-planar distance wall $1 \le k \implies d \le 4 r L + 2 E_{\mathrm{cross}}$, deep super-planar scaling $k \le 8 E_{\mathrm{cross}}$ and $k d \le 32 E_{\mathrm{cross}}^2$, and conditional asymptotic refutation of the naive $M(r^4 L^2 + E_{\mathrm{cross}}^2)$ bound by constant-weight (`IsLDPC`) good qLDPC codes.
  - Interaction-graph CSS vertex-separator decoupling (`SupportsCSSChecks` $\implies$ `IsVertexSeparator` + stabilizer decoupling), edge-cut capacity bound $k \le |\partial_E A_0|$, and Cheeger edge-expansion lower bound $h c |V| \le |\partial_E A_0|$; 3D non-planar BPT bound on $\mathrm{Fin}\,L \times \mathrm{Fin}\,L \times \mathrm{Fin}\,L$; $o(n)$ coupler impossibility phase transition; max-coupler-length trade-off $k d^2 \le 320 \max(r, R_{\mathrm{long}})^4 L^2$; and coupler-efficiency ceiling at $d \le L$.
  - Binary circulant Bivariate-Bicycle, quasi-cyclic block-circulant, and lifted-HGP CSS codes with constant-weight `IsLDPC` independent of lift size $\ell$; explicit super-planar infinite `SimplexHGP` CSS code family ($r \ge 2$, $n \le 2 \cdot 4^r$, $k = r^2$, $d \ge 2^{r-1}$, $r^2 n \le 8 k d^2$); bounded-weight super-planar HGP theorem breaking $320 r_{\mathrm{loc}}^4 n_{\mathrm{phys}}$; and exact $\Theta(n)$ coupler-ceiling tightness $(\alpha/8) L^2 \le E_{\mathrm{cross}} \le 2 w q L^2$.

---

## Theorem Alignment Table

| Paper Result | Lean Identifier (`QTEQECLimits.*`) | Summary & Exact Hypotheses |
|---|---|---|
| **Theorem 3.1** | `QTEQECLimits.rotated_petz_and_strict_rotation_advantage` | CPTP rotated-Petz $\mathcal{R}^{[t]}$ (full-rank $\sigma, \mathcal{N}(\sigma)$), exact isometry recovery ($\forall t \in \mathbb{R}$), finite convex mixtures ($w_j \ge 0, \sum w_j = 1$), pure-state Frobenius–fidelity chain, and explicit $t^* = -\pi/(4\log 3)$ strict gain witness. |
| **Theorem 3.2** | `QTEQECLimits.mixed_state_jrsww_pinsker_and_beny_oreshkov` | Full-rank quantum Pinsker–Klein rigidity & isometric invariance of $D(\rho\|\sigma)$; **state-dependent ($\rho$-dependent $t_0 \in \mathbb{R}$) mixed-state rotated-Petz–Pinsker** (Wilde 2015 setting); commuting rigidity; complementary-channel Stinespring duality; Knill–Laflamme leakage & Bény–Oreshkov trade-off ($c_a \ge c_0 > 0, \sum c_a = 1$); and dephasing complementary-channel witness ($0 < r \le 1, 0 < q < 1, q \neq 1/2, 0 < p < 1$). |
| **Theorem 3.3** | `QTEQECLimits.noncommuting_jlms_erasure_and_approx_eastin_knill` | CPTP Stinespring isometry, $D = E_{\mathrm{mod}} - S$, exact realization of `jlmsCoherenceDefect`/`jlmsModDefect`/`jlmsTotalDefect` by CPTP dephasing & depolarizing channels on `aqecCohState r`, `aqecDiagRef q`; global $2\times$ & $50/9\times$ dominance, phase-boundary crossover $p_c \in (0, 1)$ for $q(1-q) < 1/16$, and unbounded separation; exact Petz recovery of CPTP `aqecErasureKraus p_e` ($0 < p_e < 1$); and finite-$N$ $U(1)$-covariant Approximate Eastin–Knill ($\Omega(1/N^2)$ leakage bound under environment reconstructibility $\operatorname{Re}\mathrm{Tr}(E_{\mathrm{env}}\mathcal{N}^c(\sigma)) = \operatorname{Re}\mathrm{Tr}(T_{\mathrm{phys}, j_0}\sigma)$ with $\|E_{\mathrm{env}}\|_F^2 \le M_{\mathrm{loc}}^2$). |
| **Theorem 4.1** | `QTEQECLimits.nonplanar_bpt_quadratic_walls` | Sharp quadratic non-planar BPT wall $k d^2 \le 320 r^4 L^2 + 4 E_{\mathrm{cross}} d^2$, single-qubit distance wall $1 \le k \implies d \le 4 r L + 2 E_{\mathrm{cross}}$, deep super-planar scaling ($k \le 8 E_{\mathrm{cross}}$, $k d \le 32 E_{\mathrm{cross}}^2$), and conditional asymptotic refutation of naive $M(r^4 L^2 + E_{\mathrm{cross}}^2)$ by `IsLDPC` good qLDPC codes. |
| **Theorem 4.2** | `QTEQECLimits.nonplanar_3d_expander_and_coupler_phase_transition` | 2D planar/linear non-planar BPT limits; interaction-graph CSS vertex-separator decoupling (`SupportsCSSChecks` $\implies$ `IsVertexSeparator` + check decoupling), edge-cut capacity $k \le |\partial_E A_0|$, and Cheeger edge-expansion bound $h c |V| \le |\partial_E A_0|$; 3D non-planar BPT ($s^3 < d, s+r \le 2L$); $o(n)$ coupler impossibility phase transition; max-coupler-length trade-off; and coupler-efficiency ceiling ($d \le L$). |
| **Theorem 4.3** | `QTEQECLimits.circulant_lifted_product_ldpc_and_coupler_tightness` | Binary circulant BB, quasi-cyclic block-circulant, and lifted-HGP CSS codes with constant-weight `IsLDPC`; explicit super-planar infinite `SimplexHGP` CSS family ($r \ge 2, n \le 2\cdot 4^r, k = r^2, d \ge 2^{r-1}, r^2 n \le 8 k d^2$); bounded-weight super-planar HGP theorem; universal $E_{\mathrm{cross}} \le 2 w q L^2$ upper bound; and exact $\Theta(n)$ coupler-ceiling tightness. |

---

## Repository Structure

- `Challenge.lean` — Public definitions (80 `def`/`abbrev` constants + `CSSCode` structure, 100% reachable from the 6 compared theorems) and the 6 standalone theorem statements (6 deliberate theorem-body `sorry` placeholders; 0 `sorry` in definitions).
- `Solution.lean` — Public theorem proofs importing `Solution.Defs`, `Solution.Stage7Part1`, `Solution.Stage7Part2`, and `Solution.Stage8Part2` (0 `sorry`, `-DwarningAsError=true`, 0 disabled linters).
- `Solution/Defs.lean`, `Solution/Stage7Part1.lean`, `Solution/Stage7Part2.lean`, `Solution/Stage8Part1.lean`, `Solution/Stage8Part2.lean` — Modular proof submodules (each well within Palomar's 10,000-line per-file limit).
- `comparator.json` — Palomar Registry comparator configuration (`enable_nanoda: true`, 6 theorem names, 80 `def`/`abbrev` names, strictly excluding `structure` declarations, 0 unused definitions).
- `formalization.yaml` — Palomar v0.4 metadata and literature alignment.
- `scripts/verify_qec_limits_benchmarks.py` — Independent Python/NumPy/SciPy numerical verification script reproducing every concrete constant, random full-rank $2\times 2$ and $3\times 3$ rotated-Petz–Pinsker trials, exact CPTP depolarizing/dephasing JLMS defect identities, exact qubit erasure Petz recovery, explicit $N$-qubit $U(1)$-covariant codes, `SimplexHGP` super-planar scaling, and circulant BB CSS orthogonality.
- `paper/main.tex`, `paper/main.pdf`, `paper/quantum-tensor-qec-limits-palomar_arxiv.tar.gz`, `paper/anc/` — Companion arXiv manuscript and clean-room ancillary bundle.

---

## Honest Scope & Limitations

- All Lean theorems operate over finite-dimensional complex matrices (`Matrix n n ℂ` with `[Fintype n]`) and finite binary CSS codes (`CSSCode n mx mz` over `ZMod 2`). Infinite-dimensional von Neumann algebras, Tomita–Takesaki modular theory, and asymptotic fault-tolerant decoding thresholds are outside the scope of this formalization.
- `Solution.lean` compiles with `-DwarningAsError=true` and zero disabled linters; in `Solution/Stage7Part1..2.lean` and `Solution/Stage8Part1..2.lean`, six stylistic warning linters (`unusedVariables`, `deprecated`, `unusedSimpArgs`, `unusedTactic`, `unnecessarySeqFocus`, `unreachableTactic`) are disabled locally. All files compile with `-DwarningAsError=true`, zero `sorry`, and only standard axioms `[propext, Quot.sound, Classical.choice]`.
- **Literature vs. Program-Specific Partition:** Classical and prior-literature foundations formalized here include quantum Pinsker–Klein rigidity, state-dependent rotated-Petz recovery via Hadamard three-lines (Wilde 2015, `arXiv:1505.04661`; distinct from JRSWW 2018's $\rho$-independent universal integral recovery map), Bény–Oreshkov trade-offs (2010), non-commuting JLMS relative-entropy decomposition (JLMS 2016), Approximate Eastin–Knill (Faist et al. 2020), non-planar BPT wiring walls and graph-expansion bounds (Bravyi–Poulin–Terhal 2010; Baspin–Krishna 2022), and HGP / lifted-product / Bivariate-Bicycle CSS codes (Tillich–Zémor 2014; Panteleev–Kalachev 2021, 2022; Bravyi et al. 2024). Program-specific formal contributions include the elementary zero-Bochner-integral scalar Hadamard three-lines proof in Frobenius norm, the explicit $t^* = -\pi/(4\log 3)$ witness, the non-commuting JLMS phase-boundary crossover and unbounded separation, explicit-constant non-planar BPT walls ($320 r^4 L^2 + 4 E_{\mathrm{cross}} d^2$, $4 r L + 2 E_{\mathrm{cross}}$), formal conditional refutation of naive $M(r^4 L^2 + E_{\mathrm{cross}}^2)$ by `IsLDPC` good qLDPC codes, the explicit super-planar `SimplexHGP` infinite family witness, and exact $\Theta(n)$ coupler tightness.
- Wider literature priority beyond the explicitly cited references is unknown and not claimed. This repository is self-assessed by the author with automated local checks; no independent human peer refereeing has occurred.

---

## Independent Numerical Verification

```bash
python3 scripts/verify_qec_limits_benchmarks.py
```
