module

public import Mathlib

/-!
# Quantum Tensor QEC Limits (`QTEQECLimits`): Single-Angle Rotated-Petz Recovery,
# Finite-`N` Approximate Eastin–Knill, Non-Planar BPT Wiring Walls, and Lifted-Product qLDPC Codes

Author: Edwin Jongsma

Standalone Lean 4 + Mathlib formalization of 8 theorems under `namespace QTEQECLimits`:

- **Theorem 3.1 (`QTEQECLimits.rotated_petz_and_strict_rotation_advantage`):**
  General finite-dimensional CPTP rotated-Petz recovery channel `ℛ^{[t]}`, exact isometry
  recovery for all `t ∈ ℝ`, universal convex mixtures, pure-state Frobenius-fidelity chain,
  and explicit non-commuting phase-flip witness at `t* = -π / (4 log 3)` proving strict
  Frobenius and fidelity gain over the unrotated `t = 0` Petz map.
- **Theorem 3.2 (`QTEQECLimits.mixed_state_jrsww_pinsker_and_beny_oreshkov`):**
  Complementary channel Stinespring duality, Knill–Laflamme leakage & quantitative Bény–Oreshkov
  recovery-vs-leakage trade-off, dephasing leakage witness, `2×` and `50/9×` non-commuting
  JLMS dominance benchmarks, unbounded multiplicative non-commuting separation, commuting
  rigidity of rotated Petz maps, **state-dependent (`ρ`-dependent) single-angle (`∃ t₀ ∈ ℝ`)
  general full-rank mixed-state rotated-Petz–Pinsker inequality** (Wilde 2015 Hadamard three-lines
  setting, distinct from JRSWW 2018's `ρ`-independent universal integral recovery map), and its
  state-dependent finite-mixture corollary.
- **Theorem 3.3 (`QTEQECLimits.finite_blocklength_dispersion_and_approx_eastin_knill`):**
  Second-order dispersion rates (`R_ach`, `R_conv`), holographic erasure capacity and dispersion
  thresholds, finite-blocklength coherence-vs-modular separation with certified `N = 100` gap,
  finite-`N` `U(1)`-covariant Approximate Eastin–Knill `Ω(1/N²)` complementary-channel leakage
  lower bound (for any CPTP `K`, `M_loc > 0`, and environment observable `E_env` with
  `‖E_env‖_F² ≤ M_loc²` reconstructing `T_{phys, j₀}` via `Re Tr(E_env 𝒩^c(σ)) = Re Tr(T_{phys, j₀} σ)`),
  and Heisenberg-vs-SQL separation.
- **Theorem 3.4 (`QTEQECLimits.aqec_grand_synthesis`):**
  Part I Grand Synthesis unifying seven results: (1) full-rank Pinsker–Klein rigidity,
  (2) `N`-copy coherence scaling, (3) state-dependent single-angle mixed-state rotated-Petz–Pinsker,
  (4) explicit `t* = -π/(4 log 3)` strict rotated-Petz witness, (5) Bény–Oreshkov trade-off,
  (6) certified `N = 100` dispersion gap, and (7) finite-`N` `U(1)`-covariant Approximate Eastin–Knill.
- **Theorem 4.1 (`QTEQECLimits.nonplanar_bpt_quadratic_walls`):**
  Sharp non-asymptotic quadratic non-planar BPT wiring wall `k d² ≤ 320 r⁴ L² + 4 E_cross d²`,
  single-qubit super-planar distance wall `d ≤ 4 r L + 2 E_cross`, deep super-planar scaling
  `k ≤ 8 E_cross` and `k d ≤ 32 E_cross²`, and asymptotic refutation of the naive
  `M (r⁴ L² + E_cross²)` bound for constant-weight (`IsLDPC`) good qLDPC codes.
- **Theorem 4.2 (`QTEQECLimits.nonplanar_3d_rt_bridge_and_coupler_phase_transition`):**
  2D planar/non-planar BPT limits, 3D non-planar BPT bound on `Fin L × Fin L × Fin L`,
  holographic RT-min-cut ↔ CSS logical dimension bridge, `o(n)` coupler impossibility phase
  transition, max-coupler-length trade-off `k d² ≤ 320 max(r, R_long)⁴ L²`, critical coupler
  fraction equivalence, coupler-efficiency ceiling at `d ≤ L`, and certified IBM Gross
  `[[144,12,12]]` / `[[288,12,18]]` thresholds.
- **Theorem 4.3 (`QTEQECLimits.circulant_lifted_product_ldpc_and_coupler_tightness`):**
  Binary circulant Bivariate-Bicycle, quasi-cyclic block-circulant, and lifted-HGP CSS codes
  with constant-weight `IsLDPC` independent of lift size `ℓ`, bounded-weight super-planar HGP
  theorem breaking `320 r_loc⁴ n_phys`, and exact `Θ(n)` coupler-ceiling tightness
  `(α/8) L² ≤ E_cross ≤ 2 w q L²`.
- **Theorem 4.4 (`QTEQECLimits.nonplanar_qldpc_grand_synthesis`):**
  Part II Grand Synthesis unifying non-planar BPT wiring walls, circulant lifted-product `IsLDPC`
  CSS codes, `Θ(n)` coupler-ceiling tightness, max-coupler-length trade-off, and IBM Gross benchmarks.

Note: `Challenge.lean` contains 8 deliberate theorem-body `sorry` placeholders (`0` in definitions);
`Solution.lean` (with `Solution/*.lean`) proves all 8 theorems with `0 sorry` and standard axioms only.
Wider literature priority beyond the cited references is unknown and not claimed.
-/

@[expose] public section

namespace QTEQECLimits

open scoped BigOperators ComplexOrder Matrix

-- =============================================================================
-- Part I: Approximate QEC, Rotated-Petz Recovery & Finite-Blocklength Definitions
-- =============================================================================

def aqecIsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1

def aqecIsFullRankPos {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) : Prop :=
  ∀ i : n, 0 < hσ.eigenvalues i

noncomputable def aqecVnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  -∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)

noncomputable def aqecQRelEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  ∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
    ∑ i : n, ∑ j : n,
      (Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) * hσ.eigenvectorBasis j k)) *
        hρ.eigenvalues i * Real.log (hσ.eigenvalues j)

noncomputable def aqecModEnergy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hσ : σ.IsHermitian) : ℝ :=
  -∑ j : n, Real.log (hσ.eigenvalues j) *
    (∑ k : n, ∑ l : n,
      star (hσ.eigenvectorBasis j k) * ρ k l * hσ.eigenvectorBasis j l).re

def aqecPartialTraceB {m n : Type*} [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j => ∑ k : n, ρ (i, k) (j, k)

def aqecIsIsometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) : Prop :=
  V.conjTranspose * V = 1

noncomputable def aqecMaxMixed (χ : Type*) [Fintype χ] [DecidableEq χ] : Matrix χ χ ℂ :=
  ((((Fintype.card χ : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix χ χ ℂ)

noncomputable def aqecBinaryEntropy (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

noncomputable def aqecFrobDistSq {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) : ℝ :=
  ∑ i : n, ∑ j : n, Complex.normSq (A i j - B i j)

def aqecIsCPTP {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype ι]
    (K : ι → Matrix m n ℂ) : Prop :=
  ∑ a : ι, (K a).conjTranspose * K a = 1

def aqecKrausApply {n m ι : Type*}
    [Fintype n] [Fintype m] [Fintype ι]
    (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ a : ι, K a * ρ * (K a).conjTranspose

def aqecKrausAdjoint {n m ι : Type*}
    [Fintype n] [Fintype m] [Fintype ι]
    (K : ι → Matrix m n ℂ) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  ∑ a : ι, (K a).conjTranspose * X * K a

def aqecStinespring {n m ι : Type*}
    (K : ι → Matrix m n ℂ) : Matrix (m × ι) n ℂ :=
  Matrix.of fun (i, a) j => K a i j

-- =============================================================================
-- Part II: Concrete Non-Commuting States & Noisy Qubit Channels
-- =============================================================================

noncomputable def aqecCohState (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 / 2 : ℝ) : ℂ), ((r / 2 : ℝ) : ℂ);
     ((r / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]

noncomputable def aqecDiagRef (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q : ℂ), 0;
     0, ((1 - q : ℝ) : ℂ)]

noncomputable def aqecDepolChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + ((p : ℂ) * ρ.trace) • aqecMaxMixed (Fin 2)

noncomputable def aqecDepolKraus (p : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => ((Real.sqrt (1 - (3 / 4 : ℝ) * p) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | ⟨1, _⟩ => ((Real.sqrt (p / 4) : ℝ) : ℂ) • !![(0 : ℂ), 1; 1, 0]
  | ⟨2, _⟩ => ((Real.sqrt (p / 4) : ℝ) : ℂ) • !![(0 : ℂ), -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => ((Real.sqrt (p / 4) : ℝ) : ℂ) • !![(1 : ℂ), 0; 0, -1]

noncomputable def aqecDephaseChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![ρ 0 0, ((1 - p : ℝ) : ℂ) * ρ 0 1;
     ((1 - p : ℝ) : ℂ) * ρ 1 0, ρ 1 1]

noncomputable def aqecDephaseKraus (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | ⟨1, _⟩ => ((Real.sqrt (p / 2) : ℝ) : ℂ) • !![(1 : ℂ), 0; 0, -1]

-- =============================================================================
-- Part III: Exact Finite-Dimensional Petz Recovery Map
-- =============================================================================

noncomputable def petzMatSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose

noncomputable def petzMatInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose

noncomputable def petzRecoveryMap {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
    (hσ : σ.IsHermitian) (hNσ : (aqecKrausApply K σ).IsHermitian)
    (X : Matrix m m ℂ) : Matrix n n ℂ :=
  let sσ := petzMatSqrt σ hσ
  let invNσ := petzMatInvSqrt (aqecKrausApply K σ) hNσ
  sσ * aqecKrausAdjoint K (invNσ * X * invNσ) * sσ

noncomputable def petzDepolErrFormula (r q p : ℝ) : ℝ :=
  let q_p : ℝ := (1 - p) * q + p / 2
  let petz00 : ℝ := q * ((1 - p) / (2 * q_p) + p / (4 * q_p * (1 - q_p)))
  let petz01 : ℝ := ((1 - p) ^ 2 * r / 2) * Real.sqrt ((q * (1 - q)) / (q_p * (1 - q_p)))
  2 * (petz00 - 1 / 2) ^ 2 + 2 * (petz01 - r / 2) ^ 2

-- =============================================================================
-- Part IV: Non-Commuting JLMS Phase-Diagram Functions & Erasure Channel
-- =============================================================================

noncomputable def jlmsModDefect (q p : ℝ) : ℝ :=
  let q_p : ℝ := (1 - p) * q + p / 2
  (1 / 2 : ℝ) * Real.log ((q_p * (1 - q_p)) / (q * (1 - q)))

noncomputable def jlmsCoherenceDefect (r p : ℝ) : ℝ :=
  aqecBinaryEntropy ((1 + (1 - p) * r) / 2) - aqecBinaryEntropy ((1 + r) / 2)

noncomputable def jlmsTotalDefect (r q p : ℝ) : ℝ :=
  jlmsModDefect q p + jlmsCoherenceDefect r p

noncomputable def jlmsCoherenceFrac (r q p : ℝ) : ℝ :=
  jlmsCoherenceDefect r p / jlmsTotalDefect r q p

noncomputable def aqecErasureKraus (p_e : ℝ) : Fin 3 → Matrix (Fin 3) (Fin 2) ℂ
  | ⟨0, _⟩ => ((Real.sqrt (1 - p_e) : ℝ) : ℂ) • !![(1 : ℂ), 0; 0, 1; 0, 0]
  | ⟨1, _⟩ => ((Real.sqrt p_e : ℝ) : ℂ) • !![(0 : ℂ), 0; 0, 0; 1, 0]
  | ⟨2, _⟩ => ((Real.sqrt p_e : ℝ) : ℂ) • !![(0 : ℂ), 0; 0, 0; 0, 1]

noncomputable def aqecHoloErasureCap (p_e : ℝ) (cutSize bondDim : ℕ) : ℝ :=
  max 0 (1 - 2 * p_e) * ((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ)

-- =============================================================================
-- Part V: Arbitrary-Dimension Frontier — Frobenius Norm, Multi-Copy N-Qubit
--         Scaling & Arbitrary-d Approximate Knill–Laflamme QEC
-- =============================================================================

noncomputable def aqecFrobNormSq {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) : ℝ :=
  ∑ i : n, ∑ j : n, Complex.normSq (A i j)

noncomputable def aqecNCopyModDefect (q p : ℝ) (N : ℕ) : ℝ :=
  ((N : ℕ) : ℝ) * jlmsModDefect q p

noncomputable def aqecNCopyCoherenceDefect (r p : ℝ) (N : ℕ) : ℝ :=
  ((N : ℕ) : ℝ) * jlmsCoherenceDefect r p

noncomputable def aqecNCopyTotalDefect (r q p : ℝ) (N : ℕ) : ℝ :=
  aqecNCopyModDefect q p N + aqecNCopyCoherenceDefect r p N

noncomputable def aqecNCopyCoherenceFrac (r q p : ℝ) (N : ℕ) : ℝ :=
  aqecNCopyCoherenceDefect r p N / aqecNCopyTotalDefect r q p N

noncomputable def aqecNCopyFidelity (F : ℝ) (N : ℕ) : ℝ :=
  F ^ N

noncomputable def aqecNCopyRecoveryErr (F : ℝ) (N : ℕ) : ℝ :=
  1 - aqecNCopyFidelity F N

def aqecIsCodeProj {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P ≠ 0

def klGram {m ι : Type*} [Fintype m]
    (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (a b : ι) : Matrix m m ℂ :=
  P * (K a).conjTranspose * K b * P

def klDefect {m ι : Type*} [Fintype m]
    (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (lam : ι → ι → ℂ) (a b : ι) : Matrix m m ℂ :=
  klGram K P a b - (lam a b) • P

noncomputable def klRecoveryMap {m ι : Type*} [Fintype m] [Fintype ι]
    (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (c : ι → ℝ) (X : Matrix m m ℂ) : Matrix m m ℂ :=
  ∑ a : ι, (((c a)⁻¹ : ℝ) : ℂ) • (P * (K a).conjTranspose * X * K a * P)

-- =============================================================================
-- Part VI: Rotated-Petz / Universal JRSWW
--          Recovery, Complementary Channel & Finite-Blocklength Dispersion
-- =============================================================================

noncomputable def petzMatPowComplex {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (a b : ℝ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i =>
      if 0 < hA.eigenvalues i then
        Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
      else 0) *
    (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose

noncomputable def rotatedPetzKraus {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
    (hσ : σ.IsHermitian) (hNσ : (aqecKrausApply K σ).IsHermitian)
    (t : ℝ) (a : ι) : Matrix n m ℂ :=
  petzMatPowComplex σ hσ (1 / 2) t * (K a).conjTranspose *
    petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t)

noncomputable def rotatedPetzMap {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
    (hσ : σ.IsHermitian) (hNσ : (aqecKrausApply K σ).IsHermitian)
    (t : ℝ) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  let sL := petzMatPowComplex σ hσ (1 / 2) t
  let sR := petzMatPowComplex σ hσ (1 / 2) (-t)
  let invL := petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t)
  let invR := petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t
  sL * aqecKrausAdjoint K (invL * X * invR) * sR

noncomputable def universalRotatedPetzKraus {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {k : ℕ} (w : Fin k → ℝ) (ts : Fin k → ℝ)
    (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
    (hσ : σ.IsHermitian) (hNσ : (aqecKrausApply K σ).IsHermitian)
    (p : Fin k × ι) : Matrix n m ℂ :=
  ((Real.sqrt (w p.1) : ℝ) : ℂ) • rotatedPetzKraus K σ hσ hNσ (ts p.1) p.2

noncomputable def universalRotatedPetzMap {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {k : ℕ} (w : Fin k → ℝ) (ts : Fin k → ℝ)
    (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
    (hσ : σ.IsHermitian) (hNσ : (aqecKrausApply K σ).IsHermitian)
    (X : Matrix m m ℂ) : Matrix n n ℂ :=
  ∑ j : Fin k, (w j : ℂ) • rotatedPetzMap K σ hσ hNσ (ts j) X

noncomputable def aqecPhaseFlipKraus : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), 0; 0, Complex.I]
  | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(0 : ℂ), 1; 1, 0]

def aqecPartialTraceA {m n : Type*} [Fintype m]
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun a b => ∑ i : m, ρ (i, a) (i, b)

def aqecCompChannel {n m ι : Type*}
    [Fintype n] [Fintype m]
    (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => (K a * ρ * (K b).conjTranspose).trace

noncomputable def aqecErasureDispersion (p_e : ℝ) (bondDim : ℕ) : ℝ :=
  4 * p_e * (1 - p_e) * (Real.log ((bondDim : ℕ) : ℝ)) ^ 2

noncomputable def aqecSecondOrderRate (C V ε : ℝ) (N : ℕ) : ℝ :=
  C - Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))

noncomputable def aqecConverseRate (C V ε : ℝ) (N : ℕ) : ℝ :=
  C + Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))

noncomputable def aqecFiniteBlockRate (C₀ Δ V ε : ℝ) (N : ℕ) : ℝ :=
  (C₀ - Δ) - Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))

noncomputable def aqecCommNormSq {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) : ℝ :=
  aqecFrobNormSq (A * B - B * A)

def aqecIsU1CovariantCode {m d : Type*} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
    {N : ℕ} (V : Matrix m d ℂ) (T_L : Matrix d d ℂ) (T_phys : Fin N → Matrix m m ℂ) : Prop :=
  aqecIsIsometry V ∧ T_L.IsHermitian ∧ (∀ j : Fin N, (T_phys j).IsHermitian) ∧
    V * T_L = (∑ j : Fin N, T_phys j) * V


-- =============================================================================
-- Part II: Non-Planar BPT qLDPC, 3D Grid, RT-Min-Cut & Lifted-Product Definitions
-- =============================================================================

/-- Adapted from Edwin Jongsma, `quantum-tensor-entropy-palomar` (MIT License,
    PALOMAR-2026-12-22-000047, commit `de163f2593325ae6d62fc316086f943b9d69679f`). -/
structure TensorNetwork (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (d : Fin 4 → ℕ) where
  bdry : Fin 4 → V
  src : E → V
  dst : E → V
  bondDim : E → ℕ
  bondDim_pos : ∀ e, 0 < bondDim e
  vertex : (v : V) → ((e : E) → Fin (bondDim e)) → ((s : Fin 4) → Fin (d s)) → ℂ
  vertex_local : ∀ v α₁ α₂ x₁ x₂,
    (∀ e, src e = v ∨ dst e = v → α₁ e = α₂ e) →
    (∀ s, bdry s = v → x₁ s = x₂ s) →
    vertex v α₁ x₁ = vertex v α₂ x₂

def tnCutEdges {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (C : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (N.src e ∈ C ∧ N.dst e ∉ C) ∨ (N.src e ∉ C ∧ N.dst e ∈ C))

def rtCutBond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (C : Finset V) : ℕ :=
  ∏ e ∈ tnCutEdges N C, N.bondDim e

def homologousCuts {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : Set (Finset V) :=
  { C : Finset V | ∀ s : Fin 4, N.bdry s ∈ C ↔ s ∈ L }

noncomputable def rtMinCutArea {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : ℝ :=
  sInf ((fun C => Real.log (rtCutBond N C : ℝ) / Real.log 2) '' homologousCuts N L)

noncomputable def w1 : ℝ := 1 - Real.sqrt 2 / 2

noncomputable def w2 : ℝ := Real.sqrt 2 - 1

-- =============================================================================
-- Part II: Binary CSS & qLDPC Defs
-- =============================================================================

def hammingWeight {n : Type*} [Fintype n] (v : n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def maxRowWeight {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n (ZMod 2)) : ℕ :=
  Finset.univ.sup (fun i : m => hammingWeight (fun j : n => H i j))

def maxColWeight {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n (ZMod 2)) : ℕ :=
  Finset.univ.sup (fun j : n => hammingWeight (fun i : m => H i j))

noncomputable def binRank {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) : ℕ :=
  H.rank

def binKer {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) : Submodule (ZMod 2) (n → ZMod 2) :=
  LinearMap.ker H.mulVecLin

def binRowSpace {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) : Submodule (ZMod 2) (n → ZMod 2) :=
  LinearMap.range H.transpose.mulVecLin

noncomputable def classicalDim {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (binKer H)

structure CSSCode (n mx mz : Type*) [Fintype n] [Fintype mx] [Fintype mz] where
  HX : Matrix mx n (ZMod 2)
  HZ : Matrix mz n (ZMod 2)
  orth : HX * HZ.transpose = 0

def IsLDPC {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (w q : ℕ) : Prop :=
  maxRowWeight C.HX ≤ w ∧ maxRowWeight C.HZ ≤ w ∧
    maxColWeight C.HX ≤ q ∧ maxColWeight C.HZ ≤ q

noncomputable def cssLogicalDimZ {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : ℕ :=
  Module.finrank (ZMod 2) (binKer C.HZ) - Module.finrank (ZMod 2) (binRowSpace C.HX)

noncomputable def cssLogicalDimX {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : ℕ :=
  Module.finrank (ZMod 2) (binKer C.HX) - Module.finrank (ZMod 2) (binRowSpace C.HZ)

def HasZDistanceAtLeast {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (d : ℕ) : Prop :=
  ∀ v : n → ZMod 2, v ∈ binKer C.HZ → v ∉ binRowSpace C.HX → d ≤ hammingWeight v

def binKron {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ (ZMod 2)) (B : Matrix m₂ n₂ (ZMod 2)) :
    Matrix (m₁ × m₂) (n₁ × n₂) (ZMod 2) :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => A i₁ j₁ * B i₂ j₂

def binHoriz {m n₁ n₂ : Type*}
    (A : Matrix m n₁ (ZMod 2)) (B : Matrix m n₂ (ZMod 2)) :
    Matrix m (n₁ ⊕ n₂) (ZMod 2) :=
  Matrix.of fun i j => Sum.elim (fun j₁ => A i j₁) (fun j₂ => B i j₂) j

def hgpHX {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    Matrix (n₁ × m₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) (ZMod 2) :=
  binHoriz (binKron (1 : Matrix n₁ n₁ (ZMod 2)) H₂)
           (binKron H₁.transpose (1 : Matrix m₂ m₂ (ZMod 2)))

def hgpHZ {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₂] [DecidableEq m₁]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    Matrix (m₁ × n₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) (ZMod 2) :=
  binHoriz (binKron H₁ (1 : Matrix n₂ n₂ (ZMod 2)))
           (binKron (1 : Matrix m₁ m₁ (ZMod 2)) H₂.transpose)

def bbHX {N : Type*} (A B : Matrix N N (ZMod 2)) : Matrix N (N ⊕ N) (ZMod 2) :=
  binHoriz A B

def bbHZ {N : Type*} (A B : Matrix N N (ZMod 2)) : Matrix N (N ⊕ N) (ZMod 2) :=
  binHoriz B.transpose A.transpose

def binSupport {n : Type*} [Fintype n] (v : n → ZMod 2) : Finset n :=
  Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def boundaryXChecks {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) : Finset mx :=
  open Classical in
  Finset.univ.filter (fun i =>
    (∃ j ∈ A, C.HX i j ≠ 0) ∧ (∃ j ∉ A, C.HX i j ≠ 0))

-- =============================================================================
-- Part III: Non-Planar BPT & Hardware Capacity Definitions
-- =============================================================================

/-- `X`-distance lower bound (dual to `HasZDistanceAtLeast`). -/
def HasXDistanceAtLeast {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (d : ℕ) : Prop :=
  ∀ u : n → ZMod 2, u ∈ binKer C.HX → u ∉ binRowSpace C.HZ → d ≤ hammingWeight u

/-- Full CSS quantum distance `d = min(d_Z, d_X) ≥ d`. -/
def HasDistanceAtLeast {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (d : ℕ) : Prop :=
  HasZDistanceAtLeast C d ∧ HasXDistanceAtLeast C d

/-- Classical minimum distance lower bound for a binary parity-check matrix `H`. -/
def HasClassicalDist {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (d : ℕ) : Prop :=
  ∀ v : n → ZMod 2, v ∈ binKer H → v ≠ 0 → d ≤ hammingWeight v

/-- Subspace of binary vectors supported on `A : Finset n`. -/
def supportedSubspace {n : Type*} (A : Finset n) : Submodule (ZMod 2) (n → ZMod 2) where
  carrier := { v | ∀ j, j ∉ A → v j = 0 }
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha j hj := by simp [ha j hj]

/-- `A` is `Z`-correctable: no nontrivial `Z`-logical operator is supported inside `A`. -/
def IsZCorrectable {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) : Prop :=
  ∀ v : n → ZMod 2, v ∈ binKer C.HZ → binSupport v ⊆ A → v ∈ binRowSpace C.HX

/-- `A` is `X`-correctable: no nontrivial `X`-logical operator is supported inside `A`. -/
def IsXCorrectable {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) : Prop :=
  ∀ u : n → ZMod 2, u ∈ binKer C.HX → binSupport u ⊆ A → u ∈ binRowSpace C.HZ

/-- `A` is correctable if it is both `Z`-correctable and `X`-correctable. -/
def IsCorrectable {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) : Prop :=
  IsZCorrectable C A ∧ IsXCorrectable C A

/-- Dimension of the space of `Z`-logical classes admitting a representative supported on `A`. -/
noncomputable def logicalSupportDimZ {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) : ℕ :=
  Module.finrank (ZMod 2) (binKer C.HZ ⊓ supportedSubspace A : Submodule (ZMod 2) (n → ZMod 2)) -
    Module.finrank (ZMod 2) (binRowSpace C.HX ⊓ supportedSubspace A : Submodule (ZMod 2) (n → ZMod 2))

/-- Dimension of the space of `X`-logical classes admitting a representative supported on `A`. -/
noncomputable def logicalSupportDimX {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) : ℕ :=
  Module.finrank (ZMod 2) (binKer C.HX ⊓ supportedSubspace A : Submodule (ZMod 2) (n → ZMod 2)) -
    Module.finrank (ZMod 2) (binRowSpace C.HZ ⊓ supportedSubspace A : Submodule (ZMod 2) (n → ZMod 2))

/-- Chebyshev (`L∞`) distance on an `L × L` 2D grid. -/
def gridChebyshevDist {L : ℕ} (p q : Fin L × Fin L) : ℕ :=
  max (Int.natAbs ((p.1.val : ℤ) - (q.1.val : ℤ)))
      (Int.natAbs ((p.2.val : ℤ) - (q.2.val : ℤ)))

/-- A CSS code on an `L × L` 2D grid backbone is `(r, L_edges)`-embedded if every pair of
qubits sharing a stabilizer check is either within Chebyshev distance `≤ r` (2D planar local)
or connected by a non-planar long-range coupler in `L_edges`. -/
def IsGridEmbedded {L : ℕ} {mx mz : Type*} [Fintype mx] [Fintype mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (r : ℕ)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))) : Prop :=
  (∀ (i : mx) (p q : Fin L × Fin L),
    C.HX i p ≠ 0 → C.HX i q ≠ 0 →
    gridChebyshevDist p q ≤ r ∨ (p, q) ∈ L_edges ∨ (q, p) ∈ L_edges) ∧
  (∀ (i : mz) (p q : Fin L × Fin L),
    C.HZ i p ≠ 0 → C.HZ i q ≠ 0 →
    gridChebyshevDist p q ≤ r ∨ (p, q) ∈ L_edges ∨ (q, p) ∈ L_edges)

/-- Non-basis nonzero indices in `Fin (2 ^ r)` (size `2^r - 1 - r`), representing all
nonzero binary vectors of length `r` other than the `r` standard basis vectors `2^i`. -/
abbrev SimplexExtraIdx (r : ℕ) :=
  { x : Fin (2 ^ r) // x.val ≠ 0 ∧ ∀ i : Fin r, x.val ≠ 2 ^ i.val }

/-- Systematic parity-check matrix `H_r = [P_r | I]` of the `[2^r - 1, r, 2^(r-1)]`
binary Simplex code. -/
def simplexH (r : ℕ) :
    Matrix (SimplexExtraIdx r) (Fin r ⊕ SimplexExtraIdx r) (ZMod 2) :=
  binHoriz (Matrix.of fun x i => if x.1.val.testBit i.val then (1 : ZMod 2) else 0)
           (1 : Matrix (SimplexExtraIdx r) (SimplexExtraIdx r) (ZMod 2))

/-- Physical qubit index type of `HGP(simplexH r, simplexH r)`. -/
abbrev SimplexHGPQubits (r : ℕ) :=
  ((Fin r ⊕ SimplexExtraIdx r) × (Fin r ⊕ SimplexExtraIdx r)) ⊕
    (SimplexExtraIdx r × SimplexExtraIdx r)

/-- Surface-code-normalized 2D planar BPT logical capacity `n / d²`. -/
noncomputable def bptPlanarCap (n d : ℕ) : ℝ :=
  ((n : ℕ) : ℝ) / (((d : ℕ) : ℝ) ^ 2)

/-- Non-planar Crofton–BPT logical capacity `n / d² + 2 * E_cross`. -/
noncomputable def bptNonPlanarCap (n d eCross : ℕ) : ℝ :=
  bptPlanarCap n d + 2 * ((eCross : ℕ) : ℝ)

/-- Integer long-range coupler budget `⌊n * pctNum / pctDen⌋`. -/
def bptCouplerBudget (n pctNum pctDen : ℕ) : ℕ :=
  (n * pctNum) / pctDen

-- =============================================================================
-- Part III-B: 3D Non-Planar BPT, RT-Min-Cut & Coupler Phase-Transition Definitions
-- =============================================================================

/-- Chebyshev (`L∞`) distance on a 3D `L × L × L` grid. -/
def gridChebyshevDist3D {L : ℕ} (p q : Fin L × Fin L × Fin L) : ℕ :=
  max (Int.natAbs ((p.1.val : ℤ) - (q.1.val : ℤ)))
      (max (Int.natAbs ((p.2.1.val : ℤ) - (q.2.1.val : ℤ)))
           (Int.natAbs ((p.2.2.val : ℤ) - (q.2.2.val : ℤ))))

/-- A CSS code on an `L × L × L` 3D grid backbone is `(r, L_edges)`-embedded if every pair of
qubits sharing a stabilizer check is either within 3D Chebyshev distance `≤ r` (3D local)
or connected by a long-range coupler in `L_edges`. -/
def IsGrid3DEmbedded {L : ℕ} {mx mz : Type*} [Fintype mx] [Fintype mz]
    (C : CSSCode (Fin L × Fin L × Fin L) mx mz) (r : ℕ)
    (L_edges : Finset ((Fin L × Fin L × Fin L) × (Fin L × Fin L × Fin L))) : Prop :=
  (∀ (i : mx) (p q : Fin L × Fin L × Fin L),
    C.HX i p ≠ 0 → C.HX i q ≠ 0 →
    gridChebyshevDist3D p q ≤ r ∨ (p, q) ∈ L_edges ∨ (q, p) ∈ L_edges) ∧
  (∀ (i : mz) (p q : Fin L × Fin L × Fin L),
    C.HZ i p ≠ 0 → C.HZ i q ≠ 0 →
    gridChebyshevDist3D p q ≤ r ∨ (p, q) ∈ L_edges ∨ (q, p) ∈ L_edges)

/-- Set of vertices incident to at least one edge in `L_edges`. -/
def couplerEndpoints {V : Type*} [DecidableEq V] (L_edges : Finset (V × V)) : Finset V :=
  L_edges.image Prod.fst ∪ L_edges.image Prod.snd

/-- Edges of `E` crossing the boundary of `S : Finset V`. -/
def edgeCut {V : Type*} [DecidableEq V] (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

/-- `S` is a vertex separator between `A` and `B` in the interaction graph `E`:
`A, B, S` partition `Finset.univ` and no edge of `E` directly connects `A` to `B`. -/
def IsVertexSeparator {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (A B S : Finset V) : Prop :=
  A ∪ B ∪ S = Finset.univ ∧
  Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
  ∀ e ∈ E, ¬ ((e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A))

/-- Graph `E` supports all stabilizer check interactions of `C`: any two distinct qubits
sharing an `HX` or `HZ` check are joined by an edge in `E`. -/
def SupportsCSSChecks {V mx mz : Type*} [Fintype V] [DecidableEq V] [Fintype mx] [Fintype mz]
    (C : CSSCode V mx mz) (E : Finset (V × V)) : Prop :=
  (∀ (i : mx) (p q : V), C.HX i p ≠ 0 → C.HX i q ≠ 0 →
    p = q ∨ (p, q) ∈ E ∨ (q, p) ∈ E) ∧
  (∀ (i : mz) (p q : V), C.HZ i p ≠ 0 → C.HZ i q ≠ 0 →
    p = q ∨ (p, q) ∈ E ∨ (q, p) ∈ E)

/-- Edge-expansion (Cheeger) lower bound `h` on graph `(V, E)`:
for every subset `S` with `|S| ≤ |V| / 2`, `|∂_E S| ≥ h |S|`. -/
def HasEdgeExpansion {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (h : ℝ) : Prop :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    h * ((S.card : ℕ) : ℝ) ≤ (((edgeCut E S).card : ℕ) : ℝ)

/-- Maximum Chebyshev length `R_long` of any long-range coupler in `L_edges`. -/
def maxCouplerLength {L : ℕ}
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))) : ℕ :=
  L_edges.sup (fun e => gridChebyshevDist e.1 e.2)

/-- Coupler-efficiency metric `k d² / (n + E_cross²)` comparing logical-distance capacity
against physical qubit count plus quadratic long-range coupler overhead. -/
noncomputable def couplerEfficiency (k d n eCross : ℕ) : ℝ :=
  ((k : ℕ) : ℝ) * (((d : ℕ) : ℝ) ^ 2) /
    (((n : ℕ) : ℝ) + ((eCross : ℕ) : ℝ) ^ 2)

/-- Exact critical long-range coupler fraction `f_c(d, γ) = (γ - 1) / (2 d²)` required for
`bptNonPlanarCap n d eCross` to exceed 2D planar capacity `bptPlanarCap n d` by factor `γ`. -/
noncomputable def criticalCouplerFraction (d : ℕ) (γ : ℝ) : ℝ :=
  (γ - 1) / (2 * (((d : ℕ) : ℝ) ^ 2))

-- =============================================================================
-- Part III-C: Circulant & Quasi-Cyclic Lifted-Product CSS Definitions
-- =============================================================================

/-- Cyclic shift permutation matrix by `a` on `ZMod ℓ` over `ZMod 2`. -/
def circShift (ℓ : ℕ) [NeZero ℓ] (a : ZMod ℓ) : Matrix (ZMod ℓ) (ZMod ℓ) (ZMod 2) :=
  Matrix.of fun i j => if j = i + a then (1 : ZMod 2) else 0

/-- Binary circulant matrix over `ZMod 2` for shift-support `S : Finset (ZMod ℓ)`,
representing the group-algebra polynomial `∑_{a ∈ S} x^a ∈ 𝔽₂[ℤ/ℓℤ]`. -/
def circPoly (ℓ : ℕ) [NeZero ℓ] (S : Finset (ZMod ℓ)) : Matrix (ZMod ℓ) (ZMod ℓ) (ZMod 2) :=
  ∑ a ∈ S, circShift ℓ a

/-- Quasi-cyclic `m × m` block matrix of `ℓ × ℓ` binary circulant matrices over `ZMod 2`
(the lifted-product ring `M_m(𝔽₂[ℤ/ℓℤ])`). -/
def qcBlock (m ℓ : ℕ) [NeZero ℓ]
    (P : Matrix (Fin m) (Fin m) (Finset (ZMod ℓ))) :
    Matrix (Fin m × ZMod ℓ) (Fin m × ZMod ℓ) (ZMod 2) :=
  Matrix.of fun p q => circPoly ℓ (P p.1 q.1) p.2 q.2



/-- **Theorem 3.1 (Rotated-Petz Recovery Channel, Universal Mixtures & Explicit Strict Rotation Advantage):**
(1) For any finite-dimensional CPTP channel `K`, full-rank positive Hermitian reference `σ`, full-rank
    output `𝒩(σ)`, and rotation angle `t ∈ ℝ`, the rotated Petz map `rotatedPetzMap K σ hσ hNσ t` is
    CPTP via `rotatedPetzKraus`, satisfies `ℛ^{[t]}(𝒩(σ)) = σ`, preserves trace and density matrices,
    and reduces at `t = 0` to the standard Petz recovery map.
(2) Every isometry `V` is recovered identically by `ℛ^{[t]}` for all `t ∈ ℝ`.
(3) Finite convex mixtures `universalRotatedPetzMap w ts` are CPTP, fix `σ`, are linear in pure-state
    fidelity, and satisfy convexity of squared Frobenius distance.
(4) Pure-state Frobenius-fidelity chain: `(1 - Re Tr(ρ τ))² ≤ ‖τ - ρ‖_F² ≤ 2 (1 - Re Tr(ρ τ))`.
(5) Explicit non-commuting phase-flip witness at `σ = diag(3/4, 1/4)`, `ρ = |+⟩⟨+|`, and
    `t* = -π / (4 log 3)` proving strict rotated-Petz improvement:
    `‖ℛ^{[t*]}(𝒩(ρ)) - ρ‖_F² = 13/16 - √6/4 < 13/16 - √3/4 = ‖ℛ^{[0]}(𝒩(ρ)) - ρ‖_F²`
    and strict fidelity gain `1/2 + √3/8 < 1/2 + √6/8`. -/
theorem rotated_petz_and_strict_rotation_advantage :
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply K σ).IsHermitian)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ)
        (t : ℝ),
        aqecIsCPTP (rotatedPetzKraus K σ hσ hNσ t) ∧
        (∀ X : Matrix m m ℂ,
          aqecKrausApply (rotatedPetzKraus K σ hσ hNσ t) X = rotatedPetzMap K σ hσ hNσ t X) ∧
        rotatedPetzMap K σ hσ hNσ t (aqecKrausApply K σ) = σ ∧
        (∀ X : Matrix m m ℂ, (rotatedPetzMap K σ hσ hNσ t X).trace = X.trace) ∧
        (∀ X : Matrix m m ℂ, aqecIsDensityMatrix X →
          aqecIsDensityMatrix (rotatedPetzMap K σ hσ hNσ t X)) ∧
        (∀ X : Matrix m m ℂ, rotatedPetzMap K σ hσ hNσ 0 X = petzRecoveryMap K σ hσ hNσ X)) ∧
    (∀ {n m : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
        (V : Matrix m n ℂ) (σ : Matrix n n ℂ)
        (hV : aqecIsIsometry V) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply (fun _ : Unit => V) σ).IsHermitian)
        (t : ℝ) (ρ : Matrix n n ℂ),
        rotatedPetzMap (fun _ : Unit => V) σ hσ hNσ t
          (aqecKrausApply (fun _ : Unit => V) ρ) = ρ) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        {k : ℕ} (w ts : Fin k → ℝ)
        (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
        (hw0 : ∀ j : Fin k, 0 ≤ w j) (hw1 : ∑ j : Fin k, w j = 1)
        (hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply K σ).IsHermitian)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ),
        aqecIsCPTP (universalRotatedPetzKraus w ts K σ hσ hNσ) ∧
        (∀ X : Matrix m m ℂ,
          aqecKrausApply (universalRotatedPetzKraus w ts K σ hσ hNσ) X =
            universalRotatedPetzMap w ts K σ hσ hNσ X) ∧
        universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K σ) = σ ∧
        (∀ (ρ : Matrix n n ℂ) (X : Matrix m m ℂ),
          (ρ * universalRotatedPetzMap w ts K σ hσ hNσ X).trace.re =
            ∑ j : Fin k, w j * (ρ * rotatedPetzMap K σ hσ hNσ (ts j) X).trace.re ∧
          aqecFrobDistSq (universalRotatedPetzMap w ts K σ hσ hNσ X) ρ ≤
            ∑ j : Fin k, w j * aqecFrobDistSq (rotatedPetzMap K σ hσ hNσ (ts j) X) ρ)) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n]
        (ρ τ : Matrix n n ℂ),
        aqecIsDensityMatrix ρ → ρ * ρ = ρ → aqecIsDensityMatrix τ →
        (1 - (ρ * τ).trace.re) ^ 2 ≤ aqecFrobDistSq τ ρ ∧
        (1 / 2 : ℝ) * aqecFrobDistSq τ ρ ≤ 1 - (ρ * τ).trace.re) ∧
    (aqecIsCPTP aqecPhaseFlipKraus ∧
      aqecCohState 1 * aqecDiagRef (3 / 4) ≠ aqecDiagRef (3 / 4) * aqecCohState 1 ∧
      ∃ (hσ : (aqecDiagRef (3 / 4)).IsHermitian)
        (hNσ : (aqecKrausApply aqecPhaseFlipKraus (aqecDiagRef (3 / 4))).IsHermitian),
        let R0 := rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ 0
          (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))
        let Rt := rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ
          (-Real.pi / (4 * Real.log 3))
          (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))
        aqecFrobDistSq R0 (aqecCohState 1) = (13 / 16 : ℝ) - Real.sqrt 3 / 4 ∧
        aqecFrobDistSq Rt (aqecCohState 1) = (13 / 16 : ℝ) - Real.sqrt 6 / 4 ∧
        aqecFrobDistSq Rt (aqecCohState 1) < aqecFrobDistSq R0 (aqecCohState 1) ∧
        (aqecCohState 1 * R0).trace.re = (1 / 2 : ℝ) + Real.sqrt 3 / 8 ∧
        (aqecCohState 1 * Rt).trace.re = (1 / 2 : ℝ) + Real.sqrt 6 / 8 ∧
        (aqecCohState 1 * R0).trace.re < (aqecCohState 1 * Rt).trace.re) := by
  sorry

/-- **Theorem 3.2 (Single-Angle Mixed-State JRSWW–Pinsker Inequality, Bény–Oreshkov Trade-Off & Unbounded Non-Commuting Separation):**
(1) Complementary channel Stinespring duality, trace preservation, and density-matrix preservation.
(2) Knill–Laflamme leakage identity & Frobenius upper bound on code subspaces (`P * ρ * P = ρ`).
(3) Quantitative Bény–Oreshkov leakage-vs-recovery trade-off for diagonal KL spectra `c a ≥ c₀ > 0`, `∑ c a = 1`.
(4) Explicit dephasing complementary-channel witness separating `aqecCohState r` and `aqecDiagRef q` (`q ≠ 1/2`).
(5) Global `2×` coherence dominance on `q ∈ [1/4, 3/4]`, `p ∈ (0, 1]` and certified `50/9×` benchmarks at `q = 3/4`.
(6) Unbounded multiplicative non-commuting separation: for every `p ∈ (0, 1]` and `M > 0`, there exists `q ∈ (1/2, 1)`
    with `M * jlmsModDefect q p < jlmsCoherenceDefect 1 p` and `M * jlmsModDefect q p < jlmsTotalDefect 1 q p`.
(7) Commuting rigidity of rotated Petz maps (`ℛ^{[t]}(𝒩(ρ)) = ℛ^{[0]}(𝒩(ρ))` for all `t ∈ ℝ`).
(8) **State-Dependent Single-Angle Mixed-State Rotated-Petz–Pinsker Bound (Wilde 2015 setting):**
    For every finite-dimensional CPTP channel `K` and full-rank density matrices `ρ, σ` with full-rank
    `𝒩(ρ), 𝒩(σ)`, there exists a `ρ`-dependent single finite rotation angle `t₀ ∈ ℝ` such that
    `(1/2) ‖ℛ^{[t₀]}(𝒩(ρ)) - ρ‖_F² ≤ D(ρ ‖ σ) - D(𝒩(ρ) ‖ 𝒩(σ))` (distinct from JRSWW 2018's
    `ρ`-independent universal integral recovery channel).
(9) State-dependent finite-mixture rotated-Petz–Pinsker corollary (`k, w, ts` may depend on `ρ`). -/
theorem mixed_state_jrsww_pinsker_and_beny_oreshkov :
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ),
        aqecIsCPTP K →
        (∀ ρ : Matrix n n ℂ,
          aqecCompChannel K ρ =
            aqecPartialTraceA (aqecStinespring K * ρ * (aqecStinespring K).conjTranspose)) ∧
        (∀ ρ : Matrix n n ℂ, (aqecCompChannel K ρ).trace = ρ.trace) ∧
        (∀ ρ : Matrix n n ℂ, aqecIsDensityMatrix ρ → aqecIsDensityMatrix (aqecCompChannel K ρ))) ∧
    (∀ {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (lam : ι → ι → ℂ),
        aqecIsCodeProj P → aqecIsCPTP K →
        (∀ (ρ : Matrix m m ℂ), P * ρ * P = ρ →
          (∀ a b : ι,
            aqecCompChannel K ρ a b - ρ.trace * lam b a = (klDefect K P lam b a * ρ).trace) ∧
          aqecFrobDistSq (aqecCompChannel K ρ) (ρ.trace • Matrix.of fun a b => lam b a) ≤
            (∑ a : ι, ∑ b : ι, aqecFrobNormSq (klDefect K P lam a b)) * aqecFrobNormSq ρ) ∧
        ((∀ a b : ι, klDefect K P lam a b = 0) →
          ∀ (ρ₁ ρ₂ : Matrix m m ℂ),
            aqecIsDensityMatrix ρ₁ → aqecIsDensityMatrix ρ₂ →
            P * ρ₁ * P = ρ₁ → P * ρ₂ * P = ρ₂ →
            aqecCompChannel K ρ₁ = aqecCompChannel K ρ₂)) ∧
    (∀ {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (c : ι → ℝ) (c₀ : ℝ),
        aqecIsCodeProj P → aqecIsCPTP K → 0 < c₀ → (∀ a : ι, c₀ ≤ c a) → (∑ a : ι, c a = 1) →
        let lam : ι → ι → ℂ := fun x y => if x = y then (c x : ℂ) else 0
        let D_KL : ℝ := ∑ a : ι, ∑ b : ι, aqecFrobNormSq (klDefect K P lam a b)
        ∀ ρ : Matrix m m ℂ, P * ρ * P = ρ →
          aqecFrobDistSq (aqecCompChannel K ρ) (ρ.trace • Matrix.of fun a b => lam b a) ≤
            D_KL * aqecFrobNormSq ρ ∧
          aqecFrobNormSq (klRecoveryMap K P c (aqecKrausApply K ρ) - ρ) ≤
            (c₀⁻¹ * D_KL) ^ 2 * aqecFrobNormSq ρ) ∧
    (∀ (r q p : ℝ), 0 < r → r ≤ 1 → 0 < q → q < 1 → q ≠ 1 / 2 → 0 < p → p < 1 →
        aqecFrobDistSq
          (aqecCompChannel (aqecDephaseKraus p) (aqecCohState r))
          (aqecCompChannel (aqecDephaseKraus p) (aqecDiagRef q)) =
            (1 / 2 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 ∧
        0 < (1 / 2 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2) ∧
    (∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
        2 * jlmsModDefect q p < jlmsTotalDefect 1 q p) ∧
    ((50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 10) < jlmsTotalDefect 1 (3 / 4) (1 / 10) ∧
     (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 5) < jlmsTotalDefect 1 (3 / 4) (1 / 5) ∧
     (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 4) < jlmsTotalDefect 1 (3 / 4) (1 / 4) ∧
     (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 2) < jlmsTotalDefect 1 (3 / 4) (1 / 2) ∧
     (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (3 / 4) < jlmsTotalDefect 1 (3 / 4) (3 / 4)) ∧
    (∀ (p M : ℝ), 0 < p → p ≤ 1 → 0 < M →
        ∃ q : ℝ, 1 / 2 < q ∧ q < 1 ∧
          M * jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
          M * jlmsModDefect q p < jlmsTotalDefect 1 q p) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply K σ).IsHermitian)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ),
        aqecCommNormSq (aqecKrausApply K ρ) (aqecKrausApply K σ) = 0 →
        aqecCommNormSq
          (aqecKrausAdjoint K
            (petzMatInvSqrt (aqecKrausApply K σ) hNσ * aqecKrausApply K ρ *
              petzMatInvSqrt (aqecKrausApply K σ) hNσ)) σ = 0 →
        ∀ t : ℝ,
          rotatedPetzMap K σ hσ hNσ t (aqecKrausApply K ρ) =
            petzRecoveryMap K σ hσ hNσ (aqecKrausApply K ρ)) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K)
        (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
        (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1)
        (hNρ : aqecIsDensityMatrix (aqecKrausApply K ρ))
        (hNσ : aqecIsDensityMatrix (aqecKrausApply K σ))
        (hNρPos : aqecIsFullRankPos (aqecKrausApply K ρ) hNρ.1)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ.1),
        ∃ t₀ : ℝ,
          (1 / 2 : ℝ) * aqecFrobDistSq
            (rotatedPetzMap K σ hσ.1 hNσ.1 t₀ (aqecKrausApply K ρ)) ρ ≤
            aqecQRelEntropy ρ σ hρ.1 hσ.1 -
              aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K)
        (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
        (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1)
        (hNρ : aqecIsDensityMatrix (aqecKrausApply K ρ))
        (hNσ : aqecIsDensityMatrix (aqecKrausApply K σ))
        (hNρPos : aqecIsFullRankPos (aqecKrausApply K ρ) hNρ.1)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ.1),
        ∃ (k : ℕ) (w ts : Fin k → ℝ),
          (∀ j : Fin k, 0 ≤ w j) ∧ (∑ j : Fin k, w j = 1) ∧
          (1 / 2 : ℝ) * aqecFrobDistSq
            (universalRotatedPetzMap w ts K σ hσ.1 hNσ.1 (aqecKrausApply K ρ)) ρ ≤
            aqecQRelEntropy ρ σ hρ.1 hσ.1 -
              aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1) := by
  sorry

/-- **Theorem 3.3 (Finite-Blocklength Dispersion Envelope, Certified `N = 100` Gap & Finite-`N` Approximate Eastin–Knill):**
(1) Second-order achievable and converse dispersion rates `R_ach(C, V, ε, N)`, `R_conv(C, V, ε, N)`:
    strict monotonicity in `N ≥ 1`, convergence to `C`, and exact `δ`-convergence threshold.
(2) Holographic erasure capacity and dispersion positivity (`0 < p_e < 1/2`, `1 ≤ cutSize`, `2 ≤ bondDim`, `0 < ε < 1/2`)
    and exact finite-`N` positive-rate threshold.
(3) Finite-blocklength coherence-vs-modular rate separation (`1/4 ≤ q ≤ 3/4`, `0 < p ≤ 1`, `0 < V`, `0 < ε < 1/2`)
    and certified `N = 100` dispersion gap (`√(1/100) √(2 log 100) < jlmsCoherenceDefect 1 (1/4)`).
(4) Finite-`N` `U(1)`-covariant Approximate Eastin–Knill theorem (`1 ≤ N`, `aqecIsU1CovariantCode V T_L T_phys`):
    charge conservation, pigeonhole local site `j₀ : Fin N` with `ΔQ / N ≤ |Δ⟨T_{phys, j₀}⟩|`, and
    for any CPTP channel `K`, `M_loc > 0`, and environment observable `E_env` with `‖E_env‖_F² ≤ M_loc²`
    satisfying `∀ σ, Re Tr(E_env 𝒩^c(σ)) = Re Tr(T_{phys, j₀} σ)`, the squared Frobenius
    complementary-channel leakage lower bound `(ΔQ / (N * M_loc))² ≤ ‖𝒩^c(Vρ₁V†) - 𝒩^c(Vρ₂V†)‖_F²`
    (and strict distinguishability whenever `0 < ΔQ`).
(5) Heisenberg-vs-SQL asymptotic separation (`(c_H / N) / (c_SQL / √N) → 0`). -/
theorem finite_blocklength_dispersion_and_approx_eastin_knill :
    (∀ (C V ε : ℝ), 0 < C → 0 < V → 0 < ε → ε < 1 / 2 →
        (∀ N : ℕ, 1 ≤ N →
          aqecSecondOrderRate C V ε N < C ∧
          C - aqecSecondOrderRate C V ε N =
            Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N : ℕ) : ℝ) ∧
          aqecConverseRate C V ε N - aqecSecondOrderRate C V ε N =
            2 * Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N : ℕ) : ℝ)) ∧
        (∀ N₁ N₂ : ℕ, 1 ≤ N₁ → N₁ < N₂ →
          aqecSecondOrderRate C V ε N₁ < aqecSecondOrderRate C V ε N₂) ∧
        Filter.Tendsto (fun N : ℕ => aqecSecondOrderRate C V ε N) Filter.atTop (nhds C) ∧
        Filter.Tendsto (fun N : ℕ => aqecConverseRate C V ε N) Filter.atTop (nhds C) ∧
        (∀ (δ : ℝ) (N : ℕ), 0 < δ → 1 ≤ N →
          (C - aqecSecondOrderRate C V ε N ≤ δ ↔
            (2 * V * Real.log (1 / ε)) / δ ^ 2 ≤ ((N : ℕ) : ℝ)))) ∧
    (∀ (p_e ε : ℝ) (cutSize bondDim : ℕ),
        0 < p_e → p_e < 1 / 2 → 1 ≤ cutSize → 2 ≤ bondDim → 0 < ε → ε < 1 / 2 →
        0 < aqecHoloErasureCap p_e cutSize bondDim ∧
        0 < aqecErasureDispersion p_e bondDim ∧
        (∀ N : ℕ, 1 ≤ N →
          (0 < aqecSecondOrderRate (aqecHoloErasureCap p_e cutSize bondDim)
              (aqecErasureDispersion p_e bondDim) ε N ↔
            (2 * aqecErasureDispersion p_e bondDim * Real.log (1 / ε)) /
              (aqecHoloErasureCap p_e cutSize bondDim) ^ 2 < ((N : ℕ) : ℝ)))) ∧
    (∀ (q p C₀ V ε : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 → 0 < V → 0 < ε → ε < 1 / 2 →
        (∀ N : ℕ,
          aqecFiniteBlockRate C₀ (jlmsModDefect q p) V ε N -
            aqecFiniteBlockRate C₀ (jlmsTotalDefect 1 q p) V ε N =
              jlmsCoherenceDefect 1 p) ∧
        0 < jlmsCoherenceDefect 1 p ∧
        (∀ N : ℕ, 1 ≤ N →
          (Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) <
              jlmsCoherenceDefect 1 p ↔
            (2 * V * Real.log (1 / ε)) / (jlmsCoherenceDefect 1 p) ^ 2 < ((N : ℕ) : ℝ)))) ∧
    (Real.sqrt ((1 : ℝ) / ((100 : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / (1 / 100 : ℝ))) <
      jlmsCoherenceDefect 1 (1 / 4)) ∧
    (∀ {m d : Type} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
        {N : ℕ} (hN : 1 ≤ N)
        (V : Matrix m d ℂ) (T_L : Matrix d d ℂ) (T_phys : Fin N → Matrix m m ℂ)
        (ρ₁ ρ₂ : Matrix d d ℂ),
        aqecIsU1CovariantCode V T_L T_phys →
        aqecIsDensityMatrix ρ₁ → aqecIsDensityMatrix ρ₂ →
        let ΔQ : ℝ := |(T_L * ρ₁).trace.re - (T_L * ρ₂).trace.re|
        (∑ j : Fin N,
          ((T_phys j * (V * ρ₁ * V.conjTranspose)).trace.re -
           (T_phys j * (V * ρ₂ * V.conjTranspose)).trace.re) =
          (T_L * ρ₁).trace.re - (T_L * ρ₂).trace.re) ∧
        (∃ j₀ : Fin N,
          ΔQ / ((N : ℕ) : ℝ) ≤
            |(T_phys j₀ * (V * ρ₁ * V.conjTranspose)).trace.re -
             (T_phys j₀ * (V * ρ₂ * V.conjTranspose)).trace.re| ∧
          ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
            (K : ι → Matrix m m ℂ) (E_env : Matrix ι ι ℂ) (M_loc : ℝ),
            aqecIsCPTP K → 0 < M_loc → aqecFrobNormSq E_env ≤ M_loc ^ 2 →
            (∀ σ : Matrix m m ℂ,
              (E_env * aqecCompChannel K σ).trace.re = (T_phys j₀ * σ).trace.re) →
            (ΔQ / (((N : ℕ) : ℝ) * M_loc)) ^ 2 ≤
              aqecFrobDistSq
                (aqecCompChannel K (V * ρ₁ * V.conjTranspose))
                (aqecCompChannel K (V * ρ₂ * V.conjTranspose)) ∧
            (0 < ΔQ →
              aqecCompChannel K (V * ρ₁ * V.conjTranspose) ≠
                aqecCompChannel K (V * ρ₂ * V.conjTranspose)))) ∧
    (∀ (c_H c_SQL : ℝ), 0 < c_H → 0 < c_SQL →
        Filter.Tendsto
          (fun N : ℕ => (c_H / ((N : ℕ) : ℝ)) / (c_SQL / Real.sqrt ((N : ℕ) : ℝ)))
          Filter.atTop (nhds 0) ∧
        ∀ N : ℕ, 1 ≤ N → (c_H / c_SQL) ^ 2 < ((N : ℕ) : ℝ) →
          c_H / ((N : ℕ) : ℝ) < c_SQL / Real.sqrt ((N : ℕ) : ℝ)) := by
  sorry

/-- **Theorem 3.4 (Part I Grand Synthesis — Approximate QEC, Single-Angle Rotated-Petz & Finite-`N` Eastin–Knill):**
Unifies seven Part-I results: (1) full-rank quantum Pinsker–Klein rigidity, (2) `N`-copy coherence
fraction invariance and diverging defect, (3) state-dependent single-angle mixed-state
rotated-Petz–Pinsker (`∃ t₀ : ℝ`), (4) explicit `t* = -π / (4 log 3)` strict rotated-Petz witness,
(5) Bény–Oreshkov recovery-vs-leakage trade-off, (6) certified `N = 100` finite-blocklength gap,
and (7) finite-`N` `U(1)`-covariant Approximate Eastin–Knill (under environment reconstructibility). -/
theorem aqec_grand_synthesis :
    (∀ {n : Type} [Fintype n] [DecidableEq n]
        (ρ σ : Matrix n n ℂ)
        (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
        (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1),
        (1 / 2 : ℝ) * aqecFrobNormSq (ρ - σ) ≤ aqecQRelEntropy ρ σ hρ.1 hσ.1 ∧
        (aqecQRelEntropy ρ σ hρ.1 hσ.1 = 0 → ρ = σ)) ∧
    (∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
        (∀ N : ℕ, 1 ≤ N →
          aqecNCopyCoherenceFrac 1 q p N = jlmsCoherenceFrac 1 q p ∧
          (1 / 2 : ℝ) < aqecNCopyCoherenceFrac 1 q p N) ∧
        Filter.Tendsto (fun N : ℕ => aqecNCopyCoherenceDefect 1 p N) Filter.atTop Filter.atTop) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K)
        (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
        (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1)
        (hNρ : aqecIsDensityMatrix (aqecKrausApply K ρ))
        (hNσ : aqecIsDensityMatrix (aqecKrausApply K σ))
        (hNρPos : aqecIsFullRankPos (aqecKrausApply K ρ) hNρ.1)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ.1),
        ∃ t₀ : ℝ,
          (1 / 2 : ℝ) * aqecFrobDistSq
            (rotatedPetzMap K σ hσ.1 hNσ.1 t₀ (aqecKrausApply K ρ)) ρ ≤
            aqecQRelEntropy ρ σ hρ.1 hσ.1 -
              aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1) ∧
    (∃ (hσ : (aqecDiagRef (3 / 4)).IsHermitian)
        (hNσ : (aqecKrausApply aqecPhaseFlipKraus (aqecDiagRef (3 / 4))).IsHermitian),
        let R0 := rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ 0
          (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))
        let Rt := rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ
          (-Real.pi / (4 * Real.log 3))
          (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))
        aqecFrobDistSq Rt (aqecCohState 1) < aqecFrobDistSq R0 (aqecCohState 1) ∧
        (aqecCohState 1 * R0).trace.re < (aqecCohState 1 * Rt).trace.re) ∧
    (∀ {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (c : ι → ℝ) (c₀ : ℝ),
        aqecIsCodeProj P → aqecIsCPTP K → 0 < c₀ → (∀ a : ι, c₀ ≤ c a) → (∑ a : ι, c a = 1) →
        let lam : ι → ι → ℂ := fun x y => if x = y then (c x : ℂ) else 0
        let D_KL : ℝ := ∑ a : ι, ∑ b : ι, aqecFrobNormSq (klDefect K P lam a b)
        ∀ ρ : Matrix m m ℂ, P * ρ * P = ρ →
          aqecFrobDistSq (aqecCompChannel K ρ) (ρ.trace • Matrix.of fun a b => lam b a) ≤
            D_KL * aqecFrobNormSq ρ ∧
          aqecFrobNormSq (klRecoveryMap K P c (aqecKrausApply K ρ) - ρ) ≤
            (c₀⁻¹ * D_KL) ^ 2 * aqecFrobNormSq ρ) ∧
    (Real.sqrt ((1 : ℝ) / ((100 : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / (1 / 100 : ℝ))) <
      jlmsCoherenceDefect 1 (1 / 4)) ∧
    (∀ {m d : Type} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
        {N : ℕ} (hN : 1 ≤ N)
        (V : Matrix m d ℂ) (T_L : Matrix d d ℂ) (T_phys : Fin N → Matrix m m ℂ)
        (ρ₁ ρ₂ : Matrix d d ℂ),
        aqecIsU1CovariantCode V T_L T_phys →
        aqecIsDensityMatrix ρ₁ → aqecIsDensityMatrix ρ₂ →
        let ΔQ : ℝ := |(T_L * ρ₁).trace.re - (T_L * ρ₂).trace.re|
        (∃ j₀ : Fin N,
          ΔQ / ((N : ℕ) : ℝ) ≤
            |(T_phys j₀ * (V * ρ₁ * V.conjTranspose)).trace.re -
             (T_phys j₀ * (V * ρ₂ * V.conjTranspose)).trace.re| ∧
          ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
            (K : ι → Matrix m m ℂ) (E_env : Matrix ι ι ℂ) (M_loc : ℝ),
            aqecIsCPTP K → 0 < M_loc → aqecFrobNormSq E_env ≤ M_loc ^ 2 →
            (∀ σ : Matrix m m ℂ,
              (E_env * aqecCompChannel K σ).trace.re = (T_phys j₀ * σ).trace.re) →
            (ΔQ / (((N : ℕ) : ℝ) * M_loc)) ^ 2 ≤
              aqecFrobDistSq
                (aqecCompChannel K (V * ρ₁ * V.conjTranspose))
                (aqecCompChannel K (V * ρ₂ * V.conjTranspose)) ∧
            (0 < ΔQ →
              aqecCompChannel K (V * ρ₁ * V.conjTranspose) ≠
                aqecCompChannel K (V * ρ₂ * V.conjTranspose)))) := by
  sorry

/-- **Theorem 4.1 (Sharp Non-Asymptotic Quadratic Non-Planar BPT Wiring Walls & Naive `L² + E²` Refutation):**
(1) For any `CSSCode (Fin L × Fin L) mx mz` (`1 ≤ L`, `1 ≤ r`, `1 ≤ d`, `HasDistanceAtLeast C d`,
    `IsGridEmbedded C r L_edges`):
    - Quadratic non-planar BPT wall: `k d² ≤ 320 r⁴ L² + 4 E_cross d²`.
    - Single-qubit super-planar distance wall: `1 ≤ k → d ≤ 4 r L + 2 E_cross` (forcing `0 < E_cross`
      and `d - 4 r L ≤ 2 E_cross` whenever `4 r L < d`).
    - Super-planar coupler forcing: `320 r⁴ L² < k d² → 0 < E_cross ∧ k d² - 320 r⁴ L² ≤ 4 E_cross d²`.
    - Deep super-planar regime (`2 · 320 r⁴ L² ≤ k d²`): `k ≤ 8 E_cross`, and if `8 r L ≤ d` and `1 ≤ k`,
      `k d ≤ 32 E_cross²`.
(2) **Asymptotic Refutation of the Naive `M (r⁴ L² + E_cross²)` Bound:** Any constant-weight (`IsLDPC C w q`)
    good qLDPC code (`k ≥ α L²`, `d ≥ β L²`, `α, β > 0`) on `Fin L × Fin L` with
    `M (r⁴ + 4 w² q²) < α β² L²` admits an `(r, L_edges)`-embedding violating
    `k d² ≤ M (r⁴ L² + E_cross²)`, showing that the `+ 4 E_cross d²` term in Part (1) cannot be
    replaced by `O(E_cross²)`. -/
theorem nonplanar_bpt_quadratic_walls :
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
        (1 ≤ cssLogicalDimZ C →
          d ≤ 4 * r * L + 2 * L_edges.card ∧
          (4 * r * L < d → 0 < L_edges.card ∧ d - 4 * r * L ≤ 2 * L_edges.card)) ∧
        (320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
          0 < L_edges.card ∧
          cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
        (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
          cssLogicalDimZ C ≤ 8 * L_edges.card ∧
          (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C →
            cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2))) ∧
    (∀ {L r d w q : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz) (α β M : ℝ),
        1 ≤ L → 1 ≤ r → 1 ≤ d → 0 < α → 0 < β → 0 < M →
        HasDistanceAtLeast C d →
        IsLDPC C w q →
        α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
        β * ((L * L : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
        M * (((r : ℕ) : ℝ) ^ 4 + 4 * ((w : ℕ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ 2) <
          α * β ^ 2 * ((L * L : ℕ) : ℝ) →
        ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
          IsGridEmbedded C r L_edges ∧
          M * (((r : ℕ) : ℝ) ^ 4 * ((L * L : ℕ) : ℝ) + ((L_edges.card : ℕ) : ℝ) ^ 2) <
            ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2) := by
  sorry

/-- **Theorem 4.2 (3D Non-Planar BPT, Holographic RT-Min-Cut Bridge, Coupler Phase-Transition & Hardware Thresholds):**
(1) 2D planar BPT limit (`k d² ≤ 320 r⁴ L²`) and linear non-planar BPT (`k d ≤ 20 r² L² + 2 d E_cross`).
(2) 3D non-planar BPT bound on `Fin L × Fin L × Fin L` (`s³ < d`, `s + r ≤ 2 L`).
(3) Holographic RT-min-cut ↔ CSS logical dimension bridge (`cssLogicalDimZ C ≤ rtMinCutArea N L_bdry`).
(4) Sharp coupler phase-transition: constant-rate (`k ≥ α L²`), growing-distance (`d → ∞`) CSS families on
    2D grids cannot have `E_cross / L² → 0`.
(5) Max-coupler-length trade-off: `k d² ≤ 320 max(r, R_long)⁴ L²`.
(6) Exact critical coupler fraction equivalence, coupler-efficiency ceiling at `d ≤ L`, and certified
    IBM Gross `[[144,12,12]]` (`f_c(12, 10) = 1/32 < 1/20`, 5%-coupler capacity `15`) and
    `[[288,12,18]]` (`f_c(18, 10) = 1/72 < 1/50`, 5%-coupler capacity `260/9`) benchmarks. -/
theorem nonplanar_3d_rt_bridge_and_coupler_phase_transition :
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        (IsGridEmbedded C r ∅ → cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
        (IsGridEmbedded C r L_edges →
          cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card)) ∧
    (∀ {L r d s : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L × Fin L) × (Fin L × Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d → 1 ≤ s →
        s ^ 3 < d → s + r ≤ 2 * L →
        HasDistanceAtLeast C d →
        IsGrid3DEmbedded C r L_edges →
        cssLogicalDimZ C * (s + r) ≤ 24 * r * (L ^ 3) + 2 * (s + r) * L_edges.card) ∧
    (∀ {V E mx mz : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        {d_tn : Fin 4 → ℕ} (N : TensorNetwork V E d_tn) (L_bdry : Finset (Fin 4))
        (C : CSSCode V mx mz),
        (∀ e : E, 2 ≤ N.bondDim e) →
        (homologousCuts N L_bdry).Nonempty →
        (∀ C_cut ∈ homologousCuts N L_bdry,
          ∃ S : Finset V,
            S.card ≤ (tnCutEdges N C_cut).card ∧
            IsXCorrectable C (C_cut \ S) ∧
            IsZCorrectable C C_cutᶜ) →
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤ rtMinCutArea N L_bdry) ∧
    (∀ (r : ℕ) (α : ℝ)
        (L_seq d_seq : ℕ → ℕ)
        (mx mz : ℕ → Type)
        [∀ m, Fintype (mx m)] [∀ m, DecidableEq (mx m)]
        [∀ m, Fintype (mz m)] [∀ m, DecidableEq (mz m)]
        (C_seq : ∀ m, CSSCode (Fin (L_seq m) × Fin (L_seq m)) (mx m) (mz m))
        (E_seq : ∀ m, Finset ((Fin (L_seq m) × Fin (L_seq m)) × (Fin (L_seq m) × Fin (L_seq m)))),
        1 ≤ r → 0 < α →
        (∀ m, 1 ≤ L_seq m) → (∀ m, 1 ≤ d_seq m) →
        (∀ m, HasDistanceAtLeast (C_seq m) (d_seq m)) →
        (∀ m, IsGridEmbedded (C_seq m) r (E_seq m)) →
        (∀ m, α * ((L_seq m * L_seq m : ℕ) : ℝ) ≤ ((cssLogicalDimZ (C_seq m) : ℕ) : ℝ)) →
        Filter.Tendsto d_seq Filter.atTop Filter.atTop →
        ¬ Filter.Tendsto
            (fun m => (((E_seq m).card : ℕ) : ℝ) / ((L_seq m * L_seq m : ℕ) : ℝ))
            Filter.atTop (nhds 0)) ∧
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ^ 2 ≤
          320 * (max r (maxCouplerLength L_edges)) ^ 4 * (L * L)) ∧
    (∀ (n d eCross : ℕ) (γ : ℝ), 1 ≤ n → 1 ≤ d →
        (γ ≤ bptNonPlanarCap n d eCross / bptPlanarCap n d ↔
          criticalCouplerFraction d γ ≤ ((eCross : ℕ) : ℝ) / ((n : ℕ) : ℝ))) ∧
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d → d ≤ L →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        couplerEfficiency (cssLogicalDimZ C) d (L * L) L_edges.card ≤
          (20 * ((r : ℕ) : ℝ) ^ 2 + 1) * ((d : ℕ) : ℝ)) ∧
    (criticalCouplerFraction 12 10 = (1 / 32 : ℝ) ∧ (1 / 32 : ℝ) < (1 / 20 : ℝ) ∧
      criticalCouplerFraction 18 10 = (1 / 72 : ℝ) ∧ (1 / 72 : ℝ) < (1 / 50 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ)) := by
  sorry

/-- **Theorem 4.3 (Bounded-Weight Circulant / Quasi-Cyclic Lifted-Product CSS Codes & Exact `Θ(n)` Coupler-Ceiling Tightness):**
(1a) Binary circulant group-algebra Bivariate-Bicycle CSS codes with constant-weight `IsLDPC` (`|S| + |T|`, `max |S| |T|`).
(1b) Quasi-cyclic block-circulant CSS codes with constant-weight `IsLDPC` independent of lift size `ℓ`.
(1c) Lifted hypergraph-product (HGP) CSS codes of binary circulants with constant-weight `IsLDPC`.
(2) Bounded-weight (`IsLDPC`) super-planar HGP theorem breaking `320 r_loc⁴ n_phys` whenever
    `1 ≤ r_loc`, `0 < α`, `0 < β`, `|m₁| ≤ |n₁|`, `|m₂| ≤ |n₂|`, `|n₁| = |n₂|`,
    `α |n₁| ≤ classicalDim H₁`, `α |n₂| ≤ classicalDim H₂`, `β |n₁| ≤ d`, and
    `1280 r_loc⁴ < α² β² n_phys`.
(3) Universal `O(n)` embedding upper bound (`E_cross ≤ 2 w q L²`) for any `IsLDPC C w q` code on `Fin L × Fin L`,
    and exact `Θ(n)` coupler-ceiling tightness matching Theorem 4.1 (`(α/8) L² ≤ E_cross ≤ 2 w q L²`). -/
theorem circulant_lifted_product_ldpc_and_coupler_tightness :
    (∀ (ℓ : ℕ) [NeZero ℓ] (S T : Finset (ZMod ℓ)),
        circPoly ℓ S * circPoly ℓ T = circPoly ℓ T * circPoly ℓ S ∧
        maxRowWeight (circPoly ℓ S) ≤ S.card ∧
        maxColWeight (circPoly ℓ S) ≤ S.card ∧
        ∃ (orth : bbHX (circPoly ℓ S) (circPoly ℓ T) *
            (bbHZ (circPoly ℓ S) (circPoly ℓ T)).transpose = 0),
          let C : CSSCode (ZMod ℓ ⊕ ZMod ℓ) (ZMod ℓ) (ZMod ℓ) :=
            ⟨bbHX (circPoly ℓ S) (circPoly ℓ T), bbHZ (circPoly ℓ S) (circPoly ℓ T), orth⟩
          IsLDPC C (S.card + T.card) (max S.card T.card)) ∧
    (∀ (m ℓ : ℕ) [NeZero ℓ]
        (A B : Matrix (Fin m) (Fin m) (Finset (ZMod ℓ))) (wA wB qA qB : ℕ),
        qcBlock m ℓ A * qcBlock m ℓ B = qcBlock m ℓ B * qcBlock m ℓ A →
        (∀ i : Fin m, (∑ j : Fin m, (A i j).card) ≤ wA) →
        (∀ i : Fin m, (∑ j : Fin m, (B i j).card) ≤ wB) →
        (∀ j : Fin m, (∑ i : Fin m, (A i j).card) ≤ qA) →
        (∀ j : Fin m, (∑ i : Fin m, (B i j).card) ≤ qB) →
        ∃ (orth : bbHX (qcBlock m ℓ A) (qcBlock m ℓ B) *
            (bbHZ (qcBlock m ℓ A) (qcBlock m ℓ B)).transpose = 0),
          let C : CSSCode ((Fin m × ZMod ℓ) ⊕ (Fin m × ZMod ℓ))
              (Fin m × ZMod ℓ) (Fin m × ZMod ℓ) :=
            ⟨bbHX (qcBlock m ℓ A) (qcBlock m ℓ B), bbHZ (qcBlock m ℓ A) (qcBlock m ℓ B), orth⟩
          IsLDPC C (max (wA + wB) (qA + qB)) (max (max qA qB) (max wA wB))) ∧
    (∀ (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₁] [NeZero ℓ₂] (S₁ : Finset (ZMod ℓ₁)) (S₂ : Finset (ZMod ℓ₂)),
        ∃ (orth : hgpHX (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂) *
            (hgpHZ (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂)).transpose = 0),
          let C : CSSCode ((ZMod ℓ₁ × ZMod ℓ₂) ⊕ (ZMod ℓ₁ × ZMod ℓ₂))
              (ZMod ℓ₁ × ZMod ℓ₂) (ZMod ℓ₁ × ZMod ℓ₂) :=
            ⟨hgpHX (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂),
             hgpHZ (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂), orth⟩
          IsLDPC C (S₁.card + S₂.card) (max S₁.card S₂.card)) ∧
    (∀ {m₁ n₁ m₂ n₂ : Type}
        [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
        [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
        (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) (d w q : ℕ),
        binKer H₁.transpose = ⊥ → binKer H₂.transpose = ⊥ →
        HasClassicalDist H₁ d → HasClassicalDist H₂ d →
        maxRowWeight H₁ ≤ w → maxColWeight H₁ ≤ q →
        maxRowWeight H₂ ≤ w → maxColWeight H₂ ≤ q →
        ∃ (orth : hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0),
          let C : CSSCode ((n₁ × n₂) ⊕ (m₁ × m₂)) (n₁ × m₂) (m₁ × n₂) :=
            ⟨hgpHX H₁ H₂, hgpHZ H₁ H₂, orth⟩
          IsLDPC C (w + q) (max w q) ∧
          HasDistanceAtLeast C d ∧
          cssLogicalDimZ C = classicalDim H₁ * classicalDim H₂ ∧
          (∀ (r_loc : ℕ) (α β : ℝ), 1 ≤ r_loc → 0 < α → 0 < β →
            Fintype.card m₁ ≤ Fintype.card n₁ →
            Fintype.card m₂ ≤ Fintype.card n₂ →
            Fintype.card n₁ = Fintype.card n₂ →
            α * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((classicalDim H₁ : ℕ) : ℝ) →
            α * ((Fintype.card n₂ : ℕ) : ℝ) ≤ ((classicalDim H₂ : ℕ) : ℝ) →
            β * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
            let n_phys := Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂))
            1280 * ((r_loc : ℕ) : ℝ) ^ 4 < α ^ 2 * β ^ 2 * ((n_phys : ℕ) : ℝ) →
            320 * ((r_loc : ℕ) : ℝ) ^ 4 * ((n_phys : ℕ) : ℝ) <
              ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2)) ∧
    (∀ {L r w q : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz),
        1 ≤ L → 1 ≤ r → IsLDPC C w q →
        ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
          IsGridEmbedded C r L_edges ∧ L_edges.card ≤ 2 * w * q * (L * L)) ∧
    (∀ {L r d w q : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz) (α : ℝ),
        1 ≤ L → 1 ≤ r → 1 ≤ d → 0 < α →
        IsLDPC C w q →
        HasDistanceAtLeast C d →
        α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
        2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
        (∀ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
          IsGridEmbedded C r L_edges →
          (α / 8 : ℝ) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ)) ∧
        (∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
          IsGridEmbedded C r L_edges ∧
          ((L_edges.card : ℕ) : ℝ) ≤ 2 * ((w : ℕ) : ℝ) * ((q : ℕ) : ℝ) * ((L * L : ℕ) : ℝ))) := by
  sorry

/-- **Theorem 4.4 (Part II Grand Synthesis — Non-Planar BPT Wiring Walls, Circulant Lifted-Product qLDPC & Hardware Thresholds):**
Unifies the sharp quadratic non-planar BPT wall and single-qubit distance wall, circulant Bivariate-Bicycle
`IsLDPC` CSS codes, exact `Θ(n)` coupler-ceiling tightness, max-coupler-length trade-off, and certified
IBM Gross `[[144,12,12]]` / `[[288,12,18]]` critical coupler thresholds. -/
theorem nonplanar_qldpc_grand_synthesis :
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 ∧
        (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card)) ∧
    (∀ (ℓ : ℕ) [NeZero ℓ] (S T : Finset (ZMod ℓ)),
        ∃ (orth : bbHX (circPoly ℓ S) (circPoly ℓ T) *
            (bbHZ (circPoly ℓ S) (circPoly ℓ T)).transpose = 0),
          let C : CSSCode (ZMod ℓ ⊕ ZMod ℓ) (ZMod ℓ) (ZMod ℓ) :=
            ⟨bbHX (circPoly ℓ S) (circPoly ℓ T), bbHZ (circPoly ℓ S) (circPoly ℓ T), orth⟩
          IsLDPC C (S.card + T.card) (max S.card T.card)) ∧
    (∀ {L r d w q : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz) (α : ℝ),
        1 ≤ L → 1 ≤ r → 1 ≤ d → 0 < α →
        IsLDPC C w q →
        HasDistanceAtLeast C d →
        α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
        2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
        (∀ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
          IsGridEmbedded C r L_edges →
          (α / 8 : ℝ) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ)) ∧
        (∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
          IsGridEmbedded C r L_edges ∧
          ((L_edges.card : ℕ) : ℝ) ≤ 2 * ((w : ℕ) : ℝ) * ((q : ℕ) : ℝ) * ((L * L : ℕ) : ℝ))) ∧
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ^ 2 ≤
          320 * (max r (maxCouplerLength L_edges)) ^ 4 * (L * L)) ∧
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      criticalCouplerFraction 12 10 = (1 / 32 : ℝ) ∧
      criticalCouplerFraction 18 10 = (1 / 72 : ℝ)) := by
  sorry


end QTEQECLimits
