module

public import Mathlib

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



end QTEQECLimits
