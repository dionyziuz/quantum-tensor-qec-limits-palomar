module

public import Solution.Defs
import Solution.Stage7Part2
import Solution.Stage8Part2

set_option linter.unusedVariables false

@[expose] public section

/-!
# Self-Contained Solution: Quantum Tensor QEC Limits (`QTEQECLimits`)

Author: Edwin Jongsma

Proves all 8 public theorems under `namespace QTEQECLimits` with zero `sorry`, zero `admit`,
zero `native_decide`, zero warnings under `-DwarningAsError=true` (with `unusedVariables`
disabled in `Solution.lean` and six stylistic warning linters — `unusedVariables`, `deprecated`,
`unusedSimpArgs`, `unusedTactic`, `unnecessarySeqFocus`, `unreachableTactic` — disabled in
`Solution/Stage7Part1..2.lean` and `Solution/Stage8Part1..2.lean`), and only Lean's three
standard axioms (`[propext, Quot.sound, Classical.choice]`). Every public definition and theorem
statement matches `Challenge.lean` character-for-character.
-/

namespace QTEQECLimits

open scoped BigOperators ComplexOrder Matrix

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
        (aqecCohState 1 * R0).trace.re < (aqecCohState 1 * Rt).trace.re) :=
  target_67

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
              aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1) :=
  ⟨target_68.1, target_68.2.1, target_68.2.2.1, target_68.2.2.2.1,
   target_68.2.2.2.2.1, target_68.2.2.2.2.2.1, target_68.2.2.2.2.2.2.1,
   target_68.2.2.2.2.2.2.2.1, qte7_single_angle_jrsww_pinsker,
   target_68.2.2.2.2.2.2.2.2⟩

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
          c_H / ((N : ℕ) : ℝ) < c_SQL / Real.sqrt ((N : ℕ) : ℝ)) :=
  target_69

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
                aqecCompChannel K (V * ρ₂ * V.conjTranspose)))) :=
  ⟨target_70.1, target_70.2.1, qte7_single_angle_jrsww_pinsker,
   target_70.2.2.2.2.1, target_70.2.2.2.2.2.1, target_70.2.2.2.2.2.2.2.2.1,
   fun hN V T_L T_phys ρ₁ ρ₂ hcov hρ₁ hρ₂ =>
     (target_70.2.2.2.2.2.2.2.2.2.1 hN V T_L T_phys ρ₁ ρ₂ hcov hρ₁ hρ₂).2⟩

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
            ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2) :=
  ⟨target_75, qte8_refute_naive_L2_plus_E2⟩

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
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ)) :=
  target_74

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
          ((L_edges.card : ℕ) : ℝ) ≤ 2 * ((w : ℕ) : ℝ) * ((q : ℕ) : ℝ) * ((L * L : ℕ) : ℝ))) :=
  target_76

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
      criticalCouplerFraction 18 10 = (1 / 72 : ℝ)) :=
  target_77


end QTEQECLimits
