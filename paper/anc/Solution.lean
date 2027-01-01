module

public import Solution.Defs
import Solution.Stage7Part1
import Solution.Stage7Part2
import Solution.Stage8Part2

@[expose] public section

/-!
# Self-Contained Solution: Quantum Tensor QEC Limits (`QTEQECLimits`)

Author: Edwin Jongsma

Proves all 6 public theorems under `namespace QTEQECLimits` with zero `sorry`, zero `admit`,
zero `native_decide`, zero warnings under `-DwarningAsError=true` (with six stylistic warning
linters — `unusedVariables`, `deprecated`, `unusedSimpArgs`, `unusedTactic`, `unnecessarySeqFocus`,
`unreachableTactic` — disabled locally in `Solution/Stage7Part1..2.lean` and
`Solution/Stage8Part1..2.lean`), and only Lean's three standard axioms
(`[propext, Quot.sound, Classical.choice]`). Every compared definition and theorem statement
matches `Challenge.lean` character-for-character.
-/

namespace QTEQECLimits

open scoped BigOperators ComplexOrder Matrix

private lemma edgeCut_vertex_separator_and_decoupling
    {V mx mz : Type} [Fintype V] [DecidableEq V]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode V mx mz) (E : Finset (V × V)) (A₀ B₀ : Finset V)
    (hsup : SupportsCSSChecks C E)
    (hcover : A₀ ∪ B₀ = Finset.univ) (hdisj : Disjoint A₀ B₀) :
    let S_cut := (edgeCut E A₀).image Prod.fst ∩ A₀ ∪ (edgeCut E A₀).image Prod.snd ∩ A₀
    IsVertexSeparator E (A₀ \ S_cut) B₀ S_cut ∧
    (∀ (i : mx) (p q : V), p ∈ A₀ \ S_cut → q ∈ B₀ → ¬ (C.HX i p ≠ 0 ∧ C.HX i q ≠ 0)) ∧
    (∀ (i : mz) (p q : V), p ∈ A₀ \ S_cut → q ∈ B₀ → ¬ (C.HZ i p ≠ 0 ∧ C.HZ i q ≠ 0)) := by
  dsimp only
  set S_cut : Finset V :=
    (edgeCut E A₀).image Prod.fst ∩ A₀ ∪ (edgeCut E A₀).image Prod.snd ∩ A₀
  have hSsub : S_cut ⊆ A₀ := by
    intro v hv
    simp only [S_cut, Finset.mem_union, Finset.mem_inter] at hv
    rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hnoEdge : ∀ e ∈ E, ¬ ((e.1 ∈ A₀ \ S_cut ∧ e.2 ∈ B₀) ∨ (e.1 ∈ B₀ ∧ e.2 ∈ A₀ \ S_cut)) := by
    intro e he hbad
    rcases hbad with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · have hpA : e.1 ∈ A₀ := (Finset.mem_sdiff.mp hp).1
      have hpnotS : e.1 ∉ S_cut := (Finset.mem_sdiff.mp hp).2
      have hqnotA : e.2 ∉ A₀ := Finset.disjoint_right.mp hdisj hq
      have hcut : e ∈ edgeCut E A₀ := Finset.mem_filter.mpr ⟨he, Or.inl ⟨hpA, hqnotA⟩⟩
      exact hpnotS (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨e, hcut, rfl⟩, hpA⟩))
    · have hpA : e.2 ∈ A₀ := (Finset.mem_sdiff.mp hp).1
      have hpnotS : e.2 ∉ S_cut := (Finset.mem_sdiff.mp hp).2
      have hqnotA : e.1 ∉ A₀ := Finset.disjoint_right.mp hdisj hq
      have hcut : e ∈ edgeCut E A₀ := Finset.mem_filter.mpr ⟨he, Or.inr ⟨hqnotA, hpA⟩⟩
      exact hpnotS (Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨e, hcut, rfl⟩, hpA⟩))
  have hsep : IsVertexSeparator E (A₀ \ S_cut) B₀ S_cut := by
    refine ⟨?_, ?_, ?_, ?_, hnoEdge⟩
    · ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      have hv : v ∈ A₀ ∪ B₀ := hcover.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with hvA | hvB
      · by_cases hvS : v ∈ S_cut
        · exact Or.inr hvS
        · exact Or.inl (Or.inl ⟨hvA, hvS⟩)
      · exact Or.inl (Or.inr hvB)
    · exact Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj
    · exact Finset.sdiff_disjoint
    · exact Finset.disjoint_of_subset_right hSsub hdisj.symm
  refine ⟨hsep, ?_, ?_⟩
  · intro i p q hp hq ⟨hxp, hxq⟩
    have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hsep.2.1 hp (heq ▸ hq)
    rcases hsup.1 i p q hxp hxq with rfl | he | he
    · exact hne rfl
    · exact hnoEdge (p, q) he (Or.inl ⟨hp, hq⟩)
    · exact hnoEdge (q, p) he (Or.inr ⟨hq, hp⟩)
  · intro i p q hp hq ⟨hzp, hzq⟩
    have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hsep.2.1 hp (heq ▸ hq)
    rcases hsup.2 i p q hzp hzq with rfl | he | he
    · exact hne rfl
    · exact hnoEdge (p, q) he (Or.inl ⟨hp, hq⟩)
    · exact hnoEdge (q, p) he (Or.inr ⟨hq, hp⟩)

/-- **Theorem 3.1 (Rotated-Petz Recovery Channel, Universal Mixtures & Explicit Strict Rotation Advantage):**
(1) For any finite-dimensional CPTP channel `K`, full-rank positive Hermitian reference `σ`, full-rank
    output `𝒩(σ)`, and rotation angle `t ∈ ℝ`, the rotated Petz map `rotatedPetzMap K σ hσ hNσ t` is
    CPTP via `rotatedPetzKraus`, satisfies `ℛ^{[t]}(𝒩(σ)) = σ`, preserves trace and density matrices,
    and reduces at `t = 0` to the standard Petz recovery map.
(2) Every isometry `V` is recovered identically by `ℛ^{[t]}` for all `t ∈ ℝ`.
(3) Finite convex mixtures `universalRotatedPetzMap w ts` (`w j ≥ 0`, `∑ w j = 1`) are CPTP, fix `σ`,
    are linear in pure-state fidelity, and satisfy convexity of squared Frobenius distance.
(4) Pure-state Frobenius–fidelity chain: `(1 - Re Tr(ρ τ))² ≤ ‖τ - ρ‖_F² ≤ 2 (1 - Re Tr(ρ τ))`.
(5) Explicit non-commuting phase-flip witness at `σ = diag(3/4, 1/4)`, `ρ = |+⟩⟨+|`, and
    `t* = -π / (4 log 3)` proving strict rotated-Petz improvement:
    `‖ℛ^{[t*]}(𝒩(ρ)) - ρ‖_F² = 13/16 - √6/4 < 13/16 - √3/4 = ‖ℛ^{[0]}(𝒩(ρ)) - ρ‖_F²`
    and strict fidelity gain `1/2 + √3/8 < 1/2 + √6/8`. -/
theorem rotated_petz_and_strict_rotation_advantage :
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ),
        aqecIsCPTP K → ∀ (hσ : σ.IsHermitian), aqecIsFullRankPos σ hσ →
        ∀ (hNσ : (aqecKrausApply K σ).IsHermitian),
        aqecIsFullRankPos (aqecKrausApply K σ) hNσ →
        ∀ (t : ℝ),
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
        (V : Matrix m n ℂ) (σ : Matrix n n ℂ),
        aqecIsIsometry V → ∀ (hσ : σ.IsHermitian), aqecIsFullRankPos σ hσ →
        ∀ (hNσ : (aqecKrausApply (fun _ : Unit => V) σ).IsHermitian)
        (t : ℝ) (ρ : Matrix n n ℂ),
        rotatedPetzMap (fun _ : Unit => V) σ hσ hNσ t
          (aqecKrausApply (fun _ : Unit => V) ρ) = ρ) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        {k : ℕ} (w ts : Fin k → ℝ)
        (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ),
        (∀ j : Fin k, 0 ≤ w j) → (∑ j : Fin k, w j = 1) →
        aqecIsCPTP K → ∀ (hσ : σ.IsHermitian), aqecIsFullRankPos σ hσ →
        ∀ (hNσ : (aqecKrausApply K σ).IsHermitian),
        aqecIsFullRankPos (aqecKrausApply K σ) hNσ →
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

/-- **Theorem 3.2 (Quantum Pinsker–Klein Rigidity, State-Dependent Single-Angle Rotated-Petz–Pinsker & Bény–Oreshkov Trade-Off):**
(1) Full-rank quantum Pinsker–Klein rigidity (`(1/2) ‖ρ - σ‖_F² ≤ D(ρ ‖ σ)` and `D(ρ ‖ σ) = 0 → ρ = σ`)
    and exact isometric invariance of `D(ρ ‖ σ)` and `‖ρ - σ‖_F²` under any isometry `V`.
(2) **State-Dependent Single-Angle Mixed-State Rotated-Petz–Pinsker Bound (Wilde 2015 setting):**
    For every finite-dimensional CPTP channel `K` and full-rank density matrices `ρ, σ` with full-rank
    `𝒩(ρ), 𝒩(σ)`, there exists a `ρ`-dependent single finite rotation angle `t₀ ∈ ℝ` such that
    `(1/2) ‖ℛ^{[t₀]}(𝒩(ρ)) - ρ‖_F² ≤ D(ρ ‖ σ) - D(𝒩(ρ) ‖ 𝒩(σ))` (distinct from JRSWW 2018's
    `ρ`-independent universal integral recovery channel).
(3) Commuting rigidity of rotated Petz maps (`ℛ^{[t]}(𝒩(ρ)) = ℛ^{[0]}(𝒩(ρ))` for all `t ∈ ℝ`).
(4) Complementary-channel Stinespring duality, trace preservation, and density-matrix preservation.
(5) Knill–Laflamme leakage identity & Frobenius upper bound on code subspaces (`P * ρ * P = ρ`),
    and quantitative Bény–Oreshkov leakage-vs-recovery trade-off for diagonal KL spectra
    `c a ≥ c₀ > 0`, `∑ c a = 1`.
(6) Explicit dephasing complementary-channel witness separating `aqecCohState r` and `aqecDiagRef q`
    (`0 < r ≤ 1`, `0 < q < 1`, `q ≠ 1/2`, `0 < p < 1`). -/
theorem mixed_state_jrsww_pinsker_and_beny_oreshkov :
    (∀ {n : Type} [Fintype n] [DecidableEq n]
        (ρ σ : Matrix n n ℂ)
        (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ),
        aqecIsFullRankPos ρ hρ.1 → aqecIsFullRankPos σ hσ.1 →
        (1 / 2 : ℝ) * aqecFrobNormSq (ρ - σ) ≤ aqecQRelEntropy ρ σ hρ.1 hσ.1 ∧
        (aqecQRelEntropy ρ σ hρ.1 hσ.1 = 0 → ρ = σ)) ∧
    (∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
        (V : Matrix m n ℂ) (ρ σ : Matrix n n ℂ),
        aqecIsIsometry V →
        ∀ (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ),
        aqecIsFullRankPos ρ hρ.1 → aqecIsFullRankPos σ hσ.1 →
        ∀ (hVρ : (V * ρ * V.conjTranspose).IsHermitian)
        (hVσ : (V * σ * V.conjTranspose).IsHermitian),
        aqecQRelEntropy (V * ρ * V.conjTranspose) (V * σ * V.conjTranspose) hVρ hVσ =
          aqecQRelEntropy ρ σ hρ.1 hσ.1 ∧
        aqecFrobNormSq (V * ρ * V.conjTranspose - V * σ * V.conjTranspose) =
          aqecFrobNormSq (ρ - σ) ∧
        (1 / 2 : ℝ) * aqecFrobNormSq (V * ρ * V.conjTranspose - V * σ * V.conjTranspose) ≤
          aqecQRelEntropy (V * ρ * V.conjTranspose) (V * σ * V.conjTranspose) hVρ hVσ) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ),
        aqecIsCPTP K →
        ∀ (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ),
        aqecIsFullRankPos ρ hρ.1 → aqecIsFullRankPos σ hσ.1 →
        ∀ (hNρ : aqecIsDensityMatrix (aqecKrausApply K ρ))
        (hNσ : aqecIsDensityMatrix (aqecKrausApply K σ)),
        aqecIsFullRankPos (aqecKrausApply K ρ) hNρ.1 →
        aqecIsFullRankPos (aqecKrausApply K σ) hNσ.1 →
        ∃ t₀ : ℝ,
          (1 / 2 : ℝ) * aqecFrobDistSq
            (rotatedPetzMap K σ hσ.1 hNσ.1 t₀ (aqecKrausApply K ρ)) ρ ≤
            aqecQRelEntropy ρ σ hρ.1 hσ.1 -
              aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ),
        aqecIsCPTP K → ∀ (hσ : σ.IsHermitian), aqecIsFullRankPos σ hσ →
        ∀ (hNσ : (aqecKrausApply K σ).IsHermitian),
        aqecIsFullRankPos (aqecKrausApply K σ) hNσ →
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
        0 < (1 / 2 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2) :=
  ⟨target_58.1, target_58.2.2, qte7_single_angle_jrsww_pinsker,
   target_68.2.2.2.2.2.2.2.1, target_68.1, target_68.2.1,
   target_68.2.2.1, target_68.2.2.2.1⟩

/-- **Theorem 3.3 (Non-Commuting JLMS Channel Realization, Phase Boundary, Exact Qubit Erasure Petz Recovery & Finite-`N` Approximate Eastin–Knill):**
(1) CPTP Stinespring isometry, partial-trace channel representation, adjoint duality, unitality,
    universal Umegaki decomposition `D(ρ ‖ σ) = E_mod(ρ, σ) - S(ρ)`, and exact realization of
    `jlmsCoherenceDefect r p`, `jlmsModDefect q p`, and `jlmsTotalDefect r q p` as the true
    quantum modular-energy and Umegaki relative-entropy defects of the CPTP dephasing
    (`aqecDephaseKraus p`) and depolarizing (`aqecDepolKraus p`) channels on non-commuting
    density matrices `aqecCohState r` and `aqecDiagRef q` (`0 < r ≤ 1`, `0 < q < 1`, `q ≠ 1/2`,
    `0 < p ≤ 1`).
(2) Non-commuting JLMS phase diagram: global `2×` coherence dominance (`1/4 ≤ q ≤ 3/4`,
    `0 < p ≤ 1`), exact critical crossover `∃ p_c ∈ (0, 1)` with `jlmsCoherenceFrac 1 q p_c = 1/2`
    whenever `0 < q < 1` and `q(1 - q) < 1/16`, certified `50/9×` dominance at `q = 3/4`, and
    unbounded multiplicative non-commuting separation (`∀ p ∈ (0, 1], M > 0, ∃ q ∈ (1/2, 1)`).
(3) Exact Petz recovery of the CPTP qubit erasure channel `aqecErasureKraus p_e` (`0 < p_e < 1`):
    `ℛ_{σ,ℰ}(ℰ(ρ)) = (1 - p_e) ρ + p_e σ` and `‖ℛ_{σ,ℰ}(ℰ(ρ)) - ρ‖_F² = p_e² ‖σ - ρ‖_F²`.
(4) Finite-`N` `U(1)`-covariant Approximate Eastin–Knill theorem (`1 ≤ N`,
    `aqecIsU1CovariantCode V T_L T_phys`): local-charge sum rule, pigeonhole site `j₀ : Fin N`
    with `ΔQ / N ≤ |Δ⟨T_{phys, j₀}⟩|`, and for any CPTP channel `K`, `M_loc > 0`, and environment
    observable `E_env` with `‖E_env‖_F² ≤ M_loc²` satisfying
    `∀ σ, Re Tr(E_env 𝒩^c(σ)) = Re Tr(T_{phys, j₀} σ)`, the inverse-quadratic complementary-channel
    Frobenius leakage lower bound `(ΔQ / (N * M_loc))² ≤ ‖𝒩^c(Vρ₁V†) - 𝒩^c(Vρ₂V†)‖_F²`
    (and strict distinguishability whenever `0 < ΔQ`). -/
theorem noncommuting_jlms_erasure_and_approx_eastin_knill :
    ((∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ),
        aqecIsCPTP K →
        aqecIsIsometry (aqecStinespring K) ∧
        (∀ ρ : Matrix n n ℂ,
          aqecPartialTraceB (aqecStinespring K * ρ * (aqecStinespring K).conjTranspose) =
            aqecKrausApply K ρ) ∧
        (∀ ρ : Matrix n n ℂ, (aqecKrausApply K ρ).trace = ρ.trace) ∧
        (∀ ρ : Matrix n n ℂ, aqecIsDensityMatrix ρ → aqecIsDensityMatrix (aqecKrausApply K ρ)) ∧
        (∀ (X : Matrix n n ℂ) (Y : Matrix m m ℂ),
          (aqecKrausApply K X * Y).trace = (X * aqecKrausAdjoint K Y).trace) ∧
        aqecKrausAdjoint K 1 = 1) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n]
        (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian),
        aqecQRelEntropy ρ σ hρ hσ = aqecModEnergy ρ σ hσ - aqecVnEntropy ρ hρ) ∧
      (∀ (r q p : ℝ), 0 < r → r ≤ 1 → 0 < q → q < 1 → q ≠ 1 / 2 → 0 < p → p ≤ 1 →
        aqecCohState r * aqecDiagRef q ≠ aqecDiagRef q * aqecCohState r ∧
        aqecIsCPTP (aqecDephaseKraus p) ∧
        aqecIsCPTP (aqecDepolKraus p) ∧
        (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
          aqecKrausApply (aqecDephaseKraus p) X = aqecDephaseChannel p X ∧
          aqecKrausApply (aqecDepolKraus p) X = aqecDepolChannel p X) ∧
        ∃ (hρ : aqecIsDensityMatrix (aqecCohState r))
          (hσ : aqecIsDensityMatrix (aqecDiagRef q))
          (hDρ : aqecIsDensityMatrix (aqecDephaseChannel p (aqecCohState r)))
          (hDσ : aqecIsDensityMatrix (aqecDephaseChannel p (aqecDiagRef q)))
          (hNρ : aqecIsDensityMatrix (aqecDepolChannel p (aqecCohState r)))
          (hNσ : aqecIsDensityMatrix (aqecDepolChannel p (aqecDiagRef q))),
          (aqecModEnergy (aqecCohState r) (aqecDiagRef q) hσ.1 -
            aqecModEnergy (aqecDephaseChannel p (aqecCohState r))
              (aqecDephaseChannel p (aqecDiagRef q)) hDσ.1 = 0) ∧
          (aqecQRelEntropy (aqecCohState r) (aqecDiagRef q) hρ.1 hσ.1 -
            aqecQRelEntropy (aqecDephaseChannel p (aqecCohState r))
              (aqecDephaseChannel p (aqecDiagRef q)) hDρ.1 hDσ.1 = jlmsCoherenceDefect r p) ∧
          (aqecModEnergy (aqecCohState r) (aqecDiagRef q) hσ.1 -
            aqecModEnergy (aqecDepolChannel p (aqecCohState r))
              (aqecDepolChannel p (aqecDiagRef q)) hNσ.1 = jlmsModDefect q p) ∧
          (aqecQRelEntropy (aqecCohState r) (aqecDiagRef q) hρ.1 hσ.1 -
            aqecQRelEntropy (aqecDepolChannel p (aqecCohState r))
              (aqecDepolChannel p (aqecDiagRef q)) hNρ.1 hNσ.1 = jlmsTotalDefect r q p) ∧
          0 ≤ jlmsModDefect q p ∧
          0 < jlmsCoherenceDefect r p ∧
          0 < jlmsTotalDefect r q p)) ∧
    ((∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
        2 * jlmsModDefect q p < jlmsTotalDefect 1 q p ∧
        (1 / 2 : ℝ) < jlmsCoherenceFrac 1 q p) ∧
      (∀ (q : ℝ), 0 < q → q < 1 → q * (1 - q) < 1 / 16 →
        jlmsCoherenceDefect 1 1 < jlmsModDefect q 1 ∧
        (∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ jlmsModDefect q p₀ < jlmsCoherenceDefect 1 p₀) ∧
        (∃ p_c : ℝ, 0 < p_c ∧ p_c < 1 ∧
          jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c ∧
          jlmsCoherenceFrac 1 q p_c = 1 / 2)) ∧
      ((50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 10) < jlmsTotalDefect 1 (3 / 4) (1 / 10) ∧
       (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 5) < jlmsTotalDefect 1 (3 / 4) (1 / 5) ∧
       (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 4) < jlmsTotalDefect 1 (3 / 4) (1 / 4) ∧
       (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 2) < jlmsTotalDefect 1 (3 / 4) (1 / 2) ∧
       (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (3 / 4) < jlmsTotalDefect 1 (3 / 4) (3 / 4)) ∧
      (∀ (p M : ℝ), 0 < p → p ≤ 1 → 0 < M →
        ∃ q : ℝ, 1 / 2 < q ∧ q < 1 ∧
          M * jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
          M * jlmsModDefect q p < jlmsTotalDefect 1 q p)) ∧
    (∀ (p_e : ℝ), 0 < p_e → p_e < 1 →
        aqecIsCPTP (aqecErasureKraus p_e) ∧
        (∀ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
           aqecIsDensityMatrix ρ → ∀ (hσ : aqecIsDensityMatrix σ),
           aqecIsFullRankPos σ hσ.1 →
           ∀ (hEσ : (aqecKrausApply (aqecErasureKraus p_e) σ).IsHermitian),
          petzRecoveryMap (aqecErasureKraus p_e) σ hσ.1 hEσ
            (aqecKrausApply (aqecErasureKraus p_e) ρ) =
            ((1 - p_e : ℝ) : ℂ) • ρ + (p_e : ℂ) • σ ∧
          aqecFrobDistSq
            (petzRecoveryMap (aqecErasureKraus p_e) σ hσ.1 hEσ
              (aqecKrausApply (aqecErasureKraus p_e) ρ)) ρ =
            p_e ^ 2 * aqecFrobDistSq σ ρ)) ∧
    (∀ {m d : Type} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
        {N : ℕ}, 1 ≤ N →
        ∀ (V : Matrix m d ℂ) (T_L : Matrix d d ℂ) (T_phys : Fin N → Matrix m m ℂ)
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
                aqecCompChannel K (V * ρ₂ * V.conjTranspose)))) :=
  ⟨target_53,
   ⟨fun q p hq1 hq2 hp0 hp1 =>
      ⟨target_68.2.2.2.2.1 q p hq1 hq2 hp0 hp1, (target_55.1 q p hq1 hq2 hp0 hp1).2⟩,
    target_55.2.1,
    target_68.2.2.2.2.2.1,
    target_68.2.2.2.2.2.2.1⟩,
   target_56.1,
   target_69.2.2.2.2.1⟩

/-- **Theorem 4.1 (Sharp Non-Asymptotic Quadratic Non-Planar BPT Wiring Walls & Conditional Refutation of Naive `L² + E²`):**
(1) For any `CSSCode (Fin L × Fin L) mx mz` (`1 ≤ L`, `1 ≤ r`, `1 ≤ d`, `HasDistanceAtLeast C d`,
    `IsGridEmbedded C r L_edges`):
    - Quadratic non-planar BPT wall: `k d² ≤ 320 r⁴ L² + 4 E_cross d²`.
    - Single-qubit super-planar distance wall: `1 ≤ k → d ≤ 4 r L + 2 E_cross` (forcing `0 < E_cross`
      and `d - 4 r L ≤ 2 E_cross` whenever `4 r L < d`).
    - Super-planar coupler forcing: `320 r⁴ L² < k d² → 0 < E_cross ∧ k d² - 320 r⁴ L² ≤ 4 E_cross d²`.
    - Deep super-planar regime (`2 · 320 r⁴ L² ≤ k d²`): `k ≤ 8 E_cross`, and if `8 r L ≤ d` and `1 ≤ k`,
      `k d ≤ 32 E_cross²`.
(2) **Conditional Asymptotic Refutation of the Naive `M (r⁴ L² + E_cross²)` Bound:** Any constant-weight
    (`IsLDPC C w q`) good qLDPC code (`k ≥ α L²`, `d ≥ β L²`, `α, β > 0`) on `Fin L × Fin L` with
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

/-- **Theorem 4.2 (2D/3D Non-Planar BPT, Interaction-Graph CSS Separator & Cheeger Expansion, Coupler Phase Transition & Efficiency Ceiling):**
(1) 2D planar BPT limit (`k d² ≤ 320 r⁴ L²`) and linear non-planar BPT (`k d ≤ 20 r² L² + 2 d E_cross`).
(2) Interaction-graph CSS vertex-separator decoupling, edge-cut logical capacity bound, and Cheeger
    edge-expansion lower bound: for any `CSSCode V mx mz`, interaction graph `E` satisfying
    `SupportsCSSChecks C E`, and bipartition `A₀ ∪ B₀ = univ`, `Disjoint A₀ B₀`, the cut-incident
    subset `S_cut ⊆ A₀` is a genuine vertex separator `IsVertexSeparator E (A₀ \ S_cut) B₀ S_cut`
    decoupling every `HX` and `HZ` check between `A₀ \ S_cut` and `B₀`, satisfies
    `|S_cut| ≤ |edgeCut E A₀|`, bounds `cssLogicalDimZ C ≤ |edgeCut E A₀|` whenever `A₀ \ S_cut`
    is `X`-correctable and `B₀` is `Z`-correctable, and obeys `h c |V| ≤ |edgeCut E A₀|` under
    `HasEdgeExpansion E h` and balancedness `c |V| ≤ |A₀|, |B₀|`.
(3) 3D non-planar BPT bound on `Fin L × Fin L × Fin L` (`s³ < d`, `s + r ≤ 2 L`).
(4) Sharp coupler phase transition: constant-rate (`k ≥ α L²`), growing-distance (`d → ∞`) CSS
    families on 2D grids cannot have `E_cross / L² → 0`.
(5) Max-coupler-length trade-off (`k d² ≤ 320 max(r, R_long)⁴ L²`) and coupler-efficiency ceiling
    at `d ≤ L` (`couplerEfficiency k d L² E_cross ≤ (20 r² + 1) d`). -/
theorem nonplanar_3d_expander_and_coupler_phase_transition :
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        (IsGridEmbedded C r ∅ → cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
        (IsGridEmbedded C r L_edges →
          cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card)) ∧
    (∀ {V mx mz : Type} [Fintype V] [DecidableEq V]
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode V mx mz) (E : Finset (V × V)) (A₀ B₀ : Finset V),
        SupportsCSSChecks C E →
        A₀ ∪ B₀ = Finset.univ → Disjoint A₀ B₀ →
        let S_cut := (edgeCut E A₀).image Prod.fst ∩ A₀ ∪ (edgeCut E A₀).image Prod.snd ∩ A₀
        IsVertexSeparator E (A₀ \ S_cut) B₀ S_cut ∧
        (∀ (i : mx) (p q : V), p ∈ A₀ \ S_cut → q ∈ B₀ → ¬ (C.HX i p ≠ 0 ∧ C.HX i q ≠ 0)) ∧
        (∀ (i : mz) (p q : V), p ∈ A₀ \ S_cut → q ∈ B₀ → ¬ (C.HZ i p ≠ 0 ∧ C.HZ i q ≠ 0)) ∧
        S_cut.card ≤ (edgeCut E A₀).card ∧
        (IsXCorrectable C (A₀ \ S_cut) → IsZCorrectable C B₀ →
          cssLogicalDimZ C ≤ (edgeCut E A₀).card) ∧
        (∀ (h c : ℝ), 0 ≤ h → 0 ≤ c →
          HasEdgeExpansion E h →
          c * ((Fintype.card V : ℕ) : ℝ) ≤ ((A₀.card : ℕ) : ℝ) →
          c * ((Fintype.card V : ℕ) : ℝ) ≤ ((B₀.card : ℕ) : ℝ) →
          h * c * ((Fintype.card V : ℕ) : ℝ) ≤ (((edgeCut E A₀).card : ℕ) : ℝ))) ∧
    (∀ {L r d s : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L × Fin L) × (Fin L × Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d → 1 ≤ s →
        s ^ 3 < d → s + r ≤ 2 * L →
        HasDistanceAtLeast C d →
        IsGrid3DEmbedded C r L_edges →
        cssLogicalDimZ C * (s + r) ≤ 24 * r * (L ^ 3) + 2 * (s + r) * L_edges.card) ∧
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
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d → d ≤ L →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        couplerEfficiency (cssLogicalDimZ C) d (L * L) L_edges.card ≤
          (20 * ((r : ℕ) : ℝ) ^ 2 + 1) * ((d : ℕ) : ℝ)) :=
  ⟨target_74.1,
   fun C E A₀ B₀ hsup hcover hdisj =>
     let hsep := edgeCut_vertex_separator_and_decoupling C E A₀ B₀ hsup hcover hdisj
     let hcap := target_71.1 C E A₀ B₀ hsup hcover hdisj
     ⟨hsep.1, hsep.2.1, hsep.2.2, hcap.1, hcap.2.1, hcap.2.2⟩,
   target_74.2.1,
   target_74.2.2.2.1,
   target_74.2.2.2.2.1,
   target_74.2.2.2.2.2.2.1⟩

/-- **Theorem 4.3 (Bounded-Weight Circulant / Quasi-Cyclic Lifted-Product CSS Codes, Explicit Super-Planar `SimplexHGP` Family & Exact `Θ(n)` Coupler-Ceiling Tightness):**
(1a) Binary circulant group-algebra Bivariate-Bicycle CSS codes with constant-weight `IsLDPC` (`|S| + |T|`, `max |S| |T|`).
(1b) Quasi-cyclic block-circulant CSS codes with constant-weight `IsLDPC` independent of lift size `ℓ`.
(1c) Lifted hypergraph-product (HGP) CSS codes of binary circulants with constant-weight `IsLDPC`.
(2) Explicit super-planar infinite `SimplexHGP` CSS code family (`r ≥ 2`):
    `HGP(simplexH r, simplexH r)` has `n ≤ 2 · 4^r`, exact logical dimension `k = r²`,
    distance `d ≥ 2^(r - 1)`, and `r² · n ≤ 8 k d²` (proving `k d² / n ≥ r² / 8 → ∞`,
    breaking every 2D planar BPT constant without external family assumptions).
(3) Bounded-weight (`IsLDPC`) super-planar HGP theorem breaking `320 r_loc⁴ n_phys` whenever
    `1 ≤ r_loc`, `0 < α`, `0 < β`, `|m₁| ≤ |n₁|`, `|m₂| ≤ |n₂|`, `|n₁| = |n₂|`,
    `α |n₁| ≤ classicalDim H₁`, `α |n₂| ≤ classicalDim H₂`, `β |n₁| ≤ d`, and
    `1280 r_loc⁴ < α² β² n_phys`.
(4) Universal `O(n)` embedding upper bound (`E_cross ≤ 2 w q L²`) for any `IsLDPC C w q` code
    on `Fin L × Fin L`, and exact `Θ(n)` coupler-ceiling tightness matching Theorem 4.1
    (`(α/8) L² ≤ E_cross ≤ 2 w q L²`). -/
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
    (∀ (r : ℕ), 2 ≤ r →
        ∃ (orth : hgpHX (simplexH r) (simplexH r) * (hgpHZ (simplexH r) (simplexH r)).transpose = 0),
          let C_r : CSSCode (SimplexHGPQubits r)
              ((Fin r ⊕ SimplexExtraIdx r) × SimplexExtraIdx r)
              (SimplexExtraIdx r × (Fin r ⊕ SimplexExtraIdx r)) :=
            ⟨hgpHX (simplexH r) (simplexH r), hgpHZ (simplexH r) (simplexH r), orth⟩
          Fintype.card (SimplexHGPQubits r) ≤ 2 * 4 ^ r ∧
          cssLogicalDimZ C_r = r ^ 2 ∧
          HasDistanceAtLeast C_r (2 ^ (r - 1)) ∧
          r ^ 2 * Fintype.card (SimplexHGPQubits r) ≤ 8 * cssLogicalDimZ C_r * (2 ^ (r - 1)) ^ 2) ∧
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
  ⟨target_76.1, target_76.2.1, target_76.2.2.1, target_64.2.1,
   target_76.2.2.2.1, target_76.2.2.2.2.1, target_76.2.2.2.2.2⟩

end QTEQECLimits
