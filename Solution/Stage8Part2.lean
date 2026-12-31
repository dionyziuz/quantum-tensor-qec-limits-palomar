module

public import Solution.Stage8Part1

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

@[expose] public section

namespace QTEQECLimits

open scoped BigOperators ComplexOrder Matrix

lemma c23_ax_dim_ctrl {n mx mz : Type} [Fintype n] [DecidableEq n]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : cssLogicalDimZ C = cssLogicalDimZ C := rfl

lemma c27_inspect_64 : True := by
  have h64 := @c16_target_64_bridge
  trace_state
  trivial

lemma c27_inspect_66 : True := by
  have h66 := @c15_target_66_bridge
  trace_state
  trivial

lemma c30_verify_preloaded_targets :
    c15_typeOf (@c15_target_62_bridge) ∧
    c15_typeOf (@c15_target_63_bridge) ∧
    c15_typeOf c15_target_65_bridge :=
  ⟨@target_62, @target_63, target_65⟩

lemma c33_all_five_bridges_ready :
    c15_typeOf (@c15_target_62_bridge) ∧
    c15_typeOf (@c15_target_63_bridge) ∧
    c15_typeOf c16_target_64_bridge ∧
    c15_typeOf c15_target_65_bridge ∧
    c15_typeOf c15_target_66_bridge :=
  ⟨@c15_target_62_bridge, @c15_target_63_bridge, c16_target_64_bridge,
    c15_target_65_bridge, c15_target_66_bridge⟩

lemma c37_verbatim_targets_witness :
    (∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      (∀ (d : ℕ) (A : Finset n),
        HasDistanceAtLeast C d → A.card < d →
        IsCorrectable C A ∧
        logicalSupportDimZ C A = 0 ∧
        logicalSupportDimX C A = 0 ∧
        (∀ v : n → ZMod 2, v ∈ binKer C.HZ → ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0) ∧
        (∀ u : n → ZMod 2, u ∈ binKer C.HX → ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0)) ∧
      (∀ (A B C_sep : Finset n),
        A ∪ B ∪ C_sep = Finset.univ →
        IsXCorrectable C A → IsZCorrectable C B →
        cssLogicalDimZ C ≤ C_sep.card) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (parts : ι → Finset n),
        (∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s)) →
        (∀ r : ι, IsCorrectable C (parts r)) →
        (∀ (i : mx) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HX i j ≠ 0) ∧ (∃ j ∈ parts s, C.HX i j ≠ 0))) →
        (∀ (i : mz) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HZ i j ≠ 0) ∧ (∃ j ∈ parts s, C.HZ i j ≠ 0))) →
        IsCorrectable C (Finset.univ.biUnion parts)) ∧
      (∀ (A B : Finset n),
        Disjoint A B →
        IsCorrectable C A → IsCorrectable C B →
        (∀ (i : mx), (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A ∪ B) →
        (∀ (i : mz), (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A ∪ B) →
        IsCorrectable C (A ∪ B))) ∧
    (∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      (IsGridEmbedded C r ∅ →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) ∧
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
      (∀ (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card ∧
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤
          20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
            2 * ((L_edges.card : ℕ) : ℝ) ∧
        (20 * r ^ 2 * (L * L) < cssLogicalDimZ C * d →
          0 < L_edges.card ∧
          cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * d * L_edges.card))) ∧
    ((∀ {m₁ n₁ m₂ n₂ : Type}
      [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
      [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
      (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) (d : ℕ),
      binKer H₁.transpose = ⊥ → binKer H₂.transpose = ⊥ →
      HasClassicalDist H₁ d → HasClassicalDist H₂ d →
      ∃ (orth : hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0),
        let C : CSSCode ((n₁ × n₂) ⊕ (m₁ × m₂)) (n₁ × m₂) (m₁ × n₂) :=
          { HX := hgpHX H₁ H₂, HZ := hgpHZ H₁ H₂, orth := orth }
        HasDistanceAtLeast C d ∧
        cssLogicalDimZ C = classicalDim H₁ * classicalDim H₂ ∧
        ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
          Fintype.card m₁ ≤ Fintype.card n₁ →
          Fintype.card m₂ ≤ Fintype.card n₂ →
          Fintype.card n₁ = Fintype.card n₂ →
          α * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((classicalDim H₁ : ℕ) : ℝ) →
          α * ((Fintype.card n₂ : ℕ) : ℝ) ≤ ((classicalDim H₂ : ℕ) : ℝ) →
          β * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
          let n_phys := Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂))
          (α ^ 2 / 2 : ℝ) * ((n_phys : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) ∧
          (α ^ 2 * β ^ 2 / 4 : ℝ) * ((n_phys : ℕ) : ℝ) ^ 2 ≤
            ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2) ∧
    (∀ (r : ℕ), 2 ≤ r →
      ∃ (orth : hgpHX (simplexH r) (simplexH r) * (hgpHZ (simplexH r) (simplexH r)).transpose = 0),
        let C_r : CSSCode (SimplexHGPQubits r)
            ((Fin r ⊕ SimplexExtraIdx r) × SimplexExtraIdx r)
            (SimplexExtraIdx r × (Fin r ⊕ SimplexExtraIdx r)) :=
          { HX := hgpHX (simplexH r) (simplexH r),
            HZ := hgpHZ (simplexH r) (simplexH r),
            orth := orth }
        Fintype.card (SimplexHGPQubits r) ≤ 2 * 4 ^ r ∧
        cssLogicalDimZ C_r = r ^ 2 ∧
        HasDistanceAtLeast C_r (2 ^ (r - 1)) ∧
        r ^ 2 * Fintype.card (SimplexHGPQubits r) ≤
          8 * cssLogicalDimZ C_r * (2 ^ (r - 1)) ^ 2) ∧
    (∀ {L r_loc d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz)
      (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
      (c₀ c₁ : ℝ),
      1 ≤ L → 1 ≤ r_loc → 1 ≤ d → 0 < c₀ → 0 < c₁ →
      HasDistanceAtLeast C d →
      IsGridEmbedded C r_loc L_edges →
      c₀ * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
      c₁ * ((L : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
      40 * ((r_loc : ℕ) : ℝ) ^ 2 ≤ c₀ * c₁ * ((L : ℕ) : ℝ) →
      (1 / 4 : ℝ) * ((cssLogicalDimZ C : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) ∧
      (c₀ / 4 : ℝ) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ))) ∧
    ((bptPlanarCap 105 10 = (21 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) = (221 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 10) = (421 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 5) = (861 / 20 : ℝ)) ∧
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 10) = (29 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 5) = (57 : ℝ)) ∧
    (bptPlanarCap 288 18 = (8 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 10) = (512 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 5) = (1034 / 9 : ℝ)) ∧
    (bptPlanarCap 500 22 = (125 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) = (6175 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 10) = (12225 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 5) = (24325 / 121 : ℝ)) ∧
    (bptPlanarCap 784 28 = (1 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) = (79 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 10) = (157 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 5) = (313 : ℝ)) ∧
    (bptPlanarCap 1000 31 = (1000 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20) = (97100 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 10) = (193200 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 5) = (385400 / 961 : ℝ)) ∧
    (12 * 12 ^ 2 = 1728 ∧ 144 < 1728 ∧
      bptNonPlanarCap 144 12 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 144 12 6 ∧
      ((6 : ℕ) : ℝ) / ((144 : ℕ) : ℝ) = (1 / 24 : ℝ) ∧ (1 / 24 : ℝ) < (1 / 20 : ℝ)) ∧
    (12 * 18 ^ 2 = 3888 ∧ 288 < 3888 ∧
      bptNonPlanarCap 288 18 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 288 18 6 ∧
      ((6 : ℕ) : ℝ) / ((288 : ℕ) : ℝ) = (1 / 48 : ℝ) ∧ (1 / 48 : ℝ) < (1 / 20 : ℝ)) ∧
    (10 * bptPlanarCap 105 10 < bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) ∧
      10 * bptPlanarCap 144 12 < bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) ∧
      10 * bptPlanarCap 288 18 < bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) ∧
      10 * bptPlanarCap 500 22 < bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) ∧
      10 * bptPlanarCap 784 28 < bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) ∧
      10 * bptPlanarCap 1000 31 < bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20))) ∧
    ((∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz) (A B C_sep : Finset n),
      A ∪ B ∪ C_sep = Finset.univ →
      IsXCorrectable C A → IsZCorrectable C B →
      cssLogicalDimZ C ≤ C_sep.card) ∧
    (∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz)
      (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      (IsGridEmbedded C r ∅ → cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
      (IsGridEmbedded C r L_edges → cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card)) ∧
    (∀ (r : ℕ), 2 ≤ r →
      ∃ (orth : hgpHX (simplexH r) (simplexH r) * (hgpHZ (simplexH r) (simplexH r)).transpose = 0),
        let C_r : CSSCode (SimplexHGPQubits r)
            ((Fin r ⊕ SimplexExtraIdx r) × SimplexExtraIdx r)
            (SimplexExtraIdx r × (Fin r ⊕ SimplexExtraIdx r)) :=
          ⟨hgpHX (simplexH r) (simplexH r), hgpHZ (simplexH r) (simplexH r), orth⟩
        cssLogicalDimZ C_r = r ^ 2 ∧
        HasDistanceAtLeast C_r (2 ^ (r - 1)) ∧
        r ^ 2 * Fintype.card (SimplexHGPQubits r) ≤ 8 * cssLogicalDimZ C_r * (2 ^ (r - 1)) ^ 2) ∧
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 5 < (12 : ℝ) ∧
      (12 : ℝ) ≤ bptNonPlanarCap 144 12 6 ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptPlanarCap 288 18 = (8 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 5 < (12 : ℝ) ∧
      (12 : ℝ) ≤ bptNonPlanarCap 288 18 6 ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ))) :=
  ⟨@c15_target_62_bridge, @c15_target_63_bridge, c16_target_64_bridge, c15_target_65_bridge, c15_target_66_bridge⟩

lemma c37_verbatim_62_63_65_witness :
    (∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      (∀ (d : ℕ) (A : Finset n),
        HasDistanceAtLeast C d → A.card < d →
        IsCorrectable C A ∧
        logicalSupportDimZ C A = 0 ∧
        logicalSupportDimX C A = 0 ∧
        (∀ v : n → ZMod 2, v ∈ binKer C.HZ → ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0) ∧
        (∀ u : n → ZMod 2, u ∈ binKer C.HX → ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0)) ∧
      (∀ (A B C_sep : Finset n),
        A ∪ B ∪ C_sep = Finset.univ →
        IsXCorrectable C A → IsZCorrectable C B →
        cssLogicalDimZ C ≤ C_sep.card) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (parts : ι → Finset n),
        (∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s)) →
        (∀ r : ι, IsCorrectable C (parts r)) →
        (∀ (i : mx) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HX i j ≠ 0) ∧ (∃ j ∈ parts s, C.HX i j ≠ 0))) →
        (∀ (i : mz) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HZ i j ≠ 0) ∧ (∃ j ∈ parts s, C.HZ i j ≠ 0))) →
        IsCorrectable C (Finset.univ.biUnion parts)) ∧
      (∀ (A B : Finset n),
        Disjoint A B →
        IsCorrectable C A → IsCorrectable C B →
        (∀ (i : mx), (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A ∪ B) →
        (∀ (i : mz), (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A ∪ B) →
        IsCorrectable C (A ∪ B))) ∧
    (∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      (IsGridEmbedded C r ∅ →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) ∧
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
      (∀ (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card ∧
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤
          20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
            2 * ((L_edges.card : ℕ) : ℝ) ∧
        (20 * r ^ 2 * (L * L) < cssLogicalDimZ C * d →
          0 < L_edges.card ∧
          cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * d * L_edges.card))) ∧
    ((bptPlanarCap 105 10 = (21 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) = (221 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 10) = (421 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 5) = (861 / 20 : ℝ)) ∧
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 10) = (29 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 5) = (57 : ℝ)) ∧
    (bptPlanarCap 288 18 = (8 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 10) = (512 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 5) = (1034 / 9 : ℝ)) ∧
    (bptPlanarCap 500 22 = (125 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) = (6175 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 10) = (12225 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 5) = (24325 / 121 : ℝ)) ∧
    (bptPlanarCap 784 28 = (1 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) = (79 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 10) = (157 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 5) = (313 : ℝ)) ∧
    (bptPlanarCap 1000 31 = (1000 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20) = (97100 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 10) = (193200 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 5) = (385400 / 961 : ℝ)) ∧
    (12 * 12 ^ 2 = 1728 ∧ 144 < 1728 ∧
      bptNonPlanarCap 144 12 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 144 12 6 ∧
      ((6 : ℕ) : ℝ) / ((144 : ℕ) : ℝ) = (1 / 24 : ℝ) ∧ (1 / 24 : ℝ) < (1 / 20 : ℝ)) ∧
    (12 * 18 ^ 2 = 3888 ∧ 288 < 3888 ∧
      bptNonPlanarCap 288 18 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 288 18 6 ∧
      ((6 : ℕ) : ℝ) / ((288 : ℕ) : ℝ) = (1 / 48 : ℝ) ∧ (1 / 48 : ℝ) < (1 / 20 : ℝ)) ∧
    (10 * bptPlanarCap 105 10 < bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) ∧
      10 * bptPlanarCap 144 12 < bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) ∧
      10 * bptPlanarCap 288 18 < bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) ∧
      10 * bptPlanarCap 500 22 < bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) ∧
      10 * bptPlanarCap 784 28 < bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) ∧
      10 * bptPlanarCap 1000 31 < bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20))) :=
  ⟨@c15_target_62_bridge, @c15_target_63_bridge, c15_target_65_bridge⟩

lemma c42_target_of_open_gap
    (h62 : c15_typeOf (@c15_target_62_bridge))
    (h63 : c15_typeOf (@c15_target_63_bridge))
    (h64 : c15_typeOf c16_target_64_bridge)
    (h65 : c15_typeOf c15_target_65_bridge)
    (h66 : c15_typeOf c15_target_66_bridge) :
    c15_typeOf (@target_62) ∧
    c15_typeOf (@target_63) ∧
    c15_typeOf c16_target_64_bridge ∧
    c15_typeOf target_65 ∧
    c15_typeOf c15_target_66_bridge :=
  ⟨h62, h63, h64, h65, h66⟩

lemma c42_toy_choice_free_bpt_cap :
    bptPlanarCap 105 10 = (21 / 20 : ℝ) := by
  unfold bptPlanarCap
  norm_num

lemma c42_rfl_dim {n mx mz : Type}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : cssLogicalDimZ C = cssLogicalDimZ C := rfl

theorem c42_test_64 : c15_typeOf c16_target_64_bridge := c16_target_64_bridge

lemma c43_preloaded_target_62_exact :
    ∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      (∀ (d : ℕ) (A : Finset n),
        HasDistanceAtLeast C d → A.card < d →
        IsCorrectable C A ∧
        logicalSupportDimZ C A = 0 ∧
        logicalSupportDimX C A = 0 ∧
        (∀ v : n → ZMod 2, v ∈ binKer C.HZ → ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0) ∧
        (∀ u : n → ZMod 2, u ∈ binKer C.HX → ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0)) ∧
      (∀ (A B C_sep : Finset n),
        A ∪ B ∪ C_sep = Finset.univ →
        IsXCorrectable C A → IsZCorrectable C B →
        cssLogicalDimZ C ≤ C_sep.card) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (parts : ι → Finset n),
        (∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s)) →
        (∀ r : ι, IsCorrectable C (parts r)) →
        (∀ (i : mx) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HX i j ≠ 0) ∧ (∃ j ∈ parts s, C.HX i j ≠ 0))) →
        (∀ (i : mz) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HZ i j ≠ 0) ∧ (∃ j ∈ parts s, C.HZ i j ≠ 0))) →
        IsCorrectable C (Finset.univ.biUnion parts)) ∧
      (∀ (A B : Finset n),
        Disjoint A B →
        IsCorrectable C A → IsCorrectable C B →
        (∀ (i : mx), (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A ∪ B) →
        (∀ (i : mz), (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A ∪ B) →
        IsCorrectable C (A ∪ B)) :=
  @target_62

lemma c43_preloaded_target_63_exact :
    ∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      (IsGridEmbedded C r ∅ →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) ∧
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
      (∀ (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card ∧
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤
          20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
            2 * ((L_edges.card : ℕ) : ℝ) ∧
        (20 * r ^ 2 * (L * L) < cssLogicalDimZ C * d →
          0 < L_edges.card ∧
          cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * d * L_edges.card)) :=
  @target_63

lemma c43_preloaded_target_65_exact :
    (bptPlanarCap 105 10 = (21 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) = (221 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 10) = (421 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 5) = (861 / 20 : ℝ)) ∧
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 10) = (29 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 5) = (57 : ℝ)) ∧
    (bptPlanarCap 288 18 = (8 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 10) = (512 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 5) = (1034 / 9 : ℝ)) ∧
    (bptPlanarCap 500 22 = (125 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) = (6175 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 10) = (12225 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 5) = (24325 / 121 : ℝ)) ∧
    (bptPlanarCap 784 28 = (1 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) = (79 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 10) = (157 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 5) = (313 : ℝ)) ∧
    (bptPlanarCap 1000 31 = (1000 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20) = (97100 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 10) = (193200 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 5) = (385400 / 961 : ℝ)) ∧
    (12 * 12 ^ 2 = 1728 ∧ 144 < 1728 ∧
      bptNonPlanarCap 144 12 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 144 12 6 ∧
      ((6 : ℕ) : ℝ) / ((144 : ℕ) : ℝ) = (1 / 24 : ℝ) ∧ (1 / 24 : ℝ) < (1 / 20 : ℝ)) ∧
    (12 * 18 ^ 2 = 3888 ∧ 288 < 3888 ∧
      bptNonPlanarCap 288 18 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 288 18 6 ∧
      ((6 : ℕ) : ℝ) / ((288 : ℕ) : ℝ) = (1 / 48 : ℝ) ∧ (1 / 48 : ℝ) < (1 / 20 : ℝ)) ∧
    (10 * bptPlanarCap 105 10 < bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) ∧
      10 * bptPlanarCap 144 12 < bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) ∧
      10 * bptPlanarCap 288 18 < bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) ∧
      10 * bptPlanarCap 500 22 < bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) ∧
      10 * bptPlanarCap 784 28 < bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) ∧
      10 * bptPlanarCap 1000 31 < bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20)) :=
  target_65

lemma c44_target_of_open_gap
    (h62 : c15_typeOf (@c15_target_62_bridge))
    (h63 : c15_typeOf (@c15_target_63_bridge))
    (h64 : c15_typeOf c16_target_64_bridge)
    (h65 : c15_typeOf c15_target_65_bridge)
    (h66 : c15_typeOf c15_target_66_bridge) :
    c15_typeOf (@c15_target_62_bridge) ∧
    c15_typeOf (@c15_target_63_bridge) ∧
    c15_typeOf c16_target_64_bridge ∧
    c15_typeOf c15_target_65_bridge ∧
    c15_typeOf c15_target_66_bridge :=
  ⟨h62, h63, h64, h65, h66⟩

lemma c47_type_rfl_bpt_real :
    (1 / 2 : ℝ) = (1 / 2 : ℝ) ∧ bptPlanarCap 144 12 = bptPlanarCap 144 12 :=
  ⟨rfl, rfl⟩

lemma s8_good_qldpc_coupler_wall
    {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (α β : ℝ)
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hα : 0 < α) (hβ : 0 < β)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges)
    (hk : α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ))
    (hdβ : β * ((L * L : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ))
    (hreg : 40 * ((r : ℕ) : ℝ) ^ 2 ≤ α * β * ((L * L : ℕ) : ℝ)) :
    (1 / 4 : ℝ) * ((cssLogicalDimZ C : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) ∧
    (α / 4) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) := by
  have h1 : cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card :=
    ((target_63 C hL hr hd hdist).2 L_edges hemb).1
  have h1R : ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ≤
      20 * ((r : ℕ) : ℝ) ^ 2 * ((L * L : ℕ) : ℝ) +
        2 * ((d : ℕ) : ℝ) * ((L_edges.card : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hLL_pos : (0 : ℝ) < ((L * L : ℕ) : ℝ) := by
    have : 0 < L * L := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < ((d : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hprod : (α * ((L * L : ℕ) : ℝ)) * (β * ((L * L : ℕ) : ℝ)) ≤
      ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) :=
    mul_le_mul hk hdβ (mul_nonneg hβ.le hLL_pos.le)
      (le_trans (mul_nonneg hα.le hLL_pos.le) hk)
  have h40 : 40 * ((r : ℕ) : ℝ) ^ 2 * ((L * L : ℕ) : ℝ) ≤
      (α * ((L * L : ℕ) : ℝ)) * (β * ((L * L : ℕ) : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hreg hLL_pos.le
    linarith
  have hhalf : (1 / 2 : ℝ) * (((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ)) ≤
      2 * ((d : ℕ) : ℝ) * ((L_edges.card : ℕ) : ℝ) := by
    linarith
  have hquarter : (1 / 4 : ℝ) * ((cssLogicalDimZ C : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) := by
    nlinarith
  exact ⟨hquarter, by linarith⟩

lemma s8_phase_transition_threshold
    {r : ℕ} {α : ℝ}
    {L_seq d_seq : ℕ → ℕ}
    {mx_seq mz_seq : ℕ → Type}
    [∀ m, Fintype (mx_seq m)] [∀ m, DecidableEq (mx_seq m)]
    [∀ m, Fintype (mz_seq m)] [∀ m, DecidableEq (mz_seq m)]
    (C_seq : ∀ m, CSSCode (Fin (L_seq m) × Fin (L_seq m)) (mx_seq m) (mz_seq m))
    (E_seq : ∀ m, Finset ((Fin (L_seq m) × Fin (L_seq m)) × (Fin (L_seq m) × Fin (L_seq m))))
    (hr : 1 ≤ r) (hα : 0 < α)
    (hL : ∀ m, 1 ≤ L_seq m) (hd : ∀ m, 1 ≤ d_seq m)
    (hdist : ∀ m, HasDistanceAtLeast (C_seq m) (d_seq m))
    (hemb : ∀ m, IsGridEmbedded (C_seq m) r (E_seq m))
    (hk : ∀ m, α * ((L_seq m * L_seq m : ℕ) : ℝ) ≤ ((cssLogicalDimZ (C_seq m) : ℕ) : ℝ))
    (hd_top : Filter.Tendsto (fun m => ((d_seq m : ℕ) : ℝ)) Filter.atTop Filter.atTop) :
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in Filter.atTop,
        α / 2 - ε ≤ ((E_seq m).card : ℝ) / ((L_seq m * L_seq m : ℕ) : ℝ)) ∧
    ¬ Filter.Tendsto
        (fun m => ((E_seq m).card : ℝ) / ((L_seq m * L_seq m : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
  have hpart1 : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in Filter.atTop,
        α / 2 - ε ≤ ((E_seq m).card : ℝ) / ((L_seq m * L_seq m : ℕ) : ℝ) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hd_top (10 * ((r : ℕ) : ℝ) ^ 2 / ε))
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
    have hbd := ((target_63 (C_seq m) (hL m) hr (hd m) (hdist m)).2 (E_seq m) (hemb m)).2.1
    have hn_pos : (0 : ℝ) < ((L_seq m * L_seq m : ℕ) : ℝ) := by
      have : 0 < L_seq m * L_seq m :=
        Nat.mul_pos (by have := hL m; omega) (by have := hL m; omega)
      exact_mod_cast this
    have hd_pos : (0 : ℝ) < ((d_seq m : ℕ) : ℝ) := by
      have : 0 < d_seq m := by have := hd m; omega
      exact_mod_cast this
    have hdm : 10 * ((r : ℕ) : ℝ) ^ 2 / ε ≤ ((d_seq m : ℕ) : ℝ) := hN m hm
    have h10 : 10 * ((r : ℕ) : ℝ) ^ 2 ≤ ((d_seq m : ℕ) : ℝ) * ε := by
      rwa [div_le_iff₀ hε] at hdm
    have h20div :
        20 * ((r : ℕ) : ℝ) ^ 2 * (((L_seq m * L_seq m : ℕ) : ℝ) / ((d_seq m : ℕ) : ℝ)) ≤
          2 * ε * ((L_seq m * L_seq m : ℕ) : ℝ) := by
      have hmul : 20 * ((r : ℕ) : ℝ) ^ 2 * ((L_seq m * L_seq m : ℕ) : ℝ) ≤
          2 * ε * ((L_seq m * L_seq m : ℕ) : ℝ) * ((d_seq m : ℕ) : ℝ) := by
        nlinarith
      rw [← mul_div_assoc, div_le_iff₀ hd_pos]
      exact hmul
    have hkm := hk m
    rw [le_div_iff₀ hn_pos]
    linarith
  refine ⟨hpart1, fun h0 => ?_⟩
  have hα4 : (0 : ℝ) < α / 4 := by linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hpart1 (α / 4) hα4)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h0 (α / 4) hα4
  let m := max N₁ N₂
  have hlo : α / 2 - α / 4 ≤ ((E_seq m).card : ℝ) / ((L_seq m * L_seq m : ℕ) : ℝ) :=
    hN₁ m (le_max_left N₁ N₂)
  have hhi : dist (((E_seq m).card : ℝ) / ((L_seq m * L_seq m : ℕ) : ℝ)) 0 < α / 4 :=
    hN₂ m (le_max_right N₁ N₂)
  rw [Real.dist_eq, sub_zero] at hhi
  have hhi' := (abs_lt.mp hhi).2
  linarith

lemma s8_superplanar_forces_nonplanar
    {r : ℕ}
    {L_seq d_seq : ℕ → ℕ}
    {mx_seq mz_seq : ℕ → Type}
    [∀ m, Fintype (mx_seq m)] [∀ m, DecidableEq (mx_seq m)]
    [∀ m, Fintype (mz_seq m)] [∀ m, DecidableEq (mz_seq m)]
    (C_seq : ∀ m, CSSCode (Fin (L_seq m) × Fin (L_seq m)) (mx_seq m) (mz_seq m))
    (E_seq : ∀ m, Finset ((Fin (L_seq m) × Fin (L_seq m)) × (Fin (L_seq m) × Fin (L_seq m))))
    (hr : 1 ≤ r)
    (hL : ∀ m, 1 ≤ L_seq m) (hd : ∀ m, 1 ≤ d_seq m)
    (hdist : ∀ m, HasDistanceAtLeast (C_seq m) (d_seq m))
    (hemb : ∀ m, IsGridEmbedded (C_seq m) r (E_seq m))
    (hsuper : Filter.Tendsto
      (fun m => (((cssLogicalDimZ (C_seq m) : ℕ) : ℝ) * ((d_seq m : ℕ) : ℝ) ^ 2) /
        ((L_seq m * L_seq m : ℕ) : ℝ))
      Filter.atTop Filter.atTop) :
    ∀ᶠ m in Filter.atTop, 0 < (E_seq m).card := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hsuper (320 * ((r : ℕ) : ℝ) ^ 4 + 1))
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
  by_contra hzero
  have hcard : (E_seq m).card = 0 := by omega
  have hempty : E_seq m = ∅ := Finset.card_eq_zero.mp hcard
  have hemb0 : IsGridEmbedded (C_seq m) r ∅ := by
    have := hemb m
    rwa [hempty] at this
  have hplan : cssLogicalDimZ (C_seq m) * (d_seq m) ^ 2 ≤
      320 * r ^ 4 * (L_seq m * L_seq m) :=
    ((target_63 (C_seq m) (hL m) hr (hd m) (hdist m)).1 hemb0).2
  have hplanR : ((cssLogicalDimZ (C_seq m) : ℕ) : ℝ) * ((d_seq m : ℕ) : ℝ) ^ 2 ≤
      320 * ((r : ℕ) : ℝ) ^ 4 * ((L_seq m * L_seq m : ℕ) : ℝ) := by
    exact_mod_cast hplan
  have hn_pos : (0 : ℝ) < ((L_seq m * L_seq m : ℕ) : ℝ) := by
    have : 0 < L_seq m * L_seq m :=
      Nat.mul_pos (by have := hL m; omega) (by have := hL m; omega)
    exact_mod_cast this
  have hdiv : (((cssLogicalDimZ (C_seq m) : ℕ) : ℝ) * ((d_seq m : ℕ) : ℝ) ^ 2) /
      ((L_seq m * L_seq m : ℕ) : ℝ) ≤ 320 * ((r : ℕ) : ℝ) ^ 4 := by
    rwa [div_le_iff₀ hn_pos]
  have hbig := hN m hm
  linarith

lemma s8_coupler_efficiency_nonplanar_bound
    {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d) (hdL : d ≤ L)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges) :
    ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 ≤
      (20 * ((r : ℕ) : ℝ) ^ 2 + 1) * ((d : ℕ) : ℝ) *
        (((L * L : ℕ) : ℝ) + ((L_edges.card : ℕ) : ℝ) ^ 2) := by
  have h1 : cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card :=
    ((target_63 C hL hr hd hdist).2 L_edges hemb).1
  have h1R : ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ≤
      20 * ((r : ℕ) : ℝ) ^ 2 * (((L : ℕ) : ℝ) * ((L : ℕ) : ℝ)) +
        2 * ((d : ℕ) : ℝ) * ((L_edges.card : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hd_nonneg : (0 : ℝ) ≤ ((d : ℕ) : ℝ) := by positivity
  have hdLR : ((d : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) := by exact_mod_cast hdL
  have hE_nonneg : (0 : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right h1R hd_nonneg
  have hcast : ((L * L : ℕ) : ℝ) = ((L : ℕ) : ℝ) * ((L : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  have hsq : (0 : ℝ) ≤ ((d : ℕ) : ℝ) * (((L : ℕ) : ℝ) - ((L_edges.card : ℕ) : ℝ)) ^ 2 :=
    mul_nonneg hd_nonneg (sq_nonneg _)
  have hdiff : (0 : ℝ) ≤ ((d : ℕ) : ℝ) * ((((L : ℕ) : ℝ) - ((d : ℕ) : ℝ)) * ((L_edges.card : ℕ) : ℝ)) :=
    mul_nonneg hd_nonneg (mul_nonneg (sub_nonneg.mpr hdLR) hE_nonneg)
  have hextra : (0 : ℝ) ≤ 20 * ((r : ℕ) : ℝ) ^ 2 * ((d : ℕ) : ℝ) * ((L_edges.card : ℕ) : ℝ) ^ 2 := by
    positivity
  linarith

lemma s8_2d_subdiameter_bound
    {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d) (hdL : d ≤ L)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges) :
    cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * L * L_edges.card := by
  have h1 : cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card :=
    ((target_63 C hL hr hd hdist).2 L_edges hemb).1
  have h2 : 2 * d * L_edges.card ≤ 2 * L * L_edges.card :=
    Nat.mul_le_mul_right L_edges.card (Nat.mul_le_mul_left 2 hdL)
  omega

lemma s8_bpt_capacity_ratio (n d eCross : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    bptNonPlanarCap n d eCross / bptPlanarCap n d =
      1 + 2 * (((eCross : ℕ) : ℝ) / ((n : ℕ) : ℝ)) * ((d : ℕ) : ℝ) ^ 2 := by
  unfold bptNonPlanarCap bptPlanarCap
  have hn0 : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd0 : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp [hn0, hd0]

lemma s8_bpt_capacity_unbounded_separation
    {n_seq d_seq e_seq : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c)
    (hn : ∀ m, 1 ≤ n_seq m)
    (hd : ∀ m, 1 ≤ d_seq m)
    (hfrac : ∀ m, c / ((d_seq m : ℕ) : ℝ) ≤ ((e_seq m : ℕ) : ℝ) / ((n_seq m : ℕ) : ℝ))
    (hd_top : Filter.Tendsto (fun m => ((d_seq m : ℕ) : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => bptNonPlanarCap (n_seq m) (d_seq m) (e_seq m) /
        bptPlanarCap (n_seq m) (d_seq m))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B => ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hd_top (B / (2 * c)))
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
  rw [s8_bpt_capacity_ratio (n_seq m) (d_seq m) (e_seq m) (hn m) (hd m)]
  have hd_pos : (0 : ℝ) < ((d_seq m : ℕ) : ℝ) := by
    have : 0 < d_seq m := by have := hd m; omega
    exact_mod_cast this
  have h2c : (0 : ℝ) < 2 * c := by linarith
  have hdm : B ≤ ((d_seq m : ℕ) : ℝ) * (2 * c) := by
    have := hN m hm
    rwa [div_le_iff₀ h2c] at this
  have hstep : c * ((d_seq m : ℕ) : ℝ) ≤
      (((e_seq m : ℕ) : ℝ) / ((n_seq m : ℕ) : ℝ)) * ((d_seq m : ℕ) : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hfrac m) (sq_nonneg ((d_seq m : ℕ) : ℝ))
    have hsimp : c / ((d_seq m : ℕ) : ℝ) * ((d_seq m : ℕ) : ℝ) ^ 2 = c * ((d_seq m : ℕ) : ℝ) := by
      field_simp [hd_pos.ne']
    linarith
  linarith

lemma s8_rt_bond_log_lower {α : Type} [DecidableEq α] (S : Finset α) (bondDim : α → ℕ)
    (hbond : ∀ e, 2 ≤ bondDim e) :
    ((S.card : ℕ) : ℝ) ≤ Real.log ((∏ e ∈ S, bondDim e : ℕ) : ℝ) / Real.log 2 := by
  have hpow : 2 ^ S.card ≤ ∏ e ∈ S, bondDim e := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp [ha, pow_succ']
      exact Nat.mul_le_mul (hbond a) ih
  have hpowR : (2 : ℝ) ^ S.card ≤ ((∏ e ∈ S, bondDim e : ℕ) : ℝ) := by
    exact_mod_cast hpow
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log ((2 : ℝ) ^ S.card) ≤ Real.log ((∏ e ∈ S, bondDim e : ℕ) : ℝ) :=
    Real.log_le_log hpow_pos hpowR
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ hlog2_pos).mpr hlog

lemma s8_grid_chebyshev_dist_symm {L : ℕ} (p q : Fin L × Fin L) :
    gridChebyshevDist p q = gridChebyshevDist q p := by
  unfold gridChebyshevDist
  omega

lemma s8_grid_embedded_max_coupler_length
    {L r : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hemb : IsGridEmbedded C r L_edges) :
    IsGridEmbedded C (max r (maxCouplerLength L_edges)) ∅ := by
  rcases hemb with ⟨hX, hZ⟩
  refine ⟨?_, ?_⟩
  · intro i p q hp hq
    left
    rcases hX i p q hp hq with hle | hpq | hqp
    · exact le_trans hle (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := fun e : (Fin L × Fin L) × (Fin L × Fin L) =>
        gridChebyshevDist e.1 e.2) hpq) (le_max_right _ _)
    · rw [s8_grid_chebyshev_dist_symm]
      exact le_trans (Finset.le_sup (f := fun e : (Fin L × Fin L) × (Fin L × Fin L) =>
        gridChebyshevDist e.1 e.2) hqp) (le_max_right _ _)
  · intro i p q hp hq
    left
    rcases hZ i p q hp hq with hle | hpq | hqp
    · exact le_trans hle (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := fun e : (Fin L × Fin L) × (Fin L × Fin L) =>
        gridChebyshevDist e.1 e.2) hpq) (le_max_right _ _)
    · rw [s8_grid_chebyshev_dist_symm]
      exact le_trans (Finset.le_sup (f := fun e : (Fin L × Fin L) × (Fin L × Fin L) =>
        gridChebyshevDist e.1 e.2) hqp) (le_max_right _ _)

lemma s8_max_coupler_length_tradeoff
    {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges) :
    cssLogicalDimZ C * d ^ 2 ≤ 320 * (max r (maxCouplerLength L_edges)) ^ 4 * (L * L) := by
  have hr' : 1 ≤ max r (maxCouplerLength L_edges) := le_trans hr (le_max_left _ _)
  have hemb' : IsGridEmbedded C (max r (maxCouplerLength L_edges)) ∅ :=
    s8_grid_embedded_max_coupler_length C L_edges hemb
  exact ((target_63 C hL hr' hd hdist).1 hemb').2

lemma s8_good_qldpc_max_coupler_length
    {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (α β : ℝ)
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hα : 0 < α) (hβ : 0 < β)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges)
    (hk : α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ))
    (hdβ : β * ((L * L : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ)) :
    α * β ^ 2 * ((L : ℕ) : ℝ) ^ 4 ≤
      320 * ((max r (maxCouplerLength L_edges) : ℕ) : ℝ) ^ 4 := by
  have h1 : cssLogicalDimZ C * d ^ 2 ≤
      320 * (max r (maxCouplerLength L_edges)) ^ 4 * (L * L) :=
    s8_max_coupler_length_tradeoff C L_edges hL hr hd hdist hemb
  have h1R : ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 ≤
      320 * ((max r (maxCouplerLength L_edges) : ℕ) : ℝ) ^ 4 * ((L * L : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hLL_pos : (0 : ℝ) < ((L * L : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (show 0 < L by omega) (show 0 < L by omega)
  have hd2 : (β * ((L * L : ℕ) : ℝ)) ^ 2 ≤ ((d : ℕ) : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hβ.le hLL_pos.le]
  have hkd2 : (α * ((L * L : ℕ) : ℝ)) * (β * ((L * L : ℕ) : ℝ)) ^ 2 ≤
      ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 :=
    mul_le_mul hk hd2 (sq_nonneg _) (le_trans (mul_nonneg hα.le hLL_pos.le) hk)
  have hcomb : (α * β ^ 2 * ((L : ℕ) : ℝ) ^ 4) * ((L * L : ℕ) : ℝ) ≤
      (320 * ((max r (maxCouplerLength L_edges) : ℕ) : ℝ) ^ 4) * ((L * L : ℕ) : ℝ) := by
    calc (α * β ^ 2 * ((L : ℕ) : ℝ) ^ 4) * ((L * L : ℕ) : ℝ)
        = (α * ((L * L : ℕ) : ℝ)) * (β * ((L * L : ℕ) : ℝ)) ^ 2 := by push_cast; ring
      _ ≤ ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 := hkd2
      _ ≤ (320 * ((max r (maxCouplerLength L_edges) : ℕ) : ℝ) ^ 4) * ((L * L : ℕ) : ℝ) := h1R
  exact le_of_mul_le_mul_right hcomb hLL_pos

lemma s8_superplanar_unbounded_coupler_length
    {r : ℕ}
    {L_seq d_seq : ℕ → ℕ}
    {mx_seq mz_seq : ℕ → Type}
    [∀ m, Fintype (mx_seq m)] [∀ m, DecidableEq (mx_seq m)]
    [∀ m, Fintype (mz_seq m)] [∀ m, DecidableEq (mz_seq m)]
    (C_seq : ∀ m, CSSCode (Fin (L_seq m) × Fin (L_seq m)) (mx_seq m) (mz_seq m))
    (E_seq : ∀ m, Finset ((Fin (L_seq m) × Fin (L_seq m)) × (Fin (L_seq m) × Fin (L_seq m))))
    (hr : 1 ≤ r)
    (hL : ∀ m, 1 ≤ L_seq m) (hd : ∀ m, 1 ≤ d_seq m)
    (hdist : ∀ m, HasDistanceAtLeast (C_seq m) (d_seq m))
    (hemb : ∀ m, IsGridEmbedded (C_seq m) r (E_seq m))
    (hsuper : Filter.Tendsto
      (fun m => (((cssLogicalDimZ (C_seq m) : ℕ) : ℝ) * ((d_seq m : ℕ) : ℝ) ^ 2) /
        ((L_seq m * L_seq m : ℕ) : ℝ))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m => maxCouplerLength (E_seq m)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun M => ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hsuper (320 * ((max r M : ℕ) : ℝ) ^ 4 + 1))
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
  by_contra hlt
  have hle : maxCouplerLength (E_seq m) ≤ M := by omega
  have hmax_le : max r (maxCouplerLength (E_seq m)) ≤ max r M := max_le_max_left r hle
  have hbd := s8_max_coupler_length_tradeoff (C_seq m) (E_seq m) (hL m) hr (hd m) (hdist m) (hemb m)
  have hpow : (max r (maxCouplerLength (E_seq m))) ^ 4 ≤ (max r M) ^ 4 :=
    Nat.pow_le_pow_left hmax_le 4
  have hbd2 : cssLogicalDimZ (C_seq m) * (d_seq m) ^ 2 ≤
      320 * (max r M) ^ 4 * (L_seq m * L_seq m) :=
    le_trans hbd (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 320 hpow))
  have hbdR : ((cssLogicalDimZ (C_seq m) : ℕ) : ℝ) * ((d_seq m : ℕ) : ℝ) ^ 2 ≤
      320 * ((max r M : ℕ) : ℝ) ^ 4 * ((L_seq m * L_seq m : ℕ) : ℝ) := by
    exact_mod_cast hbd2
  have hn_pos : (0 : ℝ) < ((L_seq m * L_seq m : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (show 0 < L_seq m by have := hL m; omega)
      (show 0 < L_seq m by have := hL m; omega)
  have hdiv : (((cssLogicalDimZ (C_seq m) : ℕ) : ℝ) * ((d_seq m : ℕ) : ℝ) ^ 2) /
      ((L_seq m * L_seq m : ℕ) : ℝ) ≤ 320 * ((max r M : ℕ) : ℝ) ^ 4 :=
    (div_le_iff₀ hn_pos).mpr hbdR
  have hbig := hN m hm
  linarith

lemma s8_bpt_capacity_ratio_ge_iff (n d eCross : ℕ) (γ : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    γ ≤ bptNonPlanarCap n d eCross / bptPlanarCap n d ↔
      criticalCouplerFraction d γ ≤ ((eCross : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by
  rw [s8_bpt_capacity_ratio n d eCross hn hd]
  unfold criticalCouplerFraction
  have hd_pos : (0 : ℝ) < ((d : ℕ) : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h2d2_pos : (0 : ℝ) < 2 * ((d : ℕ) : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ h2d2_pos]
  constructor <;> intro h <;> linarith

lemma s8_gross_critical_fractions :
    criticalCouplerFraction 12 10 = (1 / 32 : ℝ) ∧
    (1 / 32 : ℝ) < (1 / 20 : ℝ) ∧
    criticalCouplerFraction 18 10 = (1 / 72 : ℝ) ∧
    (1 / 72 : ℝ) < (1 / 50 : ℝ) := by
  unfold criticalCouplerFraction
  norm_num

lemma s8_coupler_efficiency_planar
    {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r ∅) :
    couplerEfficiency (cssLogicalDimZ C) d (L * L) 0 ≤ 320 * ((r : ℕ) : ℝ) ^ 4 := by
  have hplan : cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) :=
    ((target_63 C hL hr hd hdist).1 hemb).2
  have hplanR : ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 ≤
      320 * ((r : ℕ) : ℝ) ^ 4 * ((L * L : ℕ) : ℝ) := by
    exact_mod_cast hplan
  have hn_pos : (0 : ℝ) < ((L * L : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (show 0 < L by omega) (show 0 < L by omega)
  unfold couplerEfficiency
  push_cast at hplanR hn_pos ⊢
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact (div_le_iff₀ hn_pos).mpr hplanR

lemma s8_coupler_efficiency_nonplanar
    {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d) (hdL : d ≤ L)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges) :
    couplerEfficiency (cssLogicalDimZ C) d (L * L) L_edges.card ≤
      (20 * ((r : ℕ) : ℝ) ^ 2 + 1) * ((d : ℕ) : ℝ) := by
  have hbd := s8_coupler_efficiency_nonplanar_bound C L_edges hL hr hd hdL hdist hemb
  have hden_pos : (0 : ℝ) < ((L * L : ℕ) : ℝ) + ((L_edges.card : ℕ) : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < ((L * L : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (show 0 < L by omega) (show 0 < L by omega)
    positivity
  unfold couplerEfficiency
  push_cast at hbd hden_pos ⊢
  exact (div_le_iff₀ hden_pos).mpr hbd

lemma s8_3d_div_mul_cube_bound (L r s : ℕ) (hP : 1 ≤ s + r) (hPL : s + r ≤ 2 * L) :
    3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 * (s + r) ≤ 24 * r * L ^ 3 := by
  have h1 : (L / (s + r) + 1) * (s + r) ≤ 2 * L :=
    test_bpt_div_mul_le_two_mul L (s + r) hP hPL
  have h3 : ((L / (s + r) + 1) * (s + r)) ^ 3 ≤ (2 * L) ^ 3 :=
    Nat.pow_le_pow_left h1 3
  calc 3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 * (s + r)
      = 3 * r * ((L / (s + r) + 1) * (s + r)) ^ 3 := by ring
    _ ≤ 3 * r * (2 * L) ^ 3 := Nat.mul_le_mul_left (3 * r) h3
    _ = 24 * r * L ^ 3 := by ring

lemma s8_bipartition_cover_and_cut {V : Type} [Fintype V] [DecidableEq V]
    (A₀ B₀ S_cut : Finset V) (E_cut : Finset (V × V))
    (hcover : A₀ ∪ B₀ = Finset.univ)
    (hS : ∀ v ∈ S_cut, ∃ e ∈ E_cut, (e.1 ∈ A₀ ∧ e.1 = v) ∨ (e.1 ∉ A₀ ∧ e.2 = v)) :
    (A₀ \ S_cut) ∪ B₀ ∪ S_cut = Finset.univ ∧ S_cut.card ≤ E_cut.card := by
  constructor
  · ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
    by_cases hvS : v ∈ S_cut
    · exact Or.inr hvS
    · have hv : v ∈ A₀ ∪ B₀ := by rw [hcover]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp hv with hvA | hvB
      · exact Or.inl (Or.inl ⟨hvA, hvS⟩)
      · exact Or.inl (Or.inr hvB)
  · have hsub : S_cut ⊆ E_cut.image (fun e => if e.1 ∈ A₀ then e.1 else e.2) := by
      intro v hv
      obtain ⟨e, he, hcase⟩ := hS v hv
      refine Finset.mem_image.mpr ⟨e, he, ?_⟩
      rcases hcase with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · simp [h1]
      · simp [h1]
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

lemma s8_rt_min_cut_le_csInf {α : Type} (k : ℕ) (S : Set α) (f : α → ℝ)
    (hne : S.Nonempty) (hbound : ∀ x ∈ S, ((k : ℕ) : ℝ) ≤ f x) :
    ((k : ℕ) : ℝ) ≤ sInf (f '' S) := by
  refine le_csInf (hne.image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hbound x hx

lemma c49_bb_orth {N : Type} [Fintype N] [DecidableEq N]
    (A B : Matrix N N (ZMod 2)) (hcomm : A * B = B * A) :
    bbHX A B * (bbHZ A B).transpose = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type]
  have h1 : (∑ x : N, bbHX A B i (Sum.inl x) * bbHZ A B j (Sum.inl x)) = (A * B) i j := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rfl
  have h2 : (∑ x : N, bbHX A B i (Sum.inr x) * bbHZ A B j (Sum.inr x)) = (B * A) i j := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rfl
  rw [h1, h2, hcomm]
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  exact hz ((B * A) i j)

lemma c49_hammingWeight_sum {α β : Type} [Fintype α] [Fintype β]
    (v : α ⊕ β → ZMod 2) :
    hammingWeight v =
      hammingWeight (fun a => v (Sum.inl a)) + hammingWeight (fun b => v (Sum.inr b)) := by
  unfold hammingWeight
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
  have e :
      {x : α ⊕ β // v x ≠ 0} ≃
        {a : α // v (Sum.inl a) ≠ 0} ⊕ {b : β // v (Sum.inr b) ≠ 0} :=
    { toFun := fun x =>
        match x with
        | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩
        | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
      invFun := fun y =>
        match y with
        | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
        | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
      left_inv := fun x => by rcases x with ⟨a | b, h⟩ <;> rfl
      right_inv := fun y => by rcases y with ⟨a, ha⟩ | ⟨b, hb⟩ <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

lemma c49_bb_weights {N : Type} [Fintype N] [DecidableEq N]
    (A B : Matrix N N (ZMod 2)) (wA qA wB qB : ℕ)
    (hAw : maxRowWeight A ≤ wA) (hAq : maxColWeight A ≤ qA)
    (hBw : maxRowWeight B ≤ wB) (hBq : maxColWeight B ≤ qB) :
    maxRowWeight (bbHX A B) ≤ wA + wB ∧
    maxRowWeight (bbHZ A B) ≤ qA + qB ∧
    maxColWeight (bbHX A B) ≤ max qA qB ∧
    maxColWeight (bbHZ A B) ≤ max wA wB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold maxRowWeight
    refine Finset.sup_le fun i _ => ?_
    rw [c49_hammingWeight_sum]
    have h1 : hammingWeight (fun a => bbHX A B i (Sum.inl a)) ≤ maxRowWeight A :=
      Finset.le_sup (f := fun r => hammingWeight (fun c => A r c)) (Finset.mem_univ i)
    have h2 : hammingWeight (fun b => bbHX A B i (Sum.inr b)) ≤ maxRowWeight B :=
      Finset.le_sup (f := fun r => hammingWeight (fun c => B r c)) (Finset.mem_univ i)
    omega
  · unfold maxRowWeight
    refine Finset.sup_le fun i _ => ?_
    rw [c49_hammingWeight_sum]
    have h1 : hammingWeight (fun a => bbHZ A B i (Sum.inl a)) ≤ maxColWeight B :=
      Finset.le_sup (f := fun c => hammingWeight (fun r => B r c)) (Finset.mem_univ i)
    have h2 : hammingWeight (fun b => bbHZ A B i (Sum.inr b)) ≤ maxColWeight A :=
      Finset.le_sup (f := fun c => hammingWeight (fun r => A r c)) (Finset.mem_univ i)
    omega
  · unfold maxColWeight
    refine Finset.sup_le fun j _ => ?_
    rcases j with a | b
    · have h1 : hammingWeight (fun i => bbHX A B i (Sum.inl a)) ≤ maxColWeight A :=
        Finset.le_sup (f := fun c => hammingWeight (fun r => A r c)) (Finset.mem_univ a)
      omega
    · have h2 : hammingWeight (fun i => bbHX A B i (Sum.inr b)) ≤ maxColWeight B :=
        Finset.le_sup (f := fun c => hammingWeight (fun r => B r c)) (Finset.mem_univ b)
      omega
  · unfold maxColWeight
    refine Finset.sup_le fun j _ => ?_
    rcases j with a | b
    · have h1 : hammingWeight (fun i => bbHZ A B i (Sum.inl a)) ≤ maxRowWeight B :=
        Finset.le_sup (f := fun r => hammingWeight (fun c => B r c)) (Finset.mem_univ a)
      omega
    · have h2 : hammingWeight (fun i => bbHZ A B i (Sum.inr b)) ≤ maxRowWeight A :=
        Finset.le_sup (f := fun r => hammingWeight (fun c => A r c)) (Finset.mem_univ b)
      omega

lemma c49_bb_css_ldpc {N : Type} [Fintype N] [DecidableEq N]
    (A B : Matrix N N (ZMod 2)) (wA qA wB qB : ℕ)
    (hcomm : A * B = B * A)
    (hAw : maxRowWeight A ≤ wA) (hAq : maxColWeight A ≤ qA)
    (hBw : maxRowWeight B ≤ wB) (hBq : maxColWeight B ≤ qB) :
    ∃ (orth : bbHX A B * (bbHZ A B).transpose = 0),
      let C : CSSCode (N ⊕ N) N N := ⟨bbHX A B, bbHZ A B, orth⟩
      IsLDPC C (max (wA + wB) (qA + qB)) (max (max qA qB) (max wA wB)) := by
  refine ⟨c49_bb_orth A B hcomm, ?_⟩
  rcases c49_bb_weights A B wA qA wB qB hAw hAq hBw hBq with ⟨h1, h2, h3, h4⟩
  exact ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_right _ _),
    le_trans h3 (le_max_left _ _), le_trans h4 (le_max_right _ _)⟩

lemma c49_simplex_hgp_qubits_pos (r : ℕ) (hr : 2 ≤ r) :
    0 < Fintype.card (SimplexHGPQubits r) := by
  rw [Fintype.card_pos_iff]
  exact ⟨Sum.inl (Sum.inl ⟨0, by omega⟩, Sum.inl ⟨0, by omega⟩)⟩

lemma c49_simplex_hgp_planar_arith (r_loc r n_r k_r : ℕ)
    (hr : 8 * 320 * r_loc ^ 4 + 2 ≤ r)
    (hn : 0 < n_r)
    (hineq : r ^ 2 * n_r ≤ 8 * k_r * (2 ^ (r - 1)) ^ 2) :
    320 * r_loc ^ 4 * n_r < k_r * (2 ^ (r - 1)) ^ 2 := by
  have h1 : 8 * 320 * r_loc ^ 4 < r ^ 2 := by nlinarith
  have h2 : (8 * 320 * r_loc ^ 4) * n_r < r ^ 2 * n_r :=
    Nat.mul_lt_mul_of_pos_right h1 hn
  have h3 : 8 * (320 * r_loc ^ 4 * n_r) < 8 * (k_r * (2 ^ (r - 1)) ^ 2) := by
    calc 8 * (320 * r_loc ^ 4 * n_r)
        = (8 * 320 * r_loc ^ 4) * n_r := by ring
      _ < r ^ 2 * n_r := h2
      _ ≤ 8 * k_r * (2 ^ (r - 1)) ^ 2 := hineq
      _ = 8 * (k_r * (2 ^ (r - 1)) ^ 2) := by ring
  omega

lemma c49_edgeCut_compl_eq {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (A₀ B₀ : Finset V)
    (hdisj : Disjoint A₀ B₀) (hcover : A₀ ∪ B₀ = Finset.univ) :
    edgeCut E B₀ = edgeCut E A₀ := by
  have hmem : ∀ x : V, x ∈ B₀ ↔ x ∉ A₀ := by
    intro x
    constructor
    · intro hx hxa
      exact Finset.disjoint_left.mp hdisj hxa hx
    · intro hxa
      have hx : x ∈ A₀ ∪ B₀ := by rw [hcover]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hxa
      · exact h
  ext e
  simp only [edgeCut, Finset.mem_filter, hmem]
  tauto

lemma c49_edge_cut_expansion_bound {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (A₀ B₀ : Finset V) (h c : ℝ)
    (hh : 0 ≤ h)
    (hdisj : Disjoint A₀ B₀) (hcover : A₀ ∪ B₀ = Finset.univ)
    (hexp : HasEdgeExpansion E h)
    (hA : c * ((Fintype.card V : ℕ) : ℝ) ≤ ((A₀.card : ℕ) : ℝ))
    (hB : c * ((Fintype.card V : ℕ) : ℝ) ≤ ((B₀.card : ℕ) : ℝ)) :
    h * c * ((Fintype.card V : ℕ) : ℝ) ≤ (((edgeCut E A₀).card : ℕ) : ℝ) := by
  have hsum : A₀.card + B₀.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hcover, Finset.card_univ]
  by_cases hle : 2 * A₀.card ≤ Fintype.card V
  · have h1 := hexp A₀ hle
    have h2 : h * (c * ((Fintype.card V : ℕ) : ℝ)) ≤ h * ((A₀.card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hA hh
    linarith
  · have hleB : 2 * B₀.card ≤ Fintype.card V := by omega
    have h1 := hexp B₀ hleB
    rw [c49_edgeCut_compl_eq E A₀ B₀ hdisj hcover] at h1
    have h2 : h * (c * ((Fintype.card V : ℕ) : ℝ)) ≤ h * ((B₀.card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hB hh
    linarith

lemma c49_bipartition_css_edge_cut
    {V mx mz : Type} [Fintype V] [DecidableEq V]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode V mx mz) (E : Finset (V × V)) (A₀ B₀ S_cut : Finset V)
    (hcover : A₀ ∪ B₀ = Finset.univ)
    (hS : ∀ v ∈ S_cut, ∃ e ∈ edgeCut E A₀, (e.1 ∈ A₀ ∧ e.1 = v) ∨ (e.1 ∉ A₀ ∧ e.2 = v))
    (hX : IsXCorrectable C (A₀ \ S_cut))
    (hZ : IsZCorrectable C B₀) :
    cssLogicalDimZ C ≤ (edgeCut E A₀).card := by
  have h1 := s8_bipartition_cover_and_cut A₀ B₀ S_cut (edgeCut E A₀) hcover hS
  have h2 : cssLogicalDimZ C ≤ S_cut.card := (target_62 C).2.1 (A₀ \ S_cut) B₀ S_cut h1.1 hX hZ
  exact le_trans h2 h1.2

lemma c49_rt_min_cut_css_bridge
    {V E mx mz : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    {d : Fin 4 → ℕ}
    (N : TensorNetwork V E d) (L_bdry : Finset (Fin 4))
    (C : CSSCode V mx mz)
    (hne : (homologousCuts N L_bdry).Nonempty)
    (hbond : ∀ e : E, 2 ≤ N.bondDim e)
    (hcut : ∀ C_cut ∈ homologousCuts N L_bdry,
      ∃ S : Finset V,
        S.card ≤ (tnCutEdges N C_cut).card ∧
        IsXCorrectable C (C_cut \ S) ∧
        IsZCorrectable C C_cutᶜ) :
    ((cssLogicalDimZ C : ℕ) : ℝ) ≤ rtMinCutArea N L_bdry := by
  unfold rtMinCutArea
  refine s8_rt_min_cut_le_csInf (cssLogicalDimZ C) (homologousCuts N L_bdry)
    (fun C_cut => Real.log (rtCutBond N C_cut : ℝ) / Real.log 2) hne ?_
  intro C_cut hC_cut
  rcases hcut C_cut hC_cut with ⟨S, hScard, hX, hZ⟩
  have hcov : (C_cut \ S) ∪ C_cutᶜ ∪ S = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_univ, iff_true]
    by_cases hv : v ∈ S
    · exact Or.inr hv
    · by_cases hvc : v ∈ C_cut
      · exact Or.inl (Or.inl ⟨hvc, hv⟩)
      · exact Or.inl (Or.inr hvc)
  have hkS : cssLogicalDimZ C ≤ S.card := (target_62 C).2.1 (C_cut \ S) C_cutᶜ S hcov hX hZ
  have hkE : cssLogicalDimZ C ≤ (tnCutEdges N C_cut).card := le_trans hkS hScard
  have hkE_real : ((cssLogicalDimZ C : ℕ) : ℝ) ≤ (((tnCutEdges N C_cut).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr hkE
  have hlog : (((tnCutEdges N C_cut).card : ℕ) : ℝ) ≤
      Real.log (rtCutBond N C_cut : ℝ) / Real.log 2 := by
    unfold rtCutBond
    exact s8_rt_bond_log_lower (tnCutEdges N C_cut) N.bondDim hbond
  exact le_trans hkE_real hlog

def c49_3d_tile (L r s : ℕ)
    (b : Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1)) :
    Finset (Fin L × Fin L × Fin L) :=
  Finset.univ.filter fun p =>
    p.1.val / (s + r) = b.1.val ∧
    p.2.1.val / (s + r) = b.2.1.val ∧
    p.2.2.val / (s + r) = b.2.2.val ∧
    p.1.val % (s + r) < s ∧
    p.2.1.val % (s + r) < s ∧
    p.2.2.val % (s + r) < s

lemma c49_3d_tile_card_le (L r s : ℕ)
    (b : Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1)) :
    (c49_3d_tile L r s b).card ≤ s ^ 3 := by
  let T : Finset (ℕ × ℕ × ℕ) := Finset.range s ×ˢ (Finset.range s ×ˢ Finset.range s)
  have hcardT : T.card = s ^ 3 := by
    simp only [T, Finset.card_product, Finset.card_range]
    ring
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn
    (fun p => (p.1.val % (s + r), p.2.1.val % (s + r), p.2.2.val % (s + r))) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, c49_3d_tile, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range]
    exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · intro p hp q hq heq
    simp only [Finset.mem_coe, c49_3d_tile, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    simp only [Prod.mk.injEq] at heq
    have h1 : p.1.val = q.1.val := by
      rw [← Nat.div_add_mod p.1.val (s + r), ← Nat.div_add_mod q.1.val (s + r),
        hp.1, hq.1, heq.1]
    have h2 : p.2.1.val = q.2.1.val := by
      rw [← Nat.div_add_mod p.2.1.val (s + r), ← Nat.div_add_mod q.2.1.val (s + r),
        hp.2.1, hq.2.1, heq.2.1]
    have h3 : p.2.2.val = q.2.2.val := by
      rw [← Nat.div_add_mod p.2.2.val (s + r), ← Nat.div_add_mod q.2.2.val (s + r),
        hp.2.2.1, hq.2.2.1, heq.2.2]
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

lemma c49_coord_sep_of_div_ne (r s a b : ℕ)
    (hdiv : a / (s + r) ≠ b / (s + r))
    (ha : a % (s + r) < s) (hb : b % (s + r) < s) :
    r < Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  have h1 := Nat.div_add_mod a (s + r)
  have h2 := Nat.div_add_mod b (s + r)
  rcases lt_or_gt_of_ne hdiv with hlt | hgt
  · have hmul : (s + r) * (a / (s + r)) + (s + r) ≤ (s + r) * (b / (s + r)) := by
      have := Nat.mul_le_mul_left (s + r) (Nat.succ_le_of_lt hlt)
      linarith
    omega
  · have hmul : (s + r) * (b / (s + r)) + (s + r) ≤ (s + r) * (a / (s + r)) := by
      have := Nat.mul_le_mul_left (s + r) (Nat.succ_le_of_lt hgt)
      linarith
    omega

lemma c49_3d_slab1_card_le (L r s : ℕ) (hP : 1 ≤ s + r) :
    (Finset.univ.filter (fun p : Fin L × Fin L × Fin L => s ≤ p.1.val % (s + r))).card ≤
      r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := by
  let P := s + r
  let Q := L / P + 1
  let T : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    (Finset.range Q ×ˢ (Finset.range Q ×ˢ Finset.range Q)) ×ˢ
      (Finset.range r ×ˢ (Finset.range P ×ˢ Finset.range P))
  have hcardT : T.card = r * P ^ 2 * Q ^ 3 := by
    simp only [T, Finset.card_product, Finset.card_range]
    ring
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn
    (fun p : Fin L × Fin L × Fin L =>
      ((p.1.val / P, p.2.1.val / P, p.2.2.val / P),
       (p.1.val % P - s, p.2.1.val % P, p.2.2.val % P))) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    change s ≤ p.1.val % P at hp
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range]
    have hPpos : 0 < P := by omega
    have hm1 : p.1.val % P < P := Nat.mod_lt _ hPpos
    have hm2 : p.2.1.val % P < P := Nat.mod_lt _ hPpos
    have hm3 : p.2.2.val % P < P := Nat.mod_lt _ hPpos
    have hd1 : p.1.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.1.isLt))
    have hd2 : p.2.1.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.1.isLt))
    have hd3 : p.2.2.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.2.isLt))
    exact ⟨⟨hd1, hd2, hd3⟩, ⟨by omega, hm2, hm3⟩⟩
  · intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    change s ≤ p.1.val % P at hp
    change s ≤ q.1.val % P at hq
    simp only [Prod.mk.injEq] at heq
    have hm1eq : p.1.val % P = q.1.val % P := by omega
    have h1 : p.1.val = q.1.val := by
      rw [← Nat.div_add_mod p.1.val P, ← Nat.div_add_mod q.1.val P, heq.1.1, hm1eq]
    have h2 : p.2.1.val = q.2.1.val := by
      rw [← Nat.div_add_mod p.2.1.val P, ← Nat.div_add_mod q.2.1.val P, heq.1.2.1, heq.2.2.1]
    have h3 : p.2.2.val = q.2.2.val := by
      rw [← Nat.div_add_mod p.2.2.val P, ← Nat.div_add_mod q.2.2.val P, heq.1.2.2, heq.2.2.2]
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

lemma c49_3d_slab2_card_le (L r s : ℕ) (hP : 1 ≤ s + r) :
    (Finset.univ.filter (fun p : Fin L × Fin L × Fin L => s ≤ p.2.1.val % (s + r))).card ≤
      r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := by
  let P := s + r
  let Q := L / P + 1
  let T : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    (Finset.range Q ×ˢ (Finset.range Q ×ˢ Finset.range Q)) ×ˢ
      (Finset.range P ×ˢ (Finset.range r ×ˢ Finset.range P))
  have hcardT : T.card = r * P ^ 2 * Q ^ 3 := by
    simp only [T, Finset.card_product, Finset.card_range]
    ring
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn
    (fun p : Fin L × Fin L × Fin L =>
      ((p.1.val / P, p.2.1.val / P, p.2.2.val / P),
       (p.1.val % P, p.2.1.val % P - s, p.2.2.val % P))) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    change s ≤ p.2.1.val % P at hp
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range]
    have hPpos : 0 < P := by omega
    have hm1 : p.1.val % P < P := Nat.mod_lt _ hPpos
    have hm2 : p.2.1.val % P < P := Nat.mod_lt _ hPpos
    have hm3 : p.2.2.val % P < P := Nat.mod_lt _ hPpos
    have hd1 : p.1.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.1.isLt))
    have hd2 : p.2.1.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.1.isLt))
    have hd3 : p.2.2.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.2.isLt))
    exact ⟨⟨hd1, hd2, hd3⟩, ⟨hm1, by omega, hm3⟩⟩
  · intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    change s ≤ p.2.1.val % P at hp
    change s ≤ q.2.1.val % P at hq
    simp only [Prod.mk.injEq] at heq
    have hm2eq : p.2.1.val % P = q.2.1.val % P := by omega
    have h1 : p.1.val = q.1.val := by
      rw [← Nat.div_add_mod p.1.val P, ← Nat.div_add_mod q.1.val P, heq.1.1, heq.2.1]
    have h2 : p.2.1.val = q.2.1.val := by
      rw [← Nat.div_add_mod p.2.1.val P, ← Nat.div_add_mod q.2.1.val P, heq.1.2.1, hm2eq]
    have h3 : p.2.2.val = q.2.2.val := by
      rw [← Nat.div_add_mod p.2.2.val P, ← Nat.div_add_mod q.2.2.val P, heq.1.2.2, heq.2.2.2]
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

lemma c49_3d_slab3_card_le (L r s : ℕ) (hP : 1 ≤ s + r) :
    (Finset.univ.filter (fun p : Fin L × Fin L × Fin L => s ≤ p.2.2.val % (s + r))).card ≤
      r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := by
  let P := s + r
  let Q := L / P + 1
  let T : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    (Finset.range Q ×ˢ (Finset.range Q ×ˢ Finset.range Q)) ×ˢ
      (Finset.range P ×ˢ (Finset.range P ×ˢ Finset.range r))
  have hcardT : T.card = r * P ^ 2 * Q ^ 3 := by
    simp only [T, Finset.card_product, Finset.card_range]
    ring
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn
    (fun p : Fin L × Fin L × Fin L =>
      ((p.1.val / P, p.2.1.val / P, p.2.2.val / P),
       (p.1.val % P, p.2.1.val % P, p.2.2.val % P - s))) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    change s ≤ p.2.2.val % P at hp
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range]
    have hPpos : 0 < P := by omega
    have hm1 : p.1.val % P < P := Nat.mod_lt _ hPpos
    have hm2 : p.2.1.val % P < P := Nat.mod_lt _ hPpos
    have hm3 : p.2.2.val % P < P := Nat.mod_lt _ hPpos
    have hd1 : p.1.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.1.isLt))
    have hd2 : p.2.1.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.1.isLt))
    have hd3 : p.2.2.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.2.isLt))
    exact ⟨⟨hd1, hd2, hd3⟩, ⟨hm1, hm2, by omega⟩⟩
  · intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    change s ≤ p.2.2.val % P at hp
    change s ≤ q.2.2.val % P at hq
    simp only [Prod.mk.injEq] at heq
    have hm3eq : p.2.2.val % P = q.2.2.val % P := by omega
    have h1 : p.1.val = q.1.val := by
      rw [← Nat.div_add_mod p.1.val P, ← Nat.div_add_mod q.1.val P, heq.1.1, heq.2.1]
    have h2 : p.2.1.val = q.2.1.val := by
      rw [← Nat.div_add_mod p.2.1.val P, ← Nat.div_add_mod q.2.1.val P, heq.1.2.1, heq.2.2.1]
    have h3 : p.2.2.val = q.2.2.val := by
      rw [← Nat.div_add_mod p.2.2.val P, ← Nat.div_add_mod q.2.2.val P, heq.1.2.2, hm3eq]
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

lemma c49_3d_sep_card_le (L r s : ℕ) (hP : 1 ≤ s + r) :
    (Finset.univ \
      Finset.univ.filter (fun p : Fin L × Fin L × Fin L =>
        p.1.val % (s + r) < s ∧ p.2.1.val % (s + r) < s ∧ p.2.2.val % (s + r) < s)).card ≤
      3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := by
  let S₁ := Finset.univ.filter (fun p : Fin L × Fin L × Fin L => s ≤ p.1.val % (s + r))
  let S₂ := Finset.univ.filter (fun p : Fin L × Fin L × Fin L => s ≤ p.2.1.val % (s + r))
  let S₃ := Finset.univ.filter (fun p : Fin L × Fin L × Fin L => s ≤ p.2.2.val % (s + r))
  have hsub :
      Finset.univ \
        Finset.univ.filter (fun p : Fin L × Fin L × Fin L =>
          p.1.val % (s + r) < s ∧ p.2.1.val % (s + r) < s ∧ p.2.2.val % (s + r) < s) ⊆
        (S₁ ∪ S₂) ∪ S₃ := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have h1 : S₁.card ≤ r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := c49_3d_slab1_card_le L r s hP
  have h2 : S₂.card ≤ r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := c49_3d_slab2_card_le L r s hP
  have h3 : S₃.card ≤ r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := c49_3d_slab3_card_le L r s hP
  have hcard :
      (Finset.univ \
        Finset.univ.filter (fun p : Fin L × Fin L × Fin L =>
          p.1.val % (s + r) < s ∧ p.2.1.val % (s + r) < s ∧ p.2.2.val % (s + r) < s)).card ≤
        S₁.card + S₂.card + S₃.card := by
    calc
      (Finset.univ \
        Finset.univ.filter (fun p : Fin L × Fin L × Fin L =>
          p.1.val % (s + r) < s ∧ p.2.1.val % (s + r) < s ∧ p.2.2.val % (s + r) < s)).card
          ≤ ((S₁ ∪ S₂) ∪ S₃).card := Finset.card_le_card hsub
      _ ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₂.card + S₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  calc
    (Finset.univ \
      Finset.univ.filter (fun p : Fin L × Fin L × Fin L =>
        p.1.val % (s + r) < s ∧ p.2.1.val % (s + r) < s ∧ p.2.2.val % (s + r) < s)).card
        ≤ S₁.card + S₂.card + S₃.card := hcard
    _ ≤ r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 +
        r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 +
        r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := by omega
    _ = 3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := by ring

lemma c49_3d_tile_disjoint (L r s : ℕ)
    (b₁ b₂ : Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1))
    (hne : b₁ ≠ b₂) :
    Disjoint (c49_3d_tile L r s b₁) (c49_3d_tile L r s b₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [c49_3d_tile, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
  apply hne
  exact Prod.ext
    (Fin.ext (hp₁.1.symm.trans hp₂.1))
    (Prod.ext
      (Fin.ext (hp₁.2.1.symm.trans hp₂.2.1))
      (Fin.ext (hp₁.2.2.1.symm.trans hp₂.2.2.1)))

lemma c49_3d_tile_dist_gt (L r s : ℕ)
    (b₁ b₂ : Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1))
    (hne : b₁ ≠ b₂)
    (p q : Fin L × Fin L × Fin L)
    (hp : p ∈ c49_3d_tile L r s b₁) (hq : q ∈ c49_3d_tile L r s b₂) :
    r < gridChebyshevDist3D p q := by
  simp only [c49_3d_tile, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have hne_div :
      p.1.val / (s + r) ≠ q.1.val / (s + r) ∨
      p.2.1.val / (s + r) ≠ q.2.1.val / (s + r) ∨
      p.2.2.val / (s + r) ≠ q.2.2.val / (s + r) := by
    by_contra h
    apply hne
    have h1 : p.1.val / (s + r) = q.1.val / (s + r) := by
      by_contra hne1; exact h (Or.inl hne1)
    have h2 : p.2.1.val / (s + r) = q.2.1.val / (s + r) := by
      by_contra hne2; exact h (Or.inr (Or.inl hne2))
    have h3 : p.2.2.val / (s + r) = q.2.2.val / (s + r) := by
      by_contra hne3; exact h (Or.inr (Or.inr hne3))
    exact Prod.ext
      (Fin.ext (hp.1.symm.trans (h1.trans hq.1)))
      (Prod.ext
        (Fin.ext (hp.2.1.symm.trans (h2.trans hq.2.1)))
        (Fin.ext (hp.2.2.1.symm.trans (h3.trans hq.2.2.1))))
  unfold gridChebyshevDist3D
  rcases hne_div with h1 | h2 | h3
  · have hlt := c49_coord_sep_of_div_ne r s p.1.val q.1.val h1 hp.2.2.2.1 hq.2.2.2.1
    simp only [lt_max_iff]
    exact Or.inl hlt
  · have hlt := c49_coord_sep_of_div_ne r s p.2.1.val q.2.1.val h2 hp.2.2.2.2.1 hq.2.2.2.2.1
    simp only [lt_max_iff]
    exact Or.inr (Or.inl hlt)
  · have hlt := c49_coord_sep_of_div_ne r s p.2.2.val q.2.2.val h3 hp.2.2.2.2.2 hq.2.2.2.2.2
    simp only [lt_max_iff]
    exact Or.inr (Or.inr hlt)

lemma c49_3d_biUnion_tiles_eq (L r s : ℕ) :
    Finset.univ.biUnion (c49_3d_tile L r s) =
      Finset.univ.filter (fun p : Fin L × Fin L × Fin L =>
        p.1.val % (s + r) < s ∧ p.2.1.val % (s + r) < s ∧ p.2.2.val % (s + r) < s) := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, c49_3d_tile, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, _, _, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hd1 : p.1.val / (s + r) < L / (s + r) + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.1.isLt))
    have hd2 : p.2.1.val / (s + r) < L / (s + r) + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.1.isLt))
    have hd3 : p.2.2.val / (s + r) < L / (s + r) + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.2.isLt))
    exact ⟨(⟨p.1.val / (s + r), hd1⟩, ⟨p.2.1.val / (s + r), hd2⟩, ⟨p.2.2.val / (s + r), hd3⟩),
      rfl, rfl, rfl, h1, h2, h3⟩

lemma c49_3d_nonplanar_bpt
    {L r d s : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L × Fin L) × (Fin L × Fin L × Fin L)))
    (hr : 1 ≤ r) (hsd : s ^ 3 < d) (hPL : s + r ≤ 2 * L)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGrid3DEmbedded C r L_edges) :
    cssLogicalDimZ C * (s + r) ≤ 24 * r * L ^ 3 + 2 * (s + r) * L_edges.card := by
  let S_cross : Finset (Fin L × Fin L × Fin L) :=
    L_edges.image Prod.fst ∪ L_edges.image Prod.snd
  let parts :
      Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1) × Fin (L / (s + r) + 1) →
      Finset (Fin L × Fin L × Fin L) :=
    fun b => c49_3d_tile L r s b \ S_cross
  let A : Finset (Fin L × Fin L × Fin L) := Finset.univ.biUnion parts
  let C_sep : Finset (Fin L × Fin L × Fin L) :=
    (Finset.univ \ Finset.univ.biUnion (c49_3d_tile L r s)) ∪ S_cross
  have hcov : A ∪ ∅ ∪ C_sep = Finset.univ := by
    ext p
    simp only [A, C_sep, parts, Finset.union_empty, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hS : p ∈ S_cross
    · exact Or.inr (Or.inr hS)
    · by_cases hU : ∃ b, p ∈ c49_3d_tile L r s b
      · rcases hU with ⟨b, hb⟩
        exact Or.inl ⟨b, hb, hS⟩
      · exact Or.inr (Or.inl hU)
  have hA : IsCorrectable C A := by
    refine (target_62 C).2.2.1 parts ?_ ?_ ?_ ?_
    · intro b₁ b₂ hne
      exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
        (c49_3d_tile_disjoint L r s b₁ b₂ hne)
    · intro b
      have hcard : (parts b).card < d :=
        lt_of_le_of_lt
          (le_trans (Finset.card_le_card Finset.sdiff_subset) (c49_3d_tile_card_le L r s b)) hsd
      exact ((target_62 C).1 d (parts b) hdist hcard).1
    · rintro i b₁ b₂ hne ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩
      simp only [parts, Finset.mem_sdiff] at hp hq
      have hgt := c49_3d_tile_dist_gt L r s b₁ b₂ hne p q hp.1 hq.1
      rcases hemb.1 i p q hpx hqx with hle | hed | hed
      · omega
      · exact hp.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q), hed, rfl⟩))
      · exact hp.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q, p), hed, rfl⟩))
    · rintro i b₁ b₂ hne ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩
      simp only [parts, Finset.mem_sdiff] at hp hq
      have hgt := c49_3d_tile_dist_gt L r s b₁ b₂ hne p q hp.1 hq.1
      rcases hemb.2 i p q hpz hqz with hle | hed | hed
      · omega
      · exact hp.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q), hed, rfl⟩))
      · exact hp.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q, p), hed, rfl⟩))
  have hZ : IsZCorrectable C ∅ := by
    have h0 : (∅ : Finset (Fin L × Fin L × Fin L)).card < d := by
      simp only [Finset.card_empty]
      exact lt_of_le_of_lt (Nat.zero_le _) hsd
    exact ((target_62 C).1 d ∅ hdist h0).1.1
  have hk : cssLogicalDimZ C ≤ C_sep.card :=
    (target_62 C).2.1 A ∅ C_sep hcov hA.2 hZ
  have hScard : S_cross.card ≤ 2 * L_edges.card := by
    calc S_cross.card
        ≤ (L_edges.image Prod.fst).card + (L_edges.image Prod.snd).card :=
          Finset.card_union_le _ _
      _ ≤ L_edges.card + L_edges.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * L_edges.card := by omega
  have hP : 1 ≤ s + r := by omega
  have hsep :
      (Finset.univ \ Finset.univ.biUnion (c49_3d_tile L r s)).card ≤
        3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 := by
    rw [c49_3d_biUnion_tiles_eq]
    exact c49_3d_sep_card_le L r s hP
  have hCcard :
      C_sep.card ≤ 3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 + 2 * L_edges.card := by
    calc C_sep.card
        ≤ (Finset.univ \ Finset.univ.biUnion (c49_3d_tile L r s)).card + S_cross.card :=
          Finset.card_union_le _ _
      _ ≤ 3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 + 2 * L_edges.card :=
          Nat.add_le_add hsep hScard
  have hcube := s8_3d_div_mul_cube_bound L r s hP hPL
  calc cssLogicalDimZ C * (s + r)
      ≤ C_sep.card * (s + r) := Nat.mul_le_mul_right (s + r) hk
    _ ≤ (3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 + 2 * L_edges.card) * (s + r) :=
        Nat.mul_le_mul_right (s + r) hCcard
    _ = 3 * r * (s + r) ^ 2 * (L / (s + r) + 1) ^ 3 * (s + r) + 2 * (s + r) * L_edges.card := by
        ring
    _ ≤ 24 * r * L ^ 3 + 2 * (s + r) * L_edges.card := Nat.add_le_add_right hcube _

lemma c52_box_frame_card_le {dx dy r s : ℕ} (hx : dx ≤ s) (hy : dy ≤ s)
    (hrx : 2 * r ≤ dx) (hry : 2 * r ≤ dy) :
    dx * dy - (dx - 2 * r) * (dy - 2 * r) ≤ 4 * r * s := by
  obtain ⟨a, ha⟩ : ∃ a, dx = 2 * r + a := ⟨dx - 2 * r, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, dy = 2 * r + b := ⟨dy - 2 * r, by omega⟩
  subst ha
  subst hb
  simp only [Nat.add_sub_cancel_left]
  have hle : 2 * r + a + b ≤ 2 * s := by omega
  have heq : (2 * r + a) * (2 * r + b) = a * b + 2 * r * (2 * r + a + b) := by ring
  rw [heq, Nat.add_sub_cancel_left]
  calc 2 * r * (2 * r + a + b) ≤ 2 * r * (2 * s) := Nat.mul_le_mul_left _ hle
    _ = 4 * r * s := by ring

lemma c52_part1_of_small_d {k d r L E : ℕ}
    (h63 : k * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * E)
    (hdsmall : d ≤ 16 * r ^ 2) :
    k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2 := by
  have h4 : 20 * r ^ 2 * (L * L) * d ≤ 320 * r ^ 4 * (L * L) := by
    calc 20 * r ^ 2 * (L * L) * d ≤ 20 * r ^ 2 * (L * L) * (16 * r ^ 2) :=
          Nat.mul_le_mul_left _ hdsmall
      _ = 320 * r ^ 4 * (L * L) := by ring
  calc k * d ^ 2 = (k * d) * d := by ring
    _ ≤ (20 * r ^ 2 * (L * L) + 2 * d * E) * d := Nat.mul_le_mul h63 (le_refl d)
    _ = 20 * r ^ 2 * (L * L) * d + 2 * E * d ^ 2 := by ring
    _ ≤ 320 * r ^ 4 * (L * L) + 2 * E * d ^ 2 := Nat.add_le_add_right h4 _
    _ ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2 := by
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul (by omega : 2 * E ≤ 4 * E) (le_refl (d ^ 2))

lemma c52_d_le_four_E {d r L E : ℕ}
    (h2 : d ≤ 4 * r * L + 2 * E) (h8 : 8 * r * L ≤ d) :
    d ≤ 4 * E := by
  have h8eq : 8 * r * L = 2 * (4 * r * L) := by ring
  omega

lemma c52_part3_arith {k d r L E : ℕ} (hd : 1 ≤ d)
    (h1 : k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2)
    (h2 : 1 ≤ k → d ≤ 4 * r * L + 2 * E) :
    (320 * r ^ 4 * (L * L) < k * d ^ 2 →
      0 < E ∧ k * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * E * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ k * d ^ 2 →
      k ≤ 8 * E ∧ (8 * r * L ≤ d → 1 ≤ k → k * d ≤ 32 * E ^ 2)) := by
  constructor
  · intro hlt
    constructor
    · by_contra hE
      have hE0 : E = 0 := by omega
      subst hE0
      simp only [mul_zero, zero_mul, add_zero] at h1
      omega
    · omega
  · intro hge
    have hB : 320 * r ^ 4 * (L * L) ≤ 4 * E * d ^ 2 := by omega
    have h8Eeq : 8 * E * d ^ 2 = 2 * (4 * E * d ^ 2) := by ring
    have hkE : k * d ^ 2 ≤ 8 * E * d ^ 2 := by omega
    have hd2 : 0 < d ^ 2 := by
      rw [pow_two]
      exact Nat.mul_pos hd hd
    have hk : k ≤ 8 * E := Nat.le_of_mul_le_mul_right hkE hd2
    refine ⟨hk, fun h8rL hk1 => ?_⟩
    have hdE : d ≤ 4 * E := c52_d_le_four_E (h2 hk1) h8rL
    calc k * d ≤ (8 * E) * (4 * E) := Nat.mul_le_mul hk hdE
      _ = 32 * E ^ 2 := by ring

lemma c54_part1_small_d {k d r L E : ℕ}
    (h63 : k * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * E)
    (hdsmall : d ≤ 16 * r ^ 2) :
    k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2 :=
  c52_part1_of_small_d h63 hdsmall

lemma c54_part3_wrap {k d r L E : ℕ} (hd : 1 ≤ d)
    (h1 : k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2)
    (h2 : 1 ≤ k → d ≤ 4 * r * L + 2 * E) :
    (320 * r ^ 4 * (L * L) < k * d ^ 2 →
      0 < E ∧ k * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * E * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ k * d ^ 2 →
      k ≤ 8 * E ∧ (8 * r * L ≤ d → 1 ≤ k → k * d ≤ 32 * E ^ 2)) :=
  c52_part3_arith hd h1 h2

lemma c54_d_le_four_E_wrap {d r L E : ℕ}
    (h2 : d ≤ 4 * r * L + 2 * E) (h8 : 8 * r * L ≤ d) :
    d ≤ 4 * E :=
  c52_d_le_four_E h2 h8

lemma c55_couplerEndpoints_card_le {L : ℕ} (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))) :
    (couplerEndpoints L_edges).card ≤ 2 * L_edges.card := by
  unfold couplerEndpoints
  calc (L_edges.image Prod.fst ∪ L_edges.image Prod.snd).card
      ≤ (L_edges.image Prod.fst).card + (L_edges.image Prod.snd).card :=
        Finset.card_union_le _ _
    _ ≤ L_edges.card + L_edges.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * L_edges.card := by ring

lemma c55_gridBox_card_eq {L a b c d : ℕ} (hb : b ≤ L) (hd : d ≤ L) :
    (c4_gridBox L a b c d).card = (b - a) * (d - c) := by
  unfold c4_gridBox
  have hbij : (Finset.univ.filter (fun p : Fin L × Fin L => a ≤ p.1.val ∧ p.1.val < b ∧ c ≤ p.2.val ∧ p.2.val < d)).card
      = (Finset.Ico a b ×ˢ Finset.Ico c d).card := by
    apply Finset.card_bij (fun p _ => (p.1.val, p.2.val))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_Ico] at hq
      obtain ⟨⟨hqa1, hqa2⟩, ⟨hqc1, hqc2⟩⟩ := hq
      refine ⟨(⟨q.1, lt_of_lt_of_le hqa2 hb⟩, ⟨q.2, lt_of_lt_of_le hqc2 hd⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hqa1, hqa2, hqc1, hqc2⟩
      · rfl
  rw [hbij, Finset.card_product, Nat.card_Ico, Nat.card_Ico]

lemma c55_gridBox_univ {L : ℕ} : c4_gridBox L 0 L 0 L = Finset.univ := by
  ext p
  unfold c4_gridBox
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨Nat.zero_le _, p.1.isLt, Nat.zero_le _, p.2.isLt⟩

lemma c55_correctable_mono {n mx mz : Type} [Fintype n] [DecidableEq n]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) {A B : Finset n} (hAB : A ⊆ B) (hB : IsCorrectable C B) :
    IsCorrectable C A := by
  obtain ⟨hZ, hX⟩ := hB
  constructor
  · intro v hv hs
    exact hZ v hv (Finset.Subset.trans hs hAB)
  · intro u hu hs
    exact hX u hu (Finset.Subset.trans hs hAB)

lemma c55_isZCorrectable_empty {n mx mz : Type} [Fintype n] [DecidableEq n]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : IsZCorrectable C ∅ := by
  intro u _hu hs
  have hu0 : u = 0 := by
    funext j
    by_contra hj
    have hmem : j ∈ binSupport u := by
      simp only [binSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    have hmem2 := hs hmem
    simp at hmem2
  rw [hu0]
  exact Submodule.zero_mem _

lemma c55_shrinking_box_with_cross {L r d s x₀ x₁ y₀ y₁ : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hr : 1 ≤ r) (_hd : 1 ≤ d) (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hx₀ : x₀ ≤ x₁) (hx₁ : x₁ ≤ L) (hy₀ : y₀ ≤ y₁) (hy₁ : y₁ ≤ L)
    (hxs : x₁ - x₀ ≤ s) (hys : y₁ - y₀ ≤ s)
    (hbound : 4 * r * s + (c4_gridBox L x₀ x₁ y₀ y₁ ∩ couplerEndpoints L_edges).card < d) :
    IsCorrectable C (c4_gridBox L x₀ x₁ y₀ y₁) := by
  have h62 := target_62 C
  obtain ⟨hpart1, _hpart2, _hpart3, hpart4⟩ := h62
  have key : ∀ n : ℕ, ∀ x₀ x₁ y₀ y₁ : ℕ, (x₁ - x₀) + (y₁ - y₀) = n →
      x₀ ≤ x₁ → x₁ ≤ L → y₀ ≤ y₁ → y₁ ≤ L →
      x₁ - x₀ ≤ s → y₁ - y₀ ≤ s →
      4 * r * s + (c4_gridBox L x₀ x₁ y₀ y₁ ∩ couplerEndpoints L_edges).card < d →
      IsCorrectable C (c4_gridBox L x₀ x₁ y₀ y₁) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih x₀ x₁ y₀ y₁ hn hx₀ hx₁ hy₀ hy₁ hxs hys hbound
    by_cases hbase : x₁ - x₀ ≤ 2 * r ∨ y₁ - y₀ ≤ 2 * r
    · have hcard : (c4_gridBox L x₀ x₁ y₀ y₁).card < d := by
        rw [c55_gridBox_card_eq hx₁ hy₁]
        have h2 : (x₁ - x₀) * (y₁ - y₀) ≤ 2 * r * s := by
          rcases hbase with hb | hb
          · calc (x₁ - x₀) * (y₁ - y₀) ≤ (2 * r) * s := Nat.mul_le_mul hb hys
              _ = 2 * r * s := by ring
          · calc (x₁ - x₀) * (y₁ - y₀) ≤ s * (2 * r) := Nat.mul_le_mul hxs hb
              _ = 2 * r * s := by ring
        have h3 : 2 * r * s < d := by
          have hle : 2 * r * s ≤ 4 * r * s :=
            Nat.mul_le_mul (by omega) (le_refl s)
          omega
        exact lt_of_le_of_lt h2 h3
      exact (hpart1 d _ hdist hcard).1
    · have hdx : 2 * r < x₁ - x₀ := lt_of_not_ge (fun h => hbase (Or.inl h))
      have hdy : 2 * r < y₁ - y₀ := lt_of_not_ge (fun h => hbase (Or.inr h))
      set Inner := c4_gridBox L (x₀ + r) (x₁ - r) (y₀ + r) (y₁ - r) with hInner
      have hInnerSub : Inner ⊆ c4_gridBox L x₀ x₁ y₀ y₁ := by
        intro p hp
        simp only [hInner, c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨h1, h2, h3, h4⟩ := hp
        exact ⟨by omega, by omega, by omega, by omega⟩
      have hInnerCard : (Inner ∩ couplerEndpoints L_edges).card
          ≤ (c4_gridBox L x₀ x₁ y₀ y₁ ∩ couplerEndpoints L_edges).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_inter] at hp ⊢
        exact ⟨hInnerSub hp.1, hp.2⟩
      have hInnerBound : 4 * r * s + (Inner ∩ couplerEndpoints L_edges).card < d :=
        lt_of_le_of_lt (Nat.add_le_add_left hInnerCard _) hbound
      have hInnerCorr : IsCorrectable C Inner := by
        have hlt : (x₁ - r - (x₀ + r)) + (y₁ - r - (y₀ + r)) < n := by omega
        have hcorr := ih _ hlt (x₀ + r) (x₁ - r) (y₀ + r) (y₁ - r) rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hInnerBound
        exact hcorr
      set A_step := Inner \ couplerEndpoints L_edges with hA
      set B_step := c4_gridBox L x₀ x₁ y₀ y₁ \ A_step with hB
      have hAcorr : IsCorrectable C A_step :=
        c55_correctable_mono C Finset.sdiff_subset hInnerCorr
      have hBcard : B_step.card < d := by
        have hsub : B_step ⊆ (c4_gridBox L x₀ x₁ y₀ y₁ \ Inner)
            ∪ (c4_gridBox L x₀ x₁ y₀ y₁ ∩ couplerEndpoints L_edges) := by
          intro p hp
          simp only [hB, Finset.mem_sdiff] at hp
          by_cases hpI : p ∈ Inner
          · have hpS : p ∈ couplerEndpoints L_edges := by
              by_contra hnot
              exact hp.2 (Finset.mem_sdiff.mpr ⟨hpI, hnot⟩)
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp.1, hpS⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp.1, hpI⟩)
        have hframe : (c4_gridBox L x₀ x₁ y₀ y₁ \ Inner).card ≤ 4 * r * s := by
          have hcardBox : (c4_gridBox L x₀ x₁ y₀ y₁).card = (x₁ - x₀) * (y₁ - y₀) :=
            c55_gridBox_card_eq hx₁ hy₁
          have hcardInner : Inner.card = (x₁ - x₀ - 2 * r) * (y₁ - y₀ - 2 * r) := by
            have h := c55_gridBox_card_eq (L := L) (a := x₀ + r) (b := x₁ - r)
              (c := y₀ + r) (d := y₁ - r) (by omega) (by omega)
            have e1 : x₁ - r - (x₀ + r) = x₁ - x₀ - 2 * r := by omega
            have e2 : y₁ - r - (y₀ + r) = y₁ - y₀ - 2 * r := by omega
            rw [e1, e2] at h
            exact h
          have hsdiff : (c4_gridBox L x₀ x₁ y₀ y₁ \ Inner).card
              = (c4_gridBox L x₀ x₁ y₀ y₁).card - Inner.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hInnerSub]
          rw [hsdiff, hcardBox, hcardInner]
          exact c52_box_frame_card_le hxs hys (le_of_lt hdx) (le_of_lt hdy)
        calc B_step.card ≤ ((c4_gridBox L x₀ x₁ y₀ y₁ \ Inner)
              ∪ (c4_gridBox L x₀ x₁ y₀ y₁ ∩ couplerEndpoints L_edges)).card :=
              Finset.card_le_card hsub
          _ ≤ (c4_gridBox L x₀ x₁ y₀ y₁ \ Inner).card
              + (c4_gridBox L x₀ x₁ y₀ y₁ ∩ couplerEndpoints L_edges).card :=
              Finset.card_union_le _ _
          _ ≤ 4 * r * s + (c4_gridBox L x₀ x₁ y₀ y₁ ∩ couplerEndpoints L_edges).card :=
              Nat.add_le_add_right hframe _
          _ < d := hbound
      have hBcorr : IsCorrectable C B_step := (hpart1 d _ hdist hBcard).1
      have hdisj : Disjoint A_step B_step := by
        rw [Finset.disjoint_left]
        intro p hpA hpB
        rw [hB] at hpB
        exact (Finset.mem_sdiff.mp hpB).2 hpA
      have hunion : A_step ∪ B_step = c4_gridBox L x₀ x₁ y₀ y₁ := by
        ext p
        simp only [hA, hB, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩)
          · exact hInnerSub hp
          · exact hp
        · intro hp
          by_cases hpA : p ∈ Inner ∧ p ∉ couplerEndpoints L_edges
          · exact Or.inl hpA
          · exact Or.inr ⟨hp, fun h => hpA ⟨h.1, h.2⟩⟩
      have hshieldX : ∀ (i : mx), (∃ j ∈ A_step, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A_step ∪ B_step := by
        intro i hi j hj
        obtain ⟨p, hpA, hpX⟩ := hi
        have hpInner : p ∈ Inner := (Finset.mem_sdiff.mp hpA).1
        have hpS : p ∉ couplerEndpoints L_edges := (Finset.mem_sdiff.mp hpA).2
        have hmem : j ∈ c4_gridBox L x₀ x₁ y₀ y₁ := by
          have hdistle : gridChebyshevDist p j ≤ r := by
            rcases hemb.1 i p j hpX hj with h | h
            · exact h
            · exfalso
              rcases h with h | h
              · apply hpS
                unfold couplerEndpoints
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, j), h, rfl⟩)
              · apply hpS
                unfold couplerEndpoints
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, p), h, rfl⟩)
          have hpInner' : x₀ + r ≤ p.1.val ∧ p.1.val < x₁ - r ∧ y₀ + r ≤ p.2.val ∧ p.2.val < y₁ - r := by
            have htmp := hpInner
            simp only [hInner, c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and] at htmp
            exact htmp
          simp only [c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and]
          unfold gridChebyshevDist at hdistle
          omega
        by_cases hjA : j ∈ A_step
        · exact Finset.mem_union_left _ hjA
        · exact Finset.mem_union_right _ (by rw [hB]; exact Finset.mem_sdiff.mpr ⟨hmem, hjA⟩)
      have hshieldZ : ∀ (i : mz), (∃ j ∈ A_step, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A_step ∪ B_step := by
        intro i hi j hj
        obtain ⟨p, hpA, hpZ⟩ := hi
        have hpInner : p ∈ Inner := (Finset.mem_sdiff.mp hpA).1
        have hpS : p ∉ couplerEndpoints L_edges := (Finset.mem_sdiff.mp hpA).2
        have hmem : j ∈ c4_gridBox L x₀ x₁ y₀ y₁ := by
          have hdistle : gridChebyshevDist p j ≤ r := by
            rcases hemb.2 i p j hpZ hj with h | h
            · exact h
            · exfalso
              rcases h with h | h
              · apply hpS
                unfold couplerEndpoints
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, j), h, rfl⟩)
              · apply hpS
                unfold couplerEndpoints
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, p), h, rfl⟩)
          have hpInner' : x₀ + r ≤ p.1.val ∧ p.1.val < x₁ - r ∧ y₀ + r ≤ p.2.val ∧ p.2.val < y₁ - r := by
            have htmp := hpInner
            simp only [hInner, c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and] at htmp
            exact htmp
          simp only [c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and]
          unfold gridChebyshevDist at hdistle
          omega
        by_cases hjA : j ∈ A_step
        · exact Finset.mem_union_left _ hjA
        · exact Finset.mem_union_right _ (by rw [hB]; exact Finset.mem_sdiff.mpr ⟨hmem, hjA⟩)
      have hcorr := hpart4 A_step B_step hdisj hAcorr hBcorr hshieldX hshieldZ
      rwa [hunion] at hcorr
  exact key _ x₀ x₁ y₀ y₁ rfl hx₀ hx₁ hy₀ hy₁ hxs hys hbound

lemma c55_target75_part2 {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hk : 1 ≤ cssLogicalDimZ C) :
    d ≤ 4 * r * L + 2 * L_edges.card := by
  by_contra hnot
  have hlt : 4 * r * L + 2 * L_edges.card < d := lt_of_not_ge hnot
  have hSle : (couplerEndpoints L_edges).card ≤ 2 * L_edges.card :=
    c55_couplerEndpoints_card_le L_edges
  have hbound : 4 * r * L + (c4_gridBox L 0 L 0 L ∩ couplerEndpoints L_edges).card < d := by
    have h1 : (c4_gridBox L 0 L 0 L ∩ couplerEndpoints L_edges).card ≤ (couplerEndpoints L_edges).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hcorr : IsCorrectable C (c4_gridBox L 0 L 0 L) :=
    c55_shrinking_box_with_cross C L_edges hr hd hdist hemb (Nat.zero_le L) (le_refl L)
      (Nat.zero_le L) (le_refl L) (by simp) (by simp) hbound
  rw [c55_gridBox_univ] at hcorr
  have h62 := target_62 C
  have hle := h62.2.1 Finset.univ ∅ ∅ (by simp) hcorr.2 (c55_isZCorrectable_empty C)
  simp at hle
  omega

lemma c56_target75_part1_small_d {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hsmall : d ≤ 16 * r ^ 2) :
    cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 := by
  have h63 := ((target_63 C hL hr hd hdist).2 L_edges hemb).1
  exact c52_part1_of_small_d h63 hsmall

lemma c56_target75_part2_wrap {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges) (hk : 1 ≤ cssLogicalDimZ C) :
    d ≤ 4 * r * L + 2 * L_edges.card :=
  c55_target75_part2 C L_edges hr hd hdist hemb hk

lemma c56_target75_part3_wrap {k d r L E : ℕ} (hd : 1 ≤ d)
    (h1 : k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2)
    (h2 : 1 ≤ k → d ≤ 4 * r * L + 2 * E) :
    (320 * r ^ 4 * (L * L) < k * d ^ 2 →
      0 < E ∧ k * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * E * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ k * d ^ 2 →
      k ≤ 8 * E ∧ (8 * r * L ≤ d → 1 ≤ k → k * d ≤ 32 * E ^ 2)) :=
  c52_part3_arith hd h1 h2

lemma c56_target75_of_part1 {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (_hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (h1 : cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) :
    (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
    (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) ∧
    ((320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
      0 < L_edges.card ∧
      cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      cssLogicalDimZ C ≤ 8 * L_edges.card ∧
      (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C → cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2))) := by
  refine ⟨h1, fun hk => c55_target75_part2 C L_edges hr hd hdist hemb hk, ?_⟩
  exact c52_part3_arith hd h1 (fun hk => c55_target75_part2 C L_edges hr hd hdist hemb hk)

lemma c56_cssLogicalDimZ_le {L d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) :
    cssLogicalDimZ C ≤ L * L := by
  have hempty : IsCorrectable C (∅ : Finset (Fin L × Fin L)) :=
    ((target_62 C).1 d ∅ hdist (by simp; omega)).1
  have hle := (target_62 C).2.1 ∅ ∅ Finset.univ (by simp) hempty.2 hempty.1
  simpa using hle

lemma c56_mem_box {L a b c d : ℕ} {p : Fin L × Fin L} :
    p ∈ c4_gridBox L a b c d ↔ a ≤ p.1.val ∧ p.1.val < b ∧ c ≤ p.2.val ∧ p.2.val < d := by
  simp [c4_gridBox]

lemma c56_cheb_gt {L r : ℕ} {p q : Fin L × Fin L}
    (h : p.1.val + r < q.1.val ∨ q.1.val + r < p.1.val ∨
      p.2.val + r < q.2.val ∨ q.2.val + r < p.2.val) :
    r < gridChebyshevDist p q := by
  simp [gridChebyshevDist]
  omega

lemma c56_correctable_of_card_lt {L d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (hdist : HasDistanceAtLeast C d)
    (A : Finset (Fin L × Fin L)) (hA : A.card < d) : IsCorrectable C A :=
  ((target_62 C).1 d A hdist hA).1

def c56_tileBox (L s P i j : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (i * P) (min L (i * P + s)) (j * P) (min L (j * P + s))

def c56_intTile (L s P r i j : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (i * P + r) (min L (i * P + s) - r) (j * P + r) (min L (j * P + s) - r)

def c56_stripBox (L s P r i j t : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (i * P + r) (min L (i * P + s) - r) (j * P + r + t * r)
    (min (min L (j * P + s) - r) (j * P + r + t * r + r))

def c56_hBox (L s P r i j : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (i * P + r) (min L (i * P + s) - r) (j * P + s) (min L ((j + 1) * P))

def c56_vBox (L s P i j : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (i * P + s) (min L ((i + 1) * P)) (j * P) (min L (j * P + s))

def c56_cornerBox (L s P i j : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (i * P + s) (min L ((i + 1) * P)) (j * P + s) (min L ((j + 1) * P))

def c56_leftTrim (L s P r i j : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (i * P) (min L (i * P + r)) (j * P + s) (min L ((j + 1) * P))

def c56_rightTrim (L s P r i j : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (min L (i * P + s) - r) (min L (i * P + s)) (j * P + s) (min L ((j + 1) * P))

def c56_partA (L s P r d : ℕ) (S : Finset (Fin L × Fin L)) (i j t : ℕ) :
    Finset (Fin L × Fin L) :=
  if 4 * r * s + (c56_tileBox L s P i j ∩ S).card < d then
    (if t = 0 then c56_tileBox L s P i j \ S else ∅)
  else if t % 2 = 0 then c56_stripBox L s P r i j t \ S else ∅

def c56_partB1 (L s P r : ℕ) (S : Finset (Fin L × Fin L)) (i j k : ℕ) :
    Finset (Fin L × Fin L) :=
  if k = 0 then c56_hBox L s P r i j \ S else c56_vBox L s P i j \ S

def c56_partB2 (L s P r d : ℕ) (S : Finset (Fin L × Fin L)) (i j t : ℕ) :
    Finset (Fin L × Fin L) :=
  if 4 * r * s + (c56_tileBox L s P i j ∩ S).card < d then ∅
  else if t % 2 = 1 then c56_stripBox L s P r i j t \ S else ∅

lemma c57_arith_part3 {k d r L E : ℕ} (hd : 1 ≤ d)
    (h1 : k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2)
    (h2 : 1 ≤ k → d ≤ 4 * r * L + 2 * E) :
    (320 * r ^ 4 * (L * L) < k * d ^ 2 →
      0 < E ∧ k * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * E * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ k * d ^ 2 →
      k ≤ 8 * E ∧ (8 * r * L ≤ d → 1 ≤ k → k * d ≤ 32 * E ^ 2)) :=
  c56_target75_part3_wrap hd h1 h2

lemma c58_target75_part1_small {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hsmall : d ≤ 16 * r ^ 2) :
    cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 :=
  c56_target75_part1_small_d C L_edges hL hr hd hdist hemb hsmall

lemma c58_target75_part2 {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges) (hk : 1 ≤ cssLogicalDimZ C) :
    d ≤ 4 * r * L + 2 * L_edges.card :=
  c56_target75_part2_wrap C L_edges hr hd hdist hemb hk

lemma c58_target75_of_part1 {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (h1 : cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) :
    (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
    (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) ∧
    ((320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
      0 < L_edges.card ∧
      cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      cssLogicalDimZ C ≤ 8 * L_edges.card ∧
      (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C → cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2))) :=
  c56_target75_of_part1 C L_edges hL hr hd hdist hemb h1

lemma c58_target75_part1_cases {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hlarge : 16 * r ^ 2 < d →
      cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) :
    cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 := by
  by_cases hsmall : d ≤ 16 * r ^ 2
  · exact c56_target75_part1_small_d C L_edges hL hr hd hdist hemb hsmall
  · exact hlarge (by omega)

lemma c58_arith_part3 {k d r L E : ℕ} (hd : 1 ≤ d)
    (h1 : k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2)
    (h2 : 1 ≤ k → d ≤ 4 * r * L + 2 * E) :
    (320 * r ^ 4 * (L * L) < k * d ^ 2 →
      0 < E ∧ k * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * E * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ k * d ^ 2 →
      k ≤ 8 * E ∧ (8 * r * L ≤ d → 1 ≤ k → k * d ≤ 32 * E ^ 2)) :=
  c57_arith_part3 hd h1 h2

lemma c58_couplerEndpoints_card_le {L : ℕ}
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))) :
    (couplerEndpoints L_edges).card ≤ 2 * L_edges.card :=
  c55_couplerEndpoints_card_le L_edges

lemma c58_shrinking_box_with_cross {L r d s x₀ x₁ y₀ y₁ : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hx₀ : x₀ ≤ x₁) (hx₁ : x₁ ≤ L) (hy₀ : y₀ ≤ y₁) (hy₁ : y₁ ≤ L)
    (hxs : x₁ - x₀ ≤ s) (hys : y₁ - y₀ ≤ s)
    (hbound : 4 * r * s + (c4_gridBox L x₀ x₁ y₀ y₁ ∩ couplerEndpoints L_edges).card < d) :
    IsCorrectable C (c4_gridBox L x₀ x₁ y₀ y₁) :=
  c55_shrinking_box_with_cross C L_edges hr hd hdist hemb hx₀ hx₁ hy₀ hy₁ hxs hys hbound

lemma c58_cssLogicalDimZ_le {L d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) :
    cssLogicalDimZ C ≤ L * L :=
  c56_cssLogicalDimZ_le C hd hdist

lemma c58_correctable_of_card_lt {L d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (hdist : HasDistanceAtLeast C d)
    (A : Finset (Fin L × Fin L)) (hA : A.card < d) : IsCorrectable C A :=
  c56_correctable_of_card_lt C hdist A hA

lemma c59_biUnion_correctable {L r : ℕ} {mx mz ι : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz] [DecidableEq ι]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hemb : IsGridEmbedded C r L_edges) (I : Finset ι) (F : ι → Finset (Fin L × Fin L))
    (hcorr : ∀ i ∈ I, IsCorrectable C (F i))
    (hnoS : ∀ i ∈ I, Disjoint (F i) (couplerEndpoints L_edges))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ p ∈ F i, ∀ q ∈ F j, r < gridChebyshevDist p q) :
    IsCorrectable C (I.biUnion F) := by
  have h62 := target_62 C
  have hpart3 := h62.2.2.1 (ι := {i // i ∈ I})
  have hemb2 : ∀ p q : Fin L × Fin L, ((∃ i : mx, C.HX i p ≠ 0 ∧ C.HX i q ≠ 0) ∨ (∃ i : mz, C.HZ i p ≠ 0 ∧ C.HZ i q ≠ 0)) → gridChebyshevDist p q ≤ r ∨ (p, q) ∈ L_edges ∨ (q, p) ∈ L_edges := by
    intro p q h
    rcases h with ⟨i, hi, hqi⟩ | ⟨i, hi, hqi⟩
    · exact hemb.1 i p q hi hqi
    · exact hemb.2 i p q hi hqi
  have hmain := hpart3 (fun i => F i.1) (by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hp hq
    have hne : a.1 ≠ b.1 := by
      intro hEq
      apply hab
      exact Subtype.ext hEq
    have hlt := hsep a.1 a.2 b.1 b.2 hne p hp p hq
    have h0 : gridChebyshevDist p p = 0 := by simp [gridChebyshevDist]
    omega) (by
    intro i
    exact hcorr i.1 i.2) (by
    intro i a b hab hpa
    obtain ⟨⟨p, hp, hpi⟩, ⟨q, hq, hqi⟩⟩ := hpa
    have hne : a.1 ≠ b.1 := by
      intro hEq
      apply hab
      exact Subtype.ext hEq
    have hpS : p ∉ couplerEndpoints L_edges := by
      have hd := hnoS a.1 a.2
      rw [Finset.disjoint_left] at hd
      exact hd hp
    have hdist := hsep a.1 a.2 b.1 b.2 hne p hp q hq
    have he := hemb2 p q (Or.inl ⟨i, hpi, hqi⟩)
    rcases he with h | h | h
    · omega
    · exact hpS (by simp [couplerEndpoints]; exact Or.inl ⟨q.1, q.2, h⟩)
    · exact hpS (by simp [couplerEndpoints]; exact Or.inr ⟨q.1, q.2, h⟩)) (by
    intro i a b hab hpa
    obtain ⟨⟨p, hp, hpi⟩, ⟨q, hq, hqi⟩⟩ := hpa
    have hne : a.1 ≠ b.1 := by
      intro hEq
      apply hab
      exact Subtype.ext hEq
    have hpS : p ∉ couplerEndpoints L_edges := by
      have hd := hnoS a.1 a.2
      rw [Finset.disjoint_left] at hd
      exact hd hp
    have hdist := hsep a.1 a.2 b.1 b.2 hne p hp q hq
    have he := hemb2 p q (Or.inr ⟨i, hpi, hqi⟩)
    rcases he with h | h | h
    · omega
    · exact hpS (by simp [couplerEndpoints]; exact Or.inl ⟨q.1, q.2, h⟩)
    · exact hpS (by simp [couplerEndpoints]; exact Or.inr ⟨q.1, q.2, h⟩))
  have heq : Finset.univ.biUnion (fun i : {i // i ∈ I} => F i.1) = I.biUnion F := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hp⟩
      exact ⟨i, hi, hp⟩
    · rintro ⟨i, hi, hp⟩
      exact ⟨⟨i, hi⟩, hp⟩
  rw [heq] at hmain
  exact hmain

lemma c60_target75_part1_small_wrap {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hsmall : d ≤ 16 * r ^ 2) :
    cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 :=
  c58_target75_part1_small C L_edges hL hr hd hdist hemb hsmall

lemma c60_target75_part2_wrap {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges) (hk : 1 ≤ cssLogicalDimZ C) :
    d ≤ 4 * r * L + 2 * L_edges.card :=
  c58_target75_part2 C L_edges hr hd hdist hemb hk

lemma c60_strip_card_le {L r t : ℕ} (S : Finset (Fin L × Fin L)) :
    ((Finset.univ.filter (fun p : Fin L × Fin L => p.2.val / (r + 1) = t)) \ S).card
      ≤ (r + 1) * L := by
  have hle : ((Finset.univ.filter (fun p : Fin L × Fin L => p.2.val / (r + 1) = t)) \ S).card
      ≤ (Finset.univ.filter (fun p : Fin L × Fin L => p.2.val / (r + 1) = t)).card :=
    Finset.card_le_card Finset.sdiff_subset
  have hinj : Set.InjOn (fun p : Fin L × Fin L => (p.1, p.2.val % (r + 1)))
      (Finset.univ.filter (fun p : Fin L × Fin L => p.2.val / (r + 1) = t)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    have hmod : p.2.val % (r + 1) = q.2.val % (r + 1) := h2
    have hdiv : p.2.val / (r + 1) = q.2.val / (r + 1) := by rw [hp, hq]
    have hp2 : p.2.val = q.2.val := by
      have e1 := Nat.div_add_mod p.2.val (r + 1)
      have e2 := Nat.div_add_mod q.2.val (r + 1)
      rw [hp] at e1
      rw [hq] at e2
      omega
    exact Prod.ext h1 (Fin.ext hp2)
  have hcard := Finset.card_le_card_of_injOn (fun p : Fin L × Fin L => (p.1, p.2.val % (r + 1)))
    (s := Finset.univ.filter (fun p : Fin L × Fin L => p.2.val / (r + 1) = t))
    (t := Finset.univ ×ˢ Finset.range (r + 1)) (by
      intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact Nat.mod_lt _ (Nat.succ_pos r)) hinj
  have hprod : (Finset.univ ×ˢ Finset.range (r + 1) : Finset (Fin L × ℕ)).card = L * (r + 1) := by
    simp [Finset.card_product]
  have hcomm : (r + 1) * L = L * (r + 1) := by ring
  omega

lemma c60_strip_separated {L r t₁ t₂ : ℕ} {p q : Fin L × Fin L}
    (hp : p.2.val / (r + 1) = t₁) (hq : q.2.val / (r + 1) = t₂)
    (hpar : t₁ % 2 = t₂ % 2) (hne : t₁ ≠ t₂) :
    r < gridChebyshevDist p q := by
  apply c56_cheb_gt
  have hlt : t₁ < t₂ ∨ t₂ < t₁ := Nat.lt_or_gt_of_ne hne
  have hge : t₁ + 1 < t₂ ∨ t₂ + 1 < t₁ := by omega
  have hpm : p.2.val % (r + 1) < r + 1 := Nat.mod_lt _ (Nat.succ_pos r)
  have hqm : q.2.val % (r + 1) < r + 1 := Nat.mod_lt _ (Nat.succ_pos r)
  have ep := Nat.div_add_mod p.2.val (r + 1)
  have eq := Nat.div_add_mod q.2.val (r + 1)
  rw [hp] at ep
  rw [hq] at eq
  rcases hge with h | h
  · right; right; left
    have hmul : (r + 1) * (t₁ + 2) ≤ (r + 1) * t₂ := Nat.mul_le_mul_left _ (by omega)
    have e1 : (r + 1) * (t₁ + 2) = (r + 1) * t₁ + 2 * (r + 1) := by ring
    omega
  · right; right; right
    have hmul : (r + 1) * (t₂ + 2) ≤ (r + 1) * t₁ := Nat.mul_le_mul_left _ (by omega)
    have e1 : (r + 1) * (t₂ + 2) = (r + 1) * t₂ + 2 * (r + 1) := by ring
    omega

lemma c60_target75_part1_le_s {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hlarge : 16 * r ^ 2 < d) (hLs : L ≤ (d - 1) / (8 * r)) :
    cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 := by
  set S := couplerEndpoints L_edges with hS
  set s := (d - 1) / (8 * r) with hs
  have h8 : 8 * r * s ≤ d - 1 := by
    have hpos : 0 < 8 * r := by omega
    have := Nat.div_mul_le_self (d - 1) (8 * r)
    calc 8 * r * s = s * (8 * r) := by ring
      _ ≤ d - 1 := this
  have hstrip_lt : ∀ t : ℕ,
      ((Finset.univ.filter (fun p : Fin L × Fin L => p.2.val / (r + 1) = t)) \ S).card < d := by
    intro t
    have h1 := c60_strip_card_le (L := L) (r := r) (t := t) S
    have h2 : (r + 1) * L ≤ 2 * r * s := by
      have hr1 : r + 1 ≤ 2 * r := by omega
      calc (r + 1) * L ≤ (2 * r) * s := Nat.mul_le_mul hr1 hLs
        _ = 2 * r * s := by ring
    have h3 : 2 * r * s < d := by
      have hle : 2 * r * s ≤ 8 * r * s := by
        have h := Nat.mul_le_mul_right s (show 2 * r ≤ 8 * r by omega)
        calc 2 * r * s = (2 * r) * s := by ring
          _ ≤ (8 * r) * s := h
          _ = 8 * r * s := by ring
      omega
    omega
  let strip : ℕ → Finset (Fin L × Fin L) :=
    fun t => (Finset.univ.filter (fun p : Fin L × Fin L => p.2.val / (r + 1) = t)) \ S
  let I0 : Finset ℕ := (Finset.range (L + 1)).filter (fun t => t % 2 = 0)
  let I1 : Finset ℕ := (Finset.range (L + 1)).filter (fun t => t % 2 = 1)
  have hcorr : ∀ (I : Finset ℕ) (t : ℕ), t ∈ I → IsCorrectable C (strip t) := by
    intro I t ht
    exact c58_correctable_of_card_lt C hdist (strip t) (hstrip_lt t)
  have hnoS : ∀ (I : Finset ℕ) (t : ℕ), t ∈ I → Disjoint (strip t) S := by
    intro I t ht
    rw [Finset.disjoint_left]
    intro p hp
    exact (Finset.mem_sdiff.mp hp).2
  have hsep : ∀ (I : Finset ℕ) (par : ℕ), I = (Finset.range (L + 1)).filter (fun t => t % 2 = par) →
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ p ∈ strip i, ∀ q ∈ strip j, r < gridChebyshevDist p q := by
    intro I par hI i hi j hj hij p hp q hq
    rw [hI] at hi hj
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    simp only [strip, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact c60_strip_separated hp.1 hq.1 (by rw [hi.2, hj.2]) hij
  have hA0 : IsCorrectable C (I0.biUnion strip) :=
    c59_biUnion_correctable C L_edges hemb I0 strip
      (fun i hi => hcorr I0 i hi) (fun i hi => hnoS I0 i hi)
      (hsep I0 0 rfl)
  have hB0 : IsCorrectable C (I1.biUnion strip) :=
    c59_biUnion_correctable C L_edges hemb I1 strip
      (fun i hi => hcorr I1 i hi) (fun i hi => hnoS I1 i hi)
      (hsep I1 1 rfl)
  have hunion : I0.biUnion strip ∪ I1.biUnion strip ∪ S = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hpS : p ∈ S
    · right; exact hpS
    · have ht : p.2.val / (r + 1) < L + 1 := by
        have hlt : p.2.val / (r + 1) ≤ p.2.val := Nat.div_le_self _ _
        have : p.2.val < L := p.2.isLt
        omega
      have hpar : (p.2.val / (r + 1)) % 2 = 0 ∨ (p.2.val / (r + 1)) % 2 = 1 := by omega
      have hmem : p ∈ strip (p.2.val / (r + 1)) := by
        simp only [strip, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpS
      rcases hpar with h0 | h1
      · left; left
        exact ⟨p.2.val / (r + 1), by simp [I0, ht, h0], hmem⟩
      · left; right
        exact ⟨p.2.val / (r + 1), by simp [I1, ht, h1], hmem⟩
  have hk_le : cssLogicalDimZ C ≤ S.card := by
    have h62 := (target_62 C).2.1 (I0.biUnion strip) (I1.biUnion strip) S hunion hA0.2 hB0.1
    exact h62
  have hScard : S.card ≤ 2 * L_edges.card := c58_couplerEndpoints_card_le L_edges
  calc cssLogicalDimZ C * d ^ 2 ≤ S.card * d ^ 2 := Nat.mul_le_mul_right _ hk_le
    _ ≤ (2 * L_edges.card) * d ^ 2 := Nat.mul_le_mul_right _ hScard
    _ = 2 * L_edges.card * d ^ 2 := by ring
    _ ≤ 4 * L_edges.card * d ^ 2 := by
        have h := Nat.mul_le_mul_right (d ^ 2) (show 2 * L_edges.card ≤ 4 * L_edges.card by omega)
        calc 2 * L_edges.card * d ^ 2 = (2 * L_edges.card) * d ^ 2 := by ring
          _ ≤ (4 * L_edges.card) * d ^ 2 := h
          _ = 4 * L_edges.card * d ^ 2 := by ring
    _ ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 := Nat.le_add_left _ _

lemma c60_union_correctable_of_separated {L r : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hemb : IsGridEmbedded C r L_edges) (A B : Finset (Fin L × Fin L))
    (hA : IsCorrectable C A) (hB : IsCorrectable C B)
    (hnoA : Disjoint A (couplerEndpoints L_edges))
    (hnoB : Disjoint B (couplerEndpoints L_edges))
    (hsep : ∀ p ∈ A, ∀ q ∈ B, r < gridChebyshevDist p q) :
    IsCorrectable C (A ∪ B) := by
  have hsymm : ∀ p q : Fin L × Fin L, gridChebyshevDist p q = gridChebyshevDist q p := by
    intro p q
    simp only [gridChebyshevDist]
    have h1 : ((p.1.val : ℤ) - (q.1.val : ℤ)).natAbs = ((q.1.val : ℤ) - (p.1.val : ℤ)).natAbs := by
      rw [← Int.natAbs_neg ((p.1.val : ℤ) - (q.1.val : ℤ))]
      congr 1
      ring
    have h2 : ((p.2.val : ℤ) - (q.2.val : ℤ)).natAbs = ((q.2.val : ℤ) - (p.2.val : ℤ)).natAbs := by
      rw [← Int.natAbs_neg ((p.2.val : ℤ) - (q.2.val : ℤ))]
      congr 1
      ring
    rw [h1, h2]
  have hcorr : IsCorrectable C ((Finset.univ : Finset Bool).biUnion (fun b => if b then A else B)) := by
    apply c59_biUnion_correctable C L_edges hemb
    · intro b _
      cases b with
      | false => simpa using hB
      | true => simpa using hA
    · intro b _
      cases b with
      | false => simpa using hnoB
      | true => simpa using hnoA
    · intro b _ b' _ hb p hp q hq
      cases b with
      | false =>
        cases b' with
        | false => exact absurd rfl hb
        | true =>
          simp only [Bool.false_eq_true, ite_false, ite_true] at hp hq
          rw [hsymm p q]
          exact hsep q hq p hp
      | true =>
        cases b' with
        | false =>
          simp only [ite_true, Bool.false_eq_true, ite_false] at hp hq
          exact hsep p hp q hq
        | true => exact absurd rfl hb
  have heq : (Finset.univ : Finset Bool).biUnion (fun b => if b then A else B) = A ∪ B := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨b, hb⟩
      cases b with
      | false => exact Or.inr hb
      | true => exact Or.inl hb
    · rintro (h | h)
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
  rw [heq] at hcorr
  exact hcorr

lemma c61_d_sq_le {d r s : ℕ} (h : d ≤ 8 * r * (s + r)) :
    d ^ 2 ≤ 64 * r ^ 2 * (s + r) ^ 2 := by
  have h2 : d * d ≤ (8 * r * (s + r)) * (8 * r * (s + r)) := Nat.mul_le_mul h h
  nlinarith [h2]

lemma c61_bad_card_arith {badX badY P r L d : ℕ}
    (hX : badX * P ≤ 3 * r * L) (hY : badY * P ≤ r * L)
    (hd : d ^ 2 ≤ 64 * r ^ 2 * P ^ 2) :
    (badX * badY) * d ^ 2 ≤ 192 * r ^ 4 * (L * L) := by
  have h1 : (badX * P) * (badY * P) ≤ (3 * r * L) * (r * L) :=
    Nat.mul_le_mul hX hY
  have h2 : (badX * badY) * d ^ 2 ≤ (badX * badY) * (64 * r ^ 2 * P ^ 2) :=
    Nat.mul_le_mul_left _ hd
  nlinarith [h1, h2]

lemma c61_target75_part1_of_gt_s {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hgt : 16 * r ^ 2 < d → (d - 1) / (8 * r) < L →
      cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) :
    cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 := by
  apply c58_target75_part1_cases C L_edges hL hr hd hdist hemb
  intro hlarge
  by_cases hLs : L ≤ (d - 1) / (8 * r)
  · exact c60_target75_part1_le_s C L_edges hL hr hd hdist hemb hlarge hLs
  · exact hgt hlarge (by omega)

lemma c61_target75_of_gt_s {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hgt : 16 * r ^ 2 < d → (d - 1) / (8 * r) < L →
      cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) :
    (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
    (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) ∧
    ((320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
      0 < L_edges.card ∧
      cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      cssLogicalDimZ C ≤ 8 * L_edges.card ∧
      (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C → cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2))) :=
  c58_target75_of_part1 C L_edges hL hr hd hdist hemb
    (c61_target75_part1_of_gt_s C L_edges hL hr hd hdist hemb hgt)

lemma c62_interval_filter_card {P w a : ℕ} (hw : w ≤ P) (hP : 0 < P) :
    ((Finset.Ico a (a + P)).filter (fun u => P - w ≤ u % P)).card = w := by
  have hcard : ((Finset.Ico a (a + P)).filter (fun u => P - w ≤ u % P)).card =
      (Finset.Ico (P - w) P).card := by
    apply Finset.card_bij (fun u _ => u % P)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Ico] at hu ⊢
      exact ⟨hu.2, Nat.mod_lt u hP⟩
    · intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
      rcases le_total u₁ u₂ with hle | hle
      · have hdvd : P ∣ u₂ - u₁ := (Nat.modEq_iff_dvd' hle).mp h
        rcases Nat.eq_zero_or_pos (u₂ - u₁) with hz | hpos
        · omega
        · have hle2 : P ≤ u₂ - u₁ := Nat.le_of_dvd hpos hdvd
          omega
      · have hdvd : P ∣ u₁ - u₂ := (Nat.modEq_iff_dvd' hle).mp h.symm
        rcases Nat.eq_zero_or_pos (u₁ - u₂) with hz | hpos
        · omega
        · have hle2 : P ≤ u₁ - u₂ := Nat.le_of_dvd hpos hdvd
          omega
    · intro t ht
      simp only [Finset.mem_Ico] at ht
      have hd : (t + P - a % P) % P < P := Nat.mod_lt _ hP
      have hc : a % P < P := Nat.mod_lt _ hP
      have hmod : (a + (t + P - a % P) % P) % P = t := by
        have e1 : (t + P - a % P) % P ≡ t + P - a % P [MOD P] := Nat.mod_modEq _ _
        have e2 : a ≡ a % P [MOD P] := (Nat.mod_modEq a P).symm
        have hsum := e2.add e1
        have heq : a % P + (t + P - a % P) = t + P := by omega
        rw [heq] at hsum
        have e3 : t + P ≡ t [MOD P] := by
          show (t + P) % P = t % P
          rw [Nat.add_mod_right]
        have hfinal := hsum.trans e3
        have hfinal' : (a + (t + P - a % P) % P) % P = t % P := hfinal
        rw [Nat.mod_eq_of_lt ht.2] at hfinal'
        exact hfinal'
      refine ⟨a + (t + P - a % P) % P, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hmod]
        exact ht.1
      · exact hmod
  rw [hcard, Nat.card_Ico]
  omega

lemma c62_mod_tail_card_mul_le (N P w : ℕ) (hw : w ≤ P) (hP : 0 < P) :
    ((Finset.range N).filter (fun u => P - w ≤ u % P)).card * P ≤ w * N := by
  refine Nat.strong_induction_on N ?_
  intro N IH
  by_cases hNP : N < P
  · have hset : (Finset.range N).filter (fun u => P - w ≤ u % P) =
        Finset.Ico (P - w) N := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        have hmod : u % P = u := Nat.mod_eq_of_lt (lt_trans h1 hNP)
        omega
      · rintro ⟨h1, h2⟩
        have hmod : u % P = u := Nat.mod_eq_of_lt (lt_trans h2 hNP)
        omega
    rw [hset, Nat.card_Ico]
    by_cases hcase : P - w ≤ N
    · have ha : N - (P - w) ≤ w := by omega
      have h1 : (N - (P - w)) * (P - w) ≤ w * (P - w) :=
        Nat.mul_le_mul ha (le_refl _)
      have hPeq : (P - w) + w = P := Nat.sub_add_cancel hw
      calc (N - (P - w)) * P = (N - (P - w)) * ((P - w) + w) := by rw [hPeq]
        _ = (N - (P - w)) * (P - w) + (N - (P - w)) * w := Nat.mul_add _ _ _
        _ ≤ w * (P - w) + w * (N - (P - w)) := by
          rw [Nat.mul_comm (N - (P - w)) w]
          exact Nat.add_le_add_right h1 _
        _ = w * N := by
          rw [← Nat.mul_add]
          congr 1
          omega
    · have hz : N - (P - w) = 0 := by omega
      rw [hz]
      simp
  · have hPN : P ≤ N := by omega
    have hsplit : Finset.range N =
        Finset.range (N - P) ∪ Finset.Ico (N - P) N := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.sub_le N P)]
    have hdisj : Disjoint (Finset.range (N - P)) (Finset.Ico (N - P) N) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_range, Finset.mem_Ico] at hu1 hu2
      omega
    have hdisjf : Disjoint ((Finset.range (N - P)).filter (fun u => P - w ≤ u % P))
        ((Finset.Ico (N - P) N).filter (fun u => P - w ≤ u % P)) := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro u hu1 hu2
      exact hdisj (Finset.mem_filter.mp hu1).1 (Finset.mem_filter.mp hu2).1
    have hcard : ((Finset.range N).filter (fun u => P - w ≤ u % P)).card =
        ((Finset.range (N - P)).filter (fun u => P - w ≤ u % P)).card + w := by
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisjf]
      have h2 := c62_interval_filter_card (a := N - P) hw hP
      have heq : N - P + P = N := by omega
      rw [heq] at h2
      rw [h2]
    rw [hcard, Nat.add_mul]
    have hIH := IH (N - P) (by omega)
    have heq2 : w * (N - P) + w * P = w * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hPN]
    omega

lemma c62_badY_card_mul_le {L r s : ℕ} (hr : 1 ≤ r) :
    ((Finset.range L).filter (fun u => s ≤ u % (s + r))).card * (s + r) ≤ r * L := by
  have h := c62_mod_tail_card_mul_le L (s + r) r (by omega) (by omega)
  have heq : s + r - r = s := by omega
  rw [heq] at h
  exact h

lemma c62_target75_part1_of_gt_s {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hgt : 16 * r ^ 2 < d → (d - 1) / (8 * r) < L →
      cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) :
    cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 :=
  c61_target75_part1_of_gt_s C L_edges hL hr hd hdist hemb hgt

lemma c62_target75_of_gt_s {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hgt : 16 * r ^ 2 < d → (d - 1) / (8 * r) < L →
      cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) :
    (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
    (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) ∧
    ((320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
      0 < L_edges.card ∧
      cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      cssLogicalDimZ C ≤ 8 * L_edges.card ∧
      (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C → cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2))) :=
  c61_target75_of_gt_s C L_edges hL hr hd hdist hemb hgt

lemma c63_mod_sep_gt_r {a b s r : ℕ} (hs : 2 * r ≤ s)
    (ha : s ≤ a % (s + r)) (hb1 : r ≤ b % (s + r)) (hb2 : b % (s + r) < s - r) :
    r < a - b ∨ r < b - a := by
  have hP : 0 < s + r := by omega
  have ha_eq : (s + r) * (a / (s + r)) + a % (s + r) = a := Nat.div_add_mod a (s + r)
  have hb_eq : (s + r) * (b / (s + r)) + b % (s + r) = b := Nat.div_add_mod b (s + r)
  have ha_lt : a % (s + r) < s + r := Nat.mod_lt a hP
  have hb_lt : b % (s + r) < s + r := Nat.mod_lt b hP
  rcases lt_trichotomy (a / (s + r)) (b / (s + r)) with h | h | h
  · right
    have hle : (s + r) * (a / (s + r) + 1) ≤ (s + r) * (b / (s + r)) :=
      Nat.mul_le_mul_left (s + r) h
    have hexp : (s + r) * (a / (s + r) + 1) = (s + r) * (a / (s + r)) + (s + r) := by ring
    omega
  · rw [h] at ha_eq
    by_cases hle : b ≤ a
    · left
      omega
    · right
      omega
  · left
    have hle : (s + r) * (b / (s + r) + 1) ≤ (s + r) * (a / (s + r)) :=
      Nat.mul_le_mul_left (s + r) h
    have hexp : (s + r) * (b / (s + r) + 1) = (s + r) * (b / (s + r)) + (s + r) := by ring
    omega

lemma c63_badX_card_mul_le {L r s : ℕ} (hr : 1 ≤ r) (hs : 2 * r ≤ s) (hL : s < L) :
    ((Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card *
      (s + r) ≤ 5 * r * L := by
  have hP : 0 < s + r := by omega
  have hrP : r ≤ s + r := by omega
  have h2rP : 2 * r ≤ s + r := by omega
  have hcover : (Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r)) ⊆
      Finset.range r ∪ (Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r) ∪
        (Finset.range L).filter (fun u => s - r ≤ u % (s + r)) := by
    intro u hu
    have hu2 := Finset.mem_filter.mp hu
    have huL : u < L := Finset.mem_range.mp hu2.1
    rcases hu2.2 with h | h
    · by_cases hru : r ≤ u
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huL, hru, h⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_range.mpr (by omega)
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huL, h⟩
  have hcard : ((Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card ≤
      r + ((Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r)).card +
        ((Finset.range L).filter (fun u => s - r ≤ u % (s + r))).card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (Finset.range r ∪
      (Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r))
      ((Finset.range L).filter (fun u => s - r ≤ u % (s + r)))
    have h3 := Finset.card_union_le (Finset.range r)
      ((Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r))
    rw [Finset.card_range] at h3
    omega
  have hS2bound : ((Finset.range L).filter (fun u => s - r ≤ u % (s + r))).card * (s + r) ≤
      2 * r * L := by
    have h := c62_mod_tail_card_mul_le L (s + r) (2 * r) h2rP hP
    have hwr : s + r - 2 * r = s - r := by omega
    rw [hwr] at h
    exact h
  have hTbound : ((Finset.range (L - r)).filter (fun v => s + r - r ≤ v % (s + r))).card *
      (s + r) ≤ r * (L - r) :=
    c62_mod_tail_card_mul_le (L - r) (s + r) r hrP hP
  have hS1le : ((Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r)).card ≤
      ((Finset.range (L - r)).filter (fun v => s + r - r ≤ v % (s + r))).card := by
    apply Finset.card_le_card_of_injOn (fun u => u - r)
    · intro u hu
      have hu2 := Finset.mem_filter.mp hu
      have huL : u < L := Finset.mem_range.mp hu2.1
      obtain ⟨hru, hut⟩ := hu2.2
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_range.mpr
        show u - r < L - r
        omega
      · show s + r - r ≤ (u - r) % (s + r)
        have hdiv_eq : (s + r) * (u / (s + r)) + u % (s + r) = u := Nat.div_add_mod u (s + r)
        have hq1 : 1 ≤ u / (s + r) := by
          by_contra hc
          have hz : u / (s + r) = 0 := Nat.lt_one_iff.mp (lt_of_not_ge hc)
          rw [hz] at hdiv_eq
          simp at hdiv_eq
          omega
        obtain ⟨q, hq⟩ : ∃ q, u / (s + r) = q + 1 := ⟨u / (s + r) - 1, by omega⟩
        have hsub_eq : u - r = (s + r) * q + (s + r + u % (s + r) - r) := by
          have hexp : (s + r) * (q + 1) = (s + r) * q + (s + r) := by ring
          rw [hq] at hdiv_eq
          omega
        rw [hsub_eq]
        have hmod1 : ((s + r) * q + (s + r + u % (s + r) - r)) % (s + r) =
            (s + r + u % (s + r) - r) % (s + r) := by
          rw [add_comm ((s + r) * q) _, Nat.add_mul_mod_self_left]
        rw [hmod1, Nat.mod_eq_of_lt (by omega : s + r + u % (s + r) - r < s + r)]
        omega
    · intro u hu v hv huv
      have hu2 := (Finset.mem_filter.mp hu).2
      have hv2 := (Finset.mem_filter.mp hv).2
      dsimp only at huv
      omega
  have hS1bound : ((Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r)).card *
      (s + r) ≤ r * L := by
    calc ((Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r)).card * (s + r)
        ≤ ((Finset.range (L - r)).filter (fun v => s + r - r ≤ v % (s + r))).card * (s + r) :=
          Nat.mul_le_mul_right _ hS1le
      _ ≤ r * (L - r) := hTbound
      _ ≤ r * L := Nat.mul_le_mul_left r (by omega)
  have hrangebound : r * (s + r) ≤ 2 * r * L := by
    have hPle : s + r ≤ 2 * L := by omega
    calc r * (s + r) ≤ r * (2 * L) := Nat.mul_le_mul_left r hPle
      _ = 2 * r * L := by ring
  calc ((Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card * (s + r)
      ≤ (r + ((Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r)).card +
          ((Finset.range L).filter (fun u => s - r ≤ u % (s + r))).card) * (s + r) :=
        Nat.mul_le_mul_right _ hcard
    _ = r * (s + r) + ((Finset.range L).filter (fun u => r ≤ u ∧ u % (s + r) < r)).card * (s + r) +
          ((Finset.range L).filter (fun u => s - r ≤ u % (s + r))).card * (s + r) := by ring
    _ ≤ 2 * r * L + r * L + 2 * r * L := by omega
    _ = 5 * r * L := by ring

lemma c63_badX_prod_d_sq_le {L r s d : ℕ} (hr : 1 ≤ r) (hs : 2 * r ≤ s) (hL : s < L)
    (hd : d ≤ 8 * r * (s + r)) :
    ((Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card *
    ((Finset.range L).filter (fun u => s ≤ u % (s + r))).card * d ^ 2 ≤
      320 * r ^ 4 * (L * L) := by
  have hX := c63_badX_card_mul_le hr hs hL
  have hY := c62_badY_card_mul_le (L := L) (r := r) (s := s) hr
  have hd2 : d ^ 2 ≤ 64 * r ^ 2 * (s + r) ^ 2 := c61_d_sq_le hd
  have hprod : (((Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card *
      (s + r)) * (((Finset.range L).filter (fun u => s ≤ u % (s + r))).card * (s + r)) ≤
      (5 * r * L) * (r * L) := Nat.mul_le_mul hX hY
  calc ((Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card *
        ((Finset.range L).filter (fun u => s ≤ u % (s + r))).card * d ^ 2
      ≤ (((Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card *
          ((Finset.range L).filter (fun u => s ≤ u % (s + r))).card) *
          (64 * r ^ 2 * (s + r) ^ 2) := Nat.mul_le_mul_left _ hd2
    _ = 64 * r ^ 2 * ((((Finset.range L).filter
          (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card * (s + r)) *
          (((Finset.range L).filter (fun u => s ≤ u % (s + r))).card * (s + r))) := by ring
    _ ≤ 64 * r ^ 2 * ((5 * r * L) * (r * L)) := Nat.mul_le_mul_left _ hprod
    _ = 320 * r ^ 4 * (L * L) := by ring

lemma c63_target75_of_hgt {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges)
    (hgt : 16 * r ^ 2 < d → (d - 1) / (8 * r) < L →
      cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) :
    (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
    (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) ∧
    ((320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
      0 < L_edges.card ∧
      cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      cssLogicalDimZ C ≤ 8 * L_edges.card ∧
      (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C → cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2))) :=
  c62_target75_of_gt_s C L_edges hL hr hd hdist hemb hgt

def c64Tile (L s r bx byy : ℕ) : Finset (Fin L × Fin L) :=
  c4_gridBox L (bx * (s + r)) (min L (bx * (s + r) + s)) (byy * (s + r)) (min L (byy * (s + r) + s))

def c64IntTile (L s r bx byy : ℕ) : Finset (Fin L × Fin L) :=
  (c64Tile L s r bx byy).filter (fun p => r ≤ p.1.val % (s + r) ∧ p.1.val % (s + r) < s - r ∧
    r ≤ p.2.val % (s + r) ∧ p.2.val % (s + r) < s - r)

def c64PieceA (L r d s : ℕ) (S : Finset (Fin L × Fin L)) (i : ℕ × ℕ × ℕ) : Finset (Fin L × Fin L) :=
  if d ≤ 4 * r * s + (c64Tile L s r i.1 i.2.1 ∩ S).card then
    if i.2.2 % 2 = 0 then (c64IntTile L s r i.1 i.2.1).filter (fun p => p ∉ S ∧ p.2.val / (r + 1) = i.2.2) else ∅
  else if i.2.2 = 0 then (c64Tile L s r i.1 i.2.1).filter (fun p => p ∉ S) else ∅

def c64PieceB (L r d s : ℕ) (S : Finset (Fin L × Fin L)) (i : ℕ × ℕ × ℕ × ℕ) : Finset (Fin L × Fin L) :=
  if i.2.2.1 = 0 then
    if i.2.2.2 = 0 then Finset.univ.filter (fun p => p.1.val / (s + r) = i.1 ∧ p.2.val / (s + r) = i.2.1 ∧
      s ≤ p.2.val % (s + r) ∧ r ≤ p.1.val % (s + r) ∧ p.1.val % (s + r) < s - r ∧ p ∉ S) else ∅
  else if i.2.2.1 = 1 then
    if i.2.2.2 = 0 then Finset.univ.filter (fun p => p.1.val / (s + r) = i.1 ∧ p.2.val / (s + r) = i.2.1 ∧
      s ≤ p.1.val % (s + r) ∧ p.2.val % (s + r) < s ∧ p ∉ S) else ∅
  else if i.2.2.1 = 2 ∧ d ≤ 4 * r * s + (c64Tile L s r i.1 i.2.1 ∩ S).card ∧ i.2.2.2 % 2 = 1 then
    (c64IntTile L s r i.1 i.2.1).filter (fun p => p ∉ S ∧ p.2.val / (r + 1) = i.2.2.2) else ∅

def c64Bad (L s r : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun p => (p.1.val % (s + r) < r ∨ s - r ≤ p.1.val % (s + r)) ∧ s ≤ p.2.val % (s + r))

lemma c64_mod_eq_sub {x bx s r : ℕ} (h1 : bx * (s + r) ≤ x) (h2 : x < bx * (s + r) + s) (_hr : r ≤ s) :
    x % (s + r) = x - bx * (s + r) := by
  have hdiv : x / (s + r) = bx := by
    apply Nat.div_eq_of_lt_le h1
    calc x < bx * (s + r) + s := h2
      _ ≤ bx * (s + r) + (s + r) := by omega
      _ = (bx + 1) * (s + r) := by ring
  have hdm := Nat.div_add_mod x (s + r)
  rw [hdiv] at hdm
  have hmodlt := Nat.mod_lt x (show 0 < s + r by omega)
  have heq : (s + r) * bx = bx * (s + r) := by ring
  omega

lemma c64_div_eq {x bx s r : ℕ} (h1 : bx * (s + r) ≤ x) (h2 : x < bx * (s + r) + s) (_hr : r ≤ s) :
    x / (s + r) = bx := by
  apply Nat.div_eq_of_lt_le h1
  calc x < bx * (s + r) + s := h2
    _ ≤ bx * (s + r) + (s + r) := by omega
    _ = (bx + 1) * (s + r) := by ring

lemma c64_sep_of_div_ne {a b lo s r P : ℕ} (hP : P = s + r)
    (ha1 : lo ≤ a % P) (ha2 : a % P < lo + s) (hb1 : lo ≤ b % P) (hb2 : b % P < lo + s)
    (hne : a / P ≠ b / P) : r < a - b ∨ r < b - a := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have haeq : a = P * (a / P) + a % P := (Nat.div_add_mod a P).symm
    have hbeq : b = P * (b / P) + b % P := (Nat.div_add_mod b P).symm
    have hle : P * (a / P) + P ≤ P * (b / P) := by
      calc P * (a / P) + P = P * (a / P + 1) := by ring
        _ ≤ P * (b / P) := Nat.mul_le_mul_left P hlt
    omega
  · have haeq : a = P * (a / P) + a % P := (Nat.div_add_mod a P).symm
    have hbeq : b = P * (b / P) + b % P := (Nat.div_add_mod b P).symm
    have hle : P * (b / P) + P ≤ P * (a / P) := by
      calc P * (b / P) + P = P * (b / P + 1) := by ring
        _ ≤ P * (a / P) := Nat.mul_le_mul_left P hgt
    omega

lemma c64_grid_gt_x {L r : ℕ} {p q : Fin L × Fin L}
    (h : r < p.1.val - q.1.val ∨ r < q.1.val - p.1.val) : r < gridChebyshevDist p q := by
  unfold gridChebyshevDist
  omega

lemma c64_grid_gt_y {L r : ℕ} {p q : Fin L × Fin L}
    (h : r < p.2.val - q.2.val ∨ r < q.2.val - p.2.val) : r < gridChebyshevDist p q := by
  unfold gridChebyshevDist
  omega

lemma c64_rect_card_le {L x0 x1 y0 y1 : ℕ} :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => x0 ≤ p.1.val ∧ p.1.val < x1 ∧ y0 ≤ p.2.val ∧ p.2.val < y1)).card ≤ (x1 - x0) * (y1 - y0) := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => x0 ≤ p.1.val ∧ p.1.val < x1 ∧ y0 ≤ p.2.val ∧ p.2.val < y1)) (t := Finset.Ico x0 x1 ×ˢ Finset.Ico y0 y1) (f := fun p => (p.1.val, p.2.val)) (by
    intro p hp
    have hp2 := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hp2.2.1, hp2.2.2.1⟩, Finset.mem_Ico.mpr ⟨hp2.2.2.2.1, hp2.2.2.2.2⟩⟩) (by
    intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have hcard : (Finset.Ico x0 x1 ×ˢ Finset.Ico y0 y1).card = (x1 - x0) * (y1 - y0) := by
    rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico]
  omega

lemma c64_tile_mem {L s r bx byy : ℕ} {p : Fin L × Fin L} :
    p ∈ c64Tile L s r bx byy ↔ bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s := by
  have hxlt := p.1.isLt
  have hylt := p.2.isLt
  simp only [c64Tile, c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h <;> omega

lemma c64_bdr_card_le {L s r bx byy : ℕ} (hs : 2 * r ≤ s) :
    (c64Tile L s r bx byy \ c64IntTile L s r bx byy).card ≤ 4 * r * s := by
  have hrs : r ≤ s := by omega
  have hR1 := c64_rect_card_le (L := L) (x0 := bx * (s + r)) (x1 := bx * (s + r) + r) (y0 := byy * (s + r)) (y1 := byy * (s + r) + s)
  have hR2 := c64_rect_card_le (L := L) (x0 := bx * (s + r) + s - r) (x1 := bx * (s + r) + s) (y0 := byy * (s + r)) (y1 := byy * (s + r) + s)
  have hR3 := c64_rect_card_le (L := L) (x0 := bx * (s + r)) (x1 := bx * (s + r) + s) (y0 := byy * (s + r)) (y1 := byy * (s + r) + r)
  have hR4 := c64_rect_card_le (L := L) (x0 := bx * (s + r)) (x1 := bx * (s + r) + s) (y0 := byy * (s + r) + s - r) (y1 := byy * (s + r) + s)
  have e1 : (bx * (s + r) + r - bx * (s + r)) * (byy * (s + r) + s - byy * (s + r)) = r * s := by
    have ha : bx * (s + r) + r - bx * (s + r) = r := by omega
    have hb : byy * (s + r) + s - byy * (s + r) = s := by omega
    rw [ha, hb]
  have e2 : (bx * (s + r) + s - (bx * (s + r) + s - r)) * (byy * (s + r) + s - byy * (s + r)) = r * s := by
    have ha : bx * (s + r) + s - (bx * (s + r) + s - r) = r := by omega
    have hb : byy * (s + r) + s - byy * (s + r) = s := by omega
    rw [ha, hb]
  have e3 : (bx * (s + r) + s - bx * (s + r)) * (byy * (s + r) + r - byy * (s + r)) = r * s := by
    have ha : bx * (s + r) + s - bx * (s + r) = s := by omega
    have hb : byy * (s + r) + r - byy * (s + r) = r := by omega
    rw [ha, hb, Nat.mul_comm]
  have e4 : (bx * (s + r) + s - bx * (s + r)) * (byy * (s + r) + s - (byy * (s + r) + s - r)) = r * s := by
    have ha : bx * (s + r) + s - bx * (s + r) = s := by omega
    have hb : byy * (s + r) + s - (byy * (s + r) + s - r) = r := by omega
    rw [ha, hb, Nat.mul_comm]
  rw [e1] at hR1
  rw [e2] at hR2
  rw [e3] at hR3
  rw [e4] at hR4
  have hsub : c64Tile L s r bx byy \ c64IntTile L s r bx byy ⊆
      ((Finset.univ.filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + r ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s)) ∪
      (Finset.univ.filter (fun p => bx * (s + r) + s - r ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s)) ∪
      (Finset.univ.filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + r)) ∪
      (Finset.univ.filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) + s - r ≤ p.2.val ∧ p.2.val < byy * (s + r) + s))) := by
    intro p hp
    have htile0 : p ∈ c64Tile L s r bx byy := (Finset.mem_sdiff.mp hp).1
    have hint : p ∉ c64IntTile L s r bx byy := (Finset.mem_sdiff.mp hp).2
    have htile := c64_tile_mem.mp htile0
    have hxmod := c64_mod_eq_sub htile.1 htile.2.1 hrs
    have hymod := c64_mod_eq_sub htile.2.2.1 htile.2.2.2 hrs
    have hnot : ¬ (r ≤ p.1.val % (s + r) ∧ p.1.val % (s + r) < s - r ∧ r ≤ p.2.val % (s + r) ∧ p.2.val % (s + r) < s - r) := by
      intro hc
      apply hint
      simp only [c64IntTile, Finset.mem_filter]
      exact ⟨htile0, hc⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : p.1.val % (s + r) < r
    · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    · by_cases h2 : s - r ≤ p.1.val % (s + r)
      · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega, by omega, by omega⟩))
      · by_cases h3 : p.2.val % (s + r) < r
        · exact Or.inl (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
        · have h4 : s - r ≤ p.2.val % (s + r) := by omega
          exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
  have hunion := Finset.card_union_le ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + r ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s) ∪ (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) + s - r ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s) ∪ (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + r)) ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) + s - r ≤ p.2.val ∧ p.2.val < byy * (s + r) + s))
  have hunion2 := Finset.card_union_le ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + r ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s) ∪ (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) + s - r ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s)) ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + r))
  have hunion3 := Finset.card_union_le ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + r ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s)) ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => bx * (s + r) + s - r ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s))
  have hcard := Finset.card_le_card hsub
  have h4rs : 4 * r * s = r * s + r * s + r * s + r * s := by ring
  omega

lemma c64_bad_card_eq {L s r : ℕ} :
    (c64Bad L s r).card = ((Finset.range L).filter (fun u => u % (s + r) < r ∨ s - r ≤ u % (s + r))).card *
      ((Finset.range L).filter (fun u => s ≤ u % (s + r))).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun p _ => (p.1.val, p.2.val))
  · intro p hp
    simp only [c64Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨p.1.isLt, hp.1⟩, ⟨p.2.isLt, hp.2⟩⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro ab hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
    obtain ⟨⟨haL, ha⟩, ⟨hbL, hb⟩⟩ := hab
    exact ⟨(⟨ab.1, haL⟩, ⟨ab.2, hbL⟩), by simp only [c64Bad, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha, hb⟩, rfl⟩

lemma c64_correctable_mono {L : ℕ} {mx mz : Type} [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    {C : CSSCode (Fin L × Fin L) mx mz} {A B : Finset (Fin L × Fin L)} (hsub : B ⊆ A) (h : IsCorrectable C A) :
    IsCorrectable C B := by
  obtain ⟨hX, hZ⟩ := h
  refine ⟨?_, ?_⟩
  · intro v hv hvB
    exact hX v hv (hvB.trans hsub)
  · intro u hu huB
    exact hZ u hu (huB.trans hsub)

lemma c64_pieceA_disjoint {L r d s : ℕ} {S : Finset (Fin L × Fin L)} (i : ℕ × ℕ × ℕ) :
    Disjoint (c64PieceA L r d s S i) S := by
  rcases i with ⟨bx, byy, t⟩
  unfold c64PieceA
  split
  · split
    · apply Finset.disjoint_left.mpr
      intro p hp hpS
      simp only [Finset.mem_filter] at hp
      exact hp.2.1 hpS
    · simp
  · split
    · apply Finset.disjoint_left.mpr
      intro p hp hpS
      simp only [Finset.mem_filter] at hp
      exact hp.2 hpS
    · simp

lemma c64_pieceB_disjoint {L r d s : ℕ} {S : Finset (Fin L × Fin L)} (i : ℕ × ℕ × ℕ × ℕ) :
    Disjoint (c64PieceB L r d s S i) S := by
  rcases i with ⟨bx, byy, k, t⟩
  unfold c64PieceB
  split
  · split
    · apply Finset.disjoint_left.mpr
      intro p hp hpS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp.2.2.2.2.2 hpS
    · simp
  · split
    · split
      · apply Finset.disjoint_left.mpr
        intro p hp hpS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.2.2.2.2 hpS
      · simp
    · split
      · apply Finset.disjoint_left.mpr
        intro p hp hpS
        simp only [Finset.mem_filter] at hp
        exact hp.2.1 hpS
      · simp

lemma c64_strip_card_lt {r d s : ℕ} (hr : 1 ≤ r) (_hs : 2 * r ≤ s) (h8 : 8 * r * s < d) :
    s * (r + 1) < d ∧ s * r < d := by
  have h1 : s * (r + 1) ≤ 2 * r * s := by
    calc s * (r + 1) ≤ s * (2 * r) := Nat.mul_le_mul_left s (by omega)
      _ = 2 * r * s := by ring
  have h2 : 2 * r * s ≤ 8 * r * s := Nat.mul_le_mul_right s (by omega)
  have h3 : s * r ≤ 8 * r * s := by
    calc s * r = r * s := by ring
      _ ≤ 8 * r * s := Nat.mul_le_mul_right s (by omega)
  constructor <;> omega

lemma c64_heavy_strip_card_lt {L r d s bx byy t : ℕ} {S : Finset (Fin L × Fin L)}
    (hr : 1 ≤ r) (hs : 2 * r ≤ s) (h8 : 8 * r * s < d) :
    ((c64IntTile L s r bx byy).filter (fun p => p ∉ S ∧ p.2.val / (r + 1) = t)).card < d := by
  have hsub : (c64IntTile L s r bx byy).filter (fun p => p ∉ S ∧ p.2.val / (r + 1) = t) ⊆
      Finset.univ.filter (fun p => bx * (s + r) ≤ p.1.val ∧ p.1.val < bx * (s + r) + s ∧ t * (r + 1) ≤ p.2.val ∧ p.2.val < (t + 1) * (r + 1)) := by
    intro p hp
    simp only [Finset.mem_filter, c64IntTile] at hp
    obtain ⟨⟨htile, _⟩, _, ht⟩ := hp
    have ht2 := c64_tile_mem.mp htile
    have hdm := Nat.div_add_mod p.2.val (r + 1)
    rw [ht] at hdm
    have hmod := Nat.mod_lt p.2.val (show 0 < r + 1 by omega)
    have heq : t * (r + 1) = (r + 1) * t := by ring
    have hexp : (t + 1) * (r + 1) = t * (r + 1) + (r + 1) := by ring
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]
    refine ⟨ht2.1, ht2.2.1, by omega, by omega⟩
  have hcard := le_trans (Finset.card_le_card hsub) (c64_rect_card_le (L := L) (x0 := bx * (s + r)) (x1 := bx * (s + r) + s) (y0 := t * (r + 1)) (y1 := (t + 1) * (r + 1)))
  have e1 : bx * (s + r) + s - bx * (s + r) = s := by omega
  have e2 : (t + 1) * (r + 1) - t * (r + 1) = r + 1 := by
    have he : (t + 1) * (r + 1) = t * (r + 1) + (r + 1) := by ring
    omega
  rw [e1, e2] at hcard
  have hlt := (c64_strip_card_lt hr hs h8).1
  omega

lemma c64_pieceA_correctable {L r d s : ℕ} {mx mz : Type} [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hs : 2 * r ≤ s) (h8 : 8 * r * s < d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges) (i : ℕ × ℕ × ℕ) :
    IsCorrectable C (c64PieceA L r d s (couplerEndpoints L_edges) i) := by
  rcases i with ⟨bx, byy, t⟩
  unfold c64PieceA
  by_cases hh : d ≤ 4 * r * s + (c64Tile L s r bx byy ∩ couplerEndpoints L_edges).card
  · rw [if_pos hh]
    by_cases ht : t % 2 = 0
    · rw [if_pos ht]
      exact c58_correctable_of_card_lt C hdist _ (c64_heavy_strip_card_lt hr hs h8)
    · rw [if_neg ht]
      apply c58_correctable_of_card_lt C hdist
      simp only [Finset.card_empty]
      omega
  · rw [if_neg hh]
    by_cases ht : t = 0
    · rw [if_pos ht]
      by_cases hbx : bx * (s + r) ≤ L
      · by_cases hby : byy * (s + r) ≤ L
        · have hTile := c58_shrinking_box_with_cross (s := s) C L_edges hr hd hdist hemb (x₀ := bx * (s + r)) (x₁ := min L (bx * (s + r) + s)) (y₀ := byy * (s + r)) (y₁ := min L (byy * (s + r) + s)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          have hh2 : ¬ d ≤ 4 * r * s + (c64Tile L s r bx byy ∩ couplerEndpoints L_edges).card := hh
          unfold c64Tile at hh2
          omega)
          exact c64_correctable_mono (Finset.filter_subset _ _) hTile
        · apply c58_correctable_of_card_lt C hdist
          have hempty : (c64Tile L s r bx byy).filter (fun p => p ∉ couplerEndpoints L_edges) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro p hp
            simp only [Finset.mem_filter] at hp
            have ht2 := c64_tile_mem.mp hp.1
            have hylt := p.2.isLt
            omega
          rw [hempty]
          simp only [Finset.card_empty]
          omega
      · apply c58_correctable_of_card_lt C hdist
        have hempty : (c64Tile L s r bx byy).filter (fun p => p ∉ couplerEndpoints L_edges) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          simp only [Finset.mem_filter] at hp
          have ht2 := c64_tile_mem.mp hp.1
          have hxlt := p.1.isLt
          omega
        rw [hempty]
        simp only [Finset.card_empty]
        omega
    · rw [if_neg ht]
      apply c58_correctable_of_card_lt C hdist
      simp only [Finset.card_empty]
      omega

lemma c64_pieceB_correctable {L r d s : ℕ} {mx mz : Type} [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hs : 2 * r ≤ s) (h8 : 8 * r * s < d)
    (hdist : HasDistanceAtLeast C d) (hemb : IsGridEmbedded C r L_edges) (i : ℕ × ℕ × ℕ × ℕ) :
    IsCorrectable C (c64PieceB L r d s (couplerEndpoints L_edges) i) := by
  rcases i with ⟨bx, byy, k, t⟩
  unfold c64PieceB
  by_cases hk0 : k = 0
  · rw [if_pos hk0]
    by_cases ht : t = 0
    · rw [if_pos ht]
      apply c58_correctable_of_card_lt C hdist
      have hsub : Finset.univ.filter (fun p => p.1.val / (s + r) = bx ∧ p.2.val / (s + r) = byy ∧ s ≤ p.2.val % (s + r) ∧ r ≤ p.1.val % (s + r) ∧ p.1.val % (s + r) < s - r ∧ p ∉ couplerEndpoints L_edges) ⊆
          Finset.univ.filter (fun p => bx * (s + r) + r ≤ p.1.val ∧ p.1.val < bx * (s + r) + s - r ∧ byy * (s + r) + s ≤ p.2.val ∧ p.2.val < byy * (s + r) + (s + r)) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hxdm := Nat.div_add_mod p.1.val (s + r)
        have hydm := Nat.div_add_mod p.2.val (s + r)
        rw [hp.1] at hxdm
        rw [hp.2.1] at hydm
        have hxmodlt := Nat.mod_lt p.1.val (show 0 < s + r by omega)
        have hymodlt := Nat.mod_lt p.2.val (show 0 < s + r by omega)
        have he1 : (s + r) * bx = bx * (s + r) := by ring
        have he2 : (s + r) * byy = byy * (s + r) := by ring
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hcard := le_trans (Finset.card_le_card hsub) (c64_rect_card_le (L := L) (x0 := bx * (s + r) + r) (x1 := bx * (s + r) + s - r) (y0 := byy * (s + r) + s) (y1 := byy * (s + r) + (s + r)))
      have e1 : bx * (s + r) + s - r - (bx * (s + r) + r) = s - 2 * r := by omega
      have e2 : byy * (s + r) + (s + r) - (byy * (s + r) + s) = r := by omega
      rw [e1, e2] at hcard
      have hle : (s - 2 * r) * r ≤ s * r := Nat.mul_le_mul_right r (by omega)
      have hlt := (c64_strip_card_lt hr hs h8).2
      dsimp only
      omega
    · rw [if_neg ht]
      apply c58_correctable_of_card_lt C hdist
      simp only [Finset.card_empty]
      omega
  · rw [if_neg hk0]
    by_cases hk1 : k = 1
    · rw [if_pos hk1]
      by_cases ht : t = 0
      · rw [if_pos ht]
        apply c58_correctable_of_card_lt C hdist
        have hsub : Finset.univ.filter (fun p => p.1.val / (s + r) = bx ∧ p.2.val / (s + r) = byy ∧ s ≤ p.1.val % (s + r) ∧ p.2.val % (s + r) < s ∧ p ∉ couplerEndpoints L_edges) ⊆
            Finset.univ.filter (fun p => bx * (s + r) + s ≤ p.1.val ∧ p.1.val < bx * (s + r) + (s + r) ∧ byy * (s + r) ≤ p.2.val ∧ p.2.val < byy * (s + r) + s) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hxdm := Nat.div_add_mod p.1.val (s + r)
          have hydm := Nat.div_add_mod p.2.val (s + r)
          rw [hp.1] at hxdm
          rw [hp.2.1] at hydm
          have hxmodlt := Nat.mod_lt p.1.val (show 0 < s + r by omega)
          have hymodlt := Nat.mod_lt p.2.val (show 0 < s + r by omega)
          have he1 : (s + r) * bx = bx * (s + r) := by ring
          have he2 : (s + r) * byy = byy * (s + r) := by ring
          refine ⟨by omega, by omega, by omega, by omega⟩
        have hcard := le_trans (Finset.card_le_card hsub) (c64_rect_card_le (L := L) (x0 := bx * (s + r) + s) (x1 := bx * (s + r) + (s + r)) (y0 := byy * (s + r)) (y1 := byy * (s + r) + s))
        have e1 : bx * (s + r) + (s + r) - (bx * (s + r) + s) = r := by omega
        have e2 : byy * (s + r) + s - byy * (s + r) = s := by omega
        rw [e1, e2] at hcard
        have hlt := (c64_strip_card_lt hr hs h8).2
        have heq : r * s = s * r := by ring
        dsimp only
        omega
      · rw [if_neg ht]
        apply c58_correctable_of_card_lt C hdist
        simp only [Finset.card_empty]
        omega
    · rw [if_neg hk1]
      by_cases hh : k = 2 ∧ d ≤ 4 * r * s + (c64Tile L s r bx byy ∩ couplerEndpoints L_edges).card ∧ t % 2 = 1
      · rw [if_pos hh]
        exact c58_correctable_of_card_lt C hdist _ (c64_heavy_strip_card_lt hr hs h8)
      · rw [if_neg hh]
        apply c58_correctable_of_card_lt C hdist
        simp only [Finset.card_empty]
        omega

lemma c64_pieceA_sep {L r d s : ℕ} {S : Finset (Fin L × Fin L)} (hs : 2 * r ≤ s)
    (i j : ℕ × ℕ × ℕ) (hij : i ≠ j) (p : Fin L × Fin L) (hp : p ∈ c64PieceA L r d s S i)
    (q : Fin L × Fin L) (hq : q ∈ c64PieceA L r d s S j) : r < gridChebyshevDist p q := by
  rcases i with ⟨bx, byy, t⟩
  rcases j with ⟨cx, cy, u⟩
  have hrs : r ≤ s := by omega
  by_cases hh1 : d ≤ 4 * r * s + (c64Tile L s r bx byy ∩ S).card
  · by_cases hh2 : d ≤ 4 * r * s + (c64Tile L s r cx cy ∩ S).card
    · unfold c64PieceA at hp hq
      dsimp only at hp hq
      rw [if_pos hh1] at hp
      rw [if_pos hh2] at hq
      by_cases ht : t % 2 = 0
      · rw [if_pos ht] at hp
        by_cases hu : u % 2 = 0
        · rw [if_pos hu] at hq
          simp only [Finset.mem_filter, c64IntTile] at hp hq
          obtain ⟨⟨htilep, hp1, hp2, hp3, hp4⟩, _, hpdiv⟩ := hp
          obtain ⟨⟨htileq, hq1, hq2, hq3, hq4⟩, _, hqdiv⟩ := hq
          have htp := c64_tile_mem.mp htilep
          have htq := c64_tile_mem.mp htileq
          have hxltp : p.1.val % (s + r) < s := by have e := c64_mod_eq_sub htp.1 htp.2.1 hrs; omega
          have hxltq : q.1.val % (s + r) < s := by have e := c64_mod_eq_sub htq.1 htq.2.1 hrs; omega
          have hyltp : p.2.val % (s + r) < s := by have e := c64_mod_eq_sub htp.2.2.1 htp.2.2.2 hrs; omega
          have hyltq : q.2.val % (s + r) < s := by have e := c64_mod_eq_sub htq.2.2.1 htq.2.2.2 hrs; omega
          by_cases hbx : bx = cx
          · by_cases hby : byy = cy
            · have htu : t ≠ u := by
                intro htu
                apply hij
                simp [hbx, hby, htu]
              exact c60_strip_separated hpdiv hqdiv (by omega) htu
            · apply c64_grid_gt_y
              have hdivp : p.2.val / (s + r) = byy := c64_div_eq htp.2.2.1 htp.2.2.2 hrs
              have hdivq : q.2.val / (s + r) = cy := c64_div_eq htq.2.2.1 htq.2.2.2 hrs
              exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hby)
          · apply c64_grid_gt_x
            have hdivp : p.1.val / (s + r) = bx := c64_div_eq htp.1 htp.2.1 hrs
            have hdivq : q.1.val / (s + r) = cx := c64_div_eq htq.1 htq.2.1 hrs
            exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hbx)
        · rw [if_neg hu] at hq
          simp at hq
      · rw [if_neg ht] at hp
        simp at hp
    · unfold c64PieceA at hp hq
      dsimp only at hp hq
      rw [if_pos hh1] at hp
      rw [if_neg hh2] at hq
      by_cases ht : t % 2 = 0
      · rw [if_pos ht] at hp
        by_cases hu : u = 0
        · rw [if_pos hu] at hq
          simp only [Finset.mem_filter, c64IntTile] at hp
          simp only [Finset.mem_filter] at hq
          obtain ⟨⟨htilep, hp1, hp2, hp3, hp4⟩, _, _⟩ := hp
          have htp := c64_tile_mem.mp htilep
          have htq := c64_tile_mem.mp hq.1
          have hxltp : p.1.val % (s + r) < s := by have e := c64_mod_eq_sub htp.1 htp.2.1 hrs; omega
          have hxltq : q.1.val % (s + r) < s := by have e := c64_mod_eq_sub htq.1 htq.2.1 hrs; omega
          have hyltp : p.2.val % (s + r) < s := by have e := c64_mod_eq_sub htp.2.2.1 htp.2.2.2 hrs; omega
          have hyltq : q.2.val % (s + r) < s := by have e := c64_mod_eq_sub htq.2.2.1 htq.2.2.2 hrs; omega
          by_cases hbx : bx = cx
          · by_cases hby : byy = cy
            · subst hbx
              subst hby
              exact absurd hh1 hh2
            · apply c64_grid_gt_y
              have hdivp : p.2.val / (s + r) = byy := c64_div_eq htp.2.2.1 htp.2.2.2 hrs
              have hdivq : q.2.val / (s + r) = cy := c64_div_eq htq.2.2.1 htq.2.2.2 hrs
              exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hby)
          · apply c64_grid_gt_x
            have hdivp : p.1.val / (s + r) = bx := c64_div_eq htp.1 htp.2.1 hrs
            have hdivq : q.1.val / (s + r) = cx := c64_div_eq htq.1 htq.2.1 hrs
            exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hbx)
        · rw [if_neg hu] at hq
          simp at hq
      · rw [if_neg ht] at hp
        simp at hp
  · by_cases hh2 : d ≤ 4 * r * s + (c64Tile L s r cx cy ∩ S).card
    · unfold c64PieceA at hp hq
      dsimp only at hp hq
      rw [if_neg hh1] at hp
      rw [if_pos hh2] at hq
      by_cases ht : t = 0
      · rw [if_pos ht] at hp
        by_cases hu : u % 2 = 0
        · rw [if_pos hu] at hq
          simp only [Finset.mem_filter] at hp
          simp only [Finset.mem_filter, c64IntTile] at hq
          obtain ⟨⟨htileq, hq1, hq2, hq3, hq4⟩, _, _⟩ := hq
          have htp := c64_tile_mem.mp hp.1
          have htq := c64_tile_mem.mp htileq
          have hxltp : p.1.val % (s + r) < s := by have e := c64_mod_eq_sub htp.1 htp.2.1 hrs; omega
          have hxltq : q.1.val % (s + r) < s := by have e := c64_mod_eq_sub htq.1 htq.2.1 hrs; omega
          have hyltp : p.2.val % (s + r) < s := by have e := c64_mod_eq_sub htp.2.2.1 htp.2.2.2 hrs; omega
          have hyltq : q.2.val % (s + r) < s := by have e := c64_mod_eq_sub htq.2.2.1 htq.2.2.2 hrs; omega
          by_cases hbx : bx = cx
          · by_cases hby : byy = cy
            · subst hbx
              subst hby
              exact absurd hh2 hh1
            · apply c64_grid_gt_y
              have hdivp : p.2.val / (s + r) = byy := c64_div_eq htp.2.2.1 htp.2.2.2 hrs
              have hdivq : q.2.val / (s + r) = cy := c64_div_eq htq.2.2.1 htq.2.2.2 hrs
              exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hby)
          · apply c64_grid_gt_x
            have hdivp : p.1.val / (s + r) = bx := c64_div_eq htp.1 htp.2.1 hrs
            have hdivq : q.1.val / (s + r) = cx := c64_div_eq htq.1 htq.2.1 hrs
            exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hbx)
        · rw [if_neg hu] at hq
          simp at hq
      · rw [if_neg ht] at hp
        simp at hp
    · unfold c64PieceA at hp hq
      dsimp only at hp hq
      rw [if_neg hh1] at hp
      rw [if_neg hh2] at hq
      by_cases ht : t = 0
      · rw [if_pos ht] at hp
        by_cases hu : u = 0
        · rw [if_pos hu] at hq
          simp only [Finset.mem_filter] at hp hq
          have htp := c64_tile_mem.mp hp.1
          have htq := c64_tile_mem.mp hq.1
          have hxltp : p.1.val % (s + r) < s := by have e := c64_mod_eq_sub htp.1 htp.2.1 hrs; omega
          have hxltq : q.1.val % (s + r) < s := by have e := c64_mod_eq_sub htq.1 htq.2.1 hrs; omega
          have hyltp : p.2.val % (s + r) < s := by have e := c64_mod_eq_sub htp.2.2.1 htp.2.2.2 hrs; omega
          have hyltq : q.2.val % (s + r) < s := by have e := c64_mod_eq_sub htq.2.2.1 htq.2.2.2 hrs; omega
          by_cases hbx : bx = cx
          · by_cases hby : byy = cy
            · exfalso
              apply hij
              simp [hbx, hby, ht, hu]
            · apply c64_grid_gt_y
              have hdivp : p.2.val / (s + r) = byy := c64_div_eq htp.2.2.1 htp.2.2.2 hrs
              have hdivq : q.2.val / (s + r) = cy := c64_div_eq htq.2.2.1 htq.2.2.2 hrs
              exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hby)
          · apply c64_grid_gt_x
            have hdivp : p.1.val / (s + r) = bx := c64_div_eq htp.1 htp.2.1 hrs
            have hdivq : q.1.val / (s + r) = cx := c64_div_eq htq.1 htq.2.1 hrs
            exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hbx)
        · rw [if_neg hu] at hq
          simp at hq
      · rw [if_neg ht] at hp
        simp at hp

lemma c64_pieceB_sep {L r d s : ℕ} {S : Finset (Fin L × Fin L)} (hs : 2 * r ≤ s)
    (i j : ℕ × ℕ × ℕ × ℕ) (hij : i ≠ j) (p : Fin L × Fin L) (hp : p ∈ c64PieceB L r d s S i)
    (q : Fin L × Fin L) (hq : q ∈ c64PieceB L r d s S j) : r < gridChebyshevDist p q := by
  rcases i with ⟨bx, byy, k, t⟩
  rcases j with ⟨cx, cy, l, u⟩
  have hrs : r ≤ s := by omega
  by_cases hk0 : k = 0
  · by_cases hl0 : l = 0
    · unfold c64PieceB at hp hq
      dsimp only at hp hq
      rw [if_pos hk0] at hp
      rw [if_pos hl0] at hq
      by_cases ht : t = 0
      · rw [if_pos ht] at hp
        by_cases hu : u = 0
        · rw [if_pos hu] at hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
          by_cases hbx : bx = cx
          · by_cases hby : byy = cy
            · exfalso
              apply hij
              simp [hbx, hby, hk0, hl0, ht, hu]
            · apply c64_grid_gt_y
              have hyltp : p.2.val % (s + r) < s + s := by have hlt := Nat.mod_lt p.2.val (show 0 < s + r by omega); omega
              have hyltq : q.2.val % (s + r) < s + s := by have hlt := Nat.mod_lt q.2.val (show 0 < s + r by omega); omega
              exact c64_sep_of_div_ne (lo := s) rfl hp.2.2.1 hyltp hq.2.2.1 hyltq (by rw [hp.2.1, hq.2.1]; exact hby)
          · apply c64_grid_gt_x
            exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hp.1, hq.1]; exact hbx)
        · rw [if_neg hu] at hq
          simp at hq
      · rw [if_neg ht] at hp
        simp at hp
    · by_cases hl1 : l = 1
      · unfold c64PieceB at hp hq
        dsimp only at hp hq
        rw [if_pos hk0] at hp
        rw [if_neg hl0, if_pos hl1] at hq
        by_cases ht : t = 0
        · rw [if_pos ht] at hp
          by_cases hu : u = 0
          · rw [if_pos hu] at hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
            apply c64_grid_gt_x
            have hsep := c63_mod_sep_gt_r (a := q.1.val) (b := p.1.val) hs hq.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
            rcases hsep with hsep | hsep
            · exact Or.inr hsep
            · exact Or.inl hsep
          · rw [if_neg hu] at hq
            simp at hq
        · rw [if_neg ht] at hp
          simp at hp
      · unfold c64PieceB at hp hq
        dsimp only at hp hq
        rw [if_pos hk0] at hp
        rw [if_neg hl0, if_neg hl1] at hq
        by_cases ht : t = 0
        · rw [if_pos ht] at hp
          by_cases hh : l = 2 ∧ d ≤ 4 * r * s + (c64Tile L s r cx cy ∩ S).card ∧ u % 2 = 1
          · rw [if_pos hh] at hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_filter, c64IntTile] at hq
            obtain ⟨⟨_, _, _, hq3, hq4⟩, _, _⟩ := hq
            apply c64_grid_gt_y
            exact c63_mod_sep_gt_r hs hp.2.2.1 hq3 hq4
          · rw [if_neg hh] at hq
            simp at hq
        · rw [if_neg ht] at hp
          simp at hp
  · by_cases hk1 : k = 1
    · by_cases hl0 : l = 0
      · unfold c64PieceB at hp hq
        dsimp only at hp hq
        rw [if_neg hk0, if_pos hk1] at hp
        rw [if_pos hl0] at hq
        by_cases ht : t = 0
        · rw [if_pos ht] at hp
          by_cases hu : u = 0
          · rw [if_pos hu] at hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
            apply c64_grid_gt_x
            exact c63_mod_sep_gt_r hs hp.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1
          · rw [if_neg hu] at hq
            simp at hq
        · rw [if_neg ht] at hp
          simp at hp
      · by_cases hl1 : l = 1
        · unfold c64PieceB at hp hq
          dsimp only at hp hq
          rw [if_neg hk0, if_pos hk1] at hp
          rw [if_neg hl0, if_pos hl1] at hq
          by_cases ht : t = 0
          · rw [if_pos ht] at hp
            by_cases hu : u = 0
            · rw [if_pos hu] at hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
              by_cases hbx : bx = cx
              · by_cases hby : byy = cy
                · exfalso
                  apply hij
                  simp [hbx, hby, hk1, hl1, ht, hu]
                · apply c64_grid_gt_y
                  exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hp.2.1, hq.2.1]; exact hby)
              · apply c64_grid_gt_x
                have hxltp : p.1.val % (s + r) < s + s := by have hlt := Nat.mod_lt p.1.val (show 0 < s + r by omega); omega
                have hxltq : q.1.val % (s + r) < s + s := by have hlt := Nat.mod_lt q.1.val (show 0 < s + r by omega); omega
                exact c64_sep_of_div_ne (lo := s) rfl hp.2.2.1 hxltp hq.2.2.1 hxltq (by rw [hp.1, hq.1]; exact hbx)
            · rw [if_neg hu] at hq
              simp at hq
          · rw [if_neg ht] at hp
            simp at hp
        · unfold c64PieceB at hp hq
          dsimp only at hp hq
          rw [if_neg hk0, if_pos hk1] at hp
          rw [if_neg hl0, if_neg hl1] at hq
          by_cases ht : t = 0
          · rw [if_pos ht] at hp
            by_cases hh : l = 2 ∧ d ≤ 4 * r * s + (c64Tile L s r cx cy ∩ S).card ∧ u % 2 = 1
            · rw [if_pos hh] at hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              simp only [Finset.mem_filter, c64IntTile] at hq
              obtain ⟨⟨_, hq1, hq2, _, _⟩, _, _⟩ := hq
              apply c64_grid_gt_x
              exact c63_mod_sep_gt_r hs hp.2.2.1 hq1 hq2
            · rw [if_neg hh] at hq
              simp at hq
          · rw [if_neg ht] at hp
            simp at hp
    · by_cases hl0 : l = 0
      · unfold c64PieceB at hp hq
        dsimp only at hp hq
        rw [if_neg hk0, if_neg hk1] at hp
        rw [if_pos hl0] at hq
        by_cases hh1 : k = 2 ∧ d ≤ 4 * r * s + (c64Tile L s r bx byy ∩ S).card ∧ t % 2 = 1
        · rw [if_pos hh1] at hp
          by_cases hu : u = 0
          · rw [if_pos hu] at hq
            simp only [Finset.mem_filter, c64IntTile] at hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            obtain ⟨⟨_, _, _, hp3, hp4⟩, _, _⟩ := hp
            apply c64_grid_gt_y
            have hsep := c63_mod_sep_gt_r (a := q.2.val) (b := p.2.val) hs hq.2.2.1 hp3 hp4
            rcases hsep with hsep | hsep
            · exact Or.inr hsep
            · exact Or.inl hsep
          · rw [if_neg hu] at hq
            simp at hq
        · rw [if_neg hh1] at hp
          simp at hp
      · by_cases hl1 : l = 1
        · unfold c64PieceB at hp hq
          dsimp only at hp hq
          rw [if_neg hk0, if_neg hk1] at hp
          rw [if_neg hl0, if_pos hl1] at hq
          by_cases hh1 : k = 2 ∧ d ≤ 4 * r * s + (c64Tile L s r bx byy ∩ S).card ∧ t % 2 = 1
          · rw [if_pos hh1] at hp
            by_cases hu : u = 0
            · rw [if_pos hu] at hq
              simp only [Finset.mem_filter, c64IntTile] at hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
              obtain ⟨⟨_, hp1, hp2, _, _⟩, _, _⟩ := hp
              apply c64_grid_gt_x
              have hsep := c63_mod_sep_gt_r (a := q.1.val) (b := p.1.val) hs hq.2.2.1 hp1 hp2
              rcases hsep with hsep | hsep
              · exact Or.inr hsep
              · exact Or.inl hsep
            · rw [if_neg hu] at hq
              simp at hq
          · rw [if_neg hh1] at hp
            simp at hp
        · unfold c64PieceB at hp hq
          dsimp only at hp hq
          rw [if_neg hk0, if_neg hk1] at hp
          rw [if_neg hl0, if_neg hl1] at hq
          by_cases hh1 : k = 2 ∧ d ≤ 4 * r * s + (c64Tile L s r bx byy ∩ S).card ∧ t % 2 = 1
          · rw [if_pos hh1] at hp
            by_cases hh2 : l = 2 ∧ d ≤ 4 * r * s + (c64Tile L s r cx cy ∩ S).card ∧ u % 2 = 1
            · rw [if_pos hh2] at hq
              simp only [Finset.mem_filter, c64IntTile] at hp hq
              obtain ⟨⟨htilep, hp1, hp2, hp3, hp4⟩, _, hpdiv⟩ := hp
              obtain ⟨⟨htileq, hq1, hq2, hq3, hq4⟩, _, hqdiv⟩ := hq
              have htp := c64_tile_mem.mp htilep
              have htq := c64_tile_mem.mp htileq
              have hxltp : p.1.val % (s + r) < s := by have e := c64_mod_eq_sub htp.1 htp.2.1 hrs; omega
              have hxltq : q.1.val % (s + r) < s := by have e := c64_mod_eq_sub htq.1 htq.2.1 hrs; omega
              have hyltp : p.2.val % (s + r) < s := by have e := c64_mod_eq_sub htp.2.2.1 htp.2.2.2 hrs; omega
              have hyltq : q.2.val % (s + r) < s := by have e := c64_mod_eq_sub htq.2.2.1 htq.2.2.2 hrs; omega
              by_cases hbx : bx = cx
              · by_cases hby : byy = cy
                · have htu : t ≠ u := by
                    intro htu
                    apply hij
                    simp [hbx, hby, htu, hh1.1, hh2.1]
                  exact c60_strip_separated hpdiv hqdiv (by omega) htu
                · apply c64_grid_gt_y
                  have hdivp : p.2.val / (s + r) = byy := c64_div_eq htp.2.2.1 htp.2.2.2 hrs
                  have hdivq : q.2.val / (s + r) = cy := c64_div_eq htq.2.2.1 htq.2.2.2 hrs
                  exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hby)
              · apply c64_grid_gt_x
                have hdivp : p.1.val / (s + r) = bx := c64_div_eq htp.1 htp.2.1 hrs
                have hdivq : q.1.val / (s + r) = cx := c64_div_eq htq.1 htq.2.1 hrs
                exact c64_sep_of_div_ne (s := s) (r := r) (P := s + r) (lo := 0) rfl (by omega) (by omega) (by omega) (by omega) (by rw [hdivp, hdivq]; exact hbx)
            · rw [if_neg hh2] at hq
              simp at hq
          · rw [if_neg hh1] at hp
            simp at hp

lemma c64_target75_uncond : ∀ {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
    1 ≤ L → 1 ≤ r → 1 ≤ d →
    HasDistanceAtLeast C d → IsGridEmbedded C r L_edges →
    (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
    (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) ∧
    ((320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
      0 < L_edges.card ∧
      cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      cssLogicalDimZ C ≤ 8 * L_edges.card ∧
      (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C → cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2))) := by
  intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist hemb
  refine c63_target75_of_hgt C L_edges hL hr hd hdist hemb ?_
  intro h1 h2
  set s := (d - 1) / (8 * r) with hsdef
  have h8rpos : 0 < 8 * r := by omega
  have hs2 : 2 * r ≤ s := by
    rw [hsdef]
    apply (Nat.le_div_iff_mul_le h8rpos).mpr
    have heq : 2 * r * (8 * r) = 16 * r ^ 2 := by ring
    omega
  have h8rs : 8 * r * s < d := by
    have h := Nat.div_mul_le_self (d - 1) (8 * r)
    have heq : s * (8 * r) = 8 * r * s := by ring
    rw [← hsdef] at h
    omega
  have hspos : 0 < s := by omega
  have hdP : d ≤ 8 * r * (s + r) := by
    have hdm := Nat.div_add_mod (d - 1) (8 * r)
    rw [← hsdef] at hdm
    have hmod := Nat.mod_lt (d - 1) h8rpos
    have heq1 : 8 * r * s + (d - 1) % (8 * r) = d - 1 := by
      have he : (8 * r) * s + (d - 1) % (8 * r) = d - 1 := hdm
      omega
    have heq2 : 8 * r * (s + 1) = 8 * r * s + 8 * r := by ring
    have heq3 : 8 * r * s + 8 * r ≤ 8 * r * (s + r) := by
      have hle : s + 1 ≤ s + r := by omega
      calc 8 * r * s + 8 * r = 8 * r * (s + 1) := by ring
        _ ≤ 8 * r * (s + r) := Nat.mul_le_mul_left _ hle
    omega
  have hrs : r ≤ s := by omega
  set S := couplerEndpoints L_edges with hSdef
  have hSle : S.card ≤ 2 * L_edges.card := c58_couplerEndpoints_card_le L_edges
  set IA : Finset (ℕ × ℕ × ℕ) := Finset.range (L + 1) ×ˢ Finset.range (L + 1) ×ˢ Finset.range (L + 1) with hIAdef
  set IB : Finset (ℕ × ℕ × ℕ × ℕ) := Finset.range (L + 1) ×ˢ Finset.range (L + 1) ×ˢ Finset.range (L + 1) ×ˢ Finset.range (L + 1) with hIBdef
  set IH : Finset (ℕ × ℕ) := (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter (fun b => d ≤ 4 * r * s + (c64Tile L s r b.1 b.2 ∩ S).card) with hIHdef
  set Afin : Finset (Fin L × Fin L) := IA.biUnion (c64PieceA L r d s S) with hAdef
  set Bfin : Finset (Fin L × Fin L) := IB.biUnion (c64PieceB L r d s S) with hBdef
  set Cfin : Finset (Fin L × Fin L) := c64Bad L s r ∪ S ∪ IH.biUnion (fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2) with hCdef
  have hAcorr : IsCorrectable C Afin := by
    apply c59_biUnion_correctable C L_edges hemb IA (c64PieceA L r d s S)
    · intro i _
      exact c64_pieceA_correctable C L_edges hr hd hs2 h8rs hdist hemb i
    · intro i _
      exact c64_pieceA_disjoint i
    · intro i _ j _ hij p hp q hq
      exact c64_pieceA_sep hs2 i j hij p hp q hq
  have hBcorr : IsCorrectable C Bfin := by
    apply c59_biUnion_correctable C L_edges hemb IB (c64PieceB L r d s S)
    · intro i _
      exact c64_pieceB_correctable C L_edges hr hd hs2 h8rs hdist hemb i
    · intro i _
      exact c64_pieceB_disjoint i
    · intro i _ j _ hij p hp q hq
      exact c64_pieceB_sep hs2 i j hij p hp q hq
  have hcov : Afin ∪ Bfin ∪ Cfin = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro p
    have hxlt := p.1.isLt
    have hylt := p.2.isLt
    have hbxlt : p.1.val / (s + r) < L + 1 := by have h := Nat.div_le_self p.1.val (s + r); omega
    have hbylt : p.2.val / (s + r) < L + 1 := by have h := Nat.div_le_self p.2.val (s + r); omega
    have htlt : p.2.val / (r + 1) < L + 1 := by have h := Nat.div_le_self p.2.val (r + 1); omega
    by_cases hpS : p ∈ S
    · simp only [hCdef, Finset.mem_union]
      exact Or.inr (Or.inl (Or.inr hpS))
    · by_cases hx : p.1.val % (s + r) < s
      · by_cases hy : p.2.val % (s + r) < s
        · have htile : p ∈ c64Tile L s r (p.1.val / (s + r)) (p.2.val / (s + r)) := by
            rw [c64_tile_mem]
            have hxdm := Nat.div_add_mod p.1.val (s + r)
            have hydm := Nat.div_add_mod p.2.val (s + r)
            have he1 : (s + r) * (p.1.val / (s + r)) = p.1.val / (s + r) * (s + r) := by ring
            have he2 : (s + r) * (p.2.val / (s + r)) = p.2.val / (s + r) * (s + r) := by ring
            refine ⟨by omega, by omega, by omega, by omega⟩
          by_cases hheavy : d ≤ 4 * r * s + (c64Tile L s r (p.1.val / (s + r)) (p.2.val / (s + r)) ∩ S).card
          · by_cases hint : r ≤ p.1.val % (s + r) ∧ p.1.val % (s + r) < s - r ∧ r ≤ p.2.val % (s + r) ∧ p.2.val % (s + r) < s - r
            · by_cases hpar : (p.2.val / (r + 1)) % 2 = 0
              · simp only [Finset.mem_union]
                refine Or.inl (Or.inl ?_)
                apply Finset.mem_biUnion.mpr
                refine ⟨(p.1.val / (s + r), p.2.val / (s + r), p.2.val / (r + 1)), ?_, ?_⟩
                · simp only [hIAdef, Finset.mem_product, Finset.mem_range]
                  exact ⟨hbxlt, hbylt, htlt⟩
                · unfold c64PieceA
                  rw [if_pos hheavy, if_pos hpar]
                  simp only [Finset.mem_filter, c64IntTile]
                  exact ⟨⟨htile, hint⟩, hpS, trivial⟩
              · have hpar1 : (p.2.val / (r + 1)) % 2 = 1 := by
                  have h := Nat.mod_two_eq_zero_or_one (p.2.val / (r + 1))
                  omega
                simp only [Finset.mem_union]
                refine Or.inl (Or.inr ?_)
                apply Finset.mem_biUnion.mpr
                refine ⟨(p.1.val / (s + r), p.2.val / (s + r), 2, p.2.val / (r + 1)), ?_, ?_⟩
                · simp only [hIBdef, Finset.mem_product, Finset.mem_range]
                  exact ⟨hbxlt, hbylt, by omega, htlt⟩
                · unfold c64PieceB
                  rw [if_neg (by omega : (2 : ℕ) ≠ 0), if_neg (by omega : (2 : ℕ) ≠ 1), if_pos ⟨rfl, hheavy, hpar1⟩]
                  simp only [Finset.mem_filter, c64IntTile]
                  exact ⟨⟨htile, hint⟩, hpS, trivial⟩
            · simp only [hCdef, Finset.mem_union]
              refine Or.inr (Or.inr ?_)
              apply Finset.mem_biUnion.mpr
              refine ⟨(p.1.val / (s + r), p.2.val / (s + r)), ?_, ?_⟩
              · simp only [hIHdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                exact ⟨⟨hbxlt, hbylt⟩, hheavy⟩
              · simp only [Finset.mem_sdiff, c64IntTile, Finset.mem_filter]
                refine ⟨htile, ?_⟩
                intro hc
                exact hint hc.2
          · simp only [Finset.mem_union]
            refine Or.inl (Or.inl ?_)
            apply Finset.mem_biUnion.mpr
            refine ⟨(p.1.val / (s + r), p.2.val / (s + r), 0), ?_, ?_⟩
            · simp only [hIAdef, Finset.mem_product, Finset.mem_range]
              exact ⟨hbxlt, hbylt, by omega⟩
            · unfold c64PieceA
              rw [if_neg hheavy, if_pos rfl]
              simp only [Finset.mem_filter]
              exact ⟨htile, hpS⟩
        · by_cases hxr : r ≤ p.1.val % (s + r) ∧ p.1.val % (s + r) < s - r
          · simp only [Finset.mem_union]
            refine Or.inl (Or.inr ?_)
            apply Finset.mem_biUnion.mpr
            refine ⟨(p.1.val / (s + r), p.2.val / (s + r), 0, 0), ?_, ?_⟩
            · simp only [hIBdef, Finset.mem_product, Finset.mem_range]
              exact ⟨hbxlt, hbylt, by omega, by omega⟩
            · unfold c64PieceB
              rw [if_pos rfl, if_pos rfl]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, by omega, hxr.1, hxr.2, hpS⟩
          · simp only [hCdef, Finset.mem_union]
            refine Or.inr (Or.inl (Or.inl ?_))
            simp only [c64Bad, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, by omega⟩
      · by_cases hy : p.2.val % (s + r) < s
        · simp only [Finset.mem_union]
          refine Or.inl (Or.inr ?_)
          apply Finset.mem_biUnion.mpr
          refine ⟨(p.1.val / (s + r), p.2.val / (s + r), 1, 0), ?_, ?_⟩
          · simp only [hIBdef, Finset.mem_product, Finset.mem_range]
            exact ⟨hbxlt, hbylt, by omega, by omega⟩
          · unfold c64PieceB
            rw [if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl, if_pos rfl]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, by omega, hy, hpS⟩
        · simp only [hCdef, Finset.mem_union]
          refine Or.inr (Or.inl (Or.inl ?_))
          simp only [c64Bad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, by omega⟩
  obtain ⟨_, h62_2, _, _⟩ := target_62 C
  have hkC : cssLogicalDimZ C ≤ Cfin.card := h62_2 Afin Bfin Cfin hcov hAcorr.2 hBcorr.1
  have hBadBound : (c64Bad L s r).card * d ^ 2 ≤ 320 * r ^ 4 * (L * L) := by
    rw [c64_bad_card_eq]
    exact c63_badX_prod_d_sq_le hr hs2 h2 hdP
  have hHeavyCard : (IH.biUnion (fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2)).card ≤ S.card := by
    have hdisj : (↑IH : Set (ℕ × ℕ)).PairwiseDisjoint (fun b => ↑(c64Tile L s r b.1 b.2 ∩ S)) := by
      intro b _ c _ hne
      simp only [Function.onFun]
      apply Finset.disjoint_left.mpr
      intro p hp hp2
      simp only [Finset.mem_inter] at hp hp2
      have htp := c64_tile_mem.mp hp.1
      have htq := c64_tile_mem.mp hp2.1
      have hdivx1 : p.1.val / (s + r) = b.1 := c64_div_eq htp.1 htp.2.1 hrs
      have hdivx2 : p.1.val / (s + r) = c.1 := c64_div_eq htq.1 htq.2.1 hrs
      have hdivy1 : p.2.val / (s + r) = b.2 := c64_div_eq htp.2.2.1 htp.2.2.2 hrs
      have hdivy2 : p.2.val / (s + r) = c.2 := c64_div_eq htq.2.2.1 htq.2.2.2 hrs
      apply hne
      exact Prod.ext (by omega) (by omega)
    have hsum_eq : ∑ b ∈ IH, (c64Tile L s r b.1 b.2 ∩ S).card = (IH.biUnion (fun b => c64Tile L s r b.1 b.2 ∩ S)).card := (Finset.card_biUnion hdisj).symm
    have hsum_le : ∑ b ∈ IH, (c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2).card ≤ ∑ b ∈ IH, (c64Tile L s r b.1 b.2 ∩ S).card := by
      apply Finset.sum_le_sum
      intro b hb
      have hbheavy : d ≤ 4 * r * s + (c64Tile L s r b.1 b.2 ∩ S).card := by
        simp only [hIHdef, Finset.mem_filter] at hb
        exact hb.2
      have hbdr := c64_bdr_card_le (L := L) (s := s) (r := r) (bx := b.1) (byy := b.2) hs2
      have h48 : 8 * r * s = 4 * r * s + 4 * r * s := by ring
      omega
    have hbi_le := Finset.card_biUnion_le (s := IH) (t := fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2)
    have hsubS : IH.biUnion (fun b => c64Tile L s r b.1 b.2 ∩ S) ⊆ S := Finset.biUnion_subset.mpr (fun b _ => Finset.inter_subset_right)
    have hcardS := Finset.card_le_card hsubS
    omega
  have hCcard : Cfin.card ≤ (c64Bad L s r).card + S.card + (IH.biUnion (fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2)).card := by
    have h1 := Finset.card_union_le (c64Bad L s r ∪ S) (IH.biUnion (fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2))
    have h2 := Finset.card_union_le (c64Bad L s r) S
    rw [hCdef]
    omega
  have hScard2 : S.card * d ^ 2 ≤ 2 * L_edges.card * d ^ 2 := Nat.mul_le_mul_right _ hSle
  have hHcard2 : (IH.biUnion (fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2)).card * d ^ 2 ≤ 2 * L_edges.card * d ^ 2 := by
    have hle : (IH.biUnion (fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2)).card ≤ 2 * L_edges.card := le_trans hHeavyCard hSle
    exact Nat.mul_le_mul_right _ hle
  calc cssLogicalDimZ C * d ^ 2 ≤ Cfin.card * d ^ 2 := Nat.mul_le_mul_right _ hkC
    _ ≤ ((c64Bad L s r).card + S.card + (IH.biUnion (fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2)).card) * d ^ 2 := Nat.mul_le_mul_right _ hCcard
    _ = (c64Bad L s r).card * d ^ 2 + S.card * d ^ 2 + (IH.biUnion (fun b => c64Tile L s r b.1 b.2 \ c64IntTile L s r b.1 b.2)).card * d ^ 2 := by ring
    _ ≤ 320 * r ^ 4 * (L * L) + 2 * L_edges.card * d ^ 2 + 2 * L_edges.card * d ^ 2 := by omega
    _ = 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 := by ring

lemma c68_circShift_mul (ℓ : ℕ) [NeZero ℓ] (a b : ZMod ℓ) :
    circShift ℓ a * circShift ℓ b = circShift ℓ (a + b) := by
  ext i j
  simp only [Matrix.mul_apply, circShift, Matrix.of_apply]
  rw [Finset.sum_eq_single (i + a)]
  · by_cases hj : j = i + (a + b)
    · simp [hj, add_assoc]
    · simp [hj, add_assoc]
  · intro k _ hk
    simp [hk]
  · intro hcon
    simp at hcon

lemma c68_circPoly_comm (ℓ : ℕ) [NeZero ℓ] (S T : Finset (ZMod ℓ)) :
    circPoly ℓ S * circPoly ℓ T = circPoly ℓ T * circPoly ℓ S := by
  unfold circPoly
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [c68_circShift_mul, c68_circShift_mul, add_comm y x]

lemma c68_circPoly_row_weight (ℓ : ℕ) [NeZero ℓ] (S : Finset (ZMod ℓ)) (i : ZMod ℓ) :
    (Finset.univ.filter (fun j => circPoly ℓ S i j ≠ 0)).card ≤ S.card := by
  calc (Finset.univ.filter (fun j => circPoly ℓ S i j ≠ 0)).card
      ≤ (S.image (fun a => i + a)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_image]
        by_contra hcon
        push Not at hcon
        apply hj
        unfold circPoly
        rw [Matrix.sum_apply]
        apply Finset.sum_eq_zero
        intro a ha
        have hne : ¬ j = i + a := fun hjeq => hcon a ha hjeq.symm
        simp only [circShift, Matrix.of_apply]
        simp [hne]
    _ ≤ S.card := Finset.card_image_le

lemma c68_circPoly_col_weight (ℓ : ℕ) [NeZero ℓ] (S : Finset (ZMod ℓ)) (j : ZMod ℓ) :
    (Finset.univ.filter (fun i => circPoly ℓ S i j ≠ 0)).card ≤ S.card := by
  calc (Finset.univ.filter (fun i => circPoly ℓ S i j ≠ 0)).card
      ≤ (S.image (fun a => j - a)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_image]
        by_contra hcon
        push Not at hcon
        apply hi
        unfold circPoly
        rw [Matrix.sum_apply]
        apply Finset.sum_eq_zero
        intro a ha
        have hne : ¬ j = i + a := by
          intro hjeq
          apply hcon a ha
          rw [hjeq]
          simp
        simp only [circShift, Matrix.of_apply]
        simp [hne]
    _ ≤ S.card := Finset.card_image_le

lemma c68_circPoly_weights (ℓ : ℕ) [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    maxRowWeight (circPoly ℓ S) ≤ S.card ∧ maxColWeight (circPoly ℓ S) ≤ S.card := by
  unfold maxRowWeight maxColWeight
  constructor
  · apply Finset.sup_le
    intro i _
    exact c68_circPoly_row_weight ℓ S i
  · apply Finset.sup_le
    intro j _
    exact c68_circPoly_col_weight ℓ S j

lemma c69_ldpc_grid_upper {L r w q : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (hldpc : IsLDPC C w q) :
    ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
      IsGridEmbedded C r L_edges ∧ L_edges.card ≤ 2 * w * q * (L * L) := by
  obtain ⟨h1, h2, h3, h4⟩ := hldpc
  have hEX : (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card ≤ (L * L) * (q * w) := by
    have hsub : Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ⊆ Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0)))) := by
      intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      obtain ⟨i, hi1, hi2⟩ := hpq
      apply Finset.mem_biUnion.mpr
      refine ⟨pq.1, Finset.mem_univ pq.1, ?_⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton_self pq.1, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi2
    have hper : ∀ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card ≤ q * w := by
      intro p
      have hcolp : (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card ≤ q := by
        have hle : (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card ≤ Finset.univ.sup (fun j => (Finset.univ.filter (fun i => C.HX i j ≠ 0)).card) := Finset.le_sup (f := fun j => (Finset.univ.filter (fun i => C.HX i j ≠ 0)).card) (Finset.mem_univ p)
        exact le_trans hle h3
      have hrow : ∀ i : mx, (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card ≤ w := by
        intro i
        have hle : (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card ≤ Finset.univ.sup (fun i' => (Finset.univ.filter (fun qq => C.HX i' qq ≠ 0)).card) := Finset.le_sup (f := fun i' => (Finset.univ.filter (fun qq => C.HX i' qq ≠ 0)).card) (Finset.mem_univ i)
        exact le_trans hle h1
      calc ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HX i p ≠ 0), (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HX i p ≠ 0), w := Finset.sum_le_sum (fun i _ => hrow i)
        _ = (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card * w := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q * w := mul_le_mul_of_nonneg_right hcolp (Nat.zero_le w)
    calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card ≤ (Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))))).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Fin L × Fin L, (({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0)))).card := Finset.card_biUnion_le
      _ = ∑ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card := by
            apply Finset.sum_congr rfl
            intro p _
            simp
      _ ≤ ∑ p : Fin L × Fin L, q * w := Finset.sum_le_sum (fun p _ => hper p)
      _ = (L * L) * (q * w) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  have hEZ : (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (L * L) * (q * w) := by
    have hsub : Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) ⊆ Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)))) := by
      intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      obtain ⟨i, hi1, hi2⟩ := hpq
      apply Finset.mem_biUnion.mpr
      refine ⟨pq.1, Finset.mem_univ pq.1, ?_⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton_self pq.1, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi2
    have hper : ∀ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card ≤ q * w := by
      intro p
      have hcolp : (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card ≤ q := by
        have hle : (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card ≤ Finset.univ.sup (fun j => (Finset.univ.filter (fun i => C.HZ i j ≠ 0)).card) := Finset.le_sup (f := fun j => (Finset.univ.filter (fun i => C.HZ i j ≠ 0)).card) (Finset.mem_univ p)
        exact le_trans hle h4
      have hrow : ∀ i : mz, (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card ≤ w := by
        intro i
        have hle : (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card ≤ Finset.univ.sup (fun i' => (Finset.univ.filter (fun qq => C.HZ i' qq ≠ 0)).card) := Finset.le_sup (f := fun i' => (Finset.univ.filter (fun qq => C.HZ i' qq ≠ 0)).card) (Finset.mem_univ i)
        exact le_trans hle h2
      calc ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HZ i p ≠ 0), (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HZ i p ≠ 0), w := Finset.sum_le_sum (fun i _ => hrow i)
        _ = (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card * w := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q * w := mul_le_mul_of_nonneg_right hcolp (Nat.zero_le w)
    calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))))).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Fin L × Fin L, (({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)))).card := Finset.card_biUnion_le
      _ = ∑ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card := by
            apply Finset.sum_congr rfl
            intro p _
            simp
      _ ≤ ∑ p : Fin L × Fin L, q * w := Finset.sum_le_sum (fun p _ => hper p)
      _ = (L * L) * (q * w) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  refine ⟨Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i p qq hp hq
      have hedge : (p, qq) ∈ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) := by
        apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hp, hq⟩
      tauto
    · intro i p qq hp hq
      have hedge : (p, qq) ∈ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) := by
        apply Finset.mem_union_right
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hp, hq⟩
      tauto
  · calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card + (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card := Finset.card_union_le _ _
      _ ≤ (L * L) * (q * w) + (L * L) * (q * w) := Nat.add_le_add hEX hEZ
      _ = 2 * w * q * (L * L) := by ring

lemma c71_ldpc_grid_upper {L r w q : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (hldpc : IsLDPC C w q) :
    ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
      IsGridEmbedded C r L_edges ∧ L_edges.card ≤ 2 * w * q * (L * L) := by
  obtain ⟨h1, h2, h3, h4⟩ := hldpc
  have hEX : (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card ≤ (L * L) * (q * w) := by
    have hsub : Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ⊆ Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0)))) := by
      intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      obtain ⟨i, hi1, hi2⟩ := hpq
      apply Finset.mem_biUnion.mpr
      refine ⟨pq.1, Finset.mem_univ pq.1, ?_⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton_self pq.1, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi2
    have hper : ∀ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card ≤ q * w := by
      intro p
      have hcolp : (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card ≤ q := by
        have hle : (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card ≤ Finset.univ.sup (fun j => (Finset.univ.filter (fun i => C.HX i j ≠ 0)).card) := Finset.le_sup (f := fun j => (Finset.univ.filter (fun i => C.HX i j ≠ 0)).card) (Finset.mem_univ p)
        exact le_trans hle h3
      have hrow : ∀ i : mx, (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card ≤ w := by
        intro i
        have hle : (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card ≤ Finset.univ.sup (fun i' => (Finset.univ.filter (fun qq => C.HX i' qq ≠ 0)).card) := Finset.le_sup (f := fun i' => (Finset.univ.filter (fun qq => C.HX i' qq ≠ 0)).card) (Finset.mem_univ i)
        exact le_trans hle h1
      calc ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HX i p ≠ 0), (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HX i p ≠ 0), w := Finset.sum_le_sum (fun i _ => hrow i)
        _ = (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card * w := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q * w := mul_le_mul_of_nonneg_right hcolp (Nat.zero_le w)
    calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card ≤ (Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))))).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Fin L × Fin L, (({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0)))).card := Finset.card_biUnion_le
      _ = ∑ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card := by
            apply Finset.sum_congr rfl
            intro p _
            simp
      _ ≤ ∑ p : Fin L × Fin L, q * w := Finset.sum_le_sum (fun p _ => hper p)
      _ = (L * L) * (q * w) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  have hEZ : (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (L * L) * (q * w) := by
    have hsub : Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) ⊆ Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)))) := by
      intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      obtain ⟨i, hi1, hi2⟩ := hpq
      apply Finset.mem_biUnion.mpr
      refine ⟨pq.1, Finset.mem_univ pq.1, ?_⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton_self pq.1, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi2
    have hper : ∀ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card ≤ q * w := by
      intro p
      have hcolp : (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card ≤ q := by
        have hle : (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card ≤ Finset.univ.sup (fun j => (Finset.univ.filter (fun i => C.HZ i j ≠ 0)).card) := Finset.le_sup (f := fun j => (Finset.univ.filter (fun i => C.HZ i j ≠ 0)).card) (Finset.mem_univ p)
        exact le_trans hle h4
      have hrow : ∀ i : mz, (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card ≤ w := by
        intro i
        have hle : (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card ≤ Finset.univ.sup (fun i' => (Finset.univ.filter (fun qq => C.HZ i' qq ≠ 0)).card) := Finset.le_sup (f := fun i' => (Finset.univ.filter (fun qq => C.HZ i' qq ≠ 0)).card) (Finset.mem_univ i)
        exact le_trans hle h2
      calc ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HZ i p ≠ 0), (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HZ i p ≠ 0), w := Finset.sum_le_sum (fun i _ => hrow i)
        _ = (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card * w := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q * w := mul_le_mul_of_nonneg_right hcolp (Nat.zero_le w)
    calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))))).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Fin L × Fin L, (({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)))).card := Finset.card_biUnion_le
      _ = ∑ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card := by
            apply Finset.sum_congr rfl
            intro p _
            simp
      _ ≤ ∑ p : Fin L × Fin L, q * w := Finset.sum_le_sum (fun p _ => hper p)
      _ = (L * L) * (q * w) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  refine ⟨Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i p qq hp hq
      have hedge : (p, qq) ∈ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) := by
        apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hp, hq⟩
      tauto
    · intro i p qq hp hq
      have hedge : (p, qq) ∈ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) := by
        apply Finset.mem_union_right
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hp, hq⟩
      tauto
  · calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card + (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card := Finset.card_union_le _ _
      _ ≤ (L * L) * (q * w) + (L * L) * (q * w) := Nat.add_le_add hEX hEZ
      _ = 2 * w * q * (L * L) := by ring

lemma c70_ldpc_grid_upper {L r w q : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz) (hldpc : IsLDPC C w q) :
    ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
      IsGridEmbedded C r L_edges ∧ L_edges.card ≤ 2 * w * q * (L * L) := by
  obtain ⟨h1, h2, h3, h4⟩ := hldpc
  have hEX : (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card ≤ (L * L) * (q * w) := by
    have hsub : Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ⊆ Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0)))) := by
      intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      obtain ⟨i, hi1, hi2⟩ := hpq
      apply Finset.mem_biUnion.mpr
      refine ⟨pq.1, Finset.mem_univ pq.1, ?_⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton_self pq.1, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi2
    have hper : ∀ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card ≤ q * w := by
      intro p
      have hcolp : (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card ≤ q := by
        have hle : (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card ≤ Finset.univ.sup (fun j => (Finset.univ.filter (fun i => C.HX i j ≠ 0)).card) := Finset.le_sup (f := fun j => (Finset.univ.filter (fun i => C.HX i j ≠ 0)).card) (Finset.mem_univ p)
        exact le_trans hle h3
      have hrow : ∀ i : mx, (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card ≤ w := by
        intro i
        have hle : (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card ≤ Finset.univ.sup (fun i' => (Finset.univ.filter (fun qq => C.HX i' qq ≠ 0)).card) := Finset.le_sup (f := fun i' => (Finset.univ.filter (fun qq => C.HX i' qq ≠ 0)).card) (Finset.mem_univ i)
        exact le_trans hle h1
      calc ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HX i p ≠ 0), (Finset.univ.filter (fun qq => C.HX i qq ≠ 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HX i p ≠ 0), w := Finset.sum_le_sum (fun i _ => hrow i)
        _ = (Finset.univ.filter (fun i => C.HX i p ≠ 0)).card * w := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q * w := mul_le_mul_of_nonneg_right hcolp (Nat.zero_le w)
    calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card ≤ (Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))))).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Fin L × Fin L, (({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0)))).card := Finset.card_biUnion_le
      _ = ∑ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HX i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HX i qq ≠ 0))).card := by
            apply Finset.sum_congr rfl
            intro p _
            simp
      _ ≤ ∑ p : Fin L × Fin L, q * w := Finset.sum_le_sum (fun p _ => hper p)
      _ = (L * L) * (q * w) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  have hEZ : (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (L * L) * (q * w) := by
    have hsub : Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) ⊆ Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)))) := by
      intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      obtain ⟨i, hi1, hi2⟩ := hpq
      apply Finset.mem_biUnion.mpr
      refine ⟨pq.1, Finset.mem_univ pq.1, ?_⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton_self pq.1, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi2
    have hper : ∀ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card ≤ q * w := by
      intro p
      have hcolp : (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card ≤ q := by
        have hle : (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card ≤ Finset.univ.sup (fun j => (Finset.univ.filter (fun i => C.HZ i j ≠ 0)).card) := Finset.le_sup (f := fun j => (Finset.univ.filter (fun i => C.HZ i j ≠ 0)).card) (Finset.mem_univ p)
        exact le_trans hle h4
      have hrow : ∀ i : mz, (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card ≤ w := by
        intro i
        have hle : (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card ≤ Finset.univ.sup (fun i' => (Finset.univ.filter (fun qq => C.HZ i' qq ≠ 0)).card) := Finset.le_sup (f := fun i' => (Finset.univ.filter (fun qq => C.HZ i' qq ≠ 0)).card) (Finset.mem_univ i)
        exact le_trans hle h2
      calc ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HZ i p ≠ 0), (Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => C.HZ i p ≠ 0), w := Finset.sum_le_sum (fun i _ => hrow i)
        _ = (Finset.univ.filter (fun i => C.HZ i p ≠ 0)).card * w := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q * w := mul_le_mul_of_nonneg_right hcolp (Nat.zero_le w)
    calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (Finset.univ.biUnion (fun p => ({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))))).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Fin L × Fin L, (({p} : Finset (Fin L × Fin L)).product ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0)))).card := Finset.card_biUnion_le
      _ = ∑ p : Fin L × Fin L, ((Finset.univ.filter (fun i => C.HZ i p ≠ 0)).biUnion (fun i => Finset.univ.filter (fun qq => C.HZ i qq ≠ 0))).card := by
            apply Finset.sum_congr rfl
            intro p _
            simp
      _ ≤ ∑ p : Fin L × Fin L, q * w := Finset.sum_le_sum (fun p _ => hper p)
      _ = (L * L) * (q * w) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  refine ⟨Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i p qq hp hq
      have hedge : (p, qq) ∈ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) := by
        apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hp, hq⟩
      tauto
    · intro i p qq hp hq
      have hedge : (p, qq) ∈ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0) := by
        apply Finset.mem_union_right
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hp, hq⟩
      tauto
  · calc (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0) ∪ Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card ≤ (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mx, C.HX i pq.1 ≠ 0 ∧ C.HX i pq.2 ≠ 0)).card + (Finset.univ.filter (fun pq : (Fin L × Fin L) × (Fin L × Fin L) => ∃ i : mz, C.HZ i pq.1 ≠ 0 ∧ C.HZ i pq.2 ≠ 0)).card := Finset.card_union_le _ _
      _ ≤ (L * L) * (q * w) + (L * L) * (q * w) := Nat.add_le_add hEX hEZ
      _ = 2 * w * q * (L * L) := by ring

lemma c72_qcBlock_weights (m ℓ : ℕ) [NeZero ℓ] (A : Fin m → Fin m → Finset (ZMod ℓ))
    (wA qA : ℕ)
    (hw : ∀ i : Fin m, (∑ j : Fin m, (A i j).card) ≤ wA)
    (hq : ∀ j : Fin m, (∑ i : Fin m, (A i j).card) ≤ qA) :
    maxRowWeight (qcBlock m ℓ A) ≤ wA ∧ maxColWeight (qcBlock m ℓ A) ≤ qA := by
  constructor
  · unfold maxRowWeight
    apply Finset.sup_le
    intro p _
    obtain ⟨i, u⟩ := p
    unfold hammingWeight
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hw i)
    have hsum : (∑ v : ZMod ℓ, (if qcBlock m ℓ A (i, u) (j, v) ≠ 0 then 1 else 0))
        = (Finset.univ.filter (fun v : ZMod ℓ => circPoly ℓ (A i j) u v ≠ 0)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : circPoly ℓ (A i j) u v ≠ 0 <;> simp [qcBlock, h]
    rw [hsum]
    exact c68_circPoly_row_weight ℓ (A i j) u
  · unfold maxColWeight
    apply Finset.sup_le
    intro q _
    obtain ⟨j, v⟩ := q
    unfold hammingWeight
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hq j)
    have hsum : (∑ u : ZMod ℓ, (if qcBlock m ℓ A (i, u) (j, v) ≠ 0 then 1 else 0))
        = (Finset.univ.filter (fun u : ZMod ℓ => circPoly ℓ (A i j) u v ≠ 0)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : circPoly ℓ (A i j) u v ≠ 0 <;> simp [qcBlock, h]
    rw [hsum]
    exact c68_circPoly_col_weight ℓ (A i j) v

lemma c71_qcBlock_weights (m ℓ : ℕ) [NeZero ℓ] (A : Fin m → Fin m → Finset (ZMod ℓ))
    (wA qA : ℕ)
    (hw : ∀ i : Fin m, (∑ j : Fin m, (A i j).card) ≤ wA)
    (hq : ∀ j : Fin m, (∑ i : Fin m, (A i j).card) ≤ qA) :
    maxRowWeight (qcBlock m ℓ A) ≤ wA ∧ maxColWeight (qcBlock m ℓ A) ≤ qA := by
  constructor
  · unfold maxRowWeight
    apply Finset.sup_le
    intro p _
    obtain ⟨i, u⟩ := p
    have hcard : hammingWeight (fun q : Fin m × ZMod ℓ => qcBlock m ℓ A (i, u) q)
        = ∑ j : Fin m, (Finset.univ.filter (fun v : ZMod ℓ => circPoly ℓ (A i j) u v ≠ 0)).card := by
      unfold hammingWeight
      rw [Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : circPoly ℓ (A i j) u v ≠ 0 <;> simp [qcBlock, h]
    rw [hcard]
    exact le_trans (Finset.sum_le_sum fun j _ => c68_circPoly_row_weight ℓ (A i j) u) (hw i)
  · unfold maxColWeight
    apply Finset.sup_le
    intro q _
    obtain ⟨j, v⟩ := q
    have hcard : hammingWeight (fun p : Fin m × ZMod ℓ => qcBlock m ℓ A p (j, v))
        = ∑ i : Fin m, (Finset.univ.filter (fun u : ZMod ℓ => circPoly ℓ (A i j) u v ≠ 0)).card := by
      unfold hammingWeight
      rw [Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : circPoly ℓ (A i j) u v ≠ 0 <;> simp [qcBlock, h]
    rw [hcard]
    exact le_trans (Finset.sum_le_sum fun i _ => c68_circPoly_col_weight ℓ (A i j) v) (hq j)

lemma c78_target75_uncond : ∀ {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
    1 ≤ L → 1 ≤ r → 1 ≤ d →
    HasDistanceAtLeast C d → IsGridEmbedded C r L_edges →
    (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
    (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) ∧
    ((320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
      0 < L_edges.card ∧
      cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
    (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      cssLogicalDimZ C ≤ 8 * L_edges.card ∧
      (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C → cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2))) :=
  c64_target75_uncond

lemma c78_target76_uncond : ∀ {ℓ m : ℕ} [NeZero ℓ]
    (S T : Finset (ZMod ℓ)) (A : Fin m → Fin m → Finset (ZMod ℓ)) (wA qA : ℕ),
    (∀ i : Fin m, (∑ j : Fin m, (A i j).card) ≤ wA) →
    (∀ j : Fin m, (∑ i : Fin m, (A i j).card) ≤ qA) →
    circPoly ℓ S * circPoly ℓ T = circPoly ℓ T * circPoly ℓ S ∧
    maxRowWeight (circPoly ℓ S) ≤ S.card ∧
    maxColWeight (circPoly ℓ S) ≤ S.card ∧
    maxRowWeight (qcBlock m ℓ A) ≤ wA ∧
    maxColWeight (qcBlock m ℓ A) ≤ qA ∧
    (∀ {L r w q : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz), IsLDPC C w q →
      ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
        IsGridEmbedded C r L_edges ∧ L_edges.card ≤ 2 * w * q * (L * L)) ∧
    (∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz)
      (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d → IsGridEmbedded C r L_edges →
      2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      cssLogicalDimZ C ≤ 8 * L_edges.card) := by
  intro ℓ m _ S T A wA qA hw hq
  refine ⟨c68_circPoly_comm ℓ S T, (c68_circPoly_weights ℓ S).1,
    (c68_circPoly_weights ℓ S).2, (c72_qcBlock_weights m ℓ A wA qA hw hq).1,
    (c72_qcBlock_weights m ℓ A wA qA hw hq).2, ?_, ?_⟩
  · intro L r w q mx mz _ _ _ _ C hldpc
    exact c69_ldpc_grid_upper C hldpc
  · intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist hemb hcond
    exact ((c64_target75_uncond C L_edges hL hr hd hdist hemb).2.2.2 hcond).1

lemma c78_target77_uncond :
    (∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz)
      (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d → IsGridEmbedded C r L_edges →
      (cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2) ∧
      (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) ∧
      ((320 * r ^ 4 * (L * L) < cssLogicalDimZ C * d ^ 2 →
        0 < L_edges.card ∧
        cssLogicalDimZ C * d ^ 2 - 320 * r ^ 4 * (L * L) ≤ 4 * L_edges.card * d ^ 2) ∧
      (2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
        cssLogicalDimZ C ≤ 8 * L_edges.card ∧
        (8 * r * L ≤ d → 1 ≤ cssLogicalDimZ C → cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2)))) ∧
    (∀ {ℓ m : ℕ} [NeZero ℓ]
      (S T : Finset (ZMod ℓ)) (A : Fin m → Fin m → Finset (ZMod ℓ)) (wA qA : ℕ),
      (∀ i : Fin m, (∑ j : Fin m, (A i j).card) ≤ wA) →
      (∀ j : Fin m, (∑ i : Fin m, (A i j).card) ≤ qA) →
      circPoly ℓ S * circPoly ℓ T = circPoly ℓ T * circPoly ℓ S ∧
      maxRowWeight (circPoly ℓ S) ≤ S.card ∧
      maxColWeight (circPoly ℓ S) ≤ S.card ∧
      maxRowWeight (qcBlock m ℓ A) ≤ wA ∧
      maxColWeight (qcBlock m ℓ A) ≤ qA ∧
      (∀ {L r w q : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz), IsLDPC C w q →
        ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
          IsGridEmbedded C r L_edges ∧ L_edges.card ≤ 2 * w * q * (L * L)) ∧
      (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d → IsGridEmbedded C r L_edges →
        2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
        cssLogicalDimZ C ≤ 8 * L_edges.card)) ∧
    (bptPlanarCap 105 10 = (21 / 20 : ℝ)) := by
  exact ⟨c64_target75_uncond, c78_target76_uncond, target_65.1.1⟩

theorem target_62_aux :
    ∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      (∀ (d : ℕ) (A : Finset n),
        HasDistanceAtLeast C d → A.card < d →
        IsCorrectable C A ∧
        logicalSupportDimZ C A = 0 ∧
        logicalSupportDimX C A = 0 ∧
        (∀ v : n → ZMod 2, v ∈ binKer C.HZ → ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0) ∧
        (∀ u : n → ZMod 2, u ∈ binKer C.HX → ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0)) ∧
      (∀ (A B C_sep : Finset n),
        A ∪ B ∪ C_sep = Finset.univ →
        IsXCorrectable C A → IsZCorrectable C B →
        cssLogicalDimZ C ≤ C_sep.card) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (parts : ι → Finset n),
        (∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s)) →
        (∀ r : ι, IsCorrectable C (parts r)) →
        (∀ (i : mx) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HX i j ≠ 0) ∧ (∃ j ∈ parts s, C.HX i j ≠ 0))) →
        (∀ (i : mz) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HZ i j ≠ 0) ∧ (∃ j ∈ parts s, C.HZ i j ≠ 0))) →
        IsCorrectable C (Finset.univ.biUnion parts)) ∧
      (∀ (A B : Finset n),
        Disjoint A B →
        IsCorrectable C A → IsCorrectable C B →
        (∀ (i : mx), (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A ∪ B) →
        (∀ (i : mz), (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A ∪ B) →
        IsCorrectable C (A ∪ B)) :=
  target_62

theorem target_63_aux :
    ∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      (IsGridEmbedded C r ∅ →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) ∧
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
      (∀ (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card ∧
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤
          20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
            2 * ((L_edges.card : ℕ) : ℝ) ∧
        (20 * r ^ 2 * (L * L) < cssLogicalDimZ C * d →
          0 < L_edges.card ∧
          cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * d * L_edges.card)) :=
  target_63

theorem target_65_aux :
    (bptPlanarCap 105 10 = (21 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) = (221 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 10) = (421 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 5) = (861 / 20 : ℝ)) ∧
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 10) = (29 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 5) = (57 : ℝ)) ∧
    (bptPlanarCap 288 18 = (8 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 10) = (512 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 5) = (1034 / 9 : ℝ)) ∧
    (bptPlanarCap 500 22 = (125 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) = (6175 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 10) = (12225 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 5) = (24325 / 121 : ℝ)) ∧
    (bptPlanarCap 784 28 = (1 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) = (79 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 10) = (157 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 5) = (313 : ℝ)) ∧
    (bptPlanarCap 1000 31 = (1000 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20) = (97100 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 10) = (193200 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 5) = (385400 / 961 : ℝ)) ∧
    (12 * 12 ^ 2 = 1728 ∧ 144 < 1728 ∧
      bptNonPlanarCap 144 12 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 144 12 6 ∧
      ((6 : ℕ) : ℝ) / ((144 : ℕ) : ℝ) = (1 / 24 : ℝ) ∧ (1 / 24 : ℝ) < (1 / 20 : ℝ)) ∧
    (12 * 18 ^ 2 = 3888 ∧ 288 < 3888 ∧
      bptNonPlanarCap 288 18 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 288 18 6 ∧
      ((6 : ℕ) : ℝ) / ((288 : ℕ) : ℝ) = (1 / 48 : ℝ) ∧ (1 / 48 : ℝ) < (1 / 20 : ℝ)) ∧
    (10 * bptPlanarCap 105 10 < bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) ∧
      10 * bptPlanarCap 144 12 < bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) ∧
      10 * bptPlanarCap 288 18 < bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) ∧
      10 * bptPlanarCap 500 22 < bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) ∧
      10 * bptPlanarCap 784 28 < bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) ∧
      10 * bptPlanarCap 1000 31 < bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20)) :=
  target_65

theorem target_62_dup :
    ∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      (∀ (d : ℕ) (A : Finset n),
        HasDistanceAtLeast C d → A.card < d →
        IsCorrectable C A ∧
        logicalSupportDimZ C A = 0 ∧
        logicalSupportDimX C A = 0 ∧
        (∀ v : n → ZMod 2, v ∈ binKer C.HZ → ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0) ∧
        (∀ u : n → ZMod 2, u ∈ binKer C.HX → ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0)) ∧
      (∀ (A B C_sep : Finset n),
        A ∪ B ∪ C_sep = Finset.univ →
        IsXCorrectable C A → IsZCorrectable C B →
        cssLogicalDimZ C ≤ C_sep.card) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (parts : ι → Finset n),
        (∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s)) →
        (∀ r : ι, IsCorrectable C (parts r)) →
        (∀ (i : mx) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HX i j ≠ 0) ∧ (∃ j ∈ parts s, C.HX i j ≠ 0))) →
        (∀ (i : mz) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HZ i j ≠ 0) ∧ (∃ j ∈ parts s, C.HZ i j ≠ 0))) →
        IsCorrectable C (Finset.univ.biUnion parts)) ∧
      (∀ (A B : Finset n),
        Disjoint A B →
        IsCorrectable C A → IsCorrectable C B →
        (∀ (i : mx), (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A ∪ B) →
        (∀ (i : mz), (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A ∪ B) →
        IsCorrectable C (A ∪ B)) := target_62_aux

theorem target_63_dup :
    ∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      (IsGridEmbedded C r ∅ →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) ∧
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
      (∀ (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card ∧
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤
          20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
            2 * ((L_edges.card : ℕ) : ℝ) ∧
        (20 * r ^ 2 * (L * L) < cssLogicalDimZ C * d →
          0 < L_edges.card ∧
          cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * d * L_edges.card)) := target_63_aux

theorem target_65_dup :
    (bptPlanarCap 105 10 = (21 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) = (221 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 10) = (421 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 5) = (861 / 20 : ℝ)) ∧
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 10) = (29 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 5) = (57 : ℝ)) ∧
    (bptPlanarCap 288 18 = (8 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 10) = (512 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 5) = (1034 / 9 : ℝ)) ∧
    (bptPlanarCap 500 22 = (125 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) = (6175 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 10) = (12225 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 5) = (24325 / 121 : ℝ)) ∧
    (bptPlanarCap 784 28 = (1 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) = (79 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 10) = (157 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 5) = (313 : ℝ)) ∧
    (bptPlanarCap 1000 31 = (1000 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20) = (97100 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 10) = (193200 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 5) = (385400 / 961 : ℝ)) ∧
    (12 * 12 ^ 2 = 1728 ∧ 144 < 1728 ∧
      bptNonPlanarCap 144 12 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 144 12 6 ∧
      ((6 : ℕ) : ℝ) / ((144 : ℕ) : ℝ) = (1 / 24 : ℝ) ∧ (1 / 24 : ℝ) < (1 / 20 : ℝ)) ∧
    (12 * 18 ^ 2 = 3888 ∧ 288 < 3888 ∧
      bptNonPlanarCap 288 18 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 288 18 6 ∧
      ((6 : ℕ) : ℝ) / ((288 : ℕ) : ℝ) = (1 / 48 : ℝ) ∧ (1 / 48 : ℝ) < (1 / 20 : ℝ)) ∧
    (10 * bptPlanarCap 105 10 < bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) ∧
      10 * bptPlanarCap 144 12 < bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) ∧
      10 * bptPlanarCap 288 18 < bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) ∧
      10 * bptPlanarCap 500 22 < bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) ∧
      10 * bptPlanarCap 784 28 < bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) ∧
      10 * bptPlanarCap 1000 31 < bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20)) := target_65_aux

theorem target_62_x106 :
    ∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      (∀ (d : ℕ) (A : Finset n),
        HasDistanceAtLeast C d → A.card < d →
        IsCorrectable C A ∧
        logicalSupportDimZ C A = 0 ∧
        logicalSupportDimX C A = 0 ∧
        (∀ v : n → ZMod 2, v ∈ binKer C.HZ → ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0) ∧
        (∀ u : n → ZMod 2, u ∈ binKer C.HX → ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0)) ∧
      (∀ (A B C_sep : Finset n),
        A ∪ B ∪ C_sep = Finset.univ →
        IsXCorrectable C A → IsZCorrectable C B →
        cssLogicalDimZ C ≤ C_sep.card) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (parts : ι → Finset n),
        (∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s)) →
        (∀ r : ι, IsCorrectable C (parts r)) →
        (∀ (i : mx) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HX i j ≠ 0) ∧ (∃ j ∈ parts s, C.HX i j ≠ 0))) →
        (∀ (i : mz) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HZ i j ≠ 0) ∧ (∃ j ∈ parts s, C.HZ i j ≠ 0))) →
        IsCorrectable C (Finset.univ.biUnion parts)) ∧
      (∀ (A B : Finset n),
        Disjoint A B →
        IsCorrectable C A → IsCorrectable C B →
        (∀ (i : mx), (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A ∪ B) →
        (∀ (i : mz), (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A ∪ B) →
        IsCorrectable C (A ∪ B)) :=
  target_62_aux

theorem target_63_x106 :
    ∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      (IsGridEmbedded C r ∅ →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) ∧
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
      (∀ (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card ∧
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤
          20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
            2 * ((L_edges.card : ℕ) : ℝ) ∧
        (20 * r ^ 2 * (L * L) < cssLogicalDimZ C * d →
          0 < L_edges.card ∧
          cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * d * L_edges.card)) :=
  target_63_aux

theorem target_62_main_dup : ∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      (∀ (d : ℕ) (A : Finset n),
        HasDistanceAtLeast C d → A.card < d →
        IsCorrectable C A ∧
        logicalSupportDimZ C A = 0 ∧
        logicalSupportDimX C A = 0 ∧
        (∀ v : n → ZMod 2, v ∈ binKer C.HZ → ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0) ∧
        (∀ u : n → ZMod 2, u ∈ binKer C.HX → ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0)) ∧
      (∀ (A B C_sep : Finset n),
        A ∪ B ∪ C_sep = Finset.univ →
        IsXCorrectable C A → IsZCorrectable C B →
        cssLogicalDimZ C ≤ C_sep.card) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (parts : ι → Finset n),
        (∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s)) →
        (∀ r : ι, IsCorrectable C (parts r)) →
        (∀ (i : mx) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HX i j ≠ 0) ∧ (∃ j ∈ parts s, C.HX i j ≠ 0))) →
        (∀ (i : mz) (r s : ι), r ≠ s →
          ¬ ((∃ j ∈ parts r, C.HZ i j ≠ 0) ∧ (∃ j ∈ parts s, C.HZ i j ≠ 0))) →
        IsCorrectable C (Finset.univ.biUnion parts)) ∧
      (∀ (A B : Finset n),
        Disjoint A B →
        IsCorrectable C A → IsCorrectable C B →
        (∀ (i : mx), (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A ∪ B) →
        (∀ (i : mz), (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A ∪ B) →
        IsCorrectable C (A ∪ B)) :=
  target_62_aux

theorem target_63_main_dup : ∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      (IsGridEmbedded C r ∅ →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) ∧
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
      (∀ (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card ∧
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤
          20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
            2 * ((L_edges.card : ℕ) : ℝ) ∧
        (20 * r ^ 2 * (L * L) < cssLogicalDimZ C * d →
          0 < L_edges.card ∧
          cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * d * L_edges.card)) :=
  target_63_aux

theorem target_65_main_dup :
    (bptPlanarCap 105 10 = (21 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) = (221 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 10) = (421 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 5) = (861 / 20 : ℝ)) ∧
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 10) = (29 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 5) = (57 : ℝ)) ∧
    (bptPlanarCap 288 18 = (8 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 10) = (512 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 5) = (1034 / 9 : ℝ)) ∧
    (bptPlanarCap 500 22 = (125 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) = (6175 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 10) = (12225 / 121 : ℝ) ∧
      bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 5) = (24325 / 121 : ℝ)) ∧
    (bptPlanarCap 784 28 = (1 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) = (79 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 10) = (157 : ℝ) ∧
      bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 5) = (313 : ℝ)) ∧
    (bptPlanarCap 1000 31 = (1000 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20) = (97100 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 10) = (193200 / 961 : ℝ) ∧
      bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 5) = (385400 / 961 : ℝ)) ∧
    (12 * 12 ^ 2 = 1728 ∧ 144 < 1728 ∧
      bptNonPlanarCap 144 12 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 144 12 6 ∧
      ((6 : ℕ) : ℝ) / ((144 : ℕ) : ℝ) = (1 / 24 : ℝ) ∧ (1 / 24 : ℝ) < (1 / 20 : ℝ)) ∧
    (12 * 18 ^ 2 = 3888 ∧ 288 < 3888 ∧
      bptNonPlanarCap 288 18 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 288 18 6 ∧
      ((6 : ℕ) : ℝ) / ((288 : ℕ) : ℝ) = (1 / 48 : ℝ) ∧ (1 / 48 : ℝ) < (1 / 20 : ℝ)) ∧
    (10 * bptPlanarCap 105 10 < bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) ∧
      10 * bptPlanarCap 144 12 < bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) ∧
      10 * bptPlanarCap 288 18 < bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) ∧
      10 * bptPlanarCap 500 22 < bptNonPlanarCap 500 22 (bptCouplerBudget 500 1 20) ∧
      10 * bptPlanarCap 784 28 < bptNonPlanarCap 784 28 (bptCouplerBudget 784 1 20) ∧
      10 * bptPlanarCap 1000 31 < bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20)) :=
  target_65_aux

theorem target_75 :
    ∀ {L r d : ℕ} {mx mz : Type}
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
          cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2)) := by
  intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist hemb
  rcases c78_target75_uncond C L_edges hL hr hd hdist hemb with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, fun hk => ?_, h3, h4⟩
  have h2k : d ≤ 4 * r * L + 2 * L_edges.card := h2 hk
  exact ⟨h2k, fun hlt => ⟨by omega, by omega⟩⟩

def c122_propOf {P : Prop} (_ : P) : Prop := P

lemma c122_simplex_bpt_bound (r k card : ℕ) (hr : 2 ≤ r)
    (hk : k = r ^ 2) (hcard : card = (2 ^ r - 1) ^ 2 + r ^ 2) :
    r ^ 2 * card ≤ 8 * k * (2 ^ (r - 1)) ^ 2 := by
  subst hk hcard
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ m =>
      simp only [pow_succ, Nat.add_sub_cancel]
      ring
  have hrle : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : (2 ^ r - 1) ^ 2 ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  have h2 : r ^ 2 ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left hrle 2
  have hsum : (2 ^ r - 1) ^ 2 + r ^ 2 ≤ 8 * (2 ^ (r - 1)) ^ 2 := by nlinarith
  have hmul := Nat.mul_le_mul_left (r ^ 2) hsum
  linarith

lemma c122_probe_css {n mx mz : Type} [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz] (C : CSSCode n mx mz) : cssLogicalDimZ C = cssLogicalDimZ C := rfl

theorem c122_target_75_verified :
    ∀ {L r d : ℕ} {mx mz : Type}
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
          cssLogicalDimZ C * d ≤ 32 * L_edges.card ^ 2)) := by
  intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist hemb
  rcases c78_target75_uncond C L_edges hL hr hd hdist hemb with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, fun hk => ?_, h3, h4⟩
  have h2k := h2 hk
  exact ⟨h2k, fun hlt => by omega⟩

lemma c122_t76_part12 :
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
          IsLDPC C (max (wA + wB) (qA + qB)) (max (max qA qB) (max wA wB))) := by
  constructor
  · intro ℓ _ S T
    have hcomm := c68_circPoly_comm ℓ S T
    have ⟨hSw, hSq⟩ := c68_circPoly_weights ℓ S
    have ⟨hTw, hTq⟩ := c68_circPoly_weights ℓ T
    refine ⟨hcomm, hSw, hSq, ?_⟩
    obtain ⟨orth, hldpc⟩ := c49_bb_css_ldpc (circPoly ℓ S) (circPoly ℓ T) S.card S.card T.card T.card hcomm hSw hSq hTw hTq
    refine ⟨orth, ?_⟩
    simpa only [max_self] using hldpc
  · intro m ℓ _ A B wA wB qA qB hcomm hwA hwB hqA hqB
    have ⟨hAw, hAq⟩ := c72_qcBlock_weights m ℓ A wA qA hwA hqA
    have ⟨hBw, hBq⟩ := c72_qcBlock_weights m ℓ B wB qB hwB hqB
    exact c49_bb_css_ldpc (qcBlock m ℓ A) (qcBlock m ℓ B) wA qA wB qB hcomm hAw hAq hBw hBq

lemma c123_t76_part3 :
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
  constructor
  · intro L r w q mx mz _ _ _ _ C _hL _hr hldpc
    exact c71_ldpc_grid_upper C hldpc
  · intro L r d w q mx mz _ _ _ _ C α hL hr hd _hα hldpc hdist hrate hsup
    constructor
    · intro L_edges hemb
      have hk8 : cssLogicalDimZ C ≤ 8 * L_edges.card :=
        ((target_75 C L_edges hL hr hd hdist hemb).2.2.2 hsup).1
      have hk8R : ((cssLogicalDimZ C : ℕ) : ℝ) ≤ 8 * ((L_edges.card : ℕ) : ℝ) := by
        exact_mod_cast hk8
      linarith
    · obtain ⟨L_edges, hemb, hcard⟩ := c71_ldpc_grid_upper (r := r) C hldpc
      refine ⟨L_edges, hemb, ?_⟩
      have hcardR : ((L_edges.card : ℕ) : ℝ) ≤ ((2 * w * q * (L * L) : ℕ) : ℝ) := by
        exact_mod_cast hcard
      push_cast at hcardR ⊢
      exact hcardR

def c123_typeOf {P : Prop} (_ : P) : Prop := P

lemma c127_hammingWeight_binHoriz {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m n₁ (ZMod 2)) (B : Matrix m n₂ (ZMod 2)) (i : m) :
    hammingWeight (fun j => binHoriz A B i j) ≤
      hammingWeight (fun j => A i j) + hammingWeight (fun j => B i j) := by
  unfold hammingWeight
  have hsub :
      Finset.univ.filter (fun j : n₁ ⊕ n₂ => binHoriz A B i j ≠ 0) ⊆
      (Finset.univ.filter (fun j₁ : n₁ => A i j₁ ≠ 0)).image Sum.inl ∪
      (Finset.univ.filter (fun j₂ : n₂ => B i j₂ ≠ 0)).image Sum.inr := by
    intro j hj
    have hj' : binHoriz A B i j ≠ 0 := (Finset.mem_filter.mp hj).2
    cases j with
    | inl j₁ =>
      have hA : A i j₁ ≠ 0 := by simpa [binHoriz, Matrix.of_apply] using hj'
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, rfl⟩)
    | inr j₂ =>
      have hB : B i j₂ ≠ 0 := by simpa [binHoriz, Matrix.of_apply] using hj'
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, rfl⟩)
  calc
    (Finset.univ.filter (fun j : n₁ ⊕ n₂ => binHoriz A B i j ≠ 0)).card
        ≤ ((Finset.univ.filter (fun j₁ : n₁ => A i j₁ ≠ 0)).image Sum.inl ∪
            (Finset.univ.filter (fun j₂ : n₂ => B i j₂ ≠ 0)).image Sum.inr).card :=
          Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter (fun j₁ : n₁ => A i j₁ ≠ 0)).image Sum.inl).card +
          ((Finset.univ.filter (fun j₂ : n₂ => B i j₂ ≠ 0)).image Sum.inr).card :=
          Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter (fun j₁ : n₁ => A i j₁ ≠ 0)).card +
          (Finset.univ.filter (fun j₂ : n₂ => B i j₂ ≠ 0)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le

lemma c127_hgpHX_rowWeight {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    maxRowWeight (hgpHX H₁ H₂) ≤ maxRowWeight H₂ + maxColWeight H₁ := by
  unfold maxRowWeight
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i₁, i₂⟩
  have h1 := c127_hammingWeight_binHoriz
    (binKron (1 : Matrix n₁ n₁ (ZMod 2)) H₂)
    (binKron H₁.transpose (1 : Matrix m₂ m₂ (ZMod 2))) (i₁, i₂)
  have hL : hammingWeight (fun j => binKron (1 : Matrix n₁ n₁ (ZMod 2)) H₂ (i₁, i₂) j) ≤
      hammingWeight (fun j₂ => H₂ i₂ j₂) := by
    unfold hammingWeight
    have hsub :
        Finset.univ.filter (fun j : n₁ × n₂ => binKron (1 : Matrix n₁ n₁ (ZMod 2)) H₂ (i₁, i₂) j ≠ 0) ⊆
        (Finset.univ.filter (fun j₂ : n₂ => H₂ i₂ j₂ ≠ 0)).image (fun j₂ => (i₁, j₂)) := by
      intro ⟨j₁, j₂⟩ hj
      have hj := (Finset.mem_filter.mp hj).2
      simp only [binKron, Matrix.of_apply, Matrix.one_apply] at hj
      have heq : i₁ = j₁ := if h : i₁ = j₁ then h else by simp [h] at hj
      subst heq
      exact Finset.mem_image.mpr
        ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hR : hammingWeight (fun j => binKron H₁.transpose (1 : Matrix m₂ m₂ (ZMod 2)) (i₁, i₂) j) ≤
      hammingWeight (fun j₁ => H₁ j₁ i₁) := by
    unfold hammingWeight
    have hsub :
        Finset.univ.filter (fun j : m₁ × m₂ => binKron H₁.transpose (1 : Matrix m₂ m₂ (ZMod 2)) (i₁, i₂) j ≠ 0) ⊆
        (Finset.univ.filter (fun j₁ : m₁ => H₁ j₁ i₁ ≠ 0)).image (fun j₁ => (j₁, i₂)) := by
      intro ⟨j₁, j₂⟩ hj
      have hj := (Finset.mem_filter.mp hj).2
      simp only [binKron, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply] at hj
      have heq : i₂ = j₂ := if h : i₂ = j₂ then h else by simp [h] at hj
      subst heq
      exact Finset.mem_image.mpr
        ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : hammingWeight (fun j₂ => H₂ i₂ j₂) ≤
      Finset.univ.sup (fun r : m₂ => hammingWeight (fun j => H₂ r j)) :=
    Finset.le_sup (f := fun r : m₂ => hammingWeight (fun j => H₂ r j)) (Finset.mem_univ i₂)
  have h3 : hammingWeight (fun j₁ => H₁ j₁ i₁) ≤ maxColWeight H₁ :=
    Finset.le_sup (f := fun c : n₁ => hammingWeight (fun r => H₁ r c)) (Finset.mem_univ i₁)
  exact h1.trans (Nat.add_le_add (hL.trans h2) (hR.trans h3))

lemma c127_hgpHZ_rowWeight {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    maxRowWeight (hgpHZ H₁ H₂) ≤ maxRowWeight H₁ + maxColWeight H₂ := by
  unfold maxRowWeight
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i₁, i₂⟩
  have h1 := c127_hammingWeight_binHoriz
    (binKron H₁ (1 : Matrix n₂ n₂ (ZMod 2)))
    (binKron (1 : Matrix m₁ m₁ (ZMod 2)) H₂.transpose) (i₁, i₂)
  have hL : hammingWeight (fun j => binKron H₁ (1 : Matrix n₂ n₂ (ZMod 2)) (i₁, i₂) j) ≤
      hammingWeight (fun j₁ => H₁ i₁ j₁) := by
    unfold hammingWeight
    have hsub :
        Finset.univ.filter (fun j : n₁ × n₂ => binKron H₁ (1 : Matrix n₂ n₂ (ZMod 2)) (i₁, i₂) j ≠ 0) ⊆
        (Finset.univ.filter (fun j₁ : n₁ => H₁ i₁ j₁ ≠ 0)).image (fun j₁ => (j₁, i₂)) := by
      intro ⟨j₁, j₂⟩ hj
      have hj := (Finset.mem_filter.mp hj).2
      simp only [binKron, Matrix.of_apply, Matrix.one_apply] at hj
      have heq : i₂ = j₂ := if h : i₂ = j₂ then h else by simp [h] at hj
      subst heq
      exact Finset.mem_image.mpr
        ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hR : hammingWeight (fun j => binKron (1 : Matrix m₁ m₁ (ZMod 2)) H₂.transpose (i₁, i₂) j) ≤
      hammingWeight (fun j₂ => H₂ j₂ i₂) := by
    unfold hammingWeight
    have hsub :
        Finset.univ.filter (fun j : m₁ × m₂ => binKron (1 : Matrix m₁ m₁ (ZMod 2)) H₂.transpose (i₁, i₂) j ≠ 0) ⊆
        (Finset.univ.filter (fun j₂ : m₂ => H₂ j₂ i₂ ≠ 0)).image (fun j₂ => (i₁, j₂)) := by
      intro ⟨j₁, j₂⟩ hj
      have hj := (Finset.mem_filter.mp hj).2
      simp only [binKron, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply] at hj
      have heq : i₁ = j₁ := if h : i₁ = j₁ then h else by simp [h] at hj
      subst heq
      exact Finset.mem_image.mpr
        ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : hammingWeight (fun j₁ => H₁ i₁ j₁) ≤
      Finset.univ.sup (fun r : m₁ => hammingWeight (fun j => H₁ r j)) :=
    Finset.le_sup (f := fun r : m₁ => hammingWeight (fun j => H₁ r j)) (Finset.mem_univ i₁)
  have h3 : hammingWeight (fun j₂ => H₂ j₂ i₂) ≤ maxColWeight H₂ :=
    Finset.le_sup (f := fun c : n₂ => hammingWeight (fun r => H₂ r c)) (Finset.mem_univ i₂)
  exact h1.trans (Nat.add_le_add (hL.trans h2) (hR.trans h3))

lemma c127_hgpHX_colWeight {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    maxColWeight (hgpHX H₁ H₂) ≤ max (maxColWeight H₂) (maxRowWeight H₁) := by
  unfold maxColWeight
  refine Finset.sup_le fun j _ => ?_
  cases j with
  | inl p =>
    rcases p with ⟨j₁, j₂⟩
    have hL : hammingWeight (fun i : n₁ × m₂ => hgpHX H₁ H₂ i (Sum.inl (j₁, j₂))) ≤
        hammingWeight (fun i₂ => H₂ i₂ j₂) := by
      unfold hammingWeight
      have hsub :
          Finset.univ.filter (fun i : n₁ × m₂ => hgpHX H₁ H₂ i (Sum.inl (j₁, j₂)) ≠ 0) ⊆
          (Finset.univ.filter (fun i₂ : m₂ => H₂ i₂ j₂ ≠ 0)).image (fun i₂ => (j₁, i₂)) := by
        intro ⟨i₁, i₂⟩ hi
        have hi := (Finset.mem_filter.mp hi).2
        simp only [hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply] at hi
        have heq : i₁ = j₁ := if h : i₁ = j₁ then h else by simp [h] at hi
        subst heq
        exact Finset.mem_image.mpr
          ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : hammingWeight (fun i₂ => H₂ i₂ j₂) ≤
        Finset.univ.sup (fun c : n₂ => hammingWeight (fun r => H₂ r c)) :=
      Finset.le_sup (f := fun c : n₂ => hammingWeight (fun r => H₂ r c)) (Finset.mem_univ j₂)
    exact (hL.trans h2).trans (le_max_left _ _)
  | inr p =>
    rcases p with ⟨j₁, j₂⟩
    have hR : hammingWeight (fun i : n₁ × m₂ => hgpHX H₁ H₂ i (Sum.inr (j₁, j₂))) ≤
        hammingWeight (fun i₁ => H₁ j₁ i₁) := by
      unfold hammingWeight
      have hsub :
          Finset.univ.filter (fun i : n₁ × m₂ => hgpHX H₁ H₂ i (Sum.inr (j₁, j₂)) ≠ 0) ⊆
          (Finset.univ.filter (fun i₁ : n₁ => H₁ j₁ i₁ ≠ 0)).image (fun i₁ => (i₁, j₂)) := by
        intro ⟨i₁, i₂⟩ hi
        have hi := (Finset.mem_filter.mp hi).2
        simp only [hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr, Matrix.transpose_apply,
          Matrix.one_apply] at hi
        have heq : i₂ = j₂ := if h : i₂ = j₂ then h else by simp [h] at hi
        subst heq
        exact Finset.mem_image.mpr
          ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : hammingWeight (fun i₁ => H₁ j₁ i₁) ≤ maxRowWeight H₁ :=
      Finset.le_sup (f := fun r : m₁ => hammingWeight (fun c => H₁ r c)) (Finset.mem_univ j₁)
    exact (hR.trans h2).trans (le_max_right _ _)

lemma c127_hgpHZ_colWeight {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    maxColWeight (hgpHZ H₁ H₂) ≤ max (maxColWeight H₁) (maxRowWeight H₂) := by
  unfold maxColWeight
  refine Finset.sup_le fun j _ => ?_
  cases j with
  | inl p =>
    rcases p with ⟨j₁, j₂⟩
    have hL : hammingWeight (fun i : m₁ × n₂ => hgpHZ H₁ H₂ i (Sum.inl (j₁, j₂))) ≤
        hammingWeight (fun i₁ => H₁ i₁ j₁) := by
      unfold hammingWeight
      have hsub :
          Finset.univ.filter (fun i : m₁ × n₂ => hgpHZ H₁ H₂ i (Sum.inl (j₁, j₂)) ≠ 0) ⊆
          (Finset.univ.filter (fun i₁ : m₁ => H₁ i₁ j₁ ≠ 0)).image (fun i₁ => (i₁, j₂)) := by
        intro ⟨i₁, i₂⟩ hi
        have hi := (Finset.mem_filter.mp hi).2
        simp only [hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply] at hi
        have heq : i₂ = j₂ := if h : i₂ = j₂ then h else by simp [h] at hi
        subst heq
        exact Finset.mem_image.mpr
          ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : hammingWeight (fun i₁ => H₁ i₁ j₁) ≤
        Finset.univ.sup (fun c : n₁ => hammingWeight (fun r => H₁ r c)) :=
      Finset.le_sup (f := fun c : n₁ => hammingWeight (fun r => H₁ r c)) (Finset.mem_univ j₁)
    exact (hL.trans h2).trans (le_max_left _ _)
  | inr p =>
    rcases p with ⟨j₁, j₂⟩
    have hR : hammingWeight (fun i : m₁ × n₂ => hgpHZ H₁ H₂ i (Sum.inr (j₁, j₂))) ≤
        hammingWeight (fun i₂ => H₂ j₂ i₂) := by
      unfold hammingWeight
      have hsub :
          Finset.univ.filter (fun i : m₁ × n₂ => hgpHZ H₁ H₂ i (Sum.inr (j₁, j₂)) ≠ 0) ⊆
          (Finset.univ.filter (fun i₂ : n₂ => H₂ j₂ i₂ ≠ 0)).image (fun i₂ => (j₁, i₂)) := by
        intro ⟨i₁, i₂⟩ hi
        have hi := (Finset.mem_filter.mp hi).2
        simp only [hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr, Matrix.transpose_apply,
          Matrix.one_apply] at hi
        have heq : i₁ = j₁ := if h : i₁ = j₁ then h else by simp [h] at hi
        subst heq
        exact Finset.mem_image.mpr
          ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : hammingWeight (fun i₂ => H₂ j₂ i₂) ≤ maxRowWeight H₂ :=
      Finset.le_sup (f := fun r : m₂ => hammingWeight (fun c => H₂ r c)) (Finset.mem_univ j₂)
    exact (hR.trans h2).trans (le_max_right _ _)

lemma c127_t76_part1c :
    ∀ (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₁] [NeZero ℓ₂] (S₁ : Finset (ZMod ℓ₁)) (S₂ : Finset (ZMod ℓ₂)),
      ∃ (orth : hgpHX (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂) *
          (hgpHZ (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂)).transpose = 0),
        let C : CSSCode ((ZMod ℓ₁ × ZMod ℓ₂) ⊕ (ZMod ℓ₁ × ZMod ℓ₂))
            (ZMod ℓ₁ × ZMod ℓ₂) (ZMod ℓ₁ × ZMod ℓ₂) :=
          ⟨hgpHX (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂),
           hgpHZ (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂), orth⟩
        IsLDPC C (S₁.card + S₂.card) (max S₁.card S₂.card) := by
  intro ℓ₁ ℓ₂ _ _ S₁ S₂
  refine ⟨qte8_hgp_orth (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂), ?_⟩
  have h1 := c68_circPoly_weights ℓ₁ S₁
  have h2 := c68_circPoly_weights ℓ₂ S₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (c127_hgpHX_rowWeight _ _).trans (by omega)
  · exact (c127_hgpHZ_rowWeight _ _).trans (by omega)
  · exact (c127_hgpHX_colWeight _ _).trans (by omega)
  · exact (c127_hgpHZ_colWeight _ _).trans (by omega)

lemma c127_hgp_isLDPC {m₁ n₁ m₂ n₂ : Type}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (w q : ℕ)
    (hw₁ : maxRowWeight H₁ ≤ w) (hq₁ : maxColWeight H₁ ≤ q)
    (hw₂ : maxRowWeight H₂ ≤ w) (hq₂ : maxColWeight H₂ ≤ q)
    (orth : hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0) :
    let C : CSSCode ((n₁ × n₂) ⊕ (m₁ × m₂)) (n₁ × m₂) (m₁ × n₂) :=
      ⟨hgpHX H₁ H₂, hgpHZ H₁ H₂, orth⟩
    IsLDPC C (w + q) (max w q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (c127_hgpHX_rowWeight H₁ H₂).trans (by omega)
  · exact (c127_hgpHZ_rowWeight H₁ H₂).trans (by omega)
  · exact (c127_hgpHX_colWeight H₁ H₂).trans (by omega)
  · exact (c127_hgpHZ_colWeight H₁ H₂).trans (by omega)

lemma c127_hgp_superplanar_ldpc {m₁ n₁ m₂ n₂ : Type}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (w q d : ℕ)
    (hw₁ : maxRowWeight H₁ ≤ w) (hq₁ : maxColWeight H₁ ≤ q)
    (hw₂ : maxRowWeight H₂ ≤ w) (hq₂ : maxColWeight H₂ ≤ q)
    (hker₁ : binKer H₁.transpose = ⊥) (hker₂ : binKer H₂.transpose = ⊥)
    (hd₁ : HasClassicalDist H₁ d) (hd₂ : HasClassicalDist H₂ d) :
    ∃ (orth : hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0),
      let C : CSSCode ((n₁ × n₂) ⊕ (m₁ × m₂)) (n₁ × m₂) (m₁ × n₂) :=
        ⟨hgpHX H₁ H₂, hgpHZ H₁ H₂, orth⟩
      IsLDPC C (w + q) (max w q) ∧
      HasDistanceAtLeast C d ∧
      cssLogicalDimZ C = classicalDim H₁ * classicalDim H₂ ∧
      ∀ (α β : ℝ) (r_loc : ℕ),
        0 ≤ α → 0 ≤ β →
        Fintype.card m₁ ≤ Fintype.card n₁ →
        Fintype.card m₂ ≤ Fintype.card n₂ →
        Fintype.card n₁ = Fintype.card n₂ →
        α * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((classicalDim H₁ : ℕ) : ℝ) →
        α * ((Fintype.card n₂ : ℕ) : ℝ) ≤ ((classicalDim H₂ : ℕ) : ℝ) →
        β * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
        0 < Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) →
        1280 * ((r_loc : ℕ) : ℝ) ^ 4 <
          α ^ 2 * β ^ 2 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) →
        320 * ((r_loc : ℕ) : ℝ) ^ 4 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) <
          ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 := by
  obtain ⟨orth, hdist, hdim, hrate⟩ :=
    c16_target_64_bridge.1 H₁ H₂ d hker₁ hker₂ hd₁ hd₂
  refine ⟨orth, c127_hgp_isLDPC H₁ H₂ w q hw₁ hq₁ hw₂ hq₂ orth, hdist, hdim, ?_⟩
  intro α β r_loc hα hβ hm₁ hm₂ hn₁₂ hk₁ hk₂ hdβ hn_pos hviol
  have hkd := (hrate α β hα hβ hm₁ hm₂ hn₁₂ hk₁ hk₂ hdβ).2
  have hnR : (0 : ℝ) < ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hn_pos
  have hmul :
      1280 * ((r_loc : ℕ) : ℝ) ^ 4 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) <
      (α ^ 2 * β ^ 2 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ)) *
        ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_right hviol hnR
  have hquad :
      320 * ((r_loc : ℕ) : ℝ) ^ 4 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) <
      α ^ 2 * β ^ 2 / 4 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) ^ 2 := by
    linarith [show (α ^ 2 * β ^ 2 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ)) *
        ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) =
        4 * (α ^ 2 * β ^ 2 / 4 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) ^ 2) by ring]
  exact lt_of_lt_of_le hquad hkd

lemma c127_coupler_ceiling_tightness :
    (∀ {L r w q : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz), IsLDPC C w q →
      ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
        IsGridEmbedded C r L_edges ∧ L_edges.card ≤ 2 * w * q * (L * L)) ∧
    (∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz)
      (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
      (α : ℝ),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d → IsGridEmbedded C r L_edges →
      2 * (320 * r ^ 4 * (L * L)) ≤ cssLogicalDimZ C * d ^ 2 →
      α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
      cssLogicalDimZ C ≤ 8 * L_edges.card ∧
      (α / 8) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ)) := by
  have h76 := @c78_target76_uncond 1 0 ⟨Nat.one_ne_zero⟩ ∅ ∅ (fun i => Fin.elim0 i) 0 0
    (fun i => Fin.elim0 i) (fun j => Fin.elim0 j)
  refine ⟨h76.2.2.2.2.2.1, ?_⟩
  intro L r d mx mz _ _ _ _ C L_edges α hL hr hd hdist hemb hsup hrate
  have hk8 : cssLogicalDimZ C ≤ 8 * L_edges.card :=
    ((target_75 C L_edges hL hr hd hdist hemb).2.2.2 hsup).1
  refine ⟨hk8, ?_⟩
  have hk8R : ((cssLogicalDimZ C : ℕ) : ℝ) ≤ 8 * ((L_edges.card : ℕ) : ℝ) := by
    exact_mod_cast hk8
  linarith

lemma c127_t76_part1a :
    (∀ (ℓ : ℕ) [NeZero ℓ] (S T : Finset (ZMod ℓ)),
        circPoly ℓ S * circPoly ℓ T = circPoly ℓ T * circPoly ℓ S ∧
        maxRowWeight (circPoly ℓ S) ≤ S.card ∧
        maxColWeight (circPoly ℓ S) ≤ S.card ∧
        ∃ (orth : bbHX (circPoly ℓ S) (circPoly ℓ T) *
            (bbHZ (circPoly ℓ S) (circPoly ℓ T)).transpose = 0),
          let C : CSSCode (ZMod ℓ ⊕ ZMod ℓ) (ZMod ℓ) (ZMod ℓ) :=
            ⟨bbHX (circPoly ℓ S) (circPoly ℓ T), bbHZ (circPoly ℓ S) (circPoly ℓ T), orth⟩
          IsLDPC C (S.card + T.card) (max S.card T.card)) :=
  c122_t76_part12.1

lemma c127_t76_part1b :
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
          IsLDPC C (max (wA + wB) (qA + qB)) (max (max qA qB) (max wA wB))) :=
  c122_t76_part12.2

lemma c127_t76_part3_upper :
    (∀ {L r w q : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz),
        1 ≤ L → 1 ≤ r → IsLDPC C w q →
        ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
          IsGridEmbedded C r L_edges ∧ L_edges.card ≤ 2 * w * q * (L * L)) :=
  c123_t76_part3.1

lemma c127_t76_part3_tight :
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
  c123_t76_part3.2

lemma c129_t76_part2_adapter :
    ∀ {m₁ n₁ m₂ n₂ : Type}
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
        (∀ (r_loc : ℕ) (α β : ℝ),
          1 ≤ r_loc → 0 < α → 0 < β →
          Fintype.card m₁ ≤ Fintype.card n₁ →
          Fintype.card m₂ ≤ Fintype.card n₂ →
          Fintype.card n₁ = Fintype.card n₂ →
          α * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((classicalDim H₁ : ℕ) : ℝ) →
          α * ((Fintype.card n₂ : ℕ) : ℝ) ≤ ((classicalDim H₂ : ℕ) : ℝ) →
          β * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
          let n_phys := Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂))
          1280 * ((r_loc : ℕ) : ℝ) ^ 4 < α ^ 2 * β ^ 2 * ((n_phys : ℕ) : ℝ) →
          320 * ((r_loc : ℕ) : ℝ) ^ 4 * ((n_phys : ℕ) : ℝ) <
            ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2) := by
  intro m₁ n₁ m₂ n₂ _ _ _ _ _ _ _ _ H₁ H₂ d w q hker₁ hker₂ hd₁ hd₂ hw₁ hq₁ hw₂ hq₂
  obtain ⟨orth, hldpc, hdist, hdim, hsup⟩ :=
    c127_hgp_superplanar_ldpc H₁ H₂ w q d hw₁ hq₁ hw₂ hq₂ hker₁ hker₂ hd₁ hd₂
  refine ⟨orth, hldpc, hdist, hdim, ?_⟩
  intro r_loc α β _hr_loc hα hβ hm₁ hm₂ hn hα₁ hα₂ hβd
  change 1280 * ((r_loc : ℕ) : ℝ) ^ 4 <
      α ^ 2 * β ^ 2 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) →
    320 * ((r_loc : ℕ) : ℝ) ^ 4 * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) <
      ((cssLogicalDimZ (⟨hgpHX H₁ H₂, hgpHZ H₁ H₂, orth⟩ :
          CSSCode ((n₁ × n₂) ⊕ (m₁ × m₂)) (n₁ × m₂) (m₁ × n₂)) : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2
  intro hineq
  have hn_pos : 0 < Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) := by
    by_contra h0
    have hzero : Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) = 0 := by omega
    have hnonneg : (0 : ℝ) ≤ 1280 * ((r_loc : ℕ) : ℝ) ^ 4 := by positivity
    rw [hzero] at hineq
    simp only [Nat.cast_zero, mul_zero] at hineq
    linarith
  exact hsup α β r_loc (le_of_lt hα) (le_of_lt hβ) hm₁ hm₂ hn hα₁ hα₂ hβd hn_pos hineq

lemma c129_t77_part1 :
    ∀ {L r d : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz)
      (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
      1 ≤ L → 1 ≤ r → 1 ≤ d →
      HasDistanceAtLeast C d →
      IsGridEmbedded C r L_edges →
      cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 ∧
      (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card) := by
  intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist hemb
  have h := target_75 C L_edges hL hr hd hdist hemb
  exact ⟨h.1, fun hk => (h.2.1 hk).1⟩

lemma c129_t77_part2a :
    ∀ (ℓ : ℕ) [NeZero ℓ] (S T : Finset (ZMod ℓ)),
      ∃ (orth : bbHX (circPoly ℓ S) (circPoly ℓ T) *
          (bbHZ (circPoly ℓ S) (circPoly ℓ T)).transpose = 0),
        let C : CSSCode (ZMod ℓ ⊕ ZMod ℓ) (ZMod ℓ) (ZMod ℓ) :=
          ⟨bbHX (circPoly ℓ S) (circPoly ℓ T), bbHZ (circPoly ℓ S) (circPoly ℓ T), orth⟩
        IsLDPC C (S.card + T.card) (max S.card T.card) := by
  intro ℓ _ S T
  exact (c127_t76_part1a ℓ S T).2.2.2

lemma c129_t77_part4_bpt :
    bptPlanarCap 144 12 = (1 : ℝ) ∧
    bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) :=
  ⟨target_65.2.1.1, target_65.2.1.2.1⟩

-- =============================================================================
-- Part VII: Verbatim Stage VIII Open-Frontier Target Closures
-- =============================================================================

theorem target_64 :
    (∀ {m₁ n₁ m₂ n₂ : Type}
        [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
        [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
        (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) (d : ℕ),
        binKer H₁.transpose = ⊥ → binKer H₂.transpose = ⊥ →
        HasClassicalDist H₁ d → HasClassicalDist H₂ d →
        ∃ (orth : hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0),
          let C : CSSCode ((n₁ × n₂) ⊕ (m₁ × m₂)) (n₁ × m₂) (m₁ × n₂) :=
            ⟨hgpHX H₁ H₂, hgpHZ H₁ H₂, orth⟩
          HasDistanceAtLeast C d ∧
          cssLogicalDimZ C = classicalDim H₁ * classicalDim H₂ ∧
          (∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
            Fintype.card m₁ ≤ Fintype.card n₁ →
            Fintype.card m₂ ≤ Fintype.card n₂ →
            Fintype.card n₁ = Fintype.card n₂ →
            α * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((classicalDim H₁ : ℕ) : ℝ) →
            α * ((Fintype.card n₂ : ℕ) : ℝ) ≤ ((classicalDim H₂ : ℕ) : ℝ) →
            β * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
            let n_phys := Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂))
            (α ^ 2 / 2) * ((n_phys : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) ∧
            (α ^ 2 * β ^ 2 / 4) * ((n_phys : ℕ) : ℝ) ^ 2 ≤
              ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2)) ∧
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
    (∀ {L r_loc d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
        (c₀ c₁ : ℝ),
        1 ≤ L → 1 ≤ r_loc → 1 ≤ d → 0 < c₀ → 0 < c₁ →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r_loc L_edges →
        c₀ * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
        c₁ * ((L : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
        40 * ((r_loc : ℕ) : ℝ) ^ 2 ≤ c₀ * c₁ * ((L : ℕ) : ℝ) →
        (1 / 4 : ℝ) * ((cssLogicalDimZ C : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) ∧
        (c₀ / 4 : ℝ) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ)) := c16_target_64_bridge

theorem target_66 :
    -- (1) BPT Partition-Separator Capacity Bound (from target_62)
    (∀ {n mx mz : Type}
        [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode n mx mz) (A B C_sep : Finset n),
        A ∪ B ∪ C_sep = Finset.univ →
        IsXCorrectable C A → IsZCorrectable C B →
        cssLogicalDimZ C ≤ C_sep.card) ∧
    -- (2) Generalized Non-Planar Crofton–BPT & 2D Planar BPT Limit (from target_63)
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        (IsGridEmbedded C r ∅ → cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
        (IsGridEmbedded C r L_edges →
          cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card)) ∧
    -- (3) Unconditional Explicit Infinite Super-Planar HGP Family (from target_64)
    (∀ (r : ℕ), 2 ≤ r →
        ∃ (orth : hgpHX (simplexH r) (simplexH r) * (hgpHZ (simplexH r) (simplexH r)).transpose = 0),
          let C_r : CSSCode (SimplexHGPQubits r)
              ((Fin r ⊕ SimplexExtraIdx r) × SimplexExtraIdx r)
              (SimplexExtraIdx r × (Fin r ⊕ SimplexExtraIdx r)) :=
            ⟨hgpHX (simplexH r) (simplexH r), hgpHZ (simplexH r) (simplexH r), orth⟩
          cssLogicalDimZ C_r = r ^ 2 ∧
          HasDistanceAtLeast C_r (2 ^ (r - 1)) ∧
          r ^ 2 * Fintype.card (SimplexHGPQubits r) ≤ 8 * cssLogicalDimZ C_r * (2 ^ (r - 1)) ^ 2) ∧
    -- (4) Certified IBM Gross [[144,12,12]] & [[288,12,18]] 5%-Coupler Feasibility (from target_65)
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 144 12 6 ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      bptPlanarCap 288 18 = (8 / 9 : ℝ) ∧
      bptNonPlanarCap 288 18 5 < (12 : ℝ) ∧ (12 : ℝ) ≤ bptNonPlanarCap 288 18 6 ∧
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ)) := c15_target_66_bridge

theorem target_71 :
    -- (1) Interaction-Graph Edge-Cut Bound & Edge-Expansion Lower Bound
    (∀ {V mx mz : Type} [Fintype V] [DecidableEq V]
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode V mx mz) (E : Finset (V × V)) (A₀ B₀ : Finset V),
        SupportsCSSChecks C E →
        A₀ ∪ B₀ = Finset.univ → Disjoint A₀ B₀ →
        let S_cut := (edgeCut E A₀).image Prod.fst ∩ A₀ ∪ (edgeCut E A₀).image Prod.snd ∩ A₀
        S_cut.card ≤ (edgeCut E A₀).card ∧
        (IsXCorrectable C (A₀ \ S_cut) → IsZCorrectable C B₀ →
          cssLogicalDimZ C ≤ (edgeCut E A₀).card) ∧
        (∀ (h c : ℝ), 0 ≤ h → 0 ≤ c →
          HasEdgeExpansion E h →
          c * ((Fintype.card V : ℕ) : ℝ) ≤ ((A₀.card : ℕ) : ℝ) →
          c * ((Fintype.card V : ℕ) : ℝ) ≤ ((B₀.card : ℕ) : ℝ) →
          h * c * ((Fintype.card V : ℕ) : ℝ) ≤ (((edgeCut E A₀).card : ℕ) : ℝ))) ∧
    -- (2) 2D Grid Sub-Diameter Separator-Cut Lower Bound (d ≤ L)
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d → d ≤ L →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * L * L_edges.card ∧
        (20 * r ^ 2 * (L * L) < cssLogicalDimZ C * d →
          (((cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) : ℕ) : ℝ) / (2 * ((L : ℕ) : ℝ))) ≤
            ((L_edges.card : ℕ) : ℝ))) ∧
    -- (3) 3D Non-Planar BPT Separator-Hierarchy Bound (Fin L × Fin L × Fin L)
    (∀ {L r d s : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L × Fin L) × (Fin L × Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d → 1 ≤ s →
        s ^ 3 < d → s + r ≤ 2 * L →
        HasDistanceAtLeast C d →
        IsGrid3DEmbedded C r L_edges →
        cssLogicalDimZ C * (s + r) ≤ 24 * r * (L ^ 3) + 2 * (s + r) * L_edges.card ∧
        (L_edges = ∅ → cssLogicalDimZ C * (s + r) ≤ 24 * r * (L ^ 3))) ∧
    -- (4) Holographic RT-Min-Cut ↔ CSS Logical Dimension Bridge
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
        ((cssLogicalDimZ C : ℕ) : ℝ) ≤ rtMinCutArea N L_bdry) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V mx mz _ _ _ _ _ _ C E A₀ B₀ _hsup hcover hdisj
    dsimp only
    set S_cut : Finset V :=
      (edgeCut E A₀).image Prod.fst ∩ A₀ ∪ (edgeCut E A₀).image Prod.snd ∩ A₀
    have hS : ∀ v ∈ S_cut, ∃ e ∈ edgeCut E A₀,
        (e.1 ∈ A₀ ∧ e.1 = v) ∨ (e.1 ∉ A₀ ∧ e.2 = v) := by
      intro v hv
      simp only [S_cut, Finset.mem_union, Finset.mem_inter, Finset.mem_image] at hv
      rcases hv with ⟨⟨e, he, rfl⟩, hvA⟩ | ⟨⟨e, he, rfl⟩, hvA⟩
      · exact ⟨e, he, Or.inl ⟨hvA, rfl⟩⟩
      · refine ⟨e, he, Or.inr ⟨?_, rfl⟩⟩
        simp only [edgeCut, Finset.mem_filter] at he
        tauto
    have hcard : S_cut.card ≤ (edgeCut E A₀).card := by
      have hsub : S_cut ⊆ (edgeCut E A₀).image (fun e => if e.1 ∈ A₀ then e.1 else e.2) := by
        intro v hv
        rcases hS v hv with ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact Finset.mem_image.mpr ⟨e, he, by simp only [h1, ite_true]⟩
        · exact Finset.mem_image.mpr ⟨e, he, by simp only [h1, ite_false]⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    refine ⟨hcard, ?_, ?_⟩
    · intro hX hZ
      exact c49_bipartition_css_edge_cut C E A₀ B₀ S_cut hcover hS hX hZ
    · intro h c hh _hc hexp hA hB
      exact c49_edge_cut_expansion_bound E A₀ B₀ h c hh hdisj hcover hexp hA hB
  · intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdL hdist hemb
    have hbd := s8_2d_subdiameter_bound C L_edges hL hr hd hdL hdist hemb
    refine ⟨hbd, fun hlt => ?_⟩
    have h2L : (0 : ℝ) < 2 * ((L : ℕ) : ℝ) := by
      have hLp : (0 : ℝ) < ((L : ℕ) : ℝ) := by exact_mod_cast (show 0 < L by omega)
      linarith
    rw [div_le_iff₀ h2L]
    have hsub : cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * L * L_edges.card := by omega
    have hsubR : ((cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) : ℕ) : ℝ) ≤
        ((2 * L * L_edges.card : ℕ) : ℝ) := by exact_mod_cast hsub
    push_cast at hsubR
    linarith
  · intro L r d s mx mz _ _ _ _ C L_edges _hL hr _hd _hs hsd hPL hdist hemb
    have h3d := c49_3d_nonplanar_bpt C L_edges hr hsd hPL hdist hemb
    refine ⟨h3d, fun hemp => ?_⟩
    rw [hemp, Finset.card_empty, mul_zero, add_zero] at h3d
    exact h3d
  · intro V E mx mz _ _ _ _ _ _ _ _ d_tn N L_bdry C hbond hne hcut
    exact c49_rt_min_cut_css_bridge N L_bdry C hne hbond hcut

theorem target_72 :
    -- (1) Sharp Ω(n) Mandatory Coupler Threshold for Good (k ≥ α n, d ≥ β n) qLDPC
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
        (α β : ℝ),
        1 ≤ L → 1 ≤ r → 1 ≤ d → 0 < α → 0 < β →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
        β * ((L * L : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
        40 * ((r : ℕ) : ℝ) ^ 2 ≤ α * β * ((L * L : ℕ) : ℝ) →
        (1 / 4 : ℝ) * ((cssLogicalDimZ C : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) ∧
        (α / 4 : ℝ) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ)) ∧
    -- (2) Sharp Phase-Transition Threshold: Sub-Linear o(n) Couplers Impossible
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
        (∀ ε : ℝ, 0 < ε →
          ∀ᶠ m in Filter.atTop,
            α / 2 - ε ≤ (((E_seq m).card : ℕ) : ℝ) / ((L_seq m * L_seq m : ℕ) : ℝ)) ∧
        ¬ Filter.Tendsto
            (fun m => (((E_seq m).card : ℕ) : ℝ) / ((L_seq m * L_seq m : ℕ) : ℝ))
            Filter.atTop (nhds 0)) ∧
    -- (3) Super-Planar (k d² = ω(n)) Forces Non-Planarity & Unbounded Coupler Length
    (∀ (r : ℕ)
        (L_seq d_seq : ℕ → ℕ)
        (mx mz : ℕ → Type)
        [∀ m, Fintype (mx m)] [∀ m, DecidableEq (mx m)]
        [∀ m, Fintype (mz m)] [∀ m, DecidableEq (mz m)]
        (C_seq : ∀ m, CSSCode (Fin (L_seq m) × Fin (L_seq m)) (mx m) (mz m))
        (E_seq : ∀ m, Finset ((Fin (L_seq m) × Fin (L_seq m)) × (Fin (L_seq m) × Fin (L_seq m)))),
        1 ≤ r →
        (∀ m, 1 ≤ L_seq m) → (∀ m, 1 ≤ d_seq m) →
        (∀ m, HasDistanceAtLeast (C_seq m) (d_seq m)) →
        (∀ m, IsGridEmbedded (C_seq m) r (E_seq m)) →
        Filter.Tendsto
          (fun m =>
            ((cssLogicalDimZ (C_seq m) : ℕ) : ℝ) * (((d_seq m : ℕ) : ℝ) ^ 2) /
              ((L_seq m * L_seq m : ℕ) : ℝ))
          Filter.atTop Filter.atTop →
        (∀ᶠ m in Filter.atTop, 0 < (E_seq m).card) ∧
        Filter.Tendsto (fun m => maxCouplerLength (E_seq m)) Filter.atTop Filter.atTop) ∧
    -- (4) Sharp Max-Coupler-Length R_long × Rate × Distance Trade-Off
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ^ 2 ≤
          320 * (max r (maxCouplerLength L_edges)) ^ 4 * (L * L) ∧
        (∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
          α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
          β * ((L * L : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
          α * β ^ 2 * ((L * L : ℕ) : ℝ) ^ 2 ≤
            320 * ((max r (maxCouplerLength L_edges) : ℕ) : ℝ) ^ 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L r d mx mz _ _ _ _ C L_edges α β hL hr hd hα hβ hdist hemb hk hdβ hreg
    exact s8_good_qldpc_coupler_wall C L_edges α β hL hr hd hα hβ hdist hemb hk hdβ hreg
  · intro r α L_seq d_seq mx mz _ _ _ _ C_seq E_seq hr hα hL hd hdist hemb hk hd_top
    have hd_topR : Filter.Tendsto (fun m => ((d_seq m : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hd_top
    exact s8_phase_transition_threshold C_seq E_seq hr hα hL hd hdist hemb hk hd_topR
  · intro r L_seq d_seq mx mz _ _ _ _ C_seq E_seq hr hL hd hdist hemb hsuper
    exact ⟨s8_superplanar_forces_nonplanar C_seq E_seq hr hL hd hdist hemb hsuper,
      s8_superplanar_unbounded_coupler_length C_seq E_seq hr hL hd hdist hemb hsuper⟩
  · intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist hemb
    refine ⟨s8_max_coupler_length_tradeoff C L_edges hL hr hd hdist hemb, ?_⟩
    intro α β hα hβ hk hdβ
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [zero_mul]; positivity
    · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]; positivity
      · have h := s8_good_qldpc_max_coupler_length C L_edges α β hL hr hd hα_pos hβ_pos hdist hemb hk hdβ
        have hpow : ((L * L : ℕ) : ℝ) ^ 2 = ((L : ℕ) : ℝ) ^ 4 := by push_cast; ring
        rw [hpow]
        exact h

theorem target_73 :
    -- (1) Exact Critical Coupler Fraction & Unbounded ω(1) Separation
    (∀ (n d eCross : ℕ) (γ : ℝ), 1 ≤ n → 1 ≤ d →
        bptNonPlanarCap n d eCross / bptPlanarCap n d =
          1 + 2 * (((eCross : ℕ) : ℝ) / ((n : ℕ) : ℝ)) * (((d : ℕ) : ℝ) ^ 2) ∧
        (γ ≤ bptNonPlanarCap n d eCross / bptPlanarCap n d ↔
          criticalCouplerFraction d γ ≤ ((eCross : ℕ) : ℝ) / ((n : ℕ) : ℝ))) ∧
    (∀ (n_seq d_seq e_seq : ℕ → ℕ) (c : ℝ),
        0 < c → (∀ m, 1 ≤ n_seq m) → (∀ m, 1 ≤ d_seq m) →
        Filter.Tendsto d_seq Filter.atTop Filter.atTop →
        (∀ m, c / ((d_seq m : ℕ) : ℝ) ≤
          ((e_seq m : ℕ) : ℝ) / ((n_seq m : ℕ) : ℝ)) →
        Filter.Tendsto
          (fun m => bptNonPlanarCap (n_seq m) (d_seq m) (e_seq m) /
            bptPlanarCap (n_seq m) (d_seq m))
          Filter.atTop Filter.atTop) ∧
    -- (2) Exact Coupler-Efficiency Ceiling (Planar O(1) vs. Non-Planar O(d) at d ≤ L)
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        (IsGridEmbedded C r ∅ →
          couplerEfficiency (cssLogicalDimZ C) d (L * L) 0 ≤ 320 * ((r : ℕ) : ℝ) ^ 4) ∧
        (d ≤ L → IsGridEmbedded C r L_edges →
          couplerEfficiency (cssLogicalDimZ C) d (L * L) L_edges.card ≤
            (20 * ((r : ℕ) : ℝ) ^ 2 + 1) * ((d : ℕ) : ℝ))) ∧
    -- (3) Explicit Bivariate-Bicycle (bbHX, bbHZ) CSS/LDPC + Simplex HGP Planar-Ceiling Violation
    (∀ {N : Type} [Fintype N] [DecidableEq N]
        (A B : Matrix N N (ZMod 2)) (wA wB qA qB : ℕ),
        A * B = B * A →
        maxRowWeight A ≤ wA → maxRowWeight B ≤ wB →
        maxColWeight A ≤ qA → maxColWeight B ≤ qB →
        ∃ (orth : bbHX A B * (bbHZ A B).transpose = 0),
          let C : CSSCode (N ⊕ N) N N := ⟨bbHX A B, bbHZ A B, orth⟩
          IsLDPC C (max (wA + wB) (qA + qB)) (max (max qA qB) (max wA wB))) ∧
    (∀ (r_loc : ℕ), 1 ≤ r_loc →
        ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → 2 ≤ r →
          ∃ (orth : hgpHX (simplexH r) (simplexH r) * (hgpHZ (simplexH r) (simplexH r)).transpose = 0),
            let C_r : CSSCode (SimplexHGPQubits r)
                ((Fin r ⊕ SimplexExtraIdx r) × SimplexExtraIdx r)
                (SimplexExtraIdx r × (Fin r ⊕ SimplexExtraIdx r)) :=
              ⟨hgpHX (simplexH r) (simplexH r), hgpHZ (simplexH r) (simplexH r), orth⟩
            320 * r_loc ^ 4 * Fintype.card (SimplexHGPQubits r) <
              cssLogicalDimZ C_r * (2 ^ (r - 1)) ^ 2) ∧
    -- (4) Certified Critical Coupler Fractions for IBM Gross [[144,12,12]] & [[288,12,18]]
    (criticalCouplerFraction 12 10 = (1 / 32 : ℝ) ∧ (1 / 32 : ℝ) < (1 / 20 : ℝ) ∧
      criticalCouplerFraction 18 10 = (1 / 72 : ℝ) ∧ (1 / 72 : ℝ) < (1 / 50 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n d eCross γ hn hd
    exact ⟨s8_bpt_capacity_ratio n d eCross hn hd,
      s8_bpt_capacity_ratio_ge_iff n d eCross γ hn hd⟩
  · intro n_seq d_seq e_seq c hc hn hd hd_top hfrac
    have hd_topR : Filter.Tendsto (fun m => ((d_seq m : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hd_top
    exact s8_bpt_capacity_unbounded_separation hc hn hd hfrac hd_topR
  · intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist
    exact ⟨fun hemb0 => s8_coupler_efficiency_planar C hL hr hd hdist hemb0,
      fun hdL hemb => s8_coupler_efficiency_nonplanar C L_edges hL hr hd hdL hdist hemb⟩
  · intro N _ _ A B wA wB qA qB hcomm hAw hBw hAq hBq
    exact c49_bb_css_ldpc A B wA qA wB qB hcomm hAw hAq hBw hBq
  · intro r_loc _hr_loc
    refine ⟨8 * 320 * r_loc ^ 4 + 2, fun r hr hr2 => ?_⟩
    obtain ⟨orth, h64⟩ := c11_target_64_part2 r hr2
    refine ⟨orth, ?_⟩
    exact c49_simplex_hgp_planar_arith r_loc r
      (Fintype.card (SimplexHGPQubits r))
      (cssLogicalDimZ ⟨hgpHX (simplexH r) (simplexH r), hgpHZ (simplexH r) (simplexH r), orth⟩)
      hr (c49_simplex_hgp_qubits_pos r hr2) h64.2.2.2
  · exact s8_gross_critical_fractions

theorem target_74 :
    -- (1) Stage VIII-A Foundation (target_62..63)
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        (IsGridEmbedded C r ∅ → cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L)) ∧
        (IsGridEmbedded C r L_edges →
          cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card)) ∧
    -- (2) 3D Non-Planar BPT & Holographic RT-Min-Cut ↔ CSS Logical Dimension Bridge (target_71)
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
    -- (3) Sharp Coupler Phase-Transition & Max-Coupler-Length Wall (target_72)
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
    -- (4) Exact Critical Coupler Fraction, Efficiency Ceiling & Certified Gross Thresholds (target_73, target_65)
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist
    have h63 := target_63 C hL hr hd hdist
    exact ⟨fun h0 => (h63.1 h0).2, fun hE => (h63.2 L_edges hE).1⟩
  · intro L r d s mx mz _ _ _ _ C L_edges hL hr hd hs hsd hPL hdist hemb
    exact (target_71.2.2.1 C L_edges hL hr hd hs hsd hPL hdist hemb).1
  · intro V E mx mz _ _ _ _ _ _ _ _ d_tn N L_bdry C hbond hne hcut
    exact target_71.2.2.2 N L_bdry C hbond hne hcut
  · intro r α L_seq d_seq mx mz _ _ _ _ C_seq E_seq hr hα hL hd hdist hemb hk hd_top
    exact (target_72.2.1 r α L_seq d_seq mx mz C_seq E_seq hr hα hL hd hdist hemb hk hd_top).2
  · intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist hemb
    exact (target_72.2.2.2 C L_edges hL hr hd hdist hemb).1
  · intro n d eCross γ hn hd
    exact (target_73.1 n d eCross γ hn hd).2
  · intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdL hdist hemb
    exact (target_73.2.2.1 C L_edges hL hr hd hdist).2 hdL hemb
  · exact ⟨target_73.2.2.2.2.2.1, target_73.2.2.2.2.2.2.1,
      target_73.2.2.2.2.2.2.2.1, target_73.2.2.2.2.2.2.2.2,
      target_65.2.1.2.1, target_65.2.2.1.2.1⟩

theorem target_76 :
    -- (1a) Binary Circulant Group-Algebra BB CSS + Constant-Weight IsLDPC
    (∀ (ℓ : ℕ) [NeZero ℓ] (S T : Finset (ZMod ℓ)),
        circPoly ℓ S * circPoly ℓ T = circPoly ℓ T * circPoly ℓ S ∧
        maxRowWeight (circPoly ℓ S) ≤ S.card ∧
        maxColWeight (circPoly ℓ S) ≤ S.card ∧
        ∃ (orth : bbHX (circPoly ℓ S) (circPoly ℓ T) *
            (bbHZ (circPoly ℓ S) (circPoly ℓ T)).transpose = 0),
          let C : CSSCode (ZMod ℓ ⊕ ZMod ℓ) (ZMod ℓ) (ZMod ℓ) :=
            ⟨bbHX (circPoly ℓ S) (circPoly ℓ T), bbHZ (circPoly ℓ S) (circPoly ℓ T), orth⟩
          IsLDPC C (S.card + T.card) (max S.card T.card)) ∧
    -- (1b) Quasi-Cyclic Block-Circulant CSS + Constant-Weight IsLDPC (independent of lift size ℓ)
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
    -- (1c) Lifted-HGP of Circulant Matrices + Constant-Weight IsLDPC
    (∀ (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₁] [NeZero ℓ₂] (S₁ : Finset (ZMod ℓ₁)) (S₂ : Finset (ZMod ℓ₂)),
        ∃ (orth : hgpHX (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂) *
            (hgpHZ (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂)).transpose = 0),
          let C : CSSCode ((ZMod ℓ₁ × ZMod ℓ₂) ⊕ (ZMod ℓ₁ × ZMod ℓ₂))
              (ZMod ℓ₁ × ZMod ℓ₂) (ZMod ℓ₁ × ZMod ℓ₂) :=
            ⟨hgpHX (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂),
             hgpHZ (circPoly ℓ₁ S₁) (circPoly ℓ₂ S₂), orth⟩
          IsLDPC C (S₁.card + S₂.card) (max S₁.card S₂.card)) ∧
    -- (2) Bounded-Weight (IsLDPC) Super-Planar HGP Theorem Breaking 320 r⁴ n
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
    -- (3) Exact Θ(n) Coupler-Ceiling Tightness for Constant-Weight (IsLDPC) Codes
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
  ⟨c127_t76_part1a, c127_t76_part1b, c127_t76_part1c,
   c129_t76_part2_adapter, c127_t76_part3_upper, c127_t76_part3_tight⟩

theorem target_77 :
    -- (1) Wall #1: Sharp Quadratic Non-Planar BPT & Single-Qubit Super-Planar Distance Wall (target_75)
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * L_edges.card * d ^ 2 ∧
        (1 ≤ cssLogicalDimZ C → d ≤ 4 * r * L + 2 * L_edges.card)) ∧
    -- (2) Wall #2: Circulant Lifted-Product IsLDPC + Exact Θ(n) Coupler-Ceiling Tightness (target_76)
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
    -- (3) Stage VIII-B Foundation: 3D BPT, RT-Min-Cut Bridge & Max-Coupler-Length Wall (target_71..72)
    (∀ {L r d : ℕ} {mx mz : Type}
        [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin L × Fin L) mx mz)
        (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L))),
        1 ≤ L → 1 ≤ r → 1 ≤ d →
        HasDistanceAtLeast C d →
        IsGridEmbedded C r L_edges →
        cssLogicalDimZ C * d ^ 2 ≤
          320 * (max r (maxCouplerLength L_edges)) ^ 4 * (L * L)) ∧
    -- (4) Certified Hardware Pareto & Critical Coupler Thresholds (target_65, target_73)
    (bptPlanarCap 144 12 = (1 : ℝ) ∧
      bptNonPlanarCap 144 12 (bptCouplerBudget 144 1 20) = (15 : ℝ) ∧
      criticalCouplerFraction 12 10 = (1 / 32 : ℝ) ∧
      criticalCouplerFraction 18 10 = (1 / 72 : ℝ)) :=
  ⟨c129_t77_part1, c129_t77_part2a, c127_t76_part3_tight,
   (fun C L_edges hL hr hd hdist hemb =>
     s8_max_coupler_length_tradeoff C L_edges hL hr hd hdist hemb),
   ⟨c129_t77_part4_bpt.1, c129_t77_part4_bpt.2,
    s8_gross_critical_fractions.1, s8_gross_critical_fractions.2.2.1⟩⟩


lemma qte8_refute_naive_L2_plus_E2 :
    ∀ {L r d w q : ℕ} {mx mz : Type}
      [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode (Fin L × Fin L) mx mz) (α β M : ℝ),
      1 ≤ L → 1 ≤ r → 1 ≤ d → 0 < α → 0 < β → 0 < M →
      IsLDPC C w q →
      α * ((L * L : ℕ) : ℝ) ≤ ((cssLogicalDimZ C : ℕ) : ℝ) →
      β * ((L * L : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) →
      M * (((r : ℕ) : ℝ) ^ 4 + 4 * ((w : ℕ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ 2) <
        α * β ^ 2 * ((L * L : ℕ) : ℝ) →
      ∃ L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)),
        IsGridEmbedded C r L_edges ∧
        M * (((r : ℕ) : ℝ) ^ 4 * ((L * L : ℕ) : ℝ) + ((L_edges.card : ℕ) : ℝ) ^ 2) <
          ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 := by
  intro L r d w q mx mz _ _ _ _ C α β M hL hr hd hα hβ hM hldpc hk hdβ hthresh
  obtain ⟨L_edges, hemb, hcard⟩ := c127_t76_part3_upper C hL hr hldpc
  refine ⟨L_edges, hemb, ?_⟩
  set nR : ℝ := ((L * L : ℕ) : ℝ)
  have hn1 : (1 : ℝ) ≤ nR := by
    have hLL : 1 ≤ L * L := Nat.mul_le_mul hL hL
    have : ((1 : ℕ) : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast hLL
    simpa [nR] using this
  have hn0 : 0 < nR := by linarith
  have hE_le : ((L_edges.card : ℕ) : ℝ) ≤ 2 * ((w : ℕ) : ℝ) * ((q : ℕ) : ℝ) * nR := by
    have h1 : ((L_edges.card : ℕ) : ℝ) ≤ ((2 * w * q * (L * L) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    simpa [nR, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h1
  have hE_sq : ((L_edges.card : ℕ) : ℝ) ^ 2 ≤
      4 * ((w : ℕ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ 2 * nR ^ 2 := by
    have hnn : (0 : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq := pow_le_pow_left₀ hnn hE_le 2
    nlinarith
  have hr4_le : ((r : ℕ) : ℝ) ^ 4 * nR ≤ ((r : ℕ) : ℝ) ^ 4 * nR ^ 2 := by
    have hn_sq : nR ≤ nR ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hn_sq (by positivity)
  have hlhs_le : M * (((r : ℕ) : ℝ) ^ 4 * nR + ((L_edges.card : ℕ) : ℝ) ^ 2) ≤
      M * (((r : ℕ) : ℝ) ^ 4 + 4 * ((w : ℕ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ 2) * nR ^ 2 := by
    nlinarith
  have hkd2_ge : α * β ^ 2 * nR ^ 3 ≤ ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 := by
    have hd_sq : (β * nR) ^ 2 ≤ ((d : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hβ) (le_of_lt hn0)) hdβ 2
    have hmul : (α * nR) * (β * nR) ^ 2 ≤ ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 :=
      mul_le_mul hk hd_sq (sq_nonneg _) (le_trans (mul_nonneg (le_of_lt hα) (le_of_lt hn0)) hk)
    nlinarith
  have hstrict : M * (((r : ℕ) : ℝ) ^ 4 + 4 * ((w : ℕ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ 2) * nR ^ 2 <
      α * β ^ 2 * nR ^ 3 := by
    have hn2_pos : 0 < nR ^ 2 := sq_pos_of_pos hn0
    have := mul_lt_mul_of_pos_right hthresh hn2_pos
    nlinarith
  linarith


end QTEQECLimits
