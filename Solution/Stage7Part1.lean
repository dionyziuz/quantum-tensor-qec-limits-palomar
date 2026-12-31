module

public import Solution.Defs

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

@[expose] public section

namespace QTEQECLimits

open scoped BigOperators ComplexOrder Matrix

-- =============================================================================
-- Target 53: Exact Non-Commuting Channel Decomposition & Data-Processing Defect
-- =============================================================================

lemma c2_binEnt_zero : aqecBinaryEntropy 0 = 0 := by
  simp [aqecBinaryEntropy]

lemma c2_binEnt_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < aqecBinaryEntropy x := by
  have h1 : Real.log x < 0 := Real.log_neg hx0 hx1
  have h2 : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  have e : aqecBinaryEntropy x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
    unfold aqecBinaryEntropy
    ring
  rw [e]
  nlinarith [mul_pos hx0 (neg_pos.mpr h1),
    mul_pos (sub_pos.mpr hx1) (neg_pos.mpr h2)]

lemma c2_binEnt_strictMono_half {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1 / 2) : aqecBinaryEntropy x < aqecBinaryEntropy y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [c2_binEnt_zero]
    exact c2_binEnt_pos hxy (by linarith)
  · have hfun : aqecBinaryEntropy =
        fun t : ℝ => -(t * Real.log t) - (1 - t) * Real.log (1 - t) := by
      funext t
      unfold aqecBinaryEntropy
      ring
    have hlog : ContinuousOn Real.log (Set.Ioc (0 : ℝ) (1 / 2)) := by
      apply ContinuousOn.mono Real.continuousOn_log
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt ht.1
    have h1t : ContinuousOn (fun t : ℝ => 1 - t) (Set.Ioc (0 : ℝ) (1 / 2)) :=
      continuousOn_const.sub continuousOn_id
    have hlog1 : ContinuousOn (fun t : ℝ => Real.log (1 - t))
        (Set.Ioc (0 : ℝ) (1 / 2)) := by
      show ContinuousOn (Real.log ∘ fun t : ℝ => 1 - t) (Set.Ioc (0 : ℝ) (1 / 2))
      apply ContinuousOn.comp Real.continuousOn_log h1t
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (by linarith [ht.2])
    have hcont : ContinuousOn aqecBinaryEntropy (Set.Ioc (0 : ℝ) (1 / 2)) := by
      rw [hfun]
      apply ContinuousOn.sub
      · apply ContinuousOn.neg
        exact ContinuousOn.mul continuousOn_id hlog
      · exact ContinuousOn.mul h1t hlog1
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt aqecBinaryEntropy (Real.log (1 - t) - Real.log t) t := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      have h1t0 : (1 - t) ≠ 0 := ne_of_gt (by linarith [ht.2])
      have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      have hprod1 : HasDerivAt (fun x : ℝ => x * Real.log x)
          (1 * Real.log t + t * t⁻¹) t := hid.mul hlogt
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub hid
        have hfun2 : ((fun _ : ℝ => (1 : ℝ)) - (fun x : ℝ => x)) =
            (fun x : ℝ => 1 - x) := by
          funext x
          simp [Pi.sub_apply]
        rw [hfun2] at h
        simpa using h
      have hlog1t : HasDerivAt (fun x : ℝ => Real.log (1 - x))
          ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1t0).comp t hsub
      have hprod2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
          ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1))) t :=
        hsub.mul hlog1t
      have hH0 : HasDerivAt
          (fun x : ℝ => -(x * Real.log x) - (1 - x) * Real.log (1 - x))
          (-(1 * Real.log t + t * t⁻¹) +
            -((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1)))) t :=
        hprod1.neg.sub hprod2
      have e1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
      have e2 : (1 - t) * ((1 - t)⁻¹ * (-1)) = -1 := by
        have h : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ h1t0
        calc (1 - t) * ((1 - t)⁻¹ * (-1)) = ((1 - t) * (1 - t)⁻¹) * (-1) := by ring
          _ = -1 := by rw [h]; ring
      rw [hfun]
      convert hH0 using 1
      rw [e1, e2]
      ring
    have hderivpos : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)),
        0 < deriv aqecBinaryEntropy t := by
      intro t ht
      rw [interior_Ioc] at ht
      have hH := hderiv t ht
      rw [hH.deriv]
      have hlt : Real.log t < Real.log (1 - t) :=
        Real.log_lt_log ht.1 (by linarith [ht.2])
      linarith
    have hmono : StrictMonoOn aqecBinaryEntropy (Set.Ioc (0 : ℝ) (1 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 2)) hcont hderivpos
    exact hmono ⟨hxpos, by linarith⟩ ⟨by linarith, hy⟩ hxy

lemma c2_cohDefect_pos {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < aqecBinaryEntropy ((1 - (1 - p) * r) / 2) -
      aqecBinaryEntropy ((1 - r) / 2) := by
  have hlt : (1 - r) / 2 < (1 - (1 - p) * r) / 2 := by
    have h := mul_pos hp0 hr0
    linarith
  have hle : (1 - (1 - p) * r) / 2 ≤ 1 / 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hp1) hr0.le
    linarith
  have h := c2_binEnt_strictMono_half (by linarith) hlt hle
  linarith

lemma c2_jlmsCoherenceDefect_pos {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 < jlmsCoherenceDefect r p := by
  unfold jlmsCoherenceDefect
  have hsymm : ∀ x : ℝ, aqecBinaryEntropy x = aqecBinaryEntropy (1 - x) := by
    intro x
    unfold aqecBinaryEntropy
    have h1 : (1 : ℝ) - (1 - x) = x := by ring
    rw [h1]
    ring
  have e1 : (1 : ℝ) - (1 - (1 - p) * r) / 2 = (1 + (1 - p) * r) / 2 := by ring
  have e2 : (1 : ℝ) - (1 - r) / 2 = (1 + r) / 2 := by ring
  have hs1 : aqecBinaryEntropy ((1 + (1 - p) * r) / 2) =
      aqecBinaryEntropy ((1 - (1 - p) * r) / 2) := by
    rw [← e1]
    exact (hsymm _).symm
  have hs2 : aqecBinaryEntropy ((1 + r) / 2) =
      aqecBinaryEntropy ((1 - r) / 2) := by
    rw [← e2]
    exact (hsymm _).symm
  rw [hs1, hs2]
  exact c2_cohDefect_pos hr0 hr1 hp0 hp1

lemma c2_modLog_nonneg {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (1 / 2) * (Real.log ((1 - p) * q + p / 2) +
      Real.log (1 - ((1 - p) * q + p / 2)) - Real.log q - Real.log (1 - q)) := by
  set qp := (1 - p) * q + p / 2 with hqp
  have hqp0 : 0 < qp := by
    rw [hqp]
    by_cases hp1' : p = 1
    · rw [hp1']; norm_num
    · have h1p : 0 < 1 - p := by
        have hlt : p < 1 := lt_of_le_of_ne hp1 hp1'
        linarith
      have hprod : 0 < (1 - p) * q := mul_pos h1p hq0
      linarith
  have hqp1 : qp < 1 := by
    rw [hqp]
    by_cases hp1' : p = 1
    · rw [hp1']; norm_num
    · have h1p : 0 < 1 - p := by
        have hlt : p < 1 := lt_of_le_of_ne hp1 hp1'
        linarith
      have hprod : 0 < (1 - p) * (1 - q) := mul_pos h1p (by linarith)
      nlinarith
  have hge : q * (1 - q) ≤ qp * (1 - qp) := by
    have hdiff : qp * (1 - qp) - q * (1 - q) =
        p * (2 - p) * (1 / 4 - q * (1 - q)) := by
      rw [hqp]; ring
    have h14 : q * (1 - q) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (q - 1 / 2)]
    have hnonneg : 0 ≤ p * (2 - p) * (1 / 4 - q * (1 - q)) :=
      mul_nonneg (mul_nonneg hp0 (by linarith)) (by linarith)
    linarith
  have hlog : Real.log (q * (1 - q)) ≤ Real.log (qp * (1 - qp)) :=
    Real.log_le_log (mul_pos hq0 (by linarith)) hge
  rw [Real.log_mul hq0.ne' (by linarith : (1 - q) ≠ 0),
    Real.log_mul hqp0.ne' (by linarith : (1 - qp) ≠ 0)] at hlog
  linarith

lemma c3_cohDefect_pos_of_pos {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 < jlmsCoherenceDefect r p :=
  c2_jlmsCoherenceDefect_pos hr0 hr1 hp0 hp1

lemma c3_modLog_nonneg_of {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (1 / 2) * (Real.log ((1 - p) * q + p / 2) +
      Real.log (1 - ((1 - p) * q + p / 2)) - Real.log q - Real.log (1 - q)) :=
  c2_modLog_nonneg hq0 hq1 hp0 hp1

lemma c3_binEnt_pos_of_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < aqecBinaryEntropy x :=
  c2_binEnt_pos hx0 hx1

lemma c4_target_53_complete {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 < jlmsCoherenceDefect r p :=
  c2_jlmsCoherenceDefect_pos hr0 hr1 hp0 hp1

theorem target_53_alias {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 < jlmsCoherenceDefect r p :=
  c4_target_53_complete hr0 hr1 hp0 hp1

lemma c10_target_53 {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 < jlmsCoherenceDefect r p :=
  c3_cohDefect_pos_of_pos hr0 hr1 hp0 hp1

lemma c10_target_54 {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (1 / 2) * (Real.log ((1 - p) * q + p / 2) +
      Real.log (1 - ((1 - p) * q + p / 2)) - Real.log q - Real.log (1 - q)) :=
  c3_modLog_nonneg_of hq0 hq1 hp0 hp1

lemma c10_target_56 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < aqecBinaryEntropy x :=
  c3_binEnt_pos_of_pos hx0 hx1

lemma c12_binEnt_pos_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < aqecBinaryEntropy x :=
  c10_target_56 hx0 hx1

lemma c12_coherenceDefect_pos {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < jlmsCoherenceDefect r p :=
  c10_target_53 hr0 hr1 hp0 hp1

lemma c12_target56_core {x r q p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < aqecBinaryEntropy x ∧
    0 < jlmsCoherenceDefect r p ∧
    0 ≤ (1 / 2) * (Real.log ((1 - p) * q + p / 2) +
      Real.log (1 - ((1 - p) * q + p / 2)) - Real.log q - Real.log (1 - q)) :=
  ⟨c10_target_56 hx0 hx1, c10_target_53 hr0 hr1 hp0 hp1,
    c10_target_54 hq0 hq1 hp0.le hp1⟩

lemma c14_binEnt_pos_and_coherence_pos {x r p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < aqecBinaryEntropy x ∧ 0 < jlmsCoherenceDefect r p :=
  ⟨c12_binEnt_pos_of_pos_lt_one hx0 hx1,
    c12_coherenceDefect_pos hr0 hr1 hp0 hp1⟩

lemma c14_target_56 {x r q p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < aqecBinaryEntropy x ∧
    0 < jlmsCoherenceDefect r p ∧
    0 ≤ (1 / 2) * (Real.log ((1 - p) * q + p / 2) +
      Real.log (1 - ((1 - p) * q + p / 2)) - Real.log q - Real.log (1 - q)) :=
  c12_target56_core hx0 hx1 hr0 hr1 hq0 hq1 hp0 hp1

lemma c21_binEnt_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < aqecBinaryEntropy x := by
  have h1 : Real.log x < 0 := Real.log_neg hx0 hx1
  have h2 : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  have ha : 0 < x * (-Real.log x) := mul_pos hx0 (by linarith)
  have hb : 0 < (1 - x) * (-Real.log (1 - x)) := mul_pos (by linarith) (by linarith)
  have heq : aqecBinaryEntropy x =
      x * (-Real.log x) + (1 - x) * (-Real.log (1 - x)) := by
    unfold aqecBinaryEntropy
    ring
  rw [heq]
  exact add_pos ha hb

lemma c21_mod_nonneg {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ (1 / 2) * (Real.log ((1 - p) * q + p / 2) +
      Real.log (1 - ((1 - p) * q + p / 2)) - Real.log q - Real.log (1 - q)) := by
  set q' : ℝ := (1 - p) * q + p / 2 with hq'def
  have hq'0 : 0 < q' := by
    rw [hq'def]
    have hh : 0 ≤ (1 - p) * q := mul_nonneg (by linarith) hq0.le
    linarith
  have hq'1 : q' < 1 := by
    rw [hq'def]
    have hh : (1 - p) * q ≤ (1 - p) * 1 :=
      mul_le_mul_of_nonneg_left hq1.le (by linarith)
    linarith
  have hdiff : q' * (1 - q') - q * (1 - q) = p * (2 - p) * (1 / 2 - q) ^ 2 := by
    rw [hq'def]
    ring
  have hge : q * (1 - q) ≤ q' * (1 - q') := by
    have hh : 0 ≤ p * (2 - p) * (1 / 2 - q) ^ 2 :=
      mul_nonneg (mul_nonneg hp0.le (by linarith)) (sq_nonneg _)
    linarith [hdiff, hh]
  have hpos1 : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hlog : Real.log (q * (1 - q)) ≤ Real.log (q' * (1 - q')) :=
    Real.log_le_log hpos1 hge
  rw [Real.log_mul hq0.ne' (by linarith : (1 - q) ≠ 0),
    Real.log_mul hq'0.ne' (by linarith : (1 - q') ≠ 0)] at hlog
  linarith

lemma c21_petz_invSqrt_mul_sqrt {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) :
    petzMatInvSqrt A hA * petzMatSqrt A hA = 1 := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
    have hh := hA.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff'] at hh
    simpa [Matrix.star_eq_conjTranspose] using hh
  have hU2 : (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
    have hh := hA.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff] at hh
    simpa [Matrix.star_eq_conjTranspose] using hh
  have hmid : ∀ X : Matrix n n ℂ,
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        ((hA.eigenvectorUnitary : Matrix n n ℂ) * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  unfold petzMatInvSqrt petzMatSqrt
  simp only [Matrix.mul_assoc, hmid]
  rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _)
    ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ), Matrix.diagonal_mul_diagonal]
  have hne : ∀ i, (Real.sqrt (hA.eigenvalues i) : ℂ) ≠ 0 := by
    intro i
    exact_mod_cast (Real.sqrt_pos.mpr (hpos i)).ne'
  have hd : ∀ i, ((Real.sqrt (hA.eigenvalues i))⁻¹ : ℂ) *
      (Real.sqrt (hA.eigenvalues i) : ℂ) = 1 := by
    intro i
    exact inv_mul_cancel₀ (hne i)
  simp [hd, hU2]

lemma c21_stinespring_kraus_core {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (hK : aqecIsCPTP K) (ρ : Matrix n n ℂ) :
    aqecIsIsometry (aqecStinespring K) ∧
    aqecPartialTraceB (aqecStinespring K * ρ * (aqecStinespring K)ᴴ) =
      aqecKrausApply K ρ ∧
    (aqecKrausApply K ρ).trace = ρ.trace ∧
    aqecKrausAdjoint K 1 = 1 ∧
    (∀ X : Matrix n n ℂ, ∀ Y : Matrix m m ℂ,
      (aqecKrausApply K X * Y).trace = (X * aqecKrausAdjoint K Y).trace) := by
  have hK' : ∑ a, (K a)ᴴ * K a = 1 := by
    unfold aqecIsCPTP at hK
    exact hK
  have hiso : aqecIsIsometry (aqecStinespring K) := by
    unfold aqecIsIsometry
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, aqecStinespring,
      Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Matrix.conjTranspose_apply, ← Matrix.mul_apply,
      ← Matrix.sum_apply, hK', Matrix.one_apply]
  have hpart : aqecPartialTraceB (aqecStinespring K * ρ * (aqecStinespring K)ᴴ) =
      aqecKrausApply K ρ := by
    ext i j
    simp only [aqecPartialTraceB, aqecStinespring, aqecKrausApply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
  have htrace : (aqecKrausApply K ρ).trace = ρ.trace := by
    unfold aqecKrausApply
    rw [Matrix.trace_sum]
    have hterm : ∀ a : ι, (K a * ρ * (K a)ᴴ).trace = ((K a)ᴴ * K a * ρ).trace := by
      intro a
      rw [Matrix.trace_mul_cycle]
    simp only [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul, hK', Matrix.one_mul]
  have hunital : aqecKrausAdjoint K 1 = 1 := by
    unfold aqecKrausAdjoint
    simp only [Matrix.mul_one, hK']
  have hadj : ∀ X : Matrix n n ℂ, ∀ Y : Matrix m m ℂ,
      (aqecKrausApply K X * Y).trace = (X * aqecKrausAdjoint K Y).trace := by
    intro X Y
    unfold aqecKrausApply aqecKrausAdjoint
    rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (K a) (X * ((K a)ᴴ * Y))]
    simp only [Matrix.mul_assoc]
  exact ⟨hiso, hpart, htrace, hunital, hadj⟩

lemma c21_kraus_hermitian {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    (aqecKrausApply K ρ).IsHermitian := by
  show (aqecKrausApply K ρ)ᴴ = aqecKrausApply K ρ
  unfold aqecKrausApply
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]

lemma c22_continuousOn_log_comp {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g s) (hne : ∀ x ∈ s, g x ≠ 0) :
    ContinuousOn (fun x => Real.log (g x)) s := by
  exact Real.continuousOn_log.comp hg (by intro x hx; exact hne x hx)

lemma c22_qp_pos {q p : ℝ} (hq0 : 0 < q) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < (1 - p) * q + p / 2 := by
  have h1 : 0 ≤ (1 - p) * q := mul_nonneg (by linarith) (le_of_lt hq0)
  linarith

lemma c22_one_sub_qp_pos {q p : ℝ} (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < 1 - ((1 - p) * q + p / 2) := by
  have heq : 1 - ((1 - p) * q + p / 2) = (1 - p) * (1 - q) + p / 2 := by ring
  rw [heq]
  have h1 : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  linarith

lemma c22_binEnt_half : aqecBinaryEntropy (1 / 2) = Real.log 2 := by
  have h : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  unfold aqecBinaryEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h]
  ring

lemma c22_coh_one (p : ℝ) : jlmsCoherenceDefect 1 p = aqecBinaryEntropy (p / 2) := by
  have e1 : (1 + (1 - p) * 1) / 2 = 1 - p / 2 := by ring
  have e2 : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  have hH1 : aqecBinaryEntropy 1 = 0 := by
    unfold aqecBinaryEntropy
    simp
  unfold jlmsCoherenceDefect
  rw [e1, e2, hH1, sub_zero]
  unfold aqecBinaryEntropy
  ring_nf

lemma c22_log_ratio_sandwich {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / 5 < Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) <
      2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / (5 * (1 - t ^ 2)) := by
  have hderiv : ∀ x : ℝ, 0 < x → x < t →
      HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)) -
        (2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / 5)) (2 * x ^ 6 / (1 - x ^ 2)) x ∧
      HasDerivAt (fun y => (2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / (5 * (1 - y ^ 2))) -
        Real.log ((1 + y) / (1 - y))) (4 * x ^ 6 / (5 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx0 hxt
    have hx1 : x < 1 := lt_trans hxt ht1
    have h1x : (1 : ℝ) - x ≠ 0 := by linarith
    have h1px : (1 : ℝ) + x ≠ 0 := by linarith
    have h1x2 : (1 : ℝ) - x ^ 2 ≠ 0 := by
      have h : (0 : ℝ) < (1 - x) * (1 + x) := mul_pos (by linarith) (by linarith)
      have heq : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [heq]; exact ne_of_gt h
    have hnum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hdiv : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      have h := hnum.div hden h1x
      convert h using 1
      field_simp
      ring
    have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
        (2 / (1 - x ^ 2)) x := by
      have h := hdiv.log (div_ne_zero h1px h1x)
      convert h using 1
      field_simp
      ring
    have hterm1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hterm2 : HasDerivAt (fun y : ℝ => 2 * y ^ 3 / 3) (2 * x ^ 2) x := by
      have h := ((hasDerivAt_pow 3 x).const_mul 2).div_const 3
      convert h using 1
      ring
    have hterm3 : HasDerivAt (fun y : ℝ => 2 * y ^ 5 / 5) (2 * x ^ 4) x := by
      have h := ((hasDerivAt_pow 5 x).const_mul 2).div_const 5
      convert h using 1
      ring
    have hpoly : HasDerivAt (fun y : ℝ => 2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / 5)
        (2 + 2 * x ^ 2 + 2 * x ^ 4) x := by
      have h := (hterm1.add hterm2).add hterm3
      convert h using 1 <;> ring
    have hfrac : HasDerivAt (fun y : ℝ => 2 * y ^ 5 / (5 * (1 - y ^ 2)))
        ((2 * x ^ 4 - (6 / 5) * x ^ 6) / (1 - x ^ 2) ^ 2) x := by
      have hN : HasDerivAt (fun y : ℝ => 2 * y ^ 5) (10 * x ^ 4) x := by
        have h := (hasDerivAt_pow 5 x).const_mul 2
        convert h using 1
        ring
      have hD : HasDerivAt (fun y : ℝ => 5 * (1 - y ^ 2)) (-10 * x) x := by
        have hinner : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
          have h := (hasDerivAt_pow 2 x).const_sub 1
          convert h using 1
          ring
        have h := hinner.const_mul 5
        convert h using 1
        ring
      have h := hN.div hD (mul_ne_zero (by norm_num) h1x2)
      convert h using 1
      field_simp
      ring
    have hpoly2 : HasDerivAt (fun y : ℝ => 2 * y + 2 * y ^ 3 / 3 +
        2 * y ^ 5 / (5 * (1 - y ^ 2)))
        (2 + 2 * x ^ 2 + (2 * x ^ 4 - (6 / 5) * x ^ 6) / (1 - x ^ 2) ^ 2) x :=
      (hterm1.add hterm2).add hfrac
    constructor
    · have h := hlog.sub hpoly
      convert h using 1
      field_simp
      ring
    · have h := hpoly2.sub hlog
      convert h using 1
      field_simp
      ring
  have hcont_log : ContinuousOn (fun y => Real.log ((1 + y) / (1 - y))) (Set.Icc 0 t) := by
    apply c22_continuousOn_log_comp
    · apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx
        have hx1 : x ≤ t := hx.2
        exact ne_of_gt (show (0 : ℝ) < 1 - x by linarith)
    · intro x hx
      have hx1 : x ≤ t := hx.2
      have h1 : (0 : ℝ) < 1 - x := by linarith
      have h2 : (0 : ℝ) < 1 + x := by linarith [hx.1]
      exact ne_of_gt (div_pos h2 h1)
  have hcont_lo : ContinuousOn (fun y => Real.log ((1 + y) / (1 - y)) -
      (2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / 5)) (Set.Icc 0 t) :=
    hcont_log.sub (by fun_prop)
  have hcont_hi : ContinuousOn (fun y => (2 * y + 2 * y ^ 3 / 3 +
      2 * y ^ 5 / (5 * (1 - y ^ 2))) - Real.log ((1 + y) / (1 - y))) (Set.Icc 0 t) := by
    apply ContinuousOn.sub _ hcont_log
    apply ContinuousOn.add
    · fun_prop
    · apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx
        have hx1 : x ≤ t := hx.2
        have h1 : (0 : ℝ) < 1 - x := by linarith
        have h2 : (0 : ℝ) < 1 + x := by linarith [hx.1]
        have hpos : (0 : ℝ) < 1 - x ^ 2 := by
          have heq : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
          rw [heq]; exact mul_pos h1 h2
        exact mul_ne_zero (by norm_num) (ne_of_gt hpos)
  have hpos1mx2 : ∀ x : ℝ, 0 ≤ x → x < 1 → (0 : ℝ) < 1 - x ^ 2 := by
    intro x hx0 hx1
    have h1 : (0 : ℝ) < 1 - x := by linarith
    have h2 : (0 : ℝ) < 1 + x := by linarith
    have heq : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [heq]; exact mul_pos h1 h2
  have hmono_lo : StrictMonoOn (fun y => Real.log ((1 + y) / (1 - y)) -
      (2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / 5)) (Set.Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont_lo
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx.1 hx.2).1.deriv]
    exact div_pos (by have h := pow_pos hx.1 6; linarith)
      (hpos1mx2 x (le_of_lt hx.1) (lt_trans hx.2 ht1))
  have hmono_hi : StrictMonoOn (fun y => (2 * y + 2 * y ^ 3 / 3 +
      2 * y ^ 5 / (5 * (1 - y ^ 2))) - Real.log ((1 + y) / (1 - y))) (Set.Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont_hi
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx.1 hx.2).2.deriv]
    have hden : (0 : ℝ) < 5 * (1 - x ^ 2) ^ 2 :=
      mul_pos (by norm_num) (pow_pos (hpos1mx2 x (le_of_lt hx.1) (lt_trans hx.2 ht1)) 2)
    exact div_pos (by have h := pow_pos hx.1 6; linarith) hden
  have hlt_lo := hmono_lo (Set.left_mem_Icc.mpr (le_of_lt ht0))
    (Set.right_mem_Icc.mpr (le_of_lt ht0)) ht0
  have hlt_hi := hmono_hi (Set.left_mem_Icc.mpr (le_of_lt ht0))
    (Set.right_mem_Icc.mpr (le_of_lt ht0)) ht0
  have hlt_lo' : (0 : ℝ) < Real.log ((1 + t) / (1 - t)) -
      (2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / 5) := by
    simpa using hlt_lo
  have hlt_hi' : (0 : ℝ) < (2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / (5 * (1 - t ^ 2))) -
      Real.log ((1 + t) / (1 - t)) := by
    simpa using hlt_hi
  constructor <;> linarith [hlt_lo', hlt_hi']

lemma c22_binEnt_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    x ≤ aqecBinaryEntropy x := by
  have h1x : 0 < 1 - x := by linarith
  have hw1 : (0:ℝ) ≤ 1 - x := le_of_lt h1x
  have hw2 : (0:ℝ) ≤ x := le_of_lt hx0
  have hwsum : (1 - x) + x = 1 := by ring
  have hp2 : (0:ℝ) ≤ Real.exp 1 * x := by positivity
  have hAM := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hw1 hp2 hwsum
  have hle1 : (1 - x) * (1 - x) + x * (Real.exp 1 * x) ≤ 1 := by
    have hexp : Real.exp 1 ≤ 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    have hxx : x * x ≤ (1/2) * x := by
      have h := mul_le_mul_of_nonneg_right hx1 (le_of_lt hx0)
      linarith
    nlinarith [hexp, hxx, hx0, h1x]
  have hpos1 : (0:ℝ) < (1 - x) ^ (1 - x) := Real.rpow_pos_of_pos h1x _
  have hpos2 : (0:ℝ) < (Real.exp 1 * x) ^ x := Real.rpow_pos_of_pos (by positivity) _
  have hAMpos : (0:ℝ) < (1 - x) * (1 - x) + x * (Real.exp 1 * x) := by positivity
  have hlogRHS : Real.log ((1 - x) * (1 - x) + x * (Real.exp 1 * x)) ≤ 0 := by
    have h := Real.log_le_sub_one_of_pos hAMpos
    linarith
  have hlogAM : Real.log ((1 - x) ^ (1 - x) * (Real.exp 1 * x) ^ x) ≤ 0 :=
    le_trans (Real.log_le_log (mul_pos hpos1 hpos2) hAM) hlogRHS
  rw [Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2), Real.log_rpow h1x,
    Real.log_rpow (show (0:ℝ) < Real.exp 1 * x by positivity),
    Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hx0), Real.log_exp] at hlogAM
  unfold aqecBinaryEntropy
  linarith [hlogAM]

lemma c23_mod_eq_and_le {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    jlmsModDefect q p = (1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) ∧
    jlmsModDefect q p ≤ p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) := by
  have hq1' : 0 < 1 - q := by linarith
  have hqp : 0 < (1 - p) * q + p / 2 := c22_qp_pos hq0 hp0 hp1
  have h1qp : 0 < 1 - ((1 - p) * q + p / 2) := c22_one_sub_qp_pos hq1 hp0 hp1
  have hs : 0 < q * (1 - q) := mul_pos hq0 hq1'
  have h_eq : jlmsModDefect q p =
      (1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) := rfl
  have hdiff_num : ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) - q * (1 - q) =
      p * (2 - p) * (1 / 4 - q * (1 - q)) := by ring
  have hdiff : ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q)) - 1 =
      p * (2 - p) * (1 / 4 - q * (1 - q)) / (q * (1 - q)) := by
    rw [div_sub_one hs.ne', hdiff_num]
  have hlog : Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) ≤
      ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hA : 0 ≤ (1 / 4 - q * (1 - q)) / (q * (1 - q)) := by
    apply div_nonneg _ hs.le
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hbound : (1 / 2) * (p * (2 - p) * (1 / 4 - q * (1 - q)) / (q * (1 - q))) ≤
      p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) := by
    have h2 : (1 / 2) * (p * (2 - p)) ≤ p := by
      have hnn : 0 ≤ p * (1 - p) :=
        mul_nonneg hp0.le (by linarith : (0:ℝ) ≤ 1 - p)
      nlinarith
    have heq1 : p * (2 - p) * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
        (p * (2 - p)) * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) := by ring
    have heq2 : p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
        p * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) := by ring
    rw [heq1, heq2]
    calc (1 / 2) * ((p * (2 - p)) * ((1 / 4 - q * (1 - q)) / (q * (1 - q)))) =
          ((1 / 2) * (p * (2 - p))) * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) := by ring
      _ ≤ p * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) :=
          mul_le_mul_of_nonneg_right h2 hA
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  calc (1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) ≤
        (1 / 2) * (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q)) - 1) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = (1 / 2) * (p * (2 - p) * (1 / 4 - q * (1 - q)) / (q * (1 - q))) := by rw [hdiff]
    _ ≤ p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) := hbound

lemma c23_mod_def_sum {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    jlmsModDefect q p = (1 / 2) * (Real.log ((1 - p) * q + p / 2) +
      Real.log (1 - ((1 - p) * q + p / 2)) - Real.log q - Real.log (1 - q)) := by
  have hq1' : 0 < 1 - q := by linarith
  have hqp : 0 < (1 - p) * q + p / 2 := c22_qp_pos hq0 hp0 hp1
  have h1qp : 0 < 1 - ((1 - p) * q + p / 2) := c22_one_sub_qp_pos hq1 hp0 hp1
  unfold jlmsModDefect
  dsimp only
  rw [Real.log_div (mul_ne_zero hqp.ne' h1qp.ne') (mul_ne_zero hq0.ne' hq1'.ne'),
    Real.log_mul hqp.ne' h1qp.ne', Real.log_mul hq0.ne' hq1'.ne']
  ring

lemma c23_jlms_regime1 {q p : ℝ} (hq_lo : 1 / 4 ≤ q) (hq_hi : q ≤ 3 / 4) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧ (1 / 2 : ℝ) < jlmsCoherenceFrac 1 q p := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hs : 3 / 16 ≤ q * (1 - q) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ q - 1 / 4 by linarith) (show (0:ℝ) ≤ 3 / 4 - q by linarith)]
  have hspos : 0 < q * (1 - q) := by linarith
  have hratio : (1 / 4 - q * (1 - q)) / (q * (1 - q)) ≤ 1 / 3 := by
    rw [div_le_iff₀ hspos]
    linarith
  have hmod_le : jlmsModDefect q p ≤ p / 3 := by
    have h := (c23_mod_eq_and_le hq0 hq1 hp0 hp1).2
    have heq : p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
        p * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) := by ring
    rw [heq] at h
    have h2 : p * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) ≤ p * (1 / 3) :=
      mul_le_mul_of_nonneg_left hratio hp0.le
    linarith
  have hcoh_ge : p / 2 ≤ jlmsCoherenceDefect 1 p := by
    rw [c22_coh_one]
    exact c22_binEnt_ge (by linarith) (by linarith)
  have hlt : jlmsModDefect q p < jlmsCoherenceDefect 1 p := by linarith
  have hmod_nonneg : 0 ≤ jlmsModDefect q p := by
    rw [c23_mod_def_sum hq0 hq1 hp0 hp1]
    exact c21_mod_nonneg hq0 hq1 hp0 hp1
  have hfrac_eq : jlmsCoherenceFrac 1 q p =
      jlmsCoherenceDefect 1 p / (jlmsCoherenceDefect 1 p + jlmsModDefect q p) := by
    unfold jlmsCoherenceFrac jlmsTotalDefect
    rw [add_comm (jlmsModDefect q p) (jlmsCoherenceDefect 1 p)]
  refine ⟨hlt, ?_⟩
  rw [hfrac_eq, lt_div_iff₀ (by linarith : (0:ℝ) < jlmsCoherenceDefect 1 p + jlmsModDefect q p)]
  linarith

lemma c23_jlms_regime2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hprod : q * (1 - q) < 1 / 16) :
    ∃ p_c : ℝ, 0 < p_c ∧ p_c < 1 ∧ jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c ∧
      jlmsCoherenceFrac 1 q p_c = 1 / 2 := by
  have hq1' : 0 < 1 - q := by linarith
  have hs : 0 < q * (1 - q) := mul_pos hq0 hq1'
  set p₀ : ℝ := min (1 / 2) (2 * Real.exp (-1 / (2 * q * (1 - q)) - 1)) with hp₀_def
  have hp₀_pos : 0 < p₀ := by
    rw [hp₀_def]
    exact lt_min (by norm_num) (by positivity)
  have hp₀_half : p₀ ≤ 1 / 2 := by rw [hp₀_def]; exact min_le_left _ _
  have hp₀_exp : p₀ ≤ 2 * Real.exp (-1 / (2 * q * (1 - q)) - 1) := by
    rw [hp₀_def]; exact min_le_right _ _
  have hp₀_one : p₀ ≤ 1 := by linarith
  have hf₀ : jlmsModDefect q p₀ - jlmsCoherenceDefect 1 p₀ < 0 := by
    have hmod_le : jlmsModDefect q p₀ ≤ p₀ / (4 * (q * (1 - q))) := by
      have h := (c23_mod_eq_and_le hq0 hq1 hp₀_pos hp₀_one).2
      have heq : p₀ * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
          p₀ / (4 * (q * (1 - q))) - p₀ := by field_simp
      rw [heq] at h
      linarith
    have hcoh_gt : p₀ / (4 * (q * (1 - q))) < jlmsCoherenceDefect 1 p₀ := by
      have hbin_eq : aqecBinaryEntropy (p₀ / 2) =
          -((p₀ / 2) * Real.log (p₀ / 2) + (1 - p₀ / 2) * Real.log (1 - p₀ / 2)) := by
        unfold aqecBinaryEntropy
        ring
      have hle_exp : p₀ / 2 ≤ Real.exp (-1 / (2 * (q * (1 - q)))) := by
        have h1 : p₀ / 2 ≤ Real.exp (-1 / (2 * q * (1 - q)) - 1) := by linarith
        have hexp_eq : (-1 / (2 * q * (1 - q)) - 1 : ℝ) = (-1 / (2 * (q * (1 - q)))) - 1 := by ring_nf
        have h2 : Real.exp (-1 / (2 * q * (1 - q)) - 1) ≤
            Real.exp (-1 / (2 * (q * (1 - q)))) := by
          apply Real.exp_le_exp.mpr
          rw [hexp_eq]
          linarith
        linarith
      have hlog_le : Real.log (p₀ / 2) ≤ -1 / (2 * (q * (1 - q))) := by
        rw [Real.log_le_iff_le_exp (by linarith : (0:ℝ) < p₀ / 2)]
        exact hle_exp
      have hterm1 : p₀ / (4 * (q * (1 - q))) ≤ -((p₀ / 2) * Real.log (p₀ / 2)) := by
        calc p₀ / (4 * (q * (1 - q))) = (-(p₀ / 2)) * (-1 / (2 * (q * (1 - q)))) := by
              field_simp
              ring
          _ ≤ (-(p₀ / 2)) * Real.log (p₀ / 2) :=
              mul_le_mul_of_nonpos_left hlog_le (by linarith)
          _ = -((p₀ / 2) * Real.log (p₀ / 2)) := by ring
      have hlogneg : Real.log (1 - p₀ / 2) < 0 :=
        Real.log_neg (by linarith) (by linarith)
      have hterm2 : 0 < -((1 - p₀ / 2) * Real.log (1 - p₀ / 2)) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) hlogneg)
      rw [c22_coh_one, hbin_eq]
      linarith
    linarith
  have hf₁ : 0 < jlmsModDefect q 1 - jlmsCoherenceDefect 1 1 := by
    have hmod1 : jlmsModDefect q 1 = (1 / 2) * Real.log ((1 / 4) / (q * (1 - q))) := by
      have h := (c23_mod_eq_and_le hq0 hq1 (by norm_num) (le_refl 1)).1
      rw [h]
      norm_num
    have hcoh1 : jlmsCoherenceDefect 1 1 = Real.log 2 := by
      rw [c22_coh_one]
      norm_num [c22_binEnt_half]
    have h4 : (4:ℝ) < (1 / 4) / (q * (1 - q)) := by
      rw [lt_div_iff₀ hs]
      nlinarith [hprod]
    have hloglt : Real.log 4 < Real.log ((1 / 4) / (q * (1 - q))) :=
      Real.log_lt_log (by norm_num) h4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hmod1, hcoh1]
    linarith
  have hg1 : ContinuousOn (fun x : ℝ => (1 - x) * q + x / 2) (Set.Icc p₀ 1) := by
    apply ContinuousOn.add
    · exact (continuousOn_const.sub continuousOn_id).mul continuousOn_const
    · exact continuousOn_id.div_const 2
  have hg_half : ContinuousOn (fun x : ℝ => x / 2) (Set.Icc p₀ 1) :=
    continuousOn_id.div_const 2
  have hg_one_half : ContinuousOn (fun x : ℝ => 1 - x / 2) (Set.Icc p₀ 1) :=
    continuousOn_const.sub hg_half
  have hcont_mod : ContinuousOn (fun p : ℝ => jlmsModDefect q p) (Set.Icc p₀ 1) := by
    have hfun : (fun p : ℝ => jlmsModDefect q p) =
        fun p : ℝ => (1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) := rfl
    rw [hfun]
    apply ContinuousOn.mul continuousOn_const
    apply c22_continuousOn_log_comp
    · exact (hg1.mul (continuousOn_const.sub hg1)).div continuousOn_const (fun x _ => hs.ne')
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hp₀_pos hx.1
      have hx1 : x ≤ 1 := hx.2
      exact div_ne_zero (mul_ne_zero (c22_qp_pos hq0 hx0 hx1).ne'
        (c22_one_sub_qp_pos hq1 hx0 hx1).ne') hs.ne'
  have hcont_coh : ContinuousOn (fun p : ℝ => jlmsCoherenceDefect 1 p) (Set.Icc p₀ 1) := by
    have hfun : (fun p : ℝ => jlmsCoherenceDefect 1 p) =
        fun p : ℝ => -((p / 2) * Real.log (p / 2) + (1 - p / 2) * Real.log (1 - p / 2)) := by
      funext p
      rw [c22_coh_one]
      unfold aqecBinaryEntropy
      ring
    rw [hfun]
    apply ContinuousOn.neg
    apply ContinuousOn.add
    · apply ContinuousOn.mul hg_half
      exact c22_continuousOn_log_comp hg_half
        (fun x hx => ne_of_gt (by linarith [hx.1, hp₀_pos] : (0:ℝ) < x / 2))
    · apply ContinuousOn.mul hg_one_half
      exact c22_continuousOn_log_comp hg_one_half
        (fun x hx => ne_of_gt (by linarith [hx.2] : (0:ℝ) < 1 - x / 2))
  have hcont_f : ContinuousOn (fun p : ℝ => jlmsModDefect q p - jlmsCoherenceDefect 1 p)
      (Set.Icc p₀ 1) := hcont_mod.sub hcont_coh
  have hmem : (0:ℝ) ∈ Set.Icc (jlmsModDefect q p₀ - jlmsCoherenceDefect 1 p₀)
      (jlmsModDefect q 1 - jlmsCoherenceDefect 1 1) := ⟨le_of_lt hf₀, le_of_lt hf₁⟩
  obtain ⟨p_c, hp_c_mem, hp_c_eq⟩ := intermediate_value_Icc hp₀_one hcont_f hmem
  have hp_c_pos : 0 < p_c := lt_of_lt_of_le hp₀_pos hp_c_mem.1
  have hp_c_ne_one : p_c ≠ 1 := by
    intro h
    rw [h] at hp_c_eq
    linarith
  have hp_c_lt_one : p_c < 1 := lt_of_le_of_ne hp_c_mem.2 hp_c_ne_one
  have h_eq : jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c := by
    have h := sub_eq_zero.mp hp_c_eq
    linarith [h]
  have hcoh_pos : 0 < jlmsCoherenceDefect 1 p_c := by
    rw [c22_coh_one]
    exact c21_binEnt_pos (by linarith) (by linarith)
  have hfrac : jlmsCoherenceFrac 1 q p_c = 1 / 2 := by
    have hfrac_eq : jlmsCoherenceFrac 1 q p_c =
        jlmsCoherenceDefect 1 p_c / (jlmsCoherenceDefect 1 p_c + jlmsModDefect q p_c) := by
      unfold jlmsCoherenceFrac jlmsTotalDefect
      rw [add_comm (jlmsModDefect q p_c) (jlmsCoherenceDefect 1 p_c)]
    rw [hfrac_eq, ← h_eq]
    rw [show jlmsCoherenceDefect 1 p_c + jlmsCoherenceDefect 1 p_c =
        2 * jlmsCoherenceDefect 1 p_c by ring]
    rw [div_eq_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hcoh_pos.ne')]
    ring
  exact ⟨p_c, hp_c_pos, hp_c_lt_one, h_eq, hfrac⟩

lemma c23_regime2_endpoints {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hprod : q * (1 - q) < 1 / 16) :
    jlmsCoherenceDefect 1 1 < jlmsModDefect q 1 ∧
      ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ jlmsModDefect q p₀ < jlmsCoherenceDefect 1 p₀ := by
  have hq1' : 0 < 1 - q := by linarith
  have hs : 0 < q * (1 - q) := mul_pos hq0 hq1'
  set p₀ : ℝ := min (1 / 2) (2 * Real.exp (-1 / (2 * q * (1 - q)) - 1)) with hp₀_def
  have hp₀_pos : 0 < p₀ := by
    rw [hp₀_def]
    exact lt_min (by norm_num) (by positivity)
  have hp₀_half : p₀ ≤ 1 / 2 := by rw [hp₀_def]; exact min_le_left _ _
  have hp₀_exp : p₀ ≤ 2 * Real.exp (-1 / (2 * q * (1 - q)) - 1) := by
    rw [hp₀_def]; exact min_le_right _ _
  have hp₀_one : p₀ ≤ 1 := by linarith
  have hf₀ : jlmsModDefect q p₀ - jlmsCoherenceDefect 1 p₀ < 0 := by
    have hmod_le : jlmsModDefect q p₀ ≤ p₀ / (4 * (q * (1 - q))) := by
      have h := (c23_mod_eq_and_le hq0 hq1 hp₀_pos hp₀_one).2
      have heq : p₀ * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
          p₀ / (4 * (q * (1 - q))) - p₀ := by field_simp
      rw [heq] at h
      linarith
    have hcoh_gt : p₀ / (4 * (q * (1 - q))) < jlmsCoherenceDefect 1 p₀ := by
      have hbin_eq : aqecBinaryEntropy (p₀ / 2) =
          -((p₀ / 2) * Real.log (p₀ / 2) + (1 - p₀ / 2) * Real.log (1 - p₀ / 2)) := by
        unfold aqecBinaryEntropy
        ring
      have hle_exp : p₀ / 2 ≤ Real.exp (-1 / (2 * (q * (1 - q)))) := by
        have h1 : p₀ / 2 ≤ Real.exp (-1 / (2 * q * (1 - q)) - 1) := by linarith
        have hexp_eq : (-1 / (2 * q * (1 - q)) - 1 : ℝ) = (-1 / (2 * (q * (1 - q)))) - 1 := by ring_nf
        have h2 : Real.exp (-1 / (2 * q * (1 - q)) - 1) ≤
            Real.exp (-1 / (2 * (q * (1 - q)))) := by
          apply Real.exp_le_exp.mpr
          rw [hexp_eq]
          linarith
        linarith
      have hlog_le : Real.log (p₀ / 2) ≤ -1 / (2 * (q * (1 - q))) := by
        rw [Real.log_le_iff_le_exp (by linarith : (0:ℝ) < p₀ / 2)]
        exact hle_exp
      have hterm1 : p₀ / (4 * (q * (1 - q))) ≤ -((p₀ / 2) * Real.log (p₀ / 2)) := by
        calc p₀ / (4 * (q * (1 - q))) = (-(p₀ / 2)) * (-1 / (2 * (q * (1 - q)))) := by
              field_simp
              ring
          _ ≤ (-(p₀ / 2)) * Real.log (p₀ / 2) :=
              mul_le_mul_of_nonpos_left hlog_le (by linarith)
          _ = -((p₀ / 2) * Real.log (p₀ / 2)) := by ring
      have hlogneg : Real.log (1 - p₀ / 2) < 0 :=
        Real.log_neg (by linarith) (by linarith)
      have hterm2 : 0 < -((1 - p₀ / 2) * Real.log (1 - p₀ / 2)) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) hlogneg)
      rw [c22_coh_one, hbin_eq]
      linarith
    linarith
  have hf₁ : 0 < jlmsModDefect q 1 - jlmsCoherenceDefect 1 1 := by
    have hmod1 : jlmsModDefect q 1 = (1 / 2) * Real.log ((1 / 4) / (q * (1 - q))) := by
      have h := (c23_mod_eq_and_le hq0 hq1 (by norm_num) (le_refl 1)).1
      rw [h]
      norm_num
    have hcoh1 : jlmsCoherenceDefect 1 1 = Real.log 2 := by
      rw [c22_coh_one]
      norm_num [c22_binEnt_half]
    have h4 : (4:ℝ) < (1 / 4) / (q * (1 - q)) := by
      rw [lt_div_iff₀ hs]
      nlinarith [hprod]
    have hloglt : Real.log 4 < Real.log ((1 / 4) / (q * (1 - q))) :=
      Real.log_lt_log (by norm_num) h4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hmod1, hcoh1]
    linarith
  refine ⟨by linarith, p₀, hp₀_pos, by linarith, by linarith⟩

lemma c23_log2_bounds : (693 / 1000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6933 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_log54_bounds : (223 / 1000 : ℝ) < Real.log (5 / 4) ∧ Real.log (5 / 4) < 2233 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_log2019_bounds : (512 / 10000 : ℝ) < Real.log (20 / 19) ∧ Real.log (20 / 19) < 514 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (1 / 39 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_log87_bounds : (1334 / 10000 : ℝ) < Real.log (8 / 7) ∧ Real.log (8 / 7) < 1337 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (1 / 15 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_log43_bounds : (2875 / 10000 : ℝ) < Real.log (4 / 3) ∧ Real.log (4 / 3) < 2879 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (1 / 7 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_log85_bounds : (4698 / 10000 : ℝ) < Real.log (8 / 5) ∧ Real.log (8 / 5) < 4702 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (3 / 13 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_log319300_bounds : (613 / 10000 : ℝ) < Real.log (319 / 300) ∧ Real.log (319 / 300) < 615 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (19 / 619 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_log5548_bounds : (1360 / 10000 : ℝ) < Real.log (55 / 48) ∧ Real.log (55 / 48) < 1363 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (7 / 103 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_log2116_bounds : (2718 / 10000 : ℝ) < Real.log (21 / 16) ∧ Real.log (21 / 16) < 2721 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (5 / 37 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma c23_frac_p10 : (85 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 10) ∧
    jlmsCoherenceFrac 1 (3 / 4) (1 / 10) < 88 / 100 := by
  have hlog2 := c23_log2_bounds
  have hlog54 := c23_log54_bounds
  have hlog2019 := c23_log2019_bounds
  have hlog319 := c23_log319300_bounds
  have h20 : Real.log (20 : ℝ) = 4 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (20 : ℝ) = 16 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have e1 : Real.log ((1 / 10 : ℝ) / 2) = -(4 * Real.log 2 + Real.log (5 / 4)) := by
    have e : ((1 / 10 : ℝ) / 2) = (20 : ℝ)⁻¹ := by norm_num
    rw [e, Real.log_inv, h20]
  have e2 : Real.log (1 - (1 / 10 : ℝ) / 2) = -Real.log (20 / 19) := by
    have e : (1 - (1 / 10 : ℝ) / 2) = (20 / 19 : ℝ)⁻¹ := by norm_num
    rw [e, Real.log_inv]
  have hcoh_lo : (19839 / 100000 : ℝ) ≤ jlmsCoherenceDefect 1 (1 / 10) := by
    rw [c22_coh_one]
    unfold aqecBinaryEntropy
    rw [e1, e2]
    linarith [hlog2.1, hlog54.1, hlog2019.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (1 / 10) ≤ 19866 / 100000 := by
    rw [c22_coh_one]
    unfold aqecBinaryEntropy
    rw [e1, e2]
    linarith [hlog2.2, hlog54.2, hlog2019.2]
  have hmod_eq : jlmsModDefect (3 / 4) (1 / 10) = (1 / 2) * Real.log (319 / 300) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (1 / 10 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]
    norm_num
  have hmod_lo : (3065 / 100000 : ℝ) ≤ jlmsModDefect (3 / 4) (1 / 10) := by
    rw [hmod_eq]
    linarith [hlog319.1]
  have hmod_hi : jlmsModDefect (3 / 4) (1 / 10) ≤ 3075 / 100000 := by
    rw [hmod_eq]
    linarith [hlog319.2]
  have hfrac_eq : jlmsCoherenceFrac 1 (3 / 4) (1 / 10) =
      jlmsCoherenceDefect 1 (1 / 10) /
        (jlmsCoherenceDefect 1 (1 / 10) + jlmsModDefect (3 / 4) (1 / 10)) := by
    unfold jlmsCoherenceFrac jlmsTotalDefect
    rw [add_comm (jlmsModDefect (3 / 4) (1 / 10)) (jlmsCoherenceDefect 1 (1 / 10))]
  have hpos : (0 : ℝ) < jlmsCoherenceDefect 1 (1 / 10) + jlmsModDefect (3 / 4) (1 / 10) := by
    linarith [hcoh_lo, hmod_lo]
  constructor
  · rw [hfrac_eq, lt_div_iff₀ hpos]
    linarith [hcoh_lo, hmod_hi]
  · rw [hfrac_eq, div_lt_iff₀ hpos]
    linarith [hcoh_hi, hmod_lo]

lemma c23_frac_p14 : (83 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 4) ∧
    jlmsCoherenceFrac 1 (3 / 4) (1 / 4) < 86 / 100 := by
  have hlog2 := c23_log2_bounds
  have hlog87 := c23_log87_bounds
  have hlog5548 := c23_log5548_bounds
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have e1 : Real.log ((1 / 4 : ℝ) / 2) = -(3 * Real.log 2) := by
    have e : ((1 / 4 : ℝ) / 2) = (8 : ℝ)⁻¹ := by norm_num
    rw [e, Real.log_inv, h8]
  have e2 : Real.log (1 - (1 / 4 : ℝ) / 2) = -Real.log (8 / 7) := by
    have e : (1 - (1 / 4 : ℝ) / 2) = (8 / 7 : ℝ)⁻¹ := by norm_num
    rw [e, Real.log_inv]
  have hcoh_lo : (3766 / 10000 : ℝ) ≤ jlmsCoherenceDefect 1 (1 / 4) := by
    rw [c22_coh_one]
    unfold aqecBinaryEntropy
    rw [e1, e2]
    linarith [hlog2.1, hlog87.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (1 / 4) ≤ 37698 / 100000 := by
    rw [c22_coh_one]
    unfold aqecBinaryEntropy
    rw [e1, e2]
    linarith [hlog2.2, hlog87.2]
  have hmod_eq : jlmsModDefect (3 / 4) (1 / 4) = (1 / 2) * Real.log (55 / 48) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]
    norm_num
  have hmod_lo : (68 / 1000 : ℝ) ≤ jlmsModDefect (3 / 4) (1 / 4) := by
    rw [hmod_eq]
    linarith [hlog5548.1]
  have hmod_hi : jlmsModDefect (3 / 4) (1 / 4) ≤ 6815 / 100000 := by
    rw [hmod_eq]
    linarith [hlog5548.2]
  have hfrac_eq : jlmsCoherenceFrac 1 (3 / 4) (1 / 4) =
      jlmsCoherenceDefect 1 (1 / 4) /
        (jlmsCoherenceDefect 1 (1 / 4) + jlmsModDefect (3 / 4) (1 / 4)) := by
    unfold jlmsCoherenceFrac jlmsTotalDefect
    rw [add_comm (jlmsModDefect (3 / 4) (1 / 4)) (jlmsCoherenceDefect 1 (1 / 4))]
  have hpos : (0 : ℝ) < jlmsCoherenceDefect 1 (1 / 4) + jlmsModDefect (3 / 4) (1 / 4) := by
    linarith [hcoh_lo, hmod_lo]
  constructor
  · rw [hfrac_eq, lt_div_iff₀ hpos]
    linarith [hcoh_lo, hmod_hi]
  · rw [hfrac_eq, div_lt_iff₀ hpos]
    linarith [hcoh_hi, hmod_lo]

lemma c23_frac_p12 : (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 2) ∧
    jlmsCoherenceFrac 1 (3 / 4) (1 / 2) < 85 / 100 := by
  have hlog2 := c23_log2_bounds
  have hlog43 := c23_log43_bounds
  have hlog54 := c23_log54_bounds
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have e1 : Real.log ((1 / 2 : ℝ) / 2) = -(2 * Real.log 2) := by
    have e : ((1 / 2 : ℝ) / 2) = (4 : ℝ)⁻¹ := by norm_num
    rw [e, Real.log_inv, h4]
  have e2 : Real.log (1 - (1 / 2 : ℝ) / 2) = -Real.log (4 / 3) := by
    have e : (1 - (1 / 2 : ℝ) / 2) = (4 / 3 : ℝ)⁻¹ := by norm_num
    rw [e, Real.log_inv]
  have hcoh_lo : (562125 / 1000000 : ℝ) ≤ jlmsCoherenceDefect 1 (1 / 2) := by
    rw [c22_coh_one]
    unfold aqecBinaryEntropy
    rw [e1, e2]
    linarith [hlog2.1, hlog43.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (1 / 2) ≤ 5626 / 10000 := by
    rw [c22_coh_one]
    unfold aqecBinaryEntropy
    rw [e1, e2]
    linarith [hlog2.2, hlog43.2]
  have hmod_eq : jlmsModDefect (3 / 4) (1 / 2) = (1 / 2) * Real.log (5 / 4) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]
    norm_num
  have hmod_lo : (1115 / 10000 : ℝ) ≤ jlmsModDefect (3 / 4) (1 / 2) := by
    rw [hmod_eq]
    linarith [hlog54.1]
  have hmod_hi : jlmsModDefect (3 / 4) (1 / 2) ≤ 11165 / 100000 := by
    rw [hmod_eq]
    linarith [hlog54.2]
  have hfrac_eq : jlmsCoherenceFrac 1 (3 / 4) (1 / 2) =
      jlmsCoherenceDefect 1 (1 / 2) /
        (jlmsCoherenceDefect 1 (1 / 2) + jlmsModDefect (3 / 4) (1 / 2)) := by
    unfold jlmsCoherenceFrac jlmsTotalDefect
    rw [add_comm (jlmsModDefect (3 / 4) (1 / 2)) (jlmsCoherenceDefect 1 (1 / 2))]
  have hpos : (0 : ℝ) < jlmsCoherenceDefect 1 (1 / 2) + jlmsModDefect (3 / 4) (1 / 2) := by
    linarith [hcoh_lo, hmod_lo]
  constructor
  · rw [hfrac_eq, lt_div_iff₀ hpos]
    linarith [hcoh_lo, hmod_hi]
  · rw [hfrac_eq, div_lt_iff₀ hpos]
    linarith [hcoh_hi, hmod_lo]

lemma c23_frac_p34 : (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (3 / 4) ∧
    jlmsCoherenceFrac 1 (3 / 4) (3 / 4) < 84 / 100 := by
  have hlog2 := c23_log2_bounds
  have hlog43 := c23_log43_bounds
  have hlog85 := c23_log85_bounds
  have hlog2116 := c23_log2116_bounds
  have h83 : Real.log (8 / 3 : ℝ) = Real.log 2 + Real.log (4 / 3) := by
    rw [show (8 / 3 : ℝ) = 2 * (4 / 3) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have e1 : Real.log ((3 / 4 : ℝ) / 2) = -(Real.log 2 + Real.log (4 / 3)) := by
    have e : ((3 / 4 : ℝ) / 2) = (8 / 3 : ℝ)⁻¹ := by norm_num
    rw [e, Real.log_inv, h83]
  have e2 : Real.log (1 - (3 / 4 : ℝ) / 2) = -Real.log (8 / 5) := by
    have e : (1 - (3 / 4 : ℝ) / 2) = (8 / 5 : ℝ)⁻¹ := by norm_num
    rw [e, Real.log_inv]
  have hcoh_lo : (66131 / 100000 : ℝ) ≤ jlmsCoherenceDefect 1 (3 / 4) := by
    rw [c22_coh_one]
    unfold aqecBinaryEntropy
    rw [e1, e2]
    linarith [hlog2.1, hlog43.1, hlog85.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (3 / 4) ≤ 66183 / 100000 := by
    rw [c22_coh_one]
    unfold aqecBinaryEntropy
    rw [e1, e2]
    linarith [hlog2.2, hlog43.2, hlog85.2]
  have hmod_eq : jlmsModDefect (3 / 4) (3 / 4) = (1 / 2) * Real.log (21 / 16) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (3 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]
    norm_num
  have hmod_lo : (1359 / 10000 : ℝ) ≤ jlmsModDefect (3 / 4) (3 / 4) := by
    rw [hmod_eq]
    linarith [hlog2116.1]
  have hmod_hi : jlmsModDefect (3 / 4) (3 / 4) ≤ 13605 / 100000 := by
    rw [hmod_eq]
    linarith [hlog2116.2]
  have hfrac_eq : jlmsCoherenceFrac 1 (3 / 4) (3 / 4) =
      jlmsCoherenceDefect 1 (3 / 4) /
        (jlmsCoherenceDefect 1 (3 / 4) + jlmsModDefect (3 / 4) (3 / 4)) := by
    unfold jlmsCoherenceFrac jlmsTotalDefect
    rw [add_comm (jlmsModDefect (3 / 4) (3 / 4)) (jlmsCoherenceDefect 1 (3 / 4))]
  have hpos : (0 : ℝ) < jlmsCoherenceDefect 1 (3 / 4) + jlmsModDefect (3 / 4) (3 / 4) := by
    linarith [hcoh_lo, hmod_lo]
  constructor
  · rw [hfrac_eq, lt_div_iff₀ hpos]
    linarith [hcoh_lo, hmod_hi]
  · rw [hfrac_eq, div_lt_iff₀ hpos]
    linarith [hcoh_hi, hmod_lo]

lemma c23_target_55_core :
    (∀ q p : ℝ, 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
      jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧ (1 / 2 : ℝ) < jlmsCoherenceFrac 1 q p) ∧
    (∀ q : ℝ, 0 < q → q < 1 → q * (1 - q) < 1 / 16 →
      ∃ p_c : ℝ, 0 < p_c ∧ p_c < 1 ∧ jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c ∧
        jlmsCoherenceFrac 1 q p_c = 1 / 2) :=
  ⟨fun _q _p h1 h2 h3 h4 => c23_jlms_regime1 h1 h2 h3 h4,
   fun _q h1 h2 h3 => c23_jlms_regime2 h1 h2 h3⟩

lemma c25_sqrt_bounds {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx : 0 ≤ x := le_trans (sq_nonneg a) (le_of_lt h1)
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  constructor
  · by_contra h
    have hle : Real.sqrt x ≤ a := le_of_not_gt h
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg ha hs)]
  · by_contra h
    have hle : b ≤ Real.sqrt x := le_of_not_gt h
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hs hb)]

lemma c25_posSemidef_zero {m : Type} [Fintype m] [DecidableEq m] :
    (0 : Matrix m m ℂ).PosSemidef := by
  constructor
  · simp [Matrix.IsHermitian]
  · intro x
    simp

lemma c25_posSemidef_sum {ι m : Type} [DecidableEq ι] [Fintype m] [DecidableEq m]
    (s : Finset ι) (f : ι → Matrix m m ℂ) (hf : ∀ i, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  induction s using Finset.induction with
  | empty => simpa using c25_posSemidef_zero (m := m)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a).add ih

lemma c25_kraus_posSemidef {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    (aqecKrausApply K ρ).PosSemidef := by
  unfold aqecKrausApply
  apply c25_posSemidef_sum
  intro a
  have h := Matrix.PosSemidef.conjTranspose_mul_mul_same hρ ((K a)ᴴ)
  simpa [Matrix.conjTranspose_conjTranspose] using h

lemma c25_kraus_density {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (hK : aqecIsCPTP K) (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    (aqecKrausApply K ρ).PosSemidef ∧ (aqecKrausApply K ρ).trace = 1 ∧
      (aqecKrausApply K ρ).IsHermitian := by
  refine ⟨c25_kraus_posSemidef K ρ hρ, ?_, c21_kraus_hermitian K ρ hρ.isHermitian⟩
  have h := (c21_stinespring_kraus_core K hK ρ).2.2.1
  rw [h, hρtr]

lemma c25_stinespring_core {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (hK : aqecIsCPTP K) (ρ : Matrix n n ℂ) :
    aqecIsIsometry (aqecStinespring K) ∧
    aqecPartialTraceB (aqecStinespring K * ρ * (aqecStinespring K)ᴴ) =
      aqecKrausApply K ρ ∧
    (aqecKrausApply K ρ).trace = ρ.trace ∧
    aqecKrausAdjoint K 1 = 1 ∧
    (∀ X : Matrix n n ℂ, ∀ Y : Matrix m m ℂ,
      (aqecKrausApply K X * Y).trace = (X * aqecKrausAdjoint K Y).trace) :=
  c21_stinespring_kraus_core K hK ρ

lemma c28_petz_invSqrt_mul_sqrt {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) :
    petzMatInvSqrt A hA * petzMatSqrt A hA = 1 :=
  c21_petz_invSqrt_mul_sqrt A hA hpos

lemma c28_modDefect_nonneg {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ (1 / 2) * (Real.log ((1 - p) * q + p / 2) +
      Real.log (1 - ((1 - p) * q + p / 2)) - Real.log q - Real.log (1 - q)) := by
  have h := (c14_target_56 (x := q) (r := q) (q := q) (p := p) hq0 hq1 hq0 (le_of_lt hq1) hq0 hq1 hp0 hp1).2.2
  exact h

lemma c28_unitary_conjTranspose_mul_self {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ * (hM.eigenvectorUnitary : Matrix m m ℂ) = 1 := by
  have hmem := (hM.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff'] at hmem
  simpa [Matrix.star_eq_conjTranspose] using hmem

lemma c28_unitary_mul_conjTranspose_self {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix m m ℂ) * (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ = 1 := by
  have hmem := (hM.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff] at hmem
  simpa [Matrix.star_eq_conjTranspose] using hmem

lemma c29_spectral_fn_apply_of_eigenvector {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ) (z : m → ℂ) (μ : ℝ)
    (hz : M *ᵥ z = (μ : ℂ) • z) :
    ((hM.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
      (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ) *ᵥ z = (f μ : ℂ) • z := by
  have hU1 : (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
      (hM.eigenvectorUnitary : Matrix m m ℂ) = 1 :=
    c28_unitary_conjTranspose_mul_self M hM
  have hU2 : (hM.eigenvectorUnitary : Matrix m m ℂ) *
      (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ = 1 :=
    c28_unitary_mul_conjTranspose_self M hM
  have hUM : (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ * M =
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
        (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
    have hspec := hM.spectral_theorem
    have h2 : (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ * M =
        (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
          ((hM.eigenvectorUnitary : Matrix m m ℂ) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
            (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ) :=
      congrArg (fun X => (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ * X) hspec
    rw [h2]
    simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hy_eq : Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *ᵥ
        ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) =
      (μ : ℂ) • ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) := by
    have h1 : ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ * M) *ᵥ z =
        (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
          (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ) *ᵥ z := by
      rw [hUM]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul] at h1
    exact h1.symm
  have hdiag : Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *ᵥ
        ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) =
      (f μ : ℂ) • ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) := by
    ext i
    have hi : (hM.eigenvalues i : ℂ) *
          ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) i =
        (μ : ℂ) * ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) i := by
      have hci := congrFun hy_eq i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hci
      exact hci
    have hcase : (f (hM.eigenvalues i) : ℂ) *
          ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) i =
        (f μ : ℂ) * ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) i := by
      by_cases hμ : hM.eigenvalues i = μ
      · rw [hμ]
      · have hy0 : ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) i = 0 := by
          have hsub : ((hM.eigenvalues i : ℂ) - (μ : ℂ)) *
              ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) i = 0 := by
            rw [sub_mul, hi, sub_self]
          rcases mul_eq_zero.mp hsub with h | h
          · exfalso
            apply hμ
            exact Complex.ofReal_inj.mp (sub_eq_zero.mp h)
          · exact h
        rw [hy0, mul_zero, mul_zero]
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    exact hcase
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]
  have hUy : (hM.eigenvectorUnitary : Matrix m m ℂ) *ᵥ
      ((hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  rw [hUy]

lemma c30_petz_sqrt_sq {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hnn : ∀ i, 0 ≤ hA.eigenvalues i) :
    petzMatSqrt A hA * petzMatSqrt A hA = A := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    c28_unitary_conjTranspose_mul_self A hA
  have hdiag : Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
      Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn i)]
  unfold petzMatSqrt
  calc ((hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
        ((hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ)
      = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
        ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix n n ℂ)) *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by noncomm_ring
    _ = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        rw [hU, ← hdiag]
        noncomm_ring
    _ = A := hA.spectral_theorem.symm

lemma c30_petz_sqrt_mul_invSqrt {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hpos : ∀ i, 0 < hA.eigenvalues i) :
    petzMatSqrt A hA * petzMatInvSqrt A hA = 1 := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    c28_unitary_conjTranspose_mul_self A hA
  have hdiagComm : Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
      Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
      Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  calc petzMatSqrt A hA * petzMatInvSqrt A hA
      = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
        ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix n n ℂ)) *
        Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        unfold petzMatSqrt petzMatInvSqrt
        noncomm_ring
    _ = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        (Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ))) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        have e : (hA.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
            ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hA.eigenvectorUnitary : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ =
            (hA.eigenvectorUnitary : Matrix n n ℂ) *
            (Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ))) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          rw [hU]
          noncomm_ring
        rw [e, hdiagComm]
    _ = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
        ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix n n ℂ)) *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        rw [hU]
        noncomm_ring
    _ = petzMatInvSqrt A hA * petzMatSqrt A hA := by
        unfold petzMatSqrt petzMatInvSqrt
        noncomm_ring
    _ = 1 := c28_petz_invSqrt_mul_sqrt A hA hpos

lemma c30_petz_invSqrt_mul_self_mul_invSqrt {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hpos : ∀ i, 0 < hA.eigenvalues i) :
    petzMatInvSqrt A hA * A * petzMatInvSqrt A hA = 1 := by
  have h1 : petzMatInvSqrt A hA * petzMatSqrt A hA = 1 :=
    c28_petz_invSqrt_mul_sqrt A hA hpos
  have h2 : petzMatSqrt A hA * petzMatInvSqrt A hA = 1 :=
    c30_petz_sqrt_mul_invSqrt A hA hpos
  have hsq : petzMatSqrt A hA * petzMatSqrt A hA = A :=
    c30_petz_sqrt_sq A hA (fun i => le_of_lt (hpos i))
  calc petzMatInvSqrt A hA * A * petzMatInvSqrt A hA
      = petzMatInvSqrt A hA * (petzMatSqrt A hA * petzMatSqrt A hA) *
        petzMatInvSqrt A hA :=
        congrArg (fun X => petzMatInvSqrt A hA * X * petzMatInvSqrt A hA) hsq.symm
    _ = (petzMatInvSqrt A hA * petzMatSqrt A hA) *
        (petzMatSqrt A hA * petzMatInvSqrt A hA) := by noncomm_ring
    _ = 1 := by rw [h1, h2, Matrix.one_mul]

lemma c30_trace_petz_aux {m : Type} [Fintype m] [DecidableEq m]
    (A B X : Matrix m m ℂ) (h : A * B * A = 1) :
    (B * (A * X * A)).trace = X.trace := by
  calc (B * (A * X * A)).trace = ((B * A) * X * A).trace := by
        simp only [Matrix.mul_assoc]
    _ = (A * (B * A) * X).trace := Matrix.trace_mul_cycle _ _ _
    _ = (X * (A * B * A)).trace := by
        rw [Matrix.trace_mul_comm (A * (B * A)) X]
        simp only [Matrix.mul_assoc]
    _ = X.trace := by rw [h, Matrix.mul_one]

lemma c30_petz_part_a {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (hK : aqecIsCPTP K)
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (hσ_nn : ∀ i, 0 ≤ hσ.eigenvalues i)
    (hNσ : (aqecKrausApply K σ).IsHermitian)
    (hNσ_pos : ∀ j, 0 < hNσ.eigenvalues j) (X : Matrix m m ℂ) :
    petzRecoveryMap K σ hσ hNσ (aqecKrausApply K σ) = σ ∧
    (petzRecoveryMap K σ hσ hNσ X).trace = X.trace := by
  have hcore := c25_stinespring_core K hK σ
  have hAdj1 : aqecKrausAdjoint K 1 = 1 := hcore.2.2.2.1
  have hdual := hcore.2.2.2.2
  have hInv : petzMatInvSqrt (aqecKrausApply K σ) hNσ * aqecKrausApply K σ *
      petzMatInvSqrt (aqecKrausApply K σ) hNσ = 1 :=
    c30_petz_invSqrt_mul_self_mul_invSqrt _ hNσ hNσ_pos
  have hSqrtSq : petzMatSqrt σ hσ * petzMatSqrt σ hσ = σ :=
    c30_petz_sqrt_sq σ hσ hσ_nn
  constructor
  · show petzMatSqrt σ hσ * aqecKrausAdjoint K
      (petzMatInvSqrt (aqecKrausApply K σ) hNσ * aqecKrausApply K σ *
      petzMatInvSqrt (aqecKrausApply K σ) hNσ) * petzMatSqrt σ hσ = σ
    rw [hInv, hAdj1]
    simp only [Matrix.mul_one]
    exact hSqrtSq
  · show (petzMatSqrt σ hσ * aqecKrausAdjoint K
      (petzMatInvSqrt (aqecKrausApply K σ) hNσ * X *
      petzMatInvSqrt (aqecKrausApply K σ) hNσ) * petzMatSqrt σ hσ).trace = X.trace
    have htr : (aqecKrausApply K σ * (petzMatInvSqrt (aqecKrausApply K σ) hNσ * X *
        petzMatInvSqrt (aqecKrausApply K σ) hNσ)).trace = X.trace :=
      c30_trace_petz_aux _ _ _ hInv
    calc (petzMatSqrt σ hσ * aqecKrausAdjoint K
          (petzMatInvSqrt (aqecKrausApply K σ) hNσ * X *
          petzMatInvSqrt (aqecKrausApply K σ) hNσ) * petzMatSqrt σ hσ).trace
        = (petzMatSqrt σ hσ * petzMatSqrt σ hσ * aqecKrausAdjoint K
          (petzMatInvSqrt (aqecKrausApply K σ) hNσ * X *
          petzMatInvSqrt (aqecKrausApply K σ) hNσ)).trace :=
          Matrix.trace_mul_cycle _ _ _
      _ = (σ * aqecKrausAdjoint K (petzMatInvSqrt (aqecKrausApply K σ) hNσ * X *
          petzMatInvSqrt (aqecKrausApply K σ) hNσ)).trace := by
          rw [hSqrtSq]
      _ = (aqecKrausApply K σ * (petzMatInvSqrt (aqecKrausApply K σ) hNσ * X *
          petzMatInvSqrt (aqecKrausApply K σ) hNσ)).trace :=
          (hdual σ _).symm
      _ = X.trace := htr

lemma c30_petz_invSqrt_isometry {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (hV : aqecIsIsometry V)
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (_hσ_pos : ∀ i, 0 < hσ.eigenvalues i)
    (hM : (V * σ * Vᴴ).IsHermitian) :
    petzMatInvSqrt (V * σ * Vᴴ) hM * V = V * petzMatInvSqrt σ hσ := by
  have hV1 : Vᴴ * V = 1 := hV
  set U : Matrix n n ℂ := (hσ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU2 : U * Uᴴ = 1 := c28_unitary_mul_conjTranspose_self σ hσ
  have hσU : σ * U = U * Matrix.diagonal (fun i => (hσ.eigenvalues i : ℂ)) := by
    have hspec := hσ.spectral_theorem
    have hU1 : Uᴴ * U = 1 := c28_unitary_conjTranspose_mul_self σ hσ
    calc σ * U = (U * Matrix.diagonal (fun i => (hσ.eigenvalues i : ℂ)) * Uᴴ) * U :=
          congrArg (fun X => X * U) hspec
      _ = U * Matrix.diagonal (fun i => (hσ.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hσ.eigenvalues i : ℂ)) := by
          rw [hU1, Matrix.mul_one]
  have heig : ∀ j, σ *ᵥ (fun k => U k j) =
      (hσ.eigenvalues j : ℂ) • (fun k => U k j) := by
    intro j
    ext k
    have h1 : (σ *ᵥ (fun k => U k j)) k = (σ * U) k j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have h2 : (U * Matrix.diagonal (fun i => (hσ.eigenvalues i : ℂ))) k j =
        (hσ.eigenvalues j : ℂ) * U k j := by
      rw [Matrix.mul_diagonal, mul_comm (U k j) ((hσ.eigenvalues j : ℂ))]
    rw [h1, hσU, h2]
    simp only [Pi.smul_apply, smul_eq_mul]
  have heigM : ∀ j, (V * σ * Vᴴ) *ᵥ (V *ᵥ (fun k => U k j)) =
      (hσ.eigenvalues j : ℂ) • (V *ᵥ (fun k => U k j)) := by
    intro j
    have e : (V * σ * Vᴴ) * V = V * σ := by
      calc (V * σ * Vᴴ) * V = V * σ * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = V * σ := by rw [hV1, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, heig j, Matrix.mulVec_smul]
  have hspecM : ∀ j, petzMatInvSqrt (V * σ * Vᴴ) hM *ᵥ (V *ᵥ (fun k => U k j)) =
      (((Real.sqrt (hσ.eigenvalues j))⁻¹ : ℝ) : ℂ) • (V *ᵥ (fun k => U k j)) := by
    intro j
    have h := c29_spectral_fn_apply_of_eigenvector (V * σ * Vᴴ) hM
      (fun x => (Real.sqrt x)⁻¹) (V *ᵥ (fun k => U k j)) (hσ.eigenvalues j) (heigM j)
    unfold petzMatInvSqrt
    exact h
  have hspecσ : ∀ j, petzMatInvSqrt σ hσ *ᵥ (fun k => U k j) =
      (((Real.sqrt (hσ.eigenvalues j))⁻¹ : ℝ) : ℂ) • (fun k => U k j) := by
    intro j
    have h := c29_spectral_fn_apply_of_eigenvector σ hσ
      (fun x => (Real.sqrt x)⁻¹) (fun k => U k j) (hσ.eigenvalues j) (heig j)
    unfold petzMatInvSqrt
    exact h
  have hcolEq : (petzMatInvSqrt (V * σ * Vᴴ) hM * V) * U =
      (V * petzMatInvSqrt σ hσ) * U := by
    ext k j
    have e1 : ((petzMatInvSqrt (V * σ * Vᴴ) hM * V) * U) k j =
        (petzMatInvSqrt (V * σ * Vᴴ) hM *ᵥ (V *ᵥ (fun k => U k j))) k := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have e2 : ((V * petzMatInvSqrt σ hσ) * U) k j =
        (V *ᵥ (petzMatInvSqrt σ hσ *ᵥ (fun k => U k j))) k := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [e1, e2, hspecM j, hspecσ j, Matrix.mulVec_smul]
  calc petzMatInvSqrt (V * σ * Vᴴ) hM * V
      = (petzMatInvSqrt (V * σ * Vᴴ) hM * V) * U * Uᴴ := by
        rw [Matrix.mul_assoc (petzMatInvSqrt (V * σ * Vᴴ) hM * V) U Uᴴ, hU2, Matrix.mul_one]
    _ = (V * petzMatInvSqrt σ hσ) * U * Uᴴ := by rw [hcolEq]
    _ = V * petzMatInvSqrt σ hσ := by
        rw [Matrix.mul_assoc (V * petzMatInvSqrt σ hσ) U Uᴴ, hU2, Matrix.mul_one]

lemma c30_petz_part_b {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (hV : aqecIsIsometry V)
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (hσ_pos : ∀ i, 0 < hσ.eigenvalues i)
    (hM : (V * σ * Vᴴ).IsHermitian) (ρ : Matrix n n ℂ) :
    petzMatSqrt σ hσ * (Vᴴ * (petzMatInvSqrt (V * σ * Vᴴ) hM * (V * ρ * Vᴴ) *
    petzMatInvSqrt (V * σ * Vᴴ) hM) * V) * petzMatSqrt σ hσ = ρ := by
  have hV1 : Vᴴ * V = 1 := hV
  have hinvV : petzMatInvSqrt (V * σ * Vᴴ) hM * V = V * petzMatInvSqrt σ hσ :=
    c30_petz_invSqrt_isometry V hV σ hσ hσ_pos hM
  have hmid : Vᴴ * petzMatInvSqrt (V * σ * Vᴴ) hM * V = petzMatInvSqrt σ hσ := by
    calc Vᴴ * petzMatInvSqrt (V * σ * Vᴴ) hM * V
        = Vᴴ * (petzMatInvSqrt (V * σ * Vᴴ) hM * V) := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * (V * petzMatInvSqrt σ hσ) := by rw [hinvV]
      _ = petzMatInvSqrt σ hσ := by
          rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
  have h1 : petzMatInvSqrt σ hσ * petzMatSqrt σ hσ = 1 :=
    c28_petz_invSqrt_mul_sqrt σ hσ hσ_pos
  have h2 : petzMatSqrt σ hσ * petzMatInvSqrt σ hσ = 1 :=
    c30_petz_sqrt_mul_invSqrt σ hσ hσ_pos
  calc petzMatSqrt σ hσ * (Vᴴ * (petzMatInvSqrt (V * σ * Vᴴ) hM * (V * ρ * Vᴴ) *
        petzMatInvSqrt (V * σ * Vᴴ) hM) * V) * petzMatSqrt σ hσ
      = petzMatSqrt σ hσ * ((Vᴴ * petzMatInvSqrt (V * σ * Vᴴ) hM * V) * ρ *
        (Vᴴ * petzMatInvSqrt (V * σ * Vᴴ) hM * V)) * petzMatSqrt σ hσ := by
        simp only [Matrix.mul_assoc]
    _ = petzMatSqrt σ hσ * (petzMatInvSqrt σ hσ * ρ *
        petzMatInvSqrt σ hσ) * petzMatSqrt σ hσ := by rw [hmid]
    _ = (petzMatSqrt σ hσ * petzMatInvSqrt σ hσ) * ρ *
        (petzMatInvSqrt σ hσ * petzMatSqrt σ hσ) := by
        simp only [Matrix.mul_assoc]
    _ = ρ := by rw [h2, h1, Matrix.one_mul, Matrix.mul_one]

lemma c30_petz_diag2 (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b)
    (hD : (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).IsHermitian) :
    petzMatSqrt (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) hD =
      Matrix.diagonal ![(Real.sqrt a : ℂ), (Real.sqrt b : ℂ)] ∧
    petzMatInvSqrt (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) hD =
      Matrix.diagonal ![(((Real.sqrt a)⁻¹ : ℝ) : ℂ), (((Real.sqrt b)⁻¹ : ℝ) : ℂ)] := by
  have hz0 : Matrix.diagonal ![(a : ℂ), (b : ℂ)] *ᵥ ![1, 0] =
      (a : ℂ) • ![1, 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne]
  have hz1 : Matrix.diagonal ![(a : ℂ), (b : ℂ)] *ᵥ ![0, 1] =
      (b : ℂ) • ![0, 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne]
  constructor
  · have h0 : petzMatSqrt (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) hD *ᵥ ![1, 0] =
        (Real.sqrt a : ℂ) • ![1, 0] :=
      c29_spectral_fn_apply_of_eigenvector _ hD (fun x => Real.sqrt x) ![1, 0] a hz0
    have h1 : petzMatSqrt (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) hD *ᵥ ![0, 1] =
        (Real.sqrt b : ℂ) • ![0, 1] :=
      c29_spectral_fn_apply_of_eigenvector _ hD (fun x => Real.sqrt x) ![0, 1] b hz1
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using congrFun h0 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using congrFun h1 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using congrFun h0 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using congrFun h1 1
  · have h0 : petzMatInvSqrt (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) hD *ᵥ ![1, 0] =
        (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • ![1, 0] :=
      c29_spectral_fn_apply_of_eigenvector _ hD (fun x => (Real.sqrt x)⁻¹) ![1, 0] a hz0
    have h1 : petzMatInvSqrt (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) hD *ᵥ ![0, 1] =
        (((Real.sqrt b)⁻¹ : ℝ) : ℂ) • ![0, 1] :=
      c29_spectral_fn_apply_of_eigenvector _ hD (fun x => (Real.sqrt x)⁻¹) ![0, 1] b hz1
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using congrFun h0 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using congrFun h1 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using congrFun h0 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using congrFun h1 1

lemma c32_spectral_fn_eq_of_orthonormal_eigenbasis {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ)
    (W : Matrix m m ℂ) (hW : W * Wᴴ = 1) (μ : m → ℝ)
    (heig : ∀ k, M *ᵥ (fun i => W i k) = (μ k : ℂ) • (fun i => W i k)) :
    (hM.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
      (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ =
    W * Matrix.diagonal (fun k => (f (μ k) : ℂ)) * Wᴴ := by
  have hmat : ((hM.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
      (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ) * W =
      W * Matrix.diagonal (fun k => (f (μ k) : ℂ)) := by
    ext i k
    have hi := congrFun (c29_spectral_fn_apply_of_eigenvector M hM f
      (fun i => W i k) (μ k) (heig k)) i
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply] at hi
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hi]
    ring
  simpa [Matrix.mul_assoc, hW] using congrArg (· * Wᴴ) hmat

lemma c32_spectral_trace_eq_of_orthonormal_eigenbasis {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ)
    (W : Matrix m m ℂ) (hW : W * Wᴴ = 1) (μ : m → ℝ)
    (heig : ∀ k, M *ᵥ (fun i => W i k) = (μ k : ℂ) • (fun i => W i k)) :
    (∑ i, f (hM.eigenvalues i)) = ∑ k, f (μ k) := by
  have hspec := c32_spectral_fn_eq_of_orthonormal_eigenbasis M hM f W hW μ heig
  have hdet : IsUnit W.det := by
    have hd := congrArg Matrix.det hW
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact ⟨⟨W.det, Wᴴ.det, hd, by rw [mul_comm]; exact hd⟩, rfl⟩
  have hW2 : Wᴴ * W = 1 := by
    have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv hW
    rw [← hinv]
    exact Matrix.nonsing_inv_mul W hdet
  have hU2 := c28_unitary_conjTranspose_mul_self M hM
  have ht := congrArg Matrix.trace hspec
  simp only [Matrix.trace_mul_cycle, hU2, hW2, Matrix.one_mul, Matrix.trace_diagonal] at ht
  have ht' : ((∑ i, f (hM.eigenvalues i) : ℝ) : ℂ) = ((∑ k, f (μ k) : ℝ) : ℂ) := by
    push_cast
    exact ht
  exact_mod_cast ht'

lemma c33_stinespring_core {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (hK : aqecIsCPTP K) (ρ : Matrix n n ℂ) :
    aqecIsIsometry (aqecStinespring K) ∧
    aqecPartialTraceB (aqecStinespring K * ρ * (aqecStinespring K)ᴴ) =
      aqecKrausApply K ρ ∧
    (aqecKrausApply K ρ).trace = ρ.trace ∧
    aqecKrausAdjoint K 1 = 1 ∧
    (∀ X : Matrix n n ℂ, ∀ Y : Matrix m m ℂ,
      (aqecKrausApply K X * Y).trace = (X * aqecKrausAdjoint K Y).trace) :=
  c25_stinespring_core K hK ρ

lemma c33_kraus_density {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (hK : aqecIsCPTP K) (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    (aqecKrausApply K ρ).PosSemidef ∧ (aqecKrausApply K ρ).trace = 1 ∧
      (aqecKrausApply K ρ).IsHermitian :=
  c25_kraus_density K hK ρ hρ hρtr

lemma c33_petz_part_a {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (hK : aqecIsCPTP K)
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (hσ_nn : ∀ i, 0 ≤ hσ.eigenvalues i)
    (hNσ : (aqecKrausApply K σ).IsHermitian)
    (hNσ_pos : ∀ j, 0 < hNσ.eigenvalues j) (X : Matrix m m ℂ) :
    petzRecoveryMap K σ hσ hNσ (aqecKrausApply K σ) = σ ∧
    (petzRecoveryMap K σ hσ hNσ X).trace = X.trace :=
  c30_petz_part_a K hK σ hσ hσ_nn hNσ hNσ_pos X

lemma c33_petz_part_b {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (hV : aqecIsIsometry V)
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (hσ_pos : ∀ i, 0 < hσ.eigenvalues i)
    (hM : (V * σ * Vᴴ).IsHermitian) (ρ : Matrix n n ℂ) :
    petzMatSqrt σ hσ * (Vᴴ * (petzMatInvSqrt (V * σ * Vᴴ) hM * (V * ρ * Vᴴ) *
    petzMatInvSqrt (V * σ * Vᴴ) hM) * V) * petzMatSqrt σ hσ = ρ :=
  c30_petz_part_b V hV σ hσ hσ_pos hM ρ

lemma c34_diagRef_eq (q : ℝ) :
    aqecDiagRef q = Matrix.diagonal ![(q : ℂ), ((1 - q : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aqecDiagRef]

lemma c34_coh_eq (r : ℝ) :
    aqecCohState r =
      !![((1 / 2 : ℝ) : ℂ), ((r / 2 : ℝ) : ℂ);
        ((r / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aqecCohState]

lemma c34_dephase_coh (r p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    aqecDephaseChannel p (aqecCohState r) = aqecCohState ((1 - p) * r) := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  have h2 : (0 : ℝ) ≤ p := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecDephaseChannel, aqecKrausApply, aqecDephaseKraus, aqecCohState,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Real.mul_self_sqrt h1, Real.mul_self_sqrt h2, Real.sq_sqrt h1, Real.sq_sqrt h2] <;>
    ring

lemma c34_dephase_diag (q p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    aqecDephaseChannel p (aqecDiagRef q) = aqecDiagRef q := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  have h2 : (0 : ℝ) ≤ p := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecDephaseChannel, aqecKrausApply, aqecDephaseKraus, aqecDiagRef,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Real.mul_self_sqrt h1, Real.mul_self_sqrt h2, Real.sq_sqrt h1, Real.sq_sqrt h2] <;>
    ring

lemma c34_depol_coh (r p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    aqecDepolChannel p (aqecCohState r) = aqecCohState ((1 - p) * r) := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  have h2 : (0 : ℝ) ≤ p := by linarith
  have h3 : (0 : ℝ) ≤ 1 - 3 * p / 4 := by linarith
  have h4 : (0 : ℝ) ≤ p / 4 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecDepolChannel, aqecMaxMixed, aqecCohState,
      Real.mul_self_sqrt h1, Real.mul_self_sqrt h2, Real.mul_self_sqrt h3,
      Real.mul_self_sqrt h4, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3,
      Real.sq_sqrt h4] <;>
    push_cast <;>
    ring

lemma c34_depol_diag (q p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    aqecDepolChannel p (aqecDiagRef q) = aqecDiagRef ((1 - p) * q + p / 2) := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  have h2 : (0 : ℝ) ≤ p := by linarith
  have h3 : (0 : ℝ) ≤ 1 - 3 * p / 4 := by linarith
  have h4 : (0 : ℝ) ≤ p / 4 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecDepolChannel, aqecMaxMixed, aqecDiagRef,
      Real.mul_self_sqrt h1, Real.mul_self_sqrt h2, Real.mul_self_sqrt h3,
      Real.mul_self_sqrt h4, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3,
      Real.sq_sqrt h4] <;>
    push_cast <;>
    ring

lemma c34_dephase_cptp (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    aqecIsCPTP (aqecDephaseKraus p) := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  have h2 : (0 : ℝ) ≤ p := by linarith
  have h5 : (0 : ℝ) ≤ 1 + p * (-1 / 2) := by linarith
  have h6 : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
  have h7 : (0 : ℝ) ≤ p / 2 := by linarith
  ext i j
  have h5' : (0 : ℝ) ≤ 1 - p / 2 := by linarith
  have h6' : (0 : ℝ) ≤ 2 := by norm_num
  fin_cases i <;> fin_cases j <;>
    simp [aqecIsCPTP, aqecDephaseKraus, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, Real.mul_self_sqrt h1, Real.mul_self_sqrt h2,
      Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h5, Real.sq_sqrt h6,
      Real.sq_sqrt h7] <;>
    simp [div_mul_div_comm, Real.mul_self_sqrt h5', Real.mul_self_sqrt h2,
      Real.mul_self_sqrt h6', Real.sq_sqrt h5', Real.sq_sqrt h2,
      Real.sq_sqrt h6'] <;>
    push_cast <;>
    ring

lemma c34_noncomm (r q : ℝ) (hr0 : 0 < r) (hqn : q ≠ 1 / 2) :
    aqecCohState r * aqecDiagRef q ≠ aqecDiagRef q * aqecCohState r := by
  intro h
  have e1 : (aqecCohState r * aqecDiagRef q) 0 1 =
      ((r * (1 - q) / 2 : ℝ) : ℂ) := by
    simp only [aqecCohState, aqecDiagRef, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const]
    push_cast
    ring
  have e2 : (aqecDiagRef q * aqecCohState r) 0 1 =
      ((r * q / 2 : ℝ) : ℂ) := by
    simp only [aqecCohState, aqecDiagRef, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const]
    push_cast
    ring
  have h01 := congrFun (congrFun h 0) 1
  rw [e1, e2] at h01
  have hreal : r * (1 - q) / 2 = r * q / 2 := by exact_mod_cast h01
  have h3 : r * (1 - 2 * q) = 0 := by linarith [hreal]
  have h4 : 1 - 2 * q = 0 := by
    rcases mul_eq_zero.mp h3 with h5 | h5
    · linarith [hr0]
    · exact h5
  apply hqn
  linarith [h4]

lemma c35_diag_hermitian (q : ℝ) : (aqecDiagRef q).IsHermitian := by
  rw [c34_diagRef_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply]

lemma c42_mod_nonneg {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 ≤ jlmsModDefect q p := by
  have h := c28_modDefect_nonneg hq0 hq1 hp0 hp1
  have hqp0 : 0 < (1 - p) * q + p / 2 := by
    have hnn : 0 ≤ (1 - p) * q := mul_nonneg (by linarith) (le_of_lt hq0)
    linarith
  have hge : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have hqp1 : (1 - p) * q + p / 2 < 1 := by nlinarith
  have h1 : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have h2 : 0 < ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) :=
    mul_pos hqp0 (by linarith)
  show 0 ≤ 1 / 2 * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q)))
  rw [Real.log_div (ne_of_gt h2) (ne_of_gt h1),
    Real.log_mul (ne_of_gt hqp0) (ne_of_gt (by linarith : (0 : ℝ) < 1 - ((1 - p) * q + p / 2))),
    Real.log_mul (ne_of_gt hq0) (ne_of_gt (by linarith : (0 : ℝ) < 1 - q))]
  linarith [h]

lemma c42_frobDistSq_pos {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : A ≠ B) :
    0 < aqecFrobDistSq A B := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ B i j := by
    by_contra hc
    push Not at hc
    exact h (Matrix.ext hc)
  unfold aqecFrobDistSq
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) ?_
  exact ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr (sub_ne_zero.mpr hij)⟩⟩

lemma c44_coherence_pos (r p : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < jlmsCoherenceDefect r p := by
  have hx0 : 0 < p / 2 := by linarith
  have hx1 : p / 2 < 1 := by linarith
  exact (c14_binEnt_pos_and_coherence_pos hx0 hx1 hr0 hr1 hp0 hp1).2

lemma c44_mod_nonneg_all (q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ jlmsModDefect q p :=
  c42_mod_nonneg hq0 hq1 hp0 hp1

lemma c45_rank1_quad {n : Type*} [Fintype n] (u v : n → ℂ) :
    ∑ k : n, ∑ l : n, star (v k) * (u k * star (u l)) * v l =
      (Complex.normSq (∑ k : n, star (u k) * v k) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [map_sum, map_mul, starRingEnd_apply, star_star]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma c47_orthonormal_sum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (i j : n) :
    ∑ k : n, star (hρ.eigenvectorBasis i k) * hρ.eigenvectorBasis j k =
      if i = j then (1 : ℂ) else 0 := by
  have h := orthonormal_iff_ite.mp hρ.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [dotProduct, Pi.star_apply] at h
  calc (∑ k : n, star (hρ.eigenvectorBasis i k) * hρ.eigenvectorBasis j k)
      = ∑ k : n, hρ.eigenvectorBasis j k * star (hρ.eigenvectorBasis i k) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = if i = j then (1 : ℂ) else 0 := h

lemma c47_complete_sum {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (k l : n) :
    ∑ i : n, hσ.eigenvectorBasis i k * star (hσ.eigenvectorBasis i l) =
      if k = l then (1 : ℂ) else 0 := by
  have h := hσ.eigenvectorBasis.sum_inner_mul_inner
    (EuclideanSpace.single k (1 : ℂ)) (EuclideanSpace.single l (1 : ℂ))
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, one_mul] at h
  simpa [eq_comm] using h

lemma c47_eig_entry {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (i k : n) :
    ∑ t : n, ρ k t * hρ.eigenvectorBasis i t =
      (hρ.eigenvalues i : ℂ) * hρ.eigenvectorBasis i k := by
  have h := hρ.mulVec_eigenvectorBasis i
  have hk := congrFun h k
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at hk
  exact hk

lemma c47_entry {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (k l : n) :
    ρ k l = ∑ i : n, (hρ.eigenvalues i : ℂ) *
      (hρ.eigenvectorBasis i k * star (hρ.eigenvectorBasis i l)) := by
  calc ρ k l = ∑ t : n, ρ k t * (if t = l then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro t _ ht
          simp [ht]
        · intro hl
          exact absurd (Finset.mem_univ l) hl
    _ = ∑ t : n, ρ k t * (∑ i : n, hρ.eigenvectorBasis i t *
          star (hρ.eigenvectorBasis i l)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [c47_complete_sum ρ hρ t l]
    _ = ∑ t : n, ∑ i : n, ρ k t * (hρ.eigenvectorBasis i t *
          star (hρ.eigenvectorBasis i l)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
    _ = ∑ i : n, ∑ t : n, ρ k t * (hρ.eigenvectorBasis i t *
          star (hρ.eigenvectorBasis i l)) := Finset.sum_comm
    _ = ∑ i : n, (∑ t : n, ρ k t * hρ.eigenvectorBasis i t) *
          star (hρ.eigenvectorBasis i l) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ = ∑ i : n, (hρ.eigenvalues i : ℂ) *
          (hρ.eigenvectorBasis i k * star (hρ.eigenvectorBasis i l)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [c47_eig_entry ρ hρ i k]
        ring

lemma c47_hermitian_quad_re {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (v : n → ℂ) :
    (∑ k : n, ∑ l : n, star (v k) * ρ k l * v l).re =
      ∑ i : n, hρ.eigenvalues i *
        Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) * v k) := by
  have hcomplex : (∑ k : n, ∑ l : n, star (v k) * ρ k l * v l) =
      ∑ i : n, (hρ.eigenvalues i : ℂ) *
        (Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) * v k) : ℂ) := by
    calc (∑ k : n, ∑ l : n, star (v k) * ρ k l * v l)
        = ∑ k : n, ∑ l : n, ∑ i : n, star (v k) *
            ((hρ.eigenvalues i : ℂ) *
              (hρ.eigenvectorBasis i k * star (hρ.eigenvectorBasis i l))) * v l := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [c47_entry ρ hρ k l]
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k : n, ∑ i : n, ∑ l : n, star (v k) *
            ((hρ.eigenvalues i : ℂ) *
              (hρ.eigenvectorBasis i k * star (hρ.eigenvectorBasis i l))) * v l := by
          apply Finset.sum_congr rfl
          intro k _
          exact Finset.sum_comm
      _ = ∑ i : n, ∑ k : n, ∑ l : n, star (v k) *
            ((hρ.eigenvalues i : ℂ) *
              (hρ.eigenvectorBasis i k * star (hρ.eigenvectorBasis i l))) * v l :=
          Finset.sum_comm
      _ = ∑ i : n, (hρ.eigenvalues i : ℂ) *
            (∑ k : n, ∑ l : n, star (v k) *
              (hρ.eigenvectorBasis i k * star (hρ.eigenvectorBasis i l)) * v l) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
      _ = ∑ i : n, (hρ.eigenvalues i : ℂ) *
            (Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) * v k) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [c45_rank1_quad]
  rw [hcomplex]
  simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma c47_normSq_eq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i j : n) :
    (Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
      hσ.eigenvectorBasis j k) : ℂ) =
    ∑ k : n, ∑ l : n, star (hρ.eigenvectorBasis i k) *
      (hσ.eigenvectorBasis j k * star (hσ.eigenvectorBasis j l)) *
      hρ.eigenvectorBasis i l := by
  have h1 := c45_rank1_quad (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)
  have hconj : (∑ k : n, star (hσ.eigenvectorBasis j k) * hρ.eigenvectorBasis i k) =
      star (∑ k : n, star (hρ.eigenvectorBasis i k) * hσ.eigenvectorBasis j k) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [star_mul', star_star, mul_comm]
  have hnorm : Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
        hσ.eigenvectorBasis j k) =
      Complex.normSq (∑ k : n, star (hσ.eigenvectorBasis j k) *
        hρ.eigenvectorBasis i k) := by
    rw [hconj]
    simp only [Complex.star_def, Complex.normSq_conj]
  rw [h1]
  exact_mod_cast hnorm

lemma c47_parseval_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i : n) :
    ∑ j : n, Complex.normSq
      (∑ k : n, star (hρ.eigenvectorBasis i k) * hσ.eigenvectorBasis j k) = 1 := by
  have hC : (∑ j : n, (Complex.normSq
        (∑ k : n, star (hρ.eigenvectorBasis i k) * hσ.eigenvectorBasis j k) : ℂ)) = 1 := by
    calc (∑ j : n, (Complex.normSq
          (∑ k : n, star (hρ.eigenvectorBasis i k) * hσ.eigenvectorBasis j k) : ℂ))
        = ∑ j : n, ∑ k : n, ∑ l : n, star (hρ.eigenvectorBasis i k) *
            (hσ.eigenvectorBasis j k * star (hσ.eigenvectorBasis j l)) *
            hρ.eigenvectorBasis i l := by
          apply Finset.sum_congr rfl
          intro j _
          exact c47_normSq_eq ρ σ hρ hσ i j
      _ = ∑ k : n, ∑ j : n, ∑ l : n, star (hρ.eigenvectorBasis i k) *
            (hσ.eigenvectorBasis j k * star (hσ.eigenvectorBasis j l)) *
            hρ.eigenvectorBasis i l := Finset.sum_comm
      _ = ∑ k : n, ∑ l : n, ∑ j : n, star (hρ.eigenvectorBasis i k) *
            (hσ.eigenvectorBasis j k * star (hσ.eigenvectorBasis j l)) *
            hρ.eigenvectorBasis i l := by
          apply Finset.sum_congr rfl
          intro k _
          exact Finset.sum_comm
      _ = ∑ k : n, ∑ l : n, star (hρ.eigenvectorBasis i k) * hρ.eigenvectorBasis i l *
            (∑ j : n, hσ.eigenvectorBasis j k * star (hσ.eigenvectorBasis j l)) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ k : n, ∑ l : n, star (hρ.eigenvectorBasis i k) * hρ.eigenvectorBasis i l *
            (if k = l then (1 : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [c47_complete_sum σ hσ k l]
      _ = ∑ k : n, star (hρ.eigenvectorBasis i k) * hρ.eigenvectorBasis i k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk
            have hkl : k ≠ l := fun h => hlk h.symm
            simp [hkl]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
      _ = 1 := by
          have h := c47_orthonormal_sum ρ hρ i i
          simp only [ite_true] at h
          exact h
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
  exact hre

lemma c47_first_sum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (∑ i : n, ∑ j : n, hρ.eigenvalues i *
      Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
        hσ.eigenvectorBasis j k) * Real.log (hρ.eigenvalues i)) =
    ∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) := by
  apply Finset.sum_congr rfl
  intro i _
  have hterm : (∑ j : n, hρ.eigenvalues i *
      Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
        hσ.eigenvectorBasis j k) * Real.log (hρ.eigenvalues i)) =
      (hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) *
      (∑ j : n, Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
        hσ.eigenvectorBasis j k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hterm, c47_parseval_eigenbasis ρ σ hρ hσ i, mul_one]

lemma c47_second_sum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (∑ i : n, ∑ j : n, hρ.eigenvalues i *
      Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
        hσ.eigenvectorBasis j k) * Real.log (hσ.eigenvalues j)) =
    ∑ j : n, Real.log (hσ.eigenvalues j) * (∑ i : n, hρ.eigenvalues i *
      Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
        hσ.eigenvectorBasis j k)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma c47_modEnergy_eq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    aqecModEnergy ρ σ hσ =
    -∑ j : n, Real.log (hσ.eigenvalues j) * (∑ i : n, hρ.eigenvalues i *
      Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
        hσ.eigenvectorBasis j k)) := by
  simp only [aqecModEnergy, c47_hermitian_quad_re ρ hρ]

lemma c47_vn_eq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    aqecVnEntropy ρ hρ = -∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) := by
  simp only [aqecVnEntropy]

lemma c47_qrel_eq_mod_sub_vn {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    aqecQRelEntropy ρ σ hρ hσ = aqecModEnergy ρ σ hσ - aqecVnEntropy ρ hρ := by
  calc aqecQRelEntropy ρ σ hρ hσ
      = ∑ i : n, ∑ j : n, (hρ.eigenvalues i *
          Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
            hσ.eigenvectorBasis j k) * Real.log (hρ.eigenvalues i) -
          hρ.eigenvalues i *
          Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
            hσ.eigenvectorBasis j k) * Real.log (hσ.eigenvalues j)) := by
        unfold aqecQRelEntropy
        rw [← c47_first_sum ρ σ hρ hσ]
        simp only [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = (∑ i : n, ∑ j : n, hρ.eigenvalues i *
          Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
            hσ.eigenvectorBasis j k) * Real.log (hρ.eigenvalues i)) -
          (∑ i : n, ∑ j : n, hρ.eigenvalues i *
          Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
            hσ.eigenvectorBasis j k) * Real.log (hσ.eigenvalues j)) := by
        simp only [Finset.sum_sub_distrib]
    _ = (∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) -
          (∑ j : n, Real.log (hσ.eigenvalues j) * (∑ i : n, hρ.eigenvalues i *
            Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) *
              hσ.eigenvectorBasis j k))) := by
        rw [c47_first_sum ρ σ hρ hσ, c47_second_sum ρ σ hρ hσ]
    _ = aqecModEnergy ρ σ hσ - aqecVnEntropy ρ hρ := by
        rw [c47_modEnergy_eq ρ σ hρ hσ, c47_vn_eq ρ hρ]
        ring

lemma c47_diag_density (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    aqecIsDensityMatrix (aqecDiagRef q) := by
  have hherm : (aqecDiagRef q).IsHermitian := by
    rw [c34_diagRef_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, Matrix.diagonal]
  have hpsd : (aqecDiagRef q).PosSemidef := by
    refine ⟨hherm, fun x => ?_⟩
    have h1 : (x.sum fun i xi => x.sum fun j xj => star xi * aqecDiagRef q i j * xj) =
        ∑ i : Fin 2, ∑ j : Fin 2, star (x i) * aqecDiagRef q i j * x j := by
      simp [Finsupp.sum_fintype]
    have hquad : (∑ i : Fin 2, ∑ j : Fin 2, star (x i) * aqecDiagRef q i j * x j) =
        ((q * Complex.normSq (x 0) + (1 - q) * Complex.normSq (x 1) : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [Fin.sum_univ_two, c34_diagRef_eq, Matrix.diagonal, Complex.normSq,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;>
        ring
    rw [h1, hquad]
    have hr : (0 : ℝ) ≤ q * Complex.normSq (x 0) + (1 - q) * Complex.normSq (x 1) :=
      add_nonneg (mul_nonneg hq0 (Complex.normSq_nonneg _))
        (mul_nonneg (by linarith) (Complex.normSq_nonneg _))
    exact_mod_cast hr
  have htr : (aqecDiagRef q).trace = 1 := by
    rw [c34_diagRef_eq]
    simp [Matrix.trace, Fin.sum_univ_two]
  unfold aqecIsDensityMatrix
  tauto

lemma c47_coh_density (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    aqecIsDensityMatrix (aqecCohState s) := by
  have hherm : (aqecCohState s).IsHermitian := by
    rw [c34_coh_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have hpsd : (aqecCohState s).PosSemidef := by
    refine ⟨hherm, fun x => ?_⟩
    have h1 : (x.sum fun i xi => x.sum fun j xj => star xi * aqecCohState s i j * xj) =
        ∑ i : Fin 2, ∑ j : Fin 2, star (x i) * aqecCohState s i j * x j := by
      simp [Finsupp.sum_fintype]
    have hquad : (∑ i : Fin 2, ∑ j : Fin 2, star (x i) * aqecCohState s i j * x j) =
        (((1 / 2) * (Complex.normSq (x 0) + Complex.normSq (x 1)) +
          s * (star (x 0) * x 1).re : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [Fin.sum_univ_two, c34_coh_eq, Complex.normSq,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;>
        ring
    rw [h1, hquad]
    have hr : (0 : ℝ) ≤ (1 / 2) * (Complex.normSq (x 0) + Complex.normSq (x 1)) +
        s * (star (x 0) * x 1).re := by
      have e1 : Complex.normSq (x 0) = (x 0).re * (x 0).re + (x 0).im * (x 0).im := by
        simp [Complex.normSq]
      have e2 : Complex.normSq (x 1) = (x 1).re * (x 1).re + (x 1).im * (x 1).im := by
        simp [Complex.normSq]
      have e3 : (star (x 0) * x 1).re = (x 0).re * (x 1).re + (x 0).im * (x 1).im := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
      rw [e1, e2, e3]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + s by linarith)
          (sq_nonneg ((x 0).re + (x 1).re)),
        mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith)
          (sq_nonneg ((x 0).re - (x 1).re)),
        mul_nonneg (show (0 : ℝ) ≤ 1 + s by linarith)
          (sq_nonneg ((x 0).im + (x 1).im)),
        mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith)
          (sq_nonneg ((x 0).im - (x 1).im))]
    exact_mod_cast hr
  have htr : (aqecCohState s).trace = 1 := by
    rw [c34_coh_eq]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  unfold aqecIsDensityMatrix
  tauto

lemma c47_modEnergy_coh_diag {s q : ℝ} (_hq0 : 0 < q) (_hq1 : q < 1)
    (hσ : (aqecDiagRef q).IsHermitian) :
    aqecModEnergy (aqecCohState s) (aqecDiagRef q) hσ =
      -(1 / 2) * (Real.log q + Real.log (1 - q)) := by
  have heig0 : ∀ j, (q : ℂ) * hσ.eigenvectorBasis j 0 =
      (hσ.eigenvalues j : ℂ) * hσ.eigenvectorBasis j 0 := by
    intro j
    have h := c47_eig_entry (aqecDiagRef q) hσ j 0
    simpa [c34_diagRef_eq, Fin.sum_univ_two] using h
  have heig1 : ∀ j, (((1 - q : ℝ)) : ℂ) * hσ.eigenvectorBasis j 1 =
      (hσ.eigenvalues j : ℂ) * hσ.eigenvectorBasis j 1 := by
    intro j
    have h := c47_eig_entry (aqecDiagRef q) hσ j 1
    simpa [c34_diagRef_eq, Fin.sum_univ_two] using h
  have hnorm : ∀ j, Complex.normSq (hσ.eigenvectorBasis j 0) +
      Complex.normSq (hσ.eigenvectorBasis j 1) = 1 := by
    intro j
    have h := c47_orthonormal_sum (aqecDiagRef q) hσ j j
    simp only [ite_true] at h
    have hre := congrArg Complex.re h
    simp only [Fin.sum_univ_two, Complex.add_re, Complex.one_re] at hre
    have e : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
      intro z
      simp [← Complex.normSq_eq_conj_mul_self]
    rw [e, e] at hre
    exact hre
  have hquad : ∀ j, (∑ k : Fin 2, ∑ l : Fin 2, star (hσ.eigenvectorBasis j k) *
        aqecCohState s k l * hσ.eigenvectorBasis j l).re =
      (1 / 2) * (Complex.normSq (hσ.eigenvectorBasis j 0) +
        Complex.normSq (hσ.eigenvectorBasis j 1)) +
        s * (star (hσ.eigenvectorBasis j 0) * hσ.eigenvectorBasis j 1).re := by
    intro j
    simp [Fin.sum_univ_two, c34_coh_eq, Complex.normSq, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im] <;> ring
  have hmod : aqecModEnergy (aqecCohState s) (aqecDiagRef q) hσ =
      -∑ j : Fin 2, Real.log (hσ.eigenvalues j) *
        (∑ k : Fin 2, ∑ l : Fin 2, star (hσ.eigenvectorBasis j k) *
          aqecCohState s k l * hσ.eigenvectorBasis j l).re := by
    simp only [aqecModEnergy]
  by_cases hq : q = 1 / 2
  · have hμ : ∀ j, hσ.eigenvalues j = 1 / 2 := by
      intro j
      by_cases hv0 : hσ.eigenvectorBasis j 0 = 0
      · have hv1 : hσ.eigenvectorBasis j 1 ≠ 0 := by
          intro hv1
          have hnn := hnorm j
          simp [hv0, hv1] at hnn
        have h1 := heig1 j
        have hcast : (((1 - q : ℝ)) : ℂ) = (hσ.eigenvalues j : ℂ) :=
          mul_right_cancel₀ hv1 h1
        have h2 : (1 : ℝ) - q = hσ.eigenvalues j := by exact_mod_cast hcast
        linarith [h2, hq]
      · have h0 := heig0 j
        have hcast : ((q : ℝ) : ℂ) = (hσ.eigenvalues j : ℂ) :=
          mul_right_cancel₀ hv0 h0
        have h2 : q = hσ.eigenvalues j := by exact_mod_cast hcast
        linarith [h2, hq]
    have hre0 : (star (hσ.eigenvectorBasis 0 0) * hσ.eigenvectorBasis 0 1).re +
        (star (hσ.eigenvectorBasis 1 0) * hσ.eigenvectorBasis 1 1).re = 0 := by
      have h := c47_complete_sum (aqecDiagRef q) hσ 0 1
      simp only [Fin.sum_univ_two] at h
      simp at h
      have h2 := congrArg Complex.re h
      simp only [Complex.add_re, Complex.zero_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.star_def] at h2 ⊢
      linarith [h2]
    have hquadsum : (∑ k : Fin 2, ∑ l : Fin 2, star (hσ.eigenvectorBasis 0 k) *
          aqecCohState s k l * hσ.eigenvectorBasis 0 l).re +
        (∑ k : Fin 2, ∑ l : Fin 2, star (hσ.eigenvectorBasis 1 k) *
          aqecCohState s k l * hσ.eigenvectorBasis 1 l).re = 1 := by
      rw [hquad 0, hquad 1, hnorm 0, hnorm 1]
      linear_combination s * hre0
    rw [hmod, Fin.sum_univ_two, hμ 0, hμ 1]
    have hlogq : Real.log q = Real.log (1 / 2) := by rw [hq]
    have hlog1q : Real.log (1 - q) = Real.log (1 / 2) := by
      have h1q : (1 : ℝ) - q = 1 / 2 := by linarith [hq]
      rw [h1q]
    rw [hlogq, hlog1q]
    linear_combination (-Real.log (1 / 2)) * hquadsum
  · have hsupport : ∀ j, hσ.eigenvectorBasis j 0 = 0 ∨
        hσ.eigenvectorBasis j 1 = 0 := by
      intro j
      by_contra hcon
      push Not at hcon
      obtain ⟨hv0, hv1⟩ := hcon
      have hμ0 : hσ.eigenvalues j = q := by
        have hcast : (q : ℂ) = (hσ.eigenvalues j : ℂ) :=
          mul_right_cancel₀ hv0 (heig0 j)
        have h2 : q = hσ.eigenvalues j := by exact_mod_cast hcast
        exact h2.symm
      have hμ1 : hσ.eigenvalues j = 1 - q := by
        have hcast : (((1 - q : ℝ)) : ℂ) = (hσ.eigenvalues j : ℂ) :=
          mul_right_cancel₀ hv1 (heig1 j)
        have h2 : (1 : ℝ) - q = hσ.eigenvalues j := by exact_mod_cast hcast
        exact h2.symm
      apply hq
      linarith [hμ0, hμ1]
    have hμmem : ∀ j, hσ.eigenvalues j = q ∨ hσ.eigenvalues j = 1 - q := by
      intro j
      rcases hsupport j with hv0 | hv1
      · right
        have hv1' : hσ.eigenvectorBasis j 1 ≠ 0 := by
          intro hv1'
          have hnn := hnorm j
          simp [hv0, hv1'] at hnn
        have hcast : (((1 - q : ℝ)) : ℂ) = (hσ.eigenvalues j : ℂ) :=
          mul_right_cancel₀ hv1' (heig1 j)
        have h2 : (1 : ℝ) - q = hσ.eigenvalues j := by exact_mod_cast hcast
        exact h2.symm
      · left
        have hv0' : hσ.eigenvectorBasis j 0 ≠ 0 := by
          intro hv0'
          have hnn := hnorm j
          simp [hv0', hv1] at hnn
        have hcast : (q : ℂ) = (hσ.eigenvalues j : ℂ) :=
          mul_right_cancel₀ hv0' (heig0 j)
        have h2 : q = hσ.eigenvalues j := by exact_mod_cast hcast
        exact h2.symm
    have hμne : hσ.eigenvalues 0 ≠ hσ.eigenvalues 1 := by
      intro heq
      rcases hμmem 0 with h0 | h0
      · have hv1 : ∀ j, hσ.eigenvectorBasis j 1 = 0 := by
          intro j
          have hμj : hσ.eigenvalues j = q := by
            rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
            · exact h0
            · exact heq.symm.trans h0
          have h1 := heig1 j
          rw [hμj] at h1
          by_contra hv
          have hcast : (((1 - q : ℝ)) : ℂ) = (q : ℂ) :=
            mul_right_cancel₀ hv h1
          have h2 : (1 : ℝ) - q = q := by exact_mod_cast hcast
          apply hq
          linarith
        have hcomp := c47_complete_sum (aqecDiagRef q) hσ 1 1
        simp [hv1] at hcomp
      · have hv0 : ∀ j, hσ.eigenvectorBasis j 0 = 0 := by
          intro j
          have hμj : hσ.eigenvalues j = 1 - q := by
            rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
            · exact h0
            · exact heq.symm.trans h0
          have h1 := heig0 j
          rw [hμj] at h1
          by_contra hv
          have hcast : (q : ℂ) = (((1 - q : ℝ)) : ℂ) :=
            mul_right_cancel₀ hv h1
          have h2 : q = (1 : ℝ) - q := by exact_mod_cast hcast
          apply hq
          linarith
        have hcomp := c47_complete_sum (aqecDiagRef q) hσ 0 0
        simp [hv0] at hcomp
    have hquad12 : ∀ j, (∑ k : Fin 2, ∑ l : Fin 2, star (hσ.eigenvectorBasis j k) *
          aqecCohState s k l * hσ.eigenvectorBasis j l).re = 1 / 2 := by
      intro j
      rw [hquad j, hnorm j]
      rcases hsupport j with hv0 | hv1
      · simp [hv0]
      · simp [hv1]
    rw [hmod, Fin.sum_univ_two, hquad12 0, hquad12 1]
    rcases hμmem 0 with h0 | h0 <;> rcases hμmem 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hμne
    · rw [h0, h1]; ring
    · rw [h0, h1]; ring
    · exact absurd (h0.trans h1.symm) hμne

lemma c47_vn_coh {s : ℝ} (_hs0 : -1 ≤ s) (_hs1 : s ≤ 1)
    (h : (aqecCohState s).IsHermitian) :
    aqecVnEntropy (aqecCohState s) h = aqecBinaryEntropy ((1 + s) / 2) := by
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set W : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ);
      ((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)] with hWdef
  have hW : W * Wᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hWdef, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      norm_cast <;>
      simp only [← one_div] <;>
      rw [hsq] <;>
      norm_num
  have heig : ∀ k, aqecCohState s *ᵥ (fun i => W i k) =
      (((![(1 + s) / 2, (1 - s) / 2] k : ℝ)) : ℂ) • (fun i => W i k) := by
    intro k
    fin_cases k <;> funext i <;> fin_cases i <;>
      simp [hWdef, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c34_coh_eq] <;>
      ring
  have htrace := c32_spectral_trace_eq_of_orthonormal_eigenbasis
    (aqecCohState s) h (fun x => -x * Real.log x) W hW
    ![ (1 + s) / 2, (1 - s) / 2] heig
  unfold aqecVnEntropy aqecBinaryEntropy
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at htrace ⊢
  have h1 : (1 : ℝ) - (1 + s) / 2 = (1 - s) / 2 := by ring
  rw [h1]
  linarith [htrace]

lemma c48_qrel_congr {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρeq : ρ₁ = ρ₂) (hσeq : σ₁ = σ₂)
    (hρ₁ : ρ₁.IsHermitian) (hσ₁ : σ₁.IsHermitian)
    (hρ₂ : ρ₂.IsHermitian) (hσ₂ : σ₂.IsHermitian) :
    aqecQRelEntropy ρ₁ σ₁ hρ₁ hσ₁ = aqecQRelEntropy ρ₂ σ₂ hρ₂ hσ₂ := by
  subst hρeq
  subst hσeq
  rfl

lemma c49_qrel_coh_diag {s q : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hρ : (aqecCohState s).IsHermitian) (hσ : (aqecDiagRef q).IsHermitian) :
    aqecQRelEntropy (aqecCohState s) (aqecDiagRef q) hρ hσ =
      -(1 / 2) * (Real.log q + Real.log (1 - q)) - aqecBinaryEntropy ((1 + s) / 2) := by
  rw [c47_qrel_eq_mod_sub_vn, c47_modEnergy_coh_diag hq0 hq1 hσ, c47_vn_coh hs0 hs1 hρ]

lemma c49_modEnergy_congr {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρeq : ρ₁ = ρ₂) (hσeq : σ₁ = σ₂)
    (hσ₁ : σ₁.IsHermitian) (hσ₂ : σ₂.IsHermitian) :
    aqecModEnergy ρ₁ σ₁ hσ₁ = aqecModEnergy ρ₂ σ₂ hσ₂ := by
  subst hρeq
  subst hσeq
  rfl

lemma c49_dephase_mod_eq {r q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hσc : (aqecDephaseChannel p (aqecDiagRef q)).IsHermitian)
    (hσ : (aqecDiagRef q).IsHermitian)
    (_hρc : (aqecDephaseChannel p (aqecCohState r)).IsHermitian) :
    aqecModEnergy (aqecDephaseChannel p (aqecCohState r))
        (aqecDephaseChannel p (aqecDiagRef q)) hσc =
      aqecModEnergy (aqecCohState r) (aqecDiagRef q) hσ := by
  have hσ' : (aqecDiagRef q).IsHermitian := by
    rw [← c34_dephase_diag q p hp0 hp1]; exact hσc
  rw [c49_modEnergy_congr (c34_dephase_coh r p hp0 hp1) (c34_dephase_diag q p hp0 hp1) hσc hσ',
    c47_modEnergy_coh_diag hq0 hq1 hσ', c47_modEnergy_coh_diag hq0 hq1 hσ]

lemma c49_dephase_mod_zero {r q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hσc : (aqecDephaseChannel p (aqecDiagRef q)).IsHermitian)
    (hσ : (aqecDiagRef q).IsHermitian)
    (hρc : (aqecDephaseChannel p (aqecCohState r)).IsHermitian) :
    aqecModEnergy (aqecCohState r) (aqecDiagRef q) hσ -
      aqecModEnergy (aqecDephaseChannel p (aqecCohState r))
        (aqecDephaseChannel p (aqecDiagRef q)) hσc = 0 := by
  rw [c49_dephase_mod_eq hq0 hq1 hp0 hp1 hσc hσ hρc]
  ring

lemma c49_total_eq (r q p : ℝ) :
    jlmsTotalDefect r q p = jlmsModDefect q p + jlmsCoherenceDefect r p := by
  unfold jlmsTotalDefect
  ring

lemma c49_depol_mod_diff {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (-(1 / 2) * (Real.log q + Real.log (1 - q))) -
      (-(1 / 2) * (Real.log ((1 - p) * q + p / 2) +
        Real.log (1 - ((1 - p) * q + p / 2)))) =
      jlmsModDefect q p := by
  have hq1' : (1 - q) ≠ 0 := (by linarith : (0 : ℝ) < 1 - q).ne'
  have hq0' : q ≠ 0 := hq0.ne'
  have hqp0 : 0 < (1 - p) * q + p / 2 := by
    have h := mul_nonneg (show (0 : ℝ) ≤ 1 - p by linarith) hq0.le
    linarith
  have hqp1 : 0 < 1 - ((1 - p) * q + p / 2) := by
    have h := mul_le_mul_of_nonneg_left hq1.le (show (0 : ℝ) ≤ 1 - p by linarith)
    linarith
  have hqp0' : ((1 - p) * q + p / 2) ≠ 0 := hqp0.ne'
  have hqp1' : (1 - ((1 - p) * q + p / 2)) ≠ 0 := hqp1.ne'
  have h1 : ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) ≠ 0 :=
    mul_ne_zero hqp0' hqp1'
  have h2 : q * (1 - q) ≠ 0 := mul_ne_zero hq0' hq1'
  have hL : (-(1 / 2) * (Real.log q + Real.log (1 - q))) -
        (-(1 / 2) * (Real.log ((1 - p) * q + p / 2) +
          Real.log (1 - ((1 - p) * q + p / 2)))) =
      (1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) := by
    rw [Real.log_div h1 h2, Real.log_mul hqp0' hqp1', Real.log_mul hq0' hq1']
    ring
  rw [hL]
  unfold jlmsModDefect
  congr 1 <;> congr 1 <;> field_simp <;> ring

lemma c49_depol_mod {r q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hσc : (aqecDepolChannel p (aqecDiagRef q)).IsHermitian)
    (hσ : (aqecDiagRef q).IsHermitian)
    (_hρc : (aqecDepolChannel p (aqecCohState r)).IsHermitian) :
    aqecModEnergy (aqecCohState r) (aqecDiagRef q) hσ -
      aqecModEnergy (aqecDepolChannel p (aqecCohState r))
        (aqecDepolChannel p (aqecDiagRef q)) hσc =
      jlmsModDefect q p := by
  have hσ' : (aqecDiagRef ((1 - p) * q + p / 2)).IsHermitian := by
    rw [← c34_depol_diag q p hp0 hp1]; exact hσc
  have hqp0 : 0 < (1 - p) * q + p / 2 := by
    have h := mul_nonneg (show (0 : ℝ) ≤ 1 - p by linarith) hq0.le
    linarith
  have hqp1 : (1 - p) * q + p / 2 < 1 := by
    have h := mul_le_mul_of_nonneg_left hq1.le (show (0 : ℝ) ≤ 1 - p by linarith)
    linarith
  rw [c49_modEnergy_congr (c34_depol_coh r p hp0 hp1) (c34_depol_diag q p hp0 hp1) hσc hσ',
    c47_modEnergy_coh_diag hq0 hq1 hσ,
    c47_modEnergy_coh_diag hqp0 hqp1 hσ']
  exact c49_depol_mod_diff hq0 hq1 hp0 hp1

lemma c49_dephase_dpi {r q p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hρc : (aqecDephaseChannel p (aqecCohState r)).IsHermitian)
    (hσc : (aqecDephaseChannel p (aqecDiagRef q)).IsHermitian)
    (hρ : (aqecCohState r).IsHermitian) (hσ : (aqecDiagRef q).IsHermitian) :
    aqecQRelEntropy (aqecCohState r) (aqecDiagRef q) hρ hσ -
      aqecQRelEntropy (aqecDephaseChannel p (aqecCohState r))
        (aqecDephaseChannel p (aqecDiagRef q)) hρc hσc =
      jlmsCoherenceDefect r p := by
  have hρ' : (aqecCohState ((1 - p) * r)).IsHermitian := by
    rw [← c34_dephase_coh r p hp0 hp1]; exact hρc
  have hσ' : (aqecDiagRef q).IsHermitian := by
    rw [← c34_dephase_diag q p hp0 hp1]; exact hσc
  have hrp0 : (0 : ℝ) ≤ (1 - p) * r := mul_nonneg (by linarith) hr0.le
  have hrp1 : (1 - p) * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hr1 (show (0 : ℝ) ≤ 1 - p by linarith)
    linarith
  have h1 : aqecQRelEntropy (aqecDephaseChannel p (aqecCohState r))
        (aqecDephaseChannel p (aqecDiagRef q)) hρc hσc =
      aqecQRelEntropy (aqecCohState ((1 - p) * r)) (aqecDiagRef q) hρ' hσ' :=
    c48_qrel_congr (c34_dephase_coh r p hp0 hp1) (c34_dephase_diag q p hp0 hp1) hρc hσc hρ' hσ'
  have hge : (-1 : ℝ) ≤ (1 - p) * r := by linarith
  rw [h1, c49_qrel_coh_diag (by linarith) hr1 hq0 hq1 hρ hσ,
    c49_qrel_coh_diag hge hrp1 hq0 hq1 hρ' hσ']
  unfold jlmsCoherenceDefect
  ring

lemma c49_depol_dpi {r q p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hρc : (aqecDepolChannel p (aqecCohState r)).IsHermitian)
    (hσc : (aqecDepolChannel p (aqecDiagRef q)).IsHermitian)
    (hρ : (aqecCohState r).IsHermitian) (hσ : (aqecDiagRef q).IsHermitian) :
    aqecQRelEntropy (aqecCohState r) (aqecDiagRef q) hρ hσ -
      aqecQRelEntropy (aqecDepolChannel p (aqecCohState r))
        (aqecDepolChannel p (aqecDiagRef q)) hρc hσc =
      jlmsTotalDefect r q p := by
  have hρ' : (aqecCohState ((1 - p) * r)).IsHermitian := by
    rw [← c34_depol_coh r p hp0 hp1]; exact hρc
  have hσ' : (aqecDiagRef ((1 - p) * q + p / 2)).IsHermitian := by
    rw [← c34_depol_diag q p hp0 hp1]; exact hσc
  have hrp0 : (0 : ℝ) ≤ (1 - p) * r := mul_nonneg (by linarith) hr0.le
  have hrp1 : (1 - p) * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hr1 (show (0 : ℝ) ≤ 1 - p by linarith)
    linarith
  have hqp0 : 0 < (1 - p) * q + p / 2 := by
    have h := mul_nonneg (show (0 : ℝ) ≤ 1 - p by linarith) hq0.le
    linarith
  have hqp1 : (1 - p) * q + p / 2 < 1 := by
    have h := mul_le_mul_of_nonneg_left hq1.le (show (0 : ℝ) ≤ 1 - p by linarith)
    linarith
  have h1 : aqecQRelEntropy (aqecDepolChannel p (aqecCohState r))
        (aqecDepolChannel p (aqecDiagRef q)) hρc hσc =
      aqecQRelEntropy (aqecCohState ((1 - p) * r))
        (aqecDiagRef ((1 - p) * q + p / 2)) hρ' hσ' :=
    c48_qrel_congr (c34_depol_coh r p hp0 hp1) (c34_depol_diag q p hp0 hp1) hρc hσc hρ' hσ'
  have hge : (-1 : ℝ) ≤ (1 - p) * r := by linarith
  have hge2 : (-1 : ℝ) ≤ r := by linarith
  rw [h1, c49_qrel_coh_diag hge2 hr1 hq0 hq1 hρ hσ,
    c49_qrel_coh_diag hge hrp1 hqp0 hqp1 hρ' hσ', c49_total_eq]
  have hmod := c49_depol_mod_diff hq0 hq1 hp0 hp1
  unfold jlmsCoherenceDefect
  linarith [hmod]

lemma c49_total_pos {r q p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < jlmsTotalDefect r q p := by
  have h1 := c44_mod_nonneg_all q p hq0 hq1 hp0 hp1
  have h2 := c44_coherence_pos r p hr0 hr1 hp0 hp1
  unfold jlmsTotalDefect
  linarith

lemma c49_depol_cptp (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    aqecIsCPTP (aqecDepolKraus p) := by
  have ha : (0 : ℝ) ≤ 1 - 3 / 4 * p := by linarith
  have hb : ((Real.sqrt (1 - 3 / 4 * p) : ℝ) : ℂ) * ((Real.sqrt (1 - 3 / 4 * p) : ℝ) : ℂ) = ((1 - 3 / 4 * p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  have hc : ((Real.sqrt p : ℝ) : ℂ) / ((Real.sqrt 4 : ℝ) : ℂ) * (((Real.sqrt p : ℝ) : ℂ) / ((Real.sqrt 4 : ℝ) : ℂ)) = ((p / 4 : ℝ) : ℂ) := by
    rw [div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le, Real.mul_self_sqrt (show (0 : ℝ) ≤ 4 by norm_num)]
    push_cast
    ring
  have hterm : ((Real.sqrt p : ℝ) : ℂ) / ((Real.sqrt 4 : ℝ) : ℂ) * Complex.I * (((Real.sqrt p : ℝ) : ℂ) / ((Real.sqrt 4 : ℝ) : ℂ) * Complex.I) = -((p / 4 : ℝ) : ℂ) := by
    have heq : ((Real.sqrt p : ℝ) : ℂ) / ((Real.sqrt 4 : ℝ) : ℂ) * Complex.I * (((Real.sqrt p : ℝ) : ℂ) / ((Real.sqrt 4 : ℝ) : ℂ) * Complex.I) = (((Real.sqrt p : ℝ) : ℂ) / ((Real.sqrt 4 : ℝ) : ℂ) * (((Real.sqrt p : ℝ) : ℂ) / ((Real.sqrt 4 : ℝ) : ℂ))) * (Complex.I * Complex.I) := by ring
    rw [heq, Complex.I_mul_I, hc]
    ring
  unfold aqecIsCPTP
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecDepolKraus, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply] <;>
    rw [hterm, hb, hc] <;>
    push_cast <;>
    ring


-- =============================================================================
-- Stage VII Closing Lemmas & Verbatim Target Theorems (target_53..57)
-- =============================================================================

-- -----------------------------------------------------------------------------
-- Section A: Channel Equivalence & target_53
-- -----------------------------------------------------------------------------

lemma s7_dephase_kraus_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    aqecKrausApply (aqecDephaseKraus p) X = aqecDephaseChannel p X := by
  have h1 : (0 : ℝ) ≤ 1 - p / 2 := by linarith
  have h1c : (Real.sqrt (1 - p / 2) : ℂ) * (Real.sqrt (1 - p / 2) : ℂ) = 1 - (p : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1]; push_cast; rfl
  have h2c : ((Real.sqrt p : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
      ((Real.sqrt p : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) = (p : ℂ) / 2 := by
    have hsp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
    have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]
    linear_combination 2 * hsp - (p : ℂ) * hs2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecKrausApply, aqecDephaseKraus, aqecDephaseChannel,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply]
  · linear_combination X 0 0 * h1c + X 0 0 * h2c
  · linear_combination X 0 1 * h1c - X 0 1 * h2c
  · linear_combination X 1 0 * h1c - X 1 0 * h2c
  · linear_combination X 1 1 * h1c + X 1 1 * h2c

lemma s7_depol_kraus_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    aqecKrausApply (aqecDepolKraus p) X = aqecDepolChannel p X := by
  have h1 : (0 : ℝ) ≤ 1 - (3 / 4 : ℝ) * p := by linarith
  have h1c : (Real.sqrt (1 - (3 / 4 : ℝ) * p) : ℂ) * (Real.sqrt (1 - (3 / 4 : ℝ) * p) : ℂ) =
      1 - 3 / 4 * (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1]; push_cast; rfl
  have h2c : ((Real.sqrt p : ℂ) * (Real.sqrt 4 : ℂ)⁻¹) *
      ((Real.sqrt p : ℂ) * (Real.sqrt 4 : ℂ)⁻¹) = (p : ℂ) / 4 := by
    have hsp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
    have hs4 : (Real.sqrt 4 : ℂ) * (Real.sqrt 4 : ℂ) = 4 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    have hne : (Real.sqrt 4 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 4)).ne'
    field_simp [hne]
    linear_combination 4 * hsp - (p : ℂ) * hs4
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecKrausApply, aqecDepolKraus, aqecDepolChannel, aqecMaxMixed,
      Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply]
  · linear_combination X 0 0 * h1c + (X 0 0 + 2 * X 1 1) * h2c -
      X 1 1 * ((Real.sqrt p : ℂ) * (Real.sqrt 4 : ℂ)⁻¹) ^ 2 * hI
  · linear_combination X 0 1 * h1c - X 0 1 * h2c +
      X 1 0 * ((Real.sqrt p : ℂ) * (Real.sqrt 4 : ℂ)⁻¹) ^ 2 * hI
  · linear_combination X 1 0 * h1c - X 1 0 * h2c +
      X 0 1 * ((Real.sqrt p : ℂ) * (Real.sqrt 4 : ℂ)⁻¹) ^ 2 * hI
  · linear_combination X 1 1 * h1c + (2 * X 0 0 + X 1 1) * h2c -
      X 0 0 * ((Real.sqrt p : ℂ) * (Real.sqrt 4 : ℂ)⁻¹) ^ 2 * hI

lemma s7_dephase_adjoint_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    aqecKrausAdjoint (aqecDephaseKraus p) X = aqecDephaseChannel p X := by
  have hself : ∀ a : Fin 2, (aqecDephaseKraus p a)ᴴ = aqecDephaseKraus p a := by
    intro a
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [aqecDephaseKraus, Matrix.conjTranspose_apply]
  have heq : aqecKrausAdjoint (aqecDephaseKraus p) X = aqecKrausApply (aqecDephaseKraus p) X := by
    unfold aqecKrausAdjoint aqecKrausApply
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hself a]
  rw [heq, s7_dephase_kraus_eq p hp0 hp1 X]

lemma s7_depol_adjoint_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    aqecKrausAdjoint (aqecDepolKraus p) X = aqecDepolChannel p X := by
  have hself : ∀ a : Fin 4, (aqecDepolKraus p a)ᴴ = aqecDepolKraus p a := by
    intro a
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [aqecDepolKraus, Matrix.conjTranspose_apply, Complex.conj_I]
  have heq : aqecKrausAdjoint (aqecDepolKraus p) X = aqecKrausApply (aqecDepolKraus p) X := by
    unfold aqecKrausAdjoint aqecKrausApply
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hself a]
  rw [heq, s7_depol_kraus_eq p hp0 hp1 X]

theorem target_53 :
    (∀ {n m ι : Type}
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
          0 < jlmsTotalDefect r q p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m ι _ _ _ _ _ _ K hK
    have h0 := c33_stinespring_core K hK 0
    refine ⟨h0.1,
      fun ρ => (c33_stinespring_core K hK ρ).2.1,
      fun ρ => (c33_stinespring_core K hK ρ).2.2.1,
      fun ρ hρ => ?_,
      h0.2.2.2.2,
      h0.2.2.2.1⟩
    have hd := c33_kraus_density K hK ρ hρ.2.1 hρ.2.2
    exact ⟨hd.2.2, hd.1, hd.2.1⟩
  · intro n _ _ ρ σ hρ hσ
    exact c47_qrel_eq_mod_sub_vn ρ σ hρ hσ
  · intro r q p hr0 hr1 hq0 hq1 hqn hp0 hp1
    have hrp0 : (0 : ℝ) ≤ (1 - p) * r := mul_nonneg (by linarith) hr0.le
    have hrp1 : (1 - p) * r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hr1 (show (0 : ℝ) ≤ 1 - p by linarith)
      linarith
    have hqp0 : (0 : ℝ) ≤ (1 - p) * q + p / 2 := by
      have := mul_nonneg (show (0 : ℝ) ≤ 1 - p by linarith) hq0.le
      linarith
    have hqp1 : (1 - p) * q + p / 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hq1.le (show (0 : ℝ) ≤ 1 - p by linarith)
      linarith
    have hρ : aqecIsDensityMatrix (aqecCohState r) := c47_coh_density r hr0.le hr1
    have hσ : aqecIsDensityMatrix (aqecDiagRef q) := c47_diag_density q hq0.le hq1.le
    have hDρ : aqecIsDensityMatrix (aqecDephaseChannel p (aqecCohState r)) := by
      rw [c34_dephase_coh r p hp0 hp1]
      exact c47_coh_density ((1 - p) * r) hrp0 hrp1
    have hDσ : aqecIsDensityMatrix (aqecDephaseChannel p (aqecDiagRef q)) := by
      rw [c34_dephase_diag q p hp0 hp1]
      exact hσ
    have hNρ : aqecIsDensityMatrix (aqecDepolChannel p (aqecCohState r)) := by
      rw [c34_depol_coh r p hp0 hp1]
      exact c47_coh_density ((1 - p) * r) hrp0 hrp1
    have hNσ : aqecIsDensityMatrix (aqecDepolChannel p (aqecDiagRef q)) := by
      rw [c34_depol_diag q p hp0 hp1]
      exact c47_diag_density ((1 - p) * q + p / 2) hqp0 hqp1
    refine ⟨c34_noncomm r q hr0 hqn,
      c34_dephase_cptp p hp0 hp1,
      c49_depol_cptp p hp0 hp1,
      fun X => ⟨s7_dephase_kraus_eq p hp0 hp1 X, s7_depol_kraus_eq p hp0 hp1 X⟩,
      hρ, hσ, hDρ, hDσ, hNρ, hNσ,
      c49_dephase_mod_zero hq0 hq1 hp0 hp1 hDσ.1 hσ.1 hDρ.1,
      c49_dephase_dpi hr0 hr1 hq0 hq1 hp0 hp1 hDρ.1 hDσ.1 hρ.1 hσ.1,
      c49_depol_mod hq0 hq1 hp0 hp1 hNσ.1 hσ.1 hNρ.1,
      c49_depol_dpi hr0 hr1 hq0 hq1 hp0 hp1 hNρ.1 hNσ.1 hρ.1 hσ.1,
      c44_mod_nonneg_all q p hq0 hq1 hp0 hp1,
      c44_coherence_pos r p hr0 hr1 hp0 hp1,
      c49_total_pos hr0 hr1 hq0 hq1 hp0 hp1⟩

-- -----------------------------------------------------------------------------
-- Section B: Quantitative Petz Recovery & target_54
-- -----------------------------------------------------------------------------

lemma s7_petzMatSqrt_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hab : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    petzMatSqrt A hA = petzMatSqrt B hB := by
  subst hab; rfl

lemma s7_petzMatInvSqrt_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hab : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    petzMatInvSqrt A hA = petzMatInvSqrt B hB := by
  subst hab; rfl

lemma s7_petz_diagRef (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hσ : (aqecDiagRef q).IsHermitian) :
    petzMatSqrt (aqecDiagRef q) hσ =
      Matrix.diagonal ![(Real.sqrt q : ℂ), (Real.sqrt (1 - q) : ℂ)] ∧
    petzMatInvSqrt (aqecDiagRef q) hσ =
      Matrix.diagonal ![(((Real.sqrt q)⁻¹ : ℝ) : ℂ), (((Real.sqrt (1 - q))⁻¹ : ℝ) : ℂ)] := by
  have hD : (Matrix.diagonal ![(q : ℂ), ((1 - q : ℝ) : ℂ)]).IsHermitian := by
    rw [← c34_diagRef_eq]; exact hσ
  have h := c30_petz_diag2 q (1 - q) hq0 (by linarith) hD
  exact ⟨(s7_petzMatSqrt_congr (c34_diagRef_eq q) hσ hD).trans h.1,
         (s7_petzMatInvSqrt_congr (c34_diagRef_eq q) hσ hD).trans h.2⟩

lemma s7_petz_dephase_coh (r q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : (aqecDiagRef q).IsHermitian)
    (hDσ : (aqecKrausApply (aqecDephaseKraus p) (aqecDiagRef q)).IsHermitian) :
    petzRecoveryMap (aqecDephaseKraus p) (aqecDiagRef q) hσ hDσ
      (aqecDephaseChannel p (aqecCohState r)) = aqecCohState ((1 - p) ^ 2 * r) := by
  have hDσ_eq : aqecKrausApply (aqecDephaseKraus p) (aqecDiagRef q) = aqecDiagRef q := by
    rw [s7_dephase_kraus_eq p hp0 hp1.le, c34_dephase_diag q p hp0 hp1.le]
  have hsq := s7_petz_diagRef q hq0 hq1 hσ
  have hinv : petzMatInvSqrt (aqecKrausApply (aqecDephaseKraus p) (aqecDiagRef q)) hDσ =
      Matrix.diagonal ![(((Real.sqrt q)⁻¹ : ℝ) : ℂ), (((Real.sqrt (1 - q))⁻¹ : ℝ) : ℂ)] :=
    (s7_petzMatInvSqrt_congr hDσ_eq hDσ hσ).trans hsq.2
  unfold petzRecoveryMap
  dsimp only
  rw [hsq.1, hinv, c34_dephase_coh r p hp0 hp1.le, s7_dephase_adjoint_eq p hp0 hp1.le]
  have hqne : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hq0).ne'
  have h1qne : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 - q)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [aqecDephaseChannel, aqecCohState, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add] <;>
    push_cast <;>
    field_simp [hqne, h1qne] <;>
    ring

lemma s7_frob_coh_diff (r p : ℝ) :
    aqecFrobDistSq (aqecCohState ((1 - p) ^ 2 * r)) (aqecCohState r) =
      (1 / 2 : ℝ) * r ^ 2 * p ^ 2 * (2 - p) ^ 2 := by
  unfold aqecFrobDistSq aqecCohState
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const, sub_self, map_zero, zero_add, add_zero]
  have hsub : (((1 - p) ^ 2 * r / 2 : ℝ) : ℂ) - ((r / 2 : ℝ) : ℂ) =
      ((((1 - p) ^ 2 * r / 2 - r / 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [hsub, Complex.normSq_ofReal]
  ring

lemma s7_petz_depol_coh (r q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : (aqecDiagRef q).IsHermitian)
    (hNσ : (aqecKrausApply (aqecDepolKraus p) (aqecDiagRef q)).IsHermitian) :
    aqecFrobDistSq
      (petzRecoveryMap (aqecDepolKraus p) (aqecDiagRef q) hσ hNσ
        (aqecDepolChannel p (aqecCohState r)))
      (aqecCohState r) = petzDepolErrFormula r q p := by
  set q_p : ℝ := (1 - p) * q + p / 2 with hqp_def
  have hqp0 : 0 < q_p := by
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - p by linarith) hq0.le; linarith
  have hqp1 : q_p < 1 := by
    have := mul_le_mul_of_nonneg_left hq1.le (show (0 : ℝ) ≤ 1 - p by linarith); linarith
  have h1q : 0 < 1 - q := by linarith
  have h1qp : 0 < 1 - q_p := by linarith
  have hNσ_eq : aqecKrausApply (aqecDepolKraus p) (aqecDiagRef q) = aqecDiagRef q_p := by
    rw [s7_depol_kraus_eq p hp0 hp1.le, c34_depol_diag q p hp0 hp1.le]
  have hσp : (aqecDiagRef q_p).IsHermitian := by rw [← hNσ_eq]; exact hNσ
  have hsq := s7_petz_diagRef q hq0 hq1 hσ
  have hinv : petzMatInvSqrt (aqecKrausApply (aqecDepolKraus p) (aqecDiagRef q)) hNσ =
      Matrix.diagonal ![(((Real.sqrt q_p)⁻¹ : ℝ) : ℂ), (((Real.sqrt (1 - q_p))⁻¹ : ℝ) : ℂ)] :=
    (s7_petzMatInvSqrt_congr hNσ_eq hNσ hσp).trans (s7_petz_diagRef q_p hqp0 hqp1 hσp).2
  set R : Matrix (Fin 2) (Fin 2) ℂ :=
    petzRecoveryMap (aqecDepolKraus p) (aqecDiagRef q) hσ hNσ
      (aqecDepolChannel p (aqecCohState r))
  set petz00 : ℝ := q * ((1 - p) / (2 * q_p) + p / (4 * q_p * (1 - q_p)))
  set petz01 : ℝ := ((1 - p) ^ 2 * r / 2) * Real.sqrt ((q * (1 - q)) / (q_p * (1 - q_p)))
  have hR_eq : R = Matrix.diagonal ![(Real.sqrt q : ℂ), (Real.sqrt (1 - q) : ℂ)] *
      aqecDepolChannel p
        (Matrix.diagonal ![(((Real.sqrt q_p)⁻¹ : ℝ) : ℂ), (((Real.sqrt (1 - q_p))⁻¹ : ℝ) : ℂ)] *
          aqecCohState ((1 - p) * r) *
          Matrix.diagonal ![(((Real.sqrt q_p)⁻¹ : ℝ) : ℂ), (((Real.sqrt (1 - q_p))⁻¹ : ℝ) : ℂ)]) *
      Matrix.diagonal ![(Real.sqrt q : ℂ), (Real.sqrt (1 - q) : ℂ)] := by
    show petzRecoveryMap _ _ _ _ _ = _
    unfold petzRecoveryMap
    dsimp only
    rw [hsq.1, hinv, c34_depol_coh r p hp0 hp1.le, s7_depol_adjoint_eq p hp0 hp1.le]
  have hsqrt_q : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hsqrt_1q : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q := Real.mul_self_sqrt h1q.le
  have hsqrt_qp : Real.sqrt q_p * Real.sqrt q_p = q_p := Real.mul_self_sqrt hqp0.le
  have hsqrt_1qp : Real.sqrt (1 - q_p) * Real.sqrt (1 - q_p) = 1 - q_p := Real.mul_self_sqrt h1qp.le
  have hsqrt_ratio : Real.sqrt q * Real.sqrt (1 - q) * ((Real.sqrt q_p)⁻¹ * (Real.sqrt (1 - q_p))⁻¹) =
      Real.sqrt ((q * (1 - q)) / (q_p * (1 - q_p))) := by
    rw [Real.sqrt_div (mul_nonneg hq0.le h1q.le), Real.sqrt_mul hq0.le, Real.sqrt_mul hqp0.le]
    ring
  have hsq_q_c : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, hsqrt_q]
  have hsq_1q_c : (Real.sqrt (1 - q) : ℂ) * (Real.sqrt (1 - q) : ℂ) = ((1 - q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hsqrt_1q]
  have hinv_qp_c : (((Real.sqrt q_p)⁻¹ : ℝ) : ℂ) * (((Real.sqrt q_p)⁻¹ : ℝ) : ℂ) = ((q_p⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, hsqrt_qp]
  have hinv_1qp_c : (((Real.sqrt (1 - q_p))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 - q_p))⁻¹ : ℝ) : ℂ) =
      (((1 - q_p)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, hsqrt_1qp]
  have hR00 : R 0 0 = (petz00 : ℂ) := by
    rw [hR_eq]
    simp only [aqecDepolChannel, aqecMaxMixed, aqecCohState, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const, Fin.sum_univ_two, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    have hq_sq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by rw [sq]; exact hsq_q_c
    have hqp_sq : ((Real.sqrt q_p : ℝ) : ℂ)⁻¹ ^ 2 = ((q_p : ℂ))⁻¹ := by
      rw [sq, ← Complex.ofReal_inv, hinv_qp_c]; push_cast; rfl
    have h1qp_sq : ((Real.sqrt (1 - q_p) : ℝ) : ℂ)⁻¹ ^ 2 = (((1 - q_p : ℝ) : ℂ))⁻¹ := by
      rw [sq, ← Complex.ofReal_inv, hinv_1qp_c]; push_cast; rfl
    have hne1 : (q_p : ℂ) ≠ 0 := by exact_mod_cast hqp0.ne'
    have hne2 : (1 - (q_p : ℂ)) ≠ 0 := by
      have : ((1 - q_p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1qp.ne'
      simpa using this
    dsimp only [petz00]
    push_cast
    ring_nf
    rw [hq_sq]
    have hi1 : (Real.sqrt q_p : ℂ)⁻¹ ^ 2 = (q_p : ℂ)⁻¹ := hqp_sq
    have hi2 : (Real.sqrt (1 - q_p) : ℂ)⁻¹ ^ 2 = (1 - (q_p : ℂ))⁻¹ := by
      simpa using h1qp_sq
    rw [hi1, hi2]
    field_simp [hne1, hne2]
    ring
  have hR11 : R 1 1 = ((1 - petz00 : ℝ) : ℂ) := by
    rw [hR_eq]
    simp only [aqecDepolChannel, aqecMaxMixed, aqecCohState, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const, Fin.sum_univ_two, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    have h1q_sq : (Real.sqrt (1 - q) : ℂ) ^ 2 = (1 - (q : ℂ)) := by
      simpa using (show (Real.sqrt (1 - q) : ℂ) ^ 2 = ((1 - q : ℝ) : ℂ) by rw [sq]; exact hsq_1q_c)
    have hqp_sq : ((Real.sqrt q_p : ℝ) : ℂ)⁻¹ ^ 2 = ((q_p : ℂ))⁻¹ := by
      rw [sq, ← Complex.ofReal_inv, hinv_qp_c]; push_cast; rfl
    have h1qp_sq : ((Real.sqrt (1 - q_p) : ℝ) : ℂ)⁻¹ ^ 2 = (1 - (q_p : ℂ))⁻¹ := by
      rw [sq, ← Complex.ofReal_inv, hinv_1qp_c]; push_cast; rfl
    have hne1 : (q_p : ℂ) ≠ 0 := by exact_mod_cast hqp0.ne'
    have hne2 : (1 - (q_p : ℂ)) ≠ 0 := by
      have : ((1 - q_p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1qp.ne'
      simpa using this
    dsimp only [petz00]
    push_cast
    ring_nf
    rw [h1q_sq, hqp_sq, h1qp_sq]
    have hqp_c : (q_p : ℂ) = (1 - (p : ℂ)) * (q : ℂ) + (p : ℂ) / 2 := by
      rw [hqp_def]; push_cast; ring
    field_simp [hne1, hne2]
    rw [hqp_c]
    ring
  have hR01 : R 0 1 = (petz01 : ℂ) := by
    rw [hR_eq]
    simp only [aqecDepolChannel, aqecMaxMixed, aqecCohState, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const, Fin.sum_univ_two, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    rw [show petz01 = ((1 - p) ^ 2 * r / 2) *
        (Real.sqrt q * Real.sqrt (1 - q) * ((Real.sqrt q_p)⁻¹ * (Real.sqrt (1 - q_p))⁻¹)) by
      rw [hsqrt_ratio]]
    push_cast
    ring
  have hR10 : R 1 0 = (petz01 : ℂ) := by
    rw [hR_eq]
    simp only [aqecDepolChannel, aqecMaxMixed, aqecCohState, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const, Fin.sum_univ_two, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    rw [show petz01 = ((1 - p) ^ 2 * r / 2) *
        (Real.sqrt q * Real.sqrt (1 - q) * ((Real.sqrt q_p)⁻¹ * (Real.sqrt (1 - q_p))⁻¹)) by
      rw [hsqrt_ratio]]
    push_cast
    ring
  unfold aqecFrobDistSq petzDepolErrFormula
  simp only [Fin.sum_univ_two, aqecCohState, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, hR00, hR01, hR10, hR11]
  have e00 : (petz00 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((petz00 - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have e11 : ((1 - petz00 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 - petz00 : ℝ) : ℂ) := by
    push_cast; ring
  have e01 : (petz01 : ℂ) - ((r / 2 : ℝ) : ℂ) = ((petz01 - r / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e00, e11, e01, Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_ofReal]
  ring

theorem target_54 :
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply K σ).IsHermitian)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ),
        petzRecoveryMap K σ hσ hNσ (aqecKrausApply K σ) = σ ∧
        (∀ X : Matrix m m ℂ, (petzRecoveryMap K σ hσ hNσ X).trace = X.trace)) ∧
    (∀ {n m : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
        (V : Matrix m n ℂ) (σ : Matrix n n ℂ)
        (hV : aqecIsIsometry V) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply (fun _ : Unit => V) σ).IsHermitian),
        ∀ ρ : Matrix n n ℂ,
          petzRecoveryMap (fun _ : Unit => V) σ hσ hNσ
            (aqecKrausApply (fun _ : Unit => V) ρ) = ρ) ∧
    (∀ (r q p : ℝ), 0 < r → r ≤ 1 → 0 < q → q < 1 → 0 < p → p < 1 →
        ∃ (hσ : (aqecDiagRef q).IsHermitian)
          (hDσ : (aqecKrausApply (aqecDephaseKraus p) (aqecDiagRef q)).IsHermitian)
          (hNσ : (aqecKrausApply (aqecDepolKraus p) (aqecDiagRef q)).IsHermitian),
          petzRecoveryMap (aqecDephaseKraus p) (aqecDiagRef q) hσ hDσ
            (aqecDephaseChannel p (aqecCohState r)) = aqecCohState ((1 - p) ^ 2 * r) ∧
          aqecFrobDistSq
            (petzRecoveryMap (aqecDephaseKraus p) (aqecDiagRef q) hσ hDσ
              (aqecDephaseChannel p (aqecCohState r)))
            (aqecCohState r) = (1 / 2 : ℝ) * r ^ 2 * p ^ 2 * (2 - p) ^ 2 ∧
          0 < (1 / 2 : ℝ) * r ^ 2 * p ^ 2 * (2 - p) ^ 2 ∧
          aqecFrobDistSq
            (petzRecoveryMap (aqecDepolKraus p) (aqecDiagRef q) hσ hNσ
              (aqecDepolChannel p (aqecCohState r)))
            (aqecCohState r) = petzDepolErrFormula r q p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m ι _ _ _ _ _ _ K σ hK hσ hσPos hNσ hNσPos
    refine ⟨(c33_petz_part_a K hK σ hσ (fun i => (hσPos i).le) hNσ hNσPos 0).1,
      fun X => (c33_petz_part_a K hK σ hσ (fun i => (hσPos i).le) hNσ hNσPos X).2⟩
  · intro n m _ _ _ _ V σ hV hσ hσPos hNσ ρ
    have hKA : ∀ X : Matrix n n ℂ, aqecKrausApply (fun _ : Unit => V) X = V * X * Vᴴ := by
      intro X; simp [aqecKrausApply]
    have hKAdj : ∀ Y : Matrix m m ℂ, aqecKrausAdjoint (fun _ : Unit => V) Y = Vᴴ * Y * V := by
      intro Y; simp [aqecKrausAdjoint]
    have hM : (V * σ * Vᴴ).IsHermitian := by rw [← hKA σ]; exact hNσ
    unfold petzRecoveryMap
    dsimp only
    rw [hKAdj, hKA ρ, s7_petzMatInvSqrt_congr (hKA σ) hNσ hM]
    exact c33_petz_part_b V hV σ hσ hσPos hM ρ
  · intro r q p hr0 hr1 hq0 hq1 hp0 hp1
    have hσ : (aqecDiagRef q).IsHermitian := c35_diag_hermitian q
    have hDσ : (aqecKrausApply (aqecDephaseKraus p) (aqecDiagRef q)).IsHermitian := by
      rw [s7_dephase_kraus_eq p hp0 hp1.le, c34_dephase_diag q p hp0 hp1.le]
      exact hσ
    have hNσ : (aqecKrausApply (aqecDepolKraus p) (aqecDiagRef q)).IsHermitian := by
      rw [s7_depol_kraus_eq p hp0 hp1.le, c34_depol_diag q p hp0 hp1.le]
      exact c35_diag_hermitian _
    have hdeph := s7_petz_dephase_coh r q p hq0 hq1 hp0 hp1 hσ hDσ
    refine ⟨hσ, hDσ, hNσ, hdeph, ?_, ?_, s7_petz_depol_coh r q p hq0 hq1 hp0 hp1 hσ hNσ⟩
    · rw [hdeph]; exact s7_frob_coh_diff r p
    · have h2p : 0 < 2 - p := by linarith
      positivity

-- -----------------------------------------------------------------------------
-- Section C: target_55 (Assembled from Verified Library)
-- -----------------------------------------------------------------------------

theorem target_55 :
    (∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
        jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
        (1 / 2 : ℝ) < jlmsCoherenceFrac 1 q p) ∧
    (∀ (q : ℝ), 0 < q → q < 1 → q * (1 - q) < 1 / 16 →
        jlmsCoherenceDefect 1 1 < jlmsModDefect q 1 ∧
        (∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ jlmsModDefect q p₀ < jlmsCoherenceDefect 1 p₀) ∧
        (∃ p_c : ℝ, 0 < p_c ∧ p_c < 1 ∧
          jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c ∧
          jlmsCoherenceFrac 1 q p_c = 1 / 2)) ∧
    ((85 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 10) ∧
      jlmsCoherenceFrac 1 (3 / 4) (1 / 10) < (88 / 100 : ℝ) ∧
     (83 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 4) ∧
      jlmsCoherenceFrac 1 (3 / 4) (1 / 4) < (86 / 100 : ℝ) ∧
     (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 2) ∧
      jlmsCoherenceFrac 1 (3 / 4) (1 / 2) < (85 / 100 : ℝ) ∧
     (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (3 / 4) ∧
      jlmsCoherenceFrac 1 (3 / 4) (3 / 4) < (84 / 100 : ℝ)) :=
  ⟨c23_target_55_core.1,
   fun q h1 h2 h3 =>
     ⟨(c23_regime2_endpoints h1 h2 h3).1,
      (c23_regime2_endpoints h1 h2 h3).2,
      c23_target_55_core.2 q h1 h2 h3⟩,
   c23_frac_p10.1, c23_frac_p10.2,
   c23_frac_p14.1, c23_frac_p14.2,
   c23_frac_p12.1, c23_frac_p12.2,
   c23_frac_p34.1, c23_frac_p34.2⟩

-- -----------------------------------------------------------------------------
-- Section D: Erasure QEC, Holographic Capacity, 5-Point Table & target_56
-- -----------------------------------------------------------------------------

lemma s7_erasure_cptp (p_e : ℝ) (hp0 : 0 < p_e) (hp1 : p_e < 1) :
    aqecIsCPTP (aqecErasureKraus p_e) := by
  have h1 : (0 : ℝ) ≤ 1 - p_e := by linarith
  have h1c : ((Real.sqrt (1 - p_e) : ℝ) : ℂ) ^ 2 = ((1 - p_e : ℝ) : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt h1]
  have h2c : ((Real.sqrt p_e : ℝ) : ℂ) ^ 2 = (p_e : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
  unfold aqecIsCPTP
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecErasureKraus, Fin.sum_univ_three, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
    ring_nf <;>
    simp only [h1c, h2c] <;>
    push_cast <;> ring

lemma s7_erasure_apply (p_e : ℝ) (hp0 : 0 < p_e) (hp1 : p_e < 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    aqecKrausApply (aqecErasureKraus p_e) X =
      !![((1 - p_e : ℝ) : ℂ) * X 0 0, ((1 - p_e : ℝ) : ℂ) * X 0 1, 0;
         ((1 - p_e : ℝ) : ℂ) * X 1 0, ((1 - p_e : ℝ) : ℂ) * X 1 1, 0;
         0, 0, (p_e : ℂ) * X.trace] := by
  have h1 : (0 : ℝ) ≤ 1 - p_e := by linarith
  have h1c : (Real.sqrt (1 - p_e) : ℂ) * (Real.sqrt (1 - p_e) : ℂ) = 1 - (p_e : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1]; push_cast; rfl
  have h2c : (Real.sqrt p_e : ℂ) * (Real.sqrt p_e : ℂ) = (p_e : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecKrausApply, aqecErasureKraus, Matrix.trace, Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply]
  · linear_combination X 0 0 * h1c
  · linear_combination X 0 1 * h1c
  · linear_combination X 1 0 * h1c
  · linear_combination X 1 1 * h1c
  · linear_combination (X 0 0 + X 1 1) * h2c

lemma s7_erasure_adjoint (p_e : ℝ) (hp0 : 0 < p_e) (hp1 : p_e < 1)
    (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    aqecKrausAdjoint (aqecErasureKraus p_e) Y =
      !![((1 - p_e : ℝ) : ℂ) * Y 0 0 + (p_e : ℂ) * Y 2 2, ((1 - p_e : ℝ) : ℂ) * Y 0 1;
         ((1 - p_e : ℝ) : ℂ) * Y 1 0, ((1 - p_e : ℝ) : ℂ) * Y 1 1 + (p_e : ℂ) * Y 2 2] := by
  have h1 : (0 : ℝ) ≤ 1 - p_e := by linarith
  have h1c : ((Real.sqrt (1 - p_e) : ℝ) : ℂ) ^ 2 = ((1 - p_e : ℝ) : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt h1]
  have h2c : ((Real.sqrt p_e : ℝ) : ℂ) ^ 2 = (p_e : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aqecKrausAdjoint, aqecErasureKraus, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
    ring_nf <;>
    simp only [h1c, h2c] <;>
    push_cast <;> ring

lemma s7_erasure_invSqrt (p_e : ℝ) (hp0 : 0 < p_e) (hp1 : p_e < 1)
    (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : aqecIsDensityMatrix σ)
    (hσPos : aqecIsFullRankPos σ hσ.1)
    (hEσ : (aqecKrausApply (aqecErasureKraus p_e) σ).IsHermitian) :
    let S := petzMatInvSqrt σ hσ.1
    petzMatInvSqrt (aqecKrausApply (aqecErasureKraus p_e) σ) hEσ =
      !![(((Real.sqrt (1 - p_e))⁻¹ : ℝ) : ℂ) * S 0 0,
         (((Real.sqrt (1 - p_e))⁻¹ : ℝ) : ℂ) * S 0 1, 0;
         (((Real.sqrt (1 - p_e))⁻¹ : ℝ) : ℂ) * S 1 0,
         (((Real.sqrt (1 - p_e))⁻¹ : ℝ) : ℂ) * S 1 1, 0;
         0, 0, (((Real.sqrt p_e)⁻¹ : ℝ) : ℂ)] := by
  intro S
  set U : Matrix (Fin 2) (Fin 2) ℂ := (hσ.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hU_mul : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hσ.1.eigenvectorUnitary.prop)
  set W : Matrix (Fin 3) (Fin 3) ℂ :=
    !![U 0 0, U 0 1, 0;
       U 1 0, U 1 1, 0;
       0,     0,     1]
  have hW : W * Wᴴ = 1 := by
    have h00 := congrFun (congrFun hU_mul 0) 0
    have h01 := congrFun (congrFun hU_mul 0) 1
    have h10 := congrFun (congrFun hU_mul 1) 0
    have h11 := congrFun (congrFun hU_mul 1) 1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  set μ : Fin 3 → ℝ := ![(1 - p_e) * hσ.1.eigenvalues 0, (1 - p_e) * hσ.1.eigenvalues 1, p_e]
  have hσ_col : ∀ k : Fin 2, σ *ᵥ (fun i => U i k) = ((hσ.1.eigenvalues k : ℝ) : ℂ) • (fun i => U i k) := by
    intro k
    have h := hσ.1.mulVec_eigenvectorBasis k
    ext i
    have hi := congrFun h i
    simpa [U, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_apply, smul_eq_mul] using hi
  have heig : ∀ k : Fin 3, aqecKrausApply (aqecErasureKraus p_e) σ *ᵥ (fun i => W i k) =
      (μ k : ℂ) • (fun i => W i k) := by
    intro k
    rw [s7_erasure_apply p_e hp0 hp1 σ, hσ.2.2, mul_one]
    fin_cases k
    · have hc0 := congrFun (hσ_col 0) 0
      have hc1 := congrFun (hσ_col 0) 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc0 hc1
      ext i
      fin_cases i <;> simp [W, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · linear_combination (1 - (p_e : ℂ)) * hc0
      · linear_combination (1 - (p_e : ℂ)) * hc1
    · have hc0 := congrFun (hσ_col 1) 0
      have hc1 := congrFun (hσ_col 1) 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc0 hc1
      ext i
      fin_cases i <;> simp [W, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · linear_combination (1 - (p_e : ℂ)) * hc0
      · linear_combination (1 - (p_e : ℂ)) * hc1
    · ext i
      fin_cases i <;>
        simp [W, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hspec := c32_spectral_fn_eq_of_orthonormal_eigenbasis
    (aqecKrausApply (aqecErasureKraus p_e) σ) hEσ (fun x => (Real.sqrt x)⁻¹) W hW μ heig
  have hsqrt0 : (Real.sqrt ((1 - p_e) * hσ.1.eigenvalues 0) : ℂ)⁻¹ =
      (Real.sqrt (1 - p_e) : ℂ)⁻¹ * (Real.sqrt (hσ.1.eigenvalues 0) : ℂ)⁻¹ := by
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 - p_e)]
    push_cast; rw [mul_inv]
  have hsqrt1 : (Real.sqrt ((1 - p_e) * hσ.1.eigenvalues 1) : ℂ)⁻¹ =
      (Real.sqrt (1 - p_e) : ℂ)⁻¹ * (Real.sqrt (hσ.1.eigenvalues 1) : ℂ)⁻¹ := by
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 - p_e)]
    push_cast; rw [mul_inv]
  change (hEσ.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) *
      Matrix.diagonal (fun i => (((Real.sqrt (hEσ.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
      (hEσ.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = _
  rw [hspec]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W, μ, S, petzMatInvSqrt, U, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      hsqrt0, hsqrt1] <;>
    push_cast <;> ring

lemma s7_erasure_petz (p_e : ℝ) (hp0 : 0 < p_e) (hp1 : p_e < 1)
    (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
    (hσPos : aqecIsFullRankPos σ hσ.1)
    (hEσ : (aqecKrausApply (aqecErasureKraus p_e) σ).IsHermitian) :
    petzRecoveryMap (aqecErasureKraus p_e) σ hσ.1 hEσ
      (aqecKrausApply (aqecErasureKraus p_e) ρ) =
      ((1 - p_e : ℝ) : ℂ) • ρ + (p_e : ℂ) • σ := by
  have h1 : (0 : ℝ) < 1 - p_e := by linarith
  set sσ := petzMatSqrt σ hσ.1
  set invσ := petzMatInvSqrt σ hσ.1
  have hinv_eq := s7_erasure_invSqrt p_e hp0 hp1 σ hσ hσPos hEσ
  have hEρ := s7_erasure_apply p_e hp0 hp1 ρ
  rw [hρ.2.2, mul_one] at hEρ
  have hmid : aqecKrausAdjoint (aqecErasureKraus p_e)
      (petzMatInvSqrt (aqecKrausApply (aqecErasureKraus p_e) σ) hEσ *
        aqecKrausApply (aqecErasureKraus p_e) ρ *
        petzMatInvSqrt (aqecKrausApply (aqecErasureKraus p_e) σ) hEσ) =
      ((1 - p_e : ℝ) : ℂ) • (invσ * ρ * invσ) + (p_e : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hne1 : (Real.sqrt (1 - p_e) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h1).ne'
    have hne2 : (Real.sqrt p_e : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp0).ne'
    have hsq1 : (Real.sqrt (1 - p_e) : ℂ) ^ 2 = 1 - (p_e : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt h1.le]; push_cast; rfl
    have hsq2 : (Real.sqrt p_e : ℂ) ^ 2 = (p_e : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
    have hprod : petzMatInvSqrt (aqecKrausApply (aqecErasureKraus p_e) σ) hEσ *
        aqecKrausApply (aqecErasureKraus p_e) ρ *
        petzMatInvSqrt (aqecKrausApply (aqecErasureKraus p_e) σ) hEσ =
        !![(invσ * ρ * invσ) 0 0, (invσ * ρ * invσ) 0 1, 0;
           (invσ * ρ * invσ) 1 0, (invσ * ρ * invσ) 1 1, 0;
           0, 0, 1] := by
      rw [hinv_eq, hEρ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;>
        (try (field_simp [hne1]; rw [hsq1]; ring)) <;>
        (try (field_simp [hne2]; rw [hsq2]))
    rw [s7_erasure_adjoint p_e hp0 hp1, hprod]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hl : sσ * invσ = 1 := c30_petz_sqrt_mul_invSqrt σ hσ.1 hσPos
  have hr : invσ * sσ = 1 := c28_petz_invSqrt_mul_sqrt σ hσ.1 hσPos
  have hsqσ : sσ * sσ = σ := c30_petz_sqrt_sq σ hσ.1 (fun i => (hσPos i).le)
  unfold petzRecoveryMap
  dsimp only
  rw [hmid]
  calc sσ * (((1 - p_e : ℝ) : ℂ) • (invσ * ρ * invσ) + (p_e : ℂ) • 1) * sσ
      = ((1 - p_e : ℝ) : ℂ) • ((sσ * invσ) * ρ * (invσ * sσ)) + (p_e : ℂ) • (sσ * sσ) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_assoc]
    _ = ((1 - p_e : ℝ) : ℂ) • ρ + (p_e : ℂ) • σ := by
        rw [hl, hr, hsqσ, Matrix.one_mul, Matrix.mul_one]

lemma s7_erasure_frob (p_e : ℝ) (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) :
    aqecFrobDistSq (((1 - p_e : ℝ) : ℂ) • ρ + (p_e : ℂ) • σ) ρ =
      p_e ^ 2 * aqecFrobDistSq σ ρ := by
  unfold aqecFrobDistSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : (((1 - p_e : ℝ) : ℂ) • ρ + (p_e : ℂ) • σ) i j - ρ i j =
      (p_e : ℂ) * (σ i j - ρ i j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hsub, map_mul, Complex.normSq_ofReal]
  ring

lemma s7_holo_erasure_cap (cutSize bondDim : ℕ) (hc : 1 ≤ cutSize) (hb : 2 ≤ bondDim) :
    (∀ p_e : ℝ, 0 < aqecHoloErasureCap p_e cutSize bondDim ↔ p_e < 1 / 2) ∧
    (∀ p_e : ℝ, 1 / 2 ≤ p_e → aqecHoloErasureCap p_e cutSize bondDim = 0) ∧
    (∀ p₁ p₂ : ℝ, 0 ≤ p₁ → p₁ < p₂ → p₂ ≤ 1 / 2 →
      aqecHoloErasureCap p₂ cutSize bondDim < aqecHoloErasureCap p₁ cutSize bondDim) ∧
    (∀ p_e : ℝ, 0 ≤ p_e → p_e ≤ 1 / 2 →
      aqecHoloErasureCap p_e cutSize bondDim ≤
        ((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ) ∧
      ((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ) -
        aqecHoloErasureCap p_e cutSize bondDim =
        2 * p_e * (((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ))) := by
  have hc_pos : (0 : ℝ) < (cutSize : ℝ) := by exact_mod_cast (by omega : 0 < cutSize)
  have hb_gt1 : (1 : ℝ) < (bondDim : ℝ) := by exact_mod_cast (by omega : 1 < bondDim)
  have hlog_pos : 0 < Real.log (bondDim : ℝ) := Real.log_pos hb_gt1
  have hC_pos : 0 < (cutSize : ℝ) * Real.log (bondDim : ℝ) := mul_pos hc_pos hlog_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p_e
    unfold aqecHoloErasureCap
    rw [mul_assoc]
    constructor
    · intro h
      have hm : 0 < max (0 : ℝ) (1 - 2 * p_e) := by
        by_contra hle
        push Not at hle
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hC_pos.le]
      rcases lt_max_iff.mp hm with h0 | h1
      · linarith
      · linarith
    · intro hp
      have hm : max (0 : ℝ) (1 - 2 * p_e) = 1 - 2 * p_e := max_eq_right (by linarith)
      rw [hm]
      exact mul_pos (by linarith) hC_pos
  · intro p_e hp
    unfold aqecHoloErasureCap
    rw [max_eq_left (by linarith : 1 - 2 * p_e ≤ 0)]
    ring
  · intro p₁ p₂ _ hlt hp₂
    unfold aqecHoloErasureCap
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * p₂),
        max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * p₁), mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) hC_pos
  · intro p_e hp0 hp1
    unfold aqecHoloErasureCap
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * p_e)]
    constructor
    · nlinarith
    · ring

-- 5-point table helpers

lemma s7_log109_bounds : (1053 / 10000 : ℝ) < Real.log (10 / 9) ∧ Real.log (10 / 9) < 1054 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (1 / 19 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma s7_log2825_bounds : (1133 / 10000 : ℝ) < Real.log (28 / 25) ∧ Real.log (28 / 25) < 1134 / 10000 := by
  have h := c22_log_ratio_sandwich (t := (3 / 53 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma s7_pt_10 :
    (22 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 10) ∧
    jlmsTotalDefect 1 (3 / 4) (1 / 10) < (24 / 100 : ℝ) ∧
    (19 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 10) ∧
    jlmsCoherenceDefect 1 (1 / 10) < (21 / 100 : ℝ) ∧
    (85 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 10) ∧
    jlmsCoherenceFrac 1 (3 / 4) (1 / 10) < (88 / 100 : ℝ) ∧
    (29 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 10) ∧
    petzDepolErrFormula 1 (3 / 4) (1 / 10) < (31 / 1000 : ℝ) := by
  have hlog2 := c23_log2_bounds
  have hlog54 := c23_log54_bounds
  have hlog2019 := c23_log2019_bounds
  have hlog319 := c23_log319300_bounds
  have h20 : Real.log (20 : ℝ) = 4 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (20 : ℝ) = 16 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have e1 : Real.log ((1 / 10 : ℝ) / 2) = -(4 * Real.log 2 + Real.log (5 / 4)) := by
    rw [show ((1 / 10 : ℝ) / 2) = (20 : ℝ)⁻¹ by norm_num, Real.log_inv, h20]
  have e2 : Real.log (1 - (1 / 10 : ℝ) / 2) = -Real.log (20 / 19) := by
    rw [show (1 - (1 / 10 : ℝ) / 2) = (20 / 19 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hcoh_lo : (19839 / 100000 : ℝ) ≤ jlmsCoherenceDefect 1 (1 / 10) := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.1, hlog54.1, hlog2019.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (1 / 10) ≤ 19866 / 100000 := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.2, hlog54.2, hlog2019.2]
  have hmod_eq : jlmsModDefect (3 / 4) (1 / 10) = (1 / 2) * Real.log (319 / 300) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (1 / 10 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]; norm_num
  have hmod_lo : (3065 / 100000 : ℝ) ≤ jlmsModDefect (3 / 4) (1 / 10) := by
    rw [hmod_eq]; linarith [hlog319.1]
  have hmod_hi : jlmsModDefect (3 / 4) (1 / 10) ≤ 3075 / 100000 := by
    rw [hmod_eq]; linarith [hlog319.2]
  have hsq := c25_sqrt_bounds (x := (300 / 319 : ℝ)) (a := 969 / 1000) (b := 970 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have herr_eq : petzDepolErrFormula 1 (3 / 4) (1 / 10) =
      2 * (357 / 638 - 1 / 2) ^ 2 + 2 * ((81 / 200) * Real.sqrt (300 / 319) - 1 / 2) ^ 2 := by
    unfold petzDepolErrFormula; norm_num
  refine ⟨?_, ?_, by linarith, by linarith, c23_frac_p10.1, c23_frac_p10.2, ?_, ?_⟩
  · unfold jlmsTotalDefect; linarith
  · unfold jlmsTotalDefect; linarith
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]

lemma s7_pt_15 :
    (37 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 5) ∧
    jlmsTotalDefect 1 (3 / 4) (1 / 5) < (39 / 100 : ℝ) ∧
    (31 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 5) ∧
    jlmsCoherenceDefect 1 (1 / 5) < (34 / 100 : ℝ) ∧
    (84 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 5) ∧
    jlmsCoherenceFrac 1 (3 / 4) (1 / 5) < (87 / 100 : ℝ) ∧
    (100 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 5) ∧
    petzDepolErrFormula 1 (3 / 4) (1 / 5) < (102 / 1000 : ℝ) := by
  have hlog2 := c23_log2_bounds
  have hlog54 := c23_log54_bounds
  have hlog109 := s7_log109_bounds
  have hlog2825 := s7_log2825_bounds
  have h10 : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = 8 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have e1 : Real.log ((1 / 5 : ℝ) / 2) = -(3 * Real.log 2 + Real.log (5 / 4)) := by
    rw [show ((1 / 5 : ℝ) / 2) = (10 : ℝ)⁻¹ by norm_num, Real.log_inv, h10]
  have e2 : Real.log (1 - (1 / 5 : ℝ) / 2) = -Real.log (10 / 9) := by
    rw [show (1 - (1 / 5 : ℝ) / 2) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hcoh_lo : (32497 / 100000 : ℝ) ≤ jlmsCoherenceDefect 1 (1 / 5) := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.1, hlog54.1, hlog109.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (1 / 5) ≤ 32519 / 100000 := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.2, hlog54.2, hlog109.2]
  have hmod_eq : jlmsModDefect (3 / 4) (1 / 5) = (1 / 2) * Real.log (28 / 25) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (1 / 5 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]; norm_num
  have hmod_lo : (5665 / 100000 : ℝ) ≤ jlmsModDefect (3 / 4) (1 / 5) := by
    rw [hmod_eq]; linarith [hlog2825.1]
  have hmod_hi : jlmsModDefect (3 / 4) (1 / 5) ≤ 5670 / 100000 := by
    rw [hmod_eq]; linarith [hlog2825.2]
  have htot_pos : (0 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 5) := by
    unfold jlmsTotalDefect; linarith
  have hsq := c25_sqrt_bounds (x := (25 / 28 : ℝ)) (a := 944 / 1000) (b := 945 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have herr_eq : petzDepolErrFormula 1 (3 / 4) (1 / 5) =
      2 * (17 / 28 - 1 / 2) ^ 2 + 2 * ((8 / 25) * Real.sqrt (25 / 28) - 1 / 2) ^ 2 := by
    unfold petzDepolErrFormula; norm_num
  refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · unfold jlmsTotalDefect; linarith
  · unfold jlmsTotalDefect; linarith
  · unfold jlmsCoherenceFrac; rw [lt_div_iff₀ htot_pos]; unfold jlmsTotalDefect; linarith
  · unfold jlmsCoherenceFrac; rw [div_lt_iff₀ htot_pos]; unfold jlmsTotalDefect; linarith
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]

lemma s7_pt_14 :
    (43 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 4) ∧
    jlmsTotalDefect 1 (3 / 4) (1 / 4) < (46 / 100 : ℝ) ∧
    (36 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 4) ∧
    jlmsCoherenceDefect 1 (1 / 4) < (39 / 100 : ℝ) ∧
    (83 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 4) ∧
    jlmsCoherenceFrac 1 (3 / 4) (1 / 4) < (86 / 100 : ℝ) ∧
    (144 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 4) ∧
    petzDepolErrFormula 1 (3 / 4) (1 / 4) < (146 / 1000 : ℝ) := by
  have hlog2 := c23_log2_bounds
  have hlog87 := c23_log87_bounds
  have hlog5548 := c23_log5548_bounds
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have e1 : Real.log ((1 / 4 : ℝ) / 2) = -(3 * Real.log 2) := by
    rw [show ((1 / 4 : ℝ) / 2) = (8 : ℝ)⁻¹ by norm_num, Real.log_inv, h8]
  have e2 : Real.log (1 - (1 / 4 : ℝ) / 2) = -Real.log (8 / 7) := by
    rw [show (1 - (1 / 4 : ℝ) / 2) = (8 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hcoh_lo : (3766 / 10000 : ℝ) ≤ jlmsCoherenceDefect 1 (1 / 4) := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.1, hlog87.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (1 / 4) ≤ 37698 / 100000 := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.2, hlog87.2]
  have hmod_eq : jlmsModDefect (3 / 4) (1 / 4) = (1 / 2) * Real.log (55 / 48) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]; norm_num
  have hmod_lo : (68 / 1000 : ℝ) ≤ jlmsModDefect (3 / 4) (1 / 4) := by
    rw [hmod_eq]; linarith [hlog5548.1]
  have hmod_hi : jlmsModDefect (3 / 4) (1 / 4) ≤ 6815 / 100000 := by
    rw [hmod_eq]; linarith [hlog5548.2]
  have hsq := c25_sqrt_bounds (x := (48 / 55 : ℝ)) (a := 934 / 1000) (b := 935 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have herr_eq : petzDepolErrFormula 1 (3 / 4) (1 / 4) =
      2 * (69 / 110 - 1 / 2) ^ 2 + 2 * ((9 / 32) * Real.sqrt (48 / 55) - 1 / 2) ^ 2 := by
    unfold petzDepolErrFormula; norm_num
  refine ⟨?_, ?_, by linarith, by linarith, c23_frac_p14.1, c23_frac_p14.2, ?_, ?_⟩
  · unfold jlmsTotalDefect; linarith
  · unfold jlmsTotalDefect; linarith
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]

lemma s7_pt_12 :
    (66 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 2) ∧
    jlmsTotalDefect 1 (3 / 4) (1 / 2) < (69 / 100 : ℝ) ∧
    (55 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 2) ∧
    jlmsCoherenceDefect 1 (1 / 2) < (58 / 100 : ℝ) ∧
    (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 2) ∧
    jlmsCoherenceFrac 1 (3 / 4) (1 / 2) < (85 / 100 : ℝ) ∧
    (380 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 2) ∧
    petzDepolErrFormula 1 (3 / 4) (1 / 2) < (383 / 1000 : ℝ) := by
  have hlog2 := c23_log2_bounds
  have hlog43 := c23_log43_bounds
  have hlog54 := c23_log54_bounds
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e1 : Real.log ((1 / 2 : ℝ) / 2) = -(2 * Real.log 2) := by
    rw [show ((1 / 2 : ℝ) / 2) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, h4]
  have e2 : Real.log (1 - (1 / 2 : ℝ) / 2) = -Real.log (4 / 3) := by
    rw [show (1 - (1 / 2 : ℝ) / 2) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hcoh_lo : (562125 / 1000000 : ℝ) ≤ jlmsCoherenceDefect 1 (1 / 2) := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.1, hlog43.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (1 / 2) ≤ 5626 / 10000 := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.2, hlog43.2]
  have hmod_eq : jlmsModDefect (3 / 4) (1 / 2) = (1 / 2) * Real.log (5 / 4) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]; norm_num
  have hmod_lo : (1115 / 10000 : ℝ) ≤ jlmsModDefect (3 / 4) (1 / 2) := by
    rw [hmod_eq]; linarith [hlog54.1]
  have hmod_hi : jlmsModDefect (3 / 4) (1 / 2) ≤ 11165 / 100000 := by
    rw [hmod_eq]; linarith [hlog54.2]
  have hsq := c25_sqrt_bounds (x := (4 / 5 : ℝ)) (a := 894 / 1000) (b := 895 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have herr_eq : petzDepolErrFormula 1 (3 / 4) (1 / 2) =
      2 * (7 / 10 - 1 / 2) ^ 2 + 2 * ((1 / 8) * Real.sqrt (4 / 5) - 1 / 2) ^ 2 := by
    unfold petzDepolErrFormula; norm_num
  refine ⟨?_, ?_, by linarith, by linarith, c23_frac_p12.1, c23_frac_p12.2, ?_, ?_⟩
  · unfold jlmsTotalDefect; linarith
  · unfold jlmsTotalDefect; linarith
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]

lemma s7_pt_34 :
    (78 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (3 / 4) ∧
    jlmsTotalDefect 1 (3 / 4) (3 / 4) < (81 / 100 : ℝ) ∧
    (65 / 100 : ℝ) < jlmsCoherenceDefect 1 (3 / 4) ∧
    jlmsCoherenceDefect 1 (3 / 4) < (68 / 100 : ℝ) ∧
    (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (3 / 4) ∧
    jlmsCoherenceFrac 1 (3 / 4) (3 / 4) < (84 / 100 : ℝ) ∧
    (559 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (3 / 4) ∧
    petzDepolErrFormula 1 (3 / 4) (3 / 4) < (562 / 1000 : ℝ) := by
  have hlog2 := c23_log2_bounds
  have hlog43 := c23_log43_bounds
  have hlog85 := c23_log85_bounds
  have hlog2116 := c23_log2116_bounds
  have h83 : Real.log (8 / 3 : ℝ) = Real.log 2 + Real.log (4 / 3) := by
    rw [show (8 / 3 : ℝ) = 2 * (4 / 3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have e1 : Real.log ((3 / 4 : ℝ) / 2) = -(Real.log 2 + Real.log (4 / 3)) := by
    rw [show ((3 / 4 : ℝ) / 2) = (8 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, h83]
  have e2 : Real.log (1 - (3 / 4 : ℝ) / 2) = -Real.log (8 / 5) := by
    rw [show (1 - (3 / 4 : ℝ) / 2) = (8 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hcoh_lo : (66131 / 100000 : ℝ) ≤ jlmsCoherenceDefect 1 (3 / 4) := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.1, hlog43.1, hlog85.1]
  have hcoh_hi : jlmsCoherenceDefect 1 (3 / 4) ≤ 66183 / 100000 := by
    rw [c22_coh_one]; unfold aqecBinaryEntropy; rw [e1, e2]; linarith [hlog2.2, hlog43.2, hlog85.2]
  have hmod_eq : jlmsModDefect (3 / 4) (3 / 4) = (1 / 2) * Real.log (21 / 16) := by
    have h := (c23_mod_eq_and_le (q := (3 / 4 : ℝ)) (p := (3 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]; norm_num
  have hmod_lo : (1359 / 10000 : ℝ) ≤ jlmsModDefect (3 / 4) (3 / 4) := by
    rw [hmod_eq]; linarith [hlog2116.1]
  have hmod_hi : jlmsModDefect (3 / 4) (3 / 4) ≤ 13605 / 100000 := by
    rw [hmod_eq]; linarith [hlog2116.2]
  have hsq := c25_sqrt_bounds (x := (16 / 21 : ℝ)) (a := 872 / 1000) (b := 873 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have herr_eq : petzDepolErrFormula 1 (3 / 4) (3 / 4) =
      2 * (31 / 42 - 1 / 2) ^ 2 + 2 * ((1 / 32) * Real.sqrt (16 / 21) - 1 / 2) ^ 2 := by
    unfold petzDepolErrFormula; norm_num
  refine ⟨?_, ?_, by linarith, by linarith, c23_frac_p34.1, c23_frac_p34.2, ?_, ?_⟩
  · unfold jlmsTotalDefect; linarith
  · unfold jlmsTotalDefect; linarith
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]
  · rw [herr_eq]; nlinarith [hsq.1, hsq.2]

theorem target_56 :
    (∀ (p_e : ℝ), 0 < p_e → p_e < 1 →
        aqecIsCPTP (aqecErasureKraus p_e) ∧
        (∀ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
           (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
           (hσPos : aqecIsFullRankPos σ hσ.1)
           (hEσ : (aqecKrausApply (aqecErasureKraus p_e) σ).IsHermitian),
          petzRecoveryMap (aqecErasureKraus p_e) σ hσ.1 hEσ
            (aqecKrausApply (aqecErasureKraus p_e) ρ) =
            ((1 - p_e : ℝ) : ℂ) • ρ + (p_e : ℂ) • σ ∧
          aqecFrobDistSq
            (petzRecoveryMap (aqecErasureKraus p_e) σ hσ.1 hEσ
              (aqecKrausApply (aqecErasureKraus p_e) ρ)) ρ =
            p_e ^ 2 * aqecFrobDistSq σ ρ)) ∧
    (∀ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (p₁ p₂ : ℝ),
        ρ ≠ σ → 0 ≤ p₁ → p₁ < p₂ → p₂ ≤ 1 →
        p₁ ^ 2 * aqecFrobDistSq σ ρ < p₂ ^ 2 * aqecFrobDistSq σ ρ) ∧
    (∀ (cutSize bondDim : ℕ), 1 ≤ cutSize → 2 ≤ bondDim →
        (∀ p_e : ℝ, 0 < aqecHoloErasureCap p_e cutSize bondDim ↔ p_e < 1 / 2) ∧
        (∀ p_e : ℝ, 1 / 2 ≤ p_e → aqecHoloErasureCap p_e cutSize bondDim = 0) ∧
        (∀ p₁ p₂ : ℝ, 0 ≤ p₁ → p₁ < p₂ → p₂ ≤ 1 / 2 →
          aqecHoloErasureCap p₂ cutSize bondDim < aqecHoloErasureCap p₁ cutSize bondDim) ∧
        (∀ p_e : ℝ, 0 ≤ p_e → p_e ≤ 1 / 2 →
          aqecHoloErasureCap p_e cutSize bondDim ≤
            ((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ) ∧
          ((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ) -
            aqecHoloErasureCap p_e cutSize bondDim =
            2 * p_e * (((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ)))) ∧
    (((22 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 10) ∧
        jlmsTotalDefect 1 (3 / 4) (1 / 10) < (24 / 100 : ℝ) ∧
      (19 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 10) ∧
        jlmsCoherenceDefect 1 (1 / 10) < (21 / 100 : ℝ) ∧
      (85 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 10) ∧
        jlmsCoherenceFrac 1 (3 / 4) (1 / 10) < (88 / 100 : ℝ) ∧
      (29 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 10) ∧
        petzDepolErrFormula 1 (3 / 4) (1 / 10) < (31 / 1000 : ℝ)) ∧
     ((37 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 5) ∧
        jlmsTotalDefect 1 (3 / 4) (1 / 5) < (39 / 100 : ℝ) ∧
      (31 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 5) ∧
        jlmsCoherenceDefect 1 (1 / 5) < (34 / 100 : ℝ) ∧
      (84 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 5) ∧
        jlmsCoherenceFrac 1 (3 / 4) (1 / 5) < (87 / 100 : ℝ) ∧
      (100 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 5) ∧
        petzDepolErrFormula 1 (3 / 4) (1 / 5) < (102 / 1000 : ℝ)) ∧
     ((43 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 4) ∧
        jlmsTotalDefect 1 (3 / 4) (1 / 4) < (46 / 100 : ℝ) ∧
      (36 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 4) ∧
        jlmsCoherenceDefect 1 (1 / 4) < (39 / 100 : ℝ) ∧
      (83 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 4) ∧
        jlmsCoherenceFrac 1 (3 / 4) (1 / 4) < (86 / 100 : ℝ) ∧
      (144 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 4) ∧
        petzDepolErrFormula 1 (3 / 4) (1 / 4) < (146 / 1000 : ℝ)) ∧
     ((66 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 2) ∧
        jlmsTotalDefect 1 (3 / 4) (1 / 2) < (69 / 100 : ℝ) ∧
      (55 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 2) ∧
        jlmsCoherenceDefect 1 (1 / 2) < (58 / 100 : ℝ) ∧
      (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 2) ∧
        jlmsCoherenceFrac 1 (3 / 4) (1 / 2) < (85 / 100 : ℝ) ∧
      (380 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 2) ∧
        petzDepolErrFormula 1 (3 / 4) (1 / 2) < (383 / 1000 : ℝ)) ∧
     ((78 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (3 / 4) ∧
        jlmsTotalDefect 1 (3 / 4) (3 / 4) < (81 / 100 : ℝ) ∧
      (65 / 100 : ℝ) < jlmsCoherenceDefect 1 (3 / 4) ∧
        jlmsCoherenceDefect 1 (3 / 4) < (68 / 100 : ℝ) ∧
      (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (3 / 4) ∧
        jlmsCoherenceFrac 1 (3 / 4) (3 / 4) < (84 / 100 : ℝ) ∧
      (559 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (3 / 4) ∧
        petzDepolErrFormula 1 (3 / 4) (3 / 4) < (562 / 1000 : ℝ))) := by
  refine ⟨?_, ?_, s7_holo_erasure_cap, ⟨s7_pt_10, s7_pt_15, s7_pt_14, s7_pt_12, s7_pt_34⟩⟩
  · intro p_e hp0 hp1
    refine ⟨s7_erasure_cptp p_e hp0 hp1, fun ρ σ hρ hσ hσPos hEσ => ?_⟩
    have hrec := s7_erasure_petz p_e hp0 hp1 ρ σ hρ hσ hσPos hEσ
    exact ⟨hrec, by rw [hrec]; exact s7_erasure_frob p_e ρ σ⟩
  · intro ρ σ p₁ p₂ hne hp₁ hlt _
    have hpos : 0 < aqecFrobDistSq σ ρ := c42_frobDistSq_pos (Ne.symm hne)
    nlinarith [mul_pos (show 0 < p₂ - p₁ by linarith) (show 0 < p₁ + p₂ by linarith)]

-- -----------------------------------------------------------------------------
-- Section E: Grand Synthesis target_57
-- -----------------------------------------------------------------------------

theorem target_57 :
    (∀ {n m ι : Type}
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
          0 < jlmsTotalDefect r q p) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply K σ).IsHermitian)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ),
        petzRecoveryMap K σ hσ hNσ (aqecKrausApply K σ) = σ ∧
        (∀ X : Matrix m m ℂ, (petzRecoveryMap K σ hσ hNσ X).trace = X.trace)) ∧
    (∀ {n m : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
        (V : Matrix m n ℂ) (σ : Matrix n n ℂ)
        (hV : aqecIsIsometry V) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply (fun _ : Unit => V) σ).IsHermitian),
        ∀ ρ : Matrix n n ℂ,
          petzRecoveryMap (fun _ : Unit => V) σ hσ hNσ
            (aqecKrausApply (fun _ : Unit => V) ρ) = ρ) ∧
    (∀ (r q p : ℝ), 0 < r → r ≤ 1 → 0 < q → q < 1 → 0 < p → p < 1 →
        ∃ (hσ : (aqecDiagRef q).IsHermitian)
          (hDσ : (aqecKrausApply (aqecDephaseKraus p) (aqecDiagRef q)).IsHermitian)
          (hNσ : (aqecKrausApply (aqecDepolKraus p) (aqecDiagRef q)).IsHermitian),
          petzRecoveryMap (aqecDephaseKraus p) (aqecDiagRef q) hσ hDσ
            (aqecDephaseChannel p (aqecCohState r)) = aqecCohState ((1 - p) ^ 2 * r) ∧
          aqecFrobDistSq
            (petzRecoveryMap (aqecDephaseKraus p) (aqecDiagRef q) hσ hDσ
              (aqecDephaseChannel p (aqecCohState r)))
            (aqecCohState r) = (1 / 2 : ℝ) * r ^ 2 * p ^ 2 * (2 - p) ^ 2 ∧
          0 < (1 / 2 : ℝ) * r ^ 2 * p ^ 2 * (2 - p) ^ 2 ∧
          aqecFrobDistSq
            (petzRecoveryMap (aqecDepolKraus p) (aqecDiagRef q) hσ hNσ
              (aqecDepolChannel p (aqecCohState r)))
            (aqecCohState r) = petzDepolErrFormula r q p) ∧
    (∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
        jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
        (1 / 2 : ℝ) < jlmsCoherenceFrac 1 q p) ∧
    (∀ (q : ℝ), 0 < q → q < 1 → q * (1 - q) < 1 / 16 →
        jlmsCoherenceDefect 1 1 < jlmsModDefect q 1 ∧
        (∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ jlmsModDefect q p₀ < jlmsCoherenceDefect 1 p₀) ∧
        (∃ p_c : ℝ, 0 < p_c ∧ p_c < 1 ∧
          jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c ∧
          jlmsCoherenceFrac 1 q p_c = 1 / 2)) ∧
    ((85 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 10) ∧
      jlmsCoherenceFrac 1 (3 / 4) (1 / 10) < (88 / 100 : ℝ) ∧
     (83 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 4) ∧
      jlmsCoherenceFrac 1 (3 / 4) (1 / 4) < (86 / 100 : ℝ) ∧
     (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 2) ∧
      jlmsCoherenceFrac 1 (3 / 4) (1 / 2) < (85 / 100 : ℝ) ∧
     (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (3 / 4) ∧
      jlmsCoherenceFrac 1 (3 / 4) (3 / 4) < (84 / 100 : ℝ)) ∧
    (∀ (p_e : ℝ), 0 < p_e → p_e < 1 →
        aqecIsCPTP (aqecErasureKraus p_e) ∧
        (∀ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
           (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
           (hσPos : aqecIsFullRankPos σ hσ.1)
           (hEσ : (aqecKrausApply (aqecErasureKraus p_e) σ).IsHermitian),
          petzRecoveryMap (aqecErasureKraus p_e) σ hσ.1 hEσ
            (aqecKrausApply (aqecErasureKraus p_e) ρ) =
            ((1 - p_e : ℝ) : ℂ) • ρ + (p_e : ℂ) • σ ∧
          aqecFrobDistSq
            (petzRecoveryMap (aqecErasureKraus p_e) σ hσ.1 hEσ
              (aqecKrausApply (aqecErasureKraus p_e) ρ)) ρ =
            p_e ^ 2 * aqecFrobDistSq σ ρ)) ∧
    (∀ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (p₁ p₂ : ℝ),
        ρ ≠ σ → 0 ≤ p₁ → p₁ < p₂ → p₂ ≤ 1 →
        p₁ ^ 2 * aqecFrobDistSq σ ρ < p₂ ^ 2 * aqecFrobDistSq σ ρ) ∧
    (∀ (cutSize bondDim : ℕ), 1 ≤ cutSize → 2 ≤ bondDim →
        (∀ p_e : ℝ, 0 < aqecHoloErasureCap p_e cutSize bondDim ↔ p_e < 1 / 2) ∧
        (∀ p_e : ℝ, 1 / 2 ≤ p_e → aqecHoloErasureCap p_e cutSize bondDim = 0) ∧
        (∀ p₁ p₂ : ℝ, 0 ≤ p₁ → p₁ < p₂ → p₂ ≤ 1 / 2 →
          aqecHoloErasureCap p₂ cutSize bondDim < aqecHoloErasureCap p₁ cutSize bondDim) ∧
        (∀ p_e : ℝ, 0 ≤ p_e → p_e ≤ 1 / 2 →
          aqecHoloErasureCap p_e cutSize bondDim ≤
            ((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ) ∧
          ((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ) -
            aqecHoloErasureCap p_e cutSize bondDim =
            2 * p_e * (((cutSize : ℕ) : ℝ) * Real.log ((bondDim : ℕ) : ℝ)))) ∧
    (((22 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 10) ∧
        jlmsTotalDefect 1 (3 / 4) (1 / 10) < (24 / 100 : ℝ) ∧
      (19 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 10) ∧
        jlmsCoherenceDefect 1 (1 / 10) < (21 / 100 : ℝ) ∧
      (85 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 10) ∧
        jlmsCoherenceFrac 1 (3 / 4) (1 / 10) < (88 / 100 : ℝ) ∧
      (29 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 10) ∧
        petzDepolErrFormula 1 (3 / 4) (1 / 10) < (31 / 1000 : ℝ)) ∧
     ((37 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 5) ∧
        jlmsTotalDefect 1 (3 / 4) (1 / 5) < (39 / 100 : ℝ) ∧
      (31 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 5) ∧
        jlmsCoherenceDefect 1 (1 / 5) < (34 / 100 : ℝ) ∧
      (84 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 5) ∧
        jlmsCoherenceFrac 1 (3 / 4) (1 / 5) < (87 / 100 : ℝ) ∧
      (100 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 5) ∧
        petzDepolErrFormula 1 (3 / 4) (1 / 5) < (102 / 1000 : ℝ)) ∧
     ((43 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 4) ∧
        jlmsTotalDefect 1 (3 / 4) (1 / 4) < (46 / 100 : ℝ) ∧
      (36 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 4) ∧
        jlmsCoherenceDefect 1 (1 / 4) < (39 / 100 : ℝ) ∧
      (83 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 4) ∧
        jlmsCoherenceFrac 1 (3 / 4) (1 / 4) < (86 / 100 : ℝ) ∧
      (144 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 4) ∧
        petzDepolErrFormula 1 (3 / 4) (1 / 4) < (146 / 1000 : ℝ)) ∧
     ((66 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 2) ∧
        jlmsTotalDefect 1 (3 / 4) (1 / 2) < (69 / 100 : ℝ) ∧
      (55 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 2) ∧
        jlmsCoherenceDefect 1 (1 / 2) < (58 / 100 : ℝ) ∧
      (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 2) ∧
        jlmsCoherenceFrac 1 (3 / 4) (1 / 2) < (85 / 100 : ℝ) ∧
      (380 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (1 / 2) ∧
        petzDepolErrFormula 1 (3 / 4) (1 / 2) < (383 / 1000 : ℝ)) ∧
     ((78 / 100 : ℝ) < jlmsTotalDefect 1 (3 / 4) (3 / 4) ∧
        jlmsTotalDefect 1 (3 / 4) (3 / 4) < (81 / 100 : ℝ) ∧
      (65 / 100 : ℝ) < jlmsCoherenceDefect 1 (3 / 4) ∧
        jlmsCoherenceDefect 1 (3 / 4) < (68 / 100 : ℝ) ∧
      (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (3 / 4) ∧
        jlmsCoherenceFrac 1 (3 / 4) (3 / 4) < (84 / 100 : ℝ) ∧
      (559 / 1000 : ℝ) < petzDepolErrFormula 1 (3 / 4) (3 / 4) ∧
        petzDepolErrFormula 1 (3 / 4) (3 / 4) < (562 / 1000 : ℝ))) :=
  ⟨target_53.1, target_53.2.1, target_53.2.2,
   target_54.1, target_54.2.1, target_54.2.2,
   target_55.1, target_55.2.1, target_55.2.2,
   target_56.1, target_56.2.1, target_56.2.2.1, target_56.2.2.2⟩

noncomputable def aqecMatLog {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ

theorem aqec58_frobSq_eq_sum {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    aqecFrobNormSq A = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [aqecFrobNormSq]

theorem aqec58_frobSq_nonneg {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    0 ≤ aqecFrobNormSq A := by
  rw [aqec58_frobSq_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem aqec58_frobSq_eq_zero_iff {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    aqecFrobNormSq (A - B) = 0 ↔ A = B := by
  rw [aqec58_frobSq_eq_sum]
  constructor
  · intro h
    have h1 : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, Complex.normSq ((A - B) i j) = 0 := by
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun i => ∑ j, Complex.normSq ((A - B) i j))
        (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)).mp h
      intro i hi j hj
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Complex.normSq_nonneg _)).mp (h2 i hi) j hj
    ext i j
    have := h1 i (Finset.mem_univ i) j (Finset.mem_univ j)
    rw [Complex.normSq_eq_zero] at this
    simp [Matrix.sub_apply, sub_eq_zero] at this ⊢
    exact this
  · intro h
    rw [h, sub_self]
    simp

theorem aqec58_scalar {u v : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (1 / 2) * (u - v) ^ 2 ≤ u * Real.log (u / v) - (u - v) := by
  set f : ℝ → ℝ := fun x => x * Real.log (x / v) - (x - v) - (1 / 2) * (x - v) ^ 2 with hf
  have hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x := by
    intro x hx
    have hne : x / v ≠ 0 := by positivity
    unfold f
    fun_prop (disch := assumption)
  have hfderiv : ∀ x : ℝ, 0 < x → deriv f x = Real.log (x / v) - (x - v) := by
    intro x hx
    have hlog : HasDerivAt (fun y : ℝ => Real.log (y / v)) (x⁻¹) x := by
      have h1 := (Real.hasDerivAt_log (show x / v ≠ 0 by positivity)).comp x
        ((hasDerivAt_id x).div_const v)
      have h2 : v / x * v⁻¹ = x⁻¹ := by field_simp
      have h1' : HasDerivAt (fun y : ℝ => Real.log (y / v)) (v / x * v⁻¹) x := by
        simpa [Function.comp_def] using h1
      rwa [h2] at h1'
    have hmul : HasDerivAt (fun y : ℝ => y * Real.log (y / v)) (Real.log (x / v) + 1) x := by
      have h3 := (hasDerivAt_id x).mul hlog
      have h4 : x * x⁻¹ = 1 := by field_simp
      have h3' : HasDerivAt (fun y : ℝ => y * Real.log (y / v)) (Real.log (x / v) + x * x⁻¹) x := by
        simpa [Pi.mul_def] using h3
      rwa [h4] at h3'
    have hsub : HasDerivAt (fun y : ℝ => y * Real.log (y / v) - (y - v) - (1 / 2) * (y - v) ^ 2)
        (Real.log (x / v) - (x - v)) x := by
      have ha := hmul.sub ((hasDerivAt_id x).sub_const v)
      have hb : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (y - v) ^ 2) (x - v) x := by
        have h5 := (((hasDerivAt_id x).sub_const v).pow 2).const_mul (1 / 2 : ℝ)
        simpa using h5
      have h6 := ha.sub hb
      have h6' : HasDerivAt (fun y : ℝ => y * Real.log (y / v) - (y - v) - (1 / 2) * (y - v) ^ 2)
          (Real.log (x / v) - (x - v)) x := by
        convert h6 using 1
        · funext y; simp [Pi.sub_def]
        · simp
      exact h6'
    exact hsub.deriv
  have hsign1 : ∀ x : ℝ, 0 < x → x ≤ 1 → v ≤ x → 0 ≤ Real.log (x / v) - (x - v) := by
    intro x hx0 hx1 hvx
    have hlog : 1 - v / x ≤ Real.log (x / v) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < x / v by positivity)
      have h2 : (x / v)⁻¹ = v / x := by rw [inv_div]
      rwa [h2] at h
    have hge : x - v ≤ 1 - v / x := by
      have hnonneg : (0 : ℝ) ≤ (1 - x) * (1 - v / x) := by
        apply mul_nonneg (by linarith)
        rw [sub_nonneg, div_le_one hx0]
        exact hvx
      have heq : (1 - x) * (1 - v / x) = (1 - v / x) - (x - v) := by
        field_simp
      linarith
    linarith
  have hsign2 : ∀ x : ℝ, 0 < x → x ≤ v → Real.log (x / v) - (x - v) ≤ 0 := by
    intro x hx0 hvx
    have hlog : Real.log (x / v) ≤ x / v - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hle : x / v - 1 ≤ x - v := by
      have h1 : x / v - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one (by positivity : (0 : ℝ) < v)]
        exact hvx
      have h2 : x / v - 1 ≤ v * (x / v - 1) := by nlinarith [h1, hv1, hv0]
      have heq : v * (x / v - 1) = x - v := by field_simp
      linarith
    linarith
  have hfv : f v = 0 := by simp [hf]
  rcases le_total u v with huv | huv
  · rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hanti : AntitoneOn f (Set.Ioc 0 v) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 v)
        · intro x hx
          exact (hdiff x hx.1).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          exact (hdiff x hx.1).differentiableWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          rw [hfderiv x hx.1]
          exact hsign2 x hx.1 hx.2.le
      have hle := hanti (show u ∈ Set.Ioc 0 v from ⟨hu0, huv⟩)
        (show v ∈ Set.Ioc 0 v from ⟨hv0, le_refl v⟩) huv
      rw [hfv] at hle
      have : (0 : ℝ) ≤ f u := hle
      simp only [hf] at this
      linarith
  · rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hv1' : v < 1 := lt_of_lt_of_le hlt hu1
      have hmono : MonotoneOn f (Set.Icc v 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc v 1)
        · intro x hx
          exact (hdiff x (lt_of_lt_of_le hv0 hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hdiff x (lt_trans hv0 hx.1)).differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [hfderiv x (lt_trans hv0 hx.1)]
          exact hsign1 x (lt_trans hv0 hx.1) hx.2.le hx.1.le
      have hle := hmono (show v ∈ Set.Icc v 1 from ⟨le_refl v, hv1⟩)
        (show u ∈ Set.Icc v 1 from ⟨huv, hu1⟩) huv
      rw [hfv] at hle
      have : (0 : ℝ) ≤ f u := hle
      simp only [hf] at this
      linarith

theorem aqec58_unitary_star_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 ∧
      (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  constructor
  · simpa [Matrix.star_eq_conjTranspose] using h
  · have h2 := Matrix.mem_unitaryGroup_iff.mp U.2
    simpa [Matrix.star_eq_conjTranspose] using h2

theorem aqec59_bernoulli {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * x ≤ (1 - x) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    have h1 : (1 - x) ^ (k + 1) = (1 - x) ^ k * (1 - x) := by rw [pow_succ]
    have h2 : (0 : ℝ) ≤ 1 - x := by linarith
    have h3 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) := by
      by_cases hk : (1 : ℝ) - (k : ℝ) * x ≤ 0
      · have : (1 - (k : ℝ) * x) * (1 - x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hk h2
        refine le_trans this ?_
        exact mul_nonneg (pow_nonneg h2 k) h2
      · push Not at hk
        exact mul_le_mul_of_nonneg_right ih h2
    have h4 : (1 - ((k + 1 : ℕ) : ℝ) * x) ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]
    refine le_trans h4 ?_
    rw [h1]
    exact h3

theorem c52_aqec58_col_single {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (j : n) :
    (U : Matrix n n ℂ)ᴴ *ᵥ (fun k => (U : Matrix n n ℂ) k j) = Pi.single j 1 := by
  have hU := (aqec58_unitary_star_mul U).1
  funext i
  have hij : ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) i j =
      (1 : Matrix n n ℂ) i j := by rw [hU]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.single_apply] at hij ⊢
  rw [hij]
  simp [Matrix.one_apply, eq_comm]

theorem c52_aqec58_unitary_mulVec_single {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (j : n) :
    (U : Matrix n n ℂ) *ᵥ Pi.single j (1 : ℂ) = fun k => (U : Matrix n n ℂ) k j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem c52_aqec58_matLog_mulVec_col {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (j : n) :
    aqecMatLog A hA *ᵥ (fun k => (hA.eigenvectorUnitary : Matrix n n ℂ) k j) =
      (Real.log (hA.eigenvalues j) : ℂ) •
        (fun k => (hA.eigenvectorUnitary : Matrix n n ℂ) k j) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set lam : n → ℝ := hA.eigenvalues with hlamdef
  unfold aqecMatLog
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, c52_aqec58_col_single]
  have hdiag : Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) *ᵥ Pi.single j (1 : ℂ) =
      (Real.log (lam j) : ℂ) • Pi.single j (1 : ℂ) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [Matrix.mulVec_diagonal, Pi.single_apply]
    · simp [Matrix.mulVec_diagonal, Pi.single_apply, hi, Ne.symm hi]
  rw [hdiag, Matrix.mulVec_smul, c52_aqec58_unitary_mulVec_single]

theorem c52_aqec58_spectral_mulVec_col {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (j : n) :
    A *ᵥ (fun k => (hA.eigenvectorUnitary : Matrix n n ℂ) k j) =
      (hA.eigenvalues j : ℂ) • (fun k => (hA.eigenvectorUnitary : Matrix n n ℂ) k j) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set lam : n → ℝ := hA.eigenvalues with hlamdef
  have hspec : A = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := hA.spectral_theorem
  have h1 : A *ᵥ (fun k => U k j) = (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) *ᵥ (fun k => U k j) := by
    rw [hspec]
  rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, c52_aqec58_col_single]
  have hdiag : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ Pi.single j (1 : ℂ) =
      (hA.eigenvalues j : ℂ) • Pi.single j (1 : ℂ) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [Matrix.mulVec_diagonal, Pi.single_apply]
    · simp [Matrix.mulVec_diagonal, Pi.single_apply, hi, Ne.symm hi]
  rw [hdiag, Matrix.mulVec_smul, c52_aqec58_unitary_mulVec_single]

theorem c52_aqec58_trace_isometry {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (V : Matrix m n ℂ) (hV : Vᴴ * V = 1)
    (X Y : Matrix n n ℂ) :
    ((V * X * Vᴴ) * (V * Y * Vᴴ)).trace = (X * Y).trace := by
  have hmat : (V * X * Vᴴ) * (V * Y * Vᴴ) = V * (X * Y) * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V (Y * Vᴴ), hV]
    simp [Matrix.mul_assoc]
  rw [hmat, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V (X * Y), hV]
  simp

theorem c53_aqec58_trace_matLog_eq_sum {n : Type} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hσ : σ.IsHermitian) :
    (ρ * aqecMatLog σ hσ).trace.re =
      ∑ j, (((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ρ *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) j j).re * Real.log (hσ.eigenvalues j) := by
  set U : Matrix n n ℂ := (hσ.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (fun j => (Real.log (hσ.eigenvalues j) : ℂ))
  have h1 : (ρ * aqecMatLog σ hσ).trace = ((Uᴴ * ρ * U) * D).trace := by
    calc (ρ * aqecMatLog σ hσ).trace
        = ((ρ * U * D) * Uᴴ).trace := by
          dsimp only [aqecMatLog, U, D]
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (ρ * U * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * ρ * U) * D).trace := by simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.mul_diagonal, D]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem c53_aqec58_quad_form {n : Type} [Fintype n] [DecidableEq n]
    (U ρ : Matrix n n ℂ) (j : n) :
    (Uᴴ * ρ * U) j j = ∑ k, ∑ l, star (U k j) * ρ k l * U l j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem c53_aqec58_trace_self_matLog {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    (ρ * aqecMatLog ρ hρ).trace.re =
      ∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) := by
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ)
  set D1 : Matrix n n ℂ := Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))
  set D2 : Matrix n n ℂ := Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ))
  have hU1 : Uᴴ * U = 1 := (aqec58_unitary_star_mul hρ.eigenvectorUnitary).1
  have hρeq : ρ = U * D1 * Uᴴ := hρ.spectral_theorem
  have h1 : (ρ * aqecMatLog ρ hρ).trace = (D1 * D2).trace := by
    calc (ρ * aqecMatLog ρ hρ).trace
        = ((U * D1 * Uᴴ) * (U * D2 * Uᴴ)).trace := by
          rw [← hρeq]; rfl
      _ = ((U * (D1 * (Uᴴ * U) * D2)) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (D1 * (Uᴴ * U) * D2))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * (D1 * (Uᴴ * U) * D2)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (D1 * D2).trace := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
  rw [h1]
  simp only [D1, D2, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
    Matrix.diagonal_apply_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem c53_mul_conj_eq_normSq (z : ℂ) :
    z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.normSq_apply]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

theorem c53_conj_mul_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, c53_mul_conj_eq_normSq]

theorem c53_aqec58_trace_form {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    aqecFrobNormSq A = (Aᴴ * A).trace.re := by
  rw [aqec58_frobSq_eq_sum, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change Complex.normSq (A i j) = (starRingEnd ℂ (A i j) * A i j).re
  rw [c53_conj_mul_eq_normSq, Complex.ofReal_re]

theorem c53_aqec58_frobSq_isometry {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (A : Matrix n n ℂ) :
    aqecFrobNormSq (V * A * Vᴴ) = aqecFrobNormSq A := by
  rw [c53_aqec58_trace_form, c53_aqec58_trace_form]
  have h1 : (V * A * Vᴴ)ᴴ = V * Aᴴ * Vᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1, c52_aqec58_trace_isometry V hV Aᴴ A]

theorem c53_aqec58_trace_diag_conj {n : Type} [Fintype n] [DecidableEq n]
    (U V : Matrix.unitaryGroup n ℂ) (f g : n → ℝ) :
    (((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (f i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
      ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (g j : ℂ)) * (V : Matrix n n ℂ)ᴴ)).trace.re =
      ∑ i, ∑ j, Complex.normSq (((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) i j) * f i * g j := by
  set W : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) with hW
  set Df : Matrix n n ℂ := Matrix.diagonal (fun i => (f i : ℂ))
  set Dg : Matrix n n ℂ := Matrix.diagonal (fun j => (g j : ℂ))
  have htrace : (((U : Matrix n n ℂ) * Df * (U : Matrix n n ℂ)ᴴ) *
      ((V : Matrix n n ℂ) * Dg * (V : Matrix n n ℂ)ᴴ)).trace =
      ((Df * W) * (Dg * Wᴴ)).trace := by
    calc (((U : Matrix n n ℂ) * Df * (U : Matrix n n ℂ)ᴴ) *
            ((V : Matrix n n ℂ) * Dg * (V : Matrix n n ℂ)ᴴ)).trace
        = ((U : Matrix n n ℂ) * (Df * ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) * Dg *
            (V : Matrix n n ℂ)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Df * W * Dg * (V : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ)).trace := by
          rw [Matrix.trace_mul_comm, hW]
      _ = ((Df * W) * (Dg * Wᴴ)).trace := by
          simp only [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
  have hDfW : Df * W = Matrix.of (fun i j => (f i : ℂ) * W i j) := by
    ext i j
    simp only [Df, Matrix.diagonal_mul, Matrix.of_apply]
  have hDgW : Dg * Wᴴ = Matrix.of (fun j i => (g j : ℂ) * star (W i j)) := by
    ext j i
    simp only [Dg, Matrix.diagonal_mul, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [htrace, hDfW, hDgW]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ((f i : ℂ) * W i j * ((g j : ℂ) * starRingEnd ℂ (W i j))).re =
    Complex.normSq (W i j) * f i * g j
  have hterm : (f i : ℂ) * W i j * ((g j : ℂ) * starRingEnd ℂ (W i j)) =
      ((Complex.normSq (W i j) * f i * g j : ℝ) : ℂ) := by
    calc (f i : ℂ) * W i j * ((g j : ℂ) * starRingEnd ℂ (W i j))
        = (W i j * starRingEnd ℂ (W i j)) * (f i : ℂ) * (g j : ℂ) := by ring
      _ = (Complex.normSq (W i j) : ℂ) * (f i : ℂ) * (g j : ℂ) := by
          rw [c53_mul_conj_eq_normSq]
      _ = ((Complex.normSq (W i j) * f i * g j : ℝ) : ℂ) := by push_cast; ring
  rw [hterm, Complex.ofReal_re]

theorem c53_aqec58_matLog_isometry {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (hVA : (V * A * Vᴴ).IsHermitian) :
    aqecMatLog (V * A * Vᴴ) hVA = V * aqecMatLog A hA * Vᴴ := by
  set UA : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  set UV : Matrix m m ℂ := (hVA.eigenvectorUnitary : Matrix m m ℂ)
  have hUAu := aqec58_unitary_star_mul hA.eigenvectorUnitary
  have hUVu := aqec58_unitary_star_mul hVA.eigenvectorUnitary
  have hAeq : A = UA * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * UAᴴ :=
    hA.spectral_theorem
  have hcol : ∀ j : m, aqecMatLog (V * A * Vᴴ) hVA *ᵥ (fun k => UV k j) =
      (V * aqecMatLog A hA * Vᴴ) *ᵥ (fun k => UV k j) := by
    intro j
    set w : m → ℂ := fun k => UV k j
    set μ : ℝ := hVA.eigenvalues j
    set u : n → ℂ := Vᴴ *ᵥ w with hu
    set u' : n → ℂ := UAᴴ *ᵥ u with hu'
    have hLHS : aqecMatLog (V * A * Vᴴ) hVA *ᵥ w = (Real.log μ : ℂ) • w :=
      c52_aqec58_matLog_mulVec_col (V * A * Vᴴ) hVA j
    have hspecV : (V * A * Vᴴ) *ᵥ w = (μ : ℂ) • w :=
      c52_aqec58_spectral_mulVec_col (V * A * Vᴴ) hVA j
    have hAu : A *ᵥ u = (μ : ℂ) • u := by
      have h1 : V *ᵥ (A *ᵥ u) = (μ : ℂ) • w := by
        have h2 : V *ᵥ (A *ᵥ u) = (V * A * Vᴴ) *ᵥ w := by
          rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        rw [h2, hspecV]
      have h3 : Vᴴ *ᵥ (V *ᵥ (A *ᵥ u)) = A *ᵥ u := by
        rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      rw [← h3, h1, Matrix.mulVec_smul, hu]
    have hcoord : ∀ i : n, (hA.eigenvalues i : ℂ) * u' i = (μ : ℂ) * u' i := by
      intro i
      have h1 : (UAᴴ *ᵥ (A *ᵥ u)) i = (hA.eigenvalues i : ℂ) * u' i := by
        have hmul : UAᴴ *ᵥ (A *ᵥ u) =
            Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) *ᵥ u' := by
          calc UAᴴ *ᵥ (A *ᵥ u)
              = UAᴴ *ᵥ ((UA * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * UAᴴ) *ᵥ u) :=
                congrArg (fun M => UAᴴ *ᵥ (M *ᵥ u)) hAeq
            _ = ((UAᴴ * UA) * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * UAᴴ) *ᵥ u := by
                rw [Matrix.mulVec_mulVec]
                simp only [Matrix.mul_assoc]
            _ = (Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * UAᴴ) *ᵥ u := by
                rw [hUAu.1, Matrix.one_mul]
            _ = Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) *ᵥ u' := by
                rw [← Matrix.mulVec_mulVec, ← hu']
        rw [hmul, Matrix.mulVec_diagonal]
      have h2 : (UAᴴ *ᵥ (A *ᵥ u)) i = (μ : ℂ) * u' i := by
        rw [hAu, Matrix.mulVec_smul, ← hu', Pi.smul_apply, smul_eq_mul]
      rw [← h1, h2]
    have hR : (V * aqecMatLog A hA * Vᴴ) *ᵥ w = V *ᵥ (aqecMatLog A hA *ᵥ u) := by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    by_cases hμ : μ = 0
    · have hu0 : u' = 0 := by
        funext i
        have hi := hcoord i
        rw [hμ, Complex.ofReal_zero, zero_mul] at hi
        have hlam : (hA.eigenvalues i : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos i))
        exact (mul_eq_zero.mp hi).resolve_left hlam
      have hu_zero : u = 0 := by
        calc u = (UA * UAᴴ) *ᵥ u := by rw [hUAu.2, Matrix.one_mulVec]
          _ = UA *ᵥ u' := by rw [← Matrix.mulVec_mulVec, ← hu']
          _ = 0 := by rw [hu0, Matrix.mulVec_zero]
      rw [hLHS, hμ, Real.log_zero, Complex.ofReal_zero, zero_smul, hR, hu_zero,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    · have hlog_coord : ∀ i : n, (Real.log (hA.eigenvalues i) : ℂ) * u' i =
          (Real.log μ : ℂ) * u' i := by
        intro i
        by_cases hui : u' i = 0
        · rw [hui, mul_zero, mul_zero]
        · have hi := mul_right_cancel₀ hui (hcoord i)
          have hreal : hA.eigenvalues i = μ := Complex.ofReal_injective hi
          rw [hreal]
      have hLu : aqecMatLog A hA *ᵥ u = (Real.log μ : ℂ) • u := by
        have h1 : UAᴴ *ᵥ (aqecMatLog A hA *ᵥ u) = (Real.log μ : ℂ) • u' := by
          have hmul : UAᴴ *ᵥ (aqecMatLog A hA *ᵥ u) =
              Matrix.diagonal (fun k => (Real.log (hA.eigenvalues k) : ℂ)) *ᵥ u' := by
            calc UAᴴ *ᵥ (aqecMatLog A hA *ᵥ u)
                = UAᴴ *ᵥ ((UA * Matrix.diagonal (fun k => (Real.log (hA.eigenvalues k) : ℂ)) *
                    UAᴴ) *ᵥ u) := rfl
              _ = ((UAᴴ * UA) * Matrix.diagonal (fun k => (Real.log (hA.eigenvalues k) : ℂ)) *
                    UAᴴ) *ᵥ u := by
                  rw [Matrix.mulVec_mulVec]
                  simp only [Matrix.mul_assoc]
              _ = (Matrix.diagonal (fun k => (Real.log (hA.eigenvalues k) : ℂ)) * UAᴴ) *ᵥ u := by
                  rw [hUAu.1, Matrix.one_mul]
              _ = Matrix.diagonal (fun k => (Real.log (hA.eigenvalues k) : ℂ)) *ᵥ u' := by
                  rw [← Matrix.mulVec_mulVec, ← hu']
          rw [hmul]
          funext i
          rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hlog_coord i]
        calc aqecMatLog A hA *ᵥ u
            = (UA * UAᴴ) *ᵥ (aqecMatLog A hA *ᵥ u) := by rw [hUAu.2, Matrix.one_mulVec]
          _ = UA *ᵥ (UAᴴ *ᵥ (aqecMatLog A hA *ᵥ u)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = UA *ᵥ ((Real.log μ : ℂ) • u') := by rw [h1]
          _ = (Real.log μ : ℂ) • (UA *ᵥ u') := Matrix.mulVec_smul _ _ _
          _ = (Real.log μ : ℂ) • ((UA * UAᴴ) *ᵥ u) := by rw [hu', Matrix.mulVec_mulVec]
          _ = (Real.log μ : ℂ) • u := by rw [hUAu.2, Matrix.one_mulVec]
      have hVu : V *ᵥ u = w := by
        have h1 : V *ᵥ (A *ᵥ u) = (μ : ℂ) • w := by
          rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hspecV]
        have h2 : V *ᵥ (A *ᵥ u) = (μ : ℂ) • (V *ᵥ u) := by
          rw [hAu, Matrix.mulVec_smul]
        have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
        exact smul_right_injective (m → ℂ) hμC (h2.symm.trans h1)
      rw [hLHS, hR, hLu, Matrix.mulVec_smul, hVu]
  have hmulUV : aqecMatLog (V * A * Vᴴ) hVA * UV = (V * aqecMatLog A hA * Vᴴ) * UV := by
    ext i j
    have hj := congrFun (hcol j) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj
  calc aqecMatLog (V * A * Vᴴ) hVA
      = aqecMatLog (V * A * Vᴴ) hVA * (UV * UVᴴ) := by rw [hUVu.2, Matrix.mul_one]
    _ = (aqecMatLog (V * A * Vᴴ) hVA * UV) * UVᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = ((V * aqecMatLog A hA * Vᴴ) * UV) * UVᴴ := by rw [hmulUV]
    _ = (V * aqecMatLog A hA * Vᴴ) * (UV * UVᴴ) := Matrix.mul_assoc _ _ _
    _ = V * aqecMatLog A hA * Vᴴ := by rw [hUVu.2, Matrix.mul_one]

theorem c53_aqec58_vnEntropy_eq {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    aqecVnEntropy ρ hρ = -(ρ * aqecMatLog ρ hρ).trace.re := by
  dsimp only [aqecVnEntropy, aqecMatLog]
  congr 1
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ)
  have hUu := aqec58_unitary_star_mul hρ.eigenvectorUnitary
  have htr : (ρ * (U * Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) * Uᴴ)).trace =
      (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ))).trace := by
    calc (ρ * (U * Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) * Uᴴ)).trace
        = ((U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) * Uᴴ)).trace := by
          have hspec : ρ = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ :=
            hρ.spectral_theorem
          rw [← hspec]
      _ = (U * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ))) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * 1 *
            Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ))))).trace := by
          rw [hUu.1, Matrix.trace_mul_comm]
      _ = ((Uᴴ * U) * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)))).trace := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ))).trace := by
          rw [hUu.1, Matrix.one_mul]
  rw [htr, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem c53_aqec58_sum_eigs_eq_trace_re {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues i = A.trace.re := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hUu := aqec58_unitary_star_mul hA.eigenvectorUnitary
  have htr : A.trace = (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
    calc A.trace
        = (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ).trace := by
          have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ :=
            hA.spectral_theorem
          rw [← hspec]
      _ = (Uᴴ * (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)))).trace := by
          rw [Matrix.trace_mul_comm]
      _ = ((Uᴴ * U) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
          rw [hUu.1, Matrix.one_mul]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum,
    Complex.ofReal_re]

theorem c53_aqec58_overlap_row_col {n : Type} [Fintype n] [DecidableEq n]
    (U V : Matrix.unitaryGroup n ℂ) :
    (∀ i, ∑ j, Complex.normSq (((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) i j) = 1) ∧
    (∀ j, ∑ i, Complex.normSq (((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) i j) = 1) := by
  set W : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)
  have hUu := aqec58_unitary_star_mul U
  have hVu := aqec58_unitary_star_mul V
  have hWW : W * Wᴴ = 1 := by
    calc W * Wᴴ
        = (U : Matrix n n ℂ)ᴴ * ((V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ) := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) := by rw [hVu.2, Matrix.mul_one]
      _ = 1 := hUu.1
  have hWhW : Wᴴ * W = 1 := by
    calc Wᴴ * W
        = (V : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * (V : Matrix n n ℂ) := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) := by rw [hUu.2, Matrix.mul_one]
      _ = 1 := hVu.1
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hi := congrArg Complex.re (congrFun (congrFun hWW i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Complex.normSq (W i j) = (W i j * starRingEnd ℂ (W i j)).re
    rw [c53_mul_conj_eq_normSq, Complex.ofReal_re]
  · have hj := congrArg Complex.re (congrFun (congrFun hWhW j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Complex.normSq (W i j) = (starRingEnd ℂ (W i j) * W i j).re
    rw [c53_conj_mul_eq_normSq, Complex.ofReal_re]

theorem c53_aqec58_frobSq_sub_hermitian {n : Type} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    aqecFrobNormSq (ρ - σ) = (ρ * ρ).trace.re + (σ * σ).trace.re - 2 * (ρ * σ).trace.re := by
  rw [c53_aqec58_trace_form]
  have hsub : (ρ - σ)ᴴ = ρ - σ := by
    rw [Matrix.conjTranspose_sub, hρ.eq, hσ.eq]
  rw [hsub]
  have hexp : (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  rw [Matrix.trace_mul_comm σ ρ]
  ring

theorem c53_aqec58_trace_sq_hermitian {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ i, hA.eigenvalues i ^ 2 := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hUu := aqec58_unitary_star_mul hA.eigenvectorUnitary
  have hAeq : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ :=
    hA.spectral_theorem
  have htr : (A * A).trace =
      (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
    calc (A * A).trace
        = ((U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ)).trace := by
          rw [← hAeq]
      _ = (U * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * 1 *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))))).trace := by
          rw [hUu.1, Matrix.trace_mul_comm]
      _ = ((Uᴴ * U) * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)))).trace := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
          rw [hUu.1, Matrix.one_mul]
  rw [htr, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, sq]

theorem c54_aqec58_frobSq_spectral {n : Type} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    aqecFrobNormSq (ρ - σ) =
      ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          (hρ.eigenvalues i - hσ.eigenvalues j) ^ 2 := by
  rw [c53_aqec58_frobSq_sub_hermitian ρ σ hρ hσ,
      c53_aqec58_trace_sq_hermitian ρ hρ,
      c53_aqec58_trace_sq_hermitian σ hσ]
  have hρ_eq : ρ = (hρ.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hρ.spectral_theorem
  have hσ_eq : σ = (hσ.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) *
      (hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hσ.spectral_theorem
  have htr : (ρ * σ).trace.re =
      ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          hρ.eigenvalues i * hσ.eigenvalues j := by
    conv_lhs => rw [hρ_eq, hσ_eq]
    exact c53_aqec58_trace_diag_conj hρ.eigenvectorUnitary hσ.eigenvectorUnitary
      hρ.eigenvalues hσ.eigenvalues
  rw [htr]
  have hrc := c53_aqec58_overlap_row_col hρ.eigenvectorUnitary hσ.eigenvectorUnitary
  have h1 : ∑ i, hρ.eigenvalues i ^ 2 =
      ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) * hρ.eigenvalues i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrc.1 i, one_mul]
  have h2 : ∑ j, hσ.eigenvalues j ^ 2 =
      ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) * hσ.eigenvalues j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hrc.2 j, one_mul]
  rw [h1, h2]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem c54_aqec58_pinsker_trace_form {n : Type} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hρ_tr : ∑ i, hρ.eigenvalues i = 1) (hσ_tr : ∑ j, hσ.eigenvalues j = 1)
    (hρ_pos : ∀ i, 0 < hρ.eigenvalues i) (hσ_pos : ∀ j, 0 < hσ.eigenvalues j) :
    (1 / 2 : ℝ) * aqecFrobNormSq (ρ - σ) ≤
      (ρ * aqecMatLog ρ hρ).trace.re -
        ∑ i, ∑ j,
          Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
            hρ.eigenvalues i * Real.log (hσ.eigenvalues j) := by
  have hρ_le : ∀ i, hρ.eigenvalues i ≤ 1 := fun i => by
    rw [← hρ_tr]
    exact Finset.single_le_sum (fun k _ => le_of_lt (hρ_pos k)) (Finset.mem_univ i)
  have hσ_le : ∀ j, hσ.eigenvalues j ≤ 1 := fun j => by
    rw [← hσ_tr]
    exact Finset.single_le_sum (fun k _ => le_of_lt (hσ_pos k)) (Finset.mem_univ j)
  rw [c54_aqec58_frobSq_spectral ρ σ hρ hσ, c53_aqec58_trace_self_matLog ρ hρ]
  have hrc := c53_aqec58_overlap_row_col hρ.eigenvectorUnitary hσ.eigenvectorUnitary
  have hlog_self : ∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) =
      ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          (hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrc.1 i, one_mul]
  have hcancel : ∑ i, ∑ j,
      Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
        (hρ.eigenvalues i - hσ.eigenvalues j) = 0 := by
    have hA : ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) * hρ.eigenvalues i = 1 := by
      have : ∀ i, ∑ j,
          Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) * hρ.eigenvalues i = hρ.eigenvalues i := by
        intro i
        rw [← Finset.sum_mul, hrc.1 i, one_mul]
      simp_rw [this]
      exact hρ_tr
    have hB : ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) * hσ.eigenvalues j = 1 := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i,
          Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) * hσ.eigenvalues j = hσ.eigenvalues j := by
        intro j
        rw [← Finset.sum_mul, hrc.2 j, one_mul]
      simp_rw [this]
      exact hσ_tr
    have hsplit : ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          (hρ.eigenvalues i - hσ.eigenvalues j) =
        (∑ i, ∑ j, Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) * hρ.eigenvalues i) -
        (∑ i, ∑ j, Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) * hσ.eigenvalues j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit, hA, hB, sub_self]
  have hrhs : ∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
      ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          hρ.eigenvalues i * Real.log (hσ.eigenvalues j) =
      ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          (hρ.eigenvalues i * Real.log (hρ.eigenvalues i / hσ.eigenvalues j) -
            (hρ.eigenvalues i - hσ.eigenvalues j)) := by
    rw [hlog_self]
    have hsub : ∑ i, ∑ j,
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          (hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) -
        ∑ i, ∑ j,
          Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
            hρ.eigenvalues i * Real.log (hσ.eigenvalues j) =
        ∑ i, ∑ j,
          Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) *
            (hρ.eigenvalues i * Real.log (hρ.eigenvalues i / hσ.eigenvalues j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.log_div (ne_of_gt (hρ_pos i)) (ne_of_gt (hσ_pos j))]
      ring
    rw [hsub, ← sub_zero (∑ i, ∑ j, _), ← hcancel, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsc := aqec58_scalar (hρ_pos i) (hρ_le i) (hσ_pos j) (hσ_le j)
  have hP : 0 ≤ Complex.normSq (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j) := Complex.normSq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsc hP
  linarith

theorem c54_aqec58_modEnergy_eq {n : Type} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hσ : σ.IsHermitian) :
    aqecModEnergy ρ σ hσ = -(ρ * aqecMatLog σ hσ).trace.re := by
  rw [c53_aqec58_trace_matLog_eq_sum ρ σ hσ]
  unfold aqecModEnergy
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [c53_aqec58_quad_form (hσ.eigenvectorUnitary : Matrix n n ℂ) ρ j, mul_comm]
  congr 2

theorem c54_aqec58_pinsker {n : Type} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ)
    (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
    (hρpos : aqecIsFullRankPos ρ hρ.1) (hσpos : aqecIsFullRankPos σ hσ.1) :
    (1 / 2 : ℝ) * aqecFrobNormSq (ρ - σ) ≤ aqecQRelEntropy ρ σ hρ.1 hσ.1 ∧
    (aqecQRelEntropy ρ σ hρ.1 hσ.1 = 0 → ρ = σ) := by
  have hρ_tr : ∑ i, hρ.1.eigenvalues i = 1 := by
    rw [c53_aqec58_sum_eigs_eq_trace_re ρ hρ.1, hρ.2.2, Complex.one_re]
  have hσ_tr : ∑ j, hσ.1.eigenvalues j = 1 := by
    rw [c53_aqec58_sum_eigs_eq_trace_re σ hσ.1, hσ.2.2, Complex.one_re]
  have hpin := c54_aqec58_pinsker_trace_form ρ σ hρ.1 hσ.1 hρ_tr hσ_tr hρpos hσpos
  have hrel : aqecQRelEntropy ρ σ hρ.1 hσ.1 =
      (ρ * aqecMatLog ρ hρ.1).trace.re -
        ∑ i, ∑ j,
          Complex.normSq (((hρ.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hσ.1.eigenvectorUnitary : Matrix n n ℂ)) i j) *
            hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j) := by
    rw [c53_aqec58_trace_self_matLog ρ hρ.1]
    unfold aqecQRelEntropy
    congr 1
  rw [← hrel] at hpin
  refine ⟨hpin, fun h0 => ?_⟩
  have hnn : 0 ≤ aqecFrobNormSq (ρ - σ) := aqec58_frobSq_nonneg (ρ - σ)
  have hfz : aqecFrobNormSq (ρ - σ) = 0 := by linarith
  exact (aqec58_frobSq_eq_zero_iff ρ σ).mp hfz

theorem c54_aqec58_isometry_qrel {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1)
    (ρ σ : Matrix n n ℂ)
    (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
    (hρpos : aqecIsFullRankPos ρ hρ.1) (hσpos : aqecIsFullRankPos σ hσ.1)
    (hVρ : (V * ρ * Vᴴ).IsHermitian) (hVσ : (V * σ * Vᴴ).IsHermitian) :
    aqecQRelEntropy (V * ρ * Vᴴ) (V * σ * Vᴴ) hVρ hVσ = aqecQRelEntropy ρ σ hρ.1 hσ.1 := by
  rw [target_53.2.1 _ _ hVρ hVσ, target_53.2.1 _ _ hρ.1 hσ.1,
      c54_aqec58_modEnergy_eq _ _ hVσ, c54_aqec58_modEnergy_eq _ _ hσ.1,
      c53_aqec58_vnEntropy_eq _ hVρ, c53_aqec58_vnEntropy_eq _ hρ.1,
      c53_aqec58_matLog_isometry V hV σ hσ.1 hσpos hVσ,
      c53_aqec58_matLog_isometry V hV ρ hρ.1 hρpos hVρ,
      c52_aqec58_trace_isometry V hV ρ (aqecMatLog σ hσ.1),
      c52_aqec58_trace_isometry V hV ρ (aqecMatLog ρ hρ.1)]

lemma c56_aqec58_isometry_pinsker {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1)
    (ρ σ : Matrix n n ℂ)
    (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
    (hρpos : aqecIsFullRankPos ρ hρ.1) (hσpos : aqecIsFullRankPos σ hσ.1)
    (hVρ : (V * ρ * Vᴴ).IsHermitian) (hVσ : (V * σ * Vᴴ).IsHermitian) :
    aqecQRelEntropy (V * ρ * Vᴴ) (V * σ * Vᴴ) hVρ hVσ = aqecQRelEntropy ρ σ hρ.1 hσ.1 ∧
    aqecFrobNormSq (V * ρ * Vᴴ - V * σ * Vᴴ) = aqecFrobNormSq (ρ - σ) ∧
    (1 / 2 : ℝ) * aqecFrobNormSq (V * ρ * Vᴴ - V * σ * Vᴴ) ≤
      aqecQRelEntropy (V * ρ * Vᴴ) (V * σ * Vᴴ) hVρ hVσ := by
  have hqrel := c54_aqec58_isometry_qrel V hV ρ σ hρ hσ hρpos hσpos hVρ hVσ
  have hfrob : aqecFrobNormSq (V * ρ * Vᴴ - V * σ * Vᴴ) = aqecFrobNormSq (ρ - σ) := by
    have hsub : V * ρ * Vᴴ - V * σ * Vᴴ = V * (ρ - σ) * Vᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact c53_aqec58_frobSq_isometry V hV (ρ - σ)
  refine ⟨hqrel, hfrob, ?_⟩
  rw [hqrel, hfrob]
  exact (c54_aqec58_pinsker ρ σ hρ hσ hρpos hσpos).1

theorem target_58 :
    (∀ {n : Type} [Fintype n] [DecidableEq n]
        (ρ σ : Matrix n n ℂ)
        (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
        (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1),
        (1 / 2 : ℝ) * aqecFrobNormSq (ρ - σ) ≤ aqecQRelEntropy ρ σ hρ.1 hσ.1 ∧
        (aqecQRelEntropy ρ σ hρ.1 hσ.1 = 0 → ρ = σ)) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K)
        (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
        (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1)
        (hNσ : (aqecKrausApply K σ).IsHermitian),
        aqecFrobNormSq (petzRecoveryMap K σ hσ.1 hNσ (aqecKrausApply K ρ) - ρ) = 0 ↔
          petzRecoveryMap K σ hσ.1 hNσ (aqecKrausApply K ρ) = ρ) ∧
    (∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
        (V : Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
        (hV : aqecIsIsometry V)
        (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
        (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1)
        (hVρ : (V * ρ * V.conjTranspose).IsHermitian)
        (hVσ : (V * σ * V.conjTranspose).IsHermitian),
        aqecQRelEntropy (V * ρ * V.conjTranspose) (V * σ * V.conjTranspose) hVρ hVσ =
          aqecQRelEntropy ρ σ hρ.1 hσ.1 ∧
        aqecFrobNormSq (V * ρ * V.conjTranspose - V * σ * V.conjTranspose) =
          aqecFrobNormSq (ρ - σ) ∧
        (1 / 2 : ℝ) * aqecFrobNormSq (V * ρ * V.conjTranspose - V * σ * V.conjTranspose) ≤
          aqecQRelEntropy (V * ρ * V.conjTranspose) (V * σ * V.conjTranspose) hVρ hVσ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _ _ ρ σ hρ hσ hρPos hσPos
    exact c54_aqec58_pinsker ρ σ hρ hσ hρPos hσPos
  · intro n m ι _ _ _ _ _ _ K ρ σ _ _ hσ _ _ hNσ
    exact aqec58_frobSq_eq_zero_iff (petzRecoveryMap K σ hσ.1 hNσ (aqecKrausApply K ρ)) ρ
  · intro n m _ _ _ _ V ρ σ hV hρ hσ hρPos hσPos hVρ hVσ
    exact c56_aqec58_isometry_pinsker V hV ρ σ hρ hσ hρPos hσPos hVρ hVσ

lemma c56_aqec59_exp_decay {F : ℝ} (hF0 : 0 < F) (hF1 : F < 1) :
    (∀ N : ℕ, aqecNCopyFidelity F N ≤ Real.exp (-(1 - F) * (N : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ => aqecNCopyFidelity F N) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ => aqecNCopyRecoveryErr F N) Filter.atTop (nhds 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N
    unfold aqecNCopyFidelity
    have h1 : F ≤ Real.exp (-(1 - F)) := by
      have h := Real.add_one_le_exp (-(1 - F))
      linarith
    have h2 : F ^ N ≤ (Real.exp (-(1 - F))) ^ N :=
      pow_le_pow_left₀ (le_of_lt hF0) h1 N
    rw [← Real.exp_nat_mul] at h2
    have hmul : (N : ℝ) * -(1 - F) = -(1 - F) * (N : ℝ) := by ring
    rw [hmul] at h2
    exact h2
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hF0) hF1
  · have h0 : Filter.Tendsto (fun N : ℕ => F ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hF0) hF1
    have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) - F ^ N) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    simpa [aqecNCopyRecoveryErr, aqecNCopyFidelity] using h1

lemma c56_aqec59_coherence_scale {q p : ℝ} (hq1 : 1 / 4 ≤ q) (hq2 : q ≤ 3 / 4)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∀ N : ℕ, 1 ≤ N →
      aqecNCopyCoherenceFrac 1 q p N = jlmsCoherenceFrac 1 q p ∧
      (1 / 2 : ℝ) < aqecNCopyCoherenceFrac 1 q p N) ∧
    Filter.Tendsto (fun N : ℕ => aqecNCopyCoherenceDefect 1 p N) Filter.atTop Filter.atTop := by
  refine ⟨?_, ?_⟩
  · intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hfrac : aqecNCopyCoherenceFrac 1 q p N = jlmsCoherenceFrac 1 q p := by
      simp only [aqecNCopyCoherenceFrac, aqecNCopyCoherenceDefect, aqecNCopyTotalDefect,
        aqecNCopyModDefect, jlmsCoherenceFrac, jlmsTotalDefect]
      have hden : (N : ℝ) * jlmsModDefect q p + (N : ℝ) * jlmsCoherenceDefect 1 p =
          (N : ℝ) * (jlmsModDefect q p + jlmsCoherenceDefect 1 p) := by ring
      rw [hden, mul_div_mul_left _ _ hNne]
    refine ⟨hfrac, ?_⟩
    rw [hfrac]
    exact (target_55.1 q p hq1 hq2 hp0 hp1).2
  · have hpos : 0 < jlmsCoherenceDefect 1 p := c10_target_53 zero_lt_one le_rfl hp0 hp1
    unfold aqecNCopyCoherenceDefect
    exact Filter.Tendsto.atTop_mul_const hpos tendsto_natCast_atTop_atTop

lemma c56_aqec59_threshold_quad {N : ℕ} {c ε p : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hp0 : 0 ≤ p) :
    (p ≤ Real.sqrt (ε / (c * (N : ℝ))) →
      aqecNCopyRecoveryErr (1 - c * p ^ 2) N ≤ ε) ∧
    (c * p ^ 2 < 1 → aqecNCopyRecoveryErr (1 - c * p ^ 2) N ≤ ε →
      p ≤ Real.sqrt (-Real.log (1 - ε) / (c * (N : ℝ)))) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hcN : 0 < c * (N : ℝ) := mul_pos hc hNpos
  refine ⟨?_, ?_⟩
  · intro hp
    have hsq : p ^ 2 ≤ ε / (c * (N : ℝ)) := by
      have h1 : p ^ 2 ≤ (Real.sqrt (ε / (c * (N : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ hp0 hp 2
      rwa [Real.sq_sqrt (div_nonneg (le_of_lt hε0) (le_of_lt hcN))] at h1
    have hmul : c * p ^ 2 * (N : ℝ) ≤ ε := by
      have h2 := (le_div_iff₀ hcN).mp hsq
      linarith
    have hcp0 : 0 ≤ c * p ^ 2 := mul_nonneg (le_of_lt hc) (sq_nonneg p)
    have hcp1 : c * p ^ 2 ≤ 1 := by
      have : c * p ^ 2 * 1 ≤ c * p ^ 2 * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hN1 hcp0
      linarith
    have hbern := aqec59_bernoulli hcp0 hcp1 N
    unfold aqecNCopyRecoveryErr aqecNCopyFidelity
    linarith
  · intro hcp1 herr
    unfold aqecNCopyRecoveryErr aqecNCopyFidelity at herr
    have h1m : 1 - ε ≤ (1 - c * p ^ 2) ^ N := by linarith
    have hexp1 : 1 - c * p ^ 2 ≤ Real.exp (-(c * p ^ 2)) := by
      have h := Real.add_one_le_exp (-(c * p ^ 2))
      linarith
    have hpos : 0 ≤ 1 - c * p ^ 2 := by linarith
    have hexpN : (1 - c * p ^ 2) ^ N ≤ Real.exp (-(c * p ^ 2 * (N : ℝ))) := by
      have h2 : (1 - c * p ^ 2) ^ N ≤ (Real.exp (-(c * p ^ 2))) ^ N :=
        pow_le_pow_left₀ hpos hexp1 N
      rw [← Real.exp_nat_mul] at h2
      have hmul : (N : ℝ) * -(c * p ^ 2) = -(c * p ^ 2 * (N : ℝ)) := by ring
      rw [hmul] at h2
      exact h2
    have hle : 1 - ε ≤ Real.exp (-(c * p ^ 2 * (N : ℝ))) := le_trans h1m hexpN
    have hlog := Real.log_le_log (by linarith) hle
    rw [Real.log_exp] at hlog
    have hsq : p ^ 2 ≤ -Real.log (1 - ε) / (c * (N : ℝ)) := by
      rw [le_div_iff₀ hcN]
      linarith
    exact Real.le_sqrt_of_sq_le hsq

lemma c56_aqec59_threshold_lin {N : ℕ} {ε pe : ℝ}
    (hN : 1 ≤ N) (hε0 : 0 < ε) (hε1 : ε < 1) (hpe0 : 0 ≤ pe) :
    (pe ≤ ε / (N : ℝ) → aqecNCopyRecoveryErr (1 - pe) N ≤ ε) ∧
    (pe < 1 → aqecNCopyRecoveryErr (1 - pe) N ≤ ε → pe ≤ -Real.log (1 - ε) / (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · intro hpe
    have hmul : (N : ℝ) * pe ≤ ε := by
      have h := (le_div_iff₀ hNpos).mp hpe
      linarith
    have hpe1 : pe ≤ 1 := by
      have : 1 * pe ≤ (N : ℝ) * pe := mul_le_mul_of_nonneg_right hN1 hpe0
      linarith
    have hbern := aqec59_bernoulli hpe0 hpe1 N
    unfold aqecNCopyRecoveryErr aqecNCopyFidelity
    linarith
  · intro hpe1 herr
    unfold aqecNCopyRecoveryErr aqecNCopyFidelity at herr
    have h1m : 1 - ε ≤ (1 - pe) ^ N := by linarith
    have hexp1 : 1 - pe ≤ Real.exp (-pe) := by
      have h := Real.add_one_le_exp (-pe)
      linarith
    have hexpN : (1 - pe) ^ N ≤ Real.exp (-(pe * (N : ℝ))) := by
      have h2 : (1 - pe) ^ N ≤ (Real.exp (-pe)) ^ N :=
        pow_le_pow_left₀ (by linarith) hexp1 N
      rw [← Real.exp_nat_mul] at h2
      have hmul : (N : ℝ) * -pe = -(pe * (N : ℝ)) := by ring
      rw [hmul] at h2
      exact h2
    have hle : 1 - ε ≤ Real.exp (-(pe * (N : ℝ))) := le_trans h1m hexpN
    have hlog := Real.log_le_log (by linarith) hle
    rw [Real.log_exp] at hlog
    rw [le_div_iff₀ hNpos]
    linarith

theorem target_59 :
    (∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
        (∀ N : ℕ, 1 ≤ N →
          aqecNCopyCoherenceFrac 1 q p N = jlmsCoherenceFrac 1 q p ∧
          (1 / 2 : ℝ) < aqecNCopyCoherenceFrac 1 q p N) ∧
        Filter.Tendsto (fun N : ℕ => aqecNCopyCoherenceDefect 1 p N) Filter.atTop Filter.atTop) ∧
    (∀ F : ℝ, 0 < F → F < 1 →
        (∀ N : ℕ, aqecNCopyFidelity F N ≤ Real.exp (-(1 - F) * ((N : ℕ) : ℝ))) ∧
        Filter.Tendsto (fun N : ℕ => aqecNCopyFidelity F N) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun N : ℕ => aqecNCopyRecoveryErr F N) Filter.atTop (nhds 1)) ∧
    (∀ (N : ℕ) (c ε p : ℝ), 1 ≤ N → 0 < c → 0 < ε → ε < 1 → 0 ≤ p →
        (p ≤ Real.sqrt (ε / (c * ((N : ℕ) : ℝ))) →
          aqecNCopyRecoveryErr (1 - c * p ^ 2) N ≤ ε) ∧
        (c * p ^ 2 < 1 → aqecNCopyRecoveryErr (1 - c * p ^ 2) N ≤ ε →
          p ≤ Real.sqrt ((-Real.log (1 - ε)) / (c * ((N : ℕ) : ℝ))))) ∧
    (∀ (N : ℕ) (ε p_e : ℝ), 1 ≤ N → 0 < ε → ε < 1 → 0 ≤ p_e → p_e < 1 →
        (p_e ≤ ε / ((N : ℕ) : ℝ) → aqecNCopyRecoveryErr (1 - p_e) N ≤ ε) ∧
        (aqecNCopyRecoveryErr (1 - p_e) N ≤ ε →
          p_e ≤ (-Real.log (1 - ε)) / ((N : ℕ) : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q p hq1 hq2 hp0 hp1
    exact c56_aqec59_coherence_scale hq1 hq2 hp0 hp1
  · intro F hF0 hF1
    exact c56_aqec59_exp_decay hF0 hF1
  · intro N c ε p hN hc hε0 hε1 hp0
    exact c56_aqec59_threshold_quad hN hc hε0 hε1 hp0
  · intro N ε p_e hN hε0 hε1 hpe0 hpe1
    have h := c56_aqec59_threshold_lin hN hε0 hε1 hpe0
    exact ⟨h.1, h.2 hpe1⟩

def c58_propOf {P : Prop} (_ : P) : Prop := P

lemma c219_cauchy_schwarz_real {α : Type*} [Fintype α] (f g : α → ℝ) :
    (∑ i : α, f i * g i) ^ 2 ≤ (∑ i : α, f i ^ 2) * (∑ i : α, g i ^ 2) := by
  have hnn : 0 ≤ ∑ i : α, ∑ j : α, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∑ i : α, ∑ j : α, f i ^ 2 * g j ^ 2 =
      (∑ i : α, f i ^ 2) * (∑ j : α, g j ^ 2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∑ i : α, ∑ j : α, f j ^ 2 * g i ^ 2 =
      (∑ i : α, f i ^ 2) * (∑ j : α, g j ^ 2) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h3 : ∑ i : α, ∑ j : α, 2 * ((f i * g i) * (f j * g j)) =
      2 * (∑ i : α, f i * g i) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hexp : ∑ i : α, ∑ j : α, (f i * g j - f j * g i) ^ 2 =
      2 * ((∑ i : α, f i ^ 2) * (∑ i : α, g i ^ 2) - (∑ i : α, f i * g i) ^ 2) := by
    have hterm : ∀ i j : α, (f i * g j - f j * g i) ^ 2 =
        f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3]
    ring
  linarith

lemma c219_trace_re_sq_le_frob_mul {m : Type*} [Fintype m]
    (E A : Matrix m m ℂ) :
    ((E * A).trace.re) ^ 2 ≤
      (∑ i : m, ∑ j : m, Complex.normSq (E i j)) *
        (∑ i : m, ∑ j : m, Complex.normSq (A i j)) := by
  have h1 : ((E * A).trace.re) ^ 2 ≤ ‖(E * A).trace‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  have h2 : ‖(E * A).trace‖ ≤ ∑ p : m × m, ‖E p.1 p.2‖ * ‖A p.2 p.1‖ := by
    rw [Fintype.sum_prod_type, Matrix.trace]
    calc ‖∑ i : m, (E * A).diag i‖
        ≤ ∑ i : m, ‖(E * A).diag i‖ := norm_sum_le _ _
      _ = ∑ i : m, ‖∑ j : m, E i j * A j i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.diag_apply, Matrix.mul_apply]
      _ ≤ ∑ i : m, ∑ j : m, ‖E i j * A j i‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : m, ∑ j : m, ‖E i j‖ * ‖A j i‖ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => norm_mul _ _
  have hsq : ‖(E * A).trace‖ ^ 2 ≤ (∑ p : m × m, ‖E p.1 p.2‖ * ‖A p.2 p.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hcs := c219_cauchy_schwarz_real (fun p : m × m => ‖E p.1 p.2‖) (fun p : m × m => ‖A p.2 p.1‖)
  have hE : ∑ p : m × m, ‖E p.1 p.2‖ ^ 2 = ∑ i : m, ∑ j : m, Complex.normSq (E i j) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (Complex.normSq_eq_norm_sq _).symm
  have hA : ∑ p : m × m, ‖A p.2 p.1‖ ^ 2 = ∑ i : m, ∑ j : m, Complex.normSq (A i j) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (Complex.normSq_eq_norm_sq _).symm
  rw [hE, hA] at hcs
  exact le_trans h1 (le_trans hsq hcs)

lemma c219_second_order_dispersion_rewrite {V ε : ℝ} {N : ℕ}
    (hV : 0 ≤ V) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) =
      Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt (N : ℝ) := by
  have _hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  rw [Real.sqrt_div hV, div_mul_eq_mul_div, ← Real.sqrt_mul hV]
  rw [show V * (2 * Real.log (1 / ε)) = 2 * V * Real.log (1 / ε) by ring]

lemma c220_sum_re {α : Type*} (s : Finset α) (g : α → ℂ) :
    ∑ j ∈ s, (g j).re = (∑ j ∈ s, g j).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Complex.zero_re]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

lemma c220_second_order_dispersion_threshold
    {V ε δ : ℝ} {N : ℕ}
    (hV : 0 ≤ V) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hN : 1 ≤ N) :
    Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) ≤ δ ↔
      (2 * V * Real.log (1 / ε)) / δ ^ 2 ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hA : 0 ≤ 2 * V * Real.log (1 / ε) := by positivity
  rw [c219_second_order_dispersion_rewrite hV hε0 hε1]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hNpos)]
  have h1 : Real.sqrt (2 * V * Real.log (1 / ε)) ≤ δ * Real.sqrt (N : ℝ) ↔
      (Real.sqrt (2 * V * Real.log (1 / ε))) ^ 2 ≤ (δ * Real.sqrt (N : ℝ)) ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).symm
  rw [h1, Real.sq_sqrt hA, mul_pow, Real.sq_sqrt hNnonneg,
      mul_comm (δ ^ 2) (N : ℝ), div_le_iff₀ (sq_pos_of_pos hδ)]

lemma c220_second_order_dispersion_strict_mono
    {V ε : ℝ} {N₁ N₂ : ℕ}
    (hV : 0 < V) (hε0 : 0 < ε) (hε1 : ε < 1) (hN1 : 1 ≤ N₁) (hN12 : N₁ < N₂) :
    Real.sqrt (V / (N₂ : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) <
      Real.sqrt (V / (N₁ : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) := by
  have hN1pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
  have hN12R : (N₁ : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN12
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hsqrt2 : 0 < Real.sqrt (2 * Real.log (1 / ε)) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : V / (N₂ : ℝ) < V / (N₁ : ℝ) := div_lt_div_of_pos_left hV hN1pos hN12R
  have hsqrtV : Real.sqrt (V / (N₂ : ℝ)) < Real.sqrt (V / (N₁ : ℝ)) :=
    Real.sqrt_lt_sqrt (by positivity) hdiv
  exact mul_lt_mul_of_pos_right hsqrtV hsqrt2

lemma c220_frob_dist_symm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    aqecFrobDistSq A B = aqecFrobDistSq B A := by
  unfold aqecFrobDistSq
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← Complex.normSq_neg, neg_sub]

lemma c220_frobNormSq_eq_trace_conjTranspose_mul {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    aqecFrobNormSq A = (A.conjTranspose * A).trace.re := by
  unfold aqecFrobNormSq
  change ∑ i : n, ∑ j : n, Complex.normSq (A i j) =
    (∑ j : n, (A.conjTranspose * A) j j).re
  rw [← c220_sum_re, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_apply, ← c220_sum_re]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma c220_frobNormSq_pure_state {n : Type*} [Fintype n] (ρ : Matrix n n ℂ)
    (hρH : ρ.IsHermitian) (hρ_idem : ρ * ρ = ρ) (hρ_tr : ρ.trace = 1) :
    aqecFrobNormSq ρ = 1 := by
  rw [c220_frobNormSq_eq_trace_conjTranspose_mul, hρH.eq, hρ_idem, hρ_tr, Complex.one_re]

lemma c220_frobDistSq_expand_hermitian {n : Type*} [Fintype n] (τ ρ : Matrix n n ℂ)
    (hτH : τ.IsHermitian) (hρH : ρ.IsHermitian) :
    aqecFrobDistSq τ ρ = aqecFrobNormSq τ + aqecFrobNormSq ρ - 2 * (ρ * τ).trace.re := by
  have hsub : aqecFrobDistSq τ ρ = aqecFrobNormSq (τ - ρ) := by
    unfold aqecFrobDistSq aqecFrobNormSq
    simp only [Matrix.sub_apply]
  have hHsub : (τ - ρ).conjTranspose = τ - ρ := by
    rw [Matrix.conjTranspose_sub, hτH.eq, hρH.eq]
  have hmul : (τ - ρ) * (τ - ρ) = τ * τ - τ * ρ - ρ * τ + ρ * ρ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have htr : ((τ - ρ) * (τ - ρ)).trace =
      (τ * τ).trace - (τ * ρ).trace - (ρ * τ).trace + (ρ * ρ).trace := by
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have hcomm : (τ * ρ).trace = (ρ * τ).trace := Matrix.trace_mul_comm τ ρ
  have hτ2 : aqecFrobNormSq τ = (τ * τ).trace.re := by
    rw [c220_frobNormSq_eq_trace_conjTranspose_mul, hτH.eq]
  have hρ2 : aqecFrobNormSq ρ = (ρ * ρ).trace.re := by
    rw [c220_frobNormSq_eq_trace_conjTranspose_mul, hρH.eq]
  rw [hsub, c220_frobNormSq_eq_trace_conjTranspose_mul, hHsub, htr, hcomm, hτ2, hρ2,
      Complex.add_re, Complex.sub_re, Complex.sub_re]
  ring

lemma c220_pure_state_fidelity_le_frob {n : Type*} [Fintype n] (ρ τ : Matrix n n ℂ)
    (hρH : ρ.IsHermitian) (hρ_idem : ρ * ρ = ρ) (hρ_tr : ρ.trace = 1) :
    (1 - (ρ * τ).trace.re) ^ 2 ≤ aqecFrobDistSq τ ρ := by
  have heq : 1 - (ρ * τ).trace.re = (ρ * (ρ - τ)).trace.re := by
    rw [Matrix.mul_sub, hρ_idem, Matrix.trace_sub, hρ_tr, Complex.sub_re, Complex.one_re]
  rw [heq]
  have hcs : ((ρ * (ρ - τ)).trace.re) ^ 2 ≤ aqecFrobNormSq ρ * aqecFrobDistSq ρ τ := by
    simpa only [aqecFrobNormSq, aqecFrobDistSq, Matrix.sub_apply] using
      c219_trace_re_sq_le_frob_mul ρ (ρ - τ)
  rw [c220_frobNormSq_pure_state ρ hρH hρ_idem hρ_tr, one_mul, c220_frob_dist_symm] at hcs
  exact hcs

lemma c220_pure_state_frob_le_fidelity {n : Type*} [Fintype n] (ρ τ : Matrix n n ℂ)
    (hρH : ρ.IsHermitian) (hρ_idem : ρ * ρ = ρ) (hρ_tr : ρ.trace = 1)
    (hτH : τ.IsHermitian) (hτ_frob : aqecFrobNormSq τ ≤ 1) :
    (1 / 2 : ℝ) * aqecFrobDistSq τ ρ ≤ 1 - (ρ * τ).trace.re := by
  rw [c220_frobDistSq_expand_hermitian τ ρ hτH hρH,
      c220_frobNormSq_pure_state ρ hρH hρ_idem hρ_tr]
  linarith

lemma c220_frobNormSq_le_trace_re_sq_of_quad_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (τ : Matrix n n ℂ) (hτH : τ.IsHermitian)
    (hquad : ∀ x : n → ℂ, 0 ≤ (∑ p : n, ∑ q : n, star (x p) * τ p q * x q).re) :
    aqecFrobNormSq τ ≤ (τ.trace.re) ^ 2 := by
  have hsym : ∀ i j : n, τ j i = (starRingEnd ℂ) (τ i j) := by
    intro i j
    have h := congrFun (congrFun hτH.eq j) i
    simpa only [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
  have hdiag_im : ∀ i : n, (τ i i).im = 0 := by
    intro i
    have h := congrArg Complex.im (hsym i i)
    rw [Complex.conj_im] at h
    linarith
  have h2x2 : ∀ (i j : n) (a b : ℂ), i ≠ j →
      0 ≤ (star a * τ i i * a + star a * τ i j * b +
           star b * τ j i * a + star b * τ j j * b).re := by
    intro i j a b hij
    let x : n → ℂ := fun k => (if k = i then a else 0) + (if k = j then b else 0)
    have hxi : x i = a := by simp [x, hij]
    have hxj : x j = b := by simp [x, hij.symm]
    have hxother : ∀ k : n, k ≠ i → k ≠ j → x k = 0 := by
      intro k hki hkj
      simp [x, hki, hkj]
    have hsum_single : ∀ p : n, ∑ q : n, star (x p) * τ p q * x q =
        star (x p) * τ p i * a + star (x p) * τ p j * b := by
      intro p
      have hsub : ∀ q ∈ (Finset.univ : Finset n), q ∉ ({i, j} : Finset n) →
          star (x p) * τ p q * x q = 0 := by
        intro q _ hq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rw [hxother q hq.1 hq.2, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset n)) hsub]
      rw [Finset.sum_pair hij, hxi, hxj]
    have hdouble : ∑ p : n, ∑ q : n, star (x p) * τ p q * x q =
        star a * τ i i * a + star a * τ i j * b +
        star b * τ j i * a + star b * τ j j * b := by
      rw [Finset.sum_congr rfl (fun p _ => hsum_single p)]
      have hsub : ∀ p ∈ (Finset.univ : Finset n), p ∉ ({i, j} : Finset n) →
          star (x p) * τ p i * a + star (x p) * τ p j * b = 0 := by
        intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp only [hxother p hp.1 hp.2, star_zero, zero_mul, add_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset n)) hsub]
      rw [Finset.sum_pair hij, hxi, hxj]
      ring
    simpa only [hdouble] using hquad x
  have hdiag_nn : ∀ i : n, 0 ≤ (τ i i).re := by
    intro i
    let x : n → ℂ := fun k => if k = i then 1 else 0
    have hq := hquad x
    have hsum : ∑ p : n, ∑ q : n, star (x p) * τ p q * x q = τ i i := by
      have hp : ∀ p : n, ∑ q : n, star (x p) * τ p q * x q = star (x p) * τ p i := by
        intro p
        rw [Finset.sum_eq_single i]
        · simp [x]
        · intro q _ hqi; simp [x, hqi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [Finset.sum_congr rfl (fun p _ => hp p), Finset.sum_eq_single i]
      · simp [x]
      · intro p _ hpi; simp [x, hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa only [hsum] using hq
  have hminor : ∀ i j : n, Complex.normSq (τ i j) ≤ (τ i i).re * (τ j j).re := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Complex.normSq_apply, hdiag_im i]
      linarith
    · have hji_re : (τ j i).re = (τ i j).re := by
        rw [hsym i j, Complex.conj_re]
      have hji_im : (τ j i).im = -(τ i j).im := by
        rw [hsym i j, Complex.conj_im]
      rcases eq_or_lt_of_le (hdiag_nn i) with hzero | hpos
      · by_contra hlt
        have hlt : (τ i i).re * (τ j j).re < Complex.normSq (τ i j) := lt_of_not_ge hlt
        have hnsq_pos : 0 < Complex.normSq (τ i j) := by
          have : (τ i i).re * (τ j j).re = 0 := by rw [← hzero, zero_mul]
          linarith
        let t : ℝ := ((τ j j).re + 1) / (2 * Complex.normSq (τ i j))
        have hq := h2x2 i j (-((t : ℂ) * τ i j)) 1 hij
        have hval : (star (-((t : ℂ) * τ i j)) * τ i i * (-((t : ℂ) * τ i j)) +
            star (-((t : ℂ) * τ i j)) * τ i j * 1 +
            star (1 : ℂ) * τ j i * (-((t : ℂ) * τ i j)) +
            star (1 : ℂ) * τ j j * 1).re =
            (τ j j).re - 2 * t * Complex.normSq (τ i j) := by
          simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, map_one,
            Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.one_re, Complex.one_im, Complex.normSq_apply, hdiag_im i, hdiag_im j,
            hji_re, hji_im, ← hzero]
          ring
        rw [hval] at hq
        have hcancel : 2 * t * Complex.normSq (τ i j) = (τ j j).re + 1 := by
          dsimp only [t]
          have hne : 2 * Complex.normSq (τ i j) ≠ 0 := by positivity
          calc
            2 * (((τ j j).re + 1) / (2 * Complex.normSq (τ i j))) * Complex.normSq (τ i j)
                = ((τ j j).re + 1) * ((2 * Complex.normSq (τ i j)) / (2 * Complex.normSq (τ i j))) := by ring
            _ = (τ j j).re + 1 := by rw [div_self hne, mul_one]
        linarith
      · have hq := h2x2 i j (-(τ i j)) (τ i i) hij
        have hval : (star (-(τ i j)) * τ i i * (-(τ i j)) +
            star (-(τ i j)) * τ i j * τ i i +
            star (τ i i) * τ j i * (-(τ i j)) +
            star (τ i i) * τ j j * τ i i).re =
            (τ i i).re * ((τ i i).re * (τ j j).re - Complex.normSq (τ i j)) := by
          simp only [Complex.star_def, map_neg, Complex.add_re, Complex.mul_re, Complex.mul_im,
            Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
            Complex.normSq_apply, hdiag_im i, hdiag_im j, hji_re, hji_im]
          ring
        rw [hval] at hq
        nlinarith
  unfold aqecFrobNormSq
  calc
    ∑ i : n, ∑ j : n, Complex.normSq (τ i j)
        ≤ ∑ i : n, ∑ j : n, (τ i i).re * (τ j j).re :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hminor i j))
    _ = (∑ i : n, (τ i i).re) * (∑ j : n, (τ j j).re) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
    _ = (τ.trace.re) ^ 2 := by
          have htr : ∑ i : n, (τ i i).re = τ.trace.re := by
            change ∑ i : n, (τ i i).re = (∑ i : n, τ i i).re
            exact c220_sum_re Finset.univ (fun i => τ i i)
          rw [htr, sq]

lemma c220_const_div_sqrt_tendsto_zero (c : ℝ) :
    Filter.Tendsto (fun N : ℕ => c / Real.sqrt (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil ((|c| / ε) ^ 2) + 1, fun n hn => ?_⟩
  have hlt_nat : Nat.ceil ((|c| / ε) ^ 2) < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn
  have hlt : (|c| / ε) ^ 2 < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt_nat)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (sq_nonneg _) hlt
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : (|c| / ε) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hn_pos)]
    exact hlt
  have hdiv_lt : |c| / ε < Real.sqrt (n : ℝ) := by
    have hnn : 0 ≤ |c| / ε := by positivity
    nlinarith
  have hlt_eps : |c| / Real.sqrt (n : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrt_pos, mul_comm]
    exact (div_lt_iff₀ hε).mp hdiv_lt
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsqrt_pos]
  exact hlt_eps

lemma c220_second_order_dispersion_tendsto_zero
    {V ε : ℝ} (hV : 0 ≤ V) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ => Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)))
      Filter.atTop (nhds 0) := by
  have heq : (fun N : ℕ => Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))) =
      (fun N : ℕ => Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt (N : ℝ)) := by
    funext N
    exact c219_second_order_dispersion_rewrite hV hε0 hε1
  rw [heq]
  exact c220_const_div_sqrt_tendsto_zero (Real.sqrt (2 * V * Real.log (1 / ε)))

lemma c220_second_order_rate_tendsto
    {C V ε : ℝ} (hV : 0 ≤ V) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ => C - Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)))
      Filter.atTop (nhds C) ∧
    Filter.Tendsto
      (fun N : ℕ => C + Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)))
      Filter.atTop (nhds C) := by
  have h0 := c220_second_order_dispersion_tendsto_zero hV hε0 hε1
  rw [Metric.tendsto_atTop] at h0
  constructor
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := h0 δ hδ
    refine ⟨N₀, fun n hn => ?_⟩
    have h := hN₀ n hn
    rw [Real.dist_eq] at h ⊢
    have heq : |(C - Real.sqrt (V / (n : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))) - C| =
        |Real.sqrt (V / (n : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) - 0| := by
      have : (C - Real.sqrt (V / (n : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))) - C =
          -(Real.sqrt (V / (n : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) - 0) := by ring
      rw [this, abs_neg]
    rw [heq]
    exact h
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := h0 δ hδ
    refine ⟨N₀, fun n hn => ?_⟩
    have h := hN₀ n hn
    rw [Real.dist_eq] at h ⊢
    have heq : (C + Real.sqrt (V / (n : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))) - C =
        Real.sqrt (V / (n : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) - 0 := by ring
    rw [heq]
    exact h

lemma c220_certified_N100_coherence_separation :
    Real.sqrt ((1 : ℝ) / ((100 : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / (1 / 100 : ℝ))) <
      jlmsCoherenceDefect 1 (1 / 4) := by
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hexp6 : (100 : ℝ) < Real.exp 6 := by
    have hpow : (3 / 2 : ℝ) ^ 12 ≤ Real.exp (1 / 2 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) hexp_half 12
    have h12 : Real.exp (1 / 2 : ℝ) ^ 12 = Real.exp 6 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [h12] at hpow
    have hnum : (100 : ℝ) < (3 / 2 : ℝ) ^ 12 := by norm_num
    linarith
  have hlog100 : Real.log 100 < 6 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp6
  have hlog100_nn : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have hrew : (1 : ℝ) / (1 / 100 : ℝ) = 100 := by norm_num
  have h100 : ((100 : ℕ) : ℝ) = 100 := by norm_num
  rw [hrew, h100]
  have hsq : (Real.sqrt ((1 : ℝ) / 100) * Real.sqrt (2 * Real.log 100)) ^ 2 < (36 / 100 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
    linarith
  have hprod_nn : 0 ≤ Real.sqrt ((1 : ℝ) / 100) * Real.sqrt (2 * Real.log 100) := by positivity
  have hlt36 : Real.sqrt ((1 : ℝ) / 100) * Real.sqrt (2 * Real.log 100) < (36 / 100 : ℝ) := by
    nlinarith
  have hcoh : (36 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 4) := s7_pt_14.2.2.1
  linarith

lemma c220_frobDistSq_nonneg {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    0 ≤ aqecFrobDistSq A B := by
  unfold aqecFrobDistSq
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

lemma c220_certified_N100_envelope_strict_gap (C : ℝ) :
    C - jlmsCoherenceDefect 1 (1 / 4) <
      C - Real.sqrt ((1 : ℝ) / ((100 : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / (1 / 100 : ℝ))) := by
  linarith [c220_certified_N100_coherence_separation]

lemma c220_unbounded_ratio_exists_quad {C Δ M : ℝ}
    (hC : 0 ≤ C) (hΔ : 0 < Δ) (hM : 0 < M)
    (f : ℝ → ℝ) (hf : ∀ q : ℝ, 1 / 2 < q → q ≤ 3 / 4 → f q ≤ C * (2 * q - 1) ^ 2) :
    ∃ q : ℝ, 1 / 2 < q ∧ q < 1 ∧ M * f q < Δ := by
  let D : ℝ := 2 * M * (C + 1) + 2 * Δ
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := min (1 / 4 : ℝ) (Δ / D)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hΔ hD_pos)
  have hδ_le_qtr : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_rat : δ ≤ Δ / D := min_le_right _ _
  let q : ℝ := 1 / 2 + δ / 2
  have hq1 : 1 / 2 < q := by dsimp only [q]; linarith
  have hq34 : q ≤ 3 / 4 := by dsimp only [q]; linarith
  have hq2 : q < 1 := by linarith
  have h2q : 2 * q - 1 = δ := by dsimp only [q]; ring
  have hfq : f q ≤ C * δ ^ 2 := by
    have h := hf q hq1 hq34
    rwa [h2q] at h
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  have hCδ : C * δ ^ 2 ≤ (C + 1) * δ := by nlinarith
  have hMC : M * (C * δ ^ 2) ≤ M * ((C + 1) * δ) :=
    mul_le_mul_of_nonneg_left hCδ (le_of_lt hM)
  have hMD : M * (C + 1) * δ ≤ M * (C + 1) * (Δ / D) :=
    mul_le_mul_of_nonneg_left hδ_le_rat (by positivity)
  have hMC_pos : 0 < M * (C + 1) := by positivity
  have hlt : M * (C + 1) * (Δ / D) < Δ := by
    have hrew : M * (C + 1) * (Δ / D) = (M * (C + 1) * Δ) / D := by ring
    rw [hrew, div_lt_iff₀ hD_pos]
    dsimp only [D]
    nlinarith [hMC_pos, hΔ]
  refine ⟨q, hq1, hq2, ?_⟩
  have hMf : M * f q ≤ M * (C * δ ^ 2) := mul_le_mul_of_nonneg_left hfq (le_of_lt hM)
  linarith

lemma c220_mult_gap_of_coherence_frac {Δ_mod Δ_nc : ℝ}
    (hmod : 0 ≤ Δ_mod) (hnc : 0 < Δ_nc)
    (hfrac : (85 / 100 : ℝ) < Δ_nc / (Δ_mod + Δ_nc)) :
    (11 / 2 : ℝ) * Δ_mod < Δ_nc ∧ (13 / 2 : ℝ) * Δ_mod < Δ_mod + Δ_nc := by
  have hden : 0 < Δ_mod + Δ_nc := by linarith
  have hmul : (85 / 100 : ℝ) * (Δ_mod + Δ_nc) < Δ_nc := (lt_div_iff₀ hden).mp hfrac
  exact ⟨by linarith, by linarith⟩

lemma c220_pure_state_fidelity_frob_chain {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ)
    (hρH : ρ.IsHermitian) (hρ_idem : ρ * ρ = ρ) (hρ_tr : ρ.trace = 1)
    (hτH : τ.IsHermitian) (hτ_tr : τ.trace = 1)
    (hτ_quad : ∀ x : n → ℂ, 0 ≤ (∑ p : n, ∑ q : n, star (x p) * τ p q * x q).re) :
    (1 - (ρ * τ).trace.re) ^ 2 ≤ aqecFrobDistSq τ ρ ∧
    (1 / 2 : ℝ) * aqecFrobDistSq τ ρ ≤ 1 - (ρ * τ).trace.re ∧
    (ρ * τ).trace.re ≤ 1 := by
  have hτ_frob : aqecFrobNormSq τ ≤ 1 := by
    have h := c220_frobNormSq_le_trace_re_sq_of_quad_nonneg τ hτH hτ_quad
    rw [hτ_tr, Complex.one_re, one_pow] at h
    exact h
  have h1 := c220_pure_state_fidelity_le_frob ρ τ hρH hρ_idem hρ_tr
  have h2 := c220_pure_state_frob_le_fidelity ρ τ hρH hρ_idem hρ_tr hτH hτ_frob
  have hnn := c220_frobDistSq_nonneg τ ρ
  exact ⟨h1, h2, by linarith⟩

lemma c221_target_69_part1 :
    ∀ (C V ε : ℝ), 0 < C → 0 < V → 0 < ε → ε < 1 / 2 →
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
          (2 * V * Real.log (1 / ε)) / δ ^ 2 ≤ ((N : ℕ) : ℝ))) := by
  intro C V ε _hC hV hε0 hε1
  have hεle : ε ≤ 1 := by linarith
  have hεlt1 : ε < 1 := by linarith
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hdisp_eq : ∀ N : ℕ,
      Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) =
        Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N : ℕ) : ℝ) := by
    intro N
    rw [Real.sqrt_div (le_of_lt hV), div_mul_eq_mul_div, ← Real.sqrt_mul (le_of_lt hV)]
    congr 2
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdisp_pos : 0 < Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hV hNpos)) (Real.sqrt_pos.mpr (by linarith))
    refine ⟨?_, ?_, ?_⟩
    · unfold aqecSecondOrderRate; linarith
    · unfold aqecSecondOrderRate; rw [sub_sub_cancel]; exact hdisp_eq N
    · unfold aqecConverseRate aqecSecondOrderRate
      have hsub :
          C + Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) -
            (C - Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))) =
          2 * (Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))) := by ring
      rw [hsub, hdisp_eq N, mul_div_assoc]
  · intro N₁ N₂ hN1 hN12
    unfold aqecSecondOrderRate
    have h := c220_second_order_dispersion_strict_mono hV hε0 hεlt1 hN1 hN12
    linarith
  · exact (c220_second_order_rate_tendsto (C := C) (le_of_lt hV) hε0 hεle).1
  · exact (c220_second_order_rate_tendsto (C := C) (le_of_lt hV) hε0 hεle).2
  · intro δ N hδ hN
    unfold aqecSecondOrderRate
    rw [sub_sub_cancel]
    exact c220_second_order_dispersion_threshold (le_of_lt hV) hε0 hεle hδ hN

lemma c221_target_69_part2 :
    ∀ (p_e ε : ℝ) (cutSize bondDim : ℕ),
      0 < p_e → p_e < 1 / 2 → 1 ≤ cutSize → 2 ≤ bondDim → 0 < ε → ε < 1 / 2 →
      0 < aqecHoloErasureCap p_e cutSize bondDim ∧
      0 < aqecErasureDispersion p_e bondDim ∧
      (∀ N : ℕ, 1 ≤ N →
        (0 < aqecSecondOrderRate (aqecHoloErasureCap p_e cutSize bondDim)
            (aqecErasureDispersion p_e bondDim) ε N ↔
          (2 * aqecErasureDispersion p_e bondDim * Real.log (1 / ε)) /
            (aqecHoloErasureCap p_e cutSize bondDim) ^ 2 < ((N : ℕ) : ℝ))) := by
  intro p_e ε cutSize bondDim hp0 hp1 hcut hbond hε0 hε1
  have hcap_pos : 0 < aqecHoloErasureCap p_e cutSize bondDim :=
    ((target_56.2.2.1 cutSize bondDim hcut hbond).1 p_e).mpr hp1
  have hlog_b : 0 < Real.log ((bondDim : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ ((bondDim : ℕ) : ℝ) := by exact_mod_cast hbond
    linarith
  have hdisp_pos : 0 < aqecErasureDispersion p_e bondDim := by
    unfold aqecErasureDispersion
    have h1 : 0 < 1 - p_e := by linarith
    positivity
  refine ⟨hcap_pos, hdisp_pos, ?_⟩
  intro N hN
  unfold aqecSecondOrderRate
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_eps : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hrewrite :
      Real.sqrt (aqecErasureDispersion p_e bondDim / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) =
        Real.sqrt (2 * aqecErasureDispersion p_e bondDim * Real.log (1 / ε) / (N : ℝ)) := by
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt hdisp_pos) (le_of_lt hNpos))]
    congr 1
    ring
  rw [sub_pos, hrewrite, Real.sqrt_lt' hcap_pos, div_lt_iff₀ hNpos, div_lt_iff₀ (sq_pos_of_pos hcap_pos)]
  constructor <;> intro h <;> linarith

lemma c221_target_69_part3 :
    ∀ (q p C₀ V ε : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 → 0 < V → 0 < ε → ε < 1 / 2 →
      (∀ N : ℕ,
        aqecFiniteBlockRate C₀ (jlmsModDefect q p) V ε N -
          aqecFiniteBlockRate C₀ (jlmsTotalDefect 1 q p) V ε N =
            jlmsCoherenceDefect 1 p) ∧
      0 < jlmsCoherenceDefect 1 p ∧
      (∀ N : ℕ, 1 ≤ N →
        (Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) <
            jlmsCoherenceDefect 1 p ↔
          (2 * V * Real.log (1 / ε)) / (jlmsCoherenceDefect 1 p) ^ 2 < ((N : ℕ) : ℝ))) := by
  intro q p C₀ V ε _hq1 _hq2 hp0 hp1 hV hε0 hε1
  have hcoh_pos : 0 < jlmsCoherenceDefect 1 p := by
    have hlt := (target_55.1 (1 / 2) p (by norm_num) (by norm_num) hp0 hp1).1
    have h0 : jlmsModDefect (1 / 2) p = 0 := by
      unfold jlmsModDefect
      simp
      right
      left
      have hqp : (1 - p) * (2⁻¹ : ℝ) + p / 2 = 2⁻¹ := by ring
      rw [hqp]
      norm_num
    linarith
  refine ⟨?_, hcoh_pos, ?_⟩
  · intro N
    simp only [aqecFiniteBlockRate, jlmsTotalDefect]
    ring
  · intro N hN
    have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_eps : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hrewrite :
        Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) =
          Real.sqrt (2 * V * Real.log (1 / ε) / ((N : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (div_nonneg (le_of_lt hV) (le_of_lt hNpos))]
      congr 1
      ring
    rw [hrewrite, Real.sqrt_lt' hcoh_pos, div_lt_iff₀ hNpos, div_lt_iff₀ (sq_pos_of_pos hcoh_pos)]
    constructor <;> intro h <;> linarith

lemma c221_target_69_part5 :
    ∀ (c_H c_SQL : ℝ), 0 < c_H → 0 < c_SQL →
      Filter.Tendsto
        (fun N : ℕ => (c_H / ((N : ℕ) : ℝ)) / (c_SQL / Real.sqrt ((N : ℕ) : ℝ)))
        Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N → (c_H / c_SQL) ^ 2 < ((N : ℕ) : ℝ) →
        c_H / ((N : ℕ) : ℝ) < c_SQL / Real.sqrt ((N : ℕ) : ℝ) := by
  intro c_H c_SQL hH hSQL
  constructor
  · have h_tend : Filter.Tendsto (fun N : ℕ => (c_H / c_SQL) / Real.sqrt ((N : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hsqrt : Filter.Tendsto (fun N : ℕ => Real.sqrt ((N : ℕ) : ℝ))
          Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsqrt
    refine h_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqpos : (0 : ℝ) < Real.sqrt ((N : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsq : Real.sqrt ((N : ℕ) : ℝ) * Real.sqrt ((N : ℕ) : ℝ) = ((N : ℕ) : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hNpos)
    rw [eq_div_iff (ne_of_gt (div_pos hSQL hsqpos)), div_mul_div_comm,
        div_mul_cancel₀ _ (ne_of_gt hSQL), hsq]
  · intro N hN hlt
    have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqpos : (0 : ℝ) < Real.sqrt ((N : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [div_lt_div_iff₀ hNpos hsqpos]
    have hratio : c_H / c_SQL < Real.sqrt ((N : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (le_of_lt (div_pos hH hSQL))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have hmul : c_H < c_SQL * Real.sqrt ((N : ℕ) : ℝ) := by
      have h1 := (div_lt_iff₀ hSQL).mp hratio
      linarith
    have h2 : c_H * Real.sqrt ((N : ℕ) : ℝ) < c_SQL * Real.sqrt ((N : ℕ) : ℝ) * Real.sqrt ((N : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_right hmul hsqpos
    have hsq : Real.sqrt ((N : ℕ) : ℝ) * Real.sqrt ((N : ℕ) : ℝ) = ((N : ℕ) : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hNpos)
    rw [mul_assoc, hsq] at h2
    exact h2

lemma c221_t68_global_two_x_gap (q p : ℝ)
    (hq1 : 1 / 4 ≤ q) (hq2 : q ≤ 3 / 4) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
    2 * jlmsModDefect q p < jlmsTotalDefect 1 q p := by
  have h1 : jlmsModDefect q p < jlmsCoherenceDefect 1 p :=
    (target_55.1 q p hq1 hq2 hp0 hp1).1
  refine ⟨h1, ?_⟩
  have htot : jlmsTotalDefect 1 q p = jlmsModDefect q p + jlmsCoherenceDefect 1 p := by
    unfold jlmsTotalDefect
    ring
  linarith

lemma c221_t68_benchmark_five_half_gap :
    (11 / 2 : ℝ) * jlmsModDefect (3 / 4) (1 / 10) < jlmsCoherenceDefect 1 (1 / 10) ∧
    (13 / 2 : ℝ) * jlmsModDefect (3 / 4) (1 / 10) < jlmsTotalDefect 1 (3 / 4) (1 / 10) := by
  have htot : jlmsTotalDefect 1 (3 / 4) (1 / 10) =
      jlmsModDefect (3 / 4) (1 / 10) + jlmsCoherenceDefect 1 (1 / 10) := by
    unfold jlmsTotalDefect
    ring
  have hfrac_eq : jlmsCoherenceFrac 1 (3 / 4) (1 / 10) =
      jlmsCoherenceDefect 1 (1 / 10) /
        (jlmsModDefect (3 / 4) (1 / 10) + jlmsCoherenceDefect 1 (1 / 10)) := by
    rfl
  have hgt : (85 / 100 : ℝ) <
      jlmsCoherenceDefect 1 (1 / 10) /
        (jlmsModDefect (3 / 4) (1 / 10) + jlmsCoherenceDefect 1 (1 / 10)) := by
    rw [← hfrac_eq]
    exact target_55.2.2.1
  have hlt :
      jlmsCoherenceDefect 1 (1 / 10) /
        (jlmsModDefect (3 / 4) (1 / 10) + jlmsCoherenceDefect 1 (1 / 10)) < (88 / 100 : ℝ) := by
    rw [← hfrac_eq]
    exact target_55.2.2.2.1
  have hnc : 0 < jlmsCoherenceDefect 1 (1 / 10) :=
    (c221_target_69_part3 (3 / 4) (1 / 10) 1 1 (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2.1
  have hsum_pos : 0 < jlmsModDefect (3 / 4) (1 / 10) + jlmsCoherenceDefect 1 (1 / 10) := by
    by_contra hle
    have hle' : jlmsModDefect (3 / 4) (1 / 10) + jlmsCoherenceDefect 1 (1 / 10) ≤ 0 :=
      not_lt.mp hle
    have hnonpos : jlmsCoherenceDefect 1 (1 / 10) /
        (jlmsModDefect (3 / 4) (1 / 10) + jlmsCoherenceDefect 1 (1 / 10)) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (le_of_lt hnc) hle'
    linarith
  have hmod_nonneg : 0 ≤ jlmsModDefect (3 / 4) (1 / 10) := by
    have h1 : jlmsCoherenceDefect 1 (1 / 10) <
        (88 / 100 : ℝ) * (jlmsModDefect (3 / 4) (1 / 10) + jlmsCoherenceDefect 1 (1 / 10)) :=
      (div_lt_iff₀ hsum_pos).mp hlt
    linarith
  have hgap := c220_mult_gap_of_coherence_frac hmod_nonneg hnc hgt
  rw [htot]
  exact hgap

lemma c221_jlmsModDefect_bounds {q p : ℝ}
    (hq0 : 1 / 2 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ jlmsModDefect q p ∧
    (q ≤ 3 / 4 → jlmsModDefect q p ≤ (2 / 3 : ℝ) * (2 * q - 1) ^ 2) := by
  have hq_pos : 0 < q := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hq'_pos : 0 < (1 - p) * q + p / 2 := by nlinarith
  have h1mq'_pos : 0 < 1 - ((1 - p) * q + p / 2) := by nlinarith
  have hden_pos : 0 < q * (1 - q) := mul_pos hq_pos h1mq_pos
  have hnum_pos : 0 < ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) :=
    mul_pos hq'_pos h1mq'_pos
  have hdef : jlmsModDefect q p =
      (1 / 2 : ℝ) *
        Real.log ((((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) / (q * (1 - q))) := rfl
  have hdiff :
      ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) - q * (1 - q) =
        (1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 := by ring
  rw [hdef]
  constructor
  · have hge : q * (1 - q) ≤ ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) := by
      have hnn : 0 ≤ (1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 := by
        have h2p : 0 ≤ 2 - p := by linarith
        positivity
      linarith
    have hone : (1 : ℝ) ≤
        (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) / (q * (1 - q)) :=
      (one_le_div hden_pos).mpr hge
    have hlog_nn :
        0 ≤ Real.log ((((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) / (q * (1 - q))) :=
      Real.log_nonneg hone
    linarith
  · intro hq34
    have hratio_pos :
        0 < (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) / (q * (1 - q)) :=
      div_pos hnum_pos hden_pos
    have hlog_le := Real.log_le_sub_one_of_pos hratio_pos
    have hden_ne : q * (1 - q) ≠ 0 := ne_of_gt hden_pos
    have hsub :
        (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) / (q * (1 - q)) - 1 =
          ((1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2) / (q * (1 - q)) := by
      field_simp [hden_ne]
      ring
    have hp_le : p * (2 - p) ≤ 1 := by nlinarith [sq_nonneg (1 - p)]
    have hden_ge : (3 / 16 : ℝ) ≤ q * (1 - q) := by
      have hq14 : 0 ≤ q - 1 / 4 := by linarith
      have h34q : 0 ≤ 3 / 4 - q := by linarith
      nlinarith [mul_nonneg hq14 h34q]
    have hsq : 0 ≤ (2 * q - 1) ^ 2 := sq_nonneg _
    have hfrac_le :
        ((1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2) / (q * (1 - q)) ≤
          (4 / 3 : ℝ) * (2 * q - 1) ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : (1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 ≤ (1 / 4 : ℝ) * (2 * q - 1) ^ 2 := by
        have hm : 0 ≤ (2 * q - 1) ^ 2 * (1 - p * (2 - p)) :=
          mul_nonneg hsq (sub_nonneg.mpr hp_le)
        have hring : (1 / 4 : ℝ) * (2 * q - 1) ^ 2 - (1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 =
            (1 / 4 : ℝ) * ((2 * q - 1) ^ 2 * (1 - p * (2 - p))) := by ring
        linarith
      have h2 : (1 / 4 : ℝ) * (2 * q - 1) ^ 2 ≤ (4 / 3 : ℝ) * (2 * q - 1) ^ 2 * (q * (1 - q)) := by
        have hm : 0 ≤ (2 * q - 1) ^ 2 * (q * (1 - q) - 3 / 16) :=
          mul_nonneg hsq (sub_nonneg.mpr hden_ge)
        have hring : (4 / 3 : ℝ) * (2 * q - 1) ^ 2 * (q * (1 - q)) - (1 / 4 : ℝ) * (2 * q - 1) ^ 2 =
            (4 / 3 : ℝ) * ((2 * q - 1) ^ 2 * (q * (1 - q) - 3 / 16)) := by ring
        linarith
      linarith
    linarith

lemma c221_t68_unbounded_mult_separation (p M : ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hM : 0 < M) :
    ∃ q : ℝ, 1 / 2 < q ∧ q < 1 ∧
      M * jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
      M * jlmsModDefect q p < jlmsTotalDefect 1 q p := by
  have hnc : 0 < jlmsCoherenceDefect 1 p :=
    (c221_target_69_part3 (1 / 2) p 1 1 (1 / 4)
      (by norm_num) (by norm_num) hp0 hp1 (by norm_num) (by norm_num) (by norm_num)).2.1
  obtain ⟨q, hq0, hq1, hlt⟩ :=
    c220_unbounded_ratio_exists_quad (C := (2 / 3 : ℝ)) (by norm_num) hnc hM
      (fun q => jlmsModDefect q p)
      (fun q h0 h1 => (c221_jlmsModDefect_bounds h0 (by linarith) hp0 hp1).2 h1)
  refine ⟨q, hq0, hq1, hlt, ?_⟩
  have hmod_nn : 0 ≤ jlmsModDefect q p := (c221_jlmsModDefect_bounds hq0 hq1 hp0 hp1).1
  have htot : jlmsTotalDefect 1 q p = jlmsModDefect q p + jlmsCoherenceDefect 1 p := by
    unfold jlmsTotalDefect
    ring
  linarith

lemma c223_classical_log_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A : ℝ := ∑ i ∈ s, a i
  set B : ℝ := ∑ i ∈ s, b i
  have hA : 0 < A := Finset.sum_pos ha hs
  have hB : 0 < B := Finset.sum_pos hb hs
  have hterm : ∀ i ∈ s,
      a i * (Real.log (A / B) - Real.log (a i / b i)) ≤ b i * (A / B) - a i := by
    intro i hi
    have hai : 0 < a i := ha i hi
    have hbi : 0 < b i := hb i hi
    have hpos : 0 < (b i * A) / (a i * B) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsplit : Real.log ((b i * A) / (a i * B)) =
        Real.log (A / B) - Real.log (a i / b i) := by
      rw [Real.log_div (ne_of_gt (mul_pos hbi hA)) (ne_of_gt (mul_pos hai hB)),
          Real.log_mul (ne_of_gt hbi) (ne_of_gt hA),
          Real.log_mul (ne_of_gt hai) (ne_of_gt hB),
          Real.log_div (ne_of_gt hA) (ne_of_gt hB),
          Real.log_div (ne_of_gt hai) (ne_of_gt hbi)]
      ring
    rw [hsplit] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hai)
    have hfrac : a i * ((b i * A) / (a i * B)) = b i * (A / B) := by
      have hai0 : a i ≠ 0 := ne_of_gt hai
      calc a i * ((b i * A) / (a i * B))
          = (a i * (b i * A)) / (a i * B) := by ring
        _ = (b i * A) / B := by rw [mul_div_mul_left _ _ hai0]
        _ = b i * (A / B) := by ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, a i * (Real.log (A / B) - Real.log (a i / b i)) =
      A * Real.log (A / B) - ∑ i ∈ s, a i * Real.log (a i / b i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hrhs : ∑ i ∈ s, (b i * (A / B) - a i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_cancel₀ A (ne_of_gt hB), sub_self]
  linarith

lemma c223_classical_kl_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsum_p : ∑ i ∈ s, p i = 1) (hsum_q : ∑ i ∈ s, q i = 1) :
    0 ≤ ∑ i ∈ s, p i * Real.log (p i / q i) := by
  have h := c223_classical_log_sum_le s hs p q hp hq
  rw [hsum_p, hsum_q, div_one, Real.log_one, mul_zero] at h
  exact h

lemma c223_classical_bhattacharyya_le_kl {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsum_p : ∑ i ∈ s, p i = 1) :
    -2 * Real.log (∑ i ∈ s, Real.sqrt (p i * q i)) ≤
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  set F : ℝ := ∑ i ∈ s, Real.sqrt (p i * q i)
  have hF : 0 < F := Finset.sum_pos (fun i hi => Real.sqrt_pos.mpr (mul_pos (hp i hi) (hq i hi))) hs
  have hterm : ∀ i ∈ s,
      p i * (-(1 / 2 : ℝ) * Real.log (p i / q i) - Real.log F) ≤
        Real.sqrt (p i * q i) / F - p i := by
    intro i hi
    have hpi : 0 < p i := hp i hi
    have hqi : 0 < q i := hq i hi
    have hpos : 0 < Real.sqrt (q i / p i) / F := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsplit : Real.log (Real.sqrt (q i / p i) / F) =
        -(1 / 2 : ℝ) * Real.log (p i / q i) - Real.log F := by
      rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr (div_pos hqi hpi))) (ne_of_gt hF),
          Real.log_sqrt (le_of_lt (div_pos hqi hpi)),
          Real.log_div (ne_of_gt hqi) (ne_of_gt hpi),
          Real.log_div (ne_of_gt hpi) (ne_of_gt hqi)]
      ring
    rw [hsplit] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpi)
    have hsq : p i * (Real.sqrt (q i / p i) / F) = Real.sqrt (p i * q i) / F := by
      have h1 : p i * Real.sqrt (q i / p i) = Real.sqrt (p i * q i) := by
        calc p i * Real.sqrt (q i / p i)
            = Real.sqrt (p i ^ 2) * Real.sqrt (q i / p i) := by rw [Real.sqrt_sq (le_of_lt hpi)]
          _ = Real.sqrt (p i ^ 2 * (q i / p i)) := by rw [← Real.sqrt_mul (sq_nonneg _)]
          _ = Real.sqrt (p i * q i) := by
              congr 1
              rw [sq, mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpi)]
      calc p i * (Real.sqrt (q i / p i) / F)
          = (p i * Real.sqrt (q i / p i)) / F := by ring
        _ = Real.sqrt (p i * q i) / F := by rw [h1]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, p i * (-(1 / 2 : ℝ) * Real.log (p i / q i) - Real.log F) =
      -(1 / 2 : ℝ) * (∑ i ∈ s, p i * Real.log (p i / q i)) - Real.log F := by
    have h1 : ∀ i ∈ s,
        p i * (-(1 / 2 : ℝ) * Real.log (p i / q i) - Real.log F) =
          -(1 / 2 : ℝ) * (p i * Real.log (p i / q i)) - p i * Real.log F := by
      intro i _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hsum_p, one_mul]
  have hrhs : ∑ i ∈ s, (Real.sqrt (p i * q i) / F - p i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_p, div_self (ne_of_gt hF), sub_self]
  linarith

lemma c223_classical_hellinger_le_kl {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsum_p : ∑ i ∈ s, p i = 1) (hsum_q : ∑ i ∈ s, q i = 1) :
    ∑ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 ≤
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  set F : ℝ := ∑ i ∈ s, Real.sqrt (p i * q i)
  have hF : 0 < F := Finset.sum_pos (fun i hi => Real.sqrt_pos.mpr (mul_pos (hp i hi) (hq i hi))) hs
  have hlog : Real.log F ≤ F - 1 := Real.log_le_sub_one_of_pos hF
  have hbhat := c223_classical_bhattacharyya_le_kl s hs p q hp hq hsum_p
  have hhexp : ∑ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = 2 * (1 - F) := by
    have hterm : ∀ i ∈ s,
        (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
          p i + q i - 2 * Real.sqrt (p i * q i) := by
      intro i hi
      have h1 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (le_of_lt (hp i hi))
      have h2 : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (le_of_lt (hq i hi))
      have h3 : Real.sqrt (p i) * Real.sqrt (q i) = Real.sqrt (p i * q i) :=
        (Real.sqrt_mul (le_of_lt (hp i hi)) (q i)).symm
      nlinarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum_p, hsum_q]
    ring
  linarith

lemma c223_pinsker_aux_g_monotone :
    MonotoneOn (fun t : ℝ => (t + 1) * Real.log t - 2 * (t - 1)) (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => (t + 1) * Real.log t - 2 * (t - 1))
        (Real.log x + x⁻¹ - 1) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have h3 : HasDerivAt (fun t : ℝ => (t + 1) * Real.log t) (1 * Real.log x + (x + 1) * x⁻¹) x :=
      h1.mul h2
    have h4 : HasDerivAt (fun t : ℝ => 2 * (t - 1)) 2 x := by
      have h4a := ((hasDerivAt_id x).sub_const 1).const_mul (2 : ℝ)
      rw [mul_one] at h4a
      exact h4a
    have h5 := h3.sub h4
    have heq : 1 * Real.log x + (x + 1) * x⁻¹ - 2 = Real.log x + x⁻¹ - 1 := by
      have : (x + 1) * x⁻¹ = 1 + x⁻¹ := by rw [add_mul, mul_inv_cancel₀ hx0, one_mul]
      linarith
    rw [heq] at h5
    exact h5
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    rw [(hderiv x hx).deriv]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hlog
    linarith

lemma c223_pinsker_pointwise_one {x : ℝ} (hx : 0 < x) :
    3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * Real.log x - x + 1) := by
  let f : ℝ → ℝ := fun t => (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (4 * ((t + 1) * Real.log t - 2 * (t - 1))) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hA : HasDerivAt (fun u : ℝ => 2 * u + 4) 2 t := by
      have hAa := ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 4
      rw [mul_one] at hAa
      exact hAa
    have hB1 : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    have hB : HasDerivAt (fun u : ℝ => u * Real.log u - u + 1) (Real.log t) t := by
      have hB2 := (hB1.sub (hasDerivAt_id t)).add_const 1
      have heq : 1 * Real.log t + t * t⁻¹ - 1 = Real.log t := by
        rw [mul_inv_cancel₀ ht0]; ring
      rw [heq] at hB2
      exact hB2
    have hAB := hA.mul hB
    have hC : HasDerivAt (fun u : ℝ => 3 * (u - 1) ^ 2) (6 * (t - 1)) t := by
      have hsq : HasDerivAt (fun u : ℝ => (u - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
        ((hasDerivAt_id t).sub_const 1).pow 2
      have h3 := hsq.const_mul (3 : ℝ)
      have heq : 3 * (2 * (t - 1) ^ 1 * 1) = 6 * (t - 1) := by ring
      rw [heq] at h3
      exact h3
    have hsub := hAB.sub hC
    have heq : 2 * (t * Real.log t - t + 1) + (2 * t + 4) * Real.log t - 6 * (t - 1) =
        4 * ((t + 1) * Real.log t - 2 * (t - 1)) := by ring
    rw [heq] at hsub
    exact hsub
  have hf1 : f 1 = 0 := by
    dsimp only [f]
    rw [Real.log_one]
    ring
  have hg1 : ((1 : ℝ) + 1) * Real.log 1 - 2 * ((1 : ℝ) - 1) = 0 := by
    rw [Real.log_one]
    ring
  have hgoal : 0 ≤ f x := by
    rcases le_total x 1 with hle | hge
    · have hanti : AntitoneOn f (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · intro t ht
          exact (hderiv t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hderiv t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hderiv t ht.1).deriv]
          have hg := c223_pinsker_aux_g_monotone ht.1 (by norm_num : (0 : ℝ) < 1) (le_of_lt ht.2)
          linarith
      have hle' := hanti ⟨hx, hle⟩ ⟨by norm_num, le_rfl⟩ hle
      linarith
    · have hmono : MonotoneOn f (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · intro t ht
          have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) ht
          exact (hderiv t ht0).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht0 : (0 : ℝ) < t := lt_trans (by norm_num) ht
          exact (hderiv t ht0).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht0 : (0 : ℝ) < t := lt_trans (by norm_num) ht
          rw [(hderiv t ht0).deriv]
          have hg := c223_pinsker_aux_g_monotone (by norm_num : (0 : ℝ) < 1) ht0 (le_of_lt ht)
          linarith
      have hge' := hmono (le_rfl : (1 : ℝ) ≤ 1) hge hge
      linarith
  dsimp only [f] at hgoal
  linarith

lemma c223_pinsker_pointwise_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    3 * (a - b) ^ 2 ≤ (2 * a + 4 * b) * (a * Real.log (a / b) - a + b) := by
  have h1 := c223_pinsker_pointwise_one (div_pos ha hb)
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hlhs : b ^ 2 * (3 * (a / b - 1) ^ 2) = 3 * (a - b) ^ 2 := by
    field_simp [hb0]
  have hrhs : b ^ 2 * ((2 * (a / b) + 4) * (a / b * Real.log (a / b) - a / b + 1)) =
      (2 * a + 4 * b) * (a * Real.log (a / b) - a + b) := by
    field_simp [hb0]
  linarith

lemma c223_classical_pinsker_l1 {ι : Type*} (s : Finset ι)
    (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsum_p : ∑ i ∈ s, p i = 1) (hsum_q : ∑ i ∈ s, q i = 1) :
    (1 / 2 : ℝ) * (∑ i ∈ s, |p i - q i|) ^ 2 ≤
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  let f : ι → ℝ := fun i => |p i - q i| / Real.sqrt (2 * p i + 4 * q i)
  let g : ι → ℝ := fun i => Real.sqrt (2 * p i + 4 * q i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hfg : ∑ i ∈ s, f i * g i = ∑ i ∈ s, |p i - q i| := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hpos : 0 < 2 * p i + 4 * q i := by linarith [hp i hi, hq i hi]
    have hsq0 : Real.sqrt (2 * p i + 4 * q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    exact div_mul_cancel₀ _ hsq0
  have hg2 : ∑ i ∈ s, g i ^ 2 = 6 := by
    have hterm : ∀ i ∈ s, g i ^ 2 = 2 * p i + 4 * q i := fun i hi =>
      Real.sq_sqrt (by linarith [hp i hi, hq i hi])
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hsum_p, hsum_q]
    ring
  have hf2 : ∑ i ∈ s, f i ^ 2 ≤ (1 / 3 : ℝ) * ∑ i ∈ s, p i * Real.log (p i / q i) := by
    have hterm : ∀ i ∈ s, f i ^ 2 ≤ (1 / 3 : ℝ) * (p i * Real.log (p i / q i) - p i + q i) := by
      intro i hi
      have hpos : 0 < 2 * p i + 4 * q i := by linarith [hp i hi, hq i hi]
      have hpt := c223_pinsker_pointwise_ab (hp i hi) (hq i hi)
      have hfeq : f i ^ 2 = (p i - q i) ^ 2 / (2 * p i + 4 * q i) := by
        dsimp only [f]
        rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt hpos)]
      rw [hfeq, div_le_iff₀ hpos]
      linarith
    have hsum := Finset.sum_le_sum hterm
    have hrhs : ∑ i ∈ s, (1 / 3 : ℝ) * (p i * Real.log (p i / q i) - p i + q i) =
        (1 / 3 : ℝ) * ∑ i ∈ s, p i * Real.log (p i / q i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_p, hsum_q]
      ring
    linarith
  rw [hfg, hg2] at hcs
  linarith

lemma c223_sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
  | insert x s hx ih =>
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have has : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg has
    have hih := ih has
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    nlinarith

lemma c223_classical_pinsker_l2 {ι : Type*} (s : Finset ι)
    (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsum_p : ∑ i ∈ s, p i = 1) (hsum_q : ∑ i ∈ s, q i = 1) :
    (1 / 2 : ℝ) * ∑ i ∈ s, (p i - q i) ^ 2 ≤
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  have h1 := c223_classical_pinsker_l1 s p q hp hq hsum_p hsum_q
  have h2 := c223_sum_sq_le_sq_sum_nonneg s (fun i => |p i - q i|) (fun i _ => abs_nonneg _)
  have hsq : ∑ i ∈ s, |p i - q i| ^ 2 = ∑ i ∈ s, (p i - q i) ^ 2 :=
    Finset.sum_congr rfl (fun i _ => sq_abs _)
  rw [hsq] at h2
  linarith

lemma c223_classical_petz_dpi_kl {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (W : X → Y → ℝ) (p q : X → ℝ)
    (hWpos : ∀ x y, 0 < W x y)
    (hWsum : ∀ x, ∑ y : Y, W x y = 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) :
    let P : Y → ℝ := fun y => ∑ x : X, W x y * p x
    let Q : Y → ℝ := fun y => ∑ x : X, W x y * q x
    let r : X → ℝ := fun x => ∑ y : Y, q x * W x y * (P y / Q y)
    ∑ x : X, p x * Real.log (p x / r x) ≤
      (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) := by
  intro P Q r
  have hPpos : ∀ y : Y, 0 < P y := fun y =>
    Finset.sum_pos (fun x _ => mul_pos (hWpos x y) (hp x)) Finset.univ_nonempty
  have hQpos : ∀ y : Y, 0 < Q y := fun y =>
    Finset.sum_pos (fun x _ => mul_pos (hWpos x y) (hq x)) Finset.univ_nonempty
  have hterm : ∀ x : X,
      p x * Real.log (p x / r x) ≤
        ∑ y : Y, (W x y * p x) * Real.log ((W x y * p x) / (q x * W x y * (P y / Q y))) := by
    intro x
    have hlog := c223_classical_log_sum_le (Finset.univ : Finset Y) Finset.univ_nonempty
      (fun y => W x y * p x) (fun y => q x * W x y * (P y / Q y))
      (fun y _ => mul_pos (hWpos x y) (hp x))
      (fun y _ => mul_pos (mul_pos (hq x) (hWpos x y)) (div_pos (hPpos y) (hQpos y)))
    have hA : ∑ y : Y, W x y * p x = p x := by
      rw [← Finset.sum_mul, hWsum x, one_mul]
    rw [hA] at hlog
    exact hlog
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) => hterm x)
  have hsimp : ∀ x : X, ∀ y : Y,
      (W x y * p x) * Real.log ((W x y * p x) / (q x * W x y * (P y / Q y))) =
        W x y * (p x * Real.log (p x / q x)) - (W x y * p x) * Real.log (P y / Q y) := by
    intro x y
    have hWxy : W x y ≠ 0 := ne_of_gt (hWpos x y)
    have hratio : (W x y * p x) / (q x * W x y * (P y / Q y)) = (p x / q x) / (P y / Q y) := by
      rw [mul_comm (q x) (W x y), mul_assoc (W x y) (q x), mul_div_mul_left _ _ hWxy,
          div_mul_eq_div_div]
    rw [hratio, Real.log_div (ne_of_gt (div_pos (hp x) (hq x))) (ne_of_gt (div_pos (hPpos y) (hQpos y)))]
    ring
  have hrhs_eq :
      ∑ x : X, ∑ y : Y, (W x y * p x) * Real.log ((W x y * p x) / (q x * W x y * (P y / Q y))) =
        (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) := by
    calc ∑ x : X, ∑ y : Y, (W x y * p x) * Real.log ((W x y * p x) / (q x * W x y * (P y / Q y)))
        = ∑ x : X, ∑ y : Y,
            (W x y * (p x * Real.log (p x / q x)) - (W x y * p x) * Real.log (P y / Q y)) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hsimp x y))
      _ = (∑ x : X, ∑ y : Y, W x y * (p x * Real.log (p x / q x))) -
            (∑ x : X, ∑ y : Y, (W x y * p x) * Real.log (P y / Q y)) := by
          simp only [Finset.sum_sub_distrib]
      _ = (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) := by
          congr 1
          · refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [← Finset.sum_mul, hWsum x, one_mul]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [← Finset.sum_mul]
  rw [hrhs_eq] at hsum
  exact hsum

lemma c223_classical_petz_pinsker_l2 {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (W : X → Y → ℝ) (p q : X → ℝ)
    (hWpos : ∀ x y, 0 < W x y)
    (hWsum : ∀ x, ∑ y : Y, W x y = 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hsum_p : ∑ x : X, p x = 1) :
    let P : Y → ℝ := fun y => ∑ x : X, W x y * p x
    let Q : Y → ℝ := fun y => ∑ x : X, W x y * q x
    let r : X → ℝ := fun x => ∑ y : Y, q x * W x y * (P y / Q y)
    (1 / 2 : ℝ) * ∑ x : X, (p x - r x) ^ 2 ≤
      (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) ∧
    (1 / 2 : ℝ) * (∑ x : X, |p x - r x|) ^ 2 ≤
      (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) := by
  intro P Q r
  have hPpos : ∀ y : Y, 0 < P y := fun y =>
    Finset.sum_pos (fun x _ => mul_pos (hWpos x y) (hp x)) Finset.univ_nonempty
  have hQpos : ∀ y : Y, 0 < Q y := fun y =>
    Finset.sum_pos (fun x _ => mul_pos (hWpos x y) (hq x)) Finset.univ_nonempty
  have hrpos : ∀ x : X, 0 < r x := fun x =>
    Finset.sum_pos
      (fun y _ => mul_pos (mul_pos (hq x) (hWpos x y)) (div_pos (hPpos y) (hQpos y)))
      Finset.univ_nonempty
  have hsum_r : ∑ x : X, r x = 1 := by
    calc ∑ x : X, r x
        = ∑ y : Y, ∑ x : X, (W x y * q x) * (P y / Q y) := by
          dsimp only [r]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by ring))
      _ = ∑ y : Y, Q y * (P y / Q y) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [← Finset.sum_mul]
      _ = ∑ y : Y, P y := by
          refine Finset.sum_congr rfl (fun y _ => mul_div_cancel₀ (P y) (ne_of_gt (hQpos y)))
      _ = ∑ x : X, (∑ y : Y, W x y) * p x := by
          dsimp only [P]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.sum_mul]
      _ = 1 := by
          simp only [hWsum, one_mul, hsum_p]
  have hdpi := c223_classical_petz_dpi_kl W p q hWpos hWsum hp hq
  have hl1 := c223_classical_pinsker_l1 (Finset.univ : Finset X) p r
    (fun x _ => hp x) (fun x _ => hrpos x) hsum_p hsum_r
  have hl2 := c223_classical_pinsker_l2 (Finset.univ : Finset X) p r
    (fun x _ => hp x) (fun x _ => hrpos x) hsum_p hsum_r
  exact ⟨le_trans hl2 hdpi, le_trans hl1 hdpi⟩

lemma c223_classical_petz_dpi_kl_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y]
    (W : X → Y → ℝ) (p q : X → ℝ)
    (hWnn : ∀ x y, 0 ≤ W x y)
    (hWsum : ∀ x, ∑ y : Y, W x y = 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hQpos : ∀ y : Y, 0 < ∑ x : X, W x y * q x) :
    let P : Y → ℝ := fun y => ∑ x : X, W x y * p x
    let Q : Y → ℝ := fun y => ∑ x : X, W x y * q x
    let r : X → ℝ := fun x => ∑ y : Y, q x * W x y * (P y / Q y)
    (∀ y : Y, 0 < P y) ∧
    (∀ x : X, 0 < r x) ∧
    ∑ x : X, p x * Real.log (p x / r x) ≤
      (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) := by
  intro P Q r
  have hPpos : ∀ y : Y, 0 < P y := by
    intro y
    by_contra hle
    have hzero : ∀ x : X, W x y = 0 := by
      intro x
      by_contra hne
      have hWpos : 0 < W x y := lt_of_le_of_ne (hWnn x y) (Ne.symm hne)
      have hterm_pos : 0 < W x y * p x := mul_pos hWpos (hp x)
      have hsum_ge : W x y * p x ≤ P y :=
        Finset.single_le_sum (fun x' _ => mul_nonneg (hWnn x' y) (le_of_lt (hp x')))
          (Finset.mem_univ x)
      linarith
    have hQ0 : Q y = 0 := by
      dsimp only [Q]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [hzero x, zero_mul]
    linarith [hQpos y]
  have hsx_ne : ∀ x : X, (Finset.univ.filter (fun y : Y => W x y ≠ 0)).Nonempty := by
    intro x
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ y : Y, W x y = 0 := by
      intro y
      by_contra hy
      have hmem : y ∈ Finset.univ.filter (fun y : Y => W x y ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [hne] at hmem
      exact Finset.notMem_empty y hmem
    have hsum0 : ∑ y : Y, W x y = 0 := Finset.sum_eq_zero (fun y _ => h0 y)
    linarith [hWsum x]
  have hrpos : ∀ x : X, 0 < r x := by
    intro x
    obtain ⟨y₀, hy₀⟩ := hsx_ne x
    have hWy0 : 0 < W x y₀ :=
      lt_of_le_of_ne (hWnn x y₀) (Ne.symm (Finset.mem_filter.mp hy₀).2)
    have hterm_pos : 0 < q x * W x y₀ * (P y₀ / Q y₀) :=
      mul_pos (mul_pos (hq x) hWy0) (div_pos (hPpos y₀) (hQpos y₀))
    have hle : q x * W x y₀ * (P y₀ / Q y₀) ≤ r x :=
      Finset.single_le_sum
        (fun y _ => mul_nonneg (mul_nonneg (le_of_lt (hq x)) (hWnn x y))
          (le_of_lt (div_pos (hPpos y) (hQpos y))))
        (Finset.mem_univ y₀)
    linarith
  have hterm : ∀ x : X,
      p x * Real.log (p x / r x) ≤
        ∑ y : Y, (W x y * (p x * Real.log (p x / q x)) - (W x y * p x) * Real.log (P y / Q y)) := by
    intro x
    set sx : Finset Y := Finset.univ.filter (fun y : Y => W x y ≠ 0)
    have hA : ∑ y ∈ sx, W x y * p x = p x := by
      have hsub : ∑ y ∈ sx, W x y * p x = ∑ y : Y, W x y * p x := by
        refine Finset.sum_subset (Finset.subset_univ sx) (fun y _ hnot => ?_)
        have hW0 : W x y = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
        rw [hW0, zero_mul]
      rw [hsub, ← Finset.sum_mul, hWsum x, one_mul]
    have hB : ∑ y ∈ sx, q x * W x y * (P y / Q y) = r x := by
      refine Finset.sum_subset (Finset.subset_univ sx) (fun y _ hnot => ?_)
      have hW0 : W x y = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
      rw [hW0, mul_zero, zero_mul]
    have hlog := c223_classical_log_sum_le sx (hsx_ne x)
      (fun y => W x y * p x) (fun y => q x * W x y * (P y / Q y))
      (fun y hy => mul_pos (lt_of_le_of_ne (hWnn x y) (Ne.symm (Finset.mem_filter.mp hy).2)) (hp x))
      (fun y hy => mul_pos
        (mul_pos (hq x) (lt_of_le_of_ne (hWnn x y) (Ne.symm (Finset.mem_filter.mp hy).2)))
        (div_pos (hPpos y) (hQpos y)))
    rw [hA, hB] at hlog
    have hcongr :
        ∑ y ∈ sx, (W x y * p x) * Real.log ((W x y * p x) / (q x * W x y * (P y / Q y))) =
          ∑ y ∈ sx, (W x y * (p x * Real.log (p x / q x)) - (W x y * p x) * Real.log (P y / Q y)) := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      have hWxy : W x y ≠ 0 := (Finset.mem_filter.mp hy).2
      have hratio : (W x y * p x) / (q x * W x y * (P y / Q y)) = (p x / q x) / (P y / Q y) := by
        rw [mul_comm (q x) (W x y), mul_assoc (W x y) (q x), mul_div_mul_left _ _ hWxy,
            div_mul_eq_div_div]
      rw [hratio, Real.log_div (ne_of_gt (div_pos (hp x) (hq x))) (ne_of_gt (div_pos (hPpos y) (hQpos y)))]
      ring
    have hext :
        ∑ y ∈ sx, (W x y * (p x * Real.log (p x / q x)) - (W x y * p x) * Real.log (P y / Q y)) =
          ∑ y : Y, (W x y * (p x * Real.log (p x / q x)) - (W x y * p x) * Real.log (P y / Q y)) := by
      refine Finset.sum_subset (Finset.subset_univ sx) (fun y _ hnot => ?_)
      have hW0 : W x y = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
      rw [hW0]
      ring
    rw [hcongr, hext] at hlog
    exact hlog
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) => hterm x)
  have hrhs_eq :
      ∑ x : X, ∑ y : Y, (W x y * (p x * Real.log (p x / q x)) - (W x y * p x) * Real.log (P y / Q y)) =
        (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) := by
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_sub_distrib _ _), Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_mul, hWsum x, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Finset.sum_mul]
  rw [hrhs_eq] at hsum
  exact ⟨hPpos, hrpos, hsum⟩

lemma c223_t68_separation_bundle :
    (∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
      jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
      2 * jlmsModDefect q p < jlmsTotalDefect 1 q p) ∧
    ((11 / 2 : ℝ) * jlmsModDefect (3 / 4) (1 / 10) < jlmsCoherenceDefect 1 (1 / 10) ∧
      (13 / 2 : ℝ) * jlmsModDefect (3 / 4) (1 / 10) < jlmsTotalDefect 1 (3 / 4) (1 / 10)) ∧
    (∀ (p M : ℝ), 0 < p → p ≤ 1 → 0 < M →
      ∃ q : ℝ, 1 / 2 < q ∧ q < 1 ∧
        M * jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
        M * jlmsModDefect q p < jlmsTotalDefect 1 q p) :=
  ⟨c221_t68_global_two_x_gap,
   c221_t68_benchmark_five_half_gap,
   c221_t68_unbounded_mult_separation⟩

lemma c223_traceless_sum_sq_le_two_mul_tv_sq {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (hsum : ∑ i ∈ s, x i = 0) :
    (1 / 2 : ℝ) * ∑ i ∈ s, x i ^ 2 ≤ ((1 / 2 : ℝ) * ∑ i ∈ s, |x i|) ^ 2 := by
  let p : ι → ℝ := fun i => max (x i) 0
  let q : ι → ℝ := fun i => max (-x i) 0
  have hp_nn : ∀ i ∈ s, 0 ≤ p i := fun i _ => le_max_right (x i) 0
  have hq_nn : ∀ i ∈ s, 0 ≤ q i := fun i _ => le_max_right (-x i) 0
  have hsub : ∀ i ∈ s, p i - q i = x i := by
    intro i _
    dsimp only [p, q]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -x i ≤ 0)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -x i)]; ring
  have hadd : ∀ i ∈ s, p i + q i = |x i| := by
    intro i _
    dsimp only [p, q]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -x i ≤ 0), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -x i), abs_of_nonpos h]; ring
  have hsq : ∀ i ∈ s, p i ^ 2 + q i ^ 2 = x i ^ 2 := by
    intro i _
    dsimp only [p, q]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -x i ≤ 0)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -x i)]; ring
  set P : ℝ := ∑ i ∈ s, p i
  set Q : ℝ := ∑ i ∈ s, q i
  have hPQ_sub : P - Q = 0 := by
    have h1 : ∑ i ∈ s, (p i - q i) = P - Q := by rw [Finset.sum_sub_distrib]
    rw [← h1, Finset.sum_congr rfl hsub, hsum]
  have hPQ_add : P + Q = ∑ i ∈ s, |x i| := by
    have h1 : ∑ i ∈ s, (p i + q i) = P + Q := by rw [Finset.sum_add_distrib]
    rw [← h1, Finset.sum_congr rfl hadd]
  have hP_sq : ∑ i ∈ s, p i ^ 2 ≤ P ^ 2 := c223_sum_sq_le_sq_sum_nonneg s p hp_nn
  have hQ_sq : ∑ i ∈ s, q i ^ 2 ≤ Q ^ 2 := c223_sum_sq_le_sq_sum_nonneg s q hq_nn
  have hsum_sq : ∑ i ∈ s, x i ^ 2 = (∑ i ∈ s, p i ^ 2) + (∑ i ∈ s, q i ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => (hsq i hi).symm)
  have hPQ_eq : P = (1 / 2 : ℝ) * ∑ i ∈ s, |x i| := by linarith
  have hQP_eq : Q = (1 / 2 : ℝ) * ∑ i ∈ s, |x i| := by linarith
  rw [hPQ_eq] at hP_sq
  rw [hQP_eq] at hQ_sq
  linarith

lemma c223_classical_pinsker_l2_sharp {ι : Type*} (s : Finset ι)
    (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsum_p : ∑ i ∈ s, p i = 1) (hsum_q : ∑ i ∈ s, q i = 1) :
    ∑ i ∈ s, (p i - q i) ^ 2 ≤ ∑ i ∈ s, p i * Real.log (p i / q i) := by
  have hzero : ∑ i ∈ s, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_p, hsum_q, sub_self]
  have htr := c223_traceless_sum_sq_le_two_mul_tv_sq s (fun i => p i - q i) hzero
  have hl1 := c223_classical_pinsker_l1 s p q hp hq hsum_p hsum_q
  have hsq : ((1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i|) ^ 2 =
      (1 / 4 : ℝ) * (∑ i ∈ s, |p i - q i|) ^ 2 := by ring
  linarith

lemma c223_classical_petz_pinsker_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y]
    (W : X → Y → ℝ) (p q : X → ℝ)
    (hWnn : ∀ x y, 0 ≤ W x y)
    (hWsum : ∀ x, ∑ y : Y, W x y = 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hsum_p : ∑ x : X, p x = 1)
    (hQpos : ∀ y : Y, 0 < ∑ x : X, W x y * q x) :
    let P : Y → ℝ := fun y => ∑ x : X, W x y * p x
    let Q : Y → ℝ := fun y => ∑ x : X, W x y * q x
    let r : X → ℝ := fun x => ∑ y : Y, q x * W x y * (P y / Q y)
    ∑ x : X, (p x - r x) ^ 2 ≤
      (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) ∧
    (1 / 2 : ℝ) * ∑ x : X, (p x - r x) ^ 2 ≤
      (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) ∧
    (1 / 2 : ℝ) * (∑ x : X, |p x - r x|) ^ 2 ≤
      (∑ x : X, p x * Real.log (p x / q x)) - (∑ y : Y, P y * Real.log (P y / Q y)) := by
  intro P Q r
  obtain ⟨_hPpos, hrpos, hdpi⟩ :=
    c223_classical_petz_dpi_kl_nonneg W p q hWnn hWsum hp hq hQpos
  have hsum_r : ∑ x : X, r x = 1 := by
    calc ∑ x : X, r x
        = ∑ y : Y, ∑ x : X, (W x y * q x) * (P y / Q y) := by
          dsimp only [r]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by ring))
      _ = ∑ y : Y, Q y * (P y / Q y) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [← Finset.sum_mul]
      _ = ∑ y : Y, P y := by
          refine Finset.sum_congr rfl (fun y _ => mul_div_cancel₀ (P y) (ne_of_gt (hQpos y)))
      _ = ∑ x : X, (∑ y : Y, W x y) * p x := by
          dsimp only [P]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.sum_mul]
      _ = 1 := by
          simp only [hWsum, one_mul, hsum_p]
  have hl2s := c223_classical_pinsker_l2_sharp (Finset.univ : Finset X) p r
    (fun x _ => hp x) (fun x _ => hrpos x) hsum_p hsum_r
  have hl2 := c223_classical_pinsker_l2 (Finset.univ : Finset X) p r
    (fun x _ => hp x) (fun x _ => hrpos x) hsum_p hsum_r
  have hl1 := c223_classical_pinsker_l1 (Finset.univ : Finset X) p r
    (fun x _ => hp x) (fun x _ => hrpos x) hsum_p hsum_r
  exact ⟨le_trans hl2s hdpi, le_trans hl2 hdpi, le_trans hl1 hdpi⟩

lemma c223_classical_bhattacharyya_fvdg {ι : Type*} (s : Finset ι)
    (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsum_p : ∑ i ∈ s, p i = 1) (hsum_q : ∑ i ∈ s, q i = 1) :
    ((1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i|) ^ 2 ≤
      1 - (∑ i ∈ s, Real.sqrt (p i * q i)) ^ 2 := by
  let f : ι → ℝ := fun i => |Real.sqrt (p i) - Real.sqrt (q i)|
  let g : ι → ℝ := fun i => Real.sqrt (p i) + Real.sqrt (q i)
  set F : ℝ := ∑ i ∈ s, Real.sqrt (p i * q i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hfg : ∑ i ∈ s, f i * g i = ∑ i ∈ s, |p i - q i| := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    dsimp only [f, g]
    have hadd_nn : 0 ≤ Real.sqrt (p i) + Real.sqrt (q i) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i hi)
    have h2 : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hq i hi)
    calc |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i))
        = |Real.sqrt (p i) - Real.sqrt (q i)| * |Real.sqrt (p i) + Real.sqrt (q i)| := by
          rw [abs_of_nonneg hadd_nn]
      _ = |(Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i))| := by
          rw [← abs_mul]
      _ = |p i - q i| := by
          congr 1
          nlinarith
  have hf2 : ∑ i ∈ s, f i ^ 2 = 2 * (1 - F) := by
    have hterm : ∀ i ∈ s, f i ^ 2 = p i + q i - 2 * Real.sqrt (p i * q i) := by
      intro i hi
      dsimp only [f]
      rw [sq_abs]
      have h1 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i hi)
      have h2 : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hq i hi)
      have h3 : Real.sqrt (p i) * Real.sqrt (q i) = Real.sqrt (p i * q i) :=
        (Real.sqrt_mul (hp i hi) (q i)).symm
      nlinarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum_p, hsum_q]
    ring
  have hg2 : ∑ i ∈ s, g i ^ 2 = 2 * (1 + F) := by
    have hterm : ∀ i ∈ s, g i ^ 2 = p i + q i + 2 * Real.sqrt (p i * q i) := by
      intro i hi
      dsimp only [g]
      have h1 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i hi)
      have h2 : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hq i hi)
      have h3 : Real.sqrt (p i) * Real.sqrt (q i) = Real.sqrt (p i * q i) :=
        (Real.sqrt_mul (hp i hi) (q i)).symm
      nlinarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum_p, hsum_q]
    ring
  rw [hfg, hf2, hg2] at hcs
  have h4 : 2 * (1 - F) * (2 * (1 + F)) = 4 * (1 - F ^ 2) := by ring
  have hl : ((1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i|) ^ 2 =
      (1 / 4 : ℝ) * (∑ i ∈ s, |p i - q i|) ^ 2 := by ring
  linarith

lemma c223_fidelity_log_to_pinsker_chain {F T Δ : ℝ}
    (hFpos : 0 < F) (hFvdG : T ^ 2 ≤ 1 - F ^ 2)
    (hJRSWW : -2 * Real.log F ≤ Δ) :
    Real.exp (-(Δ / 2)) ≤ F ∧
    2 * (1 - F) ≤ Δ ∧
    1 - F ^ 2 ≤ Δ ∧
    T ^ 2 ≤ Δ := by
  have hlog : Real.log F ≤ F - 1 := Real.log_le_sub_one_of_pos hFpos
  have hexp : Real.exp (-(Δ / 2)) ≤ F := by
    have h1 : -(Δ / 2) ≤ Real.log F := by linarith
    calc Real.exp (-(Δ / 2)) ≤ Real.exp (Real.log F) := Real.exp_le_exp.mpr h1
      _ = F := Real.exp_log hFpos
  have h2 : 2 * (1 - F) ≤ Δ := by linarith
  have h3 : 1 - F ^ 2 ≤ Δ := by nlinarith [sq_nonneg (1 - F)]
  have h4 : T ^ 2 ≤ Δ := by linarith
  exact ⟨hexp, h2, h3, h4⟩

lemma c223_real_sq_convex_sum {ι : Type*} (s : Finset ι)
    (w a : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (hsum_w : ∑ j ∈ s, w j = 1) :
    (∑ j ∈ s, w j * a j) ^ 2 ≤ ∑ j ∈ s, w j * a j ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun j => Real.sqrt (w j)) (fun j => Real.sqrt (w j) * a j)
  have hlhs : ∑ j ∈ s, Real.sqrt (w j) * (Real.sqrt (w j) * a j) =
      ∑ j ∈ s, w j * a j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    calc Real.sqrt (w j) * (Real.sqrt (w j) * a j)
        = Real.sqrt (w j) ^ 2 * a j := by ring
      _ = w j * a j := by rw [Real.sq_sqrt (hw j hj)]
  have hrhs1 : ∑ j ∈ s, Real.sqrt (w j) ^ 2 = 1 := by
    have h1 : ∑ j ∈ s, Real.sqrt (w j) ^ 2 = ∑ j ∈ s, w j :=
      Finset.sum_congr rfl (fun j hj => Real.sq_sqrt (hw j hj))
    rw [h1, hsum_w]
  have hrhs2 : ∑ j ∈ s, (Real.sqrt (w j) * a j) ^ 2 = ∑ j ∈ s, w j * a j ^ 2 := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    calc (Real.sqrt (w j) * a j) ^ 2
        = Real.sqrt (w j) ^ 2 * a j ^ 2 := by ring
      _ = w j * a j ^ 2 := by rw [Real.sq_sqrt (hw j hj)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact hcs

lemma c223_complex_normSq_convex_sum {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ j ∈ s, 0 ≤ w j) (hsum_w : ∑ j ∈ s, w j = 1) :
    Complex.normSq (∑ j ∈ s, (w j : ℂ) * z j) ≤ ∑ j ∈ s, w j * Complex.normSq (z j) := by
  classical
  have hre : ∀ t : Finset ι,
      (∑ j ∈ t, (w j : ℂ) * z j).re = ∑ j ∈ t, w j * (z j).re := by
    intro t
    induction t using Finset.induction with
    | empty => simp only [Finset.sum_empty, Complex.zero_re]
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Complex.add_re, ih,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have him : ∀ t : Finset ι,
      (∑ j ∈ t, (w j : ℂ) * z j).im = ∑ j ∈ t, w j * (z j).im := by
    intro t
    induction t using Finset.induction with
    | empty => simp only [Finset.sum_empty, Complex.zero_im]
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Complex.add_im, ih,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have h1 := c223_real_sq_convex_sum s w (fun j => (z j).re) hw hsum_w
  have h2 := c223_real_sq_convex_sum s w (fun j => (z j).im) hw hsum_w
  have hrhs : ∑ j ∈ s, w j * Complex.normSq (z j) =
      (∑ j ∈ s, w j * (z j).re ^ 2) + (∑ j ∈ s, w j * (z j).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.normSq_apply]
    ring
  rw [Complex.normSq_apply, hre s, him s, hrhs, ← sq, ← sq]
  linarith

lemma c223_matrix_normSq_convex_sum {ι n : Type*} [Fintype n] (s : Finset ι)
    (w : ι → ℝ) (M : ι → Matrix n n ℂ) (R : Matrix n n ℂ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hsum_w : ∑ j ∈ s, w j = 1) :
    ∑ i : n, ∑ k : n, Complex.normSq ((∑ j ∈ s, (w j : ℂ) • M j - R) i k) ≤
      ∑ j ∈ s, w j * ∑ i : n, ∑ k : n, Complex.normSq ((M j - R) i k) := by
  classical
  have hcast : ∀ t : Finset ι, ∑ j ∈ t, (w j : ℂ) = ((∑ j ∈ t, w j : ℝ) : ℂ) := by
    intro t
    induction t using Finset.induction with
    | empty => simp only [Finset.sum_empty, Complex.ofReal_zero]
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, Complex.ofReal_add]
  have hsum_wc : ∑ j ∈ s, (w j : ℂ) = 1 := by
    rw [hcast s, hsum_w, Complex.ofReal_one]
  have hmat_sum : ∀ (t : Finset ι) (i k : n),
      (∑ j ∈ t, (w j : ℂ) • M j) i k = ∑ j ∈ t, (w j : ℂ) * M j i k := by
    intro t i k
    induction t using Finset.induction with
    | empty => simp only [Finset.sum_empty, Matrix.zero_apply]
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.add_apply, ih,
          Matrix.smul_apply, smul_eq_mul]
  have hentry : ∀ (i k : n),
      (∑ j ∈ s, (w j : ℂ) • M j - R) i k = ∑ j ∈ s, (w j : ℂ) * (M j - R) i k := by
    intro i k
    rw [Matrix.sub_apply, hmat_sum s i k]
    have hrhs : ∑ j ∈ s, (w j : ℂ) * (M j - R) i k =
        (∑ j ∈ s, (w j : ℂ) * M j i k) - (∑ j ∈ s, (w j : ℂ)) * R i k := by
      have hterm : ∀ j ∈ s, (w j : ℂ) * (M j - R) i k =
          (w j : ℂ) * M j i k - (w j : ℂ) * R i k := by
        intro j _
        rw [Matrix.sub_apply, mul_sub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hrhs, hsum_wc, one_mul]
  have hle : ∑ i : n, ∑ k : n, Complex.normSq ((∑ j ∈ s, (w j : ℂ) • M j - R) i k) ≤
      ∑ i : n, ∑ k : n, ∑ j ∈ s, w j * Complex.normSq ((M j - R) i k) := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => ?_))
    rw [hentry i k]
    exact c223_complex_normSq_convex_sum s w (fun j => (M j - R) i k) hw hsum_w
  have hswap : ∑ i : n, ∑ k : n, ∑ j ∈ s, w j * Complex.normSq ((M j - R) i k) =
      ∑ j ∈ s, w j * ∑ i : n, ∑ k : n, Complex.normSq ((M j - R) i k) := by
    calc ∑ i : n, ∑ k : n, ∑ j ∈ s, w j * Complex.normSq ((M j - R) i k)
        = ∑ i : n, ∑ j ∈ s, ∑ k : n, w j * Complex.normSq ((M j - R) i k) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ j ∈ s, ∑ i : n, ∑ k : n, w j * Complex.normSq ((M j - R) i k) := Finset.sum_comm
      _ = ∑ j ∈ s, w j * ∑ i : n, ∑ k : n, Complex.normSq ((M j - R) i k) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have h1 : ∀ i : n, ∑ k : n, w j * Complex.normSq ((M j - R) i k) =
              w j * ∑ k : n, Complex.normSq ((M j - R) i k) :=
            fun i => by rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum]
  rw [hswap] at hle
  exact hle

lemma c223_weighted_avg_exists_le {ι : Type*} (s : Finset ι)
    (w f : ι → ℝ) (B : ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hsum_w : ∑ j ∈ s, w j = 1)
    (havg : ∑ j ∈ s, w j * f j ≤ B) :
    ∃ j ∈ s, 0 < w j ∧ f j ≤ B := by
  by_contra hall
  have hall' : ∀ j ∈ s, 0 < w j → B < f j := by
    intro j hj hpos
    by_cases hle : f j ≤ B
    · exact False.elim (hall ⟨j, hj, hpos, hle⟩)
    · linarith
  have hle : ∀ j ∈ s, w j * B ≤ w j * f j := by
    intro j hj
    rcases eq_or_lt_of_le (hw j hj) with h0 | hpos
    · rw [← h0]; simp only [zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hall' j hj hpos)) (hw j hj)
  have hex : ∃ j ∈ s, 0 < w j := by
    by_contra hnone
    have hzero : ∑ j ∈ s, w j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rcases eq_or_lt_of_le (hw j hj) with h0 | hpos
      · exact h0.symm
      · exact False.elim (hnone ⟨j, hj, hpos⟩)
    linarith
  obtain ⟨j₀, hj₀, hwj₀⟩ := hex
  have hlt : w j₀ * B < w j₀ * f j₀ := mul_lt_mul_of_pos_left (hall' j₀ hj₀ hwj₀) hwj₀
  have hsum_lt : ∑ j ∈ s, w j * B < ∑ j ∈ s, w j * f j :=
    Finset.sum_lt_sum hle ⟨j₀, hj₀, hlt⟩
  have hB : ∑ j ∈ s, w j * B = B := by
    rw [← Finset.sum_mul, hsum_w, one_mul]
  linarith

lemma c223_target_69_parts1235 :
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
    (∀ C : ℝ,
      C - jlmsCoherenceDefect 1 (1 / 4) <
        C - Real.sqrt ((1 : ℝ) / ((100 : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / (1 / 100 : ℝ)))) ∧
    (∀ (c_H c_SQL : ℝ), 0 < c_H → 0 < c_SQL →
      Filter.Tendsto
        (fun N : ℕ => (c_H / ((N : ℕ) : ℝ)) / (c_SQL / Real.sqrt ((N : ℕ) : ℝ)))
        Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N → (c_H / c_SQL) ^ 2 < ((N : ℕ) : ℝ) →
        c_H / ((N : ℕ) : ℝ) < c_SQL / Real.sqrt ((N : ℕ) : ℝ)) :=
  ⟨c221_target_69_part1,
   c221_target_69_part2,
   c221_target_69_part3,
   c220_certified_N100_envelope_strict_gap,
   c221_target_69_part5⟩

lemma c223_jrsww_mixture_frob_bound {ι : Type*} (s : Finset ι)
    (w F E : ι → ℝ) (E_mix Δ : ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hsum_w : ∑ j ∈ s, w j = 1)
    (hE_nn : 0 ≤ E_mix) (hE_conv : E_mix ≤ ∑ j ∈ s, w j * E j)
    (hchain : ∀ j ∈ s, (1 / 2 : ℝ) * E j ≤ 1 - F j)
    (hFpos : 0 < ∑ j ∈ s, w j * F j)
    (hJRSWW : -2 * Real.log (∑ j ∈ s, w j * F j) ≤ Δ) :
    Real.exp (-(Δ / 2)) ≤ ∑ j ∈ s, w j * F j ∧
    E_mix ≤ Δ ∧
    (1 / 2 : ℝ) * E_mix ≤ Δ := by
  set F_mix : ℝ := ∑ j ∈ s, w j * F j
  have hlog : Real.log F_mix ≤ F_mix - 1 := Real.log_le_sub_one_of_pos hFpos
  have hexp : Real.exp (-(Δ / 2)) ≤ F_mix := by
    have h1 : -(Δ / 2) ≤ Real.log F_mix := by linarith
    calc Real.exp (-(Δ / 2)) ≤ Real.exp (Real.log F_mix) := Real.exp_le_exp.mpr h1
      _ = F_mix := Real.exp_log hFpos
  have havg : ∑ j ∈ s, w j * ((1 / 2 : ℝ) * E j) ≤ ∑ j ∈ s, w j * (1 - F j) :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hchain j hj) (hw j hj))
  have hlhs : ∑ j ∈ s, w j * ((1 / 2 : ℝ) * E j) = (1 / 2 : ℝ) * ∑ j ∈ s, w j * E j := by
    have h1 : ∀ j ∈ s, w j * ((1 / 2 : ℝ) * E j) = (1 / 2 : ℝ) * (w j * E j) := fun j _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hrhs : ∑ j ∈ s, w j * (1 - F j) = 1 - F_mix := by
    have h1 : ∀ j ∈ s, w j * (1 - F j) = w j - w j * F j := fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hsum_w]
  rw [hlhs, hrhs] at havg
  have hE_le : E_mix ≤ Δ := by linarith
  have hhalf_le : (1 / 2 : ℝ) * E_mix ≤ Δ := by linarith
  exact ⟨hexp, hE_le, hhalf_le⟩

lemma c223_pure_state_jrsww_to_frob_pinsker {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) (Δ : ℝ)
    (hρH : ρ.IsHermitian) (hρ_idem : ρ * ρ = ρ) (hρ_tr : ρ.trace = 1)
    (hτH : τ.IsHermitian) (hτ_tr : τ.trace = 1)
    (hτ_quad : ∀ x : n → ℂ, 0 ≤ (∑ p : n, ∑ q : n, star (x p) * τ p q * x q).re)
    (hFpos : 0 < (ρ * τ).trace.re)
    (hJRSWW : -Real.log (ρ * τ).trace.re ≤ Δ) :
    (1 / 2 : ℝ) * aqecFrobDistSq τ ρ ≤ Δ ∧
    (1 - (ρ * τ).trace.re) ^ 2 ≤ aqecFrobDistSq τ ρ := by
  obtain ⟨hsq, hfrob, _hle⟩ :=
    c220_pure_state_fidelity_frob_chain ρ τ hρH hρ_idem hρ_tr hτH hτ_tr hτ_quad
  have hlog : Real.log (ρ * τ).trace.re ≤ (ρ * τ).trace.re - 1 :=
    Real.log_le_sub_one_of_pos hFpos
  exact ⟨by linarith, hsq⟩


end QTEQECLimits
