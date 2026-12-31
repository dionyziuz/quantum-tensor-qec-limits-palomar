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
-- Part IV: Master Targets (target_62 .. target_66)
-- =============================================================================

lemma test_s8c_quad_wall_scaling (k d L r E : ℕ)
    (hd : 1 ≤ d)
    (hwall : k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) + 4 * E * d ^ 2)
    (hsup : 2 * (320 * r ^ 4 * (L * L)) ≤ k * d ^ 2) :
    k ≤ 8 * E := by
  have hd2 : 0 < d ^ 2 := by positivity
  have h1 : k * d ^ 2 ≤ 8 * E * d ^ 2 := by linarith
  exact Nat.le_of_mul_le_mul_right h1 hd2

lemma test_s8b_coupler_efficiency_amgm (L d eCross : ℕ) (hdL : d ≤ L) :
    2 * ((d : ℕ) : ℝ) ^ 2 * ((eCross : ℕ) : ℝ) ≤
      ((d : ℕ) : ℝ) * (((L * L : ℕ) : ℝ) + ((eCross : ℕ) : ℝ) ^ 2) := by
  have hdL' : ((d : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) := by exact_mod_cast hdL
  have hd0 : (0 : ℝ) ≤ ((d : ℕ) : ℝ) := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ ((eCross : ℕ) : ℝ) := Nat.cast_nonneg eCross
  have h1 : (0 : ℝ) ≤ ((d : ℕ) : ℝ) * (((L : ℕ) : ℝ) - ((eCross : ℕ) : ℝ)) ^ 2 :=
    mul_nonneg hd0 (sq_nonneg _)
  have h2 : (0 : ℝ) ≤ ((d : ℕ) : ℝ) * (((L : ℕ) : ℝ) - ((d : ℕ) : ℝ)) * ((eCross : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg hd0 (sub_nonneg.mpr hdL')) he0
  push_cast
  linarith

lemma test_bpt_div_mul_le_two_mul (L P : ℕ) (hP : 1 ≤ P) (hPL : P ≤ 2 * L) :
    (L / P + 1) * P ≤ 2 * L := by
  by_cases h : P ≤ L
  · have hq : 1 ≤ L / P := Nat.div_pos h (by omega)
    have h1 : (L / P + 1) * P ≤ 2 * (L / P) * P := by
      apply Nat.mul_le_mul_right
      omega
    have h2 : (L / P) * P ≤ L := Nat.div_mul_le_self L P
    nlinarith
  · have hq : L / P = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq]
    omega

lemma qte8_zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma qte8_dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (α : m → ZMod 2) (u : n → ZMod 2) :
    dotProduct (H.transpose.mulVec α) u = dotProduct α (H.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qte8_hgp_orth {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0 := by
  ext ⟨i₁, j₂⟩ ⟨k₁, l₂⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply]
  have h1 : (∑ x : n₁ × n₂, hgpHX H₁ H₂ (i₁, j₂) (Sum.inl x) *
      (hgpHZ H₁ H₂).transpose (Sum.inl x) (k₁, l₂)) = H₁ k₁ i₁ * H₂ j₂ l₂ := by
    rw [Fintype.sum_prod_type]
    simp [hgpHX, hgpHZ, binHoriz, binKron, Matrix.one_apply]
    ring
  have h2 : (∑ x : m₁ × m₂, hgpHX H₁ H₂ (i₁, j₂) (Sum.inr x) *
      (hgpHZ H₁ H₂).transpose (Sum.inr x) (k₁, l₂)) = H₁ k₁ i₁ * H₂ j₂ l₂ := by
    rw [Fintype.sum_prod_type]
    simp [hgpHX, hgpHZ, binHoriz, binKron, Matrix.one_apply]
  rw [h1, h2]
  exact qte8_zmod2_add_self _

lemma qte8_pi_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n] (u : n → ZMod 2) :
    ∑ j : n, u j • Pi.single j (1 : ZMod 2) = u := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

lemma qte8_dotProduct_zero_of_mem_binRowSpace {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) {v u : n → ZMod 2}
    (hv : v ∈ binRowSpace H) (hu : u ∈ binKer H) :
    dotProduct v u = 0 := by
  rcases hv with ⟨α, rfl⟩
  change dotProduct (H.transpose.mulVec α) u = 0
  rw [qte8_dotProduct_transpose_mulVec]
  have hu0 : H.mulVec u = 0 := hu
  rw [hu0, dotProduct_zero]

lemma qte8_finrank_range_transpose_add_ker {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] (H : Matrix m n K) :
    Module.finrank K (LinearMap.range H.transpose.mulVecLin) +
      Module.finrank K (LinearMap.ker H.mulVecLin) =
      Module.finrank K (n → K) := by
  have h1 : Module.finrank K (LinearMap.range H.transpose.mulVecLin) = H.transpose.rank := rfl
  have h2 : H.transpose.rank = H.rank := Matrix.rank_transpose H
  have h3 : H.rank + Module.finrank K (LinearMap.ker H.mulVecLin) = Module.finrank K (n → K) :=
    LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  omega

lemma qte8_finrank_binRowSpace_add_binKer {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (binRowSpace H) + Module.finrank (ZMod 2) (binKer H) =
      Module.finrank (ZMod 2) (n → ZMod 2) :=
  qte8_finrank_range_transpose_add_ker H

lemma qte8_mem_range_transpose_iff_dotProduct {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n K) (v : n → K) :
    v ∈ LinearMap.range H.transpose.mulVecLin ↔
      ∀ u ∈ LinearMap.ker H.mulVecLin, dotProduct v u = 0 := by
  have hdot_tr : ∀ (α : m → K) (u : n → K),
      dotProduct (H.transpose.mulVec α) u = dotProduct α (H.mulVec u) := by
    intro α u
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmem_zero : ∀ {w u : n → K},
      w ∈ LinearMap.range H.transpose.mulVecLin → u ∈ LinearMap.ker H.mulVecLin →
      dotProduct w u = 0 := by
    intro w u hw hu
    rcases hw with ⟨α, rfl⟩
    change dotProduct (H.transpose.mulVec α) u = 0
    rw [hdot_tr]
    have hu0 : H.mulVec u = 0 := hu
    rw [hu0, dotProduct_zero]
  constructor
  · intro hv u hu
    exact hmem_zero hv hu
  · intro hv
    let kerH := LinearMap.ker H.mulVecLin
    let φ : (n → K) →ₗ[K] (kerH →ₗ[K] K) :=
      { toFun := fun w =>
          { toFun := fun u => dotProduct w u.1
            map_add' := fun u₁ u₂ => dotProduct_add w u₁.1 u₂.1
            map_smul' := fun c u => by
              change dotProduct w (c • u.1) = c * dotProduct w u.1
              rw [dotProduct_smul, smul_eq_mul] }
        map_add' := fun w₁ w₂ => by
          ext u
          exact add_dotProduct w₁ w₂ u.1
        map_smul' := fun c w => by
          ext u
          change dotProduct (c • w) u.1 = c * dotProduct w u.1
          rw [smul_dotProduct, smul_eq_mul] }
    have hle : LinearMap.range H.transpose.mulVecLin ≤ LinearMap.ker φ := by
      intro w hw
      rw [LinearMap.mem_ker]
      ext u
      exact hmem_zero hw u.2
    have hsurj : Function.Surjective φ := by
      intro f
      obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
        kerH.subtype (Submodule.ker_subtype kerH)
      let g : (n → K) →ₗ[K] K := f.comp p
      refine ⟨fun j => g (Pi.single j 1), ?_⟩
      ext u
      have hsum : ∑ j : n, u.1 j • Pi.single j (1 : K) = u.1 := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hdot : dotProduct (fun j => g (Pi.single j 1)) u.1 = g u.1 := by
        calc dotProduct (fun j => g (Pi.single j 1)) u.1
            = ∑ j : n, u.1 j * g (Pi.single j 1) := by
                simp only [dotProduct, mul_comm]
          _ = ∑ j : n, g (u.1 j • Pi.single j 1) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [map_smul, smul_eq_mul]
          _ = g (∑ j : n, u.1 j • Pi.single j 1) := (map_sum g _ _).symm
          _ = g u.1 := by rw [hsum]
      change dotProduct (fun j => g (Pi.single j 1)) u.1 = f u
      rw [hdot]
      change f (p (kerH.subtype u)) = f u
      have hpu : p (kerH.subtype u) = u := LinearMap.congr_fun hp u
      rw [hpu]
    have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hfin_range : Module.finrank K (LinearMap.range φ) =
        Module.finrank K (LinearMap.ker H.mulVecLin) := by
      change Module.finrank K (LinearMap.range φ) = Module.finrank K kerH
      rw [hrange, finrank_top, Module.finrank_linearMap, Module.finrank_self, mul_one]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hbk := qte8_finrank_range_transpose_add_ker H
    have hfin_eq : Module.finrank K (LinearMap.ker φ) ≤
        Module.finrank K (LinearMap.range H.transpose.mulVecLin) := by
      omega
    have heq : LinearMap.range H.transpose.mulVecLin = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_le hle hfin_eq
    rw [heq, LinearMap.mem_ker]
    ext u
    exact hv u.1 u.2

lemma qte8_mem_binRowSpace_iff_dotProduct {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (v : n → ZMod 2) :
    v ∈ binRowSpace H ↔ ∀ u ∈ binKer H, dotProduct v u = 0 :=
  qte8_mem_range_transpose_iff_dotProduct H v

lemma qte8_cleaning_abstract_field {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (S : Submodule K (n → K)) (A : Finset n) (u : n → K)
    (h : ∀ v : n → K, (∀ j, j ∉ A → v j = 0) →
      (∀ s ∈ S, dotProduct v s = 0) → dotProduct v u = 0) :
    ∃ s ∈ S, ∀ j ∈ A, s j = u j := by
  let resA : (n → K) →ₗ[K] (A → K) :=
    { toFun := fun w j => w j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : Submodule K (A → K) := S.map resA
  by_cases hu : resA u ∈ T
  · rcases hu with ⟨s, hs, hsu⟩
    exact ⟨s, hs, fun j hj => congr_fun hsu ⟨j, hj⟩⟩
  · exfalso
    let q0 : (A → K) ⧸ T := Submodule.mkQ T (resA u)
    have hq0 : q0 ≠ 0 := by
      intro h0
      exact hu ((Submodule.Quotient.mk_eq_zero T).mp h0)
    let f0 : K →ₗ[K] ((A → K) ⧸ T) :=
      { toFun := fun c => c • q0
        map_add' := fun c₁ c₂ => add_smul c₁ c₂ q0
        map_smul' := fun c₁ c₂ => by
          change (c₁ * c₂) • q0 = c₁ • (c₂ • q0)
          rw [mul_smul] }
    have hker : LinearMap.ker f0 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      change c • q0 = 0 at hc
      rcases smul_eq_zero.mp hc with rfl | h0
      · rfl
      · exact absurd h0 hq0
    obtain ⟨g0, hg0⟩ := LinearMap.exists_leftInverse_of_injective f0 hker
    let g : (A → K) →ₗ[K] K := g0.comp (Submodule.mkQ T)
    have hgu : g (resA u) = 1 := by
      have h1 := LinearMap.congr_fun hg0 (1 : K)
      simpa [g, f0, q0] using h1
    let v : n → K := fun j => if hj : j ∈ A then g (Pi.single ⟨j, hj⟩ 1) else 0
    have hdot_eq : ∀ w : n → K, dotProduct v w = g (resA w) := by
      intro w
      have hsum : ∑ j : A, w j.1 • Pi.single j (1 : K) = resA w := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply, resA]
      calc dotProduct v w
          = ∑ j ∈ A, v j * w j := by
              unfold dotProduct
              symm
              refine Finset.sum_subset (Finset.subset_univ A) fun j _ hj => ?_
              simp [v, hj]
        _ = ∑ j : A, v j.1 * w j.1 := (Finset.sum_coe_sort A (fun j => v j * w j)).symm
        _ = ∑ j : A, g (w j.1 • Pi.single j 1) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [v]
              split_ifs with h
              · rw [map_smul, smul_eq_mul, mul_comm]
              · exact absurd j.2 h
        _ = g (∑ j : A, w j.1 • Pi.single j 1) := (map_sum g _ _).symm
        _ = g (resA w) := by rw [hsum]
    have hv_supp : ∀ j, j ∉ A → v j = 0 := fun j hj => by simp [v, hj]
    have hv_orth : ∀ s ∈ S, dotProduct v s = 0 := by
      intro s hs
      rw [hdot_eq s]
      have hmem : resA s ∈ T := ⟨s, hs, rfl⟩
      have hq : Submodule.mkQ T (resA s) = 0 := (Submodule.Quotient.mk_eq_zero T).mpr hmem
      change g0 (Submodule.mkQ T (resA s)) = 0
      rw [hq, map_zero]
    have hv_u : dotProduct v u = 0 := h v hv_supp hv_orth
    rw [hdot_eq u, hgu] at hv_u
    exact one_ne_zero hv_u

lemma qte8_cleaning_abstract {n : Type*} [Fintype n] [DecidableEq n]
    (S : Submodule (ZMod 2) (n → ZMod 2)) (A : Finset n) (u : n → ZMod 2)
    (h : ∀ v : n → ZMod 2, (∀ j, j ∉ A → v j = 0) →
      (∀ s ∈ S, dotProduct v s = 0) → dotProduct v u = 0) :
    ∃ s ∈ S, ∀ j ∈ A, (u + s) j = 0 := by
  obtain ⟨s, hs, hsu⟩ := qte8_cleaning_abstract_field S A u h
  refine ⟨s, hs, fun j hj => ?_⟩
  change u j + s j = 0
  rw [hsu j hj]
  exact qte8_zmod2_add_self (u j)

lemma qte8_finrank_sub_le_card_of_ker_le {K : Type*} [Field K] {n : Type*} [Fintype n]
    (U W S : Submodule K (n → K)) (C_sep : Finset n)
    (hWU : W ≤ U) (hSU : S ≤ U)
    (hclean : ∀ u ∈ U, ∃ w ∈ W, u + w ∈ S)
    (hsep : ∀ v ∈ S, (∀ j ∈ C_sep, v j = 0) → v ∈ W) :
    Module.finrank K U - Module.finrank K W ≤ C_sep.card := by
  let W' : Submodule K U := W.comap U.subtype
  let q : S →ₗ[K] (U ⧸ W') :=
    { toFun := fun v => Submodule.mkQ W' ⟨v.1, hSU v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hq_surj : Function.Surjective q := by
    intro x
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective W' x
    obtain ⟨w, hw, huw⟩ := hclean u.1 u.2
    refine ⟨⟨u.1 + w, huw⟩, ?_⟩
    change Submodule.mkQ W' ⟨u.1 + w, hSU huw⟩ = Submodule.mkQ W' u
    have hdiff : (⟨u.1 + w, hSU huw⟩ : U) - u = ⟨w, hWU hw⟩ := by
      ext j
      simp
    rw [← sub_eq_zero, ← map_sub, hdiff]
    exact (Submodule.Quotient.mk_eq_zero W').mpr hw
  let r : S →ₗ[K] (C_sep → K) :=
    { toFun := fun v j => v.1 j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_le : LinearMap.ker r ≤ LinearMap.ker q := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hv0 : ∀ j ∈ C_sep, v.1 j = 0 := fun j hj => congr_fun hv ⟨j, hj⟩
    have hvW : v.1 ∈ W := hsep v.1 v.2 hv0
    exact (Submodule.Quotient.mk_eq_zero W').mpr hvW
  have hker_mono : Module.finrank K (LinearMap.ker r) ≤ Module.finrank K (LinearMap.ker q) :=
    Submodule.finrank_mono hker_le
  have hq_rn := LinearMap.finrank_range_add_finrank_ker q
  have hr_rn := LinearMap.finrank_range_add_finrank_ker r
  have hq_range : Module.finrank K (LinearMap.range q) = Module.finrank K (U ⧸ W') := by
    rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top]
  have hquot := Submodule.finrank_quotient_add_finrank W'
  let e : W' ≃ₗ[K] W :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hWU y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hW'_fin : Module.finrank K W' = Module.finrank K W := e.finrank_eq
  have hr_le : Module.finrank K (LinearMap.range r) ≤ C_sep.card := by
    calc Module.finrank K (LinearMap.range r)
        ≤ Module.finrank K (C_sep → K) := Submodule.finrank_le _
      _ = Fintype.card C_sep := Module.finrank_pi K
      _ = C_sep.card := Fintype.card_coe C_sep
  omega

lemma qte8_hgp_ker_transpose_HX {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (hH₂ : binKer H₂.transpose = ⊥) :
    binKer (hgpHX H₁ H₂).transpose = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have hy0 : (hgpHX H₁ H₂).transpose.mulVec y = 0 := hy
  ext ⟨i₁, j₂⟩
  have hrow : ∀ l₂ : n₂, (H₂.transpose.mulVec (fun j => y (i₁, j))) l₂ = 0 := by
    intro l₂
    have h0 := congr_fun hy0 (Sum.inl (i₁, l₂))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl] at h0 ⊢
    rw [Fintype.sum_prod_type] at h0
    simpa [Matrix.one_apply] using h0
  have hmem : (fun j => y (i₁, j)) ∈ binKer H₂.transpose := funext hrow
  rw [hH₂, Submodule.mem_bot] at hmem
  exact congr_fun hmem j₂

lemma qte8_hgp_ker_transpose_HZ {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (hH₁ : binKer H₁.transpose = ⊥) :
    binKer (hgpHZ H₁ H₂).transpose = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have hy0 : (hgpHZ H₁ H₂).transpose.mulVec y = 0 := hy
  ext ⟨k₁, l₂⟩
  have hrow : ∀ i₁ : n₁, (H₁.transpose.mulVec (fun k => y (k, l₂))) i₁ = 0 := by
    intro i₁
    have h0 := congr_fun hy0 (Sum.inl (i₁, l₂))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl] at h0 ⊢
    rw [Fintype.sum_prod_type] at h0
    simpa [Matrix.one_apply] using h0
  have hmem : (fun k => y (k, l₂)) ∈ binKer H₁.transpose := funext hrow
  rw [hH₁, Submodule.mem_bot] at hmem
  exact congr_fun hmem k₁

theorem target_65 :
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
      10 * bptPlanarCap 1000 31 < bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20)) := by
  unfold bptNonPlanarCap bptPlanarCap bptCouplerBudget
  norm_num

lemma qte8_binRowSpace_HX_le_binKer_HZ {n mx mz : Type*} [Fintype n] [Fintype mx] [Fintype mz]
    (C : CSSCode n mx mz) :
    binRowSpace C.HX ≤ binKer C.HZ := by
  intro v hv
  rcases hv with ⟨α, rfl⟩
  change C.HZ.mulVec (C.HX.transpose.mulVec α) = 0
  rw [Matrix.mulVec_mulVec]
  have horth : C.HZ * C.HX.transpose = 0 := by
    have h := congr_arg Matrix.transpose C.orth
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  rw [horth, Matrix.zero_mulVec]

lemma qte8_binRowSpace_HZ_le_binKer_HX {n mx mz : Type*} [Fintype n] [Fintype mx] [Fintype mz]
    (C : CSSCode n mx mz) :
    binRowSpace C.HZ ≤ binKer C.HX := by
  intro v hv
  rcases hv with ⟨α, rfl⟩
  change C.HX.mulVec (C.HZ.transpose.mulVec α) = 0
  rw [Matrix.mulVec_mulVec, C.orth, Matrix.zero_mulVec]

lemma qte8_bpt_coupler_144 : bptCouplerBudget 144 5 100 = 7 := by
  unfold bptCouplerBudget
  norm_num

lemma qte8_bpt_planar_144 : bptPlanarCap 144 12 = 1 := by
  unfold bptPlanarCap
  norm_num

lemma qte8_bpt_nonplanar_144 : bptNonPlanarCap 144 12 7 = 15 := by
  unfold bptNonPlanarCap bptPlanarCap
  norm_num

lemma c2_nat_kunneth_sub (a b c d : ℕ) (hc : c ≤ a) (hd : d ≤ b) :
    (a * b + c * d) - a * d - c * b = (a - c) * (b - d) := by
  have h : (a - c) * (b - d) + a * d + c * b = a * b + c * d := by
    zify [hc, hd]
    ring
  omega

lemma c2_mem_binKer_of_dotProduct_binRowSpace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (H : Matrix m n (ZMod 2)) (v : n → ZMod 2)
    (h : ∀ s ∈ binRowSpace H, dotProduct v s = 0) :
    v ∈ binKer H := by
  change H.mulVec v = 0
  ext i
  have hs : H.transpose.mulVec (Pi.single i (1 : ZMod 2)) ∈ binRowSpace H := ⟨Pi.single i 1, rfl⟩
  have h0 := h _ hs
  rw [dotProduct_comm, qte8_dotProduct_transpose_mulVec] at h0
  simpa [dotProduct, Pi.single_apply] using h0

lemma c2_dotProduct_zero_of_cover {n : Type*} [Fintype n] [DecidableEq n]
    (A B C_sep : Finset n) (hcov : A ∪ B ∪ C_sep = Finset.univ)
    (v u : n → ZMod 2)
    (hvA : ∀ j ∈ A, v j = 0) (hvC : ∀ j ∈ C_sep, v j = 0) (huB : ∀ j ∈ B, u j = 0) :
    dotProduct v u = 0 := by
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro j _
  have hj : j ∈ A ∪ B ∪ C_sep := by rw [hcov]; exact Finset.mem_univ j
  rcases Finset.mem_union.mp hj with hAB | hC
  · rcases Finset.mem_union.mp hAB with hA | hB
    · simp [hvA j hA]
    · simp [huB j hB]
  · simp [hvC j hC]

lemma c2_cleaning_of_sub_Z {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hA : ∀ v : n → ZMod 2, v ∈ binKer C.HZ → (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HX)
    (u : n → ZMod 2) (hu : u ∈ binKer C.HX) :
    ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0 := by
  apply qte8_cleaning_abstract (binRowSpace C.HZ) A u
  intro v hv_supp hv_orth
  have hv_ker : v ∈ binKer C.HZ := c2_mem_binKer_of_dotProduct_binRowSpace C.HZ v hv_orth
  have hv_row : v ∈ binRowSpace C.HX := hA v hv_ker hv_supp
  exact qte8_dotProduct_zero_of_mem_binRowSpace C.HX hv_row hu

lemma c2_cleaning_of_sub_X {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hA : ∀ v : n → ZMod 2, v ∈ binKer C.HX → (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ)
    (u : n → ZMod 2) (hu : u ∈ binKer C.HZ) :
    ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (u + s) j = 0 := by
  apply qte8_cleaning_abstract (binRowSpace C.HX) A u
  intro v hv_supp hv_orth
  have hv_ker : v ∈ binKer C.HX := c2_mem_binKer_of_dotProduct_binRowSpace C.HX v hv_orth
  have hv_row : v ∈ binRowSpace C.HZ := hA v hv_ker hv_supp
  exact qte8_dotProduct_zero_of_mem_binRowSpace C.HZ hv_row hu

def c2_vanishSubspace {n : Type*} (A : Finset n) : Submodule (ZMod 2) (n → ZMod 2) where
  carrier := {v | ∀ j ∈ A, v j = 0}
  add_mem' := by
    intro a b ha hb j hj
    simp [ha j hj, hb j hj]
  zero_mem' := by
    intro j _
    rfl
  smul_mem' := by
    intro c a ha j hj
    simp [ha j hj]

lemma c2_bpt_partition_bound_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B C_sep : Finset n)
    (hcov : A ∪ B ∪ C_sep = Finset.univ)
    (hAX : ∀ v : n → ZMod 2, v ∈ binKer C.HX → (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ)
    (hBZ : ∀ v : n → ZMod 2, v ∈ binKer C.HZ → (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HX) :
    Module.finrank (ZMod 2) (binKer C.HZ) - Module.finrank (ZMod 2) (binRowSpace C.HX) ≤
      C_sep.card := by
  apply qte8_finrank_sub_le_card_of_ker_le (binKer C.HZ) (binRowSpace C.HX)
    (binKer C.HZ ⊓ c2_vanishSubspace A) C_sep
  · exact qte8_binRowSpace_HX_le_binKer_HZ C
  · exact inf_le_left
  · intro u hu
    obtain ⟨w, hw, hclean⟩ := c2_cleaning_of_sub_X C A hAX u hu
    refine ⟨w, hw, ?_, hclean⟩
    exact Submodule.add_mem _ hu (qte8_binRowSpace_HX_le_binKer_HZ C hw)
  · intro v hv hvC
    rw [qte8_mem_binRowSpace_iff_dotProduct]
    intro u hu
    obtain ⟨sB, hsB, hcleanB⟩ := c2_cleaning_of_sub_Z C B hBZ u hu
    have hdot1 : dotProduct v (u + sB) = 0 :=
      c2_dotProduct_zero_of_cover A B C_sep hcov v (u + sB) hv.2 hvC hcleanB
    have hdot2 : dotProduct v sB = 0 := by
      rw [dotProduct_comm]
      exact qte8_dotProduct_zero_of_mem_binRowSpace C.HZ hsB hv.1
    rw [dotProduct_add, hdot2, add_zero] at hdot1
    exact hdot1

lemma c2_disjoint_union_Z_raw {n mx mz ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    [Fintype ι] [DecidableEq ι]
    (C : CSSCode n mx mz) (parts : ι → Finset n)
    (hdisj : ∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s))
    (hnoshare : ∀ (i : mz) (r s : ι), r ≠ s →
      (∃ j ∈ parts r, C.HZ i j ≠ 0) → ∀ j ∈ parts s, C.HZ i j = 0)
    (hcorr : ∀ r : ι, ∀ v : n → ZMod 2, v ∈ binKer C.HZ →
      (∀ j, j ∉ parts r → v j = 0) → v ∈ binRowSpace C.HX) :
    ∀ v : n → ZMod 2, v ∈ binKer C.HZ →
      (∀ j, j ∉ Finset.univ.biUnion parts → v j = 0) → v ∈ binRowSpace C.HX := by
  intro v hv hv_supp
  let vr : ι → (n → ZMod 2) := fun r j => if j ∈ parts r then v j else 0
  have hv_eq : v = ∑ r : ι, vr r := by
    ext j
    rw [Finset.sum_apply]
    by_cases hmem : ∃ r : ι, j ∈ parts r
    · rcases hmem with ⟨r₀, hr₀⟩
      rw [Finset.sum_eq_single r₀]
      · simp [vr, hr₀]
      · intro r _ hne
        have hnot : j ∉ parts r := Finset.disjoint_left.mp (hdisj r₀ r (Ne.symm hne)) hr₀
        simp [vr, hnot]
      · intro hnot
        exact absurd (Finset.mem_univ r₀) hnot
    · have hjnot : j ∉ Finset.univ.biUnion parts := by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact hmem
      rw [hv_supp j hjnot]
      symm
      apply Finset.sum_eq_zero
      intro r _
      have hnot : j ∉ parts r := fun hr => hmem ⟨r, hr⟩
      simp [vr, hnot]
  rw [hv_eq]
  apply Submodule.sum_mem
  intro r _
  apply hcorr r (vr r)
  · change C.HZ.mulVec (vr r) = 0
    ext i
    by_cases htouch : ∃ j ∈ parts r, C.HZ i j ≠ 0
    · have hrow : C.HZ.mulVec (vr r) i = C.HZ.mulVec v i := by
        unfold Matrix.mulVec dotProduct
        apply Finset.sum_congr rfl
        intro j _
        by_cases hjr : j ∈ parts r
        · simp [vr, hjr]
        · simp only [vr, hjr, ↓reduceIte, mul_zero]
          by_cases hjs : ∃ s : ι, j ∈ parts s
          · rcases hjs with ⟨s, hs⟩
            have hne : r ≠ s := fun heq => hjr (heq ▸ hs)
            rw [hnoshare i r s hne htouch j hs, zero_mul]
          · have hjnot : j ∉ Finset.univ.biUnion parts := by
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact hjs
            rw [hv_supp j hjnot, mul_zero]
      rw [hrow]
      have hv0 : C.HZ.mulVec v = 0 := hv
      exact congrFun hv0 i
    · unfold Matrix.mulVec dotProduct
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjr : j ∈ parts r
      · have h0 : C.HZ i j = 0 := by
          by_contra hne
          exact htouch ⟨j, hjr, hne⟩
        simp [h0]
      · simp [vr, hjr]
  · intro j hj
    simp [vr, hj]

lemma c2_disjoint_union_X_raw {n mx mz ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    [Fintype ι] [DecidableEq ι]
    (C : CSSCode n mx mz) (parts : ι → Finset n)
    (hdisj : ∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s))
    (hnoshare : ∀ (i : mx) (r s : ι), r ≠ s →
      (∃ j ∈ parts r, C.HX i j ≠ 0) → ∀ j ∈ parts s, C.HX i j = 0)
    (hcorr : ∀ r : ι, ∀ v : n → ZMod 2, v ∈ binKer C.HX →
      (∀ j, j ∉ parts r → v j = 0) → v ∈ binRowSpace C.HZ) :
    ∀ v : n → ZMod 2, v ∈ binKer C.HX →
      (∀ j, j ∉ Finset.univ.biUnion parts → v j = 0) → v ∈ binRowSpace C.HZ := by
  intro v hv hv_supp
  let vr : ι → (n → ZMod 2) := fun r j => if j ∈ parts r then v j else 0
  have hv_eq : v = ∑ r : ι, vr r := by
    ext j
    rw [Finset.sum_apply]
    by_cases hmem : ∃ r : ι, j ∈ parts r
    · rcases hmem with ⟨r₀, hr₀⟩
      rw [Finset.sum_eq_single r₀]
      · simp [vr, hr₀]
      · intro r _ hne
        have hnot : j ∉ parts r := Finset.disjoint_left.mp (hdisj r₀ r (Ne.symm hne)) hr₀
        simp [vr, hnot]
      · intro hnot
        exact absurd (Finset.mem_univ r₀) hnot
    · have hjnot : j ∉ Finset.univ.biUnion parts := by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact hmem
      rw [hv_supp j hjnot]
      symm
      apply Finset.sum_eq_zero
      intro r _
      have hnot : j ∉ parts r := fun hr => hmem ⟨r, hr⟩
      simp [vr, hnot]
  rw [hv_eq]
  apply Submodule.sum_mem
  intro r _
  apply hcorr r (vr r)
  · change C.HX.mulVec (vr r) = 0
    ext i
    by_cases htouch : ∃ j ∈ parts r, C.HX i j ≠ 0
    · have hrow : C.HX.mulVec (vr r) i = C.HX.mulVec v i := by
        unfold Matrix.mulVec dotProduct
        apply Finset.sum_congr rfl
        intro j _
        by_cases hjr : j ∈ parts r
        · simp [vr, hjr]
        · simp only [vr, hjr, ↓reduceIte, mul_zero]
          by_cases hjs : ∃ s : ι, j ∈ parts s
          · rcases hjs with ⟨s, hs⟩
            have hne : r ≠ s := fun heq => hjr (heq ▸ hs)
            rw [hnoshare i r s hne htouch j hs, zero_mul]
          · have hjnot : j ∉ Finset.univ.biUnion parts := by
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact hjs
            rw [hv_supp j hjnot, mul_zero]
      rw [hrow]
      have hv0 : C.HX.mulVec v = 0 := hv
      exact congrFun hv0 i
    · unfold Matrix.mulVec dotProduct
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjr : j ∈ parts r
      · have h0 : C.HX i j = 0 := by
          by_contra hne
          exact htouch ⟨j, hjr, hne⟩
        simp [h0]
      · simp [vr, hjr]
  · intro j hj
    simp [vr, hj]

lemma c2_expansion_shielding_Z_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B : Finset n)
    (hAX : ∀ v : n → ZMod 2, v ∈ binKer C.HX → (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ)
    (hBZ : ∀ v : n → ZMod 2, v ∈ binKer C.HZ → (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HX)
    (hshield : ∀ i : mx, (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, j ∉ A ∪ B → C.HX i j = 0) :
    ∀ v : n → ZMod 2, v ∈ binKer C.HZ →
      (∀ j, j ∉ A ∪ B → v j = 0) → v ∈ binRowSpace C.HX := by
  intro v hv hv_supp
  obtain ⟨s, hs, hclean⟩ := c2_cleaning_of_sub_X C A hAX v hv
  obtain ⟨α, hα⟩ := hs
  let αA : mx → ZMod 2 := fun i => if ∃ j ∈ A, C.HX i j ≠ 0 then α i else 0
  let sA : n → ZMod 2 := C.HX.transpose.mulVec αA
  have hsA : sA ∈ binRowSpace C.HX := ⟨αA, rfl⟩
  have hvsA_ker : v + sA ∈ binKer C.HZ :=
    Submodule.add_mem _ hv (qte8_binRowSpace_HX_le_binKer_HZ C hsA)
  have hvsA_supp : ∀ j, j ∉ B → (v + sA) j = 0 := by
    intro j hjB
    by_cases hjA : j ∈ A
    · have hs_eq : sA j = s j := by
        rw [← hα]
        unfold sA Matrix.mulVec dotProduct
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.transpose_apply]
        by_cases h0 : C.HX i j = 0
        · simp [h0]
        · have hex : ∃ j' ∈ A, C.HX i j' ≠ 0 := ⟨j, hjA, h0⟩
          simp [αA, hex]
      change v j + sA j = 0
      rw [hs_eq]
      exact hclean j hjA
    · have hjAB : j ∉ A ∪ B := by
        simp [hjA, hjB]
      have hsA0 : sA j = 0 := by
        unfold sA Matrix.mulVec dotProduct
        apply Finset.sum_eq_zero
        intro i _
        simp only [Matrix.transpose_apply]
        by_cases hex : ∃ j' ∈ A, C.HX i j' ≠ 0
        · rw [hshield i hex j hjAB, zero_mul]
        · simp [αA, hex]
      change v j + sA j = 0
      rw [hv_supp j hjAB, hsA0, add_zero]
  have hvsA_row : v + sA ∈ binRowSpace C.HX := hBZ (v + sA) hvsA_ker hvsA_supp
  have hv_eq : v = (v + sA) + sA := by
    ext j
    simp [add_assoc, qte8_zmod2_add_self]
  rw [hv_eq]
  exact Submodule.add_mem _ hvsA_row hsA

lemma c2_expansion_shielding_X_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B : Finset n)
    (hAZ : ∀ v : n → ZMod 2, v ∈ binKer C.HZ → (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HX)
    (hBX : ∀ v : n → ZMod 2, v ∈ binKer C.HX → (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HZ)
    (hshield : ∀ i : mz, (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, j ∉ A ∪ B → C.HZ i j = 0) :
    ∀ v : n → ZMod 2, v ∈ binKer C.HX →
      (∀ j, j ∉ A ∪ B → v j = 0) → v ∈ binRowSpace C.HZ := by
  intro v hv hv_supp
  obtain ⟨s, hs, hclean⟩ := c2_cleaning_of_sub_Z C A hAZ v hv
  obtain ⟨α, hα⟩ := hs
  let αA : mz → ZMod 2 := fun i => if ∃ j ∈ A, C.HZ i j ≠ 0 then α i else 0
  let sA : n → ZMod 2 := C.HZ.transpose.mulVec αA
  have hsA : sA ∈ binRowSpace C.HZ := ⟨αA, rfl⟩
  have hvsA_ker : v + sA ∈ binKer C.HX :=
    Submodule.add_mem _ hv (qte8_binRowSpace_HZ_le_binKer_HX C hsA)
  have hvsA_supp : ∀ j, j ∉ B → (v + sA) j = 0 := by
    intro j hjB
    by_cases hjA : j ∈ A
    · have hs_eq : sA j = s j := by
        rw [← hα]
        unfold sA Matrix.mulVec dotProduct
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.transpose_apply]
        by_cases h0 : C.HZ i j = 0
        · simp [h0]
        · have hex : ∃ j' ∈ A, C.HZ i j' ≠ 0 := ⟨j, hjA, h0⟩
          simp [αA, hex]
      change v j + sA j = 0
      rw [hs_eq]
      exact hclean j hjA
    · have hjAB : j ∉ A ∪ B := by
        simp [hjA, hjB]
      have hsA0 : sA j = 0 := by
        unfold sA Matrix.mulVec dotProduct
        apply Finset.sum_eq_zero
        intro i _
        simp only [Matrix.transpose_apply]
        by_cases hex : ∃ j' ∈ A, C.HZ i j' ≠ 0
        · rw [hshield i hex j hjAB, zero_mul]
        · simp [αA, hex]
      change v j + sA j = 0
      rw [hv_supp j hjAB, hsA0, add_zero]
  have hvsA_row : v + sA ∈ binRowSpace C.HZ := hBX (v + sA) hvsA_ker hvsA_supp
  have hv_eq : v = (v + sA) + sA := by
    ext j
    simp [add_assoc, qte8_zmod2_add_self]
  rw [hv_eq]
  exact Submodule.add_mem _ hvsA_row hsA

lemma c2_finrank_range_transpose_eq_card_field {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] (H : Matrix m n K)
    (hker : LinearMap.ker H.transpose.mulVecLin = ⊥) :
    Module.finrank K (LinearMap.range H.transpose.mulVecLin) = Fintype.card m := by
  have h := LinearMap.finrank_range_add_finrank_ker H.transpose.mulVecLin
  rw [hker, finrank_bot K (m → K), add_zero, Module.finrank_pi] at h
  exact h

lemma c2_binRank_eq_card_of_ker_transpose_bot {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (hker : binKer H.transpose = ⊥) :
    Module.finrank (ZMod 2) (binRowSpace H) = Fintype.card m :=
  c2_finrank_range_transpose_eq_card_field H hker

lemma c2_finrank_binKer_eq_sub_of_ker_transpose_bot {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (hker : binKer H.transpose = ⊥) :
    Module.finrank (ZMod 2) (binKer H) = Fintype.card n - Fintype.card m := by
  have hsum := qte8_finrank_binRowSpace_add_binKer H
  have hrow := c2_binRank_eq_card_of_ker_transpose_bot H hker
  have hpi : Module.finrank (ZMod 2) (n → ZMod 2) = Fintype.card n := by
    rw [Module.finrank_pi]
  omega

def c2_suppSubspace {n : Type*} (S : Finset n) : Submodule (ZMod 2) (n → ZMod 2) where
  carrier := {v | ∀ j, j ∉ S → v j = 0}
  add_mem' := by
    intro a b ha hb j hj
    simp [ha j hj, hb j hj]
  zero_mem' := by
    intro j _
    rfl
  smul_mem' := by
    intro c a ha j hj
    simp [ha j hj]

lemma c2_finrank_inf_sub_eq_zero_of_le {n : Type*}
    (U W S : Submodule (ZMod 2) (n → ZMod 2))
    (hWU : W ≤ U) (hUS : U ⊓ S ≤ W) :
    Module.finrank (ZMod 2) ↥(U ⊓ S) - Module.finrank (ZMod 2) ↥(W ⊓ S) = 0 := by
  have heq : U ⊓ S = W ⊓ S := le_antisymm (le_inf hUS inf_le_right) (inf_le_inf_right S hWU)
  rw [heq, Nat.sub_self]

lemma c2_hgp_finrank_binRowSpace_HX {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (hH₂ : binKer H₂.transpose = ⊥) :
    Module.finrank (ZMod 2) (binRowSpace (hgpHX H₁ H₂)) =
      Fintype.card n₁ * Fintype.card m₂ := by
  have h := c2_binRank_eq_card_of_ker_transpose_bot (hgpHX H₁ H₂)
    (qte8_hgp_ker_transpose_HX H₁ H₂ hH₂)
  simp only [Fintype.card_prod] at h
  exact h.trans (by ring)

lemma c2_hgp_finrank_binRowSpace_HZ {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (hH₁ : binKer H₁.transpose = ⊥) :
    Module.finrank (ZMod 2) (binRowSpace (hgpHZ H₁ H₂)) =
      Fintype.card m₁ * Fintype.card n₂ := by
  have h := c2_binRank_eq_card_of_ker_transpose_bot (hgpHZ H₁ H₂)
    (qte8_hgp_ker_transpose_HZ H₁ H₂ hH₁)
  simp only [Fintype.card_prod] at h
  exact h.trans (by ring)

lemma c2_hgp_finrank_binKer_HZ {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (hH₁ : binKer H₁.transpose = ⊥) :
    Module.finrank (ZMod 2) (binKer (hgpHZ H₁ H₂)) =
      (Fintype.card n₁ * Fintype.card n₂ + Fintype.card m₁ * Fintype.card m₂) -
        Fintype.card m₁ * Fintype.card n₂ := by
  have h := c2_finrank_binKer_eq_sub_of_ker_transpose_bot (hgpHZ H₁ H₂)
    (qte8_hgp_ker_transpose_HZ H₁ H₂ hH₁)
  simp only [Fintype.card_sum, Fintype.card_prod] at h
  exact h

lemma c2_hgp_kunneth_finrank_sub {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (hH₁ : binKer H₁.transpose = ⊥) (hH₂ : binKer H₂.transpose = ⊥) :
    Module.finrank (ZMod 2) (binKer (hgpHZ H₁ H₂)) -
        Module.finrank (ZMod 2) (binRowSpace (hgpHX H₁ H₂)) =
      Module.finrank (ZMod 2) (binKer H₁) * Module.finrank (ZMod 2) (binKer H₂) := by
  have hm₁ : Fintype.card m₁ ≤ Fintype.card n₁ := by
    have h := qte8_finrank_binRowSpace_add_binKer H₁
    rw [c2_binRank_eq_card_of_ker_transpose_bot H₁ hH₁, Module.finrank_pi] at h
    omega
  have hm₂ : Fintype.card m₂ ≤ Fintype.card n₂ := by
    have h := qte8_finrank_binRowSpace_add_binKer H₂
    rw [c2_binRank_eq_card_of_ker_transpose_bot H₂ hH₂, Module.finrank_pi] at h
    omega
  rw [c2_hgp_finrank_binKer_HZ H₁ H₂ hH₁,
    c2_hgp_finrank_binRowSpace_HX H₁ H₂ hH₂,
    c2_finrank_binKer_eq_sub_of_ker_transpose_bot H₁ hH₁,
    c2_finrank_binKer_eq_sub_of_ker_transpose_bot H₂ hH₂]
  have hcomm :
      Fintype.card n₁ * Fintype.card n₂ + Fintype.card m₁ * Fintype.card m₂ -
          Fintype.card m₁ * Fintype.card n₂ - Fintype.card n₁ * Fintype.card m₂ =
        Fintype.card n₁ * Fintype.card n₂ + Fintype.card m₁ * Fintype.card m₂ -
          Fintype.card n₁ * Fintype.card m₂ - Fintype.card m₁ * Fintype.card n₂ := by
    omega
  rw [hcomm]
  exact c2_nat_kunneth_sub (Fintype.card n₁) (Fintype.card n₂)
    (Fintype.card m₁) (Fintype.card m₂) hm₁ hm₂

lemma c2_div_add_one_mul_le (L P : ℕ) (hPL : P ≤ 2 * L) :
    (L / P + 1) * P ≤ 2 * L := by
  by_cases h : P ≤ L
  · have h1 : L / P * P ≤ L := Nat.div_mul_le_self L P
    have h2 : (L / P + 1) * P = L / P * P + P := by ring
    omega
  · have hlt : L < P := by omega
    rw [Nat.div_eq_of_lt hlt]
    omega

lemma c2_bpt_nonplanar_mul_le (k d r Q P L E : ℕ)
    (hk : k ≤ 5 * r ^ 2 * Q ^ 2 + 2 * E)
    (hQP : Q * P ≤ 2 * L)
    (hd : d ≤ P ^ 2) :
    k * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * E := by
  have h1 : k * d ≤ (5 * r ^ 2 * Q ^ 2 + 2 * E) * d := Nat.mul_le_mul_right d hk
  have h2 : Q ^ 2 * d ≤ Q ^ 2 * P ^ 2 := Nat.mul_le_mul_left (Q ^ 2) hd
  have h3 : Q ^ 2 * P ^ 2 ≤ 4 * (L * L) := by
    have hsq : (Q * P) * (Q * P) ≤ (2 * L) * (2 * L) := Nat.mul_le_mul hQP hQP
    have heq1 : (Q * P) * (Q * P) = Q ^ 2 * P ^ 2 := by ring
    have heq2 : (2 * L) * (2 * L) = 4 * (L * L) := by ring
    omega
  have h4 : 5 * r ^ 2 * (Q ^ 2 * d) ≤ 5 * r ^ 2 * (4 * (L * L)) :=
    Nat.mul_le_mul_left (5 * r ^ 2) (le_trans h2 h3)
  have h5 : (5 * r ^ 2 * Q ^ 2 + 2 * E) * d = 5 * r ^ 2 * (Q ^ 2 * d) + 2 * d * E := by ring
  have h6 : 5 * r ^ 2 * (4 * (L * L)) = 20 * r ^ 2 * (L * L) := by ring
  omega

lemma c2_bpt_planar_mul_sq_le (k d r Q P L : ℕ)
    (hk : k ≤ 5 * r ^ 2 * Q ^ 2)
    (hQP : Q * P ≤ 2 * L)
    (hd : d ≤ 4 * r * P) :
    k * d ^ 2 ≤ 320 * r ^ 4 * (L * L) := by
  have h1 : k * d ^ 2 ≤ 5 * r ^ 2 * Q ^ 2 * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) hk
  have h2 : d ^ 2 ≤ 16 * r ^ 2 * P ^ 2 := by
    have hsq : d * d ≤ (4 * r * P) * (4 * r * P) := Nat.mul_le_mul hd hd
    have heq1 : d * d = d ^ 2 := by ring
    have heq2 : (4 * r * P) * (4 * r * P) = 16 * r ^ 2 * P ^ 2 := by ring
    omega
  have h3 : Q ^ 2 * P ^ 2 ≤ 4 * (L * L) := by
    have hsq : (Q * P) * (Q * P) ≤ (2 * L) * (2 * L) := Nat.mul_le_mul hQP hQP
    have heq1 : (Q * P) * (Q * P) = Q ^ 2 * P ^ 2 := by ring
    have heq2 : (2 * L) * (2 * L) = 4 * (L * L) := by ring
    omega
  have h4 : 5 * r ^ 2 * Q ^ 2 * d ^ 2 ≤ 5 * r ^ 2 * Q ^ 2 * (16 * r ^ 2 * P ^ 2) :=
    Nat.mul_le_mul_left (5 * r ^ 2 * Q ^ 2) h2
  have h5 : 5 * r ^ 2 * Q ^ 2 * (16 * r ^ 2 * P ^ 2) = 80 * r ^ 4 * (Q ^ 2 * P ^ 2) := by
    ring
  have h6 : 80 * r ^ 4 * (Q ^ 2 * P ^ 2) ≤ 80 * r ^ 4 * (4 * (L * L)) :=
    Nat.mul_le_mul_left (80 * r ^ 4) h3
  have h7 : 80 * r ^ 4 * (4 * (L * L)) = 320 * r ^ 4 * (L * L) := by ring
  omega

lemma c2_zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma c2_dotProduct_filter_one_card {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ZMod 2) (ha : a ≠ 0) :
    (Finset.univ.filter (fun v : Fin r → ZMod 2 => dotProduct v a = 1)).card = 2 ^ (r - 1) := by
  have hex : ∃ i₀ : Fin r, a i₀ ≠ 0 := by
    by_contra h
    exact ha (funext fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩)
  rcases hex with ⟨i₀, hi₀⟩
  have ha1 : a i₀ = 1 := c2_zmod2_eq_one_of_ne_zero hi₀
  let f : (Fin r → ZMod 2) → (Fin r → ZMod 2) := fun v => v + Pi.single i₀ (1 : ZMod 2)
  have hf_inv : ∀ v, f (f v) = v := by
    intro v
    ext i
    simp [f, add_assoc, qte8_zmod2_add_self]
  have hf_dot : ∀ v, dotProduct (f v) a = dotProduct v a + 1 := by
    intro v
    dsimp [f]
    rw [add_dotProduct]
    have hsingle : dotProduct (Pi.single i₀ (1 : ZMod 2)) a = 1 := by
      simp [dotProduct, Pi.single_apply, ha1]
    rw [hsingle]
  let S1 := Finset.univ.filter (fun v : Fin r → ZMod 2 => dotProduct v a = 1)
  let S0 := Finset.univ.filter (fun v : Fin r → ZMod 2 => dotProduct v a = 0)
  have hcard_eq : S1.card = S0.card := by
    apply Finset.card_bij (fun v _ => f v)
    · intro v hv
      simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hf_dot, hv]
      exact qte8_zmod2_add_self 1
    · intro v₁ _ v₂ _ hEq
      have h := congrArg f hEq
      simpa [hf_inv] using h
    · intro w hw
      refine ⟨f w, ?_, hf_inv w⟩
      simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [hf_dot, hw, zero_add]
  have hdisj : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv0
    simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv0
    rw [hv1] at hv0
    exact one_ne_zero hv0
  have hunion : S1 ∪ S0 = Finset.univ := by
    ext v
    simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : dotProduct v a = 0
    · exact Or.inr h0
    · exact Or.inl (c2_zmod2_eq_one_of_ne_zero h0)
  have htot : S1.card + S0.card = 2 ^ r := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  change S1.card = 2 ^ (r - 1)
  omega

lemma c3_exists_leftInverse_on_supported {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (H : Matrix m n (ZMod 2)) (S : Finset n)
    (hinj : ∀ w ∈ supportedSubspace S, H.mulVec w = 0 → w = 0) :
    ∃ L : (m → ZMod 2) →ₗ[ZMod 2] (n → ZMod 2), ∀ w ∈ supportedSubspace S, L (H.mulVec w) = w := by
  let C : CSSCode n (Fin 0) m :=
    ⟨Matrix.of (fun i _ => Fin.elim0 i), H, by ext i j; exact Fin.elim0 i⟩
  have hA : ∀ v : n → ZMod 2, v ∈ binKer C.HZ → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HX := by
    intro v hv hsupp
    have hv_supp : v ∈ supportedSubspace S := hsupp
    have hv0 : v = 0 := hinj v hv_supp hv
    rw [hv0]
    exact (binRowSpace C.HX).zero_mem
  have hex : ∀ j ∈ S, ∃ α : m → ZMod 2, ∀ k ∈ S, (H.transpose.mulVec α) k = if k = j then (1 : ZMod 2) else 0 := by
    intro j _hj
    let ej : n → ZMod 2 := fun k => if k = j then 1 else 0
    have hu : ej ∈ binKer C.HX := by
      change C.HX.mulVec ej = 0
      ext i
      exact Fin.elim0 i
    obtain ⟨s, hs, hclean⟩ := c2_cleaning_of_sub_Z C S hA ej hu
    have hα_ex : ∃ α : m → ZMod 2, H.transpose.mulVec α = s := hs
    obtain ⟨α, hα⟩ := hα_ex
    refine ⟨α, ?_⟩
    intro k hk
    rw [hα]
    have h0 : ej k + s k = 0 := hclean k hk
    have hneg : s k = -ej k := eq_neg_of_add_eq_zero_right h0
    rw [hneg]
    have h2 : ∀ x : ZMod 2, -x = x := by decide
    exact h2 (ej k)
  let α : n → m → ZMod 2 := fun j => if hj : j ∈ S then Classical.choose (hex j hj) else 0
  have hα_prop : ∀ j (hj : j ∈ S), ∀ k ∈ S, (H.transpose.mulVec (α j)) k = if k = j then (1 : ZMod 2) else 0 := by
    intro j hj
    dsimp [α]
    rw [dite_eq_left hj]
    exact Classical.choose_spec (hex j hj)
  have hα_zero : ∀ j, j ∉ S → α j = 0 := by
    intro j hj
    dsimp [α]
    rw [dite_eq_right hj]
  refine ⟨(Matrix.of α).mulVecLin, ?_⟩
  intro w hw
  have hw_zero : ∀ j, j ∉ S → w j = 0 := hw
  ext j
  change dotProduct (α j) (H.mulVec w) = w j
  by_cases hj : j ∈ S
  · have hdot : dotProduct (α j) (H.mulVec w) = dotProduct (H.transpose.mulVec (α j)) w := by
      rw [Matrix.dotProduct_mulVec]
      congr 1
      ext k
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    have hterm : ∀ k : n, (H.transpose.mulVec (α j)) k * w k = if k = j then w j else 0 := by
      intro k
      by_cases hk : k ∈ S
      · rw [hα_prop j hj k hk]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
      · have hwk : w k = 0 := hw_zero k hk
        have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [hwk, hkj]
    rw [hdot]
    change ∑ k : n, (H.transpose.mulVec (α j)) k * w k = w j
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hα_zero j hj, hw_zero j hj, dotProduct]

def c3_gridTileA (L s r : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p : Fin L × Fin L =>
    p.1.val % (s + r) < s ∧ p.2.val % (s + r) < s

def c3_gridStripH (L s r : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p : Fin L × Fin L =>
    r ≤ p.1.val % (s + r) ∧ p.1.val % (s + r) + r < s ∧ s ≤ p.2.val % (s + r)

def c3_gridStripV (L s r : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p : Fin L × Fin L =>
    s ≤ p.1.val % (s + r) ∧ r ≤ p.2.val % (s + r) ∧ p.2.val % (s + r) + r < s

def c3_gridCornerC (L s r : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ \ (c3_gridTileA L s r ∪ c3_gridStripH L s r ∪ c3_gridStripV L s r)

lemma c4_card_fin_Ico_le (N a b : ℕ) :
    ((Finset.univ : Finset (Fin N)).filter (fun x => a ≤ x.val ∧ x.val < b)).card ≤ b - a := by
  have hle : ((Finset.univ : Finset (Fin N)).filter (fun x => a ≤ x.val ∧ x.val < b)).card ≤
      (Finset.Ico a b).card := by
    apply Finset.card_le_card_of_injOn (fun x : Fin N => x.val)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      exact Fin.ext hxy
  simpa only [Nat.card_Ico] using hle

lemma c4_card_fin_box_le (N M a₁ b₁ a₂ b₂ : ℕ) :
    ((Finset.univ : Finset (Fin N × Fin M)).filter
      (fun p => a₁ ≤ p.1.val ∧ p.1.val < b₁ ∧ a₂ ≤ p.2.val ∧ p.2.val < b₂)).card ≤
      (b₁ - a₁) * (b₂ - a₂) := by
  have hsub :
      (Finset.univ : Finset (Fin N × Fin M)).filter
        (fun p => a₁ ≤ p.1.val ∧ p.1.val < b₁ ∧ a₂ ≤ p.2.val ∧ p.2.val < b₂) ⊆
      ((Finset.univ : Finset (Fin N)).filter (fun x => a₁ ≤ x.val ∧ x.val < b₁)) ×ˢ
      ((Finset.univ : Finset (Fin M)).filter (fun y => a₂ ≤ y.val ∧ y.val < b₂)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
  calc ((Finset.univ : Finset (Fin N × Fin M)).filter
          (fun p => a₁ ≤ p.1.val ∧ p.1.val < b₁ ∧ a₂ ≤ p.2.val ∧ p.2.val < b₂)).card
      ≤ (((Finset.univ : Finset (Fin N)).filter (fun x => a₁ ≤ x.val ∧ x.val < b₁)) ×ˢ
         ((Finset.univ : Finset (Fin M)).filter (fun y => a₂ ≤ y.val ∧ y.val < b₂))).card :=
        Finset.card_le_card hsub
    _ = ((Finset.univ : Finset (Fin N)).filter (fun x => a₁ ≤ x.val ∧ x.val < b₁)).card *
        ((Finset.univ : Finset (Fin M)).filter (fun y => a₂ ≤ y.val ∧ y.val < b₂)).card :=
        Finset.card_product _ _
    _ ≤ (b₁ - a₁) * (b₂ - a₂) :=
        Nat.mul_le_mul (c4_card_fin_Ico_le N a₁ b₁) (c4_card_fin_Ico_le M a₂ b₂)

lemma c4_gridCornerC_cell_card_le (L s r bx by_ : ℕ) (hP : 0 < s + r) :
    ((c3_gridCornerC L s r).filter
      (fun p => p.1.val / (s + r) = bx ∧ p.2.val / (s + r) = by_)).card ≤ 5 * r ^ 2 := by
  set P := s + r with hP_def
  let B1 := (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => bx * P + s ≤ p.1.val ∧ p.1.val < bx * P + P ∧
              by_ * P + s ≤ p.2.val ∧ p.2.val < by_ * P + P)
  let B2 := (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => bx * P ≤ p.1.val ∧ p.1.val < bx * P + r ∧
              by_ * P + s ≤ p.2.val ∧ p.2.val < by_ * P + P)
  let B3 := (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => bx * P + (s - r) ≤ p.1.val ∧ p.1.val < bx * P + s ∧
              by_ * P + s ≤ p.2.val ∧ p.2.val < by_ * P + P)
  let B4 := (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => bx * P + s ≤ p.1.val ∧ p.1.val < bx * P + P ∧
              by_ * P ≤ p.2.val ∧ p.2.val < by_ * P + r)
  let B5 := (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => bx * P + s ≤ p.1.val ∧ p.1.val < bx * P + P ∧
              by_ * P + (s - r) ≤ p.2.val ∧ p.2.val < by_ * P + s)
  have hsub : (c3_gridCornerC L s r).filter
      (fun p => p.1.val / P = bx ∧ p.2.val / P = by_) ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 := by
    intro p hp
    simp only [Finset.mem_filter, c3_gridCornerC, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, c3_gridTileA, c3_gridStripH, c3_gridStripV, not_or] at hp
    simp only [← hP_def] at hp
    rcases hp with ⟨⟨⟨hA, hH⟩, hV⟩, hbx, hby⟩
    have hx_eq : p.1.val = bx * P + p.1.val % P := by
      have := Nat.div_add_mod p.1.val P
      rw [hbx, Nat.mul_comm P bx] at this
      exact this.symm
    have hy_eq : p.2.val = by_ * P + p.2.val % P := by
      have := Nat.div_add_mod p.2.val P
      rw [hby, Nat.mul_comm P by_] at this
      exact this.symm
    have hx_mod : p.1.val % P < P := Nat.mod_lt _ hP
    have hy_mod : p.2.val % P < P := Nat.mod_lt _ hP
    simp only [Finset.mem_union, B1, B2, B3, B4, B5, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : p.1.val % P < s
    · have hy : s ≤ p.2.val % P := by omega
      by_cases hx1 : p.1.val % P < r
      · left; left; left; right; omega
      · left; left; right; omega
    · by_cases hy : p.2.val % P < s
      · by_cases hy1 : p.2.val % P < r
        · left; right; omega
        · right; omega
      · left; left; left; left; omega
  have h1 : B1.card ≤ r * r := by
    have := c4_card_fin_box_le L L (bx * P + s) (bx * P + P) (by_ * P + s) (by_ * P + P)
    have hsub1 : bx * P + P - (bx * P + s) = r := by omega
    have hsub2 : by_ * P + P - (by_ * P + s) = r := by omega
    rwa [hsub1, hsub2] at this
  have h2 : B2.card ≤ r * r := by
    have := c4_card_fin_box_le L L (bx * P) (bx * P + r) (by_ * P + s) (by_ * P + P)
    have hsub1 : bx * P + r - bx * P = r := by omega
    have hsub2 : by_ * P + P - (by_ * P + s) = r := by omega
    rwa [hsub1, hsub2] at this
  have h3 : B3.card ≤ r * r := by
    have := c4_card_fin_box_le L L (bx * P + (s - r)) (bx * P + s) (by_ * P + s) (by_ * P + P)
    have hsub1 : bx * P + s - (bx * P + (s - r)) ≤ r := by omega
    have hsub2 : by_ * P + P - (by_ * P + s) = r := by omega
    calc B3.card ≤ (bx * P + s - (bx * P + (s - r))) * (by_ * P + P - (by_ * P + s)) := this
      _ ≤ r * r := by rw [hsub2]; exact Nat.mul_le_mul_right r hsub1
  have h4 : B4.card ≤ r * r := by
    have := c4_card_fin_box_le L L (bx * P + s) (bx * P + P) (by_ * P) (by_ * P + r)
    have hsub1 : bx * P + P - (bx * P + s) = r := by omega
    have hsub2 : by_ * P + r - by_ * P = r := by omega
    rwa [hsub1, hsub2] at this
  have h5 : B5.card ≤ r * r := by
    have := c4_card_fin_box_le L L (bx * P + s) (bx * P + P) (by_ * P + (s - r)) (by_ * P + s)
    have hsub1 : bx * P + P - (bx * P + s) = r := by omega
    have hsub2 : by_ * P + s - (by_ * P + (s - r)) ≤ r := by omega
    calc B5.card ≤ (bx * P + P - (bx * P + s)) * (by_ * P + s - (by_ * P + (s - r))) := this
      _ ≤ r * r := by rw [hsub1]; exact Nat.mul_le_mul_left r hsub2
  have hunion : (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5).card ≤ B1.card + B2.card + B3.card + B4.card + B5.card := by
    have u1 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4) B5
    have u2 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
    have u3 := Finset.card_union_le (B1 ∪ B2) B3
    have u4 := Finset.card_union_le B1 B2
    omega
  have hcard := Finset.card_le_card hsub
  have hsq : r ^ 2 = r * r := by ring
  omega

lemma c4_gridCornerC_card_le (L s r : ℕ) (hP : 0 < s + r) :
    (c3_gridCornerC L s r).card ≤ 5 * r ^ 2 * (L / (s + r) + 1) ^ 2 := by
  let P := s + r
  let Q := L / P + 1
  have hsub : c3_gridCornerC L s r ⊆
      (Finset.univ : Finset (Fin Q × Fin Q)).biUnion
        (fun b => (c3_gridCornerC L s r).filter
          (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)) := by
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    have hx : p.1.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.1.isLt))
    have hy : p.2.val / P < Q := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.2.isLt))
    exact ⟨(⟨p.1.val / P, hx⟩, ⟨p.2.val / P, hy⟩), hp, rfl, rfl⟩
  calc (c3_gridCornerC L s r).card
      ≤ ((Finset.univ : Finset (Fin Q × Fin Q)).biUnion
          (fun b => (c3_gridCornerC L s r).filter
            (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ b : Fin Q × Fin Q,
          ((c3_gridCornerC L s r).filter
            (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b : Fin Q × Fin Q, 5 * r ^ 2 := by
        apply Finset.sum_le_sum
        intro b _
        exact c4_gridCornerC_cell_card_le L s r b.1.val b.2.val hP
    _ = (Finset.univ : Finset (Fin Q × Fin Q)).card * (5 * r ^ 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 5 * r ^ 2 * Q ^ 2 := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring

def c4_gridBox (L x₀ x₁ y₀ y₁ : ℕ) : Finset (Fin L × Fin L) :=
  (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => x₀ ≤ p.1.val ∧ p.1.val < x₁ ∧ y₀ ≤ p.2.val ∧ p.2.val < y₁)

lemma c4_gridBox_card_le (L x₀ x₁ y₀ y₁ : ℕ) :
    (c4_gridBox L x₀ x₁ y₀ y₁).card ≤ (x₁ - x₀) * (y₁ - y₀) :=
  c4_card_fin_box_le L L x₀ x₁ y₀ y₁

lemma c4_mul_add_le_mul_of_lt {a b P : ℕ} (h : a < b) : a * P + P ≤ b * P := by
  have h1 : a + 1 ≤ b := h
  calc a * P + P = (a + 1) * P := by ring
    _ ≤ b * P := Nat.mul_le_mul_right P h1

lemma c4_gridTileA_cell_card_le (L s r bx by_ : ℕ) :
    ((c3_gridTileA L s r).filter
      (fun p => p.1.val / (s + r) = bx ∧ p.2.val / (s + r) = by_)).card ≤ s * s := by
  set P := s + r with hP_def
  have hsub : (c3_gridTileA L s r).filter
      (fun p => p.1.val / P = bx ∧ p.2.val / P = by_) ⊆
      c4_gridBox L (bx * P) (bx * P + s) (by_ * P) (by_ * P + s) := by
    intro p hp
    simp only [Finset.mem_filter, c3_gridTileA, Finset.mem_univ, true_and, c4_gridBox] at hp ⊢
    simp only [← hP_def] at hp
    have hx_eq : bx * P + p.1.val % P = p.1.val := by
      have h := Nat.div_add_mod p.1.val P
      rw [hp.2.1, Nat.mul_comm P bx] at h
      exact h
    have hy_eq : by_ * P + p.2.val % P = p.2.val := by
      have h := Nat.div_add_mod p.2.val P
      rw [hp.2.2, Nat.mul_comm P by_] at h
      exact h
    omega
  calc ((c3_gridTileA L s r).filter
          (fun p => p.1.val / P = bx ∧ p.2.val / P = by_)).card
      ≤ (c4_gridBox L (bx * P) (bx * P + s) (by_ * P) (by_ * P + s)).card :=
        Finset.card_le_card hsub
    _ ≤ (bx * P + s - bx * P) * (by_ * P + s - by_ * P) :=
        c4_gridBox_card_le L (bx * P) (bx * P + s) (by_ * P) (by_ * P + s)
    _ = s * s := by
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

lemma c4_gridTileA_cell_eq_box (L s r bx by_ : ℕ) (hr : 1 ≤ r) :
    (c3_gridTileA L s r).filter
      (fun p => p.1.val / (s + r) = bx ∧ p.2.val / (s + r) = by_) =
    c4_gridBox L (bx * (s + r)) (bx * (s + r) + s) (by_ * (s + r)) (by_ * (s + r) + s) := by
  set P := s + r with hP_def
  have hP : 0 < P := by omega
  ext p
  simp only [Finset.mem_filter, c3_gridTileA, Finset.mem_univ, true_and, c4_gridBox]
  simp only [← hP_def]
  constructor
  · rintro ⟨⟨hx, hy⟩, hbx, hby⟩
    have hx_eq : bx * P + p.1.val % P = p.1.val := by
      have h := Nat.div_add_mod p.1.val P
      rw [hbx, Nat.mul_comm P bx] at h
      exact h
    have hy_eq : by_ * P + p.2.val % P = p.2.val := by
      have h := Nat.div_add_mod p.2.val P
      rw [hby, Nat.mul_comm P by_] at h
      exact h
    omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have hx_eq : p.1.val = P * bx + (p.1.val - bx * P) := by
      rw [Nat.mul_comm P bx]; omega
    have hy_eq : p.2.val = P * by_ + (p.2.val - by_ * P) := by
      rw [Nat.mul_comm P by_]; omega
    have hdx : p.1.val - bx * P < P := by omega
    have hdy : p.2.val - by_ * P < P := by omega
    have hdivx : p.1.val / P = bx := by
      rw [hx_eq, Nat.mul_add_div hP, Nat.div_eq_of_lt hdx, Nat.add_zero]
    have hdivy : p.2.val / P = by_ := by
      rw [hy_eq, Nat.mul_add_div hP, Nat.div_eq_of_lt hdy, Nat.add_zero]
    have hmodx : p.1.val % P = p.1.val - bx * P := by
      calc p.1.val % P = (P * bx + (p.1.val - bx * P)) % P := by rw [← hx_eq]
        _ = (p.1.val - bx * P) % P := Nat.mul_add_mod P bx (p.1.val - bx * P)
        _ = p.1.val - bx * P := Nat.mod_eq_of_lt hdx
    have hmody : p.2.val % P = p.2.val - by_ * P := by
      calc p.2.val % P = (P * by_ + (p.2.val - by_ * P)) % P := by rw [← hy_eq]
        _ = (p.2.val - by_ * P) % P := Nat.mul_add_mod P by_ (p.2.val - by_ * P)
        _ = p.2.val - by_ * P := Nat.mod_eq_of_lt hdy
    exact ⟨⟨by omega, by omega⟩, hdivx, hdivy⟩

lemma c4_gridStripH_cell_card_le (L s r bx by_ : ℕ) (hP : 0 < s + r) :
    ((c3_gridStripH L s r).filter
      (fun p => p.1.val / (s + r) = bx ∧ p.2.val / (s + r) = by_)).card ≤ (s - 2 * r) * r := by
  set P := s + r with hP_def
  have hsub : (c3_gridStripH L s r).filter
      (fun p => p.1.val / P = bx ∧ p.2.val / P = by_) ⊆
      c4_gridBox L (bx * P + r) (bx * P + (s - r)) (by_ * P + s) (by_ * P + P) := by
    intro p hp
    simp only [Finset.mem_filter, c3_gridStripH, Finset.mem_univ, true_and, c4_gridBox] at hp ⊢
    simp only [← hP_def] at hp
    have hx_eq : bx * P + p.1.val % P = p.1.val := by
      have h := Nat.div_add_mod p.1.val P
      rw [hp.2.1, Nat.mul_comm P bx] at h
      exact h
    have hy_eq : by_ * P + p.2.val % P = p.2.val := by
      have h := Nat.div_add_mod p.2.val P
      rw [hp.2.2, Nat.mul_comm P by_] at h
      exact h
    have hy_mod : p.2.val % P < P := Nat.mod_lt _ hP
    omega
  have h1 : bx * P + (s - r) - (bx * P + r) = s - 2 * r := by omega
  have h2 : by_ * P + P - (by_ * P + s) = r := by omega
  calc ((c3_gridStripH L s r).filter
          (fun p => p.1.val / P = bx ∧ p.2.val / P = by_)).card
      ≤ (c4_gridBox L (bx * P + r) (bx * P + (s - r)) (by_ * P + s) (by_ * P + P)).card :=
        Finset.card_le_card hsub
    _ ≤ (bx * P + (s - r) - (bx * P + r)) * (by_ * P + P - (by_ * P + s)) :=
        c4_gridBox_card_le L _ _ _ _
    _ = (s - 2 * r) * r := by rw [h1, h2]

lemma c4_gridStripV_cell_card_le (L s r bx by_ : ℕ) (hP : 0 < s + r) :
    ((c3_gridStripV L s r).filter
      (fun p => p.1.val / (s + r) = bx ∧ p.2.val / (s + r) = by_)).card ≤ r * (s - 2 * r) := by
  set P := s + r with hP_def
  have hsub : (c3_gridStripV L s r).filter
      (fun p => p.1.val / P = bx ∧ p.2.val / P = by_) ⊆
      c4_gridBox L (bx * P + s) (bx * P + P) (by_ * P + r) (by_ * P + (s - r)) := by
    intro p hp
    simp only [Finset.mem_filter, c3_gridStripV, Finset.mem_univ, true_and, c4_gridBox] at hp ⊢
    simp only [← hP_def] at hp
    have hx_eq : bx * P + p.1.val % P = p.1.val := by
      have h := Nat.div_add_mod p.1.val P
      rw [hp.2.1, Nat.mul_comm P bx] at h
      exact h
    have hy_eq : by_ * P + p.2.val % P = p.2.val := by
      have h := Nat.div_add_mod p.2.val P
      rw [hp.2.2, Nat.mul_comm P by_] at h
      exact h
    have hx_mod : p.1.val % P < P := Nat.mod_lt _ hP
    omega
  have h1 : bx * P + P - (bx * P + s) = r := by omega
  have h2 : by_ * P + (s - r) - (by_ * P + r) = s - 2 * r := by omega
  calc ((c3_gridStripV L s r).filter
          (fun p => p.1.val / P = bx ∧ p.2.val / P = by_)).card
      ≤ (c4_gridBox L (bx * P + s) (bx * P + P) (by_ * P + r) (by_ * P + (s - r))).card :=
        Finset.card_le_card hsub
    _ ≤ (bx * P + P - (bx * P + s)) * (by_ * P + (s - r) - (by_ * P + r)) :=
        c4_gridBox_card_le L _ _ _ _
    _ = r * (s - 2 * r) := by rw [h1, h2]

lemma c4_gridTileA_sep (L s r : ℕ) (p q : Fin L × Fin L)
    (hp : p ∈ c3_gridTileA L s r) (hq : q ∈ c3_gridTileA L s r)
    (hne : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨ p.2.val / (s + r) ≠ q.2.val / (s + r)) :
    r < p.1.val - q.1.val ∨ r < q.1.val - p.1.val ∨
    r < p.2.val - q.2.val ∨ r < q.2.val - p.2.val := by
  set P := s + r with hP_def
  simp only [c3_gridTileA, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  simp only [← hP_def] at hp hq hne
  have hpx : p.1.val / P * P + p.1.val % P = p.1.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.1.val P
  have hqx : q.1.val / P * P + q.1.val % P = q.1.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q.1.val P
  have hpy : p.2.val / P * P + p.2.val % P = p.2.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.2.val P
  have hqy : q.2.val / P * P + q.2.val % P = q.2.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q.2.val P
  rcases hne with hne | hne
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hlt
      right; left; omega
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hgt
      left; omega
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hlt
      right; right; right; omega
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hgt
      right; right; left; omega

lemma c4_gridStripH_sep (L s r : ℕ) (hP : 0 < s + r) (p q : Fin L × Fin L)
    (hp : p ∈ c3_gridStripH L s r) (hq : q ∈ c3_gridStripH L s r)
    (hne : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨ p.2.val / (s + r) ≠ q.2.val / (s + r)) :
    r < p.1.val - q.1.val ∨ r < q.1.val - p.1.val ∨
    r < p.2.val - q.2.val ∨ r < q.2.val - p.2.val := by
  set P := s + r with hP_def
  simp only [c3_gridStripH, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  simp only [← hP_def] at hp hq hne hP
  have hpx : p.1.val / P * P + p.1.val % P = p.1.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.1.val P
  have hqx : q.1.val / P * P + q.1.val % P = q.1.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q.1.val P
  have hpy : p.2.val / P * P + p.2.val % P = p.2.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.2.val P
  have hqy : q.2.val / P * P + q.2.val % P = q.2.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q.2.val P
  have hpy_lt : p.2.val % P < P := Nat.mod_lt _ hP
  have hqy_lt : q.2.val % P < P := Nat.mod_lt _ hP
  rcases hne with hne | hne
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hlt
      right; left; omega
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hgt
      left; omega
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hlt
      right; right; right; omega
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hgt
      right; right; left; omega

lemma c4_gridStripV_sep (L s r : ℕ) (hP : 0 < s + r) (p q : Fin L × Fin L)
    (hp : p ∈ c3_gridStripV L s r) (hq : q ∈ c3_gridStripV L s r)
    (hne : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨ p.2.val / (s + r) ≠ q.2.val / (s + r)) :
    r < p.1.val - q.1.val ∨ r < q.1.val - p.1.val ∨
    r < p.2.val - q.2.val ∨ r < q.2.val - p.2.val := by
  set P := s + r with hP_def
  simp only [c3_gridStripV, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  simp only [← hP_def] at hp hq hne hP
  have hpx : p.1.val / P * P + p.1.val % P = p.1.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.1.val P
  have hqx : q.1.val / P * P + q.1.val % P = q.1.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q.1.val P
  have hpy : p.2.val / P * P + p.2.val % P = p.2.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.2.val P
  have hqy : q.2.val / P * P + q.2.val % P = q.2.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q.2.val P
  have hpx_lt : p.1.val % P < P := Nat.mod_lt _ hP
  have hqx_lt : q.1.val % P < P := Nat.mod_lt _ hP
  rcases hne with hne | hne
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hlt
      right; left; omega
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hgt
      left; omega
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hlt
      right; right; right; omega
    · have hstep := c4_mul_add_le_mul_of_lt (P := P) hgt
      right; right; left; omega

lemma c4_gridStripHV_sep (L s r : ℕ) (hP : 0 < s + r) (p q : Fin L × Fin L)
    (hp : p ∈ c3_gridStripH L s r) (hq : q ∈ c3_gridStripV L s r) :
    r < p.1.val - q.1.val ∨ r < q.1.val - p.1.val ∨
    r < p.2.val - q.2.val ∨ r < q.2.val - p.2.val := by
  set P := s + r with hP_def
  simp only [c3_gridStripH, c3_gridStripV, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  simp only [← hP_def] at hp hq hP
  have hpx : p.1.val / P * P + p.1.val % P = p.1.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.1.val P
  have hqx : q.1.val / P * P + q.1.val % P = q.1.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q.1.val P
  have hqx_lt : q.1.val % P < P := Nat.mod_lt _ hP
  rcases lt_trichotomy (p.1.val / P) (q.1.val / P) with hlt | heq | hgt
  · have hstep := c4_mul_add_le_mul_of_lt (P := P) hlt
    right; left; omega
  · right; left; rw [heq] at hpx; omega
  · have hstep := c4_mul_add_le_mul_of_lt (P := P) hgt
    left; omega

lemma c4_grid_partition_cover (L s r : ℕ) :
    c3_gridTileA L s r ∪ (c3_gridStripH L s r ∪ c3_gridStripV L s r) ∪
      c3_gridCornerC L s r = Finset.univ := by
  ext p
  simp only [c3_gridCornerC, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

lemma c4_gridBox_shell_card_le (L x₀ x₁ y₀ y₁ r : ℕ)
    (hx : x₀ + 2 * r ≤ x₁) (hy : y₀ + 2 * r ≤ y₁) :
    (c4_gridBox L x₀ x₁ y₀ y₁ \ c4_gridBox L (x₀ + r) (x₁ - r) (y₀ + r) (y₁ - r)).card ≤
      2 * r * (x₁ - x₀) + 2 * r * (y₁ - y₀) := by
  let S1 := c4_gridBox L x₀ (x₀ + r) y₀ y₁
  let S2 := c4_gridBox L (x₁ - r) x₁ y₀ y₁
  let S3 := c4_gridBox L x₀ x₁ y₀ (y₀ + r)
  let S4 := c4_gridBox L x₀ x₁ (y₁ - r) y₁
  have hsub : c4_gridBox L x₀ x₁ y₀ y₁ \ c4_gridBox L (x₀ + r) (x₁ - r) (y₀ + r) (y₁ - r) ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro p hp
    simp only [Finset.mem_sdiff, c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, S1, S2, S3, S4, c4_gridBox, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases h1 : p.1.val < x₀ + r
    · left; left; left; omega
    · by_cases h2 : x₁ - r ≤ p.1.val
      · left; left; right; omega
      · by_cases h3 : p.2.val < y₀ + r
        · left; right; omega
        · right; omega
  have h1 : S1.card ≤ r * (y₁ - y₀) := by
    have h := c4_gridBox_card_le L x₀ (x₀ + r) y₀ y₁
    have hs : x₀ + r - x₀ = r := by omega
    rwa [hs] at h
  have h2 : S2.card ≤ r * (y₁ - y₀) := by
    have h := c4_gridBox_card_le L (x₁ - r) x₁ y₀ y₁
    have hs : x₁ - (x₁ - r) = r := by omega
    rwa [hs] at h
  have h3 : S3.card ≤ (x₁ - x₀) * r := by
    have h := c4_gridBox_card_le L x₀ x₁ y₀ (y₀ + r)
    have hs : y₀ + r - y₀ = r := by omega
    rwa [hs] at h
  have h4 : S4.card ≤ (x₁ - x₀) * r := by
    have h := c4_gridBox_card_le L x₀ x₁ (y₁ - r) y₁
    have hs : y₁ - (y₁ - r) = r := by omega
    rwa [hs] at h
  have hu : (S1 ∪ S2 ∪ S3 ∪ S4).card ≤ S1.card + S2.card + S3.card + S4.card := by
    have u1 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
    have u2 := Finset.card_union_le (S1 ∪ S2) S3
    have u3 := Finset.card_union_le S1 S2
    omega
  have hc := Finset.card_le_card hsub
  have hring : r * (y₁ - y₀) + r * (y₁ - y₀) + (x₁ - x₀) * r + (x₁ - x₀) * r =
      2 * r * (x₁ - x₀) + 2 * r * (y₁ - y₀) := by ring
  omega

lemma c4_gridBox_inner_shield (L x₀ x₁ y₀ y₁ r : ℕ) (p q : Fin L × Fin L)
    (hp : p ∈ c4_gridBox L (x₀ + r) (x₁ - r) (y₀ + r) (y₁ - r))
    (hq : q ∉ c4_gridBox L x₀ x₁ y₀ y₁) :
    r < p.1.val - q.1.val ∨ r < q.1.val - p.1.val ∨
    r < p.2.val - q.2.val ∨ r < q.2.val - p.2.val := by
  simp only [c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  omega

lemma c4_shrinking_box_correctable_raw {mx mz : Type*}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (L r s d : ℕ) (hr : 1 ≤ r) (hsd : 4 * r * s < d)
    (C : CSSCode (Fin L × Fin L) mx mz)
    (hsmallZ : ∀ S : Finset (Fin L × Fin L), S.card < d →
      ∀ v, v ∈ binKer C.HZ → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HX)
    (hsmallX : ∀ S : Finset (Fin L × Fin L), S.card < d →
      ∀ v, v ∈ binKer C.HX → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HZ)
    (hlocX : ∀ (i : mx) (p q : Fin L × Fin L), C.HX i p ≠ 0 → C.HX i q ≠ 0 →
      p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
      p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r)
    (hlocZ : ∀ (i : mz) (p q : Fin L × Fin L), C.HZ i p ≠ 0 → C.HZ i q ≠ 0 →
      p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
      p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r) :
    ∀ m x₀ x₁ y₀ y₁ : ℕ, (x₁ - x₀) + (y₁ - y₀) ≤ m → x₁ - x₀ ≤ s → y₁ - y₀ ≤ s →
      (∀ v, v ∈ binKer C.HZ →
        (∀ j, j ∉ c4_gridBox L x₀ x₁ y₀ y₁ → v j = 0) → v ∈ binRowSpace C.HX) ∧
      (∀ v, v ∈ binKer C.HX →
        (∀ j, j ∉ c4_gridBox L x₀ x₁ y₀ y₁ → v j = 0) → v ∈ binRowSpace C.HZ) := by
  intro m
  induction m with
  | zero =>
    intro x₀ x₁ y₀ y₁ hm _ _
    have hcard : (c4_gridBox L x₀ x₁ y₀ y₁).card < d := by
      have h := c4_gridBox_card_le L x₀ x₁ y₀ y₁
      have hz : (x₁ - x₀) * (y₁ - y₀) = 0 := by
        have hx0 : x₁ - x₀ = 0 := by omega
        rw [hx0, zero_mul]
      omega
    exact ⟨hsmallZ _ hcard, hsmallX _ hcard⟩
  | succ m ih =>
    intro x₀ x₁ y₀ y₁ hm hxs hys
    by_cases hthin : x₁ - x₀ < 2 * r ∨ y₁ - y₀ < 2 * r
    · have hcard : (c4_gridBox L x₀ x₁ y₀ y₁).card < d := by
        have h := c4_gridBox_card_le L x₀ x₁ y₀ y₁
        rcases hthin with htx | hty
        · have h1 : (x₁ - x₀) * (y₁ - y₀) ≤ (2 * r) * s :=
            Nat.mul_le_mul (Nat.le_of_lt htx) hys
          have h2 : (2 * r) * s ≤ 4 * r * s := by nlinarith
          omega
        · have h1 : (x₁ - x₀) * (y₁ - y₀) ≤ s * (2 * r) :=
            Nat.mul_le_mul hxs (Nat.le_of_lt hty)
          have h2 : s * (2 * r) ≤ 4 * r * s := by nlinarith
          omega
      exact ⟨hsmallZ _ hcard, hsmallX _ hcard⟩
    · have hx2 : x₀ + 2 * r ≤ x₁ := by omega
      have hy2 : y₀ + 2 * r ≤ y₁ := by omega
      let Q := c4_gridBox L x₀ x₁ y₀ y₁
      let A := c4_gridBox L (x₀ + r) (x₁ - r) (y₀ + r) (y₁ - r)
      let B := Q \ A
      have hAQ : A ⊆ Q := by
        intro p hp
        simp only [A, Q, c4_gridBox, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      have hAB : A ∪ B = Q := Finset.union_sdiff_of_subset hAQ
      have hih := ih (x₀ + r) (x₁ - r) (y₀ + r) (y₁ - r) (by omega) (by omega) (by omega)
      have hBcard : B.card < d := by
        have h1 : B.card ≤ 2 * r * (x₁ - x₀) + 2 * r * (y₁ - y₀) :=
          c4_gridBox_shell_card_le L x₀ x₁ y₀ y₁ r hx2 hy2
        have h2 : 2 * r * (x₁ - x₀) ≤ 2 * r * s := Nat.mul_le_mul_left (2 * r) hxs
        have h3 : 2 * r * (y₁ - y₀) ≤ 2 * r * s := Nat.mul_le_mul_left (2 * r) hys
        have h4 : 2 * r * s + 2 * r * s = 4 * r * s := by ring
        omega
      have hBZ := hsmallZ B hBcard
      have hBX := hsmallX B hBcard
      have hshieldX : ∀ i : mx, (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, j ∉ A ∪ B → C.HX i j = 0 := by
        intro i ⟨p, hpA, hpi⟩ q hq
        rw [hAB] at hq
        by_contra hqi
        have hloc := hlocX i p q hpi hqi
        have hsep := c4_gridBox_inner_shield L x₀ x₁ y₀ y₁ r p q hpA hq
        omega
      have hshieldZ : ∀ i : mz, (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, j ∉ A ∪ B → C.HZ i j = 0 := by
        intro i ⟨p, hpA, hpi⟩ q hq
        rw [hAB] at hq
        by_contra hqi
        have hloc := hlocZ i p q hpi hqi
        have hsep := c4_gridBox_inner_shield L x₀ x₁ y₀ y₁ r p q hpA hq
        omega
      have hQZ := c2_expansion_shielding_Z_raw C A B hih.2 hBZ hshieldX
      have hQX := c2_expansion_shielding_X_raw C A B hih.1 hBX hshieldZ
      rw [hAB] at hQZ hQX
      exact ⟨hQZ, hQX⟩

lemma c4_bpt_nonplanar_raw {mx mz : Type*}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (L r d E : ℕ) (hr : 1 ≤ r)
    (C : CSSCode (Fin L × Fin L) mx mz)
    (S_cross : Finset (Fin L × Fin L)) (hScross : S_cross.card ≤ 2 * E)
    (hsmallZ : ∀ S : Finset (Fin L × Fin L), S.card < d →
      ∀ v, v ∈ binKer C.HZ → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HX)
    (hsmallX : ∀ S : Finset (Fin L × Fin L), S.card < d →
      ∀ v, v ∈ binKer C.HX → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HZ)
    (hlocX : ∀ (i : mx) (p q : Fin L × Fin L),
      p ∉ S_cross → q ∉ S_cross → C.HX i p ≠ 0 → C.HX i q ≠ 0 →
      p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
      p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r)
    (hlocZ : ∀ (i : mz) (p q : Fin L × Fin L),
      p ∉ S_cross → q ∉ S_cross → C.HZ i p ≠ 0 → C.HZ i q ≠ 0 →
      p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
      p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r) :
    (Module.finrank (ZMod 2) (binKer C.HZ) - Module.finrank (ZMod 2) (binRowSpace C.HX)) * d ≤
      20 * r ^ 2 * (L * L) + 2 * d * E := by
  set k := Module.finrank (ZMod 2) (binKer C.HZ) -
    Module.finrank (ZMod 2) (binRowSpace C.HX) with hk_def
  have hk_le : k ≤ L * L := by
    have h1 : Module.finrank (ZMod 2) (binKer C.HZ) ≤
        Module.finrank (ZMod 2) (Fin L × Fin L → ZMod 2) := Submodule.finrank_le _
    rw [Module.finrank_pi (ZMod 2), Fintype.card_prod, Fintype.card_fin] at h1
    omega
  by_cases hLd : L * L < d
  · have huniv : (Finset.univ : Finset (Fin L × Fin L)).card < d := by
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hLd
    have hle : Module.finrank (ZMod 2) (binKer C.HZ) ≤
        Module.finrank (ZMod 2) (binRowSpace C.HX) :=
      Submodule.finrank_mono (fun v hv =>
        hsmallZ Finset.univ huniv v hv (fun j hj => absurd (Finset.mem_univ j) hj))
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul]
    exact Nat.zero_le _
  · by_cases hd1 : d ≤ 1
    · have hr2 : 1 ≤ r ^ 2 := by nlinarith
      nlinarith
    · by_cases hLr : L < r
      · have hd_le : d ≤ r ^ 2 := by nlinarith
        nlinarith
      · set s := Nat.sqrt (d - 1) with hs_def
        have hsq_le : s * s ≤ d - 1 := Nat.sqrt_le (d - 1)
        have hsq_lt : d - 1 < (s + 1) * (s + 1) := by
          simpa only [← hs_def, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (d - 1)
        have hs1 : 1 ≤ s := by
          have hd2 : 1 ≤ d - 1 := by omega
          nlinarith
        have hsd : s * s < d := by omega
        have hsL : s < L := by nlinarith
        set P := s + r with hP_def
        have hP : 0 < P := Nat.add_pos_right s hr
        have hPL : P ≤ 2 * L := by omega
        set Q := L / P + 1 with hQ_def
        have hQP : Q * P ≤ 2 * L := c2_div_add_one_mul_le L P hPL
        have hdP : d ≤ P ^ 2 := by
          have h1 : d ≤ (s + 1) * (s + 1) := by omega
          nlinarith
        let A := c3_gridTileA L s r \ S_cross
        let B := (c3_gridStripH L s r ∪ c3_gridStripV L s r) \ S_cross
        let C_sep := c3_gridCornerC L s r ∪ S_cross
        have hcov : A ∪ B ∪ C_sep = Finset.univ := by
          have hpart := c4_grid_partition_cover L s r
          ext p
          have hp := Finset.mem_univ p
          rw [← hpart] at hp
          simp only [A, B, C_sep, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
            iff_true] at hp ⊢
          tauto
        let partsA : Fin Q × Fin Q → Finset (Fin L × Fin L) := fun b =>
          A.filter (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)
        have hbiA : Finset.univ.biUnion partsA = A := by
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partsA, Finset.mem_filter]
          constructor
          · rintro ⟨_, hp, _, _⟩; exact hp
          · intro hp
            have hx : p.1.val / P < Q :=
              Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.1.isLt))
            have hy : p.2.val / P < Q :=
              Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.2.isLt))
            exact ⟨(⟨p.1.val / P, hx⟩, ⟨p.2.val / P, hy⟩), hp, rfl, rfl⟩
        have hAX : ∀ v : Fin L × Fin L → ZMod 2, v ∈ binKer C.HX →
            (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ := by
          rw [← hbiA]
          apply c2_disjoint_union_X_raw C partsA
          · intro b₁ b₂ hne
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [partsA, Finset.mem_filter] at hp1 hp2
            apply hne
            exact Prod.ext (Fin.ext (hp1.2.1.symm.trans hp2.2.1))
              (Fin.ext (hp1.2.2.symm.trans hp2.2.2))
          · intro i b₁ b₂ hne ⟨p, hp1, hpi⟩ q hq2
            simp only [partsA, A, Finset.mem_filter, Finset.mem_sdiff] at hp1 hq2
            by_contra hqi
            have hloc := hlocX i p q hp1.1.2 hq2.1.2 hpi hqi
            have hne' : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨
                p.2.val / (s + r) ≠ q.2.val / (s + r) := by
              by_contra h
              push Not at h
              apply hne
              exact Prod.ext (Fin.ext (hp1.2.1.symm.trans (h.1.trans hq2.2.1)))
                (Fin.ext (hp1.2.2.symm.trans (h.2.trans hq2.2.2)))
            have hsep := c4_gridTileA_sep L s r p q hp1.1.1 hq2.1.1 hne'
            omega
          · intro b
            apply hsmallX
            have hsub : partsA b ⊆ (c3_gridTileA L s r).filter
                (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val) := by
              intro p hp
              simp only [partsA, A, Finset.mem_filter, Finset.mem_sdiff] at hp ⊢
              exact ⟨hp.1.1, hp.2⟩
            calc (partsA b).card
                ≤ ((c3_gridTileA L s r).filter
                    (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)).card :=
                  Finset.card_le_card hsub
              _ ≤ s * s := c4_gridTileA_cell_card_le L s r b.1.val b.2.val
              _ < d := hsd
        let partsB : Bool × Fin Q × Fin Q → Finset (Fin L × Fin L) := fun b =>
          if b.1 then
            (c3_gridStripV L s r \ S_cross).filter
              (fun p => p.1.val / P = b.2.1.val ∧ p.2.val / P = b.2.2.val)
          else
            (c3_gridStripH L s r \ S_cross).filter
              (fun p => p.1.val / P = b.2.1.val ∧ p.2.val / P = b.2.2.val)
        have hbiB : Finset.univ.biUnion partsB = B := by
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partsB, B,
            Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨⟨f, bx, by_⟩, hp⟩
            cases f <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
              Finset.mem_sdiff] at hp
            · exact ⟨Or.inl hp.1.1, hp.1.2⟩
            · exact ⟨Or.inr hp.1.1, hp.1.2⟩
          · rintro ⟨hpHV, hpS⟩
            have hx : p.1.val / P < Q :=
              Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.1.isLt))
            have hy : p.2.val / P < Q :=
              Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.2.isLt))
            rcases hpHV with hpH | hpV
            · refine ⟨(false, ⟨p.1.val / P, hx⟩, ⟨p.2.val / P, hy⟩), ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨⟨hpH, hpS⟩, trivial, trivial⟩
            · refine ⟨(true, ⟨p.1.val / P, hx⟩, ⟨p.2.val / P, hy⟩), ?_⟩
              simp only [↓reduceIte, Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨⟨hpV, hpS⟩, trivial, trivial⟩
        have hBZ : ∀ v : Fin L × Fin L → ZMod 2, v ∈ binKer C.HZ →
            (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HX := by
          rw [← hbiB]
          apply c2_disjoint_union_Z_raw C partsB
          · rintro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ hne
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            cases f₁ <;> cases f₂ <;>
              simp only [partsB, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
                Finset.mem_sdiff] at hp1 hp2
            · apply hne
              exact Prod.ext rfl (Prod.ext (Fin.ext (hp1.2.1.symm.trans hp2.2.1))
                (Fin.ext (hp1.2.2.symm.trans hp2.2.2)))
            · have hH := hp1.1.1
              have hV := hp2.1.1
              simp only [c3_gridStripH, c3_gridStripV, Finset.mem_filter, Finset.mem_univ,
                true_and] at hH hV
              omega
            · have hV := hp1.1.1
              have hH := hp2.1.1
              simp only [c3_gridStripH, c3_gridStripV, Finset.mem_filter, Finset.mem_univ,
                true_and] at hH hV
              omega
            · apply hne
              exact Prod.ext rfl (Prod.ext (Fin.ext (hp1.2.1.symm.trans hp2.2.1))
                (Fin.ext (hp1.2.2.symm.trans hp2.2.2)))
          · rintro i ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ hne ⟨p, hp1, hpi⟩ q hq2
            cases f₁ <;> cases f₂ <;>
              simp only [partsB, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
                Finset.mem_sdiff] at hp1 hq2
            · by_contra hqi
              have hloc := hlocZ i p q hp1.1.2 hq2.1.2 hpi hqi
              have hne' : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨
                  p.2.val / (s + r) ≠ q.2.val / (s + r) := by
                by_contra h
                push Not at h
                apply hne
                exact Prod.ext rfl (Prod.ext (Fin.ext (hp1.2.1.symm.trans (h.1.trans hq2.2.1)))
                  (Fin.ext (hp1.2.2.symm.trans (h.2.trans hq2.2.2))))
              have hsep := c4_gridStripH_sep L s r hP p q hp1.1.1 hq2.1.1 hne'
              omega
            · by_contra hqi
              have hloc := hlocZ i p q hp1.1.2 hq2.1.2 hpi hqi
              have hsep := c4_gridStripHV_sep L s r hP p q hp1.1.1 hq2.1.1
              omega
            · by_contra hqi
              have hloc := hlocZ i q p hq2.1.2 hp1.1.2 hqi hpi
              have hsep := c4_gridStripHV_sep L s r hP q p hq2.1.1 hp1.1.1
              omega
            · by_contra hqi
              have hloc := hlocZ i p q hp1.1.2 hq2.1.2 hpi hqi
              have hne' : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨
                  p.2.val / (s + r) ≠ q.2.val / (s + r) := by
                by_contra h
                push Not at h
                apply hne
                exact Prod.ext rfl (Prod.ext (Fin.ext (hp1.2.1.symm.trans (h.1.trans hq2.2.1)))
                  (Fin.ext (hp1.2.2.symm.trans (h.2.trans hq2.2.2))))
              have hsep := c4_gridStripV_sep L s r hP p q hp1.1.1 hq2.1.1 hne'
              omega
          · rintro ⟨f, b⟩
            apply hsmallZ
            have hsr : (s - 2 * r) * r ≤ s * s := by
              by_cases h : s ≤ 2 * r
              · have hz : s - 2 * r = 0 := by omega
                rw [hz, zero_mul]; exact Nat.zero_le _
              · exact Nat.mul_le_mul (by omega) (by omega)
            cases f <;> simp only [partsB, Bool.false_eq_true, ↓reduceIte]
            · have hsub : (c3_gridStripH L s r \ S_cross).filter
                  (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val) ⊆
                  (c3_gridStripH L s r).filter
                  (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val) := by
                intro p hp
                simp only [Finset.mem_filter, Finset.mem_sdiff] at hp ⊢
                exact ⟨hp.1.1, hp.2⟩
              calc ((c3_gridStripH L s r \ S_cross).filter
                      (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)).card
                  ≤ ((c3_gridStripH L s r).filter
                      (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)).card :=
                    Finset.card_le_card hsub
                _ ≤ (s - 2 * r) * r := c4_gridStripH_cell_card_le L s r b.1.val b.2.val hP
                _ ≤ s * s := hsr
                _ < d := hsd
            · have hsub : (c3_gridStripV L s r \ S_cross).filter
                  (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val) ⊆
                  (c3_gridStripV L s r).filter
                  (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val) := by
                intro p hp
                simp only [Finset.mem_filter, Finset.mem_sdiff] at hp ⊢
                exact ⟨hp.1.1, hp.2⟩
              calc ((c3_gridStripV L s r \ S_cross).filter
                      (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)).card
                  ≤ ((c3_gridStripV L s r).filter
                      (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)).card :=
                    Finset.card_le_card hsub
                _ ≤ r * (s - 2 * r) := c4_gridStripV_cell_card_le L s r b.1.val b.2.val hP
                _ = (s - 2 * r) * r := Nat.mul_comm _ _
                _ ≤ s * s := hsr
                _ < d := hsd
        have hk_bpt : k ≤ C_sep.card := c2_bpt_partition_bound_raw C A B C_sep hcov hAX hBZ
        have hk_bound : k ≤ 5 * r ^ 2 * Q ^ 2 + 2 * E := by
          have hu : C_sep.card ≤ (c3_gridCornerC L s r).card + S_cross.card :=
            Finset.card_union_le (c3_gridCornerC L s r) S_cross
          have hc : (c3_gridCornerC L s r).card ≤ 5 * r ^ 2 * Q ^ 2 := by
            simpa only [← hP_def, ← hQ_def] using c4_gridCornerC_card_le L s r hP
          omega
        exact c2_bpt_nonplanar_mul_le k d r Q P L E hk_bound hQP hdP

lemma c4_bpt_planar_raw {mx mz : Type*}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (L r d : ℕ) (hr : 1 ≤ r)
    (C : CSSCode (Fin L × Fin L) mx mz)
    (hsmallZ : ∀ S : Finset (Fin L × Fin L), S.card < d →
      ∀ v, v ∈ binKer C.HZ → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HX)
    (hsmallX : ∀ S : Finset (Fin L × Fin L), S.card < d →
      ∀ v, v ∈ binKer C.HX → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HZ)
    (hlocX : ∀ (i : mx) (p q : Fin L × Fin L), C.HX i p ≠ 0 → C.HX i q ≠ 0 →
      p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
      p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r)
    (hlocZ : ∀ (i : mz) (p q : Fin L × Fin L), C.HZ i p ≠ 0 → C.HZ i q ≠ 0 →
      p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
      p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r) :
    (Module.finrank (ZMod 2) (binKer C.HZ) - Module.finrank (ZMod 2) (binRowSpace C.HX)) * d ^ 2 ≤
      320 * r ^ 4 * (L * L) := by
  set k := Module.finrank (ZMod 2) (binKer C.HZ) -
    Module.finrank (ZMod 2) (binRowSpace C.HX) with hk_def
  have hk_le : k ≤ L * L := by
    have h1 : Module.finrank (ZMod 2) (binKer C.HZ) ≤
        Module.finrank (ZMod 2) (Fin L × Fin L → ZMod 2) := Submodule.finrank_le _
    rw [Module.finrank_pi (ZMod 2), Fintype.card_prod, Fintype.card_fin] at h1
    omega
  by_cases hLd : L * L < d
  · have huniv : (Finset.univ : Finset (Fin L × Fin L)).card < d := by
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hLd
    have hle : Module.finrank (ZMod 2) (binKer C.HZ) ≤
        Module.finrank (ZMod 2) (binRowSpace C.HX) :=
      Submodule.finrank_mono (fun v hv =>
        hsmallZ Finset.univ huniv v hv (fun j hj => absurd (Finset.mem_univ j) hj))
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul]
    exact Nat.zero_le _
  · by_cases hd4r : d ≤ 4 * r
    · have hd2 : d ^ 2 ≤ 320 * r ^ 4 := by
        have h1 : d ^ 2 ≤ 16 * r ^ 2 := by nlinarith
        have h2 : 1 ≤ r ^ 2 := by nlinarith
        nlinarith
      calc k * d ^ 2 ≤ (L * L) * (320 * r ^ 4) := Nat.mul_le_mul hk_le hd2
        _ = 320 * r ^ 4 * (L * L) := Nat.mul_comm _ _
    · by_cases hLr : L < r
      · have hd_le : d ≤ r ^ 2 := by nlinarith
        have hd2 : d ^ 2 ≤ 320 * r ^ 4 := by nlinarith
        calc k * d ^ 2 ≤ (L * L) * (320 * r ^ 4) := Nat.mul_le_mul hk_le hd2
          _ = 320 * r ^ 4 * (L * L) := Nat.mul_comm _ _
      · set s := (d - 1) / (4 * r) with hs_def
        have h4r_pos : 0 < 4 * r := by omega
        have h4rs_lt : 4 * r * s < d := by
          have h : 4 * r * s ≤ d - 1 := by
            rw [hs_def]
            exact Nat.mul_div_le (d - 1) (4 * r)
          omega
        by_cases hLs : L ≤ s
        · have huniv_box : (Finset.univ : Finset (Fin L × Fin L)) = c4_gridBox L 0 L 0 L := by
            ext p
            simp only [Finset.mem_univ, c4_gridBox, Finset.mem_filter, true_and, true_iff]
            exact ⟨Nat.zero_le _, p.1.isLt, Nat.zero_le _, p.2.isLt⟩
          have hcorr := (c4_shrinking_box_correctable_raw L r s d hr h4rs_lt C
            hsmallZ hsmallX hlocX hlocZ (L + L) 0 L 0 L (by omega) (by omega) (by omega)).1
          rw [← huniv_box] at hcorr
          have hle : Module.finrank (ZMod 2) (binKer C.HZ) ≤
              Module.finrank (ZMod 2) (binRowSpace C.HX) :=
            Submodule.finrank_mono (fun v hv =>
              hcorr v hv (fun j hj => absurd (Finset.mem_univ j) hj))
          have hk0 : k = 0 := by omega
          rw [hk0, zero_mul]
          exact Nat.zero_le _
        · set P := s + r with hP_def
          have hP : 0 < P := Nat.add_pos_right s hr
          have hPL : P ≤ 2 * L := by omega
          set Q := L / P + 1 with hQ_def
          have hQP : Q * P ≤ 2 * L := c2_div_add_one_mul_le L P hPL
          have hdP : d ≤ 4 * r * P := by
            have hdiv : 4 * r * s + (d - 1) % (4 * r) = d - 1 := by
              rw [hs_def]
              exact Nat.div_add_mod (d - 1) (4 * r)
            have hmod := Nat.mod_lt (d - 1) h4r_pos
            have h1 : d ≤ 4 * r * (s + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            have h2 : 4 * r * (s + 1) ≤ 4 * r * P := Nat.mul_le_mul_left (4 * r) (by omega)
            omega
          let A := c3_gridTileA L s r
          let B := c3_gridStripH L s r ∪ c3_gridStripV L s r
          let C_sep := c3_gridCornerC L s r
          have hcov : A ∪ B ∪ C_sep = Finset.univ := c4_grid_partition_cover L s r
          let partsA : Fin Q × Fin Q → Finset (Fin L × Fin L) := fun b =>
            A.filter (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)
          have hbiA : Finset.univ.biUnion partsA = A := by
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partsA, Finset.mem_filter]
            constructor
            · rintro ⟨_, hp, _, _⟩; exact hp
            · intro hp
              have hx : p.1.val / P < Q :=
                Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.1.isLt))
              have hy : p.2.val / P < Q :=
                Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.2.isLt))
              exact ⟨(⟨p.1.val / P, hx⟩, ⟨p.2.val / P, hy⟩), hp, rfl, rfl⟩
          have hAX : ∀ v : Fin L × Fin L → ZMod 2, v ∈ binKer C.HX →
              (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ := by
            rw [← hbiA]
            apply c2_disjoint_union_X_raw C partsA
            · intro b₁ b₂ hne
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              simp only [partsA, Finset.mem_filter] at hp1 hp2
              apply hne
              exact Prod.ext (Fin.ext (hp1.2.1.symm.trans hp2.2.1))
                (Fin.ext (hp1.2.2.symm.trans hp2.2.2))
            · intro i b₁ b₂ hne ⟨p, hp1, hpi⟩ q hq2
              simp only [partsA, A, Finset.mem_filter] at hp1 hq2
              by_contra hqi
              have hloc := hlocX i p q hpi hqi
              have hne' : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨
                  p.2.val / (s + r) ≠ q.2.val / (s + r) := by
                by_contra h
                push Not at h
                apply hne
                exact Prod.ext (Fin.ext (hp1.2.1.symm.trans (h.1.trans hq2.2.1)))
                  (Fin.ext (hp1.2.2.symm.trans (h.2.trans hq2.2.2)))
              have hsep := c4_gridTileA_sep L s r p q hp1.1 hq2.1 hne'
              omega
            · intro b
              have heq := c4_gridTileA_cell_eq_box L s r b.1.val b.2.val hr
              have hcorr := (c4_shrinking_box_correctable_raw L r s d hr h4rs_lt C
                hsmallZ hsmallX hlocX hlocZ (s + s)
                (b.1.val * P) (b.1.val * P + s) (b.2.val * P) (b.2.val * P + s)
                (by simp only [Nat.add_sub_cancel_left]; exact le_rfl)
                (by rw [Nat.add_sub_cancel_left])
                (by rw [Nat.add_sub_cancel_left])).2
              simpa only [partsA, A, hP_def, heq] using hcorr
          let partsB : Bool × Fin Q × Fin Q → Finset (Fin L × Fin L) := fun b =>
            if b.1 then
              (c3_gridStripV L s r).filter
                (fun p => p.1.val / P = b.2.1.val ∧ p.2.val / P = b.2.2.val)
            else
              (c3_gridStripH L s r).filter
                (fun p => p.1.val / P = b.2.1.val ∧ p.2.val / P = b.2.2.val)
          have hbiB : Finset.univ.biUnion partsB = B := by
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partsB, B, Finset.mem_union]
            constructor
            · rintro ⟨⟨f, bx, by_⟩, hp⟩
              cases f <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at hp
              · exact Or.inl hp.1
              · exact Or.inr hp.1
            · intro hpHV
              have hx : p.1.val / P < Q :=
                Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.1.isLt))
              have hy : p.2.val / P < Q :=
                Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt p.2.isLt))
              rcases hpHV with hpH | hpV
              · refine ⟨(false, ⟨p.1.val / P, hx⟩, ⟨p.2.val / P, hy⟩), ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]
                exact ⟨hpH, trivial, trivial⟩
              · refine ⟨(true, ⟨p.1.val / P, hx⟩, ⟨p.2.val / P, hy⟩), ?_⟩
                simp only [↓reduceIte, Finset.mem_filter]
                exact ⟨hpV, trivial, trivial⟩
          have hBZ : ∀ v : Fin L × Fin L → ZMod 2, v ∈ binKer C.HZ →
              (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HX := by
            rw [← hbiB]
            apply c2_disjoint_union_Z_raw C partsB
            · rintro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ hne
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              cases f₁ <;> cases f₂ <;>
                simp only [partsB, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at hp1 hp2
              · apply hne
                exact Prod.ext rfl (Prod.ext (Fin.ext (hp1.2.1.symm.trans hp2.2.1))
                  (Fin.ext (hp1.2.2.symm.trans hp2.2.2)))
              · have hH := hp1.1
                have hV := hp2.1
                simp only [c3_gridStripH, c3_gridStripV, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hH hV
                omega
              · have hV := hp1.1
                have hH := hp2.1
                simp only [c3_gridStripH, c3_gridStripV, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hH hV
                omega
              · apply hne
                exact Prod.ext rfl (Prod.ext (Fin.ext (hp1.2.1.symm.trans hp2.2.1))
                  (Fin.ext (hp1.2.2.symm.trans hp2.2.2)))
            · rintro i ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ hne ⟨p, hp1, hpi⟩ q hq2
              cases f₁ <;> cases f₂ <;>
                simp only [partsB, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at hp1 hq2
              · by_contra hqi
                have hloc := hlocZ i p q hpi hqi
                have hne' : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨
                    p.2.val / (s + r) ≠ q.2.val / (s + r) := by
                  by_contra h
                  push Not at h
                  apply hne
                  exact Prod.ext rfl (Prod.ext (Fin.ext (hp1.2.1.symm.trans (h.1.trans hq2.2.1)))
                    (Fin.ext (hp1.2.2.symm.trans (h.2.trans hq2.2.2))))
                have hsep := c4_gridStripH_sep L s r hP p q hp1.1 hq2.1 hne'
                omega
              · by_contra hqi
                have hloc := hlocZ i p q hpi hqi
                have hsep := c4_gridStripHV_sep L s r hP p q hp1.1 hq2.1
                omega
              · by_contra hqi
                have hloc := hlocZ i q p hqi hpi
                have hsep := c4_gridStripHV_sep L s r hP q p hq2.1 hp1.1
                omega
              · by_contra hqi
                have hloc := hlocZ i p q hpi hqi
                have hne' : p.1.val / (s + r) ≠ q.1.val / (s + r) ∨
                    p.2.val / (s + r) ≠ q.2.val / (s + r) := by
                  by_contra h
                  push Not at h
                  apply hne
                  exact Prod.ext rfl (Prod.ext (Fin.ext (hp1.2.1.symm.trans (h.1.trans hq2.2.1)))
                    (Fin.ext (hp1.2.2.symm.trans (h.2.trans hq2.2.2))))
                have hsep := c4_gridStripV_sep L s r hP p q hp1.1 hq2.1 hne'
                omega
            · rintro ⟨f, b⟩
              apply hsmallZ
              have hsr : (s - 2 * r) * r ≤ 4 * r * s := by
                calc (s - 2 * r) * r ≤ s * r := Nat.mul_le_mul_right r (Nat.sub_le s (2 * r))
                  _ = r * s := Nat.mul_comm _ _
                  _ ≤ 4 * r * s := by nlinarith
              cases f <;> simp only [partsB, Bool.false_eq_true, ↓reduceIte]
              · calc ((c3_gridStripH L s r).filter
                        (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)).card
                    ≤ (s - 2 * r) * r := c4_gridStripH_cell_card_le L s r b.1.val b.2.val hP
                  _ ≤ 4 * r * s := hsr
                  _ < d := h4rs_lt
              · calc ((c3_gridStripV L s r).filter
                        (fun p => p.1.val / P = b.1.val ∧ p.2.val / P = b.2.val)).card
                    ≤ r * (s - 2 * r) := c4_gridStripV_cell_card_le L s r b.1.val b.2.val hP
                  _ = (s - 2 * r) * r := Nat.mul_comm _ _
                  _ ≤ 4 * r * s := hsr
                  _ < d := h4rs_lt
          have hk_bpt : k ≤ C_sep.card := c2_bpt_partition_bound_raw C A B C_sep hcov hAX hBZ
          have hk_bound : k ≤ 5 * r ^ 2 * Q ^ 2 :=
            le_trans hk_bpt (c4_gridCornerC_card_le L s r hP)
          exact c2_bpt_planar_mul_sq_le k d r Q P L hk_bound hQP hdP

lemma c5_hgp_orth_check {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0 :=
  qte8_hgp_orth H₁ H₂

lemma c5_zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h2 : b + b = 0 := CharTwo.add_self_eq_zero b
  calc a = a + (b + b) := by rw [h2, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [h, zero_add]

lemma c5_exists_leftInverse_on_supp {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (H : Matrix m n (ZMod 2)) (S : Finset n)
    (hinj : ∀ w : n → ZMod 2, (∀ j, j ∉ S → w j = 0) → H.mulVec w = 0 → w = 0) :
    ∃ L : (m → ZMod 2) →ₗ[ZMod 2] (n → ZMod 2),
      ∀ w : n → ZMod 2, (∀ j, j ∉ S → w j = 0) → L (H.mulVec w) = w := by
  have hmem : ∀ w : n → ZMod 2, w ∈ supportedSubspace S ↔ ∀ j, j ∉ S → w j = 0 := by
    intro w
    change (w ∈ (supportedSubspace S).carrier) ↔ _
    dsimp only [supportedSubspace]
    first
    | exact Iff.rfl
    | (simp only [Set.mem_setOf_eq, Finset.mem_compl]; exact Iff.rfl)
    | (simp only [Set.mem_setOf_eq, binSupport, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
       constructor
       · intro h j hj
         by_contra hne
         exact hj (@h j hne)
       · intro h j hj
         by_contra hnot
         exact hj (h j hnot))
  obtain ⟨L, hL⟩ := c3_exists_leftInverse_on_supported H S (fun w hw => hinj w ((hmem w).mp hw))
  exact ⟨L, fun w hw => hL w ((hmem w).mpr hw)⟩

lemma c5_hgpHZ_mulVec_apply {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (v : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2) (k₁ : m₁) (i₂ : n₂) :
    (hgpHZ H₁ H₂).mulVec v (k₁, i₂) =
      H₁.mulVec (fun j₁ => v (Sum.inl (j₁, i₂))) k₁ +
        H₂.transpose.mulVec (fun l₂ => v (Sum.inr (k₁, l₂))) i₂ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    simp only [hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    simp only [hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply,
      Matrix.transpose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

lemma c5_hgpHX_mulVec_apply {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (v : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2) (i₁ : n₁) (k₂ : m₂) :
    (hgpHX H₁ H₂).mulVec v (i₁, k₂) =
      H₂.mulVec (fun j₂ => v (Sum.inl (i₁, j₂))) k₂ +
        H₁.transpose.mulVec (fun l₁ => v (Sum.inr (l₁, k₂))) i₁ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    simp only [hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    simp only [hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply,
      Matrix.transpose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma c5_hgpHX_transpose_mulVec_inl {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (A : n₁ × m₂ → ZMod 2) (j₁ : n₁) (j₂ : n₂) :
    (hgpHX H₁ H₂).transpose.mulVec A (Sum.inl (j₁, j₂)) =
      H₂.transpose.mulVec (fun k₂ => A (j₁, k₂)) j₂ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [Matrix.transpose_apply, hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma c5_hgpHX_transpose_mulVec_inr {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (A : n₁ × m₂ → ZMod 2) (l₁ : m₁) (l₂ : m₂) :
    (hgpHX H₁ H₂).transpose.mulVec A (Sum.inr (l₁, l₂)) =
      H₁.mulVec (fun i₁ => A (i₁, l₂)) l₁ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  simp only [Matrix.transpose_apply, hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma c5_hgpHZ_transpose_mulVec_inl {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (B : m₁ × n₂ → ZMod 2) (j₁ : n₁) (j₂ : n₂) :
    (hgpHZ H₁ H₂).transpose.mulVec B (Sum.inl (j₁, j₂)) =
      H₁.transpose.mulVec (fun k₁ => B (k₁, j₂)) j₁ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  simp only [Matrix.transpose_apply, hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma c5_hgpHZ_transpose_mulVec_inr {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (B : m₁ × n₂ → ZMod 2) (l₁ : m₁) (l₂ : m₂) :
    (hgpHZ H₁ H₂).transpose.mulVec B (Sum.inr (l₁, l₂)) =
      H₂.mulVec (fun i₂ => B (l₁, i₂)) l₂ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  simp only [Matrix.transpose_apply, hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma c5_hgp_hasZDistance_raw {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) (d : ℕ)
    (hker₂ : binKer H₂.transpose = ⊥)
    (hd₁ : ∀ w : n₁ → ZMod 2, H₁.mulVec w = 0 →
      (Finset.univ.filter (fun j => w j ≠ 0)).card < d → w = 0)
    (v : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2)
    (hv : v ∈ binKer (hgpHZ H₁ H₂))
    (hw : (Finset.univ.filter (fun q => v q ≠ 0)).card < d) :
    v ∈ binRowSpace (hgpHX H₁ H₂) := by
  have hv0 : (hgpHZ H₁ H₂).mulVec v = 0 := hv
  let S₁ : Finset n₁ :=
    Finset.univ.filter (fun j₁ : n₁ => ∃ j₂ : n₂, v (Sum.inl (j₁, j₂)) ≠ 0)
  have hS₁_card : S₁.card < d := by
    let T₁ : Finset (n₁ × n₂) :=
      Finset.univ.filter (fun p : n₁ × n₂ => v (Sum.inl p) ≠ 0)
    have hsub₁ : S₁ ⊆ T₁.image Prod.fst := by
      intro j₁ hj₁
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁
      obtain ⟨j₂, hj₂⟩ := hj₁
      exact Finset.mem_image.mpr ⟨(j₁, j₂), by simp [T₁, hj₂], rfl⟩
    have hsub₂ : T₁.image (Sum.inl : n₁ × n₂ → (n₁ × n₂) ⊕ (m₁ × m₂)) ⊆
        Finset.univ.filter (fun q => v q ≠ 0) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    have h1 : S₁.card ≤ T₁.card := (Finset.card_le_card hsub₁).trans Finset.card_image_le
    have h2 : T₁.card = (T₁.image (Sum.inl : n₁ × n₂ → (n₁ × n₂) ⊕ (m₁ × m₂))).card :=
      (Finset.card_image_of_injective T₁ Sum.inl_injective).symm
    have h3 : (T₁.image (Sum.inl : n₁ × n₂ → (n₁ × n₂) ⊕ (m₁ × m₂))).card ≤
        (Finset.univ.filter (fun q => v q ≠ 0)).card :=
      Finset.card_le_card hsub₂
    omega
  have hinj₁ : ∀ w : n₁ → ZMod 2, (∀ j, j ∉ S₁ → w j = 0) → H₁.mulVec w = 0 → w = 0 := by
    intro w hsupp hw0
    refine hd₁ w hw0 ?_
    have hsub : Finset.univ.filter (fun j => w j ≠ 0) ⊆ S₁ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hjS
      exact hj (hsupp j hjS)
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hS₁_card
  obtain ⟨L₁, hL₁⟩ := c5_exists_leftInverse_on_supp H₁ S₁ hinj₁
  let A : n₁ × m₂ → ZMod 2 := fun p => L₁ (fun k₁ => v (Sum.inr (k₁, p.2))) p.1
  let u : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2 := (hgpHX H₁ H₂).transpose.mulVec A
  have h_inl : ∀ j₁ j₂, u (Sum.inl (j₁, j₂)) = v (Sum.inl (j₁, j₂)) := by
    intro j₁ j₂
    have hu_eq : u (Sum.inl (j₁, j₂)) =
        L₁ (∑ k₂ : m₂, H₂ k₂ j₂ • (fun k₁ => v (Sum.inr (k₁, k₂)))) j₁ := by
      rw [show u (Sum.inl (j₁, j₂)) = H₂.transpose.mulVec (fun k₂ => A (j₁, k₂)) j₂ from
        c5_hgpHX_transpose_mulVec_inl H₁ H₂ A j₁ j₂]
      rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, A]
    have hvec : (∑ k₂ : m₂, H₂ k₂ j₂ • (fun k₁ => v (Sum.inr (k₁, k₂)))) =
        H₁.mulVec (fun i₁ => v (Sum.inl (i₁, j₂))) := by
      funext k₁
      have hrow := congrFun hv0 (k₁, j₂)
      rw [c5_hgpHZ_mulVec_apply] at hrow
      have heq := (c5_zmod2_eq_of_add_eq_zero hrow).symm
      rw [Finset.sum_apply]
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using heq
    rw [hu_eq, hvec, hL₁ (fun i₁ => v (Sum.inl (i₁, j₂)))]
    intro i₁ hi₁
    by_contra hne
    exact hi₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₂, hne⟩⟩)
  have hu0 : (hgpHZ H₁ H₂).mulVec u = 0 := by
    change (hgpHZ H₁ H₂).mulVec ((hgpHX H₁ H₂).transpose.mulVec A) = 0
    rw [Matrix.mulVec_mulVec]
    have horth : hgpHZ H₁ H₂ * (hgpHX H₁ H₂).transpose = 0 := by
      have h := congrArg Matrix.transpose (qte8_hgp_orth H₁ H₂)
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
    rw [horth, Matrix.zero_mulVec]
  have h_inr : ∀ k₁ l₂, u (Sum.inr (k₁, l₂)) = v (Sum.inr (k₁, l₂)) := by
    intro k₁
    let r : m₂ → ZMod 2 := fun l₂ => u (Sum.inr (k₁, l₂)) + v (Sum.inr (k₁, l₂))
    have hr : r ∈ binKer H₂.transpose := by
      change H₂.transpose.mulVec r = 0
      funext j₂
      have hr1 := congrFun hu0 (k₁, j₂)
      have hr2 := congrFun hv0 (k₁, j₂)
      rw [c5_hgpHZ_mulVec_apply] at hr1 hr2
      have he1 := c5_zmod2_eq_of_add_eq_zero hr1
      have he2 := c5_zmod2_eq_of_add_eq_zero hr2
      have hleft : H₁.mulVec (fun j₁ => u (Sum.inl (j₁, j₂))) k₁ =
          H₁.mulVec (fun j₁ => v (Sum.inl (j₁, j₂))) k₁ := by
        congr 1; funext j₁; exact h_inl j₁ j₂
      have hright : H₂.transpose.mulVec (fun l₂ => u (Sum.inr (k₁, l₂))) j₂ =
          H₂.transpose.mulVec (fun l₂ => v (Sum.inr (k₁, l₂))) j₂ :=
        he1.symm.trans (hleft.trans he2)
      have hadd : H₂.transpose.mulVec r j₂ =
          H₂.transpose.mulVec (fun l₂ => u (Sum.inr (k₁, l₂))) j₂ +
            H₂.transpose.mulVec (fun l₂ => v (Sum.inr (k₁, l₂))) j₂ := by
        change H₂.transpose.mulVec ((fun l₂ => u (Sum.inr (k₁, l₂))) +
          (fun l₂ => v (Sum.inr (k₁, l₂)))) j₂ = _
        rw [Matrix.mulVec_add, Pi.add_apply]
      rw [hadd, hright, CharTwo.add_self_eq_zero]
      rfl
    rw [hker₂, Submodule.mem_bot] at hr
    intro l₂
    exact c5_zmod2_eq_of_add_eq_zero (congrFun hr l₂)
  refine ⟨A, ?_⟩
  funext q
  cases q with
  | inl p => exact h_inl p.1 p.2
  | inr p => exact h_inr p.1 p.2

lemma c5_hgp_hasXDistance_raw {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) (d : ℕ)
    (hker₁ : binKer H₁.transpose = ⊥)
    (hd₂ : ∀ w : n₂ → ZMod 2, H₂.mulVec w = 0 →
      (Finset.univ.filter (fun j => w j ≠ 0)).card < d → w = 0)
    (v : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2)
    (hv : v ∈ binKer (hgpHX H₁ H₂))
    (hw : (Finset.univ.filter (fun q => v q ≠ 0)).card < d) :
    v ∈ binRowSpace (hgpHZ H₁ H₂) := by
  have hv0 : (hgpHX H₁ H₂).mulVec v = 0 := hv
  let S₂ : Finset n₂ :=
    Finset.univ.filter (fun j₂ : n₂ => ∃ j₁ : n₁, v (Sum.inl (j₁, j₂)) ≠ 0)
  have hS₂_card : S₂.card < d := by
    let T₁ : Finset (n₁ × n₂) :=
      Finset.univ.filter (fun p : n₁ × n₂ => v (Sum.inl p) ≠ 0)
    have hsub₁ : S₂ ⊆ T₁.image Prod.snd := by
      intro j₂ hj₂
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂
      obtain ⟨j₁, hj₁⟩ := hj₂
      exact Finset.mem_image.mpr ⟨(j₁, j₂), by simp [T₁, hj₁], rfl⟩
    have hsub₂ : T₁.image (Sum.inl : n₁ × n₂ → (n₁ × n₂) ⊕ (m₁ × m₂)) ⊆
        Finset.univ.filter (fun q => v q ≠ 0) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    have h1 : S₂.card ≤ T₁.card := (Finset.card_le_card hsub₁).trans Finset.card_image_le
    have h2 : T₁.card = (T₁.image (Sum.inl : n₁ × n₂ → (n₁ × n₂) ⊕ (m₁ × m₂))).card :=
      (Finset.card_image_of_injective T₁ Sum.inl_injective).symm
    have h3 : (T₁.image (Sum.inl : n₁ × n₂ → (n₁ × n₂) ⊕ (m₁ × m₂))).card ≤
        (Finset.univ.filter (fun q => v q ≠ 0)).card :=
      Finset.card_le_card hsub₂
    omega
  have hinj₂ : ∀ w : n₂ → ZMod 2, (∀ j, j ∉ S₂ → w j = 0) → H₂.mulVec w = 0 → w = 0 := by
    intro w hsupp hw0
    refine hd₂ w hw0 ?_
    have hsub : Finset.univ.filter (fun j => w j ≠ 0) ⊆ S₂ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hjS
      exact hj (hsupp j hjS)
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hS₂_card
  obtain ⟨L₂, hL₂⟩ := c5_exists_leftInverse_on_supp H₂ S₂ hinj₂
  let B : m₁ × n₂ → ZMod 2 := fun p => L₂ (fun k₂ => v (Sum.inr (p.1, k₂))) p.2
  let u : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2 := (hgpHZ H₁ H₂).transpose.mulVec B
  have h_inl : ∀ j₁ j₂, u (Sum.inl (j₁, j₂)) = v (Sum.inl (j₁, j₂)) := by
    intro j₁ j₂
    have hu_eq : u (Sum.inl (j₁, j₂)) =
        L₂ (∑ k₁ : m₁, H₁ k₁ j₁ • (fun k₂ => v (Sum.inr (k₁, k₂)))) j₂ := by
      rw [show u (Sum.inl (j₁, j₂)) = H₁.transpose.mulVec (fun k₁ => B (k₁, j₂)) j₁ from
        c5_hgpHZ_transpose_mulVec_inl H₁ H₂ B j₁ j₂]
      rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, B]
    have hvec : (∑ k₁ : m₁, H₁ k₁ j₁ • (fun k₂ => v (Sum.inr (k₁, k₂)))) =
        H₂.mulVec (fun i₂ => v (Sum.inl (j₁, i₂))) := by
      funext k₂
      have hrow := congrFun hv0 (j₁, k₂)
      rw [c5_hgpHX_mulVec_apply] at hrow
      have heq := (c5_zmod2_eq_of_add_eq_zero hrow).symm
      rw [Finset.sum_apply]
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using heq
    rw [hu_eq, hvec, hL₂ (fun i₂ => v (Sum.inl (j₁, i₂)))]
    intro i₂ hi₂
    by_contra hne
    exact hi₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₁, hne⟩⟩)
  have hu0 : (hgpHX H₁ H₂).mulVec u = 0 := by
    change (hgpHX H₁ H₂).mulVec ((hgpHZ H₁ H₂).transpose.mulVec B) = 0
    rw [Matrix.mulVec_mulVec, qte8_hgp_orth H₁ H₂, Matrix.zero_mulVec]
  have h_inr : ∀ l₁ l₂, u (Sum.inr (l₁, l₂)) = v (Sum.inr (l₁, l₂)) := by
    intro l₁ l₂
    let r : m₁ → ZMod 2 := fun k₁ => u (Sum.inr (k₁, l₂)) + v (Sum.inr (k₁, l₂))
    have hr : r ∈ binKer H₁.transpose := by
      change H₁.transpose.mulVec r = 0
      funext j₁
      have hr1 := congrFun hu0 (j₁, l₂)
      have hr2 := congrFun hv0 (j₁, l₂)
      rw [c5_hgpHX_mulVec_apply] at hr1 hr2
      have he1 := c5_zmod2_eq_of_add_eq_zero hr1
      have he2 := c5_zmod2_eq_of_add_eq_zero hr2
      have hleft : H₂.mulVec (fun j₂ => u (Sum.inl (j₁, j₂))) l₂ =
          H₂.mulVec (fun j₂ => v (Sum.inl (j₁, j₂))) l₂ := by
        congr 1; funext j₂; exact h_inl j₁ j₂
      have hright : H₁.transpose.mulVec (fun k₁ => u (Sum.inr (k₁, l₂))) j₁ =
          H₁.transpose.mulVec (fun k₁ => v (Sum.inr (k₁, l₂))) j₁ :=
        he1.symm.trans (hleft.trans he2)
      have hadd : H₁.transpose.mulVec r j₁ =
          H₁.transpose.mulVec (fun k₁ => u (Sum.inr (k₁, l₂))) j₁ +
            H₁.transpose.mulVec (fun k₁ => v (Sum.inr (k₁, l₂))) j₁ := by
        change H₁.transpose.mulVec ((fun k₁ => u (Sum.inr (k₁, l₂))) +
          (fun k₁ => v (Sum.inr (k₁, l₂)))) j₁ = _
        rw [Matrix.mulVec_add, Pi.add_apply]
      rw [hadd, hright, CharTwo.add_self_eq_zero]
      rfl
    rw [hker₁, Submodule.mem_bot] at hr
    exact c5_zmod2_eq_of_add_eq_zero (congrFun hr l₁)
  refine ⟨B, ?_⟩
  funext q
  cases q with
  | inl p => exact h_inl p.1 p.2
  | inr p => exact h_inr p.1 p.2

lemma c5_bpt_disjoint_union_Z_raw {n mx mz ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx]
    [Fintype mz] [DecidableEq mz] [Fintype ι] [DecidableEq ι]
    (C : CSSCode n mx mz) (parts : ι → Finset n)
    (hdisj : Pairwise (fun r s => Disjoint (parts r) (parts s)))
    (hsep : ∀ (i : mz) (r s : ι), r ≠ s →
      (∃ j ∈ parts r, C.HZ i j ≠ 0) → ∀ j ∈ parts s, C.HZ i j = 0)
    (hcorr : ∀ r : ι, ∀ v : n → ZMod 2,
      v ∈ binKer C.HZ → (∀ j, j ∉ parts r → v j = 0) → v ∈ binRowSpace C.HX)
    (v : n → ZMod 2) (hv : v ∈ binKer C.HZ)
    (hsupp : ∀ j, j ∉ Finset.univ.biUnion parts → v j = 0) :
    v ∈ binRowSpace C.HX := by
  let vr : ι → (n → ZMod 2) := fun r j => if j ∈ parts r then v j else 0
  have hv_sum : v = ∑ r : ι, vr r := by
    funext j
    rw [Finset.sum_apply]
    by_cases hmem : j ∈ Finset.univ.biUnion parts
    · rw [Finset.mem_biUnion] at hmem
      obtain ⟨r₀, _, hr₀⟩ := hmem
      rw [Finset.sum_eq_single r₀]
      · simp [vr, hr₀]
      · intro r _ hne
        have hnot : j ∉ parts r :=
          Finset.disjoint_left.mp (hdisj hne.symm) hr₀
        simp [vr, hnot]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · rw [hsupp j hmem]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : j ∉ parts r := fun hj =>
        hmem (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hj⟩)
      simp [vr, hnot]
  rw [hv_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  refine hcorr r (vr r) ?_ (fun j hj => by simp [vr, hj])
  change C.HZ.mulVec (vr r) = 0
  funext i
  by_cases htouch : ∃ j₀ ∈ parts r, C.HZ i j₀ ≠ 0
  · have hEq : C.HZ.mulVec (vr r) i = C.HZ.mulVec v i := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjr : j ∈ parts r
      · simp [vr, hjr]
      · simp only [vr, hjr, ↓reduceIte, mul_zero]
        by_cases hmem : j ∈ Finset.univ.biUnion parts
        · rw [Finset.mem_biUnion] at hmem
          obtain ⟨s, _, hjs⟩ := hmem
          have hrs : r ≠ s := fun h => hjr (h ▸ hjs)
          rw [hsep i r s hrs htouch j hjs, zero_mul]
        · rw [hsupp j hmem, mul_zero]
    rw [hEq]
    exact congrFun hv i
  · rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjr : j ∈ parts r
    · have h0 : C.HZ i j = 0 := by
        by_contra hne
        exact htouch ⟨j, hjr, hne⟩
      rw [h0, zero_mul]
    · simp [vr, hjr]

lemma c5_bpt_disjoint_union_X_raw {n mx mz ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx]
    [Fintype mz] [DecidableEq mz] [Fintype ι] [DecidableEq ι]
    (C : CSSCode n mx mz) (parts : ι → Finset n)
    (hdisj : Pairwise (fun r s => Disjoint (parts r) (parts s)))
    (hsep : ∀ (i : mx) (r s : ι), r ≠ s →
      (∃ j ∈ parts r, C.HX i j ≠ 0) → ∀ j ∈ parts s, C.HX i j = 0)
    (hcorr : ∀ r : ι, ∀ v : n → ZMod 2,
      v ∈ binKer C.HX → (∀ j, j ∉ parts r → v j = 0) → v ∈ binRowSpace C.HZ)
    (v : n → ZMod 2) (hv : v ∈ binKer C.HX)
    (hsupp : ∀ j, j ∉ Finset.univ.biUnion parts → v j = 0) :
    v ∈ binRowSpace C.HZ := by
  let vr : ι → (n → ZMod 2) := fun r j => if j ∈ parts r then v j else 0
  have hv_sum : v = ∑ r : ι, vr r := by
    funext j
    rw [Finset.sum_apply]
    by_cases hmem : j ∈ Finset.univ.biUnion parts
    · rw [Finset.mem_biUnion] at hmem
      obtain ⟨r₀, _, hr₀⟩ := hmem
      rw [Finset.sum_eq_single r₀]
      · simp [vr, hr₀]
      · intro r _ hne
        have hnot : j ∉ parts r :=
          Finset.disjoint_left.mp (hdisj hne.symm) hr₀
        simp [vr, hnot]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · rw [hsupp j hmem]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : j ∉ parts r := fun hj =>
        hmem (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hj⟩)
      simp [vr, hnot]
  rw [hv_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  refine hcorr r (vr r) ?_ (fun j hj => by simp [vr, hj])
  change C.HX.mulVec (vr r) = 0
  funext i
  by_cases htouch : ∃ j₀ ∈ parts r, C.HX i j₀ ≠ 0
  · have hEq : C.HX.mulVec (vr r) i = C.HX.mulVec v i := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjr : j ∈ parts r
      · simp [vr, hjr]
      · simp only [vr, hjr, ↓reduceIte, mul_zero]
        by_cases hmem : j ∈ Finset.univ.biUnion parts
        · rw [Finset.mem_biUnion] at hmem
          obtain ⟨s, _, hjs⟩ := hmem
          have hrs : r ≠ s := fun h => hjr (h ▸ hjs)
          rw [hsep i r s hrs htouch j hjs, zero_mul]
        · rw [hsupp j hmem, mul_zero]
    rw [hEq]
    exact congrFun hv i
  · rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjr : j ∈ parts r
    · have h0 : C.HX i j = 0 := by
        by_contra hne
        exact htouch ⟨j, hjr, hne⟩
      rw [h0, zero_mul]
    · simp [vr, hjr]

lemma c5_bpt_expansion_Z_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx]
    [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B : Finset n)
    (hcleanA : ∀ v ∈ binKer C.HZ, ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0)
    (hBZ : ∀ v ∈ binKer C.HZ, (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HX)
    (hshield : ∀ (i : mx) (j₁ j₂ : n), j₁ ∈ A → C.HX i j₁ ≠ 0 → C.HX i j₂ ≠ 0 → j₂ ∈ A ∪ B)
    (v : n → ZMod 2) (hv : v ∈ binKer C.HZ) (hsupp : ∀ j, j ∉ A ∪ B → v j = 0) :
    v ∈ binRowSpace C.HX := by
  obtain ⟨s, hs, hclean⟩ := hcleanA v hv
  obtain ⟨α, rfl⟩ := hs
  let αA : mx → ZMod 2 := fun i => if ∃ j ∈ A, C.HX i j ≠ 0 then α i else 0
  let sA : n → ZMod 2 := C.HX.transpose.mulVec αA
  have hsA_mem : sA ∈ binRowSpace C.HX := ⟨αA, rfl⟩
  have hsA_ker : sA ∈ binKer C.HZ := by
    change C.HZ.mulVec (C.HX.transpose.mulVec αA) = 0
    rw [Matrix.mulVec_mulVec]
    have horth : C.HZ * C.HX.transpose = 0 := by
      have h := congrArg Matrix.transpose C.orth
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
    rw [horth, Matrix.zero_mulVec]
  have hvsA : v + sA ∈ binRowSpace C.HX := by
    refine hBZ (v + sA) (Submodule.add_mem _ hv hsA_ker) ?_
    intro j hjB
    by_cases hjA : j ∈ A
    · have hsEq : sA j = C.HX.transpose.mulVec α j := by
        dsimp only [sA]
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.transpose_apply, αA]
        by_cases hne : C.HX i j = 0
        · simp [hne]
        · have hex : ∃ j₁ ∈ A, C.HX i j₁ ≠ 0 := ⟨j, hjA, hne⟩
          simp [hex]
      rw [Pi.add_apply, hsEq]
      exact hclean j hjA
    · have hjAB : j ∉ A ∪ B := by
        simp only [Finset.mem_union, not_or]
        exact ⟨hjA, hjB⟩
      have hv0 : v j = 0 := hsupp j hjAB
      have hs0 : sA j = 0 := by
        dsimp only [sA]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Matrix.transpose_apply, αA]
        by_cases hne : C.HX i j = 0
        · simp [hne]
        · have hno : ¬ ∃ j₁ ∈ A, C.HX i j₁ ≠ 0 := by
            rintro ⟨j₁, hj₁, hne₁⟩
            exact hjAB (hshield i j₁ j hj₁ hne₁ hne)
          simp [hno]
      rw [Pi.add_apply, hv0, hs0, add_zero]
  have hv_eq : v = (v + sA) + sA := by
    funext j
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hv_eq]
  exact Submodule.add_mem _ hvsA hsA_mem

lemma c5_bpt_expansion_X_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx]
    [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B : Finset n)
    (hcleanA : ∀ v ∈ binKer C.HX, ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (v + s) j = 0)
    (hBX : ∀ v ∈ binKer C.HX, (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HZ)
    (hshield : ∀ (i : mz) (j₁ j₂ : n), j₁ ∈ A → C.HZ i j₁ ≠ 0 → C.HZ i j₂ ≠ 0 → j₂ ∈ A ∪ B)
    (v : n → ZMod 2) (hv : v ∈ binKer C.HX) (hsupp : ∀ j, j ∉ A ∪ B → v j = 0) :
    v ∈ binRowSpace C.HZ := by
  obtain ⟨s, hs, hclean⟩ := hcleanA v hv
  obtain ⟨α, rfl⟩ := hs
  let αA : mz → ZMod 2 := fun i => if ∃ j ∈ A, C.HZ i j ≠ 0 then α i else 0
  let sA : n → ZMod 2 := C.HZ.transpose.mulVec αA
  have hsA_mem : sA ∈ binRowSpace C.HZ := ⟨αA, rfl⟩
  have hsA_ker : sA ∈ binKer C.HX := by
    change C.HX.mulVec (C.HZ.transpose.mulVec αA) = 0
    rw [Matrix.mulVec_mulVec, C.orth, Matrix.zero_mulVec]
  have hvsA : v + sA ∈ binRowSpace C.HZ := by
    refine hBX (v + sA) (Submodule.add_mem _ hv hsA_ker) ?_
    intro j hjB
    by_cases hjA : j ∈ A
    · have hsEq : sA j = C.HZ.transpose.mulVec α j := by
        dsimp only [sA]
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.transpose_apply, αA]
        by_cases hne : C.HZ i j = 0
        · simp [hne]
        · have hex : ∃ j₁ ∈ A, C.HZ i j₁ ≠ 0 := ⟨j, hjA, hne⟩
          simp [hex]
      rw [Pi.add_apply, hsEq]
      exact hclean j hjA
    · have hjAB : j ∉ A ∪ B := by
        simp only [Finset.mem_union, not_or]
        exact ⟨hjA, hjB⟩
      have hv0 : v j = 0 := hsupp j hjAB
      have hs0 : sA j = 0 := by
        dsimp only [sA]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Matrix.transpose_apply, αA]
        by_cases hne : C.HZ i j = 0
        · simp [hne]
        · have hno : ¬ ∃ j₁ ∈ A, C.HZ i j₁ ≠ 0 := by
            rintro ⟨j₁, hj₁, hne₁⟩
            exact hjAB (hshield i j₁ j hj₁ hne₁ hne)
          simp [hno]
      rw [Pi.add_apply, hv0, hs0, add_zero]
  have hv_eq : v = (v + sA) + sA := by
    funext j
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hv_eq]
  exact Submodule.add_mem _ hvsA hsA_mem

lemma c5_dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (α : m → ZMod 2) (u : n → ZMod 2) :
    dotProduct (H.transpose.mulVec α) u = dotProduct α (H.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def c6_dotOrth {n : Type*} [Fintype n] (S : Submodule (ZMod 2) (n → ZMod 2)) :
    Submodule (ZMod 2) (n → ZMod 2) where
  carrier := {v | ∀ u ∈ S, dotProduct v u = 0}
  add_mem' := by
    intro a b ha hb u hu
    rw [add_dotProduct, ha u hu, hb u hu, add_zero]
  zero_mem' := by
    intro u _
    exact zero_dotProduct u
  smul_mem' := by
    intro c v hv u hu
    rw [smul_dotProduct, hv u hu, smul_zero]

def c6_dotOrthK {K n : Type*} [Field K] [Fintype n] (S : Submodule K (n → K)) :
    Submodule K (n → K) where
  carrier := {v | ∀ u ∈ S, dotProduct v u = 0}
  add_mem' := by
    intro a b ha hb u hu
    rw [add_dotProduct, ha u hu, hb u hu, add_zero]
  zero_mem' := by
    intro u _
    exact zero_dotProduct u
  smul_mem' := by
    intro c v hv u hu
    rw [smul_dotProduct, hv u hu, smul_zero]

lemma c6_finrank_dotOrthK_add {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (S : Submodule K (n → K)) :
    Module.finrank K (c6_dotOrthK S) + Module.finrank K S = Fintype.card n := by
  let φ : (n → K) →ₗ[K] Module.Dual K S :=
    { toFun := fun v =>
        { toFun := fun u => dotProduct v u.1
          map_add' := fun u₁ u₂ => dotProduct_add v u₁.1 u₂.1
          map_smul' := fun c u => by
            simp only [SetLike.val_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
      map_add' := fun v₁ v₂ => by
        ext u
        exact add_dotProduct v₁ v₂ u.1
      map_smul' := fun c v => by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_dotProduct, LinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  have hker : LinearMap.ker φ = c6_dotOrthK S := by
    ext v
    simp only [LinearMap.mem_ker, c6_dotOrthK, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, φ, LinearMap.ext_iff, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.zero_apply]
    exact ⟨fun h u hu => h ⟨u, hu⟩, fun h u => h u.1 u.2⟩
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    let g : (n → K) →ₗ[K] K := f.comp (Submodule.projectionOnto S T hST)
    refine ⟨fun j => g (Pi.single j 1), ?_⟩
    ext u
    have hdecomp : u.1 = ∑ j : n, u.1 j • Pi.single j (1 : K) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hgu : g u.1 = f u := by
      change f ((Submodule.projectionOnto S T hST) u) = f u
      rw [Submodule.projectionOnto_apply_left]
    rw [← hgu]
    conv_rhs => rw [hdecomp]
    rw [map_sum]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, map_smul, smul_eq_mul, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one] at hrn
  omega

lemma c6_finrank_dotOrth_add {n : Type*} [Fintype n] [DecidableEq n]
    (S : Submodule (ZMod 2) (n → ZMod 2)) :
    Module.finrank (ZMod 2) (c6_dotOrth S) + Module.finrank (ZMod 2) S = Fintype.card n :=
  c6_finrank_dotOrthK_add S

lemma c6_binKer_eq_dotOrth_binRowSpace {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (H : Matrix m n (ZMod 2)) :
    binKer H = c6_dotOrth (binRowSpace H) := by
  ext u
  constructor
  · intro hu v hv
    rcases hv with ⟨α, rfl⟩
    rw [dotProduct_comm, Matrix.mulVecLin_apply, c5_dotProduct_transpose_mulVec]
    have hu' : H.mulVec u = 0 := hu
    rw [hu', dotProduct_zero]
  · intro hu
    change H.mulVec u = 0
    ext i
    have hmem : H.transpose.mulVec (Pi.single i 1) ∈ binRowSpace H := ⟨Pi.single i 1, rfl⟩
    have h0 := hu _ hmem
    rw [dotProduct_comm, c5_dotProduct_transpose_mulVec] at h0
    simpa only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] using h0

lemma c6_pi_submodule_eq_of_le_of_finrank_le {K n : Type*} [Field K] [Fintype n]
    {s t : Submodule K (n → K)}
    (h : s ≤ t) (h' : Module.finrank K t ≤ Module.finrank K s) : s = t :=
  Submodule.eq_of_le_of_finrank_le h h'

lemma c6_dotProduct_mem_binRowSpace_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (H : Matrix m n (ZMod 2)) (v : n → ZMod 2) :
    (∀ u ∈ binKer H, dotProduct v u = 0) ↔ v ∈ binRowSpace H := by
  have hle : binRowSpace H ≤ c6_dotOrth (binKer H) := by
    intro w hw u hu
    rcases hw with ⟨α, rfl⟩
    rw [Matrix.mulVecLin_apply, c5_dotProduct_transpose_mulVec]
    have hu' : H.mulVec u = 0 := hu
    rw [hu', dotProduct_zero]
  have h1 := c6_finrank_dotOrth_add (binRowSpace H)
  have h2 := c6_finrank_dotOrth_add (binKer H)
  rw [← c6_binKer_eq_dotOrth_binRowSpace H] at h1
  have hfr : Module.finrank (ZMod 2) (c6_dotOrth (binKer H)) ≤
      Module.finrank (ZMod 2) (binRowSpace H) := by omega
  have heq : binRowSpace H = c6_dotOrth (binKer H) :=
    c6_pi_submodule_eq_of_le_of_finrank_le hle hfr
  rw [heq]
  rfl

lemma c6_bpt_cleaning_Z_raw {n mx mz : Type*} [Fintype n] [DecidableEq n]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hA : ∀ v : n → ZMod 2, v ∈ binKer C.HZ → (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HX)
    (u : n → ZMod 2) (hu : u ∈ binKer C.HX) :
    ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0 := by
  let HA : Matrix mz {j // j ∈ A} (ZMod 2) := C.HZ.submatrix id Subtype.val
  let uA : {j // j ∈ A} → ZMod 2 := fun j => u j.1
  have huA : uA ∈ binRowSpace HA := by
    rw [← c6_dotProduct_mem_binRowSpace_iff]
    intro w hw
    let v : n → ZMod 2 := fun j => if hj : j ∈ A then w ⟨j, hj⟩ else 0
    have hv_ker : v ∈ binKer C.HZ := by
      change C.HZ.mulVec v = 0
      ext i
      have hwi : HA.mulVec w i = 0 := congrFun hw i
      rw [Pi.zero_apply, ← hwi]
      simp only [Matrix.mulVec, dotProduct, HA, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · rw [← Finset.sum_coe_sort A (fun j => C.HZ i j * v j)]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [v]
        split_ifs with h
        · rfl
        · exact absurd j.2 h
      · intro j _ hj
        simp only [v, dif_neg hj, mul_zero]
    have hv_row : v ∈ binRowSpace C.HX := hA v hv_ker (fun j hj => by
      simp only [v, dif_neg hj])
    rcases hv_row with ⟨α, hα⟩
    have hdot0 : dotProduct v u = 0 := by
      rw [← hα, Matrix.mulVecLin_apply, c5_dotProduct_transpose_mulVec]
      have hu' : C.HX.mulVec u = 0 := hu
      rw [hu', dotProduct_zero]
    have hdot_eq : dotProduct uA w = dotProduct v u := by
      simp only [dotProduct, uA]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · rw [← Finset.sum_coe_sort A (fun j => v j * u j)]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [v]
        split_ifs with h
        · exact mul_comm _ _
        · exact absurd j.2 h
      · intro j _ hj
        simp only [v, dif_neg hj, zero_mul]
    rw [hdot_eq, hdot0]
  rcases huA with ⟨α, hα⟩
  refine ⟨C.HZ.transpose.mulVec α, ⟨α, rfl⟩, fun j hj => ?_⟩
  have h1 : (C.HZ.transpose.mulVec α) j = u j := by
    have hαj := congrFun hα ⟨j, hj⟩
    simpa only [Matrix.mulVecLin_apply, HA, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, uA] using hαj
  simp only [Pi.add_apply, h1]
  exact CharTwo.add_self_eq_zero (u j)

lemma c6_bpt_cleaning_X_raw {n mx mz : Type*} [Fintype n] [DecidableEq n]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hA : ∀ v : n → ZMod 2, v ∈ binKer C.HX → (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ)
    (v : n → ZMod 2) (hv : v ∈ binKer C.HZ) :
    ∃ s ∈ binRowSpace C.HX, ∀ j ∈ A, (v + s) j = 0 := by
  let HA : Matrix mx {j // j ∈ A} (ZMod 2) := C.HX.submatrix id Subtype.val
  let vA : {j // j ∈ A} → ZMod 2 := fun j => v j.1
  have hvA : vA ∈ binRowSpace HA := by
    rw [← c6_dotProduct_mem_binRowSpace_iff]
    intro w hw
    let u : n → ZMod 2 := fun j => if hj : j ∈ A then w ⟨j, hj⟩ else 0
    have hu_ker : u ∈ binKer C.HX := by
      change C.HX.mulVec u = 0
      ext i
      have hwi : HA.mulVec w i = 0 := congrFun hw i
      rw [Pi.zero_apply, ← hwi]
      simp only [Matrix.mulVec, dotProduct, HA, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · rw [← Finset.sum_coe_sort A (fun j => C.HX i j * u j)]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [u]
        split_ifs with h
        · rfl
        · exact absurd j.2 h
      · intro j _ hj
        simp only [u, dif_neg hj, mul_zero]
    have hu_row : u ∈ binRowSpace C.HZ := hA u hu_ker (fun j hj => by
      simp only [u, dif_neg hj])
    rcases hu_row with ⟨α, hα⟩
    have hdot0 : dotProduct u v = 0 := by
      rw [← hα, Matrix.mulVecLin_apply, c5_dotProduct_transpose_mulVec]
      have hv' : C.HZ.mulVec v = 0 := hv
      rw [hv', dotProduct_zero]
    have hdot_eq : dotProduct vA w = dotProduct u v := by
      simp only [dotProduct, vA]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · rw [← Finset.sum_coe_sort A (fun j => u j * v j)]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [u]
        split_ifs with h
        · exact mul_comm _ _
        · exact absurd j.2 h
      · intro j _ hj
        simp only [u, dif_neg hj, zero_mul]
    rw [hdot_eq, hdot0]
  rcases hvA with ⟨α, hα⟩
  refine ⟨C.HX.transpose.mulVec α, ⟨α, rfl⟩, fun j hj => ?_⟩
  have h1 : (C.HX.transpose.mulVec α) j = v j := by
    have hαj := congrFun hα ⟨j, hj⟩
    simpa only [Matrix.mulVecLin_apply, HA, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, vA] using hαj
  simp only [Pi.add_apply, h1]
  exact CharTwo.add_self_eq_zero (v j)

lemma c6_binKer_hgpHX_transpose_eq_bot {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (h2 : binKer H₂.transpose = ⊥) :
    binKer (hgpHX H₁ H₂).transpose = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [Submodule.mem_bot]
  ext ⟨j₁, k₂⟩
  have hmem : (fun k => A (j₁, k)) ∈ binKer H₂.transpose := by
    change H₂.transpose.mulVec (fun k => A (j₁, k)) = 0
    ext j₂
    have h0 : (hgpHX H₁ H₂).transpose.mulVec A (Sum.inl (j₁, j₂)) = 0 :=
      congrFun hA (Sum.inl (j₁, j₂))
    rw [c5_hgpHX_transpose_mulVec_inl] at h0
    exact h0
  rw [h2, Submodule.mem_bot] at hmem
  exact congrFun hmem k₂

lemma c6_binKer_hgpHZ_transpose_eq_bot {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (h1 : binKer H₁.transpose = ⊥) :
    binKer (hgpHZ H₁ H₂).transpose = ⊥ := by
  rw [eq_bot_iff]
  intro B hB
  rw [Submodule.mem_bot]
  ext ⟨k₁, j₂⟩
  have hmem : (fun k => B (k, j₂)) ∈ binKer H₁.transpose := by
    change H₁.transpose.mulVec (fun k => B (k, j₂)) = 0
    ext j₁
    have h0 : (hgpHZ H₁ H₂).transpose.mulVec B (Sum.inl (j₁, j₂)) = 0 :=
      congrFun hB (Sum.inl (j₁, j₂))
    rw [c5_hgpHZ_transpose_mulVec_inl] at h0
    exact h0
  rw [h1, Submodule.mem_bot] at hmem
  exact congrFun hmem k₁

lemma c6_pi_finrank_sup_add_inf {K n : Type*} [Field K] [Fintype n]
    (s t : Submodule K (n → K)) :
    Module.finrank K ↥(s ⊔ t) + Module.finrank K ↥(s ⊓ t) =
      Module.finrank K ↥s + Module.finrank K ↥t :=
  Submodule.finrank_sup_add_finrank_inf_eq s t

lemma c6_pi_finrank_range_of_ker_eq_bot {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (f : (m → K) →ₗ[K] (n → K)) (hf : LinearMap.ker f = ⊥) :
    Module.finrank K (LinearMap.range f) = Fintype.card m := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hf, finrank_bot, add_zero, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one] at hrn
  exact hrn

lemma c6_finrank_range_add_finrank_ker {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V :=
  LinearMap.finrank_range_add_finrank_ker f

lemma c7_finrank_of_binKer_transpose_eq_bot {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (h : binKer H.transpose = ⊥) :
    Module.finrank (ZMod 2) (binRowSpace H) = Fintype.card m ∧
    Module.finrank (ZMod 2) (binKer H) + Fintype.card m = Fintype.card n := by
  have h1 : Module.finrank (ZMod 2) (binRowSpace H) = Fintype.card m :=
    c6_pi_finrank_range_of_ker_eq_bot H.transpose.mulVecLin h
  have h2 := c6_finrank_dotOrth_add (binRowSpace H)
  rw [← c6_binKer_eq_dotOrth_binRowSpace H, h1] at h2
  exact ⟨h1, h2⟩

lemma c7_hgp_kunneth_raw {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (h1 : binKer H₁.transpose = ⊥) (h2 : binKer H₂.transpose = ⊥) :
    Module.finrank (ZMod 2) (binKer (hgpHZ H₁ H₂)) -
      Module.finrank (ZMod 2) (binRowSpace (hgpHX H₁ H₂)) =
    Module.finrank (ZMod 2) (binKer H₁) * Module.finrank (ZMod 2) (binKer H₂) := by
  have hH1 := c7_finrank_of_binKer_transpose_eq_bot H₁ h1
  have hH2 := c7_finrank_of_binKer_transpose_eq_bot H₂ h2
  have hHX := c7_finrank_of_binKer_transpose_eq_bot (hgpHX H₁ H₂)
    (c6_binKer_hgpHX_transpose_eq_bot H₁ H₂ h2)
  have hHZ := c7_finrank_of_binKer_transpose_eq_bot (hgpHZ H₁ H₂)
    (c6_binKer_hgpHZ_transpose_eq_bot H₁ H₂ h1)
  have hcardX : Fintype.card (n₁ × m₂) = Fintype.card n₁ * Fintype.card m₂ := Fintype.card_prod _ _
  have hcardZ : Fintype.card (m₁ × n₂) = Fintype.card m₁ * Fintype.card n₂ := Fintype.card_prod _ _
  have hcardQ : Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) =
      Fintype.card n₁ * Fintype.card n₂ + Fintype.card m₁ * Fintype.card m₂ := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  rw [hcardX] at hHX
  rw [hcardZ, hcardQ] at hHZ
  set k₁ := Module.finrank (ZMod 2) (binKer H₁)
  set k₂ := Module.finrank (ZMod 2) (binKer H₂)
  set M₁ := Fintype.card m₁
  set M₂ := Fintype.card m₂
  have h1' : Fintype.card n₁ = k₁ + M₁ := hH1.2.symm
  have h2' : Fintype.card n₂ = k₂ + M₂ := hH2.2.symm
  have hHX1 : Module.finrank (ZMod 2) (binRowSpace (hgpHX H₁ H₂)) = k₁ * M₂ + M₁ * M₂ := by
    rw [hHX.1, h1']; ring
  have hHZ2 : Module.finrank (ZMod 2) (binKer (hgpHZ H₁ H₂)) + (M₁ * k₂ + M₁ * M₂) =
      (k₁ * k₂ + k₁ * M₂ + M₁ * k₂ + M₁ * M₂) + M₁ * M₂ := by
    have h := hHZ.2
    rw [h1', h2'] at h
    linarith [h, show (k₁ + M₁) * (k₂ + M₂) = k₁ * k₂ + k₁ * M₂ + M₁ * k₂ + M₁ * M₂ by ring,
              show M₁ * (k₂ + M₂) = M₁ * k₂ + M₁ * M₂ by ring]
  omega

lemma c7_binRowSpace_HX_le_binKer_HZ {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : binRowSpace C.HX ≤ binKer C.HZ := by
  rintro v ⟨α, rfl⟩
  change C.HZ.mulVec (C.HX.transpose.mulVec α) = 0
  rw [Matrix.mulVec_mulVec]
  have h0 : C.HZ * C.HX.transpose = 0 := by
    have ht := congrArg Matrix.transpose C.orth
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using ht
  rw [h0, Matrix.zero_mulVec]

lemma c7_binRowSpace_HZ_le_binKer_HX {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : binRowSpace C.HZ ≤ binKer C.HX := by
  rintro v ⟨α, rfl⟩
  change C.HX.mulVec (C.HZ.transpose.mulVec α) = 0
  rw [Matrix.mulVec_mulVec, C.orth, Matrix.zero_mulVec]

theorem target_63 :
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
          cssLogicalDimZ C * d - 20 * r ^ 2 * (L * L) ≤ 2 * d * L_edges.card)) := by
  intro L r d mx mz _ _ _ _ C _hL hr hd hdist
  have hsmallZ : ∀ S : Finset (Fin L × Fin L), S.card < d →
      ∀ v, v ∈ binKer C.HZ → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HX := by
    intro S hS v hv hsupp
    by_contra hnot
    have hge := hdist.1 v hv hnot
    have hle : hammingWeight v ≤ S.card := by
      apply Finset.card_le_card
      intro j hj
      by_contra hjS
      exact (Finset.mem_filter.mp hj).2 (hsupp j hjS)
    omega
  have hsmallX : ∀ S : Finset (Fin L × Fin L), S.card < d →
      ∀ v, v ∈ binKer C.HX → (∀ j, j ∉ S → v j = 0) → v ∈ binRowSpace C.HZ := by
    intro S hS v hv hsupp
    by_contra hnot
    have hge := hdist.2 v hv hnot
    have hle : hammingWeight v ≤ S.card := by
      apply Finset.card_le_card
      intro j hj
      by_contra hjS
      exact (Finset.mem_filter.mp hj).2 (hsupp j hjS)
    omega
  have hcheb : ∀ p q : Fin L × Fin L, gridChebyshevDist p q ≤ r →
      p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
      p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r := by
    intro p q h
    unfold gridChebyshevDist at h
    have h1 : Int.natAbs ((p.1.val : ℤ) - (q.1.val : ℤ)) ≤ r := le_trans (le_max_left _ _) h
    have h2 : Int.natAbs ((p.2.val : ℤ) - (q.2.val : ℤ)) ≤ r := le_trans (le_max_right _ _) h
    omega
  constructor
  · intro hemb
    have hlocX : ∀ (i : mx) (p q : Fin L × Fin L), C.HX i p ≠ 0 → C.HX i q ≠ 0 →
        p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
        p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r := by
      intro i p q hp hq
      rcases hemb.1 i p q hp hq with h | h | h
      · exact hcheb p q h
      · exact absurd h (Finset.notMem_empty _)
      · exact absurd h (Finset.notMem_empty _)
    have hlocZ : ∀ (i : mz) (p q : Fin L × Fin L), C.HZ i p ≠ 0 → C.HZ i q ≠ 0 →
        p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
        p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r := by
      intro i p q hp hq
      rcases hemb.2 i p q hp hq with h | h | h
      · exact hcheb p q h
      · exact absurd h (Finset.notMem_empty _)
      · exact absurd h (Finset.notMem_empty _)
    constructor
    · have hnp := c4_bpt_nonplanar_raw L r d 0 hr C ∅ (by simp) hsmallZ hsmallX
        (fun i p q _ _ hp hq => hlocX i p q hp hq)
        (fun i p q _ _ hp hq => hlocZ i p q hp hq)
      simpa [cssLogicalDimZ] using hnp
    · exact c4_bpt_planar_raw L r d hr C hsmallZ hsmallX hlocX hlocZ
  · intro L_edges hemb
    let S_cross : Finset (Fin L × Fin L) := L_edges.image Prod.fst ∪ L_edges.image Prod.snd
    have hScross : S_cross.card ≤ 2 * L_edges.card := by
      have h1 : S_cross.card ≤ (L_edges.image Prod.fst).card + (L_edges.image Prod.snd).card :=
        Finset.card_union_le (L_edges.image Prod.fst) (L_edges.image Prod.snd)
      have h2 := Finset.card_image_le (s := L_edges) (f := Prod.fst)
      have h3 := Finset.card_image_le (s := L_edges) (f := Prod.snd)
      omega
    have hlocX : ∀ (i : mx) (p q : Fin L × Fin L),
        p ∉ S_cross → q ∉ S_cross → C.HX i p ≠ 0 → C.HX i q ≠ 0 →
        p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
        p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r := by
      intro i p q hpS hqS hp hq
      rcases hemb.1 i p q hp hq with h | h | h
      · exact hcheb p q h
      · exfalso; exact hpS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q), h, rfl⟩))
      · exfalso; exact hqS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q, p), h, rfl⟩))
    have hlocZ : ∀ (i : mz) (p q : Fin L × Fin L),
        p ∉ S_cross → q ∉ S_cross → C.HZ i p ≠ 0 → C.HZ i q ≠ 0 →
        p.1.val - q.1.val ≤ r ∧ q.1.val - p.1.val ≤ r ∧
        p.2.val - q.2.val ≤ r ∧ q.2.val - p.2.val ≤ r := by
      intro i p q hpS hqS hp hq
      rcases hemb.2 i p q hp hq with h | h | h
      · exact hcheb p q h
      · exfalso; exact hpS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q), h, rfl⟩))
      · exfalso; exact hqS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q, p), h, rfl⟩))
    have hnat : cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card :=
      c4_bpt_nonplanar_raw L r d L_edges.card hr C S_cross hScross hsmallZ hsmallX hlocX hlocZ
    refine ⟨hnat, ?_, ?_⟩
    · have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hreal : ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ≤
          20 * ((r : ℕ) : ℝ) ^ 2 * ((L * L : ℕ) : ℝ) +
            2 * ((d : ℕ) : ℝ) * ((L_edges.card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hmul : ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ≤
          (20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
            2 * ((L_edges.card : ℕ) : ℝ)) * ((d : ℕ) : ℝ) := by
        have hdiv : (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) * ((d : ℕ) : ℝ) = ((L * L : ℕ) : ℝ) :=
          div_mul_cancel₀ _ (ne_of_gt hdpos)
        calc ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ)
            ≤ 20 * ((r : ℕ) : ℝ) ^ 2 * ((L * L : ℕ) : ℝ) +
                2 * ((d : ℕ) : ℝ) * ((L_edges.card : ℕ) : ℝ) := hreal
          _ = 20 * ((r : ℕ) : ℝ) ^ 2 * ((((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) * ((d : ℕ) : ℝ)) +
                2 * ((d : ℕ) : ℝ) * ((L_edges.card : ℕ) : ℝ) := by rw [hdiv]
          _ = (20 * ((r : ℕ) : ℝ) ^ 2 * (((L * L : ℕ) : ℝ) / ((d : ℕ) : ℝ)) +
                2 * ((L_edges.card : ℕ) : ℝ)) * ((d : ℕ) : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hdpos
    · intro hlt
      constructor
      · by_contra hzero
        have he0 : L_edges.card = 0 := by omega
        rw [he0] at hnat
        omega
      · omega

lemma c7_simplex_eval_card (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ZMod 2) (ha : a ≠ 0) :
    (Finset.univ.filter (fun x : Fin (2 ^ r) =>
      (∑ i : Fin r, (if x.val.testBit i.val then (1 : ZMod 2) else 0) * a i) ≠ 0)).card =
    2 ^ (r - 1) := by
  have hex : ∃ i₀ : Fin r, a i₀ ≠ 0 := by
    by_contra hall
    exact ha (funext fun i => by_contra fun hi => hall ⟨i, hi⟩)
  obtain ⟨i₀, hi₀⟩ := hex
  have ha1 : a i₀ = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (a i₀) hi₀
  let f : Fin (2 ^ r) → ZMod 2 :=
    fun x => ∑ i : Fin r, (if x.val.testBit i.val then (1 : ZMod 2) else 0) * a i
  have hlt : ∀ x : Fin (2 ^ r), x.val ^^^ 2 ^ i₀.val < 2 ^ r := fun x =>
    Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by omega) i₀.isLt)
  let g : Fin (2 ^ r) → Fin (2 ^ r) := fun x => ⟨x.val ^^^ 2 ^ i₀.val, hlt x⟩
  have hg_inv : ∀ x : Fin (2 ^ r), g (g x) = x := by
    intro x
    apply Fin.ext
    simp only [g, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hfg : ∀ x : Fin (2 ^ r), f (g x) = f x + 1 := by
    intro x
    have hdiff : f (g x) + f x = 1 := by
      simp only [f, g, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin r,
          (if (x.val ^^^ 2 ^ i₀.val).testBit i.val then (1 : ZMod 2) else 0) * a i +
          (if x.val.testBit i.val then (1 : ZMod 2) else 0) * a i =
          if i = i₀ then 1 else 0 := by
        intro i
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, decide_true, ha1, mul_one]
          cases x.val.testBit i.val <;> decide
        · have hne : i₀.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp only [hne, decide_false, hi, ↓reduceIte]
          cases hbit : x.val.testBit i.val
          · simp
          · simp only [Bool.xor_false, ↓reduceIte, one_mul]
            exact (by decide : ∀ z : ZMod 2, z + z = 0) (a i)
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    calc f (g x) = f (g x) + (f x + f x) := by rw [h2, add_zero]
      _ = (f (g x) + f x) + f x := (add_assoc _ _ _).symm
      _ = 1 + f x := by rw [hdiff]
      _ = f x + 1 := add_comm _ _
  let S₁ := Finset.univ.filter (fun x : Fin (2 ^ r) => f x ≠ 0)
  let S₀ := Finset.univ.filter (fun x : Fin (2 ^ r) => f x = 0)
  have hcard_eq : S₁.card = S₀.card := by
    apply Finset.card_bij (fun x _ => g x)
    · intro x hx
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hfg x]
      have hx1 : f x = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (f x) hx
      rw [hx1]
      decide
    · intro x _ y _ hxy
      have := congrArg g hxy
      rwa [hg_inv, hg_inv] at this
    · intro y hy
      refine ⟨g y, ?_, hg_inv y⟩
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hfg y, hy, zero_add]
      decide
  have hsum : S₁.card + S₀.card = 2 ^ r := by
    have hdisj : Disjoint S₁ S₀ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx0
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx0
      exact hx1 hx0
    have hunion : S₁ ∪ S₀ = Finset.univ := by
      ext x
      simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq (f x) 0
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ k => simp [Nat.pow_succ, mul_comm]
  change S₁.card = 2 ^ (r - 1)
  omega

lemma c7_simplexH_transpose_ker_eq_bot (r : ℕ) :
    binKer (simplexH r).transpose = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  funext x
  have h : ((simplexH r).transpose.mulVec y) (Sum.inr x) = 0 := congrFun hy (Sum.inr x)
  simpa [simplexH, binHoriz, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using h

lemma c7_simplexH_classicalDim (r : ℕ) :
    classicalDim (simplexH r) = r := by
  have h := (c7_finrank_of_binKer_transpose_eq_bot (simplexH r)
    (c7_simplexH_transpose_ker_eq_bot r)).2
  rw [Fintype.card_sum, Fintype.card_fin] at h
  change Module.finrank (ZMod 2) (binKer (simplexH r)) = r
  omega

lemma c6_finrank_of_binKer_transpose_eq_bot {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (h : binKer H.transpose = ⊥) :
    Module.finrank (ZMod 2) (binRowSpace H) = Fintype.card m ∧
    Module.finrank (ZMod 2) (binKer H) + Fintype.card m = Fintype.card n := by
  have hrow : Module.finrank (ZMod 2) (binRowSpace H) = Fintype.card m :=
    c6_pi_finrank_range_of_ker_eq_bot H.transpose.mulVecLin h
  have hdot := c6_finrank_dotOrth_add (binRowSpace H)
  rw [← c6_binKer_eq_dotOrth_binRowSpace H, hrow] at hdot
  exact ⟨hrow, hdot⟩

lemma c6_hgp_kunneth_raw {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (h1 : binKer H₁.transpose = ⊥) (h2 : binKer H₂.transpose = ⊥) :
    Module.finrank (ZMod 2) (binKer (hgpHZ H₁ H₂)) -
      Module.finrank (ZMod 2) (binRowSpace (hgpHX H₁ H₂)) =
    Module.finrank (ZMod 2) (binKer H₁) * Module.finrank (ZMod 2) (binKer H₂) := by
  have h1p := c6_finrank_of_binKer_transpose_eq_bot H₁ h1
  have h2p := c6_finrank_of_binKer_transpose_eq_bot H₂ h2
  have hXp := c6_finrank_of_binKer_transpose_eq_bot (hgpHX H₁ H₂)
    (c6_binKer_hgpHX_transpose_eq_bot H₁ H₂ h2)
  have hZp := c6_finrank_of_binKer_transpose_eq_bot (hgpHZ H₁ H₂)
    (c6_binKer_hgpHZ_transpose_eq_bot H₁ H₂ h1)
  simp only [Fintype.card_sum, Fintype.card_prod] at hXp hZp
  have hmul : (Module.finrank (ZMod 2) (binKer H₁) + Fintype.card m₁) *
      (Module.finrank (ZMod 2) (binKer H₂) + Fintype.card m₂) =
      Fintype.card n₁ * Fintype.card n₂ := by
    rw [h1p.2, h2p.2]
  have hmul1 : Fintype.card m₁ * (Module.finrank (ZMod 2) (binKer H₂) + Fintype.card m₂) =
      Fintype.card m₁ * Fintype.card n₂ := by
    rw [h2p.2]
  have hmul2 : (Module.finrank (ZMod 2) (binKer H₁) + Fintype.card m₁) * Fintype.card m₂ =
      Fintype.card n₁ * Fintype.card m₂ := by
    rw [h1p.2]
  have hadd : Module.finrank (ZMod 2) (binKer (hgpHZ H₁ H₂)) =
      Module.finrank (ZMod 2) (binKer H₁) * Module.finrank (ZMod 2) (binKer H₂) +
        Module.finrank (ZMod 2) (binRowSpace (hgpHX H₁ H₂)) := by
    linarith [hZp.2, hXp.1, hmul, hmul1, hmul2]
  omega

def c7_cleanSubspace {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) : Submodule (ZMod 2) (n → ZMod 2) where
  carrier := {v | v ∈ binKer C.HZ ∧ ∀ j ∈ A, v j = 0}
  add_mem' := fun {u v} hu hv =>
    ⟨(binKer C.HZ).add_mem hu.1 hv.1, fun j hj => by
      change u j + v j = 0
      rw [hu.2 j hj, hv.2 j hj, add_zero]⟩
  zero_mem' := ⟨(binKer C.HZ).zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c {v} hv =>
    ⟨(binKer C.HZ).smul_mem c hv.1, fun j hj => by
      change c * v j = 0
      rw [hv.2 j hj, mul_zero]⟩

lemma c7_cleanSubspace_sup {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hA : ∀ v ∈ binKer C.HX, (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ) :
    c7_cleanSubspace C A ⊔ binRowSpace C.HX = binKer C.HZ := by
  apply le_antisymm
  · exact sup_le (fun _ hv => hv.1) (c7_binRowSpace_HX_le_binKer_HZ C)
  · intro v hv
    obtain ⟨s, hs, hclean⟩ := c6_bpt_cleaning_X_raw C A hA v hv
    have hvs : v + s ∈ c7_cleanSubspace C A :=
      ⟨Submodule.add_mem _ hv (c7_binRowSpace_HX_le_binKer_HZ C hs), hclean⟩
    have heq : (v + s) + (-s) = v := by abel
    rw [← heq]
    exact Submodule.add_mem_sup hvs (Submodule.neg_mem _ hs)

def c7_bpt_restrict {n : Type*} (C_sep : Finset n) :
    (n → ZMod 2) →ₗ[ZMod 2] ({ j // j ∈ C_sep } → ZMod 2) where
  toFun v j := v j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma c7_finrank_comap_subtype_eq_inf {n : Type*} [Fintype n]
    (S T : Submodule (ZMod 2) (n → ZMod 2)) :
    Module.finrank (ZMod 2) ↥(T.comap S.subtype) = Module.finrank (ZMod 2) ↥(S ⊓ T) := by
  have h2 : Module.finrank (ZMod 2) ↥(T.comap S.subtype) =
      Module.finrank (ZMod 2) ↥((T.comap S.subtype).map S.subtype) :=
    (Submodule.finrank_map_subtype_eq S _).symm
  have h3 : (T.comap S.subtype).map S.subtype = S ⊓ T := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨y, hyS⟩, hyT, hxy⟩ => hxy ▸ ⟨hyS, hyT⟩, fun ⟨hxS, hxT⟩ => ⟨⟨x, hxS⟩, hxT, rfl⟩⟩
  rw [h2, h3]

lemma c7_simplexH_mulVec_inr (r : ℕ) (v : Fin r ⊕ SimplexExtraIdx r → ZMod 2)
    (hv : v ∈ binKer (simplexH r)) (x : SimplexExtraIdx r) :
    v (Sum.inr x) =
      ∑ i : Fin r, (if x.1.val.testBit i.val then (1 : ZMod 2) else 0) * v (Sum.inl i) := by
  have h0 : ((simplexH r).mulVec v) x = 0 := congrFun hv x
  have hsum : ((simplexH r).mulVec v) x =
      (∑ i : Fin r, (if x.1.val.testBit i.val then (1 : ZMod 2) else 0) * v (Sum.inl i)) +
        v (Sum.inr x) := by
    simp [simplexH, binHoriz, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Matrix.one_apply]
  rw [hsum] at h0
  have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact h2 _ _ h0

lemma c7_simplexH_hasClassicalDist (r : ℕ) (hr : 1 ≤ r) :
    ∀ v : Fin r ⊕ SimplexExtraIdx r → ZMod 2,
      v ∈ binKer (simplexH r) → v ≠ 0 → 2 ^ (r - 1) ≤ hammingWeight v := by
  intro v hv hne
  let a : Fin r → ZMod 2 := fun i => v (Sum.inl i)
  let f : Fin (2 ^ r) → ZMod 2 :=
    fun x => ∑ i : Fin r, (if x.val.testBit i.val then (1 : ZMod 2) else 0) * a i
  have ha : a ≠ 0 := by
    intro ha0
    apply hne
    funext q
    cases q with
    | inl i => exact congrFun ha0 i
    | inr x =>
      rw [c7_simplexH_mulVec_inr r v hv x]
      apply Finset.sum_eq_zero
      intro i _
      have hi : v (Sum.inl i) = 0 := congrFun ha0 i
      rw [hi, mul_zero]
  have hcard := c7_simplex_eval_card r hr a ha
  rw [← hcard]
  have hf0 : f ⟨0, Nat.two_pow_pos r⟩ = 0 := by
    simp only [f, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have hpow_eval : ∀ (i : Fin r), f ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ = a i := by
    intro i
    simp only [f]
    have hterm : ∀ j : Fin r,
        (if (2 ^ i.val).testBit j.val then (1 : ZMod 2) else 0) * a j =
        if j = i then a i else 0 := by
      intro j
      rw [Nat.testBit_two_pow]
      by_cases hji : j = i
      · subst hji; simp
      · have hne' : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [hne', hji]
    simp [hterm]
  classical
  let φ : Fin (2 ^ r) → Fin r ⊕ SimplexExtraIdx r := fun x =>
    if h : ∃ i : Fin r, x.val = 2 ^ i.val then Sum.inl h.choose
    else if hx : x.val ≠ 0 then Sum.inr ⟨x, by
      refine ⟨?_, ?_⟩
      · simp only [ne_eq]; omega
      · intro i hi; exact h ⟨i, hi⟩⟩
    else Sum.inl ⟨0, hr⟩
  apply Finset.card_le_card_of_injOn φ
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change v (φ x) ≠ 0
    have hfx : f x ≠ 0 := hx
    have hx0 : x.val ≠ 0 := by
      intro h0
      have hx_eq : x = ⟨0, Nat.two_pow_pos r⟩ := Fin.ext h0
      rw [hx_eq] at hfx
      exact hfx hf0
    by_cases h : ∃ i : Fin r, x.val = 2 ^ i.val
    · dsimp only [φ]
      rw [dif_pos h]
      have hxe : x = ⟨2 ^ h.choose.val, Nat.pow_lt_pow_right (by omega) h.choose.isLt⟩ :=
        Fin.ext h.choose_spec
      rw [hxe, hpow_eval h.choose] at hfx
      exact hfx
    · dsimp only [φ]
      rw [dif_neg h, dif_pos hx0]
      rw [c7_simplexH_mulVec_inr r v hv]
      exact hx
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hfx : f x ≠ 0 := hx
    have hfy : f y ≠ 0 := hy
    have hx0 : x.val ≠ 0 := by
      intro h0
      have hx_eq : x = ⟨0, Nat.two_pow_pos r⟩ := Fin.ext h0
      rw [hx_eq] at hfx
      exact hfx hf0
    have hy0 : y.val ≠ 0 := by
      intro h0
      have hy_eq : y = ⟨0, Nat.two_pow_pos r⟩ := Fin.ext h0
      rw [hy_eq] at hfy
      exact hfy hf0
    by_cases hxp : ∃ i : Fin r, x.val = 2 ^ i.val <;> by_cases hyp : ∃ i : Fin r, y.val = 2 ^ i.val
    · dsimp only [φ] at hxy
      rw [dif_pos hxp, dif_pos hyp] at hxy
      have hi : hxp.choose = hyp.choose := Sum.inl.inj hxy
      exact Fin.ext (by rw [hxp.choose_spec, hyp.choose_spec, hi])
    · dsimp only [φ] at hxy
      rw [dif_pos hxp, dif_neg hyp, dif_pos hy0] at hxy
      exact nomatch hxy
    · dsimp only [φ] at hxy
      rw [dif_neg hxp, dif_pos hx0, dif_pos hyp] at hxy
      exact nomatch hxy
    · dsimp only [φ] at hxy
      rw [dif_neg hxp, dif_pos hx0, dif_neg hyp, dif_pos hy0] at hxy
      exact congrArg Subtype.val (Sum.inr.inj hxy)

lemma c7_bpt_restrict_inf_ker_le {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B C_sep : Finset n)
    (hcov : A ∪ B ∪ C_sep = Finset.univ)
    (hB : ∀ v ∈ binKer C.HZ, (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HX) :
    c7_cleanSubspace C A ⊓ (c7_bpt_restrict C_sep).ker ≤ binRowSpace C.HX := by
  intro v hv
  have hvS : v ∈ c7_cleanSubspace C A := hv.1
  have hvK : c7_bpt_restrict C_sep v = 0 := hv.2
  show v ∈ binRowSpace C.HX
  apply (c6_dotProduct_mem_binRowSpace_iff C.HX v).mp
  intro u hu
  obtain ⟨s, hs, hcleanB⟩ := c6_bpt_cleaning_Z_raw C B hB u hu
  have h1 : dotProduct v (u + s) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hmem : j ∈ A ∪ B ∪ C_sep := by rw [hcov]; exact Finset.mem_univ j
    rcases Finset.mem_union.mp hmem with hAB | hC
    · rcases Finset.mem_union.mp hAB with hjA | hjB
      · rw [hvS.2 j hjA, zero_mul]
      · rw [hcleanB j hjB, mul_zero]
    · have hjC : v j = 0 := congrFun hvK ⟨j, hC⟩
      rw [hjC, zero_mul]
  have h2 : dotProduct v s = 0 := by
    rw [dotProduct_comm]
    exact (c6_dotProduct_mem_binRowSpace_iff C.HZ s).mpr hs v hvS.1
  rw [dotProduct_add, h2, add_zero] at h1
  exact h1

lemma c7_isZCorrectable_to_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) (hA : IsZCorrectable C A) :
    ∀ v ∈ binKer C.HZ, (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HX := by
  intro v hv hsupp
  apply hA v hv
  intro j hj
  by_contra hjA
  exact (Finset.mem_filter.mp hj).2 (hsupp j hjA)

lemma c7_isZCorrectable_of_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hraw : ∀ v ∈ binKer C.HZ, (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HX) :
    IsZCorrectable C A := by
  intro v hv hsupp
  apply hraw v hv
  intro j hjA
  by_contra hvj
  exact hjA (hsupp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩))

lemma c7_isXCorrectable_to_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) (hA : IsXCorrectable C A) :
    ∀ v ∈ binKer C.HX, (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ := by
  intro v hv hsupp
  apply hA v hv
  intro j hj
  by_contra hjA
  exact (Finset.mem_filter.mp hj).2 (hsupp j hjA)

lemma c7_isXCorrectable_of_raw {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hraw : ∀ v ∈ binKer C.HX, (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ) :
    IsXCorrectable C A := by
  intro v hv hsupp
  apply hraw v hv
  intro j hjA
  by_contra hvj
  exact hjA (hsupp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩))

lemma c7_logicalSupportDimZ_eq_zero {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) (hA : IsZCorrectable C A) :
    logicalSupportDimZ C A = 0 := by
  have heq : binKer C.HZ ⊓ supportedSubspace A = binRowSpace C.HX ⊓ supportedSubspace A := by
    apply le_antisymm
    · intro v hv
      exact ⟨c7_isZCorrectable_to_raw C A hA v hv.1 (fun j hjA => hv.2 j hjA), hv.2⟩
    · exact inf_le_inf_right (supportedSubspace A) (c7_binRowSpace_HX_le_binKer_HZ C)
  unfold logicalSupportDimZ
  rw [heq, Nat.sub_self]

lemma c7_logicalSupportDimX_eq_zero {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) (hA : IsXCorrectable C A) :
    logicalSupportDimX C A = 0 := by
  have heq : binKer C.HX ⊓ supportedSubspace A = binRowSpace C.HZ ⊓ supportedSubspace A := by
    apply le_antisymm
    · intro v hv
      exact ⟨c7_isXCorrectable_to_raw C A hA v hv.1 (fun j hjA => hv.2 j hjA), hv.2⟩
    · exact inf_le_inf_right (supportedSubspace A) (c7_binRowSpace_HZ_le_binKer_HX C)
  unfold logicalSupportDimX
  rw [heq, Nat.sub_self]

lemma c7_simplexH_card_le (r : ℕ) : Fintype.card (SimplexHGPQubits r) ≤ 2 * 4 ^ r := by
  have h1 : Fintype.card (Fin r ⊕ SimplexExtraIdx r) ≤ 2 ^ r := by
    let ψ : Fin r ⊕ SimplexExtraIdx r → Fin (2 ^ r) := fun q =>
      match q with
      | Sum.inl i => ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩
      | Sum.inr x => x.1
    have hinj : Function.Injective ψ := by
      intro q₁ q₂ hq
      cases q₁ with
      | inl i =>
        cases q₂ with
        | inl j =>
          have hpow : 2 ^ i.val = 2 ^ j.val := congrArg Fin.val hq
          have hij : i.val = j.val := Nat.pow_right_injective (by omega) hpow
          exact congrArg Sum.inl (Fin.ext hij)
        | inr y =>
          exact absurd (congrArg Fin.val hq).symm (y.2.2 i)
      | inr x =>
        cases q₂ with
        | inl j =>
          exact absurd (congrArg Fin.val hq) (x.2.2 j)
        | inr y =>
          exact congrArg Sum.inr (Subtype.ext hq)
    calc Fintype.card (Fin r ⊕ SimplexExtraIdx r)
        ≤ Fintype.card (Fin (2 ^ r)) := Fintype.card_le_of_injective ψ hinj
      _ = 2 ^ r := Fintype.card_fin (2 ^ r)
  have h2 : Fintype.card (SimplexExtraIdx r) ≤ 2 ^ r := by
    calc Fintype.card (SimplexExtraIdx r)
        ≤ Fintype.card (Fin (2 ^ r)) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = 2 ^ r := Fintype.card_fin (2 ^ r)
  have hq : Fintype.card (SimplexHGPQubits r) =
      Fintype.card (Fin r ⊕ SimplexExtraIdx r) * Fintype.card (Fin r ⊕ SimplexExtraIdx r) +
      Fintype.card (SimplexExtraIdx r) * Fintype.card (SimplexExtraIdx r) := by
    unfold SimplexHGPQubits
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  have h4 : 2 ^ r * 2 ^ r = 4 ^ r := by
    rw [← mul_pow]
    norm_num
  have hm1 : Fintype.card (Fin r ⊕ SimplexExtraIdx r) * Fintype.card (Fin r ⊕ SimplexExtraIdx r) ≤
      2 ^ r * 2 ^ r := Nat.mul_le_mul h1 h1
  have hm2 : Fintype.card (SimplexExtraIdx r) * Fintype.card (SimplexExtraIdx r) ≤
      2 ^ r * 2 ^ r := Nat.mul_le_mul h2 h2
  omega

lemma c7_hasClassicalDist_to_raw {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (d : ℕ) (hd : HasClassicalDist H d) :
    ∀ w : n → ZMod 2, H.mulVec w = 0 →
      (Finset.univ.filter (fun j => w j ≠ 0)).card < d → w = 0 := by
  intro w hw hlt
  by_contra hne
  have hge := hd w hw hne
  unfold hammingWeight at hge
  omega

lemma c8_small_correctable {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (d : ℕ) (A : Finset n)
    (hd : HasDistanceAtLeast C d) (hA : A.card < d) :
    IsCorrectable C A := by
  refine ⟨c7_isZCorrectable_of_raw C A ?_, c7_isXCorrectable_of_raw C A ?_⟩
  · intro v hv hsupp
    by_contra hnot
    have hle : d ≤ hammingWeight v := hd.1 v hv hnot
    have hsub : Finset.univ.filter (fun j => v j ≠ 0) ⊆ A := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnotA
      exact hj (hsupp j hnotA)
    have hcard : hammingWeight v ≤ A.card := Finset.card_le_card hsub
    omega
  · intro v hv hsupp
    by_contra hnot
    have hle : d ≤ hammingWeight v := hd.2 v hv hnot
    have hsub : Finset.univ.filter (fun j => v j ≠ 0) ⊆ A := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnotA
      exact hj (hsupp j hnotA)
    have hcard : hammingWeight v ≤ A.card := Finset.card_le_card hsub
    omega

lemma c8_bpt_disjoint_union {n mx mz ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    [Fintype ι] [DecidableEq ι]
    (C : CSSCode n mx mz) (parts : ι → Finset n)
    (hdisj : ∀ r s : ι, r ≠ s → Disjoint (parts r) (parts s))
    (hcorr : ∀ r : ι, IsCorrectable C (parts r))
    (hX : ∀ (i : mx) (r s : ι), r ≠ s →
      ¬ ((∃ j ∈ parts r, C.HX i j ≠ 0) ∧ (∃ j ∈ parts s, C.HX i j ≠ 0)))
    (hZ : ∀ (i : mz) (r s : ι), r ≠ s →
      ¬ ((∃ j ∈ parts r, C.HZ i j ≠ 0) ∧ (∃ j ∈ parts s, C.HZ i j ≠ 0))) :
    IsCorrectable C (Finset.univ.biUnion parts) := by
  refine ⟨c7_isZCorrectable_of_raw C _ ?_, c7_isXCorrectable_of_raw C _ ?_⟩
  · intro v hv hsupp
    let vr : ι → (n → ZMod 2) := fun r j => if j ∈ parts r then v j else 0
    have hsum : v = ∑ r : ι, vr r := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : ∃ r : ι, j ∈ parts r
      · rcases hj with ⟨r0, hr0⟩
        rw [Finset.sum_eq_single r0]
        · simp only [vr, hr0, ↓reduceIte]
        · intro r _ hne
          have hnot : j ∉ parts r := fun hr => Finset.disjoint_left.mp (hdisj r0 r hne.symm) hr0 hr
          simp only [vr, hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ r0) h
      · push Not at hj
        have hnotU : j ∉ Finset.univ.biUnion parts := by
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
          exact hj
        rw [hsupp j hnotU]
        symm
        apply Finset.sum_eq_zero
        intro r _
        simp only [vr, hj r, ↓reduceIte]
    rw [hsum]
    apply Submodule.sum_mem
    intro r _
    refine c7_isZCorrectable_to_raw C (parts r) (hcorr r).1 (vr r) ?_ ?_
    · change C.HZ.mulVec (vr r) = 0
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases htouch : ∃ j0 ∈ parts r, C.HZ i j0 ≠ 0
      · have hrow : (∑ j : n, C.HZ i j * vr r j) = ∑ j : n, C.HZ i j * v j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hjr : j ∈ parts r
          · simp only [vr, hjr, ↓reduceIte]
          · simp only [vr, hjr, ↓reduceIte, mul_zero]
            by_cases hjs : ∃ s : ι, j ∈ parts s
            · rcases hjs with ⟨s, hs⟩
              have hne : r ≠ s := fun heq => hjr (heq ▸ hs)
              have hzero : C.HZ i j = 0 := by
                by_contra hne0
                exact hZ i r s hne ⟨htouch, ⟨j, hs, hne0⟩⟩
              rw [hzero, zero_mul]
            · push Not at hjs
              have hnotU : j ∉ Finset.univ.biUnion parts := by
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
                exact hjs
              rw [hsupp j hnotU, mul_zero]
        rw [hrow]
        exact congrFun hv i
      · push Not at htouch
        apply Finset.sum_eq_zero
        intro j _
        by_cases hjr : j ∈ parts r
        · simp only [htouch j hjr, zero_mul]
        · simp only [vr, hjr, ↓reduceIte, mul_zero]
    · intro j hj
      simp only [vr, hj, ↓reduceIte]
  · intro v hv hsupp
    let vr : ι → (n → ZMod 2) := fun r j => if j ∈ parts r then v j else 0
    have hsum : v = ∑ r : ι, vr r := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : ∃ r : ι, j ∈ parts r
      · rcases hj with ⟨r0, hr0⟩
        rw [Finset.sum_eq_single r0]
        · simp only [vr, hr0, ↓reduceIte]
        · intro r _ hne
          have hnot : j ∉ parts r := fun hr => Finset.disjoint_left.mp (hdisj r0 r hne.symm) hr0 hr
          simp only [vr, hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ r0) h
      · push Not at hj
        have hnotU : j ∉ Finset.univ.biUnion parts := by
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
          exact hj
        rw [hsupp j hnotU]
        symm
        apply Finset.sum_eq_zero
        intro r _
        simp only [vr, hj r, ↓reduceIte]
    rw [hsum]
    apply Submodule.sum_mem
    intro r _
    refine c7_isXCorrectable_to_raw C (parts r) (hcorr r).2 (vr r) ?_ ?_
    · change C.HX.mulVec (vr r) = 0
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases htouch : ∃ j0 ∈ parts r, C.HX i j0 ≠ 0
      · have hrow : (∑ j : n, C.HX i j * vr r j) = ∑ j : n, C.HX i j * v j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hjr : j ∈ parts r
          · simp only [vr, hjr, ↓reduceIte]
          · simp only [vr, hjr, ↓reduceIte, mul_zero]
            by_cases hjs : ∃ s : ι, j ∈ parts s
            · rcases hjs with ⟨s, hs⟩
              have hne : r ≠ s := fun heq => hjr (heq ▸ hs)
              have hzero : C.HX i j = 0 := by
                by_contra hne0
                exact hX i r s hne ⟨htouch, ⟨j, hs, hne0⟩⟩
              rw [hzero, zero_mul]
            · push Not at hjs
              have hnotU : j ∉ Finset.univ.biUnion parts := by
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
                exact hjs
              rw [hsupp j hnotU, mul_zero]
        rw [hrow]
        exact congrFun hv i
      · push Not at htouch
        apply Finset.sum_eq_zero
        intro j _
        by_cases hjr : j ∈ parts r
        · simp only [htouch j hjr, zero_mul]
        · simp only [vr, hjr, ↓reduceIte, mul_zero]
    · intro j hj
      simp only [vr, hj, ↓reduceIte]

lemma c8_bpt_shielding {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B : Finset n)
    (_hdisj : Disjoint A B)
    (hA : IsCorrectable C A) (hB : IsCorrectable C B)
    (hshieldX : ∀ (i : mx), (∃ j ∈ A, C.HX i j ≠ 0) → ∀ j, C.HX i j ≠ 0 → j ∈ A ∪ B)
    (hshieldZ : ∀ (i : mz), (∃ j ∈ A, C.HZ i j ≠ 0) → ∀ j, C.HZ i j ≠ 0 → j ∈ A ∪ B) :
    IsCorrectable C (A ∪ B) := by
  refine ⟨c7_isZCorrectable_of_raw C (A ∪ B) ?_, c7_isXCorrectable_of_raw C (A ∪ B) ?_⟩
  · intro v hv hsupp
    exact c5_bpt_expansion_Z_raw C A B
      (fun u hu => c6_bpt_cleaning_X_raw C A (c7_isXCorrectable_to_raw C A hA.2) u hu)
      (c7_isZCorrectable_to_raw C B hB.1)
      (fun i j₁ j₂ hj₁ h1 h2 => hshieldX i ⟨j₁, hj₁, h1⟩ j₂ h2)
      v hv hsupp
  · intro v hv hsupp
    exact c5_bpt_expansion_X_raw C A B
      (fun u hu => c6_bpt_cleaning_Z_raw C A (c7_isZCorrectable_to_raw C A hA.1) u hu)
      (c7_isXCorrectable_to_raw C B hB.2)
      (fun i j₁ j₂ hj₁ h1 h2 => hshieldZ i ⟨j₁, hj₁, h1⟩ j₂ h2)
      v hv hsupp

lemma c8_hgpHX_inl {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (i₁ i₁' : n₁) (k₂ : m₂) (j₂ : n₂) :
    hgpHX H₁ H₂ (i₁, k₂) (Sum.inl (i₁', j₂)) = (if i₁ = i₁' then 1 else 0) * H₂ k₂ j₂ := by
  simp [hgpHX, binHoriz, binKron, Matrix.one_apply]

lemma c8_hgpHX_inr {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (i₁ : n₁) (k₁ : m₁) (k₂ k₂' : m₂) :
    hgpHX H₁ H₂ (i₁, k₂) (Sum.inr (k₁, k₂')) = H₁ k₁ i₁ * (if k₂ = k₂' then 1 else 0) := by
  simp [hgpHX, binHoriz, binKron, Matrix.one_apply, Matrix.transpose_apply]

lemma c8_hgpHZ_inl {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (k₁ : m₁) (i₁ : n₁) (j₂ j₂' : n₂) :
    hgpHZ H₁ H₂ (k₁, j₂) (Sum.inl (i₁, j₂')) = H₁ k₁ i₁ * (if j₂ = j₂' then 1 else 0) := by
  simp [hgpHZ, binHoriz, binKron, Matrix.one_apply]

lemma c8_hgpHZ_inr {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (k₁ k₁' : m₁) (j₂ : n₂) (k₂ : m₂) :
    hgpHZ H₁ H₂ (k₁, j₂) (Sum.inr (k₁', k₂)) = (if k₁ = k₁' then 1 else 0) * H₂ k₂ j₂ := by
  simp [hgpHZ, binHoriz, binKron, Matrix.one_apply, Matrix.transpose_apply]

lemma c8_hgp_orth {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0 := by
  ext ⟨i₁, k₂⟩ ⟨k₁, j₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  have hL : (∑ i₁' : n₁, ∑ j₂' : n₂,
      hgpHX H₁ H₂ (i₁, k₂) (Sum.inl (i₁', j₂')) * hgpHZ H₁ H₂ (k₁, j₂) (Sum.inl (i₁', j₂'))) =
      H₂ k₂ j₂ * H₁ k₁ i₁ := by
    simp only [c8_hgpHX_inl, c8_hgpHZ_inl]
    rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single j₂]
      · simp only [↓reduceIte, mul_one]
      · intro j₂' _ hne; simp only [hne.symm, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₂) h
    · intro i₁' _ hne; apply Finset.sum_eq_zero; intro j₂' _; simp only [hne.symm, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  have hR : (∑ k₁' : m₁, ∑ k₂' : m₂,
      hgpHX H₁ H₂ (i₁, k₂) (Sum.inr (k₁', k₂')) * hgpHZ H₁ H₂ (k₁, j₂) (Sum.inr (k₁', k₂'))) =
      H₁ k₁ i₁ * H₂ k₂ j₂ := by
    simp only [c8_hgpHX_inr, c8_hgpHZ_inr]
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single k₂]
      · simp only [↓reduceIte, mul_one]
      · intro k₂' _ hne; simp only [hne.symm, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k₂) h
    · intro k₁' _ hne; apply Finset.sum_eq_zero; intro k₂' _; simp only [hne.symm, ↓reduceIte, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  rw [hL, hR, mul_comm (H₂ k₂ j₂)]
  exact CharTwo.add_self_eq_zero _

lemma c8_hgpHZ_mulVec_apply {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (v : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2) (k₁ : m₁) (j₂ : n₂) :
    (hgpHZ H₁ H₂).mulVec v (k₁, j₂) =
      (∑ i₁ : n₁, H₁ k₁ i₁ * v (Sum.inl (i₁, j₂))) +
      (∑ k₂ : m₂, H₂ k₂ j₂ * v (Sum.inr (k₁, k₂))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    c8_hgpHZ_inl, c8_hgpHZ_inr]
  congr 1
  · apply Finset.sum_congr rfl; intro i₁ _
    rw [Finset.sum_eq_single j₂]
    · simp only [↓reduceIte, mul_one]
    · intro j₂' _ hne; simp only [hne.symm, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j₂) h
  · rw [Finset.sum_eq_single k₁]
    · apply Finset.sum_congr rfl; intro k₂ _; simp only [↓reduceIte, one_mul]
    · intro k₁' _ hne; apply Finset.sum_eq_zero; intro k₂ _; simp only [hne.symm, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₁) h

lemma c8_hgpHX_transpose_mulVec_inl {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (A : n₁ × m₂ → ZMod 2) (i₁ : n₁) (j₂ : n₂) :
    (hgpHX H₁ H₂).transpose.mulVec A (Sum.inl (i₁, j₂)) =
      ∑ k₂ : m₂, H₂ k₂ j₂ * A (i₁, k₂) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type, c8_hgpHX_inl]
  rw [Finset.sum_eq_single i₁]
  · apply Finset.sum_congr rfl; intro k₂ _; simp only [↓reduceIte, one_mul]
  · intro i₁' _ hne; apply Finset.sum_eq_zero; intro k₂ _; simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i₁) h

lemma c8_hgpHX_transpose_mulVec_inr {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (A : n₁ × m₂ → ZMod 2) (k₁ : m₁) (k₂ : m₂) :
    (hgpHX H₁ H₂).transpose.mulVec A (Sum.inr (k₁, k₂)) =
      ∑ i₁ : n₁, H₁ k₁ i₁ * A (i₁, k₂) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type, c8_hgpHX_inr]
  apply Finset.sum_congr rfl; intro i₁ _
  rw [Finset.sum_eq_single k₂]
  · simp only [↓reduceIte, mul_one]
  · intro k₂' _ hne; simp only [hne, ↓reduceIte, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k₂) h

lemma c8_hgpHX_mulVec_apply {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (v : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2) (i₁ : n₁) (k₂ : m₂) :
    (hgpHX H₁ H₂).mulVec v (i₁, k₂) =
      (∑ j₂ : n₂, H₂ k₂ j₂ * v (Sum.inl (i₁, j₂))) +
      (∑ k₁ : m₁, H₁ k₁ i₁ * v (Sum.inr (k₁, k₂))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    c8_hgpHX_inl, c8_hgpHX_inr]
  congr 1
  · rw [Finset.sum_eq_single i₁]
    · apply Finset.sum_congr rfl; intro j₂ _; simp only [↓reduceIte, one_mul]
    · intro i₁' _ hne; apply Finset.sum_eq_zero; intro j₂ _; simp only [hne.symm, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  · apply Finset.sum_congr rfl; intro k₁ _
    rw [Finset.sum_eq_single k₂]
    · simp only [↓reduceIte, mul_one]
    · intro k₂' _ hne; simp only [hne.symm, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₂) h

lemma c8_hgpHZ_transpose_mulVec_inl {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (B : m₁ × n₂ → ZMod 2) (i₁ : n₁) (j₂ : n₂) :
    (hgpHZ H₁ H₂).transpose.mulVec B (Sum.inl (i₁, j₂)) =
      ∑ k₁ : m₁, H₁ k₁ i₁ * B (k₁, j₂) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type, c8_hgpHZ_inl]
  apply Finset.sum_congr rfl; intro k₁ _
  rw [Finset.sum_eq_single j₂]
  · simp only [↓reduceIte, mul_one]
  · intro j₂' _ hne; simp only [hne, ↓reduceIte, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j₂) h

lemma c8_hgpHZ_transpose_mulVec_inr {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (B : m₁ × n₂ → ZMod 2) (k₁ : m₁) (k₂ : m₂) :
    (hgpHZ H₁ H₂).transpose.mulVec B (Sum.inr (k₁, k₂)) =
      ∑ j₂ : n₂, H₂ k₂ j₂ * B (k₁, j₂) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type, c8_hgpHZ_inr]
  rw [Finset.sum_eq_single k₁]
  · apply Finset.sum_congr rfl; intro j₂ _; simp only [↓reduceIte, one_mul]
  · intro k₁' _ hne; apply Finset.sum_eq_zero; intro j₂ _; simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k₁) h

lemma c8_finrank_sub_le_of_restrict {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (S R K : Submodule F (n → F)) (C_sep : Finset n)
    (f : (n → F) →ₗ[F] ({ j // j ∈ C_sep } → F))
    (hsup : S ⊔ R = K) (hle : S ⊓ LinearMap.ker f ≤ R) :
    Module.finrank F K - Module.finrank F R ≤ C_sep.card := by
  have hdim_sup : Module.finrank F K + Module.finrank F ↥(S ⊓ R) =
      Module.finrank F S + Module.finrank F R := by
    rw [← hsup]
    exact c6_pi_finrank_sup_add_inf S R
  have hrk : Module.finrank F (LinearMap.range (f.comp S.subtype)) +
      Module.finrank F (LinearMap.ker (f.comp S.subtype)) =
      Module.finrank F S :=
    c6_finrank_range_add_finrank_ker (f.comp S.subtype)
  have hker_dim : Module.finrank F (LinearMap.ker (f.comp S.subtype)) =
      Module.finrank F ↥(S ⊓ LinearMap.ker f) := by
    rw [LinearMap.ker_comp]
    let e : ↥((LinearMap.ker f).comap S.subtype) ≃ₗ[F] ↥(S ⊓ LinearMap.ker f) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hker_le : Module.finrank F (LinearMap.ker (f.comp S.subtype)) ≤
      Module.finrank F ↥(S ⊓ R) := by
    rw [hker_dim]
    exact Submodule.finrank_mono (le_inf inf_le_left hle)
  have hrange : Module.finrank F (LinearMap.range (f.comp S.subtype)) ≤ C_sep.card := by
    have h1 : Module.finrank F (LinearMap.range (f.comp S.subtype)) ≤
        Module.finrank F ({ j // j ∈ C_sep } → F) := Submodule.finrank_le _
    have h2 : Module.finrank F ({ j // j ∈ C_sep } → F) = C_sep.card := by
      rw [Module.finrank_pi F]
      exact (Fintype.card_congr (Equiv.refl { j // j ∈ C_sep })).trans (Fintype.card_coe C_sep)
    omega
  omega

def c8_hgp_cssCode {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    CSSCode ((n₁ × n₂) ⊕ (m₁ × m₂)) (n₁ × m₂) (m₁ × n₂) where
  HX := hgpHX H₁ H₂
  HZ := hgpHZ H₁ H₂
  orth := c8_hgp_orth H₁ H₂

lemma c8_simplexHGP_scale (r : ℕ) (hr : 1 ≤ r) :
    r ^ 2 * Fintype.card (SimplexHGPQubits r) ≤ 8 * (r ^ 2 * (2 ^ (r - 1)) ^ 2) := by
  have hcard : Fintype.card (SimplexHGPQubits r) ≤ 2 * 4 ^ r := c7_simplexH_card_le r
  have hpow : 8 * (2 ^ (r - 1)) ^ 2 = 2 * 4 ^ r := by
    have hr1 : 2 * 2 ^ (r - 1) = 2 ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    have h4 : (2 ^ r) ^ 2 = 4 ^ r := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc 8 * (2 ^ (r - 1)) ^ 2 = 2 * (2 * 2 ^ (r - 1)) ^ 2 := by ring
      _ = 2 * (2 ^ r) ^ 2 := by rw [hr1]
      _ = 2 * 4 ^ r := by rw [h4]
  calc r ^ 2 * Fintype.card (SimplexHGPQubits r)
      ≤ r ^ 2 * (2 * 4 ^ r) := Nat.mul_le_mul_left (r ^ 2) hcard
    _ = r ^ 2 * (8 * (2 ^ (r - 1)) ^ 2) := by rw [← hpow]
    _ = 8 * (r ^ 2 * (2 ^ (r - 1)) ^ 2) := by ring

lemma c8_exists_leftInverse_of_ker_eq_bot {F m n : Type*} [Field F] [Fintype n]
    (H : Matrix m n F) (T : Submodule F (n → F))
    (hker : LinearMap.ker (H.mulVecLin.comp T.subtype) = ⊥) :
    ∃ L : (m → F) →ₗ[F] (n → F), ∀ w : n → F, w ∈ T → L (H.mulVec w) = w := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (H.mulVecLin.comp T.subtype) hker
  refine ⟨T.subtype.comp g, fun w hw => ?_⟩
  have h1 : g (H.mulVec w) = ⟨w, hw⟩ := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_subtype,
      Matrix.mulVecLin_apply] using LinearMap.congr_fun hg ⟨w, hw⟩
  simpa only [LinearMap.comp_apply, Submodule.coe_subtype] using congrArg Subtype.val h1

lemma c9_bpt_partition_bound {n mx mz : Type*} [Fintype n] [DecidableEq n]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B C_sep : Finset n)
    (hcov : A ∪ B ∪ C_sep = Finset.univ)
    (hA : IsXCorrectable C A) (hB : IsZCorrectable C B) :
    cssLogicalDimZ C ≤ C_sep.card := by
  have hA' : ∀ v ∈ binKer C.HX, (∀ j, j ∉ A → v j = 0) → v ∈ binRowSpace C.HZ := by
    intro v hv hsupp
    apply hA v hv
    intro j hj
    by_contra hjA
    exact (Finset.mem_filter.mp hj).2 (hsupp j hjA)
  have hB' : ∀ v ∈ binKer C.HZ, (∀ j, j ∉ B → v j = 0) → v ∈ binRowSpace C.HX := by
    intro v hv hsupp
    apply hB v hv
    intro j hj
    by_contra hjB
    exact (Finset.mem_filter.mp hj).2 (hsupp j hjB)
  have hsup : c7_cleanSubspace C A ⊔ binRowSpace C.HX = binKer C.HZ :=
    c7_cleanSubspace_sup C A hA'
  have hle : c7_cleanSubspace C A ⊓ LinearMap.ker (c7_bpt_restrict C_sep) ≤ binRowSpace C.HX :=
    c7_bpt_restrict_inf_ker_le C A B C_sep hcov hB'
  change Module.finrank (ZMod 2) ↥(binKer C.HZ) - Module.finrank (ZMod 2) ↥(binRowSpace C.HX) ≤ C_sep.card
  exact c8_finrank_sub_le_of_restrict (c7_cleanSubspace C A) (binRowSpace C.HX) (binKer C.HZ)
    C_sep (c7_bpt_restrict C_sep) hsup hle

lemma c9_zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hbb : b + b = 0 := by
    calc b + b = (2 : ZMod 2) * b := by ring
      _ = 0 * b := by rw [h2]
      _ = 0 := zero_mul b
  calc a = a + (b + b) := by rw [hbb, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = 0 + b := by rw [h]
    _ = b := by rw [zero_add]

lemma c9_leftInverse_of_hasClassicalDist {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (H : Matrix m n (ZMod 2)) (d : ℕ)
    (hd : HasClassicalDist H d) (S : Finset n) (hS : S.card < d) :
    ∃ L : (m → ZMod 2) →ₗ[ZMod 2] (n → ZMod 2),
      ∀ w ∈ supportedSubspace S, L (H.mulVec w) = w := by
  apply c8_exists_leftInverse_of_ker_eq_bot H (supportedSubspace S)
  rw [Submodule.eq_bot_iff]
  intro ⟨w, hw⟩ hker
  have hmul : H.mulVec w = 0 := hker
  have hsub : Finset.univ.filter (fun j => w j ≠ 0) ⊆ S := by
    intro j hj
    have hne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
    by_contra hjS
    exact hne (hw j hjS)
  have hlt : (Finset.univ.filter (fun j => w j ≠ 0)).card < d :=
    lt_of_le_of_lt (Finset.card_le_card hsub) hS
  have hw0 : w = 0 := c7_hasClassicalDist_to_raw H d hd w hmul hlt
  exact Subtype.ext hw0

lemma c9_hgp_hasZDistanceAtLeast {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) (d : ℕ)
    (hker₂ : binKer H₂.transpose = ⊥) (hdist₁ : HasClassicalDist H₁ d) :
    HasZDistanceAtLeast (c8_hgp_cssCode H₁ H₂) d := by
  intro v hv hv_not
  by_contra hlt
  replace hlt : hammingWeight v < d := Nat.lt_of_not_ge hlt
  let S₁ : Finset n₁ := Finset.univ.filter (fun r => ∃ c : n₂, v (Sum.inl (r, c)) ≠ 0)
  have hS₁_le : S₁.card ≤ hammingWeight v := by
    let F_inl : Finset (n₁ × n₂) := Finset.univ.filter (fun p => v (Sum.inl p) ≠ 0)
    have hsub1 : S₁ ⊆ F_inl.image Prod.fst := by
      intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨c, hc⟩
      exact Finset.mem_image.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
    have hsub2 : F_inl.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ Finset.univ.filter (fun p => v p ≠ 0) := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    calc S₁.card ≤ (F_inl.image Prod.fst).card := Finset.card_le_card hsub1
      _ ≤ F_inl.card := Finset.card_image_le
      _ = (F_inl.map ⟨Sum.inl, Sum.inl_injective⟩).card := (Finset.card_map _).symm
      _ ≤ (Finset.univ.filter (fun p => v p ≠ 0)).card := Finset.card_le_card hsub2
  have hS₁_lt : S₁.card < d := lt_of_le_of_lt hS₁_le hlt
  obtain ⟨L₁, hL₁⟩ := c9_leftInverse_of_hasClassicalDist H₁ d hdist₁ S₁ hS₁_lt
  let α : n₁ × m₂ → ZMod 2 := fun p => L₁ (fun k₁ => v (Sum.inr (k₁, p.2))) p.1
  have hmul0 : (hgpHZ H₁ H₂).mulVec v = 0 := hv
  have hinl : ∀ (i₁ : n₁) (j₂ : n₂),
      v (Sum.inl (i₁, j₂)) = (hgpHX H₁ H₂).transpose.mulVec α (Sum.inl (i₁, j₂)) := by
    intro i₁ j₂
    let w : n₁ → ZMod 2 := fun r => v (Sum.inl (r, j₂))
    have hw_supp : w ∈ supportedSubspace S₁ := by
      intro r hr
      by_contra hne
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₂, hne⟩⟩)
    have hHw : H₁.mulVec w = ∑ k₂ : m₂, H₂ k₂ j₂ • (fun k₁ => v (Sum.inr (k₁, k₂))) := by
      funext k₁
      have hz := congrFun hmul0 (k₁, j₂)
      rw [c8_hgpHZ_mulVec_apply] at hz
      have heq := c9_zmod2_eq_of_add_eq_zero hz
      change ∑ r : n₁, H₁ k₁ r * v (Sum.inl (r, j₂)) =
        (∑ k₂ : m₂, H₂ k₂ j₂ • (fun k₁ => v (Sum.inr (k₁, k₂)))) k₁
      rw [heq, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rfl
    have hLw := hL₁ w hw_supp
    rw [hHw, map_sum] at hLw
    have hpt : v (Sum.inl (i₁, j₂)) =
        ∑ k₂ : m₂, L₁ (H₂ k₂ j₂ • fun k₁ => v (Sum.inr (k₁, k₂))) i₁ := by
      have h1 := congrFun hLw i₁
      rw [Finset.sum_apply] at h1
      exact h1.symm
    rw [c8_hgpHX_transpose_mulVec_inl, hpt]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  have hinr : ∀ (k₁ : m₁) (k₂ : m₂),
      v (Sum.inr (k₁, k₂)) = (hgpHX H₁ H₂).transpose.mulVec α (Sum.inr (k₁, k₂)) := by
    intro k₁ k₂
    let e : m₂ → ZMod 2 := fun j => v (Sum.inr (k₁, j)) + ∑ i₁ : n₁, H₁ k₁ i₁ * α (i₁, j)
    have he_ker : e ∈ binKer H₂.transpose := by
      change H₂.transpose.mulVec e = 0
      funext j₂
      change ∑ j : m₂, H₂ j j₂ * (v (Sum.inr (k₁, j)) + ∑ i₁ : n₁, H₁ k₁ i₁ * α (i₁, j)) = 0
      have h1 : (∑ j : m₂, H₂ j j₂ * (v (Sum.inr (k₁, j)) + ∑ i₁ : n₁, H₁ k₁ i₁ * α (i₁, j))) =
          (∑ j : m₂, H₂ j j₂ * v (Sum.inr (k₁, j))) +
          (∑ j : m₂, H₂ j j₂ * ∑ i₁ : n₁, H₁ k₁ i₁ * α (i₁, j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => mul_add _ _ _
      have h2 : (∑ j : m₂, H₂ j j₂ * ∑ i₁ : n₁, H₁ k₁ i₁ * α (i₁, j)) =
          ∑ i₁ : n₁, H₁ k₁ i₁ * v (Sum.inl (i₁, j₂)) := by
        calc (∑ j : m₂, H₂ j j₂ * ∑ i₁ : n₁, H₁ k₁ i₁ * α (i₁, j))
            = ∑ j : m₂, ∑ i₁ : n₁, H₁ k₁ i₁ * (H₂ j j₂ * α (i₁, j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i₁ _ => by ring
          _ = ∑ i₁ : n₁, ∑ j : m₂, H₁ k₁ i₁ * (H₂ j j₂ * α (i₁, j)) := Finset.sum_comm
          _ = ∑ i₁ : n₁, H₁ k₁ i₁ * ∑ j : m₂, H₂ j j₂ * α (i₁, j) := by
              refine Finset.sum_congr rfl fun i₁ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ i₁ : n₁, H₁ k₁ i₁ * v (Sum.inl (i₁, j₂)) := by
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [hinl i₁ j₂, c8_hgpHX_transpose_mulVec_inl]
      rw [h1, h2, add_comm]
      have hz := congrFun hmul0 (k₁, j₂)
      rw [c8_hgpHZ_mulVec_apply] at hz
      exact hz
    rw [hker₂, Submodule.mem_bot] at he_ker
    have hek₂ : v (Sum.inr (k₁, k₂)) + ∑ i₁ : n₁, H₁ k₁ i₁ * α (i₁, k₂) = 0 := congrFun he_ker k₂
    rw [c8_hgpHX_transpose_mulVec_inr]
    exact c9_zmod2_eq_of_add_eq_zero hek₂
  apply hv_not
  refine ⟨α, ?_⟩
  funext x
  rcases x with ⟨i₁, j₂⟩ | ⟨k₁, k₂⟩
  · exact (hinl i₁ j₂).symm
  · exact (hinr k₁ k₂).symm

lemma c9_hgp_hasXDistanceAtLeast {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) (d : ℕ)
    (hker₁ : binKer H₁.transpose = ⊥) (hdist₂ : HasClassicalDist H₂ d) :
    HasXDistanceAtLeast (c8_hgp_cssCode H₁ H₂) d := by
  intro v hv hv_not
  by_contra hlt
  replace hlt : hammingWeight v < d := Nat.lt_of_not_ge hlt
  let S₂ : Finset n₂ := Finset.univ.filter (fun c => ∃ r : n₁, v (Sum.inl (r, c)) ≠ 0)
  have hS₂_le : S₂.card ≤ hammingWeight v := by
    let F_inl : Finset (n₁ × n₂) := Finset.univ.filter (fun p => v (Sum.inl p) ≠ 0)
    have hsub1 : S₂ ⊆ F_inl.image Prod.snd := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨r, hr⟩
      exact Finset.mem_image.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    have hsub2 : F_inl.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ Finset.univ.filter (fun p => v p ≠ 0) := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    calc S₂.card ≤ (F_inl.image Prod.snd).card := Finset.card_le_card hsub1
      _ ≤ F_inl.card := Finset.card_image_le
      _ = (F_inl.map ⟨Sum.inl, Sum.inl_injective⟩).card := (Finset.card_map _).symm
      _ ≤ (Finset.univ.filter (fun p => v p ≠ 0)).card := Finset.card_le_card hsub2
  have hS₂_lt : S₂.card < d := lt_of_le_of_lt hS₂_le hlt
  obtain ⟨L₂, hL₂⟩ := c9_leftInverse_of_hasClassicalDist H₂ d hdist₂ S₂ hS₂_lt
  let β : m₁ × n₂ → ZMod 2 := fun p => L₂ (fun k₂ => v (Sum.inr (p.1, k₂))) p.2
  have hmul0 : (hgpHX H₁ H₂).mulVec v = 0 := hv
  have hinl : ∀ (i₁ : n₁) (j₂ : n₂),
      v (Sum.inl (i₁, j₂)) = (hgpHZ H₁ H₂).transpose.mulVec β (Sum.inl (i₁, j₂)) := by
    intro i₁ j₂
    let w : n₂ → ZMod 2 := fun c => v (Sum.inl (i₁, c))
    have hw_supp : w ∈ supportedSubspace S₂ := by
      intro c hc
      by_contra hne
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₁, hne⟩⟩)
    have hHw : H₂.mulVec w = ∑ k₁ : m₁, H₁ k₁ i₁ • (fun k₂ => v (Sum.inr (k₁, k₂))) := by
      funext k₂
      have hx := congrFun hmul0 (i₁, k₂)
      rw [c8_hgpHX_mulVec_apply] at hx
      have heq := c9_zmod2_eq_of_add_eq_zero hx
      change ∑ c : n₂, H₂ k₂ c * v (Sum.inl (i₁, c)) =
        (∑ k₁ : m₁, H₁ k₁ i₁ • (fun k₂ => v (Sum.inr (k₁, k₂)))) k₂
      rw [heq, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rfl
    have hLw := hL₂ w hw_supp
    rw [hHw, map_sum] at hLw
    have hpt : v (Sum.inl (i₁, j₂)) =
        ∑ k₁ : m₁, L₂ (H₁ k₁ i₁ • fun k₂ => v (Sum.inr (k₁, k₂))) j₂ := by
      have h1 := congrFun hLw j₂
      rw [Finset.sum_apply] at h1
      exact h1.symm
    rw [c8_hgpHZ_transpose_mulVec_inl, hpt]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  have hinr : ∀ (k₁ : m₁) (k₂ : m₂),
      v (Sum.inr (k₁, k₂)) = (hgpHZ H₁ H₂).transpose.mulVec β (Sum.inr (k₁, k₂)) := by
    intro k₁ k₂
    let e : m₁ → ZMod 2 := fun i => v (Sum.inr (i, k₂)) + ∑ j₂ : n₂, H₂ k₂ j₂ * β (i, j₂)
    have he_ker : e ∈ binKer H₁.transpose := by
      change H₁.transpose.mulVec e = 0
      funext i₁
      change ∑ i : m₁, H₁ i i₁ * (v (Sum.inr (i, k₂)) + ∑ j₂ : n₂, H₂ k₂ j₂ * β (i, j₂)) = 0
      have h1 : (∑ i : m₁, H₁ i i₁ * (v (Sum.inr (i, k₂)) + ∑ j₂ : n₂, H₂ k₂ j₂ * β (i, j₂))) =
          (∑ i : m₁, H₁ i i₁ * v (Sum.inr (i, k₂))) +
          (∑ i : m₁, H₁ i i₁ * ∑ j₂ : n₂, H₂ k₂ j₂ * β (i, j₂)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
      have h2 : (∑ i : m₁, H₁ i i₁ * ∑ j₂ : n₂, H₂ k₂ j₂ * β (i, j₂)) =
          ∑ j₂ : n₂, H₂ k₂ j₂ * v (Sum.inl (i₁, j₂)) := by
        calc (∑ i : m₁, H₁ i i₁ * ∑ j₂ : n₂, H₂ k₂ j₂ * β (i, j₂))
            = ∑ i : m₁, ∑ j₂ : n₂, H₂ k₂ j₂ * (H₁ i i₁ * β (i, j₂)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j₂ _ => by ring
          _ = ∑ j₂ : n₂, ∑ i : m₁, H₂ k₂ j₂ * (H₁ i i₁ * β (i, j₂)) := Finset.sum_comm
          _ = ∑ j₂ : n₂, H₂ k₂ j₂ * ∑ i : m₁, H₁ i i₁ * β (i, j₂) := by
              refine Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ j₂ : n₂, H₂ k₂ j₂ * v (Sum.inl (i₁, j₂)) := by
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              rw [hinl i₁ j₂, c8_hgpHZ_transpose_mulVec_inl]
      rw [h1, h2, add_comm]
      have hx := congrFun hmul0 (i₁, k₂)
      rw [c8_hgpHX_mulVec_apply] at hx
      exact hx
    rw [hker₁, Submodule.mem_bot] at he_ker
    have hek₁ : v (Sum.inr (k₁, k₂)) + ∑ j₂ : n₂, H₂ k₂ j₂ * β (k₁, j₂) = 0 := congrFun he_ker k₁
    rw [c8_hgpHZ_transpose_mulVec_inr]
    exact c9_zmod2_eq_of_add_eq_zero hek₁
  apply hv_not
  refine ⟨β, ?_⟩
  funext x
  rcases x with ⟨i₁, j₂⟩ | ⟨k₁, k₂⟩
  · exact (hinl i₁ j₂).symm
  · exact (hinr k₁ k₂).symm

lemma c9_hgp_distance {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) (d : ℕ)
    (hker₁ : binKer H₁.transpose = ⊥) (hker₂ : binKer H₂.transpose = ⊥)
    (hdist₁ : HasClassicalDist H₁ d) (hdist₂ : HasClassicalDist H₂ d) :
    HasDistanceAtLeast (c8_hgp_cssCode H₁ H₂) d :=
  ⟨c9_hgp_hasZDistanceAtLeast H₁ H₂ d hker₂ hdist₁,
   c9_hgp_hasXDistanceAtLeast H₁ H₂ d hker₁ hdist₂⟩

lemma c9_hgp_kunneth {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (h1 : binKer H₁.transpose = ⊥) (h2 : binKer H₂.transpose = ⊥) :
    cssLogicalDimZ (c8_hgp_cssCode H₁ H₂) = classicalDim H₁ * classicalDim H₂ :=
  c6_hgp_kunneth_raw H₁ H₂ h1 h2

lemma c9_simplexHGP_code_properties (r : ℕ) (hr : 1 ≤ r) :
    cssLogicalDimZ (c8_hgp_cssCode (simplexH r) (simplexH r)) = r ^ 2 ∧
    HasDistanceAtLeast (c8_hgp_cssCode (simplexH r) (simplexH r)) (2 ^ (r - 1)) ∧
    r ^ 2 * Fintype.card (SimplexHGPQubits r) ≤
      8 * (cssLogicalDimZ (c8_hgp_cssCode (simplexH r) (simplexH r)) * (2 ^ (r - 1)) ^ 2) := by
  have hker : binKer (simplexH r).transpose = ⊥ := c7_simplexH_transpose_ker_eq_bot r
  have hdim : classicalDim (simplexH r) = r := c7_simplexH_classicalDim r
  have hdist : HasClassicalDist (simplexH r) (2 ^ (r - 1)) := c7_simplexH_hasClassicalDist r hr
  have hk : cssLogicalDimZ (c8_hgp_cssCode (simplexH r) (simplexH r)) = r ^ 2 := by
    rw [c9_hgp_kunneth (simplexH r) (simplexH r) hker hker, hdim, sq]
  refine ⟨hk, c9_hgp_distance (simplexH r) (simplexH r) (2 ^ (r - 1)) hker hker hdist hdist, ?_⟩
  rw [hk]
  exact c8_simplexHGP_scale r hr

lemma c9_nonplanar_coupler_threshold {L r d : ℕ} {mx mz : Type}
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin L × Fin L) mx mz)
    (L_edges : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hdist : HasDistanceAtLeast C d)
    (hemb : IsGridEmbedded C r L_edges)
    (hsup : 40 * r ^ 2 * (L * L) ≤ cssLogicalDimZ C * d) :
    cssLogicalDimZ C ≤ 4 * L_edges.card := by
  have h1 : cssLogicalDimZ C * d ≤ 20 * r ^ 2 * (L * L) + 2 * d * L_edges.card :=
    ((target_63 C hL hr hd hdist).2 L_edges hemb).1
  nlinarith

lemma c8_bpt_partition_bound {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A B C_sep : Finset n)
    (hcov : A ∪ B ∪ C_sep = Finset.univ)
    (hA : IsXCorrectable C A) (hB : IsZCorrectable C B) :
    cssLogicalDimZ C ≤ C_sep.card := by
  unfold cssLogicalDimZ
  exact c8_finrank_sub_le_of_restrict
    (c7_cleanSubspace C A) (binRowSpace C.HX) (binKer C.HZ) C_sep (c7_bpt_restrict C_sep)
    (c7_cleanSubspace_sup C A (c7_isXCorrectable_to_raw C A hA))
    (c7_bpt_restrict_inf_ker_le C A B C_sep hcov (c7_isZCorrectable_to_raw C B hB))

lemma c8_leftInverse_of_hasClassicalDist {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (d : ℕ) (hd : HasClassicalDist H d)
    (S : Finset n) (hS : S.card < d) :
    ∃ L : (m → ZMod 2) →ₗ[ZMod 2] (n → ZMod 2),
      ∀ w : n → ZMod 2, (∀ j, j ∉ S → w j = 0) → L (H.mulVec w) = w := by
  let T : Submodule (ZMod 2) (n → ZMod 2) :=
    { carrier := { w | ∀ j, j ∉ S → w j = 0 }
      add_mem' := fun ha hb j hj => by simp only [Pi.add_apply, ha j hj, hb j hj, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ ha j hj => by simp only [Pi.smul_apply, ha j hj, smul_zero] }
  have hker : LinearMap.ker (H.mulVecLin.comp T.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    have hmul : H.mulVec x.1 = 0 := hx
    have hsupp : ∀ j, j ∉ S → x.1 j = 0 := x.2
    have hsub : Finset.univ.filter (fun j => x.1 j ≠ 0) ⊆ S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnot
      exact hj (hsupp j hnot)
    have hcard : (Finset.univ.filter (fun j => x.1 j ≠ 0)).card < d :=
      lt_of_le_of_lt (Finset.card_le_card hsub) hS
    exact c7_hasClassicalDist_to_raw H d hd x.1 hmul hcard
  exact c8_exists_leftInverse_of_ker_eq_bot H T hker

lemma c8_hgp_hasZDistanceAtLeast {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (d : ℕ) (hd₁ : HasClassicalDist H₁ d) (h2 : binKer H₂.transpose = ⊥) :
    ∀ v : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2,
      v ∈ binKer (hgpHZ H₁ H₂) → hammingWeight v < d → v ∈ binRowSpace (hgpHX H₁ H₂) := by
  intro v hv hv_wt
  let S₁ : Finset n₁ := Finset.univ.filter (fun i₁ => ∃ j₂ : n₂, v (Sum.inl (i₁, j₂)) ≠ 0)
  have hS1_le : S₁.card ≤ hammingWeight v := by
    unfold hammingWeight
    let f : { i₁ // i₁ ∈ S₁ } → (n₁ × n₂) ⊕ (m₁ × m₂) :=
      fun x => Sum.inl (x.1, Classical.choose (Finset.mem_filter.mp x.2).2)
    have hfinj : Function.Injective f := by
      intro x y hxy
      simp only [f, Sum.inl.injEq, Prod.mk.injEq] at hxy
      exact Subtype.ext hxy.1
    have hsub : S₁.attach.image f ⊆ Finset.univ.filter (fun q => v q ≠ 0) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Classical.choose_spec (Finset.mem_filter.mp x.2).2
    calc S₁.card = S₁.attach.card := Finset.card_attach.symm
      _ = (S₁.attach.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (Finset.univ.filter (fun q => v q ≠ 0)).card := Finset.card_le_card hsub
  obtain ⟨L₁, hL₁⟩ := c8_leftInverse_of_hasClassicalDist H₁ d hd₁ S₁ (lt_of_le_of_lt hS1_le hv_wt)
  let A : n₁ × m₂ → ZMod 2 := fun p => L₁ (fun k₁ => v (Sum.inr (k₁, p.2))) p.1
  have hinl : ∀ (i₁ : n₁) (j₂ : n₂),
      v (Sum.inl (i₁, j₂)) = ∑ k₂ : m₂, H₂ k₂ j₂ * A (i₁, k₂) := by
    intro i₁ j₂
    let w : n₁ → ZMod 2 := fun i => v (Sum.inl (i, j₂))
    have hw_supp : ∀ i, i ∉ S₁ → w i = 0 := by
      intro i hi
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j₂, hne⟩⟩)
    have hHw : H₁.mulVec w = ∑ k₂ : m₂, (H₂ k₂ j₂) • (fun k₁ => v (Sum.inr (k₁, k₂))) := by
      ext k₁
      have hrow : (hgpHZ H₁ H₂).mulVec v (k₁, j₂) = 0 := congrFun hv (k₁, j₂)
      rw [c8_hgpHZ_mulVec_apply] at hrow
      have heq : (∑ i : n₁, H₁ k₁ i * w i) = ∑ k₂ : m₂, H₂ k₂ j₂ * v (Sum.inr (k₁, k₂)) := by
        have := congrArg (· + ∑ k₂ : m₂, H₂ k₂ j₂ * v (Sum.inr (k₁, k₂))) hrow
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
      simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heq
    have hLw := congrFun (hL₁ w hw_supp) i₁
    rw [hHw, map_sum] at hLw
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hLw
    exact hLw.symm
  have hinr : ∀ (k₁ : m₁) (k₂ : m₂),
      v (Sum.inr (k₁, k₂)) = ∑ i₁ : n₁, H₁ k₁ i₁ * A (i₁, k₂) := by
    intro k₁
    let r : m₂ → ZMod 2 := fun k₂ => v (Sum.inr (k₁, k₂)) + ∑ i₁ : n₁, H₁ k₁ i₁ * A (i₁, k₂)
    have hr : r ∈ binKer H₂.transpose := by
      change H₂.transpose.mulVec r = 0
      ext j₂
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, r,
        mul_add, Finset.sum_add_distrib]
      have hswap : (∑ k₂ : m₂, H₂ k₂ j₂ * ∑ i₁ : n₁, H₁ k₁ i₁ * A (i₁, k₂)) =
          ∑ i₁ : n₁, H₁ k₁ i₁ * v (Sum.inl (i₁, j₂)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i₁ _
        rw [hinl i₁ j₂, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k₂ _
        ring
      rw [hswap, add_comm]
      have hrow : (hgpHZ H₁ H₂).mulVec v (k₁, j₂) = 0 := congrFun hv (k₁, j₂)
      rwa [c8_hgpHZ_mulVec_apply] at hrow
    rw [h2, Submodule.mem_bot] at hr
    intro k₂
    have hrk := congrFun hr k₂
    have := congrArg (· + ∑ i₁ : n₁, H₁ k₁ i₁ * A (i₁, k₂)) hrk
    simpa only [r, Pi.zero_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
  refine ⟨A, ?_⟩
  change (hgpHX H₁ H₂).transpose.mulVec A = v
  ext q
  cases q with
  | inl p => rcases p with ⟨i₁, j₂⟩; rw [c8_hgpHX_transpose_mulVec_inl, ← hinl i₁ j₂]
  | inr p => rcases p with ⟨k₁, k₂⟩; rw [c8_hgpHX_transpose_mulVec_inr, ← hinr k₁ k₂]

lemma c8_hgp_hasXDistanceAtLeast {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (d : ℕ) (hd₂ : HasClassicalDist H₂ d) (h1 : binKer H₁.transpose = ⊥) :
    ∀ v : (n₁ × n₂) ⊕ (m₁ × m₂) → ZMod 2,
      v ∈ binKer (hgpHX H₁ H₂) → hammingWeight v < d → v ∈ binRowSpace (hgpHZ H₁ H₂) := by
  intro v hv hv_wt
  let S₂ : Finset n₂ := Finset.univ.filter (fun j₂ => ∃ i₁ : n₁, v (Sum.inl (i₁, j₂)) ≠ 0)
  have hS2_le : S₂.card ≤ hammingWeight v := by
    unfold hammingWeight
    let f : { j₂ // j₂ ∈ S₂ } → (n₁ × n₂) ⊕ (m₁ × m₂) :=
      fun x => Sum.inl (Classical.choose (Finset.mem_filter.mp x.2).2, x.1)
    have hfinj : Function.Injective f := by
      intro x y hxy
      simp only [f, Sum.inl.injEq, Prod.mk.injEq] at hxy
      exact Subtype.ext hxy.2
    have hsub : S₂.attach.image f ⊆ Finset.univ.filter (fun q => v q ≠ 0) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Classical.choose_spec (Finset.mem_filter.mp x.2).2
    calc S₂.card = S₂.attach.card := Finset.card_attach.symm
      _ = (S₂.attach.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (Finset.univ.filter (fun q => v q ≠ 0)).card := Finset.card_le_card hsub
  obtain ⟨L₂, hL₂⟩ := c8_leftInverse_of_hasClassicalDist H₂ d hd₂ S₂ (lt_of_le_of_lt hS2_le hv_wt)
  let B : m₁ × n₂ → ZMod 2 := fun p => L₂ (fun k₂ => v (Sum.inr (p.1, k₂))) p.2
  have hinl : ∀ (i₁ : n₁) (j₂ : n₂),
      v (Sum.inl (i₁, j₂)) = ∑ k₁ : m₁, H₁ k₁ i₁ * B (k₁, j₂) := by
    intro i₁ j₂
    let w : n₂ → ZMod 2 := fun j => v (Sum.inl (i₁, j))
    have hw_supp : ∀ j, j ∉ S₂ → w j = 0 := by
      intro j hj
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i₁, hne⟩⟩)
    have hHw : H₂.mulVec w = ∑ k₁ : m₁, (H₁ k₁ i₁) • (fun k₂ => v (Sum.inr (k₁, k₂))) := by
      ext k₂
      have hrow : (hgpHX H₁ H₂).mulVec v (i₁, k₂) = 0 := congrFun hv (i₁, k₂)
      rw [c8_hgpHX_mulVec_apply] at hrow
      have heq : (∑ j : n₂, H₂ k₂ j * w j) = ∑ k₁ : m₁, H₁ k₁ i₁ * v (Sum.inr (k₁, k₂)) := by
        have := congrArg (· + ∑ k₁ : m₁, H₁ k₁ i₁ * v (Sum.inr (k₁, k₂))) hrow
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
      simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heq
    have hLw := congrFun (hL₂ w hw_supp) j₂
    rw [hHw, map_sum] at hLw
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hLw
    exact hLw.symm
  have hinr : ∀ (k₁ : m₁) (k₂ : m₂),
      v (Sum.inr (k₁, k₂)) = ∑ j₂ : n₂, H₂ k₂ j₂ * B (k₁, j₂) := by
    intro k₁ k₂
    let r : m₁ → ZMod 2 := fun k₁' => v (Sum.inr (k₁', k₂)) + ∑ j₂ : n₂, H₂ k₂ j₂ * B (k₁', j₂)
    have hr : r ∈ binKer H₁.transpose := by
      change H₁.transpose.mulVec r = 0
      ext i₁
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, r,
        mul_add, Finset.sum_add_distrib]
      have hswap : (∑ k₁' : m₁, H₁ k₁' i₁ * ∑ j₂ : n₂, H₂ k₂ j₂ * B (k₁', j₂)) =
          ∑ j₂ : n₂, H₂ k₂ j₂ * v (Sum.inl (i₁, j₂)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₂ _
        rw [hinl i₁ j₂, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k₁' _
        ring
      rw [hswap, add_comm]
      have hrow : (hgpHX H₁ H₂).mulVec v (i₁, k₂) = 0 := congrFun hv (i₁, k₂)
      rwa [c8_hgpHX_mulVec_apply] at hrow
    rw [h1, Submodule.mem_bot] at hr
    have hrk := congrFun hr k₁
    have := congrArg (· + ∑ j₂ : n₂, H₂ k₂ j₂ * B (k₁, j₂)) hrk
    simpa only [r, Pi.zero_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
  refine ⟨B, ?_⟩
  change (hgpHZ H₁ H₂).transpose.mulVec B = v
  ext q
  cases q with
  | inl p => rcases p with ⟨i₁, j₂⟩; rw [c8_hgpHZ_transpose_mulVec_inl, ← hinl i₁ j₂]
  | inr p => rcases p with ⟨k₁, k₂⟩; rw [c8_hgpHZ_transpose_mulVec_inr, ← hinr k₁ k₂]

lemma c8_hgp_distance {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (d : ℕ) (hd₁ : HasClassicalDist H₁ d) (hd₂ : HasClassicalDist H₂ d)
    (h1 : binKer H₁.transpose = ⊥) (h2 : binKer H₂.transpose = ⊥) :
    HasDistanceAtLeast (c8_hgp_cssCode H₁ H₂) d := by
  refine ⟨?_, ?_⟩
  · intro v hv hnot
    by_contra hlt
    push Not at hlt
    exact hnot (c8_hgp_hasZDistanceAtLeast H₁ H₂ d hd₁ h2 v hv hlt)
  · intro v hv hnot
    by_contra hlt
    push Not at hlt
    exact hnot (c8_hgp_hasXDistanceAtLeast H₁ H₂ d hd₂ h1 v hv hlt)

theorem target_62 :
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
        IsCorrectable C (A ∪ B)) := by
  intro n mx mz _ _ _ _ _ _ C
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d A hd hA
    have hcorr : IsCorrectable C A := c8_small_correctable C d A hd hA
    refine ⟨hcorr, c7_logicalSupportDimZ_eq_zero C A hcorr.1,
      c7_logicalSupportDimX_eq_zero C A hcorr.2, ?_, ?_⟩
    · intro v hv
      exact c6_bpt_cleaning_X_raw C A (fun w hw hsupp => hcorr.2 w hw (by
        intro j hj
        by_contra hnotA
        have hw0 : w j = 0 := hsupp j hnotA
        simp only [binSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj hw0)) v hv
    · intro u hu
      exact c6_bpt_cleaning_Z_raw C A (fun w hw hsupp => hcorr.1 w hw (by
        intro j hj
        by_contra hnotA
        have hw0 : w j = 0 := hsupp j hnotA
        simp only [binSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj hw0)) u hu
  · intro A B C_sep hcov hA hB
    exact c9_bpt_partition_bound C A B C_sep hcov hA hB
  · intro ι _ _ parts hdisj hcorr hX hZ
    exact c8_bpt_disjoint_union C parts hdisj hcorr hX hZ
  · intro A B hdisj hA hB hX hZ
    exact c8_bpt_shielding C A B hdisj hA hB hX hZ

private def c10_dummy_check := 0

lemma c11_target_64_part1 :
    ∀ {m₁ n₁ m₂ n₂ : Type}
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
            ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2) := by
  intro m₁ n₁ m₂ n₂ _ _ _ _ _ _ _ _ H₁ H₂ d hker₁ hker₂ hdist₁ hdist₂
  refine ⟨c8_hgp_orth H₁ H₂, ?_⟩
  change HasDistanceAtLeast (c8_hgp_cssCode H₁ H₂) d ∧
    cssLogicalDimZ (c8_hgp_cssCode H₁ H₂) = classicalDim H₁ * classicalDim H₂ ∧ _
  have hdist := c9_hgp_distance H₁ H₂ d hker₁ hker₂ hdist₁ hdist₂
  have hkun := c9_hgp_kunneth H₁ H₂ hker₁ hker₂
  refine ⟨hdist, hkun, ?_⟩
  intro α β hα hβ hm₁ hm₂ hn₁₂ hk₁ hk₂ hd_le
  dsimp only
  have hn_card_nat : Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) ≤ 2 * (Fintype.card n₁ * Fintype.card n₁) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, ← hn₁₂]
    have hmul : Fintype.card m₁ * Fintype.card m₂ ≤ Fintype.card n₁ * Fintype.card n₁ :=
      Nat.mul_le_mul hm₁ (hn₁₂ ▸ hm₂)
    omega
  have hn_card : ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) ≤
      2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2 := by
    have h1 : ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) ≤
        ((2 * (Fintype.card n₁ * Fintype.card n₁) : ℕ) : ℝ) := by exact_mod_cast hn_card_nat
    push_cast at h1
    nlinarith
  have hk_eq : ((cssLogicalDimZ (c8_hgp_cssCode H₁ H₂) : ℕ) : ℝ) =
      ((classicalDim H₁ : ℕ) : ℝ) * ((classicalDim H₂ : ℕ) : ℝ) := by
    rw [hkun]; push_cast; rfl
  have hk₂' : α * ((Fintype.card n₁ : ℕ) : ℝ) ≤ ((classicalDim H₂ : ℕ) : ℝ) := by
    rwa [hn₁₂]
  have hN_nn : (0 : ℝ) ≤ ((Fintype.card n₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have haN_nn : 0 ≤ α * ((Fintype.card n₁ : ℕ) : ℝ) := mul_nonneg hα hN_nn
  have hbN_nn : 0 ≤ β * ((Fintype.card n₁ : ℕ) : ℝ) := mul_nonneg hβ hN_nn
  have hk_ge : α ^ 2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2 ≤
      ((cssLogicalDimZ (c8_hgp_cssCode H₁ H₂) : ℕ) : ℝ) := by
    rw [hk_eq]
    calc
      α ^ 2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2
          = (α * ((Fintype.card n₁ : ℕ) : ℝ)) * (α * ((Fintype.card n₁ : ℕ) : ℝ)) := by ring
      _ ≤ ((classicalDim H₁ : ℕ) : ℝ) * ((classicalDim H₂ : ℕ) : ℝ) :=
          mul_le_mul hk₁ hk₂' haN_nn (le_trans haN_nn hk₁)
  have hd_ge : β ^ 2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2 ≤ ((d : ℕ) : ℝ) ^ 2 := by
    calc
      β ^ 2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2
          = (β * ((Fintype.card n₁ : ℕ) : ℝ)) * (β * ((Fintype.card n₁ : ℕ) : ℝ)) := by ring
      _ ≤ ((d : ℕ) : ℝ) * ((d : ℕ) : ℝ) :=
          mul_le_mul hd_le hd_le hbN_nn (le_trans hbN_nn hd_le)
      _ = ((d : ℕ) : ℝ) ^ 2 := by ring
  constructor
  · calc
      (α ^ 2 / 2) * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ)
          ≤ (α ^ 2 / 2) * (2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hn_card (by positivity)
      _ = α ^ 2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ ((cssLogicalDimZ (c8_hgp_cssCode H₁ H₂) : ℕ) : ℝ) := hk_ge
  · have hphys_nn : (0 : ℝ) ≤ ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hphys_sq : ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) ^ 2 ≤
        4 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 4 := by
      calc
        ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) ^ 2
            = ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) *
              ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) := by ring
        _ ≤ (2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2) * (2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2) :=
            mul_le_mul hn_card hn_card hphys_nn (by positivity)
        _ = 4 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 4 := by ring
    calc
      (α ^ 2 * β ^ 2 / 4) * ((Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) : ℕ) : ℝ) ^ 2
          ≤ (α ^ 2 * β ^ 2 / 4) * (4 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hphys_sq (by positivity)
      _ = (α ^ 2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2) * (β ^ 2 * ((Fintype.card n₁ : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ ((cssLogicalDimZ (c8_hgp_cssCode H₁ H₂) : ℕ) : ℝ) * ((d : ℕ) : ℝ) ^ 2 :=
          mul_le_mul hk_ge hd_ge (by positivity) (by positivity)

lemma c11_target_64_part2 :
    ∀ (r : ℕ), 2 ≤ r →
      ∃ (orth : hgpHX (simplexH r) (simplexH r) * (hgpHZ (simplexH r) (simplexH r)).transpose = 0),
        let C_r : CSSCode (SimplexHGPQubits r)
            ((Fin r ⊕ SimplexExtraIdx r) × SimplexExtraIdx r)
            (SimplexExtraIdx r × (Fin r ⊕ SimplexExtraIdx r)) :=
          ⟨hgpHX (simplexH r) (simplexH r), hgpHZ (simplexH r) (simplexH r), orth⟩
        Fintype.card (SimplexHGPQubits r) ≤ 2 * 4 ^ r ∧
        cssLogicalDimZ C_r = r ^ 2 ∧
        HasDistanceAtLeast C_r (2 ^ (r - 1)) ∧
        r ^ 2 * Fintype.card (SimplexHGPQubits r) ≤ 8 * cssLogicalDimZ C_r * (2 ^ (r - 1)) ^ 2 := by
  intro r hr
  refine ⟨c8_hgp_orth (simplexH r) (simplexH r), ?_⟩
  change Fintype.card (SimplexHGPQubits r) ≤ 2 * 4 ^ r ∧
    cssLogicalDimZ (c8_hgp_cssCode (simplexH r) (simplexH r)) = r ^ 2 ∧
    HasDistanceAtLeast (c8_hgp_cssCode (simplexH r) (simplexH r)) (2 ^ (r - 1)) ∧
    r ^ 2 * Fintype.card (SimplexHGPQubits r) ≤
      8 * cssLogicalDimZ (c8_hgp_cssCode (simplexH r) (simplexH r)) * (2 ^ (r - 1)) ^ 2
  have hprops := c9_simplexHGP_code_properties r (by omega)
  refine ⟨c7_simplexH_card_le r, hprops.1, hprops.2.1, ?_⟩
  rw [mul_assoc]
  exact hprops.2.2

lemma c11_target_64_part3 :
    ∀ {L r_loc d : ℕ} {mx mz : Type}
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
      (c₀ / 4 : ℝ) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ) := by
  intro L r_loc d mx mz _ _ _ _ C L_edges c₀ c₁ hL hr hd hc₀ hc₁ hdist hemb hk hd_lb hthresh
  have hL_nn : (0 : ℝ) ≤ ((L : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLL_nn : (0 : ℝ) ≤ ((L * L : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsup_real : ((40 * r_loc ^ 2 * (L * L) : ℕ) : ℝ) ≤ ((cssLogicalDimZ C * d : ℕ) : ℝ) := by
    have h1 : 40 * ((r_loc : ℕ) : ℝ) ^ 2 * ((L * L : ℕ) : ℝ) ≤
        (c₀ * ((L * L : ℕ) : ℝ)) * (c₁ * ((L : ℕ) : ℝ)) := by
      calc
        40 * ((r_loc : ℕ) : ℝ) ^ 2 * ((L * L : ℕ) : ℝ)
            ≤ (c₀ * c₁ * ((L : ℕ) : ℝ)) * ((L * L : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hthresh hLL_nn
        _ = (c₀ * ((L * L : ℕ) : ℝ)) * (c₁ * ((L : ℕ) : ℝ)) := by ring
    have h2 : (c₀ * ((L * L : ℕ) : ℝ)) * (c₁ * ((L : ℕ) : ℝ)) ≤
        ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) :=
      mul_le_mul hk hd_lb (mul_nonneg (le_of_lt hc₁) hL_nn) (Nat.cast_nonneg _)
    have h3 : 40 * ((r_loc : ℕ) : ℝ) ^ 2 * ((L * L : ℕ) : ℝ) ≤
        ((cssLogicalDimZ C : ℕ) : ℝ) * ((d : ℕ) : ℝ) := le_trans h1 h2
    push_cast
    push_cast at h3
    exact h3
  have hsup : 40 * r_loc ^ 2 * (L * L) ≤ cssLogicalDimZ C * d := by
    exact_mod_cast hsup_real
  have hbound_nat : cssLogicalDimZ C ≤ 4 * L_edges.card :=
    c9_nonplanar_coupler_threshold C L_edges hL hr hd hdist hemb hsup
  have hbound : ((cssLogicalDimZ C : ℕ) : ℝ) ≤ 4 * ((L_edges.card : ℕ) : ℝ) := by
    exact_mod_cast hbound_nat
  constructor <;> linarith

lemma c15_target_62_bridge :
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
        IsCorrectable C (A ∪ B)) := by
  intro n mx mz _ _ _ _ _ _ C
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d A hd hA
    have hcorr : IsCorrectable C A := c8_small_correctable C d A hd hA
    refine ⟨hcorr, c7_logicalSupportDimZ_eq_zero C A hcorr.1,
      c7_logicalSupportDimX_eq_zero C A hcorr.2, ?_, ?_⟩
    · intro v hv
      exact c6_bpt_cleaning_X_raw C A (fun w hw hsupp =>
        hcorr.2 w hw (fun j hj => Classical.byContradiction fun hjA => (Finset.mem_filter.mp hj).2 (hsupp j hjA))) v hv
    · intro u hu
      exact c6_bpt_cleaning_Z_raw C A (fun w hw hsupp =>
        hcorr.1 w hw (fun j hj => Classical.byContradiction fun hjA => (Finset.mem_filter.mp hj).2 (hsupp j hjA))) u hu
  · intro A B C_sep hcov hA hB
    exact c9_bpt_partition_bound C A B C_sep hcov hA hB
  · intro ι _ _ parts hdisj hcorr hX hZ
    exact c8_bpt_disjoint_union C parts hdisj hcorr hX hZ
  · intro A B hdisj hA hB hX hZ
    exact c8_bpt_shielding C A B hdisj hA hB hX hZ

lemma c15_target_63_bridge :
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
  fun {_ _ _ _ _ _ _ _ _} C hL hr hd hdist => target_63 C hL hr hd hdist

lemma c15_target_65_bridge :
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
      10 * bptPlanarCap 1000 31 < bptNonPlanarCap 1000 31 (bptCouplerBudget 1000 1 20)) := by
  unfold bptNonPlanarCap bptPlanarCap bptCouplerBudget
  norm_num

lemma c15_target_66_bridge :
    (∀ {n mx mz : Type}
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
      bptNonPlanarCap 288 18 (bptCouplerBudget 288 1 20) = (260 / 9 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n mx mz _ _ _ _ _ _ C A B C_sep hcov hA hB
    exact (c15_target_62_bridge C).2.1 A B C_sep hcov hA hB
  · intro L r d mx mz _ _ _ _ C L_edges hL hr hd hdist
    have h63 := c15_target_63_bridge C hL hr hd hdist
    exact ⟨fun h0 => (h63.1 h0).2, fun hE => (h63.2 L_edges hE).1⟩
  · intro r hr
    rcases c11_target_64_part2 r hr with ⟨orth, h⟩
    refine ⟨orth, ?_⟩
    dsimp only at h ⊢
    tauto
  · exact ⟨c15_target_65_bridge.2.1.1,
      c15_target_65_bridge.2.2.2.2.2.2.1.2.2.1,
      c15_target_65_bridge.2.2.2.2.2.2.1.2.2.2.1,
      c15_target_65_bridge.2.1.2.1,
      c15_target_65_bridge.2.2.1.1,
      c15_target_65_bridge.2.2.2.2.2.2.2.1.2.2.1,
      c15_target_65_bridge.2.2.2.2.2.2.2.1.2.2.2.1,
      c15_target_65_bridge.2.2.1.2.1⟩

def c15_typeOf {P : Prop} (_ : P) : Prop := P

lemma c16_target_64_bridge :
    (∀ {m₁ n₁ m₂ n₂ : Type}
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
      (c₀ / 4 : ℝ) * ((L * L : ℕ) : ℝ) ≤ ((L_edges.card : ℕ) : ℝ)) :=
  ⟨c11_target_64_part1, c11_target_64_part2, c11_target_64_part3⟩

lemma c20_t65_direct :
    (bptPlanarCap 105 10 = (21 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 20) = (221 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 10) = (421 / 20 : ℝ) ∧
      bptNonPlanarCap 105 10 (bptCouplerBudget 105 1 5) = (861 / 20 : ℝ)) := by
  unfold bptNonPlanarCap bptPlanarCap bptCouplerBudget
  norm_num

def c21_typeOf {P : Prop} (_ : P) : Prop := P


end QTEQECLimits
