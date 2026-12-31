module

public import Solution.Stage7Part1

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

@[expose] public section

namespace QTEQECLimits

open scoped BigOperators ComplexOrder Matrix

lemma c224_log_100_lt_five : Real.log (100 : ℝ) < 5 := by
  have h1 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 6 : ℝ)
    linarith
  have h2 : ((7 / 6 : ℝ) ^ 30) ≤ (Real.exp (1 / 6 : ℝ)) ^ 30 :=
    pow_le_pow_left₀ (by norm_num) h1 30
  have h3 : (Real.exp (1 / 6 : ℝ)) ^ 30 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : (100 : ℝ) < (7 / 6 : ℝ) ^ 30 := by norm_num
  have h5 : (100 : ℝ) < Real.exp 5 := by linarith
  have h6 : Real.log (100 : ℝ) < Real.log (Real.exp 5) :=
    Real.log_lt_log (by norm_num) h5
  rwa [Real.log_exp] at h6

lemma c224_certified_N100_gap :
    Real.sqrt ((1 : ℝ) / ((100 : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / (1 / 100 : ℝ))) <
      jlmsCoherenceDefect 1 (1 / 4) := by
  have hcoh : (36 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 4) := s7_pt_14.2.2.1
  have hlog : Real.log (1 / (1 / 100 : ℝ)) < 5 := by
    have h100 : (1 / (1 / 100 : ℝ)) = 100 := by norm_num
    rw [h100]
    exact c224_log_100_lt_five
  have hsqrt1 : Real.sqrt ((1 : ℝ) / ((100 : ℕ) : ℝ)) = 1 / 10 := by
    have hsq : ((1 / 10 : ℝ) ^ 2) = (1 : ℝ) / ((100 : ℕ) : ℝ) := by norm_num
    rw [← hsq, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt (2 * Real.log (1 / (1 / 100 : ℝ))) < 32 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have h32 : (10 : ℝ) < (32 / 10 : ℝ) ^ 2 := by norm_num
    linarith
  rw [hsqrt1]
  linarith

lemma c224_phase_flip_exp_tstar :
    let t_star : ℝ := -Real.pi / (4 * Real.log 3)
    Complex.exp (Complex.I * ((t_star * Real.log 3 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) ∧
    (1 + Complex.I) * Complex.exp (Complex.I * ((t_star * Real.log 3 : ℝ) : ℂ)) =
      (Real.sqrt 2 : ℂ) := by
  intro t_star
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt hlog3_pos
  have hmul : t_star * Real.log 3 = -(Real.pi / 4) := by
    dsimp only [t_star]
    field_simp [hlog3_ne]
  have hexp :
      Complex.exp (Complex.I * ((t_star * Real.log 3 : ℝ) : ℂ)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [hmul, mul_comm, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  refine ⟨hexp, ?_⟩
  rw [hexp]
  have hI : (1 + Complex.I) * (1 - Complex.I) = 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  calc (1 + Complex.I) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I))
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) * (1 - Complex.I)) := by ring
    _ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 2 := by rw [hI]
    _ = (Real.sqrt 2 : ℂ) := by push_cast; ring

lemma c224_phase_flip_strict_gain_bounds :
    (13 / 16 - Real.sqrt 6 / 4 : ℝ) < 13 / 16 - Real.sqrt 3 / 4 ∧
    (1 / 2 + Real.sqrt 3 / 8 : ℝ) < 1 / 2 + Real.sqrt 6 / 8 ∧
    0 < (Real.sqrt 6 - Real.sqrt 3) / 4 ∧
    0 < (Real.sqrt 6 - Real.sqrt 3) / 8 := by
  have hlt : Real.sqrt 3 < Real.sqrt 6 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma c224_cexp_pow_conj (lam : ℝ) (a b : ℝ) :
    star (Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * (Real.log lam : ℂ))) =
      Complex.exp (((a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) * (Real.log lam : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma c224_cexp_pow_mul (lam : ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    Complex.exp (((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * (Real.log lam : ℂ)) *
      Complex.exp (((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) * (Real.log lam : ℂ)) =
      Complex.exp ((((a₁ + a₂ : ℝ) : ℂ) + ((b₁ + b₂ : ℝ) : ℂ) * Complex.I) *
        (Real.log lam : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma c224_cexp_pow_zero (lam : ℝ) :
    Complex.exp ((((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (Real.log lam : ℂ)) = 1 := by
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero]

lemma c224_cexp_pow_one (lam : ℝ) (hlam : 0 < lam) :
    Complex.exp ((((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (Real.log lam : ℂ)) =
      (lam : ℂ) := by
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, one_mul,
    ← Complex.ofReal_exp, Real.exp_log hlam]

lemma c224_cexp_pow_half (lam : ℝ) (hlam : 0 < lam) :
    Complex.exp ((((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (Real.log lam : ℂ)) =
      (Real.sqrt lam : ℂ) := by
  have hre : Real.exp ((1 / 2 : ℝ) * Real.log lam) = Real.sqrt lam := by
    have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log lam)) ^ 2 = lam := by
      rw [← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log lam) = Real.log lam := by ring
      rw [h2, Real.exp_log hlam]
    calc Real.exp ((1 / 2 : ℝ) * Real.log lam)
        = Real.sqrt ((Real.exp ((1 / 2 : ℝ) * Real.log lam)) ^ 2) :=
          (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ = Real.sqrt lam := by rw [hsq]
  rw [← hre]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

lemma c224_cexp_pow_neg_half (lam : ℝ) (hlam : 0 < lam) :
    Complex.exp ((((-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.log lam : ℂ)) =
      ((Real.sqrt lam)⁻¹ : ℂ) := by
  have hre : Real.exp (-(1 / 2 : ℝ) * Real.log lam) = (Real.sqrt lam)⁻¹ := by
    have hneg : -(1 / 2 : ℝ) * Real.log lam = -((1 / 2 : ℝ) * Real.log lam) := by ring
    rw [hneg, Real.exp_neg]
    congr 1
    have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log lam)) ^ 2 = lam := by
      rw [← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log lam) = Real.log lam := by ring
      rw [h2, Real.exp_log hlam]
    calc Real.exp ((1 / 2 : ℝ) * Real.log lam)
        = Real.sqrt ((Real.exp ((1 / 2 : ℝ) * Real.log lam)) ^ 2) :=
          (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ = Real.sqrt lam := by rw [hsq]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, hre]
  simp only [Complex.ofReal_inv]

lemma c224_cexp_pow_neg_half_zero (lam : ℝ) (hlam : 0 < lam) :
    Complex.exp (((((-(1 / 2 : ℝ)) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (Real.log lam : ℂ)) =
      ((Real.sqrt lam)⁻¹ : ℂ) := by
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  exact c224_cexp_pow_neg_half lam hlam

lemma c224_spectral_func_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (f : n → ℂ) :
    (U * Matrix.diagonal f * U.conjTranspose).conjTranspose =
      U * Matrix.diagonal (fun i => star (f i)) * U.conjTranspose := by
  have hdiag : (Matrix.diagonal f).conjTranspose = Matrix.diagonal (fun i => star (f i)) := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  calc (U * Matrix.diagonal f * U.conjTranspose).conjTranspose
      = U.conjTranspose.conjTranspose * (U * Matrix.diagonal f).conjTranspose :=
        Matrix.conjTranspose_mul _ _
    _ = U * ((Matrix.diagonal f).conjTranspose * U.conjTranspose) := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
    _ = U * Matrix.diagonal (fun i => star (f i)) * U.conjTranspose := by
        rw [hdiag, ← Matrix.mul_assoc]

lemma c224_spectral_func_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (f g : n → ℂ) (hU2 : U.conjTranspose * U = 1) :
    (U * Matrix.diagonal f * U.conjTranspose) * (U * Matrix.diagonal g * U.conjTranspose) =
      U * Matrix.diagonal (fun i => f i * g i) * U.conjTranspose := by
  have hdg : Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal (fun i => f i * g i) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · exact zero_mul _
  calc (U * Matrix.diagonal f * U.conjTranspose) * (U * Matrix.diagonal g * U.conjTranspose)
      = U * Matrix.diagonal f * (U.conjTranspose * U) * Matrix.diagonal g * U.conjTranspose := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * U.conjTranspose := by
        rw [hU2, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f i * g i) * U.conjTranspose := by
        rw [hdg]

lemma c224_spectral_func_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (f : n → ℂ) (hU1 : U * U.conjTranspose = 1) (hf : ∀ i, f i = 1) :
    U * Matrix.diagonal f * U.conjTranspose = 1 := by
  have hdiag : Matrix.diagonal f = 1 := by
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact hf i
    · rfl
  rw [hdiag, Matrix.mul_one, hU1]

lemma c224_spectral_pow_algebra {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ)
    (hU1 : U * U.conjTranspose = 1) (hU2 : U.conjTranspose * U = 1)
    (hd : ∀ i, 0 < d i) :
    let P : ℝ → ℝ → Matrix n n ℂ := fun a b =>
      U * Matrix.diagonal (fun i =>
        Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * (Real.log (d i) : ℂ))) * U.conjTranspose
    (∀ a b, (P a b).conjTranspose = P a (-b)) ∧
    (∀ a₁ b₁ a₂ b₂, P a₁ b₁ * P a₂ b₂ = P (a₁ + a₂) (b₁ + b₂)) ∧
    P 0 0 = 1 ∧
    P 1 0 = U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose ∧
    P (1 / 2) 0 = U * Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) * U.conjTranspose ∧
    P (-(1 / 2)) 0 = U * Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) * U.conjTranspose := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    dsimp only [P]
    rw [c224_spectral_func_conjTranspose]
    exact congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose)
      (funext fun i => c224_cexp_pow_conj (d i) a b)
  · intro a₁ b₁ a₂ b₂
    dsimp only [P]
    rw [c224_spectral_func_mul _ _ _ hU2]
    exact congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose)
      (funext fun i => c224_cexp_pow_mul (d i) a₁ b₁ a₂ b₂)
  · dsimp only [P]
    exact c224_spectral_func_one U _ hU1 (fun i => c224_cexp_pow_zero (d i))
  · dsimp only [P]
    exact congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose)
      (funext fun i => c224_cexp_pow_one (d i) (hd i))
  · dsimp only [P]
    exact congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose)
      (funext fun i => c224_cexp_pow_half (d i) (hd i))
  · dsimp only [P]
    exact congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose)
      (funext fun i => c224_cexp_pow_neg_half_zero (d i) (hd i))

lemma c224_commute_spectral_func {n : Type*} [Fintype n] [DecidableEq n]
    (A B U : Matrix n n ℂ) (d : n → ℝ) (f : ℝ → ℂ)
    (hU1 : U * U.conjTranspose = 1) (hU2 : U.conjTranspose * U = 1)
    (hB : B = U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose)
    (hAB : A * B = B * A) :
    A * (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) =
      (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) * A := by
  let A' : Matrix n n ℂ := U.conjTranspose * A * U
  have hA_eq : A = U * A' * U.conjTranspose := by
    dsimp only [A']
    calc A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (U * U.conjTranspose) * A * (U * U.conjTranspose) := by rw [hU1]
      _ = U * (U.conjTranspose * A * U) * U.conjTranspose := by
        simp only [Matrix.mul_assoc]
  have hA'D : A' * Matrix.diagonal (fun i => (d i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * A' := by
    dsimp only [A']
    have h1 : U.conjTranspose * (A * B) * U = U.conjTranspose * (B * A) * U := by
      rw [hAB]
    have hL : U.conjTranspose * (A * B) * U =
        (U.conjTranspose * A * U) * Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [hB]
      calc U.conjTranspose * (A * (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose)) * U
          = U.conjTranspose * A * U * Matrix.diagonal (fun i => (d i : ℂ)) * (U.conjTranspose * U) := by
            simp only [Matrix.mul_assoc]
        _ = U.conjTranspose * A * U * Matrix.diagonal (fun i => (d i : ℂ)) := by
            rw [hU2, Matrix.mul_one]
    have hR : U.conjTranspose * (B * A) * U =
        Matrix.diagonal (fun i => (d i : ℂ)) * (U.conjTranspose * A * U) := by
      rw [hB]
      calc U.conjTranspose * (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose * A) * U
          = (U.conjTranspose * U) * Matrix.diagonal (fun i => (d i : ℂ)) * (U.conjTranspose * A * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (d i : ℂ)) * (U.conjTranspose * A * U) := by
            rw [hU2, Matrix.one_mul]
    rw [← hL, ← hR]
    exact h1
  have hA'Df : A' * Matrix.diagonal (fun i => f (d i)) =
      Matrix.diagonal (fun i => f (d i)) * A' := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : d i = d j
    · rw [hij]; ring
    · have hent : A' i j * (d j : ℂ) = (d i : ℂ) * A' i j := by
        have h := congr_fun (congr_fun hA'D i) j
        simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using h
      have hzero : A' i j * ((d j : ℂ) - (d i : ℂ)) = 0 := by
        rw [mul_sub, hent]
        ring
      have hdiff : ((d j : ℂ) - (d i : ℂ)) ≠ 0 := by
        intro hsub
        apply hij
        have hce : (d j : ℂ) = (d i : ℂ) := sub_eq_zero.mp hsub
        exact (Complex.ofReal_injective hce).symm
      have hA0 : A' i j = 0 := (mul_eq_zero.mp hzero).resolve_right hdiff
      rw [hA0, zero_mul, mul_zero]
  calc A * (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose)
      = (U * A' * U.conjTranspose) * (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) := by
        rw [← hA_eq]
    _ = U * A' * (U.conjTranspose * U) * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose := by
        simp only [Matrix.mul_assoc]
    _ = U * (A' * Matrix.diagonal (fun i => f (d i))) * U.conjTranspose := by
        rw [hU2, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => f (d i)) * A') * U.conjTranspose := by
        rw [hA'Df]
    _ = U * Matrix.diagonal (fun i => f (d i)) * (U.conjTranspose * U) * A' * U.conjTranspose := by
        rw [hU2, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) * (U * A' * U.conjTranspose) := by
        simp only [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) * A := by
        rw [← hA_eq]

lemma c224_commute_pow_conjugation {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) (A : Matrix n n ℂ)
    (hU1 : U * U.conjTranspose = 1) (hU2 : U.conjTranspose * U = 1) (hd : ∀ i, 0 < d i)
    (hA : A * (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) =
      (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) * A)
    (a t : ℝ) :
    let P : ℝ → ℝ → Matrix n n ℂ := fun x y =>
      U * Matrix.diagonal (fun i =>
        Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (Real.log (d i) : ℂ))) * U.conjTranspose
    P a t * A * P a (-t) = P a 0 * A * P a 0 := by
  intro P
  have hP := c224_spectral_pow_algebra U d hU1 hU2 hd
  have hL : P a t = P a 0 * P 0 t := by
    have h := hP.2.1 a 0 0 t
    rw [add_zero, zero_add] at h
    exact h.symm
  have hR : P a (-t) = P 0 (-t) * P a 0 := by
    have h := hP.2.1 0 (-t) a 0
    rw [zero_add, add_zero] at h
    exact h.symm
  have hinv : P 0 t * P 0 (-t) = 1 := by
    have h := hP.2.1 0 t 0 (-t)
    rw [add_zero, add_neg_cancel] at h
    rw [h, hP.2.2.1]
  have hcomm : A * P 0 (-t) = P 0 (-t) * A :=
    c224_commute_spectral_func A (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose)
      U d (fun x => Complex.exp ((((0 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log x : ℂ)))
      hU1 hU2 rfl hA
  calc P a t * A * P a (-t)
      = (P a 0 * P 0 t) * A * (P 0 (-t) * P a 0) := by rw [hL, hR]
    _ = P a 0 * (P 0 t * (A * P 0 (-t))) * P a 0 := by simp only [Matrix.mul_assoc]
    _ = P a 0 * (P 0 t * (P 0 (-t) * A)) * P a 0 := by rw [hcomm]
    _ = P a 0 * ((P 0 t * P 0 (-t)) * A) * P a 0 := by simp only [Matrix.mul_assoc]
    _ = P a 0 * A * P a 0 := by rw [hinv, Matrix.one_mul]

lemma c224_commute_rotated_petz_invariance {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (U : Matrix n n ℂ) (d : n → ℝ) (W : Matrix m m ℂ) (e : m → ℝ)
    (hU1 : U * U.conjTranspose = 1) (hU2 : U.conjTranspose * U = 1) (hd : ∀ i, 0 < d i)
    (hW1 : W * W.conjTranspose = 1) (hW2 : W.conjTranspose * W = 1) (he : ∀ j, 0 < e j)
    (X : Matrix m m ℂ) (Nadj : Matrix m m ℂ → Matrix n n ℂ) :
    let σ : Matrix n n ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose
    let Nσ : Matrix m m ℂ := W * Matrix.diagonal (fun j => (e j : ℂ)) * W.conjTranspose
    let Pσ : ℝ → ℝ → Matrix n n ℂ := fun a b =>
      U * Matrix.diagonal (fun i =>
        Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * (Real.log (d i) : ℂ))) * U.conjTranspose
    let PNσ : ℝ → ℝ → Matrix m m ℂ := fun a b =>
      W * Matrix.diagonal (fun j =>
        Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * (Real.log (e j) : ℂ))) * W.conjTranspose
    X * Nσ = Nσ * X →
    Nadj (PNσ (-(1 / 2)) 0 * X * PNσ (-(1 / 2)) 0) * σ =
      σ * Nadj (PNσ (-(1 / 2)) 0 * X * PNσ (-(1 / 2)) 0) →
    ∀ t : ℝ,
      Pσ (1 / 2) t * Nadj (PNσ (-(1 / 2)) (-t) * X * PNσ (-(1 / 2)) t) * Pσ (1 / 2) (-t) =
        Pσ (1 / 2) 0 * Nadj (PNσ (-(1 / 2)) 0 * X * PNσ (-(1 / 2)) 0) * Pσ (1 / 2) 0 := by
  intro σ Nσ Pσ PNσ hX hY t
  have hinner :
      PNσ (-(1 / 2)) (-t) * X * PNσ (-(1 / 2)) t =
        PNσ (-(1 / 2)) 0 * X * PNσ (-(1 / 2)) 0 := by
    simpa only [neg_neg] using
      c224_commute_pow_conjugation W e X hW1 hW2 he hX (-(1 / 2)) (-t)
  rw [hinner]
  exact c224_commute_pow_conjugation U d (Nadj (PNσ (-(1 / 2)) 0 * X * PNσ (-(1 / 2)) 0))
    hU1 hU2 hd hY (1 / 2) t

lemma c224_isometry_spectral_intertwine {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (U : Matrix n n ℂ) (W : Matrix m m ℂ)
    (d : n → ℝ) (e : m → ℝ) (f : ℝ → ℂ)
    (hV : V.conjTranspose * V = 1)
    (hU1 : U * U.conjTranspose = 1) (hU2 : U.conjTranspose * U = 1)
    (hW1 : W * W.conjTranspose = 1) (hW2 : W.conjTranspose * W = 1)
    (hEq : W * Matrix.diagonal (fun j => (e j : ℂ)) * W.conjTranspose =
      V * (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) * V.conjTranspose) :
    (W * Matrix.diagonal (fun j => f (e j)) * W.conjTranspose) * V =
      V * (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) := by
  let M : Matrix m n ℂ := W.conjTranspose * V * U
  have hMD : Matrix.diagonal (fun j => (e j : ℂ)) * M =
      M * Matrix.diagonal (fun i => (d i : ℂ)) := by
    dsimp only [M]
    have h1 : W.conjTranspose *
        ((W * Matrix.diagonal (fun j => (e j : ℂ)) * W.conjTranspose) * V) * U =
        W.conjTranspose *
        ((V * (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) * V.conjTranspose) * V) * U := by
      rw [hEq]
    have hL : W.conjTranspose *
        ((W * Matrix.diagonal (fun j => (e j : ℂ)) * W.conjTranspose) * V) * U =
        Matrix.diagonal (fun j => (e j : ℂ)) * (W.conjTranspose * V * U) := by
      calc W.conjTranspose *
            ((W * Matrix.diagonal (fun j => (e j : ℂ)) * W.conjTranspose) * V) * U
          = (W.conjTranspose * W) * Matrix.diagonal (fun j => (e j : ℂ)) *
              (W.conjTranspose * V * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (e j : ℂ)) * (W.conjTranspose * V * U) := by
            rw [hW2, Matrix.one_mul]
    have hR : W.conjTranspose *
        ((V * (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) * V.conjTranspose) * V) * U =
        (W.conjTranspose * V * U) * Matrix.diagonal (fun i => (d i : ℂ)) := by
      calc W.conjTranspose *
            ((V * (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) * V.conjTranspose) * V) * U
          = W.conjTranspose * V * U * Matrix.diagonal (fun i => (d i : ℂ)) *
              U.conjTranspose * (V.conjTranspose * V) * U := by simp only [Matrix.mul_assoc]
        _ = W.conjTranspose * V * U * Matrix.diagonal (fun i => (d i : ℂ)) *
              (U.conjTranspose * U) := by
            rw [hV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = (W.conjTranspose * V * U) * Matrix.diagonal (fun i => (d i : ℂ)) := by
            rw [hU2, Matrix.mul_one]
    rw [← hL, ← hR]
    exact h1
  have hMDf : Matrix.diagonal (fun j => f (e j)) * M =
      M * Matrix.diagonal (fun i => f (d i)) := by
    ext j i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hji : e j = d i
    · rw [hji]
      ring
    · have hent : (e j : ℂ) * M j i = M j i * (d i : ℂ) := by
        have h := congr_fun (congr_fun hMD j) i
        simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using h
      have hzero : M j i * ((d i : ℂ) - (e j : ℂ)) = 0 := by
        rw [mul_sub, ← hent]
        ring
      have hdiff : ((d i : ℂ) - (e j : ℂ)) ≠ 0 := by
        intro hsub
        apply hji
        have hce : (d i : ℂ) = (e j : ℂ) := sub_eq_zero.mp hsub
        exact (Complex.ofReal_injective hce).symm
      have hM0 : M j i = 0 := (mul_eq_zero.mp hzero).resolve_right hdiff
      rw [hM0, mul_zero, zero_mul]
  calc (W * Matrix.diagonal (fun j => f (e j)) * W.conjTranspose) * V
      = (W * Matrix.diagonal (fun j => f (e j)) * W.conjTranspose) * V * (U * U.conjTranspose) := by
        rw [hU1, Matrix.mul_one]
    _ = W * (Matrix.diagonal (fun j => f (e j)) * M) * U.conjTranspose := by
        dsimp only [M]
        simp only [Matrix.mul_assoc]
    _ = W * (M * Matrix.diagonal (fun i => f (d i))) * U.conjTranspose := by
        rw [hMDf]
    _ = (W * W.conjTranspose) * V * (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) := by
        dsimp only [M]
        simp only [Matrix.mul_assoc]
    _ = V * (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) := by
        rw [hW1, Matrix.one_mul]

lemma c224_spectral_func_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (d e : n → ℝ) (f : ℝ → ℂ)
    (hW1 : W * W.conjTranspose = 1) (hW2 : W.conjTranspose * W = 1)
    (hEq : W * Matrix.diagonal (fun j => (e j : ℂ)) * W.conjTranspose =
      Matrix.diagonal (fun i => (d i : ℂ))) :
    W * Matrix.diagonal (fun j => f (e j)) * W.conjTranspose =
      Matrix.diagonal (fun i => f (d i)) := by
  have h1 : (W * Matrix.diagonal (fun j => f (e j)) * W.conjTranspose) * (1 : Matrix n n ℂ) =
      (1 : Matrix n n ℂ) * ((1 : Matrix n n ℂ) * Matrix.diagonal (fun i => f (d i)) *
        (1 : Matrix n n ℂ).conjTranspose) :=
    c224_isometry_spectral_intertwine 1 1 W d e f
      (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
      (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
      (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
      hW1 hW2
      (by simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hEq)
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h1

lemma c224_intertwine_conjTranspose {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (h : A.conjTranspose * V = V * B.conjTranspose) :
    V.conjTranspose * A = B * V.conjTranspose := by
  have h1 := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h1

lemma c224_rotated_petz_abstract_recovery {n m ι : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
    (sL sR : Matrix n n ℂ) (invL invR : Matrix m m ℂ)
    (hK : aqecIsCPTP K)
    (hsLR : sL * sR = σ) (hsRL : sR * sL = σ)
    (hinv1 : invL * aqecKrausApply K σ * invR = 1)
    (hinv2 : invR * aqecKrausApply K σ * invL = 1) :
    sL * aqecKrausAdjoint K (invL * aqecKrausApply K σ * invR) * sR = σ ∧
    (∀ X : Matrix m m ℂ,
      (sL * aqecKrausAdjoint K (invL * X * invR) * sR).trace = X.trace) := by
  refine ⟨?_, ?_⟩
  · rw [hinv1, (target_53.1 K hK).2.2.2.2.2, Matrix.mul_one, hsLR]
  · intro X
    calc (sL * aqecKrausAdjoint K (invL * X * invR) * sR).trace
        = (sR * (sL * aqecKrausAdjoint K (invL * X * invR))).trace :=
          Matrix.trace_mul_comm (sL * aqecKrausAdjoint K (invL * X * invR)) sR
      _ = ((sR * sL) * aqecKrausAdjoint K (invL * X * invR)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (σ * aqecKrausAdjoint K (invL * X * invR)).trace := by rw [hsRL]
      _ = (aqecKrausApply K σ * (invL * X * invR)).trace :=
          ((target_53.1 K hK).2.2.2.2.1 σ (invL * X * invR)).symm
      _ = ((aqecKrausApply K σ * invL * X) * invR).trace := by
          simp only [Matrix.mul_assoc]
      _ = (invR * (aqecKrausApply K σ * invL * X)).trace :=
          Matrix.trace_mul_comm (aqecKrausApply K σ * invL * X) invR
      _ = ((invR * aqecKrausApply K σ * invL) * X).trace := by
          simp only [Matrix.mul_assoc]
      _ = (1 * X).trace := by rw [hinv2]
      _ = X.trace := by rw [Matrix.one_mul]

lemma c224_rotated_petz_abstract_isometry_recovery {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (sL sR sLinv sRinv : Matrix n n ℂ)
    (invL invR : Matrix m m ℂ) (ρ : Matrix n n ℂ)
    (hV : V.conjTranspose * V = 1)
    (hL : invL * V = V * sLinv)
    (hR : V.conjTranspose * invR = sRinv * V.conjTranspose)
    (hsL : sL * sLinv = 1) (hsR : sRinv * sR = 1) :
    sL * (V.conjTranspose * (invL * (V * ρ * V.conjTranspose) * invR) * V) * sR = ρ := by
  calc sL * (V.conjTranspose * (invL * (V * ρ * V.conjTranspose) * invR) * V) * sR
      = sL * (V.conjTranspose * ((invL * V) * ρ * (V.conjTranspose * invR)) * V) * sR := by
        simp only [Matrix.mul_assoc]
    _ = sL * (V.conjTranspose * ((V * sLinv) * ρ * (sRinv * V.conjTranspose)) * V) * sR := by
        rw [hL, hR]
    _ = sL * ((V.conjTranspose * V) * sLinv * ρ * sRinv * (V.conjTranspose * V)) * sR := by
        simp only [Matrix.mul_assoc]
    _ = (sL * sLinv) * ρ * (sRinv * sR) := by
        rw [hV, Matrix.one_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = ρ := by
        rw [hsL, hsR, Matrix.one_mul, Matrix.mul_one]

lemma c224_rotated_petz_kraus_cptp_and_apply {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
    (sL sR : Matrix n n ℂ) (invL invR : Matrix m m ℂ)
    (hs_adj : sL.conjTranspose = sR) (hinv_adj : invL.conjTranspose = invR)
    (hsRL : sR * sL = σ)
    (hinv : invR * (∑ a : ι, K a * σ * (K a).conjTranspose) * invL = 1) :
    let R : ι → Matrix n m ℂ := fun a => sL * (K a).conjTranspose * invL
    (∑ a : ι, (R a).conjTranspose * R a = 1) ∧
    (∀ X : Matrix m m ℂ,
      ∑ a : ι, R a * X * (R a).conjTranspose =
        sL * (∑ a : ι, (K a).conjTranspose * (invL * X * invR) * K a) * sR) := by
  intro R
  have hRadj : ∀ a : ι, (R a).conjTranspose = invR * K a * sR := by
    intro a
    dsimp only [R]
    calc (sL * (K a).conjTranspose * invL).conjTranspose
        = invL.conjTranspose * (sL * (K a).conjTranspose).conjTranspose :=
          Matrix.conjTranspose_mul _ _
      _ = invR * ((K a).conjTranspose.conjTranspose * sL.conjTranspose) := by
          rw [hinv_adj, Matrix.conjTranspose_mul]
      _ = invR * K a * sR := by
          rw [Matrix.conjTranspose_conjTranspose, hs_adj, ← Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · calc ∑ a : ι, (R a).conjTranspose * R a
        = ∑ a : ι, (invR * K a * sR) * (sL * (K a).conjTranspose * invL) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hRadj a]
      _ = ∑ a : ι, invR * (K a * (sR * sL) * (K a).conjTranspose) * invL := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mul_assoc]
      _ = invR * (∑ a : ι, K a * σ * (K a).conjTranspose) * invL := by
          rw [hsRL, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = 1 := hinv
  · intro X
    calc ∑ a : ι, R a * X * (R a).conjTranspose
        = ∑ a : ι, (sL * (K a).conjTranspose * invL) * X * (invR * K a * sR) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hRadj a]
      _ = ∑ a : ι, sL * ((K a).conjTranspose * (invL * X * invR) * K a) * sR := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mul_assoc]
      _ = sL * (∑ a : ι, (K a).conjTranspose * (invL * X * invR) * K a) * sR := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]

lemma c224_universal_mixture_kraus_cptp_and_apply {n m ι : Type*} {k : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (w : Fin k → ℝ) (R : Fin k → ι → Matrix n m ℂ)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum_w : ∑ j : Fin k, w j = 1)
    (hR : ∀ j : Fin k, ∑ a : ι, (R j a).conjTranspose * R j a = 1) :
    let U : Fin k × ι → Matrix n m ℂ := fun p => ((Real.sqrt (w p.1) : ℝ) : ℂ) • R p.1 p.2
    (∑ p : Fin k × ι, (U p).conjTranspose * U p = 1) ∧
    (∀ X : Matrix m m ℂ,
      ∑ p : Fin k × ι, U p * X * (U p).conjTranspose =
        ∑ j : Fin k, (w j : ℂ) • (∑ a : ι, R j a * X * (R j a).conjTranspose)) := by
  intro U
  have hsq : ∀ j : Fin k,
      ((Real.sqrt (w j) : ℝ) : ℂ) * ((Real.sqrt (w j) : ℝ) : ℂ) = (w j : ℂ) := by
    intro j
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw j)]
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin k,
        ∑ a : ι, (U (j, a)).conjTranspose * U (j, a) = (w j : ℂ) • (1 : Matrix m m ℂ) := by
      intro j
      calc ∑ a : ι, (U (j, a)).conjTranspose * U (j, a)
          = ∑ a : ι, (w j : ℂ) • ((R j a).conjTranspose * R j a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [U]
            rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq j]
        _ = (w j : ℂ) • (∑ a : ι, (R j a).conjTranspose * R j a) := by
            rw [← Finset.smul_sum]
        _ = (w j : ℂ) • (1 : Matrix m m ℂ) := by rw [hR j]
    calc ∑ j : Fin k, ∑ a : ι, (U (j, a)).conjTranspose * U (j, a)
        = ∑ j : Fin k, (w j : ℂ) • (1 : Matrix m m ℂ) :=
          Finset.sum_congr rfl fun j _ => hinner j
      _ = (∑ j : Fin k, (w j : ℂ)) • (1 : Matrix m m ℂ) := by
          rw [← Finset.sum_smul]
      _ = 1 := by
          rw [← Complex.ofReal_sum, hsum_w, Complex.ofReal_one, one_smul]
  · intro X
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ a : ι, U (j, a) * X * (U (j, a)).conjTranspose
        = ∑ a : ι, (w j : ℂ) • (R j a * X * (R j a).conjTranspose) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [U]
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq j]
      _ = (w j : ℂ) • (∑ a : ι, R j a * X * (R j a).conjTranspose) := by
          rw [← Finset.smul_sum]

lemma c224_convex_mix_trace {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (M : Fin k → Matrix n n ℂ) (c : ℂ)
    (hsum_w : ∑ j : Fin k, w j = 1) (htr : ∀ j : Fin k, (M j).trace = c) :
    (∑ j : Fin k, (w j : ℂ) • M j).trace = c := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul, htr]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum_w, Complex.ofReal_one, one_mul]

lemma c224_convex_mix_fidelity_linear {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (ρ : Matrix n n ℂ) (w : Fin k → ℝ) (M : Fin k → Matrix n n ℂ) :
    (ρ * (∑ j : Fin k, (w j : ℂ) • M j)).trace.re =
      ∑ j : Fin k, w j * (ρ * M j).trace.re := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma c224_convex_mix_isHermitian {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (M : Fin k → Matrix n n ℂ)
    (hH : ∀ j : Fin k, (M j).IsHermitian) :
    (∑ j : Fin k, (w j : ℂ) • M j).IsHermitian := by
  change (∑ j : Fin k, (w j : ℂ) • M j).conjTranspose = ∑ j : Fin k, (w j : ℂ) • M j
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hH j).eq]

lemma c224_convex_mix_quad_nonneg {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (M : Fin k → Matrix n n ℂ)
    (hw : ∀ j : Fin k, 0 ≤ w j)
    (hpos : ∀ j : Fin k, ∀ x : n → ℂ, 0 ≤ (∑ p : n, ∑ q : n, star (x p) * M j p q * x q).re) :
    ∀ x : n → ℂ,
      0 ≤ (∑ p : n, ∑ q : n, star (x p) * (∑ j : Fin k, (w j : ℂ) • M j) p q * x q).re := by
  intro x
  have hrew :
      (∑ p : n, ∑ q : n, star (x p) * (∑ j : Fin k, (w j : ℂ) • M j) p q * x q).re =
        ∑ j : Fin k, w j * (∑ p : n, ∑ q : n, star (x p) * M j p q * x q).re := by
    have hsum :
        ∑ p : n, ∑ q : n, star (x p) * (∑ j : Fin k, (w j : ℂ) • M j) p q * x q =
          ∑ j : Fin k, (w j : ℂ) * (∑ p : n, ∑ q : n, star (x p) * M j p q * x q) := by
      have hent : ∀ p q : n,
          star (x p) * (∑ j : Fin k, (w j : ℂ) • M j) p q * x q =
            ∑ j : Fin k, (w j : ℂ) * (star (x p) * M j p q * x q) := by
        intro p q
        rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        ring
      simp_rw [hent]
      calc ∑ p : n, ∑ q : n, ∑ j : Fin k, (w j : ℂ) * (star (x p) * M j p q * x q)
          = ∑ p : n, ∑ j : Fin k, ∑ q : n, (w j : ℂ) * (star (x p) * M j p q * x q) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ j : Fin k, ∑ p : n, ∑ q : n, (w j : ℂ) * (star (x p) * M j p q * x q) :=
            Finset.sum_comm
        _ = ∑ j : Fin k, (w j : ℂ) * (∑ p : n, ∑ q : n, star (x p) * M j p q * x q) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hrew]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hpos j x)

lemma c224_witness_cexp_cross (t : ℝ) :
    Complex.exp ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (3 / 4 : ℝ) : ℂ)) *
      Complex.exp ((((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (1 / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 3 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * Real.log 3 : ℝ) : ℂ)) := by
  have hlog_add : Real.log (3 / 4 : ℝ) + Real.log (1 / 4 : ℝ) = Real.log (3 / 16 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog_sub : Real.log (3 / 4 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log (3 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hre : Real.exp ((1 / 2 : ℝ) * Real.log (3 / 16 : ℝ)) = Real.sqrt 3 / 4 := by
    have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log (3 / 16 : ℝ))) ^ 2 = (3 / 16 : ℝ) := by
      rw [← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (3 / 16 : ℝ)) = Real.log (3 / 16 : ℝ) := by
        ring
      rw [h2, Real.exp_log (by norm_num)]
    have hsqrt : Real.sqrt (3 / 16 : ℝ) = Real.sqrt 3 / 4 := by
      rw [Real.sqrt_div (by norm_num)]
      have h16 : Real.sqrt (16 : ℝ) = 4 := by
        have h4 : (4 : ℝ) ^ 2 = 16 := by norm_num
        rw [← h4, Real.sqrt_sq (by norm_num)]
      rw [h16]
    calc Real.exp ((1 / 2 : ℝ) * Real.log (3 / 16 : ℝ))
        = Real.sqrt ((Real.exp ((1 / 2 : ℝ) * Real.log (3 / 16 : ℝ))) ^ 2) :=
          (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ = Real.sqrt (3 / 16 : ℝ) := by rw [hsq]
      _ = Real.sqrt 3 / 4 := hsqrt
  rw [← Complex.exp_add, ← hre, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have h1 : ((Real.log (3 / 16 : ℝ) : ℝ) : ℂ) =
      (Real.log (3 / 4 : ℝ) : ℂ) + (Real.log (1 / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, hlog_add]
  have h2 : ((Real.log (3 : ℝ) : ℝ) : ℂ) =
      (Real.log (3 / 4 : ℝ) : ℂ) - (Real.log (1 / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, hlog_sub]
  push_cast
  rw [h1, h2]
  ring

lemma c224_witness_2x2_frob_and_fidelity (M ρ : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (h00 : M 0 0 = ((3 / 4 : ℝ) : ℂ)) (h01 : M 0 1 = z)
    (h10 : M 1 0 = star z) (h11 : M 1 1 = ((1 / 4 : ℝ) : ℂ))
    (hr00 : ρ 0 0 = ((1 / 2 : ℝ) : ℂ)) (hr01 : ρ 0 1 = ((1 / 2 : ℝ) : ℂ))
    (hr10 : ρ 1 0 = ((1 / 2 : ℝ) : ℂ)) (hr11 : ρ 1 1 = ((1 / 2 : ℝ) : ℂ)) :
    (∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq ((M - ρ) i j)) =
      (5 / 8 : ℝ) + 2 * Complex.normSq z - 2 * z.re ∧
    (ρ * M).trace.re = (1 / 2 : ℝ) + z.re := by
  refine ⟨?_, ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.sub_apply, h00, h01, h10, h11, hr00, hr01, hr10, hr11,
      Complex.star_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      h00, h01, h10, h11, hr00, hr01, hr10, hr11, Complex.star_def,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

lemma c224_witness_z0_zstar_eval :
    let z0 : ℂ := ((Real.sqrt 3 / 8 : ℝ) : ℂ) * (1 + Complex.I)
    let zs : ℂ := ((Real.sqrt 6 / 8 : ℝ) : ℂ)
    ((5 / 8 : ℝ) + 2 * Complex.normSq z0 - 2 * z0.re = 13 / 16 - Real.sqrt 3 / 4) ∧
    ((1 / 2 : ℝ) + z0.re = 1 / 2 + Real.sqrt 3 / 8) ∧
    ((5 / 8 : ℝ) + 2 * Complex.normSq zs - 2 * zs.re = 13 / 16 - Real.sqrt 6 / 4) ∧
    ((1 / 2 : ℝ) + zs.re = 1 / 2 + Real.sqrt 6 / 8) := by
  intro z0 zs
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [z0]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    nlinarith [h3]
  · dsimp only [z0]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im, Complex.I_im]
    ring
  · dsimp only [zs]
    simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [h6]
  · dsimp only [zs]
    simp only [Complex.ofReal_re]

lemma c224_comp_channel_trace_herm_psd {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    let C : Matrix ι ι ℂ := fun a b => (K a * ρ * (K b).conjTranspose).trace
    (∑ a : ι, (K a).conjTranspose * K a = 1 → C.trace = ρ.trace) ∧
    (ρ.IsHermitian → C.IsHermitian) ∧
    ((∀ v : n → ℂ, 0 ≤ (∑ p : n, ∑ q : n, star (v p) * ρ p q * v q).re) →
      ∀ x : ι → ℂ, 0 ≤ (∑ a : ι, ∑ b : ι, star (x a) * C a b * x b).re) := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · intro hK
    calc C.trace = ∑ a : ι, (K a * ρ * (K a).conjTranspose).trace := rfl
      _ = ∑ a : ι, ((K a).conjTranspose * K a * ρ).trace := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.trace_mul_comm (K a * ρ) (K a).conjTranspose, Matrix.mul_assoc]
      _ = ((∑ a : ι, (K a).conjTranspose * K a) * ρ).trace := by
          rw [← Matrix.trace_sum, ← Finset.sum_mul]
      _ = ρ.trace := by rw [hK, Matrix.one_mul]
  · intro hρ
    have htr_star : ∀ M : Matrix m m ℂ, star M.trace = M.conjTranspose.trace := by
      intro M
      simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Complex.star_def, map_sum]
    change C.conjTranspose = C
    ext a b
    rw [Matrix.conjTranspose_apply]
    dsimp only [C]
    rw [htr_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.eq, ← Matrix.mul_assoc]
  · intro hρ_quad x
    let A : Matrix n m ℂ := ∑ b : ι, x b • (K b).conjTranspose
    have hAadj : A.conjTranspose = ∑ a : ι, star (x a) • K a := by
      dsimp only [A]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
    have hC :
        (A.conjTranspose * ρ * A).trace =
          ∑ a : ι, ∑ b : ι, star (x a) * C a b * x b := by
      rw [hAadj]
      dsimp only [A, C]
      rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul]
      ring
    have hquad :
        (A.conjTranspose * ρ * A).trace =
          ∑ j : m, ∑ p : n, ∑ q : n, star (A p j) * ρ p q * A q j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ q : n, (∑ p : n, star (A p j) * ρ p q) * A q j
          = ∑ q : n, ∑ p : n, star (A p j) * ρ p q * A q j := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _
        _ = ∑ p : n, ∑ q : n, star (A p j) * ρ p q * A q j := Finset.sum_comm
    rw [← hC, hquad, Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => hρ_quad (fun p => A p j)

lemma c224_kl_defect_comp_channel_identity {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (P : Matrix n n ℂ) (lam : ι → ι → ℂ) (ρ : Matrix n n ℂ)
    (hP2 : P * P = P) (hρP : P * ρ * P = ρ) (a b : ι) :
    (K a * ρ * (K b).conjTranspose).trace - ρ.trace * lam b a =
      ((P * (K b).conjTranspose * K a * P - lam b a • P) * ρ).trace := by
  have h1 : (P * (K b).conjTranspose * K a * P * ρ).trace =
      (K a * ρ * (K b).conjTranspose).trace := by
    calc (P * (K b).conjTranspose * K a * P * ρ).trace
        = (P * ((K b).conjTranspose * K a * P * ρ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (((K b).conjTranspose * K a * P * ρ) * P).trace :=
          Matrix.trace_mul_comm P ((K b).conjTranspose * K a * P * ρ)
      _ = ((K b).conjTranspose * K a * (P * ρ * P)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((K b).conjTranspose * K a * ρ).trace := by rw [hρP]
      _ = ((K b).conjTranspose * (K a * ρ)).trace := by simp only [Matrix.mul_assoc]
      _ = (K a * ρ * (K b).conjTranspose).trace :=
          Matrix.trace_mul_comm (K b).conjTranspose (K a * ρ)
  have h2 : (P * ρ).trace = ρ.trace := by
    calc (P * ρ).trace = (P * (P * ρ * P)).trace := by rw [hρP]
      _ = ((P * P) * ρ * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * ρ * P).trace := by rw [hP2]
      _ = ρ.trace := by rw [hρP]
  rw [Matrix.sub_mul, Matrix.trace_sub, h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, h2]
  ring

lemma c224_isometry_conj_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : V.conjTranspose * V = 1) (A B : Matrix n n ℂ) :
    (V * A * V.conjTranspose) * (V * B * V.conjTranspose) = V * (A * B) * V.conjTranspose := by
  calc (V * A * V.conjTranspose) * (V * B * V.conjTranspose)
      = V * A * (V.conjTranspose * V) * B * V.conjTranspose := by
        simp only [Matrix.mul_assoc]
    _ = V * (A * B) * V.conjTranspose := by
        rw [hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

lemma c224_real_convex_sq_sum {k : ℕ} (w x : Fin k → ℝ)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum : ∑ j : Fin k, w j = 1) :
    (∑ j : Fin k, w j * x j) ^ 2 ≤ ∑ j : Fin k, w j * (x j) ^ 2 := by
  let μ : ℝ := ∑ j : Fin k, w j * x j
  have hnn : 0 ≤ ∑ j : Fin k, w j * (x j - μ) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hexp :
      ∑ j : Fin k, w j * (x j - μ) ^ 2 =
        (∑ j : Fin k, w j * (x j) ^ 2) - μ ^ 2 := by
    have hterm : ∀ j : Fin k,
        w j * (x j - μ) ^ 2 = w j * (x j) ^ 2 - 2 * μ * (w j * x j) + μ ^ 2 * w j := by
      intro j
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    have hμ : ∑ j : Fin k, w j * x j = μ := rfl
    rw [hμ]
    ring
  have hle : μ ^ 2 ≤ ∑ j : Fin k, w j * (x j) ^ 2 := by linarith
  exact hle

lemma c224_complex_convex_normSq_sum {k : ℕ} (w : Fin k → ℝ) (z : Fin k → ℂ)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum : ∑ j : Fin k, w j = 1) :
    Complex.normSq (∑ j : Fin k, (w j : ℂ) * z j) ≤
      ∑ j : Fin k, w j * Complex.normSq (z j) := by
  have hre_eq : (∑ j : Fin k, (w j : ℂ) * z j).re = ∑ j : Fin k, w j * (z j).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him_eq : (∑ j : Fin k, (w j : ℂ) * z j).im = ∑ j : Fin k, w j * (z j).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hre := c224_real_convex_sq_sum w (fun j => (z j).re) hw hsum
  have him := c224_real_convex_sq_sum w (fun j => (z j).im) hw hsum
  have hrhs :
      ∑ j : Fin k, w j * Complex.normSq (z j) =
        (∑ j : Fin k, w j * (z j).re ^ 2) + (∑ j : Fin k, w j * (z j).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_apply]
    ring
  rw [Complex.normSq_apply, hre_eq, him_eq, hrhs, ← sq, ← sq]
  linarith

lemma c224_matrix_frob_dist_sq_convex_mix {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (M : Fin k → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum : ∑ j : Fin k, w j = 1) :
    ∑ p : n, ∑ q : n, Complex.normSq (((∑ j : Fin k, (w j : ℂ) • M j) - ρ) p q) ≤
      ∑ j : Fin k, w j * (∑ p : n, ∑ q : n, Complex.normSq ((M j - ρ) p q)) := by
  have hent : ∀ p q : n,
      ((∑ j : Fin k, (w j : ℂ) • M j) - ρ) p q =
        ∑ j : Fin k, (w j : ℂ) * (M j - ρ) p q := by
    intro p q
    have hρ : ρ p q = ∑ j : Fin k, (w j : ℂ) * ρ p q := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
    calc ((∑ j : Fin k, (w j : ℂ) • M j) - ρ) p q
        = (∑ j : Fin k, ((w j : ℂ) • M j) p q) - (∑ j : Fin k, (w j : ℂ) * ρ p q) := by
          rw [Matrix.sub_apply, Matrix.sum_apply, ← hρ]
      _ = ∑ j : Fin k, (((w j : ℂ) • M j) p q - (w j : ℂ) * ρ p q) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ j : Fin k, (w j : ℂ) * (M j - ρ) p q := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
          ring
  have hle :
      ∑ p : n, ∑ q : n, Complex.normSq (((∑ j : Fin k, (w j : ℂ) • M j) - ρ) p q) ≤
        ∑ p : n, ∑ q : n, ∑ j : Fin k, w j * Complex.normSq ((M j - ρ) p q) := by
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    rw [hent p q]
    exact c224_complex_convex_normSq_sum w (fun j => (M j - ρ) p q) hw hsum
  have hrhs :
      ∑ p : n, ∑ q : n, ∑ j : Fin k, w j * Complex.normSq ((M j - ρ) p q) =
        ∑ j : Fin k, w j * (∑ p : n, ∑ q : n, Complex.normSq ((M j - ρ) p q)) := by
    calc ∑ p : n, ∑ q : n, ∑ j : Fin k, w j * Complex.normSq ((M j - ρ) p q)
        = ∑ p : n, ∑ j : Fin k, ∑ q : n, w j * Complex.normSq ((M j - ρ) p q) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ j : Fin k, ∑ p : n, ∑ q : n, w j * Complex.normSq ((M j - ρ) p q) :=
          Finset.sum_comm
      _ = ∑ j : Fin k, w j * (∑ p : n, ∑ q : n, Complex.normSq ((M j - ρ) p q)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
  exact hrhs ▸ hle

lemma c224_frob_normSq_eq_trace_re {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    (A.conjTranspose * A).trace.re = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by
  have hstar_mul : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := by
    intro z
    apply Complex.ext
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.normSq_apply]
      ring
    · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]
      ring
  have h1 : (A.conjTranspose * A).trace = ∑ j : n, ∑ i : m, (Complex.normSq (A i j) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hstar_mul (A i j)
  rw [h1, Complex.re_sum]
  calc ∑ j : n, (∑ i : m, (Complex.normSq (A i j) : ℂ)).re
      = ∑ j : n, ∑ i : m, Complex.normSq (A i j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    _ = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := Finset.sum_comm

lemma c224_complex_normSq_sub (a b : ℂ) :
    Complex.normSq (a - b) =
      Complex.normSq a + Complex.normSq b - 2 * (a * star b).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma c224_complex_cauchy_schwarz {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Complex.normSq (∑ i : ι, star (u i) * v i) ≤
      (∑ i : ι, Complex.normSq (u i)) * (∑ i : ι, Complex.normSq (v i)) := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, Complex.normSq (u i * v j - u j * v i) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [Complex.normSq_apply]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hnm : ∀ a b : ℂ, Complex.normSq (a * b) = Complex.normSq a * Complex.normSq b := by
    intro a b
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hstar_mul : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
    intro z
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  have hterm : ∀ i j : ι,
      Complex.normSq (u i * v j - u j * v i) =
        Complex.normSq (u i) * Complex.normSq (v j) +
          Complex.normSq (u j) * Complex.normSq (v i) -
            2 * (star (star (u i) * v i) * (star (u j) * v j)).re := by
    intro i j
    rw [c224_complex_normSq_sub, hnm, hnm]
    have hcross : (u i * v j) * star (u j * v i) =
        star (star (u i) * v i) * (star (u j) * v j) := by
      simp only [star_mul, star_star]
      ring
    rw [hcross]
  have hS1 :
      ∑ i : ι, ∑ j : ι, Complex.normSq (u i) * Complex.normSq (v j) =
        (∑ i : ι, Complex.normSq (u i)) * (∑ j : ι, Complex.normSq (v j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hS2 :
      ∑ i : ι, ∑ j : ι, Complex.normSq (u j) * Complex.normSq (v i) =
        (∑ i : ι, Complex.normSq (u i)) * (∑ j : ι, Complex.normSq (v j)) := by
    rw [Finset.sum_comm]
    exact hS1
  have hS3 :
      ∑ i : ι, ∑ j : ι, (star (star (u i) * v i) * (star (u j) * v j)).re =
        Complex.normSq (∑ i : ι, star (u i) * v i) := by
    have hsumC :
        ∑ i : ι, ∑ j : ι, star (star (u i) * v i) * (star (u j) * v j) =
          star (∑ i : ι, star (u i) * v i) * (∑ j : ι, star (u j) * v j) := by
      rw [Complex.star_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have hre :
        (∑ i : ι, ∑ j : ι, star (star (u i) * v i) * (star (u j) * v j)).re =
          ∑ i : ι, ∑ j : ι, (star (star (u i) * v i) * (star (u j) * v j)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Complex.re_sum]
    rw [← hre, hsumC, hstar_mul]
  have hexp :
      ∑ i : ι, ∑ j : ι, Complex.normSq (u i * v j - u j * v i) =
        2 * ((∑ i : ι, Complex.normSq (u i)) * (∑ j : ι, Complex.normSq (v j)) -
          Complex.normSq (∑ i : ι, star (u i) * v i)) := by
    have hS3' :
        ∑ i : ι, ∑ j : ι, 2 * (star (star (u i) * v i) * (star (u j) * v j)).re =
          2 * Complex.normSq (∑ i : ι, star (u i) * v i) := by
      simp_rw [← Finset.mul_sum]
      rw [hS3]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hS1, hS2, hS3']
    ring
  linarith

lemma c224_matrix_frob_cauchy_schwarz {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) :
    Complex.normSq ((A.conjTranspose * B).trace) ≤
      (∑ i : m, ∑ j : n, Complex.normSq (A i j)) *
        (∑ i : m, ∑ j : n, Complex.normSq (B i j)) := by
  have htr : (A.conjTranspose * B).trace =
      ∑ p : m × n, star (A p.1 p.2) * B p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hA : ∑ p : m × n, Complex.normSq (A p.1 p.2) =
      ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by
    rw [Fintype.sum_prod_type]
  have hB : ∑ p : m × n, Complex.normSq (B p.1 p.2) =
      ∑ i : m, ∑ j : n, Complex.normSq (B i j) := by
    rw [Fintype.sum_prod_type]
  rw [htr, ← hA, ← hB]
  exact c224_complex_cauchy_schwarz (fun p : m × n => A p.1 p.2) (fun p : m × n => B p.1 p.2)

lemma c224_matrix_trace_mul_cauchy_schwarz {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℂ) (B : Matrix m n ℂ) :
    Complex.normSq ((A * B).trace) ≤
      (∑ i : n, ∑ j : m, Complex.normSq (A i j)) *
        (∑ i : m, ∑ j : n, Complex.normSq (B i j)) := by
  have hcs := c224_matrix_frob_cauchy_schwarz A.conjTranspose B
  rw [Matrix.conjTranspose_conjTranspose] at hcs
  have hA : ∑ i : m, ∑ j : n, Complex.normSq (A.conjTranspose i j) =
      ∑ i : n, ∑ j : m, Complex.normSq (A i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply]
    simp only [Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rwa [hA] at hcs

lemma c224_matrix_trace_mul_re_sq_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℂ) (B : Matrix m n ℂ) :
    ((A * B).trace.re) ^ 2 ≤
      (∑ i : n, ∑ j : m, Complex.normSq (A i j)) *
        (∑ i : m, ∑ j : n, Complex.normSq (B i j)) := by
  have h1 : ((A * B).trace.re) ^ 2 ≤ Complex.normSq ((A * B).trace) := by
    rw [Complex.normSq_apply, sq]
    linarith [mul_self_nonneg ((A * B).trace.im)]
  exact le_trans h1 (c224_matrix_trace_mul_cauchy_schwarz A B)

lemma c224_hermitian_frob_dist_sq_expand {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i : n, ∑ j : n, Complex.normSq ((A - B) i j) =
      (∑ i : n, ∑ j : n, Complex.normSq (A i j)) +
        (∑ i : n, ∑ j : n, Complex.normSq (B i j)) -
          2 * (B * A).trace.re := by
  rw [← c224_frob_normSq_eq_trace_re (A - B),
    ← c224_frob_normSq_eq_trace_re A, ← c224_frob_normSq_eq_trace_re B]
  have hAB : (A - B).conjTranspose = A - B := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.sub_apply, star_sub]
    have h1 : star (A j i) = A i j := by
      simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq i) j
    have h2 : star (B j i) = B i j := by
      simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB.eq i) j
    rw [h1, h2]
  rw [hAB, hA.eq, hB.eq]
  have hmul : (A - B) * (A - B) = A * A - A * B - B * A + B * B := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm A B, Complex.add_re, Complex.sub_re, Complex.sub_re]
  ring

lemma c224_pure_state_frob_normSq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hidem : ρ * ρ = ρ) (htr : ρ.trace = 1) :
    ∑ i : n, ∑ j : n, Complex.normSq (ρ i j) = 1 := by
  rw [← c224_frob_normSq_eq_trace_re ρ, hρ.eq, hidem, htr, Complex.one_re]

lemma c224_spectral_density_frob_normSq_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ)
    (hU2 : U.conjTranspose * U = 1)
    (hd_nn : ∀ i : n, 0 ≤ d i) (hd_sum : ∑ i : n, d i = 1) :
    let τ : Matrix n n ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose
    ∑ i : n, ∑ j : n, Complex.normSq (τ i j) ≤ 1 := by
  intro τ
  rw [← c224_frob_normSq_eq_trace_re τ]
  have hτH : τ.conjTranspose = τ := by
    dsimp only [τ]
    rw [c224_spectral_func_conjTranspose]
    refine congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose) (funext fun i => ?_)
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsq : τ.conjTranspose * τ =
      U * Matrix.diagonal (fun i => ((d i * d i : ℝ) : ℂ)) * U.conjTranspose := by
    rw [hτH]
    dsimp only [τ]
    rw [c224_spectral_func_mul _ _ _ hU2]
    refine congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose) (funext fun i => ?_)
    rw [Complex.ofReal_mul]
  have htr : (τ.conjTranspose * τ).trace =
      ∑ i : n, ((d i * d i : ℝ) : ℂ) := by
    rw [hsq]
    calc (U * Matrix.diagonal (fun i => ((d i * d i : ℝ) : ℂ)) * U.conjTranspose).trace
        = (U.conjTranspose * (U * Matrix.diagonal (fun i => ((d i * d i : ℝ) : ℂ)))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((U.conjTranspose * U) * Matrix.diagonal (fun i => ((d i * d i : ℝ) : ℂ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => ((d i * d i : ℝ) : ℂ))).trace := by
          rw [hU2, Matrix.one_mul]
      _ = ∑ i : n, ((d i * d i : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ite_true]
  have hre : (τ.conjTranspose * τ).trace.re = ∑ i : n, d i * d i := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [hre, ← hd_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle1 : d i ≤ 1 := by
    rw [← hd_sum]
    exact Finset.single_le_sum (fun j _ => hd_nn j) (Finset.mem_univ i)
  nlinarith [hd_nn i, hle1]

lemma c224_pure_state_fidelity_frob_chain {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) (hidem : ρ * ρ = ρ) (htr : ρ.trace = 1)
    (hτ : τ.IsHermitian) (hτ_norm : ∑ i : n, ∑ j : n, Complex.normSq (τ i j) ≤ 1) :
    (1 - (ρ * τ).trace.re) ^ 2 ≤ ∑ i : n, ∑ j : n, Complex.normSq ((τ - ρ) i j) ∧
    (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, Complex.normSq ((τ - ρ) i j)) ≤ 1 - (ρ * τ).trace.re := by
  have hρ_norm : ∑ i : n, ∑ j : n, Complex.normSq (ρ i j) = 1 :=
    c224_pure_state_frob_normSq ρ hρ hidem htr
  have hexp : ∑ i : n, ∑ j : n, Complex.normSq ((τ - ρ) i j) =
      (∑ i : n, ∑ j : n, Complex.normSq (τ i j)) + 1 - 2 * (ρ * τ).trace.re := by
    rw [c224_hermitian_frob_dist_sq_expand τ ρ hτ hρ, hρ_norm]
  refine ⟨?_, ?_⟩
  · have hdiff : (ρ * (ρ - τ)).trace.re = 1 - (ρ * τ).trace.re := by
      rw [Matrix.mul_sub, hidem, Matrix.trace_sub, htr, Complex.sub_re, Complex.one_re]
    have hsymm :
        ∑ i : n, ∑ j : n, Complex.normSq ((ρ - τ) i j) =
          ∑ i : n, ∑ j : n, Complex.normSq ((τ - ρ) i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sub_apply, Matrix.sub_apply]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hcs := c224_matrix_trace_mul_re_sq_le ρ (ρ - τ)
    rw [hdiff, hρ_norm, one_mul, hsymm] at hcs
    exact hcs
  · linarith

lemma c224_stinespring_partial_traces {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    let V : Matrix (m × ι) n ℂ := fun p j => K p.2 p.1 j
    (V.conjTranspose * V = ∑ a : ι, (K a).conjTranspose * K a) ∧
    (∀ a b : ι,
      ∑ x : m, (V * ρ * V.conjTranspose) (x, a) (x, b) =
        (K a * ρ * (K b).conjTranspose).trace) ∧
    (∀ x y : m,
      ∑ a : ι, (V * ρ * V.conjTranspose) (x, a) (y, a) =
        (∑ a : ι, K a * ρ * (K a).conjTranspose) x y) := by
  intro V
  have hV_ent : ∀ (x : m) (a : ι) (j : n), V (x, a) j = K a x j := fun _ _ _ => rfl
  have hent : ∀ (x y : m) (a b : ι),
      (V * ρ * V.conjTranspose) (x, a) (y, b) =
        (K a * ρ * (K b).conjTranspose) x y := by
    intro x y a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hV_ent]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hV_ent]
  · intro a b
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun x _ => hent x x a b
  · intro x y
    rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ => hent x y a a

lemma c224_kl_defect_comp_channel_leakage_bounds {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (P : Matrix n n ℂ) (lam : ι → ι → ℂ) (ρ : Matrix n n ℂ)
    (hP2 : P * P = P) (hρP : P * ρ * P = ρ) :
    (∀ a b : ι,
      Complex.normSq ((K a * ρ * (K b).conjTranspose).trace - ρ.trace * lam b a) ≤
        (∑ i : n, ∑ j : n,
          Complex.normSq ((P * (K b).conjTranspose * K a * P - lam b a • P) i j)) *
          (∑ i : n, ∑ j : n, Complex.normSq (ρ i j))) ∧
    ((∀ a b : ι, P * (K b).conjTranspose * K a * P = lam b a • P) →
      ∀ a b : ι, (K a * ρ * (K b).conjTranspose).trace = ρ.trace * lam b a) ∧
    (∑ a : ι, ∑ b : ι,
        Complex.normSq ((K a * ρ * (K b).conjTranspose).trace - ρ.trace * lam b a) ≤
      (∑ a : ι, ∑ b : ι, ∑ i : n, ∑ j : n,
        Complex.normSq ((P * (K b).conjTranspose * K a * P - lam b a • P) i j)) *
        (∑ i : n, ∑ j : n, Complex.normSq (ρ i j))) := by
  have hpt : ∀ a b : ι,
      Complex.normSq ((K a * ρ * (K b).conjTranspose).trace - ρ.trace * lam b a) ≤
        (∑ i : n, ∑ j : n,
          Complex.normSq ((P * (K b).conjTranspose * K a * P - lam b a • P) i j)) *
          (∑ i : n, ∑ j : n, Complex.normSq (ρ i j)) := by
    intro a b
    rw [c224_kl_defect_comp_channel_identity K P lam ρ hP2 hρP a b]
    exact c224_matrix_trace_mul_cauchy_schwarz _ _
  refine ⟨hpt, ?_, ?_⟩
  · intro hkl a b
    have hid := c224_kl_defect_comp_channel_identity K P lam ρ hP2 hρP a b
    rw [hkl a b, sub_self, Matrix.zero_mul, Matrix.trace_zero] at hid
    exact sub_eq_zero.mp hid
  · calc ∑ a : ι, ∑ b : ι,
          Complex.normSq ((K a * ρ * (K b).conjTranspose).trace - ρ.trace * lam b a)
        ≤ ∑ a : ι, ∑ b : ι,
            (∑ i : n, ∑ j : n,
              Complex.normSq ((P * (K b).conjTranspose * K a * P - lam b a • P) i j)) *
              (∑ i : n, ∑ j : n, Complex.normSq (ρ i j)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
      _ = (∑ a : ι, ∑ b : ι, ∑ i : n, ∑ j : n,
            Complex.normSq ((P * (K b).conjTranspose * K a * P - lam b a • P) i j)) *
            (∑ i : n, ∑ j : n, Complex.normSq (ρ i j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]

lemma c224_witness_offdiag_eval :
    let t_star : ℝ := -Real.pi / (4 * Real.log 3)
    let f : ℝ → ℂ := fun t =>
      ((1 / 2 : ℝ) : ℂ) * (1 + Complex.I) *
        (Complex.exp ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (3 / 4 : ℝ) : ℂ)) *
          Complex.exp ((((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
            (Real.log (1 / 4 : ℝ) : ℂ)))
    f 0 = ((Real.sqrt 3 / 8 : ℝ) : ℂ) * (1 + Complex.I) ∧
    f t_star = ((Real.sqrt 6 / 8 : ℝ) : ℂ) := by
  intro t_star f
  refine ⟨?_, ?_⟩
  · dsimp only [f]
    rw [c224_witness_cexp_cross 0]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    push_cast
    ring
  · dsimp only [f]
    rw [c224_witness_cexp_cross t_star]
    have hts : (1 + Complex.I) * Complex.exp (Complex.I * ((t_star * Real.log 3 : ℝ) : ℂ)) =
        (Real.sqrt 2 : ℂ) := c224_phase_flip_exp_tstar.2
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    calc ((1 / 2 : ℝ) : ℂ) * (1 + Complex.I) *
          (((Real.sqrt 3 / 4 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((t_star * Real.log 3 : ℝ) : ℂ)))
        = ((1 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 4 : ℝ) : ℂ) *
            ((1 + Complex.I) * Complex.exp (Complex.I * ((t_star * Real.log 3 : ℝ) : ℂ))) := by
          ring
      _ = ((1 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 4 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) := by
          rw [hts]
      _ = (((Real.sqrt 3 * Real.sqrt 2) / 8 : ℝ) : ℂ) := by
          push_cast
          ring
      _ = ((Real.sqrt 6 / 8 : ℝ) : ℂ) := by
          rw [h6]

lemma c224_sum_sq_le_sq_sum_of_nonneg {n : Type*} [Fintype n] (f : n → ℝ)
    (hf : ∀ i : n, 0 ≤ f i) :
    ∑ i : n, (f i) ^ 2 ≤ (∑ i : n, f i) ^ 2 := by
  calc ∑ i : n, (f i) ^ 2
      = ∑ i : n, f i * f i := Finset.sum_congr rfl fun i _ => sq (f i)
    _ ≤ ∑ i : n, f i * (∑ j : n, f j) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)) (hf i)
    _ = (∑ i : n, f i) ^ 2 := by rw [← Finset.sum_mul, ← sq]

lemma c224_traceless_eigen_frob_le_two_sq_trace_dist {n : Type*} [Fintype n] (lam : n → ℝ)
    (htr : ∑ i : n, lam i = 0) :
    (1 / 2 : ℝ) * (∑ i : n, (lam i) ^ 2) ≤ ((1 / 2 : ℝ) * ∑ i : n, |lam i|) ^ 2 := by
  let p : n → ℝ := fun i => max (lam i) 0
  let q : n → ℝ := fun i => max (-lam i) 0
  have hp_nn : ∀ i : n, 0 ≤ p i := fun i => le_max_right (lam i) 0
  have hq_nn : ∀ i : n, 0 ≤ q i := fun i => le_max_right (-lam i) 0
  have hsub : ∀ i : n, lam i = p i - q i := by
    intro i
    dsimp only [p, q]
    rcases le_total (lam i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -lam i)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith : -lam i ≤ (0 : ℝ))]
      ring
  have habs : ∀ i : n, |lam i| = p i + q i := by
    intro i
    dsimp only [p, q]
    rcases le_total (lam i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -lam i)]
      ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -lam i ≤ (0 : ℝ))]
      ring
  have hsq : ∀ i : n, (lam i) ^ 2 = (p i) ^ 2 + (q i) ^ 2 := by
    intro i
    dsimp only [p, q]
    rcases le_total (lam i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -lam i)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith : -lam i ≤ (0 : ℝ))]
      ring
  have hpq_eq : ∑ i : n, p i = ∑ i : n, q i := by
    have h0 : ∑ i : n, (p i - q i) = 0 := by
      calc ∑ i : n, (p i - q i) = ∑ i : n, lam i := Finset.sum_congr rfl fun i _ => (hsub i).symm
        _ = 0 := htr
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have habs_sum : (1 / 2 : ℝ) * ∑ i : n, |lam i| = ∑ i : n, p i := by
    have h1 : ∑ i : n, |lam i| = ∑ i : n, p i + ∑ i : n, q i := by
      calc ∑ i : n, |lam i| = ∑ i : n, (p i + q i) := Finset.sum_congr rfl fun i _ => habs i
        _ = ∑ i : n, p i + ∑ i : n, q i := Finset.sum_add_distrib
    linarith
  have hsq_sum : ∑ i : n, (lam i) ^ 2 = (∑ i : n, (p i) ^ 2) + (∑ i : n, (q i) ^ 2) := by
    calc ∑ i : n, (lam i) ^ 2 = ∑ i : n, ((p i) ^ 2 + (q i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hsq i
      _ = (∑ i : n, (p i) ^ 2) + (∑ i : n, (q i) ^ 2) := Finset.sum_add_distrib
  have hp_le := c224_sum_sq_le_sq_sum_of_nonneg p hp_nn
  have hq_le := c224_sum_sq_le_sq_sum_of_nonneg q hq_nn
  rw [← hpq_eq] at hq_le
  rw [habs_sum, hsq_sum]
  linarith

lemma c224_spectral_frob_normSq_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) (hU2 : U.conjTranspose * U = 1) :
    let A : Matrix n n ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose
    ∑ i : n, ∑ j : n, Complex.normSq (A i j) = ∑ i : n, (d i) ^ 2 := by
  intro A
  rw [← c224_frob_normSq_eq_trace_re A]
  have hAH : A.conjTranspose = A := by
    dsimp only [A]
    rw [c224_spectral_func_conjTranspose]
    refine congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose) (funext fun i => ?_)
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsq : A.conjTranspose * A =
      U * Matrix.diagonal (fun i => (((d i) ^ 2 : ℝ) : ℂ)) * U.conjTranspose := by
    rw [hAH]
    dsimp only [A]
    rw [c224_spectral_func_mul _ _ _ hU2]
    refine congrArg (fun g => U * Matrix.diagonal g * U.conjTranspose) (funext fun i => ?_)
    rw [← Complex.ofReal_mul, ← sq]
  have htr : (A.conjTranspose * A).trace = ∑ i : n, (((d i) ^ 2 : ℝ) : ℂ) := by
    rw [hsq]
    calc (U * Matrix.diagonal (fun i => (((d i) ^ 2 : ℝ) : ℂ)) * U.conjTranspose).trace
        = (U.conjTranspose * (U * Matrix.diagonal (fun i => (((d i) ^ 2 : ℝ) : ℂ)))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((U.conjTranspose * U) * Matrix.diagonal (fun i => (((d i) ^ 2 : ℝ) : ℂ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (((d i) ^ 2 : ℝ) : ℂ))).trace := by
          rw [hU2, Matrix.one_mul]
      _ = ∑ i : n, (((d i) ^ 2 : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ite_true]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

lemma c224_spectral_traceless_frob_le_trace_dist_sq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) (hU2 : U.conjTranspose * U = 1)
    (htr : ∑ i : n, d i = 0) :
    let Δ : Matrix n n ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose
    (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, Complex.normSq (Δ i j)) ≤
      ((1 / 2 : ℝ) * ∑ i : n, |d i|) ^ 2 := by
  intro Δ
  have hfrob := c224_spectral_frob_normSq_eq U d hU2
  dsimp only at hfrob
  dsimp only [Δ]
  rw [hfrob]
  exact c224_traceless_eigen_frob_le_two_sq_trace_dist d htr

lemma c224_trace_dist_sq_to_frob_and_neg_two_log_fidelity (E_frob T F Δ : ℝ)
    (hET : (1 / 2 : ℝ) * E_frob ≤ T ^ 2)
    (hTF : T ^ 2 ≤ 1 - F ^ 2)
    (hFpos : 0 < F)
    (hJRSWW : -2 * Real.log F ≤ Δ) :
    (1 / 2 : ℝ) * E_frob ≤ Δ := by
  have hFsq_pos : 0 < F ^ 2 := by nlinarith
  have hlog : Real.log (F ^ 2) ≤ F ^ 2 - 1 := by
    have h1 := Real.add_one_le_exp (Real.log (F ^ 2))
    rw [Real.exp_log hFsq_pos] at h1
    linarith
  have hlog_pow : Real.log (F ^ 2) = 2 * Real.log F := by
    rw [sq, Real.log_mul (ne_of_gt hFpos) (ne_of_gt hFpos)]
    ring
  linarith

lemma c224_pure_state_mixture_jrsww_frob_bound {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (ρ : Matrix n n ℂ) (w : Fin k → ℝ) (M : Fin k → Matrix n n ℂ) (Δ : ℝ)
    (hρ : ρ.IsHermitian) (hidem : ρ * ρ = ρ) (htr : ρ.trace = 1)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum_w : ∑ j : Fin k, w j = 1)
    (hMH : ∀ j : Fin k, (M j).IsHermitian)
    (hMnorm : ∀ j : Fin k, ∑ p : n, ∑ q : n, Complex.normSq (M j p q) ≤ 1)
    (hFpos : 0 < (ρ * (∑ j : Fin k, (w j : ℂ) • M j)).trace.re)
    (hJRSWW : -2 * Real.log ((ρ * (∑ j : Fin k, (w j : ℂ) • M j)).trace.re) ≤ Δ) :
    let τ_mix : Matrix n n ℂ := ∑ j : Fin k, (w j : ℂ) • M j
    Real.exp (-(Δ / 2)) ≤ (ρ * τ_mix).trace.re ∧
    (∑ p : n, ∑ q : n, Complex.normSq ((τ_mix - ρ) p q)) ≤ Δ ∧
    (1 / 2 : ℝ) * (∑ p : n, ∑ q : n, Complex.normSq ((τ_mix - ρ) p q)) ≤ Δ := by
  intro τ_mix
  have hlin : (ρ * τ_mix).trace.re = ∑ j : Fin k, w j * (ρ * M j).trace.re :=
    c224_convex_mix_fidelity_linear ρ w M
  have hE_nn : 0 ≤ ∑ p : n, ∑ q : n, Complex.normSq ((τ_mix - ρ) p q) := by
    refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
    rw [Complex.normSq_apply]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hE_conv :
      ∑ p : n, ∑ q : n, Complex.normSq ((τ_mix - ρ) p q) ≤
        ∑ j : Fin k, w j * (∑ p : n, ∑ q : n, Complex.normSq ((M j - ρ) p q)) :=
    c224_matrix_frob_dist_sq_convex_mix w M ρ hw hsum_w
  have hchain : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      (1 / 2 : ℝ) * (∑ p : n, ∑ q : n, Complex.normSq ((M j - ρ) p q)) ≤
        1 - (ρ * M j).trace.re := fun j _ =>
    (c224_pure_state_fidelity_frob_chain ρ (M j) hρ hidem htr (hMH j) (hMnorm j)).2
  have hFpos' : 0 < ∑ j ∈ (Finset.univ : Finset (Fin k)), w j * (ρ * M j).trace.re := by
    rw [← hlin]
    exact hFpos
  have hJRSWW' :
      -2 * Real.log (∑ j ∈ (Finset.univ : Finset (Fin k)), w j * (ρ * M j).trace.re) ≤ Δ := by
    rw [← hlin]
    exact hJRSWW
  have hres := c223_jrsww_mixture_frob_bound (Finset.univ : Finset (Fin k))
    w (fun j => (ρ * M j).trace.re)
    (fun j => ∑ p : n, ∑ q : n, Complex.normSq ((M j - ρ) p q))
    (∑ p : n, ∑ q : n, Complex.normSq ((τ_mix - ρ) p q)) Δ
    (fun j _ => hw j) hsum_w hE_nn hE_conv hchain hFpos' hJRSWW'
  rw [← hlin] at hres
  exact hres

lemma c224_hilbert_schmidt_submul {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    ∑ i : l, ∑ k : n, Complex.normSq ((A * B) i k) ≤
      (∑ i : l, ∑ j : m, Complex.normSq (A i j)) *
        (∑ j : m, ∑ k : n, Complex.normSq (B j k)) := by
  have hent : ∀ (i : l) (k : n),
      Complex.normSq ((A * B) i k) ≤
        (∑ j : m, Complex.normSq (A i j)) * (∑ j : m, Complex.normSq (B j k)) := by
    intro i k
    have hmul : (A * B) i k = ∑ j : m, star (star (A i j)) * B j k := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => by rw [star_star]
    have hcs := c224_complex_cauchy_schwarz (fun j : m => star (A i j)) (fun j : m => B j k)
    have hstar : ∑ j : m, Complex.normSq (star (A i j)) = ∑ j : m, Complex.normSq (A i j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.star_def, Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
      ring
    rw [← hmul, hstar] at hcs
    exact hcs
  calc ∑ i : l, ∑ k : n, Complex.normSq ((A * B) i k)
      ≤ ∑ i : l, ∑ k : n,
          (∑ j : m, Complex.normSq (A i j)) * (∑ j : m, Complex.normSq (B j k)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hent i k
    _ = ∑ i : l, (∑ j : m, Complex.normSq (A i j)) *
          (∑ k : n, ∑ j : m, Complex.normSq (B j k)) := by
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ i : l, ∑ j : m, Complex.normSq (A i j)) *
          (∑ k : n, ∑ j : m, Complex.normSq (B j k)) := by
        rw [← Finset.sum_mul]
    _ = (∑ i : l, ∑ j : m, Complex.normSq (A i j)) *
          (∑ j : m, ∑ k : n, Complex.normSq (B j k)) := by
        congr 1
        exact Finset.sum_comm

lemma c224_isometry_frob_normSq_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (A : Matrix n n ℂ) (hV : V.conjTranspose * V = 1) :
    ∑ i : m, ∑ j : m, Complex.normSq ((V * A * V.conjTranspose) i j) =
      ∑ i : n, ∑ j : n, Complex.normSq (A i j) := by
  rw [← c224_frob_normSq_eq_trace_re (V * A * V.conjTranspose),
    ← c224_frob_normSq_eq_trace_re A]
  have h1 : (V * A * V.conjTranspose).conjTranspose = V * A.conjTranspose * V.conjTranspose := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc]
  have h2 : (V * A * V.conjTranspose).conjTranspose * (V * A * V.conjTranspose) =
      V * (A.conjTranspose * A) * V.conjTranspose := by
    rw [h1]
    exact c224_isometry_conj_mul V hV A.conjTranspose A
  have htr : ((V * A * V.conjTranspose).conjTranspose * (V * A * V.conjTranspose)).trace =
      (A.conjTranspose * A).trace := by
    rw [h2]
    calc (V * (A.conjTranspose * A) * V.conjTranspose).trace
        = (V.conjTranspose * (V * (A.conjTranspose * A))).trace := Matrix.trace_mul_comm _ _
      _ = ((V.conjTranspose * V) * (A.conjTranspose * A)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A.conjTranspose * A).trace := by rw [hV, Matrix.one_mul]
  rw [htr]

lemma c224_weighted_avg_exists_le {k : ℕ} (w f : Fin k → ℝ) (B : ℝ)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum : ∑ j : Fin k, w j = 1)
    (havg : ∑ j : Fin k, w j * f j ≤ B) :
    ∃ j₀ : Fin k, f j₀ ≤ B := by
  by_contra h
  have hgt : ∀ j : Fin k, B < f j := fun j => not_le.mp (fun hj => h ⟨j, hj⟩)
  have hlt : ∑ j : Fin k, w j * B < ∑ j : Fin k, w j * f j := by
    have hne : ∃ j₀ : Fin k, 0 < w j₀ := by
      by_contra h0
      have hle : ∀ j : Fin k, w j ≤ 0 := fun j => not_lt.mp (fun hj => h0 ⟨j, hj⟩)
      have hzero : ∑ j : Fin k, w j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hle j) (hw j)
      linarith
    rcases hne with ⟨j₀, hj₀⟩
    exact Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (le_of_lt (hgt j)) (hw j))
      ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hgt j₀) hj₀⟩
  have hB : ∑ j : Fin k, w j * B = B := by
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith

lemma c224_singleton_mixture_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Fin 1 → Matrix n n ℂ) :
    ∑ j : Fin 1, (((1 : ℝ) : ℂ) • M j) = M 0 := by
  rw [Fin.sum_univ_one, Complex.ofReal_one, one_smul]

lemma c224_frob_dist_sq_eq_sum_normSq_comm {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) :
    (∑ i : n, ∑ j : n, Complex.normSq ((A - B) i j)) =
      ∑ i : n, ∑ j : n, Complex.normSq ((B - A) i j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma c224_fuchs_van_de_graaf_pure_state {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) (hidem : ρ * ρ = ρ) (htr : ρ.trace = 1)
    (hτ : τ.IsHermitian) (hτ_norm : ∑ i : n, ∑ j : n, Complex.normSq (τ i j) ≤ 1)
    (hFnn : 0 ≤ (ρ * τ).trace.re) :
    (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, Complex.normSq ((τ - ρ) i j)) ≤
      1 - (Real.sqrt ((ρ * τ).trace.re)) ^ 2 := by
  rw [Real.sq_sqrt hFnn]
  exact (c224_pure_state_fidelity_frob_chain ρ τ hρ hidem htr hτ hτ_norm).2

lemma c224_jrsww_frob_pinsker_of_neg_two_log_fidelity {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) (F Δ : ℝ)
    (hU2 : U.conjTranspose * U = 1) (htr : ∑ i : n, d i = 0)
    (hTF : ((1 / 2 : ℝ) * ∑ i : n, |d i|) ^ 2 ≤ 1 - F ^ 2)
    (hFpos : 0 < F) (hJRSWW : -2 * Real.log F ≤ Δ) :
    let D : Matrix n n ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose
    (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, Complex.normSq (D i j)) ≤ Δ := by
  intro D
  have hET : (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, Complex.normSq (D i j)) ≤
      ((1 / 2 : ℝ) * ∑ i : n, |d i|) ^ 2 :=
    c224_spectral_traceless_frob_le_trace_dist_sq U d hU2 htr
  exact c224_trace_dist_sq_to_frob_and_neg_two_log_fidelity
    (∑ i : n, ∑ j : n, Complex.normSq (D i j))
    ((1 / 2 : ℝ) * ∑ i : n, |d i|) F Δ hET hTF hFpos hJRSWW

lemma c224_one_sub_exp_neg_le (Δ : ℝ) :
    1 - Real.exp (-Δ) ≤ Δ ∧ 1 - Real.exp (-(Δ / 2)) ≤ Δ / 2 := by
  have h1 := Real.add_one_le_exp (-Δ)
  have h2 := Real.add_one_le_exp (-(Δ / 2))
  exact ⟨by linarith, by linarith⟩

lemma c224_frob_dist_sq_triangle_sq {n : Type*} [Fintype n]
    (A B C : Matrix n n ℂ) :
    (∑ i : n, ∑ j : n, Complex.normSq ((A - C) i j)) ≤
      2 * (∑ i : n, ∑ j : n, Complex.normSq ((A - B) i j)) +
        2 * (∑ i : n, ∑ j : n, Complex.normSq ((B - C) i j)) := by
  have hent : ∀ i j : n,
      Complex.normSq ((A - C) i j) ≤
        2 * Complex.normSq ((A - B) i j) + 2 * Complex.normSq ((B - C) i j) := by
    intro i j
    simp only [Matrix.sub_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg ((A i j).re - 2 * (B i j).re + (C i j).re),
      sq_nonneg ((A i j).im - 2 * (B i j).im + (C i j).im)]
  have hsum :
      ∑ i : n, ∑ j : n, Complex.normSq ((A - C) i j) ≤
        ∑ i : n, ∑ j : n,
          (2 * Complex.normSq ((A - B) i j) + 2 * Complex.normSq ((B - C) i j)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
  have hrhs :
      ∑ i : n, ∑ j : n,
          (2 * Complex.normSq ((A - B) i j) + 2 * Complex.normSq ((B - C) i j)) =
        2 * (∑ i : n, ∑ j : n, Complex.normSq ((A - B) i j)) +
          2 * (∑ i : n, ∑ j : n, Complex.normSq ((B - C) i j)) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact hrhs ▸ hsum

lemma c225_frob_normSq_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    aqecFrobNormSq A = ∑ i : n, ∑ j : n, Complex.normSq (A i j) := rfl

lemma c225_frob_distSq_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    aqecFrobDistSq A B = ∑ i : n, ∑ j : n, Complex.normSq ((A - B) i j) := rfl

lemma c225_trace_sum_eq {ι n : Type*} [Fintype ι] [Fintype n]
    (f : ι → Matrix n n ℂ) :
    (∑ a : ι, f a).trace = ∑ a : ι, (f a).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
  exact Finset.sum_comm

lemma c225_matrix_trace_mul_normSq_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℂ) (B : Matrix m n ℂ) :
    Complex.normSq ((A * B).trace) ≤
      (∑ i : n, ∑ j : m, Complex.normSq (A i j)) *
        (∑ i : m, ∑ j : n, Complex.normSq (B i j)) := by
  set z : ℂ := (A * B).trace
  have hS1 : 0 ≤ ∑ i : n, ∑ j : m, Complex.normSq (A i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hS2 : 0 ≤ ∑ i : m, ∑ j : n, Complex.normSq (B i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  by_cases hz : Complex.normSq z = 0
  · rw [hz]
    exact mul_nonneg hS1 hS2
  · have hzpos : 0 < Complex.normSq z :=
      lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm hz)
    have hcs := c224_matrix_trace_mul_re_sq_le (star z • A) B
    have htr : ((star z • A) * B).trace.re = Complex.normSq z := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      change (star z * z).re = Complex.normSq z
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    have hnorm :
        ∑ i : n, ∑ j : m, Complex.normSq ((star z • A) i j) =
          Complex.normSq z * ∑ i : n, ∑ j : m, Complex.normSq (A i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
        Complex.star_def, Complex.normSq_conj]
    rw [htr, hnorm, mul_assoc] at hcs
    nlinarith

lemma c225_sqrt_div_mul_sqrt_eq {V : ℝ} (hV : 0 < V) (ε : ℝ) (N : ℕ) :
    Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) =
      Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N : ℕ) : ℝ) := by
  rw [Real.sqrt_div hV.le, div_mul_eq_mul_div, ← Real.sqrt_mul hV.le]
  have hring : V * (2 * Real.log (1 / ε)) = 2 * V * Real.log (1 / ε) := by ring
  rw [hring]

lemma c225_sqrt_div_le_iff {A δ : ℝ} {N : ℕ}
    (hA : 0 < A) (hδ : 0 < δ) (hN : 1 ≤ N) :
    Real.sqrt A / Real.sqrt ((N : ℕ) : ℝ) ≤ δ ↔ A / δ ^ 2 ≤ ((N : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsN : 0 < Real.sqrt ((N : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  constructor
  · intro h
    have h1 : Real.sqrt A ≤ δ * Real.sqrt ((N : ℕ) : ℝ) := (div_le_iff₀ hsN).mp h
    have hsq : (Real.sqrt A) ^ 2 ≤ (δ * Real.sqrt ((N : ℕ) : ℝ)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg A, mul_pos hδ hsN]
    rw [Real.sq_sqrt hA.le, mul_pow, Real.sq_sqrt hNpos.le] at hsq
    exact (div_le_iff₀ hδ2).mpr (by linarith)
  · intro h
    have h2 : A ≤ ((N : ℕ) : ℝ) * δ ^ 2 := (div_le_iff₀ hδ2).mp h
    have hsq : (Real.sqrt A) ^ 2 ≤ (δ * Real.sqrt ((N : ℕ) : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hA.le, mul_pow, Real.sq_sqrt hNpos.le]
      linarith
    have h1 : Real.sqrt A ≤ δ * Real.sqrt ((N : ℕ) : ℝ) := by
      by_contra hnot
      have hlt : δ * Real.sqrt ((N : ℕ) : ℝ) < Real.sqrt A := not_le.mp hnot
      have hpos : 0 < Real.sqrt A + δ * Real.sqrt ((N : ℕ) : ℝ) :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg A) (mul_pos hδ hsN)
      have hprod : 0 < (Real.sqrt A - δ * Real.sqrt ((N : ℕ) : ℝ)) *
          (Real.sqrt A + δ * Real.sqrt ((N : ℕ) : ℝ)) :=
        mul_pos (sub_pos.mpr hlt) hpos
      nlinarith
    exact (div_le_iff₀ hsN).mpr h1

lemma c225_sqrt_div_lt_iff {A δ : ℝ} {N : ℕ}
    (hA : 0 < A) (hδ : 0 < δ) (hN : 1 ≤ N) :
    Real.sqrt A / Real.sqrt ((N : ℕ) : ℝ) < δ ↔ A / δ ^ 2 < ((N : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsN : 0 < Real.sqrt ((N : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  constructor
  · intro h
    have h1 : Real.sqrt A < δ * Real.sqrt ((N : ℕ) : ℝ) := (div_lt_iff₀ hsN).mp h
    have hsq : (Real.sqrt A) ^ 2 < (δ * Real.sqrt ((N : ℕ) : ℝ)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg A, mul_pos hδ hsN]
    rw [Real.sq_sqrt hA.le, mul_pow, Real.sq_sqrt hNpos.le] at hsq
    exact (div_lt_iff₀ hδ2).mpr (by linarith)
  · intro h
    have h2 : A < ((N : ℕ) : ℝ) * δ ^ 2 := (div_lt_iff₀ hδ2).mp h
    have hsq : (Real.sqrt A) ^ 2 < (δ * Real.sqrt ((N : ℕ) : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hA.le, mul_pow, Real.sq_sqrt hNpos.le]
      linarith
    have h1 : Real.sqrt A < δ * Real.sqrt ((N : ℕ) : ℝ) := by
      by_contra hnot
      have hle : δ * Real.sqrt ((N : ℕ) : ℝ) ≤ Real.sqrt A := not_lt.mp hnot
      have hnn : 0 ≤ Real.sqrt A + δ * Real.sqrt ((N : ℕ) : ℝ) :=
        add_nonneg (Real.sqrt_nonneg A) (mul_nonneg hδ.le hsN.le)
      have hprod : 0 ≤ (Real.sqrt A - δ * Real.sqrt ((N : ℕ) : ℝ)) *
          (Real.sqrt A + δ * Real.sqrt ((N : ℕ) : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hle) hnn
      nlinarith
    exact (div_lt_iff₀ hsN).mpr h1

lemma c225_t69_p1_dispersion :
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
  intro C V ε _hC hV hε hεlt
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr (by linarith))
  have hA : 0 < 2 * V * Real.log (1 / ε) := by positivity
  have hsA : 0 < Real.sqrt (2 * V * Real.log (1 / ε)) := Real.sqrt_pos.mpr hA
  have hLim : Filter.Tendsto
      (fun N : ℕ => Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)))
      Filter.atTop (nhds 0) := by
    have hEq :
        (fun N : ℕ => Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε))) =
          (fun N : ℕ => Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N : ℕ) : ℝ)) := by
      funext N
      exact c225_sqrt_div_mul_sqrt_eq hV ε N
    rw [hEq]
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsN : 0 < Real.sqrt ((N : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
    have hrew := c225_sqrt_div_mul_sqrt_eq hV ε N
    refine ⟨?_, ?_, ?_⟩
    · unfold aqecSecondOrderRate
      rw [hrew]
      have hpos : 0 < Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N : ℕ) : ℝ) :=
        div_pos hsA hsN
      linarith
    · unfold aqecSecondOrderRate
      rw [hrew]
      ring
    · unfold aqecConverseRate aqecSecondOrderRate
      rw [hrew]
      ring
  · intro N₁ N₂ hN₁ hlt
    have hN₁pos : (0 : ℝ) < ((N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((N₁ : ℕ) : ℝ) < ((N₂ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    have hs1 : 0 < Real.sqrt ((N₁ : ℕ) : ℝ) := Real.sqrt_pos.mpr hN₁pos
    have hslt : Real.sqrt ((N₁ : ℕ) : ℝ) < Real.sqrt ((N₂ : ℕ) : ℝ) :=
      Real.sqrt_lt_sqrt hN₁pos.le hcast
    unfold aqecSecondOrderRate
    rw [c225_sqrt_div_mul_sqrt_eq hV ε N₁, c225_sqrt_div_mul_sqrt_eq hV ε N₂]
    have hdiv :
        Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N₂ : ℕ) : ℝ) <
          Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N₁ : ℕ) : ℝ) :=
      div_lt_div_of_pos_left hsA hs1 hslt
    linarith
  · simpa [aqecSecondOrderRate] using tendsto_const_nhds.sub hLim
  · simpa [aqecConverseRate] using tendsto_const_nhds.add hLim
  · intro δ N hδ hN
    have hsub : C - aqecSecondOrderRate C V ε N =
        Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt ((N : ℕ) : ℝ) := by
      unfold aqecSecondOrderRate
      rw [c225_sqrt_div_mul_sqrt_eq hV ε N]
      ring
    rw [hsub]
    exact c225_sqrt_div_le_iff hA hδ hN

lemma c225_t69_p2_erasure :
    ∀ (p_e ε : ℝ) (cutSize bondDim : ℕ),
      0 < p_e → p_e < 1 / 2 → 1 ≤ cutSize → 2 ≤ bondDim → 0 < ε → ε < 1 / 2 →
      0 < aqecHoloErasureCap p_e cutSize bondDim ∧
      0 < aqecErasureDispersion p_e bondDim ∧
      (∀ N : ℕ, 1 ≤ N →
        (0 < aqecSecondOrderRate (aqecHoloErasureCap p_e cutSize bondDim)
            (aqecErasureDispersion p_e bondDim) ε N ↔
          (2 * aqecErasureDispersion p_e bondDim * Real.log (1 / ε)) /
            (aqecHoloErasureCap p_e cutSize bondDim) ^ 2 < ((N : ℕ) : ℝ))) := by
  intro p_e ε cutSize bondDim hp0 hp_lt hcut hbond hε hεlt
  have hCapPos : 0 < aqecHoloErasureCap p_e cutSize bondDim :=
    ((target_56.2.2.1 cutSize bondDim hcut hbond).1 p_e).mpr hp_lt
  have hlogB : 0 < Real.log ((bondDim : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < bondDim))
  have hDispPos : 0 < aqecErasureDispersion p_e bondDim := by
    unfold aqecErasureDispersion
    have h1mp : 0 < 1 - p_e := by linarith
    positivity
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr (by linarith))
  have hA : 0 < 2 * aqecErasureDispersion p_e bondDim * Real.log (1 / ε) := by positivity
  refine ⟨hCapPos, hDispPos, ?_⟩
  intro N hN
  unfold aqecSecondOrderRate
  rw [sub_pos, c225_sqrt_div_mul_sqrt_eq hDispPos ε N]
  exact c225_sqrt_div_lt_iff hA hCapPos hN

lemma c225_t69_p3_coherence_sep :
    ∀ (C₀ V ε q p : ℝ), 0 < V → 0 < ε → ε < 1 / 2 → 0 < p → p ≤ 1 →
      (∀ N : ℕ,
        aqecFiniteBlockRate C₀ (jlmsModDefect q p) V ε N -
          aqecFiniteBlockRate C₀ (jlmsTotalDefect 1 q p) V ε N =
            jlmsCoherenceDefect 1 p) ∧
      0 < jlmsCoherenceDefect 1 p ∧
      (∀ N : ℕ, 1 ≤ N →
        (Real.sqrt (V / ((N : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) <
            jlmsCoherenceDefect 1 p ↔
          (2 * V * Real.log (1 / ε)) / (jlmsCoherenceDefect 1 p) ^ 2 < ((N : ℕ) : ℝ))) := by
  intro C₀ V ε q p hV hε hεlt hp0 hp1
  have hmod0 : jlmsModDefect (1 / 2) p = 0 := by
    unfold jlmsModDefect
    dsimp only
    ring_nf
    simp
  have hcohPos : 0 < jlmsCoherenceDefect 1 p := by
    have hlt := (target_55.1 (1 / 2) p (by norm_num) (by norm_num) hp0 hp1).1
    linarith
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr (by linarith))
  have hA : 0 < 2 * V * Real.log (1 / ε) := by positivity
  refine ⟨?_, hcohPos, ?_⟩
  · intro N
    simp only [aqecFiniteBlockRate, aqecSecondOrderRate, jlmsTotalDefect]
    ring
  · intro N hN
    rw [c225_sqrt_div_mul_sqrt_eq hV ε N]
    exact c225_sqrt_div_lt_iff hA hcohPos hN

lemma c225_t69_p4_eastin_knill :
    ∀ {m d : Type} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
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
              aqecCompChannel K (V * ρ₂ * V.conjTranspose))) := by
  intro m d _ _ _ _ N hN V T_L T_phys ρ₁ ρ₂ hCov _hρ₁ _hρ₂
  dsimp only
  rcases hCov with ⟨hV, _hTL, _hTphys, hInter⟩
  have hCharge : ∀ ρ : Matrix d d ℂ,
      ∑ j : Fin N, (T_phys j * (V * ρ * V.conjTranspose)).trace = (T_L * ρ).trace := by
    intro ρ
    calc
      ∑ j : Fin N, (T_phys j * (V * ρ * V.conjTranspose)).trace
          = (∑ j : Fin N, T_phys j * (V * ρ * V.conjTranspose)).trace :=
              (c225_trace_sum_eq _).symm
      _ = ((∑ j : Fin N, T_phys j) * (V * ρ * V.conjTranspose)).trace := by
              rw [Finset.sum_mul]
      _ = (((∑ j : Fin N, T_phys j) * V) * ρ * V.conjTranspose).trace := by
              simp only [Matrix.mul_assoc]
      _ = ((V * T_L) * ρ * V.conjTranspose).trace := by
              rw [← hInter]
      _ = (V.conjTranspose * (V * T_L * ρ)).trace := by
              rw [Matrix.trace_mul_comm]
      _ = ((V.conjTranspose * V) * (T_L * ρ)).trace := by
              simp only [Matrix.mul_assoc]
      _ = (T_L * ρ).trace := by
              rw [hV, Matrix.one_mul]
  have hSumRe :
      ∑ j : Fin N,
        ((T_phys j * (V * ρ₁ * V.conjTranspose)).trace.re -
         (T_phys j * (V * ρ₂ * V.conjTranspose)).trace.re) =
      (T_L * ρ₁).trace.re - (T_L * ρ₂).trace.re := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin N, (T_phys j * (V * ρ₁ * V.conjTranspose)).trace).re =
        (T_L * ρ₁).trace.re := congrArg Complex.re (hCharge ρ₁)
    have h2 : (∑ j : Fin N, (T_phys j * (V * ρ₂ * V.conjTranspose)).trace).re =
        (T_L * ρ₂).trace.re := congrArg Complex.re (hCharge ρ₂)
    rw [Complex.re_sum] at h1 h2
    linarith
  refine ⟨hSumRe, ?_⟩
  set f : Fin N → ℝ := fun j =>
    (T_phys j * (V * ρ₁ * V.conjTranspose)).trace.re -
    (T_phys j * (V * ρ₂ * V.conjTranspose)).trace.re
  set ΔQ : ℝ := |(T_L * ρ₁).trace.re - (T_L * ρ₂).trace.re|
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin N => |f j|) hne
  have hΔ_le : ΔQ ≤ ∑ j : Fin N, |f j| := by
    dsimp only [ΔQ]
    rw [← hSumRe]
    exact Finset.abs_sum_le_sum_abs f Finset.univ
  have hsum_le : ∑ j : Fin N, |f j| ≤ ((N : ℕ) : ℝ) * |f j₀| := by
    calc
      ∑ j : Fin N, |f j| ≤ ∑ _j : Fin N, |f j₀| :=
        Finset.sum_le_sum fun j _ => hj₀ j (Finset.mem_univ j)
      _ = ((N : ℕ) : ℝ) * |f j₀| := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj₀_bound : ΔQ / ((N : ℕ) : ℝ) ≤ |f j₀| :=
    (div_le_iff₀ hNpos).mpr (by linarith)
  refine ⟨j₀, hj₀_bound, ?_⟩
  intro ι _ _ K E_env M_loc _hK hMpos hEbound hRec
  set A : Matrix ι ι ℂ := aqecCompChannel K (V * ρ₁ * V.conjTranspose)
  set B : Matrix ι ι ℂ := aqecCompChannel K (V * ρ₂ * V.conjTranspose)
  have hf_eq : f j₀ = (E_env * (A - B)).trace.re := by
    dsimp only [f, A, B]
    rw [← hRec (V * ρ₁ * V.conjTranspose), ← hRec (V * ρ₂ * V.conjTranspose),
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hDist_nn : 0 ≤ aqecFrobDistSq A B := by
    rw [c225_frob_distSq_eq_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hCS : (f j₀) ^ 2 ≤ M_loc ^ 2 * aqecFrobDistSq A B := by
    have h1 := c224_matrix_trace_mul_re_sq_le E_env (A - B)
    rw [← hf_eq, ← c225_frob_normSq_eq_sum E_env, ← c225_frob_distSq_eq_sum A B] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hEbound hDist_nn)
  have hΔ_sq : (ΔQ / ((N : ℕ) : ℝ)) ^ 2 ≤ (f j₀) ^ 2 := by
    have hnn : 0 ≤ ΔQ / ((N : ℕ) : ℝ) := div_nonneg (abs_nonneg _) hNpos.le
    have hsq : (ΔQ / ((N : ℕ) : ℝ)) ^ 2 ≤ |f j₀| ^ 2 := by
      nlinarith
    simpa [sq_abs] using hsq
  have hM2pos : 0 < M_loc ^ 2 := sq_pos_of_pos hMpos
  have hMain : (ΔQ / (((N : ℕ) : ℝ) * M_loc)) ^ 2 ≤ aqecFrobDistSq A B := by
    have heq : (ΔQ / (((N : ℕ) : ℝ) * M_loc)) ^ 2 = (ΔQ / ((N : ℕ) : ℝ)) ^ 2 / M_loc ^ 2 := by
      field_simp [hNpos.ne', hMpos.ne']
    rw [heq]
    exact (div_le_iff₀ hM2pos).mpr (by linarith)
  refine ⟨hMain, ?_⟩
  intro hΔpos hAB
  have hzero : aqecFrobDistSq A B = 0 := by
    rw [c225_frob_distSq_eq_sum, hAB, sub_self]
    simp
  have hpos : 0 < (ΔQ / (((N : ℕ) : ℝ) * M_loc)) ^ 2 :=
    sq_pos_of_pos (div_pos hΔpos (mul_pos hNpos hMpos))
  linarith

lemma c225_t69_p5_heisenberg_sql :
    ∀ (c_H c_SQL : ℝ), 0 < c_H → 0 < c_SQL →
      Filter.Tendsto
        (fun N : ℕ => (c_H / ((N : ℕ) : ℝ)) / (c_SQL / Real.sqrt ((N : ℕ) : ℝ)))
        Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N → (c_H / c_SQL) ^ 2 < ((N : ℕ) : ℝ) →
        c_H / ((N : ℕ) : ℝ) < c_SQL / Real.sqrt ((N : ℕ) : ℝ) := by
  intro c_H c_SQL hcH hcSQL
  constructor
  · have hEq :
        (fun N : ℕ => (c_H / ((N : ℕ) : ℝ)) / (c_SQL / Real.sqrt ((N : ℕ) : ℝ))) =
          (fun N : ℕ => (c_H / c_SQL) / Real.sqrt ((N : ℕ) : ℝ)) := by
      funext N
      by_cases h0 : N = 0
      · subst h0
        simp
      · have hN : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hs : 0 < Real.sqrt ((N : ℕ) : ℝ) := Real.sqrt_pos.mpr hN
        have hsq : Real.sqrt ((N : ℕ) : ℝ) * Real.sqrt ((N : ℕ) : ℝ) = ((N : ℕ) : ℝ) :=
          Real.mul_self_sqrt hN.le
        have h1 :
            (c_H / ((N : ℕ) : ℝ)) / (c_SQL / Real.sqrt ((N : ℕ) : ℝ)) =
              (c_H * Real.sqrt ((N : ℕ) : ℝ)) / (((N : ℕ) : ℝ) * c_SQL) := by
          field_simp [hN.ne', hs.ne', hcSQL.ne']
        have h2 :
            (c_H / c_SQL) / Real.sqrt ((N : ℕ) : ℝ) =
              c_H / (c_SQL * Real.sqrt ((N : ℕ) : ℝ)) := by
          field_simp [hs.ne', hcSQL.ne']
        rw [h1, h2, div_eq_div_iff (mul_ne_zero hN.ne' hcSQL.ne') (mul_ne_zero hcSQL.ne' hs.ne')]
        calc
          c_H * Real.sqrt ((N : ℕ) : ℝ) * (c_SQL * Real.sqrt ((N : ℕ) : ℝ))
              = c_H * c_SQL * (Real.sqrt ((N : ℕ) : ℝ) * Real.sqrt ((N : ℕ) : ℝ)) := by ring
          _ = c_H * c_SQL * ((N : ℕ) : ℝ) := by rw [hsq]
          _ = c_H * (((N : ℕ) : ℝ) * c_SQL) := by ring
    rw [hEq]
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  · intro N hN1 hlt
    have hN : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs : 0 < Real.sqrt ((N : ℕ) : ℝ) := Real.sqrt_pos.mpr hN
    have hsq : Real.sqrt ((N : ℕ) : ℝ) * Real.sqrt ((N : ℕ) : ℝ) = ((N : ℕ) : ℝ) :=
      Real.mul_self_sqrt hN.le
    have h1 : c_H / c_SQL < Real.sqrt ((N : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (div_pos hcH hcSQL).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have h2 : c_H < Real.sqrt ((N : ℕ) : ℝ) * c_SQL := (div_lt_iff₀ hcSQL).mp h1
    have h3 : c_H * Real.sqrt ((N : ℕ) : ℝ) <
        (Real.sqrt ((N : ℕ) : ℝ) * c_SQL) * Real.sqrt ((N : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_right h2 hs
    have h4 : (Real.sqrt ((N : ℕ) : ℝ) * c_SQL) * Real.sqrt ((N : ℕ) : ℝ) =
        c_SQL * ((N : ℕ) : ℝ) := by
      calc
        (Real.sqrt ((N : ℕ) : ℝ) * c_SQL) * Real.sqrt ((N : ℕ) : ℝ)
            = c_SQL * (Real.sqrt ((N : ℕ) : ℝ) * Real.sqrt ((N : ℕ) : ℝ)) := by ring
        _ = c_SQL * ((N : ℕ) : ℝ) := by rw [hsq]
    rw [div_lt_div_iff₀ hN hs]
    linarith

lemma c225_eigenvectorUnitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.2
  simpa [Matrix.star_eq_conjTranspose] using h

lemma c225_eigenvectorUnitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.2
  simpa [Matrix.star_eq_conjTranspose] using h

lemma c225_hermitian_spectral_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose := by
  have h := hA.spectral_theorem
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h

lemma c225_petzMatPowComplex_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (a b : ℝ) :
    (petzMatPowComplex A hA a b).conjTranspose = petzMatPowComplex A hA a (-b) := by
  unfold petzMatPowComplex
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag :
      Matrix.diagonal (star (fun i : n =>
        if 0 < hA.eigenvalues i then
          Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
        else 0)) =
      Matrix.diagonal (fun i : n =>
        if 0 < hA.eigenvalues i then
          Complex.exp (((a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) *
            ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
        else 0) := by
    congr 1
    funext i
    rw [Pi.star_apply]
    split_ifs
    · rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      first
        | ring
        | (push_cast; ring)
        | (simp only [Complex.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
            Complex.ofReal_neg]; ring)
        | (rw [← Complex.exp_conj]; congr 1;
            simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
              Complex.ofReal_neg]; ring)
        | (rw [Complex.star_def, ← Complex.exp_conj]; congr 1;
            simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
              Complex.ofReal_neg]; ring)
    · simp
  rw [hdiag]

lemma c225_petzMatPowComplex_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (a₁ b₁ a₂ b₂ : ℝ) :
    petzMatPowComplex A hA a₁ b₁ * petzMatPowComplex A hA a₂ b₂ =
      petzMatPowComplex A hA (a₁ + a₂) (b₁ + b₂) := by
  unfold petzMatPowComplex
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU2 : U.conjTranspose * U = 1 := c225_eigenvectorUnitary_conj_mul A hA
  calc
    U * Matrix.diagonal (fun i =>
        if 0 < hA.eigenvalues i then
          Complex.exp (((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
        else 0) * U.conjTranspose *
      (U * Matrix.diagonal (fun i =>
        if 0 < hA.eigenvalues i then
          Complex.exp (((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) * ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
        else 0) * U.conjTranspose)
        = U * (Matrix.diagonal (fun i =>
            if 0 < hA.eigenvalues i then
              Complex.exp (((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
            else 0) * (U.conjTranspose * U) *
          Matrix.diagonal (fun i =>
            if 0 < hA.eigenvalues i then
              Complex.exp (((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) * ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
            else 0)) * U.conjTranspose := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i =>
            if 0 < hA.eigenvalues i then
              Complex.exp (((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
            else 0) *
          Matrix.diagonal (fun i =>
            if 0 < hA.eigenvalues i then
              Complex.exp (((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) * ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
            else 0)) * U.conjTranspose := by
          rw [hU2, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i =>
          if 0 < hA.eigenvalues i then
            Complex.exp ((((a₁ + a₂ : ℝ) : ℂ) + ((b₁ + b₂ : ℝ) : ℂ) * Complex.I) *
              ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
          else 0) * U.conjTranspose := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq]
            split_ifs
            · rw [← Complex.exp_add]
              congr 1
              push_cast
              ring
            · simp
          · simp [Matrix.diagonal_apply_ne, hij]

lemma c225_petzMatPowComplex_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : aqecIsFullRankPos A hA) :
    petzMatPowComplex A hA 0 0 = 1 := by
  unfold petzMatPowComplex
  have hdiag :
      Matrix.diagonal (fun i =>
        if 0 < hA.eigenvalues i then
          Complex.exp ((((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) *
            ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
        else 0) = (1 : Matrix n n ℂ) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    have hi : 0 < hA.eigenvalues i := hPos i
    simp [hi]
  rw [hdiag, Matrix.mul_one]
  exact c225_eigenvectorUnitary_mul_conj A hA

lemma c225_petzMatPowComplex_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : aqecIsFullRankPos A hA) :
    petzMatPowComplex A hA 1 0 = A := by
  unfold petzMatPowComplex
  have hdiag :
      Matrix.diagonal (fun i =>
        if 0 < hA.eigenvalues i then
          Complex.exp ((((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) *
            ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
        else 0) = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    congr 1
    funext i
    have hi : 0 < hA.eigenvalues i := hPos i
    simp only [hi, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
      one_mul, ← Complex.ofReal_exp, Real.exp_log hi]
  rw [hdiag]
  exact (c225_hermitian_spectral_eq A hA).symm

lemma c225_petzMatPowComplex_half {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : aqecIsFullRankPos A hA) :
    petzMatPowComplex A hA (1 / 2) 0 = petzMatSqrt A hA := by
  unfold petzMatPowComplex petzMatSqrt
  congr 1
  congr 1
  congr 1
  funext i
  have hi : 0 < hA.eigenvalues i := hPos i
  simp only [hi, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [mul_comm, ← Real.rpow_def_of_pos hi, ← Real.sqrt_eq_rpow]

lemma c225_petzMatPowComplex_neg_half {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : aqecIsFullRankPos A hA) :
    petzMatPowComplex A hA (-(1 / 2)) 0 = petzMatInvSqrt A hA := by
  unfold petzMatPowComplex petzMatInvSqrt
  congr 1
  congr 1
  congr 1
  funext i
  have hi : 0 < hA.eigenvalues i := hPos i
  simp only [hi, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  have hexp : Real.exp (-(1 / 2 : ℝ) * Real.log (hA.eigenvalues i)) =
      (Real.sqrt (hA.eigenvalues i))⁻¹ := by
    rw [neg_mul, Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hi, ← Real.sqrt_eq_rpow]
  rw [hexp]

lemma c225_petzMatPowComplex_isometry_intertwine {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (σ : Matrix n n ℂ)
    (hV : aqecIsIsometry V) (hσ : σ.IsHermitian)
    (hNσ : (aqecKrausApply (fun _ : Unit => V) σ).IsHermitian)
    (a b : ℝ) :
    petzMatPowComplex (aqecKrausApply (fun _ : Unit => V) σ) hNσ a b * V =
      V * petzMatPowComplex σ hσ a b := by
  unfold petzMatPowComplex
  have hEq :
      (hNσ.eigenvectorUnitary : Matrix m m ℂ) *
          Matrix.diagonal (fun j => (hNσ.eigenvalues j : ℂ)) *
          (hNσ.eigenvectorUnitary : Matrix m m ℂ).conjTranspose =
        V * ((hσ.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (hσ.eigenvalues i : ℂ)) *
          (hσ.eigenvectorUnitary : Matrix n n ℂ).conjTranspose) * V.conjTranspose := by
    rw [← c225_hermitian_spectral_eq _ hNσ, ← c225_hermitian_spectral_eq _ hσ]
    simp [aqecKrausApply]
  exact c224_isometry_spectral_intertwine V
    (hσ.eigenvectorUnitary : Matrix n n ℂ)
    (hNσ.eigenvectorUnitary : Matrix m m ℂ)
    hσ.eigenvalues hNσ.eigenvalues
    (fun x => if 0 < x then
      Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * ((Real.log x : ℝ) : ℂ)) else 0)
    hV
    (c225_eigenvectorUnitary_mul_conj σ hσ)
    (c225_eigenvectorUnitary_conj_mul σ hσ)
    (c225_eigenvectorUnitary_mul_conj _ hNσ)
    (c225_eigenvectorUnitary_conj_mul _ hNσ)
    hEq

lemma c225_petzMatPowComplex_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hD : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian) (a b : ℝ) :
    petzMatPowComplex (Matrix.diagonal (fun i => (d i : ℂ))) hD a b =
      Matrix.diagonal (fun i =>
        if 0 < d i then
          Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * ((Real.log (d i) : ℝ) : ℂ))
        else 0) := by
  unfold petzMatPowComplex
  exact c224_spectral_func_diagonal
    (hD.eigenvectorUnitary : Matrix n n ℂ)
    d hD.eigenvalues
    (fun x => if 0 < x then
      Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * ((Real.log x : ℝ) : ℂ)) else 0)
    (c225_eigenvectorUnitary_mul_conj _ hD)
    (c225_eigenvectorUnitary_conj_mul _ hD)
    (c225_hermitian_spectral_eq _ hD).symm

lemma c225_petzMatPowComplex_adj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (a b : ℝ) :
    (petzMatPowComplex A hA a b).conjTranspose = petzMatPowComplex A hA a (-b) := by
  unfold petzMatPowComplex
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 1
  congr 1
  congr 1
  funext i
  by_cases hi : 0 < hA.eigenvalues i
  · simp only [Pi.star_apply, hi, ↓reduceIte]
    set L : ℝ := Real.log (hA.eigenvalues i)
    have hz1 : ((a : ℂ) + (b : ℂ) * Complex.I) * (L : ℂ) =
        ((a * L : ℝ) : ℂ) + ((b * L : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hz2 : ((a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) * (L : ℂ) =
        ((a * L : ℝ) : ℂ) + ((-(b * L) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hre1 : (((a * L : ℝ) : ℂ) + ((b * L : ℝ) : ℂ) * Complex.I).re = a * L := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him1 : (((a * L : ℝ) : ℂ) + ((b * L : ℝ) : ℂ) * Complex.I).im = b * L := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hre2 : (((a * L : ℝ) : ℂ) + ((-(b * L) : ℝ) : ℂ) * Complex.I).re = a * L := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him2 : (((a * L : ℝ) : ℂ) + ((-(b * L) : ℝ) : ℂ) * Complex.I).im = -(b * L) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hz1, hz2, Complex.star_def]
    apply Complex.ext
    · rw [Complex.conj_re, Complex.exp_re, Complex.exp_re, hre1, hre2, him1, him2, Real.cos_neg]
    · rw [Complex.conj_im, Complex.exp_im, Complex.exp_im, hre1, hre2, him1, him2, Real.sin_neg]
      ring
  · simp only [Pi.star_apply, hi, ↓reduceIte, star_zero]

lemma c225_t67_p1_rotated_petz :
    ∀ {n m ι : Type}
      [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
      (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
      (_hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (_hσPos : aqecIsFullRankPos σ hσ)
      (hNσ : (aqecKrausApply K σ).IsHermitian)
      (_hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ)
      (t : ℝ),
      aqecIsCPTP (rotatedPetzKraus K σ hσ hNσ t) ∧
      (∀ X : Matrix m m ℂ,
        aqecKrausApply (rotatedPetzKraus K σ hσ hNσ t) X = rotatedPetzMap K σ hσ hNσ t X) ∧
      rotatedPetzMap K σ hσ hNσ t (aqecKrausApply K σ) = σ ∧
      (∀ X : Matrix m m ℂ, (rotatedPetzMap K σ hσ hNσ t X).trace = X.trace) ∧
      (∀ X : Matrix m m ℂ, aqecIsDensityMatrix X →
        aqecIsDensityMatrix (rotatedPetzMap K σ hσ hNσ t X)) ∧
      (∀ X : Matrix m m ℂ,
        rotatedPetzMap K σ hσ hNσ 0 X = petzRecoveryMap K σ hσ hNσ X) := by
  intro n m ι _ _ _ _ _ _ K σ hK hσ hσPos hNσ hNσPos t
  have hsRL :
      petzMatPowComplex σ hσ (1 / 2) (-t) * petzMatPowComplex σ hσ (1 / 2) t = σ := by
    rw [c225_petzMatPowComplex_mul]
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
    have h2 : -t + t = 0 := by ring
    rw [h1, h2]
    exact c225_petzMatPowComplex_one σ hσ hσPos
  have hsLR :
      petzMatPowComplex σ hσ (1 / 2) t * petzMatPowComplex σ hσ (1 / 2) (-t) = σ := by
    rw [c225_petzMatPowComplex_mul]
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
    have h2 : t + -t = 0 := by ring
    rw [h1, h2]
    exact c225_petzMatPowComplex_one σ hσ hσPos
  have hinvRL :
      petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t *
        aqecKrausApply K σ *
        petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t) = 1 := by
    have h1 := c225_petzMatPowComplex_one (aqecKrausApply K σ) hNσ hNσPos
    calc
      petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t *
          aqecKrausApply K σ *
          petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t)
          = petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t *
              petzMatPowComplex (aqecKrausApply K σ) hNσ 1 0 *
              petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t) := by
            rw [h1]
      _ = petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2) + 1 + -(1 / 2)) (t + 0 + -t) := by
            rw [c225_petzMatPowComplex_mul, c225_petzMatPowComplex_mul]
      _ = petzMatPowComplex (aqecKrausApply K σ) hNσ 0 0 := by
            have ha : -(1 / 2 : ℝ) + 1 + -(1 / 2) = 0 := by ring
            have hb : t + 0 + -t = 0 := by ring
            rw [ha, hb]
      _ = 1 := c225_petzMatPowComplex_zero (aqecKrausApply K σ) hNσ hNσPos
  have hinvLR :
      petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t) *
        aqecKrausApply K σ *
        petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t = 1 := by
    have h1 := c225_petzMatPowComplex_one (aqecKrausApply K σ) hNσ hNσPos
    calc
      petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t) *
          aqecKrausApply K σ *
          petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t
          = petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t) *
              petzMatPowComplex (aqecKrausApply K σ) hNσ 1 0 *
              petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t := by
            rw [h1]
      _ = petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2) + 1 + -(1 / 2)) (-t + 0 + t) := by
            rw [c225_petzMatPowComplex_mul, c225_petzMatPowComplex_mul]
      _ = petzMatPowComplex (aqecKrausApply K σ) hNσ 0 0 := by
            have ha : -(1 / 2 : ℝ) + 1 + -(1 / 2) = 0 := by ring
            have hb : -t + 0 + t = 0 := by ring
            rw [ha, hb]
      _ = 1 := c225_petzMatPowComplex_zero (aqecKrausApply K σ) hNσ hNσPos
  have hCPTP : aqecIsCPTP (rotatedPetzKraus K σ hσ hNσ t) := by
    unfold aqecIsCPTP rotatedPetzKraus
    calc
      ∑ a : ι,
          (petzMatPowComplex σ hσ (1 / 2) t * (K a).conjTranspose *
              petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t)).conjTranspose *
            (petzMatPowComplex σ hσ (1 / 2) t * (K a).conjTranspose *
              petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t))
          = ∑ a : ι,
              petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t *
                (K a * σ * (K a).conjTranspose) *
                petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              c225_petzMatPowComplex_adj, neg_neg, Matrix.mul_assoc]
            have hmid :
                petzMatPowComplex σ hσ (1 / 2) (-t) *
                  (petzMatPowComplex σ hσ (1 / 2) t *
                    ((K a).conjTranspose *
                      petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t))) =
                  σ * ((K a).conjTranspose *
                    petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t)) := by
              rw [← Matrix.mul_assoc, hsRL]
            rw [hmid]
      _ = petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) t *
            (∑ a : ι, K a * σ * (K a).conjTranspose) *
            petzMatPowComplex (aqecKrausApply K σ) hNσ (-(1 / 2)) (-t) := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = 1 := hinvRL
  have hApply : ∀ X : Matrix m m ℂ,
      aqecKrausApply (rotatedPetzKraus K σ hσ hNσ t) X = rotatedPetzMap K σ hσ hNσ t X := by
    intro X
    unfold aqecKrausApply rotatedPetzKraus rotatedPetzMap aqecKrausAdjoint
    dsimp only
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      c225_petzMatPowComplex_adj, neg_neg, Matrix.mul_assoc]
  have hFix : rotatedPetzMap K σ hσ hNσ t (aqecKrausApply K σ) = σ := by
    unfold rotatedPetzMap
    dsimp only
    rw [hinvLR, (target_53.1 K hK).2.2.2.2.2, Matrix.mul_one, hsLR]
  refine ⟨hCPTP, hApply, hFix, ?_, ?_, ?_⟩
  · intro X
    rw [← hApply X]
    exact (target_53.1 _ hCPTP).2.2.1 X
  · intro X hX
    rw [← hApply X]
    exact (target_53.1 _ hCPTP).2.2.2.1 X hX
  · intro X
    unfold rotatedPetzMap petzRecoveryMap
    simp only [neg_zero, c225_petzMatPowComplex_half σ hσ hσPos,
      c225_petzMatPowComplex_neg_half (aqecKrausApply K σ) hNσ hNσPos]

lemma c225_t67_p1b_isometry_recovery :
    ∀ {n m : Type}
      [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
      (V : Matrix m n ℂ) (σ : Matrix n n ℂ)
      (_hV : aqecIsIsometry V) (hσ : σ.IsHermitian) (_hσPos : aqecIsFullRankPos σ hσ)
      (hNσ : (aqecKrausApply (fun _ : Unit => V) σ).IsHermitian)
      (t : ℝ) (ρ : Matrix n n ℂ),
      rotatedPetzMap (fun _ : Unit => V) σ hσ hNσ t
        (aqecKrausApply (fun _ : Unit => V) ρ) = ρ := by
  intro n m _ _ _ _ V σ hV hσ hσPos hNσ t ρ
  unfold rotatedPetzMap
  dsimp only
  simp only [aqecKrausAdjoint, aqecKrausApply, Fintype.univ_punit, Finset.sum_singleton]
  have hL :
      petzMatPowComplex (aqecKrausApply (fun _ : Unit => V) σ) hNσ (-(1 / 2)) (-t) * V =
        V * petzMatPowComplex σ hσ (-(1 / 2)) (-t) :=
    c225_petzMatPowComplex_isometry_intertwine V σ hV hσ hNσ (-(1 / 2)) (-t)
  have hR :
      V.conjTranspose *
          petzMatPowComplex (aqecKrausApply (fun _ : Unit => V) σ) hNσ (-(1 / 2)) t =
        petzMatPowComplex σ hσ (-(1 / 2)) t * V.conjTranspose := by
    have hc := congrArg Matrix.conjTranspose hL
    simpa only [Matrix.conjTranspose_mul, c225_petzMatPowComplex_adj, neg_neg] using hc
  have hsL :
      petzMatPowComplex σ hσ (1 / 2) t * petzMatPowComplex σ hσ (-(1 / 2)) (-t) = 1 := by
    rw [c225_petzMatPowComplex_mul]
    have h1 : (1 / 2 : ℝ) + -(1 / 2) = 0 := by ring
    have h2 : t + -t = 0 := by ring
    rw [h1, h2]
    exact c225_petzMatPowComplex_zero σ hσ hσPos
  have hsR :
      petzMatPowComplex σ hσ (-(1 / 2)) t * petzMatPowComplex σ hσ (1 / 2) (-t) = 1 := by
    rw [c225_petzMatPowComplex_mul]
    have h1 : -(1 / 2 : ℝ) + 1 / 2 = 0 := by ring
    have h2 : t + -t = 0 := by ring
    rw [h1, h2]
    exact c225_petzMatPowComplex_zero σ hσ hσPos
  exact c224_rotated_petz_abstract_isometry_recovery V
    (petzMatPowComplex σ hσ (1 / 2) t)
    (petzMatPowComplex σ hσ (1 / 2) (-t))
    (petzMatPowComplex σ hσ (-(1 / 2)) (-t))
    (petzMatPowComplex σ hσ (-(1 / 2)) t)
    (petzMatPowComplex (aqecKrausApply (fun _ : Unit => V) σ) hNσ (-(1 / 2)) (-t))
    (petzMatPowComplex (aqecKrausApply (fun _ : Unit => V) σ) hNσ (-(1 / 2)) t)
    ρ hV hL hR hsL hsR

lemma c225_complex_normSq_sum_le {k : ℕ} (w : Fin k → ℝ) (z : Fin k → ℂ)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum : ∑ j : Fin k, w j = 1) :
    Complex.normSq (∑ j : Fin k, ((w j : ℝ) : ℂ) * z j) ≤
      ∑ j : Fin k, w j * Complex.normSq (z j) := by
  set m : ℂ := ∑ j : Fin k, ((w j : ℝ) : ℂ) * z j
  have hnn : 0 ≤ ∑ j : Fin k, w j * Complex.normSq (z j - m) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (Complex.normSq_nonneg _)
  have hexp : ∀ j : Fin k,
      Complex.normSq (z j - m) =
        Complex.normSq (z j) - 2 * (star m * z j).re + Complex.normSq m := by
    intro j
    rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hcross : ∑ j : Fin k, w j * (star m * z j).re = Complex.normSq m := by
    have h1 : (star m * m).re = ∑ j : Fin k, w j * (star m * z j).re := by
      have hm : star m * m = ∑ j : Fin k, ((w j : ℝ) : ℂ) * (star m * z j) := by
        dsimp only [m]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hm, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.mul_re]
    rw [← h1, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  have htotal :
      ∑ j : Fin k, w j * Complex.normSq (z j - m) =
        (∑ j : Fin k, w j * Complex.normSq (z j)) - Complex.normSq m := by
    calc
      ∑ j : Fin k, w j * Complex.normSq (z j - m)
          = ∑ j : Fin k,
              (w j * Complex.normSq (z j) - 2 * (w j * (star m * z j).re) +
                w j * Complex.normSq m) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hexp j]
            ring
      _ = (∑ j : Fin k, w j * Complex.normSq (z j)) -
            2 * (∑ j : Fin k, w j * (star m * z j).re) +
            (∑ j : Fin k, w j) * Complex.normSq m := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]
      _ = (∑ j : Fin k, w j * Complex.normSq (z j)) - Complex.normSq m := by
            rw [hcross, hsum]
            ring
  linarith

lemma c225_t67_p2a_universal_mixture :
    ∀ {n m ι : Type}
      [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
      {k : ℕ} (w ts : Fin k → ℝ)
      (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
      (_hw : ∀ j : Fin k, 0 ≤ w j) (_hsum : ∑ j : Fin k, w j = 1)
      (_hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (_hσPos : aqecIsFullRankPos σ hσ)
      (hNσ : (aqecKrausApply K σ).IsHermitian)
      (_hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ),
      aqecIsCPTP (universalRotatedPetzKraus w ts K σ hσ hNσ) ∧
      (∀ X : Matrix m m ℂ,
        aqecKrausApply (universalRotatedPetzKraus w ts K σ hσ hNσ) X =
          universalRotatedPetzMap w ts K σ hσ hNσ X) ∧
      universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K σ) = σ ∧
      (∀ X : Matrix m m ℂ, (universalRotatedPetzMap w ts K σ hσ hNσ X).trace = X.trace) ∧
      (∀ X : Matrix m m ℂ, aqecIsDensityMatrix X →
        aqecIsDensityMatrix (universalRotatedPetzMap w ts K σ hσ hNσ X)) ∧
      (∀ (X : Matrix m m ℂ) (ρ : Matrix n n ℂ),
        (ρ * universalRotatedPetzMap w ts K σ hσ hNσ X).trace.re =
          ∑ j : Fin k, w j * (ρ * rotatedPetzMap K σ hσ hNσ (ts j) X).trace.re ∧
        aqecFrobDistSq (universalRotatedPetzMap w ts K σ hσ hNσ X) ρ ≤
          ∑ j : Fin k, w j * aqecFrobDistSq (rotatedPetzMap K σ hσ hNσ (ts j) X) ρ) := by
  intro n m ι _ _ _ _ _ _ k w ts K σ hw hsum hK hσ hσPos hNσ hNσPos
  have hbase := fun j : Fin k =>
    c225_t67_p1_rotated_petz K σ hK hσ hσPos hNσ hNσPos (ts j)
  have hCPTP : aqecIsCPTP (universalRotatedPetzKraus w ts K σ hσ hNσ) := by
    unfold aqecIsCPTP universalRotatedPetzKraus
    rw [Fintype.sum_prod_type]
    calc
      ∑ j : Fin k, ∑ a : ι,
          ((((Real.sqrt (w j) : ℝ) : ℂ) • rotatedPetzKraus K σ hσ hNσ (ts j) a).conjTranspose *
            (((Real.sqrt (w j) : ℝ) : ℂ) • rotatedPetzKraus K σ hσ hNσ (ts j) a))
          = ∑ j : Fin k,
              ((w j : ℝ) : ℂ) •
                (∑ a : ι, (rotatedPetzKraus K σ hσ hNσ (ts j) a).conjTranspose *
                  rotatedPetzKraus K σ hσ hNσ (ts j) a) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hw j)]
      _ = ∑ j : Fin k, ((w j : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [(hbase j).1]
      _ = 1 := by
            rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
  have hApply : ∀ X : Matrix m m ℂ,
      aqecKrausApply (universalRotatedPetzKraus w ts K σ hσ hNσ) X =
        universalRotatedPetzMap w ts K σ hσ hNσ X := by
    intro X
    unfold aqecKrausApply universalRotatedPetzKraus universalRotatedPetzMap
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (hbase j).2.1 X]
    unfold aqecKrausApply
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw j)]
  have hFix : universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K σ) = σ := by
    unfold universalRotatedPetzMap
    calc
      ∑ j : Fin k, ((w j : ℝ) : ℂ) • rotatedPetzMap K σ hσ hNσ (ts j) (aqecKrausApply K σ)
          = ∑ j : Fin k, ((w j : ℝ) : ℂ) • σ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [(hbase j).2.2.1]
      _ = σ := by
            rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
  refine ⟨hCPTP, hApply, hFix, ?_, ?_, ?_⟩
  · intro X
    rw [← hApply X]
    exact (target_53.1 _ hCPTP).2.2.1 X
  · intro X hX
    rw [← hApply X]
    exact (target_53.1 _ hCPTP).2.2.2.1 X hX
  · intro X ρ
    constructor
    · unfold universalRotatedPetzMap
      rw [Finset.mul_sum, c225_trace_sum_eq, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp [Complex.mul_re]
    · rw [c225_frob_distSq_eq_sum]
      have hEntry : ∀ r c : n,
          (universalRotatedPetzMap w ts K σ hσ hNσ X - ρ) r c =
            ∑ j : Fin k, ((w j : ℝ) : ℂ) * ((rotatedPetzMap K σ hσ hNσ (ts j) X - ρ) r c) := by
        intro r c
        unfold universalRotatedPetzMap
        simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hρ1 : ∑ j : Fin k, ((w j : ℝ) : ℂ) * ρ r c = ρ r c := by
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
        calc
          (∑ j : Fin k, ((w j : ℝ) : ℂ) * rotatedPetzMap K σ hσ hNσ (ts j) X r c) - ρ r c
              = (∑ j : Fin k, ((w j : ℝ) : ℂ) * rotatedPetzMap K σ hσ hNσ (ts j) X r c) -
                  ∑ j : Fin k, ((w j : ℝ) : ℂ) * ρ r c := by rw [hρ1]
          _ = ∑ j : Fin k,
                (((w j : ℝ) : ℂ) * rotatedPetzMap K σ hσ hNσ (ts j) X r c -
                  ((w j : ℝ) : ℂ) * ρ r c) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ j : Fin k,
                ((w j : ℝ) : ℂ) * (rotatedPetzMap K σ hσ hNσ (ts j) X r c - ρ r c) := by
                refine Finset.sum_congr rfl fun j _ => by ring
      calc
        ∑ r : n, ∑ c : n, Complex.normSq ((universalRotatedPetzMap w ts K σ hσ hNσ X - ρ) r c)
            = ∑ r : n, ∑ c : n,
                Complex.normSq
                  (∑ j : Fin k, ((w j : ℝ) : ℂ) *
                    ((rotatedPetzMap K σ hσ hNσ (ts j) X - ρ) r c)) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
              rw [hEntry r c]
        _ ≤ ∑ r : n, ∑ c : n,
              ∑ j : Fin k, w j *
                Complex.normSq ((rotatedPetzMap K σ hσ hNσ (ts j) X - ρ) r c) := by
              refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
              exact c225_complex_normSq_sum_le w
                (fun j => (rotatedPetzMap K σ hσ hNσ (ts j) X - ρ) r c) hw hsum
        _ = ∑ r : n, ∑ j : Fin k, ∑ c : n,
              w j * Complex.normSq ((rotatedPetzMap K σ hσ hNσ (ts j) X - ρ) r c) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ j : Fin k, ∑ r : n, ∑ c : n,
              w j * Complex.normSq ((rotatedPetzMap K σ hσ hNσ (ts j) X - ρ) r c) :=
              Finset.sum_comm
        _ = ∑ j : Fin k, w j * aqecFrobDistSq (rotatedPetzMap K σ hσ hNσ (ts j) X) ρ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [c225_frob_distSq_eq_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]

lemma c225_t67_p2_pure_state_frob_chain :
    ∀ {n : Type} [Fintype n] [DecidableEq n]
      (ρ τ : Matrix n n ℂ),
      aqecIsDensityMatrix ρ → ρ * ρ = ρ → aqecIsDensityMatrix τ →
      (1 - (ρ * τ).trace.re) ^ 2 ≤ aqecFrobDistSq τ ρ ∧
      (1 / 2 : ℝ) * aqecFrobDistSq τ ρ ≤ 1 - (ρ * τ).trace.re := by
  intro n _ _ ρ τ hρ hidem hτ
  have hρNorm : (ρ * ρ).trace.re = 1 := by
    rw [hidem, hρ.2.2]
    simp
  have hρSum : ∑ i : n, ∑ j : n, Complex.normSq (ρ i j) = 1 := by
    rw [← c224_frob_normSq_eq_trace_re ρ, hρ.1.eq, hρNorm]
  have hτSpec := c225_hermitian_spectral_eq τ hτ.1
  set U : Matrix n n ℂ := (hτ.1.eigenvectorUnitary : Matrix n n ℂ)
  set d : n → ℝ := hτ.1.eigenvalues
  have hU2 : U.conjTranspose * U = 1 := c225_eigenvectorUnitary_conj_mul τ hτ.1
  have hd_nn : ∀ i : n, 0 ≤ d i := fun i => hτ.2.1.eigenvalues_nonneg i
  have hd_sum : ∑ i : n, d i = 1 := by
    have htr : τ.trace = ∑ i : n, (d i : ℂ) := by
      calc
        τ.trace = (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose).trace := by
          rw [hτSpec]
        _ = (U.conjTranspose * (U * Matrix.diagonal (fun i => (d i : ℂ)))).trace := by
          rw [Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (fun i => (d i : ℂ))).trace := by
          rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
        _ = ∑ i : n, (d i : ℂ) := by
          simp [Matrix.trace]
    have hre := congrArg Complex.re htr
    rw [hτ.2.2, Complex.re_sum] at hre
    simpa using hre.symm
  have hτSq : (τ * τ).trace.re = ∑ i : n, (d i) ^ 2 := by
    have hmul : τ * τ = U * Matrix.diagonal (fun i => ((d i) ^ 2 : ℂ)) * U.conjTranspose := by
      calc
        τ * τ = (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) *
            (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) := by
          rw [hτSpec]
        _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) * (U.conjTranspose * U) *
            Matrix.diagonal (fun i => (d i : ℂ))) * U.conjTranspose := by
          simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) *
            Matrix.diagonal (fun i => (d i : ℂ))) * U.conjTranspose := by
          rw [hU2, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i => ((d i) ^ 2 : ℂ)) * U.conjTranspose := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          funext i
          ring
    have htr : (τ * τ).trace = ∑ i : n, ((d i) ^ 2 : ℂ) := by
      calc
        (τ * τ).trace
            = (U * Matrix.diagonal (fun i => ((d i) ^ 2 : ℂ)) * U.conjTranspose).trace := by
          rw [hmul]
        _ = (U.conjTranspose * (U * Matrix.diagonal (fun i => ((d i) ^ 2 : ℂ)))).trace := by
          rw [Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (fun i => ((d i) ^ 2 : ℂ))).trace := by
          rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
        _ = ∑ i : n, ((d i) ^ 2 : ℂ) := by
          simp [Matrix.trace]
    rw [htr, Complex.re_sum]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  have hτLe : (τ * τ).trace.re ≤ 1 := by
    rw [hτSq]
    have hle := c224_sum_sq_le_sq_sum_of_nonneg d hd_nn
    rw [hd_sum] at hle
    linarith
  have hDistEq : aqecFrobDistSq τ ρ = (τ * τ).trace.re + 1 - 2 * (ρ * τ).trace.re := by
    rw [c225_frob_distSq_eq_sum, ← c224_frob_normSq_eq_trace_re (τ - ρ)]
    rw [Matrix.conjTranspose_sub, hτ.1.eq, hρ.1.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, Matrix.trace_mul_comm τ ρ, hρNorm]
    ring
  constructor
  · have hdiff : 1 - (ρ * τ).trace.re = (ρ * (ρ - τ)).trace.re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hρNorm]
    rw [hdiff]
    have hcs := c224_matrix_trace_mul_re_sq_le ρ (ρ - τ)
    rw [hρSum, one_mul, c224_frob_dist_sq_eq_sum_normSq_comm ρ τ,
      ← c225_frob_distSq_eq_sum τ ρ] at hcs
    exact hcs
  · linarith

lemma c225_t68_p1_comp_channel :
    ∀ {n m ι : Type}
      [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
      (K : ι → Matrix m n ℂ),
      aqecIsCPTP K →
      (∀ ρ : Matrix n n ℂ,
        aqecCompChannel K ρ =
          aqecPartialTraceA (aqecStinespring K * ρ * (aqecStinespring K).conjTranspose)) ∧
      (∀ ρ : Matrix n n ℂ, (aqecCompChannel K ρ).trace = ρ.trace) ∧
      (∀ ρ : Matrix n n ℂ, aqecIsDensityMatrix ρ → aqecIsDensityMatrix (aqecCompChannel K ρ)) := by
  intro n m ι _ _ _ _ _ _ K hK
  have hTrace : ∀ ρ : Matrix n n ℂ, (aqecCompChannel K ρ).trace = ρ.trace := by
    intro ρ
    calc
      (aqecCompChannel K ρ).trace
          = ∑ a : ι, (K a * ρ * (K a).conjTranspose).trace := by
              simp only [aqecCompChannel, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      _ = ∑ a : ι, ((K a).conjTranspose * K a * ρ).trace := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (∑ a : ι, (K a).conjTranspose * K a * ρ).trace :=
              (c225_trace_sum_eq _).symm
      _ = ((∑ a : ι, (K a).conjTranspose * K a) * ρ).trace := by
              rw [Finset.sum_mul]
      _ = ρ.trace := by
              rw [hK, Matrix.one_mul]
  refine ⟨?_, hTrace, ?_⟩
  · intro ρ
    ext a b
    simp only [aqecCompChannel, aqecPartialTraceA, aqecStinespring, Matrix.of_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · intro ρ hρ
    set B : m → Matrix ι n ℂ := fun i => Matrix.of fun a j => K a i j
    have hB : aqecIsCPTP B := by
      unfold aqecIsCPTP
      rw [← hK]
      ext j k
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply]
      exact Finset.sum_comm
    have hCompEq : aqecCompChannel K ρ = aqecKrausApply B ρ := by
      ext a b
      unfold aqecKrausApply
      rw [Matrix.sum_apply]
      simp only [aqecCompChannel, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, B]
    rw [hCompEq]
    exact (target_53.1 B hB).2.2.2.1 ρ hρ

lemma c225_t68_p2_kl_leakage :
    ∀ {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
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
          aqecCompChannel K ρ₁ = aqecCompChannel K ρ₂) := by
  intro m ι _ _ _ _ K P lam hP _hK
  have hPP : P * P = P := hP.2.1
  have hId : ∀ (ρ : Matrix m m ℂ), P * ρ * P = ρ →
      ∀ a b : ι,
        aqecCompChannel K ρ a b - ρ.trace * lam b a = (klDefect K P lam b a * ρ).trace := by
    intro ρ hPρ a b
    have hL : P * ρ = ρ := by
      calc
        P * ρ = P * (P * ρ * P) := by rw [hPρ]
        _ = (P * P) * ρ * P := by simp only [Matrix.mul_assoc]
        _ = ρ := by rw [hPP, hPρ]
    unfold aqecCompChannel klDefect
    simp only [Matrix.of_apply, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    have h1 : (klGram K P b a * ρ).trace =
        (K a * ρ * (K b).conjTranspose).trace := by
      unfold klGram
      simp only [Matrix.mul_assoc]
      calc
        (P * ((K b).conjTranspose * (K a * (P * ρ)))).trace
            = (((K b).conjTranspose * (K a * (P * ρ))) * P).trace := by
                rw [Matrix.trace_mul_comm]
        _ = ((K b).conjTranspose * (K a * (P * ρ * P))).trace := by
                simp only [Matrix.mul_assoc]
        _ = ((K b).conjTranspose * (K a * ρ)).trace := by
                rw [hPρ]
        _ = (K a * (ρ * (K b).conjTranspose)).trace := by
                rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [h1, hL, mul_comm (lam b a) ρ.trace]
  refine ⟨?_, ?_⟩
  · intro ρ hPρ
    refine ⟨hId ρ hPρ, ?_⟩
    rw [c225_frob_distSq_eq_sum]
    calc
      ∑ a : ι, ∑ b : ι,
          Complex.normSq ((aqecCompChannel K ρ - ρ.trace • Matrix.of fun a b => lam b a) a b)
          = ∑ a : ι, ∑ b : ι, Complex.normSq ((klDefect K P lam b a * ρ).trace) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
              rw [hId ρ hPρ a b]
      _ ≤ ∑ a : ι, ∑ b : ι,
            aqecFrobNormSq (klDefect K P lam b a) * aqecFrobNormSq ρ := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              rw [c225_frob_normSq_eq_sum, c225_frob_normSq_eq_sum]
              exact c225_matrix_trace_mul_normSq_le (klDefect K P lam b a) ρ
      _ = (∑ a : ι, ∑ b : ι, aqecFrobNormSq (klDefect K P lam b a)) * aqecFrobNormSq ρ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
      _ = (∑ a : ι, ∑ b : ι, aqecFrobNormSq (klDefect K P lam a b)) * aqecFrobNormSq ρ := by
              rw [Finset.sum_comm]
  · intro hZero ρ₁ ρ₂ hρ₁ hρ₂ hPρ₁ hPρ₂
    ext a b
    have h1 := hId ρ₁ hPρ₁ a b
    have h2 := hId ρ₂ hPρ₂ a b
    rw [hZero b a, Matrix.zero_mul, Matrix.trace_zero, hρ₁.2.2, one_mul, sub_eq_zero] at h1
    rw [hZero b a, Matrix.zero_mul, Matrix.trace_zero, hρ₂.2.2, one_mul, sub_eq_zero] at h2
    rw [h1, h2]

lemma c225_commute_of_commNormSq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : aqecCommNormSq A B = 0) :
    A * B = B * A := by
  have hsum : ∑ i : n, ∑ j : n, Complex.normSq ((A * B - B * A) i j) = 0 := h
  ext i j
  have hi : ∑ j' : n, Complex.normSq ((A * B - B * A) i j') = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
      Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i)
  have hij : Complex.normSq ((A * B - B * A) i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => Complex.normSq_nonneg _)).mp hi j
      (Finset.mem_univ j)
  have hsub : (A * B - B * A) i j = 0 := Complex.normSq_eq_zero.mp hij
  exact sub_eq_zero.mp hsub

lemma c225_commute_petzMatPowComplex {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hB : B.IsHermitian) (hAB : A * B = B * A) (a b : ℝ) :
    petzMatPowComplex B hB a b * A = A * petzMatPowComplex B hB a b := by
  set U : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ)
  set d : n → ℝ := hB.eigenvalues
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  set f : n → ℂ := fun i =>
    if 0 < d i then
      Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * ((Real.log (d i) : ℝ) : ℂ))
    else 0
  set F : Matrix n n ℂ := Matrix.diagonal f
  have hU1 : U * U.conjTranspose = 1 := c225_eigenvectorUnitary_mul_conj B hB
  have hU2 : U.conjTranspose * U = 1 := c225_eigenvectorUnitary_conj_mul B hB
  have hBspec : B = U * D * U.conjTranspose := c225_hermitian_spectral_eq B hB
  set M : Matrix n n ℂ := U.conjTranspose * A * U
  have hMD : M * D = D * M := by
    calc
      M * D = U.conjTranspose * A * (U * D * (U.conjTranspose * U)) := by
        rw [hU2, Matrix.mul_one]
        simp only [M, Matrix.mul_assoc]
      _ = U.conjTranspose * (A * B) * U := by
        rw [hBspec]
        simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * (B * A) * U := by rw [hAB]
      _ = (U.conjTranspose * U) * D * (U.conjTranspose * A * U) := by
        rw [hBspec]
        simp only [Matrix.mul_assoc]
      _ = D * M := by
        rw [hU2, Matrix.one_mul]
  have hMF : F * M = M * F := by
    ext i j
    simp only [F, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hdeq : d i = d j
    · dsimp only [f]
      rw [hdeq]
      exact mul_comm _ _
    · have hij := congrFun (congrFun hMD i) j
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      have hne : ((d j : ℂ) - (d i : ℂ)) ≠ 0 := by
        intro h0
        apply hdeq
        exact Complex.ofReal_injective (sub_eq_zero.mp h0).symm
      have hM0 : M i j = 0 := by
        have hprod : M i j * ((d j : ℂ) - (d i : ℂ)) = 0 := by
          linear_combination hij
        exact (mul_eq_zero.mp hprod).resolve_right hne
      simp [hM0]
  have hAeq : A = U * M * U.conjTranspose := by
    calc
      A = (U * U.conjTranspose) * A * (U * U.conjTranspose) := by
        rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * M * U.conjTranspose := by
        simp only [M, Matrix.mul_assoc]
  change (U * F * U.conjTranspose) * A = A * (U * F * U.conjTranspose)
  calc
    (U * F * U.conjTranspose) * A
        = (U * F * U.conjTranspose) * (U * M * U.conjTranspose) := by rw [← hAeq]
    _ = U * F * (U.conjTranspose * U) * M * U.conjTranspose := by
          simp only [Matrix.mul_assoc]
    _ = U * (F * M) * U.conjTranspose := by
          rw [hU2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * (M * F) * U.conjTranspose := by rw [hMF]
    _ = U * M * (U.conjTranspose * U) * F * U.conjTranspose := by
          rw [hU2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (U * M * U.conjTranspose) * (U * F * U.conjTranspose) := by
          simp only [Matrix.mul_assoc]
    _ = A * (U * F * U.conjTranspose) := by rw [← hAeq]

lemma c225_t68_p5_commuting_rigidity :
    ∀ {n m ι : Type}
      [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
      (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
      (hσ : σ.IsHermitian) (_hσPos : aqecIsFullRankPos σ hσ)
      (hNσ : (aqecKrausApply K σ).IsHermitian)
      (_hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ),
      aqecCommNormSq (aqecKrausApply K ρ) (aqecKrausApply K σ) = 0 →
      aqecCommNormSq
        (aqecKrausAdjoint K
          (petzMatInvSqrt (aqecKrausApply K σ) hNσ * aqecKrausApply K ρ *
            petzMatInvSqrt (aqecKrausApply K σ) hNσ)) σ = 0 →
      ∀ t : ℝ,
        rotatedPetzMap K σ hσ hNσ t (aqecKrausApply K ρ) =
          petzRecoveryMap K σ hσ hNσ (aqecKrausApply K ρ) := by
  intro n m ι _ _ _ _ _ _ K ρ σ hσ hσPos hNσ hNσPos hComm1 hComm2 t
  set Nρ : Matrix m m ℂ := aqecKrausApply K ρ
  set Nσ : Matrix m m ℂ := aqecKrausApply K σ
  have h1 : Nρ * Nσ = Nσ * Nρ := c225_commute_of_commNormSq_eq_zero hComm1
  set Y : Matrix m m ℂ := petzMatInvSqrt Nσ hNσ * Nρ * petzMatInvSqrt Nσ hNσ
  have h2 : aqecKrausAdjoint K Y * σ = σ * aqecKrausAdjoint K Y :=
    c225_commute_of_commNormSq_eq_zero hComm2
  have hInner :
      petzMatPowComplex Nσ hNσ (-(1 / 2)) (-t) * Nρ * petzMatPowComplex Nσ hNσ (-(1 / 2)) t = Y := by
    have hL : petzMatPowComplex Nσ hNσ (-(1 / 2)) (-t) =
        petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 * petzMatPowComplex Nσ hNσ 0 (-t) := by
      rw [c225_petzMatPowComplex_mul]
      have ha : -(1 / 2 : ℝ) + 0 = -(1 / 2) := by ring
      have hb : (0 : ℝ) + -t = -t := by ring
      rw [ha, hb]
    have hR : petzMatPowComplex Nσ hNσ (-(1 / 2)) t =
        petzMatPowComplex Nσ hNσ 0 t * petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 := by
      rw [c225_petzMatPowComplex_mul]
      have ha : (0 : ℝ) + -(1 / 2) = -(1 / 2) := by ring
      have hb : t + 0 = t := by ring
      rw [ha, hb]
    have hC := c225_commute_petzMatPowComplex Nρ Nσ hNσ h1 0 (-t)
    have hCancel : petzMatPowComplex Nσ hNσ 0 (-t) * petzMatPowComplex Nσ hNσ 0 t = 1 := by
      rw [c225_petzMatPowComplex_mul]
      have ha : (0 : ℝ) + 0 = 0 := by ring
      have hb : -t + t = 0 := by ring
      rw [ha, hb]
      exact c225_petzMatPowComplex_zero Nσ hNσ hNσPos
    rw [hL, hR]
    calc
      petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 * petzMatPowComplex Nσ hNσ 0 (-t) * Nρ *
          (petzMatPowComplex Nσ hNσ 0 t * petzMatPowComplex Nσ hNσ (-(1 / 2)) 0)
          = petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 *
              (petzMatPowComplex Nσ hNσ 0 (-t) * Nρ) *
              petzMatPowComplex Nσ hNσ 0 t * petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 := by
            simp only [Matrix.mul_assoc]
      _ = petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 *
            (Nρ * petzMatPowComplex Nσ hNσ 0 (-t)) *
            petzMatPowComplex Nσ hNσ 0 t * petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 := by
            rw [hC]
      _ = petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 * Nρ *
            (petzMatPowComplex Nσ hNσ 0 (-t) * petzMatPowComplex Nσ hNσ 0 t) *
            petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 := by
            simp only [Matrix.mul_assoc]
      _ = petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 * Nρ *
            petzMatPowComplex Nσ hNσ (-(1 / 2)) 0 := by
            rw [hCancel, Matrix.mul_one]
      _ = Y := by
            rw [c225_petzMatPowComplex_neg_half Nσ hNσ hNσPos]
  unfold rotatedPetzMap petzRecoveryMap
  dsimp only
  change petzMatPowComplex σ hσ (1 / 2) t *
      aqecKrausAdjoint K
        (petzMatPowComplex Nσ hNσ (-(1 / 2)) (-t) * Nρ * petzMatPowComplex Nσ hNσ (-(1 / 2)) t) *
      petzMatPowComplex σ hσ (1 / 2) (-t) =
    petzMatSqrt σ hσ * aqecKrausAdjoint K Y * petzMatSqrt σ hσ
  rw [hInner]
  have hSL : petzMatPowComplex σ hσ (1 / 2) t =
      petzMatPowComplex σ hσ (1 / 2) 0 * petzMatPowComplex σ hσ 0 t := by
    rw [c225_petzMatPowComplex_mul]
    have ha : (1 / 2 : ℝ) + 0 = 1 / 2 := by ring
    have hb : (0 : ℝ) + t = t := by ring
    rw [ha, hb]
  have hSR : petzMatPowComplex σ hσ (1 / 2) (-t) =
      petzMatPowComplex σ hσ 0 (-t) * petzMatPowComplex σ hσ (1 / 2) 0 := by
    rw [c225_petzMatPowComplex_mul]
    have ha : (0 : ℝ) + 1 / 2 = 1 / 2 := by ring
    have hb : -t + 0 = -t := by ring
    rw [ha, hb]
  have hC2 := c225_commute_petzMatPowComplex (aqecKrausAdjoint K Y) σ hσ h2 0 t
  have hCancel2 : petzMatPowComplex σ hσ 0 t * petzMatPowComplex σ hσ 0 (-t) = 1 := by
    rw [c225_petzMatPowComplex_mul]
    have ha : (0 : ℝ) + 0 = 0 := by ring
    have hb : t + -t = 0 := by ring
    rw [ha, hb]
    exact c225_petzMatPowComplex_zero σ hσ hσPos
  rw [hSL, hSR]
  calc
    petzMatPowComplex σ hσ (1 / 2) 0 * petzMatPowComplex σ hσ 0 t * aqecKrausAdjoint K Y *
        (petzMatPowComplex σ hσ 0 (-t) * petzMatPowComplex σ hσ (1 / 2) 0)
        = petzMatPowComplex σ hσ (1 / 2) 0 *
            (petzMatPowComplex σ hσ 0 t * aqecKrausAdjoint K Y) *
            petzMatPowComplex σ hσ 0 (-t) * petzMatPowComplex σ hσ (1 / 2) 0 := by
          simp only [Matrix.mul_assoc]
    _ = petzMatPowComplex σ hσ (1 / 2) 0 *
          (aqecKrausAdjoint K Y * petzMatPowComplex σ hσ 0 t) *
          petzMatPowComplex σ hσ 0 (-t) * petzMatPowComplex σ hσ (1 / 2) 0 := by
          rw [hC2]
    _ = petzMatPowComplex σ hσ (1 / 2) 0 * aqecKrausAdjoint K Y *
          (petzMatPowComplex σ hσ 0 t * petzMatPowComplex σ hσ 0 (-t)) *
          petzMatPowComplex σ hσ (1 / 2) 0 := by
          simp only [Matrix.mul_assoc]
    _ = petzMatPowComplex σ hσ (1 / 2) 0 * aqecKrausAdjoint K Y *
          petzMatPowComplex σ hσ (1 / 2) 0 := by
          rw [hCancel2, Matrix.mul_one]
    _ = petzMatSqrt σ hσ * aqecKrausAdjoint K Y * petzMatSqrt σ hσ := by
          rw [c225_petzMatPowComplex_half σ hσ hσPos]

lemma c225_universal_singleton_eq {n m ι : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
    (hσ : σ.IsHermitian) (hNσ : (aqecKrausApply K σ).IsHermitian)
    (t : ℝ) (X : Matrix m m ℂ) :
    universalRotatedPetzMap (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => t) K σ hσ hNσ X =
      rotatedPetzMap K σ hσ hNσ t X := by
  unfold universalRotatedPetzMap
  simp

lemma c225_qRelEntropy_congr {n : Type} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρ : ρ₁ = ρ₂) (hσ : σ₁ = σ₂)
    (h1 : ρ₁.IsHermitian) (h2 : σ₁.IsHermitian)
    (h1' : ρ₂.IsHermitian) (h2' : σ₂.IsHermitian) :
    aqecQRelEntropy ρ₁ σ₁ h1 h2 = aqecQRelEntropy ρ₂ σ₂ h1' h2' := by
  subst hρ
  subst hσ
  rfl

lemma c225_t68_p6_isometry_slice {n m : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
    (hV : aqecIsIsometry V)
    (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
    (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1)
    (hNρ : (aqecKrausApply (fun _ : Unit => V) ρ).IsHermitian)
    (hNσ : (aqecKrausApply (fun _ : Unit => V) σ).IsHermitian) :
    ∃ (k : ℕ) (w ts : Fin k → ℝ),
      (∀ j : Fin k, 0 ≤ w j) ∧
      (∑ j : Fin k, w j = 1) ∧
      (1 / 2 : ℝ) *
        aqecFrobDistSq
          (universalRotatedPetzMap w ts (fun _ : Unit => V) σ hσ.1 hNσ
            (aqecKrausApply (fun _ : Unit => V) ρ)) ρ ≤
        aqecQRelEntropy ρ σ hρ.1 hσ.1 -
          aqecQRelEntropy (aqecKrausApply (fun _ : Unit => V) ρ)
            (aqecKrausApply (fun _ : Unit => V) σ) hNρ hNσ := by
  refine ⟨1, (fun _ => (1 : ℝ)), (fun _ => (0 : ℝ)), fun _ => by norm_num, by simp, ?_⟩
  rw [c225_universal_singleton_eq,
    c225_t67_p1b_isometry_recovery V σ hV hσ.1 hσPos hNσ 0 ρ]
  have hzero : aqecFrobDistSq ρ ρ = 0 := by
    rw [c225_frob_distSq_eq_sum]
    simp
  have hAρ : aqecKrausApply (fun _ : Unit => V) ρ = V * ρ * V.conjTranspose := by
    simp [aqecKrausApply]
  have hAσ : aqecKrausApply (fun _ : Unit => V) σ = V * σ * V.conjTranspose := by
    simp [aqecKrausApply]
  have hVρ : (V * ρ * V.conjTranspose).IsHermitian := hAρ ▸ hNρ
  have hVσ : (V * σ * V.conjTranspose).IsHermitian := hAσ ▸ hNσ
  have hEqEnt :
      aqecQRelEntropy (aqecKrausApply (fun _ : Unit => V) ρ)
          (aqecKrausApply (fun _ : Unit => V) σ) hNρ hNσ =
        aqecQRelEntropy ρ σ hρ.1 hσ.1 :=
    (c225_qRelEntropy_congr hAρ hAσ hNρ hNσ hVρ hVσ).trans
      (target_58.2.2 V ρ σ hV hρ hσ hρPos hσPos hVρ hVσ).1
  rw [hzero, hEqEnt]
  norm_num

lemma c225_t68_p6_exact_recovery_slice {n m ι : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hNρ : (aqecKrausApply K ρ).IsHermitian) (hNσ : (aqecKrausApply K σ).IsHermitian)
    (t : ℝ)
    (hRec : rotatedPetzMap K σ hσ hNσ t (aqecKrausApply K ρ) = ρ)
    (hDPI : aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ hNσ ≤
      aqecQRelEntropy ρ σ hρ hσ) :
    ∃ (k : ℕ) (w ts : Fin k → ℝ),
      (∀ j : Fin k, 0 ≤ w j) ∧
      (∑ j : Fin k, w j = 1) ∧
      (1 / 2 : ℝ) *
        aqecFrobDistSq
          (universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K ρ)) ρ ≤
        aqecQRelEntropy ρ σ hρ hσ -
          aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ hNσ := by
  refine ⟨1, (fun _ => (1 : ℝ)), (fun _ => t), fun _ => by norm_num, by simp, ?_⟩
  rw [c225_universal_singleton_eq, hRec]
  have hzero : aqecFrobDistSq ρ ρ = 0 := by
    rw [c225_frob_distSq_eq_sum]
    simp
  rw [hzero]
  linarith

lemma c225_t68_p6_pure_state_mixture_reduction {n m ι : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    {k : ℕ} (w ts : Fin k → ℝ)
    (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum : ∑ j : Fin k, w j = 1)
    (hK : aqecIsCPTP K) (hρ : aqecIsDensityMatrix ρ) (hidem : ρ * ρ = ρ)
    (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
    (hNσ : (aqecKrausApply K σ).IsHermitian)
    (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ)
    (Δ : ℝ)
    (hFid : 1 - ∑ j : Fin k, w j *
        (ρ * rotatedPetzMap K σ hσ hNσ (ts j) (aqecKrausApply K ρ)).trace.re ≤ Δ) :
    (1 / 2 : ℝ) *
      aqecFrobDistSq
        (universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K ρ)) ρ ≤ Δ := by
  have hNρ : aqecIsDensityMatrix (aqecKrausApply K ρ) := (target_53.1 K hK).2.2.2.1 ρ hρ
  have hUniv := c225_t67_p2a_universal_mixture w ts K σ hw hsum hK hσ hσPos hNσ hNσPos
  have hτ : aqecIsDensityMatrix
      (universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K ρ)) :=
    hUniv.2.2.2.2.1 (aqecKrausApply K ρ) hNρ
  have hChain := (c225_t67_p2_pure_state_frob_chain ρ _ hρ hidem hτ).2
  have hLin := (hUniv.2.2.2.2.2 (aqecKrausApply K ρ) ρ).1
  linarith

lemma c225_t68_p3_global_and_benchmark_underestimation :
    (∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
      2 * jlmsModDefect q p < jlmsTotalDefect 1 q p) ∧
    (11 / 2 : ℝ) * jlmsModDefect (3 / 4) (1 / 4) < jlmsTotalDefect 1 (3 / 4) (1 / 4) := by
  constructor
  · intro q p hq1 hq2 hp1 hp2
    have hlt := (target_55.1 q p hq1 hq2 hp1 hp2).1
    unfold jlmsTotalDefect
    linarith
  · have h14 := s7_pt_14
    have htot : (0 : ℝ) < jlmsTotalDefect 1 (3 / 4) (1 / 4) := by linarith [h14.1]
    have hfrac : (83 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) (1 / 4) := h14.2.2.2.2.1
    simp only [jlmsCoherenceFrac, jlmsTotalDefect] at htot hfrac ⊢
    rw [lt_div_iff₀] at hfrac
    · linarith
    · linarith

lemma c225_frob_distSq_symm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    aqecFrobDistSq A B = aqecFrobDistSq B A := by
  rw [c225_frob_distSq_eq_sum, c225_frob_distSq_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsub : (A - B) i j = -((B - A) i j) := by
    simp only [Matrix.sub_apply]
    ring
  rw [hsub, Complex.normSq_neg]

lemma c225_t68_p2b_zero_leakage_frob_dist_eq_zero
    {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (lam : ι → ι → ℂ)
    (hP : aqecIsCodeProj P) (hK : aqecIsCPTP K)
    (hZero : ∀ a b : ι, klDefect K P lam a b = 0)
    (ρ₁ ρ₂ : Matrix m m ℂ)
    (hρ₁ : aqecIsDensityMatrix ρ₁) (hρ₂ : aqecIsDensityMatrix ρ₂)
    (hPρ₁ : P * ρ₁ * P = ρ₁) (hPρ₂ : P * ρ₂ * P = ρ₂) :
    aqecFrobDistSq (aqecCompChannel K ρ₁) (aqecCompChannel K ρ₂) = 0 := by
  have hEq := (c225_t68_p2_kl_leakage K P lam hP hK).2 hZero ρ₁ ρ₂ hρ₁ hρ₂ hPρ₁ hPρ₂
  rw [hEq, c225_frob_distSq_eq_sum]
  simp

lemma c225_t68_p5b_universal_commuting_rigidity
    {n m ι : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    {k : ℕ} (w ts : Fin k → ℝ)
    (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
    (hsum : ∑ j : Fin k, w j = 1)
    (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
    (hNσ : (aqecKrausApply K σ).IsHermitian)
    (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ)
    (hComm1 : aqecCommNormSq (aqecKrausApply K ρ) (aqecKrausApply K σ) = 0)
    (hComm2 : aqecCommNormSq
      (aqecKrausAdjoint K
        (petzMatInvSqrt (aqecKrausApply K σ) hNσ * aqecKrausApply K ρ *
          petzMatInvSqrt (aqecKrausApply K σ) hNσ)) σ = 0) :
    universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K ρ) =
      petzRecoveryMap K σ hσ hNσ (aqecKrausApply K ρ) := by
  unfold universalRotatedPetzMap
  calc
    ∑ j : Fin k,
        ((w j : ℝ) : ℂ) • rotatedPetzMap K σ hσ hNσ (ts j) (aqecKrausApply K ρ)
        = ∑ j : Fin k,
            ((w j : ℝ) : ℂ) • petzRecoveryMap K σ hσ hNσ (aqecKrausApply K ρ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [c225_t68_p5_commuting_rigidity K ρ σ hσ hσPos hNσ hNσPos hComm1 hComm2 (ts j)]
    _ = petzRecoveryMap K σ hσ hNσ (aqecKrausApply K ρ) := by
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

lemma c225_t68_p6_singleton_of_rotated_petz
    {n m ι : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hNρ : (aqecKrausApply K ρ).IsHermitian) (hNσ : (aqecKrausApply K σ).IsHermitian)
    (t : ℝ)
    (hBound : (1 / 2 : ℝ) *
      aqecFrobDistSq (rotatedPetzMap K σ hσ hNσ t (aqecKrausApply K ρ)) ρ ≤
        aqecQRelEntropy ρ σ hρ hσ -
          aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ hNσ) :
    ∃ (k : ℕ) (w ts : Fin k → ℝ),
      (∀ j : Fin k, 0 ≤ w j) ∧
      (∑ j : Fin k, w j = 1) ∧
      (1 / 2 : ℝ) *
        aqecFrobDistSq
          (universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K ρ)) ρ ≤
        aqecQRelEntropy ρ σ hρ hσ -
          aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ hNσ := by
  refine ⟨1, (fun _ => (1 : ℝ)), (fun _ => t), fun _ => by norm_num, by simp, ?_⟩
  rw [c225_universal_singleton_eq]
  exact hBound

lemma c225_t68_p6_convex_mixture_of_weighted_frob
    {n m ι : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    {k : ℕ} (w ts : Fin k → ℝ)
    (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
    (hw : ∀ j : Fin k, 0 ≤ w j) (hsum : ∑ j : Fin k, w j = 1)
    (hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
    (hNσ : (aqecKrausApply K σ).IsHermitian)
    (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ)
    (Δ : ℝ)
    (hAvg : (1 / 2 : ℝ) *
      ∑ j : Fin k, w j *
        aqecFrobDistSq (rotatedPetzMap K σ hσ hNσ (ts j) (aqecKrausApply K ρ)) ρ ≤ Δ) :
    (1 / 2 : ℝ) *
      aqecFrobDistSq
        (universalRotatedPetzMap w ts K σ hσ hNσ (aqecKrausApply K ρ)) ρ ≤ Δ := by
  have hConv :=
    ((c225_t67_p2a_universal_mixture w ts K σ hw hsum hK hσ hσPos hNσ hNσPos).2.2.2.2.2
      (aqecKrausApply K ρ) ρ).2
  linarith

lemma c225_t68_p6_erasure_of_relEnt_scale
    (p_e : ℝ) (hp0 : 0 < p_e) (hp1 : p_e < 1)
    (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
    (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1)
    (hEρ : (aqecKrausApply (aqecErasureKraus p_e) ρ).IsHermitian)
    (hEσ : (aqecKrausApply (aqecErasureKraus p_e) σ).IsHermitian)
    (hEσPos : aqecIsFullRankPos (aqecKrausApply (aqecErasureKraus p_e) σ) hEσ)
    (hScale : aqecQRelEntropy (aqecKrausApply (aqecErasureKraus p_e) ρ)
      (aqecKrausApply (aqecErasureKraus p_e) σ) hEρ hEσ ≤
        (1 - p_e) * aqecQRelEntropy ρ σ hρ.1 hσ.1) :
    ∃ (k : ℕ) (w ts : Fin k → ℝ),
      (∀ j : Fin k, 0 ≤ w j) ∧
      (∑ j : Fin k, w j = 1) ∧
      (1 / 2 : ℝ) *
        aqecFrobDistSq
          (universalRotatedPetzMap w ts (aqecErasureKraus p_e) σ hσ.1 hEσ
            (aqecKrausApply (aqecErasureKraus p_e) ρ)) ρ ≤
        aqecQRelEntropy ρ σ hρ.1 hσ.1 -
          aqecQRelEntropy (aqecKrausApply (aqecErasureKraus p_e) ρ)
            (aqecKrausApply (aqecErasureKraus p_e) σ) hEρ hEσ := by
  have hEr := target_56.1 p_e hp0 hp1
  have hCPTP : aqecIsCPTP (aqecErasureKraus p_e) := hEr.1
  have hFrob := (hEr.2 ρ σ hρ hσ hσPos hEσ).2
  have hZero :
      rotatedPetzMap (aqecErasureKraus p_e) σ hσ.1 hEσ 0
          (aqecKrausApply (aqecErasureKraus p_e) ρ) =
        petzRecoveryMap (aqecErasureKraus p_e) σ hσ.1 hEσ
          (aqecKrausApply (aqecErasureKraus p_e) ρ) :=
    (c225_t67_p1_rotated_petz (aqecErasureKraus p_e) σ hCPTP hσ.1 hσPos hEσ hEσPos 0).2.2.2.2.2 _
  have hPinsker : (1 / 2 : ℝ) * aqecFrobDistSq σ ρ ≤ aqecQRelEntropy ρ σ hρ.1 hσ.1 := by
    have hP := (target_58.1 ρ σ hρ hσ hρPos hσPos).1
    have hEq : aqecFrobDistSq σ ρ = aqecFrobNormSq (ρ - σ) := by
      rw [c225_frob_distSq_symm σ ρ]
      rfl
    rw [hEq]
    exact hP
  have hDistNN : 0 ≤ aqecFrobDistSq σ ρ := by
    rw [c225_frob_distSq_eq_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hBound :
      (1 / 2 : ℝ) *
        aqecFrobDistSq
          (rotatedPetzMap (aqecErasureKraus p_e) σ hσ.1 hEσ 0
            (aqecKrausApply (aqecErasureKraus p_e) ρ)) ρ ≤
        aqecQRelEntropy ρ σ hρ.1 hσ.1 -
          aqecQRelEntropy (aqecKrausApply (aqecErasureKraus p_e) ρ)
            (aqecKrausApply (aqecErasureKraus p_e) σ) hEρ hEσ := by
    rw [hZero, hFrob]
    have h1 : p_e ^ 2 * aqecFrobDistSq σ ρ ≤ p_e * aqecFrobDistSq σ ρ := by
      have hpe : p_e ^ 2 ≤ p_e := by nlinarith
      exact mul_le_mul_of_nonneg_right hpe hDistNN
    have h2 : p_e * ((1 / 2 : ℝ) * aqecFrobDistSq σ ρ) ≤
        p_e * aqecQRelEntropy ρ σ hρ.1 hσ.1 :=
      mul_le_mul_of_nonneg_left hPinsker hp0.le
    linarith
  exact c225_t68_p6_singleton_of_rotated_petz (aqecErasureKraus p_e) ρ σ
    hρ.1 hσ.1 hEρ hEσ 0 hBound

lemma c99_quad_discriminant_nonpos (a b c : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hbn
      have h1 := h ((c + 1) / (2 * b))
      have h2 : 2 * b * ((c + 1) / (2 * b)) = c + 1 := by
        field_simp [hbn]
      nlinarith
    subst hb0
    simp
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have ht := h (b / a)
    have hmul : 0 ≤ a * (a * (b / a) ^ 2 - 2 * b * (b / a) + c) :=
      mul_nonneg ha ht
    have hsimp : a * (a * (b / a) ^ 2 - 2 * b * (b / a) + c) = a * c - b ^ 2 := by
      field_simp [ha0]
      ring
    linarith

lemma c99_complex_inner_re_sq_le {α : Type*} [Fintype α] (u v : α → ℂ) :
    ((∑ i : α, star (u i) * v i).re) ^ 2 ≤
      (∑ i : α, Complex.normSq (u i)) * (∑ i : α, Complex.normSq (v i)) := by
  have ha : 0 ≤ ∑ i : α, Complex.normSq (u i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)
  apply c99_quad_discriminant_nonpos
    (∑ i : α, Complex.normSq (u i))
    ((∑ i : α, star (u i) * v i).re)
    (∑ i : α, Complex.normSq (v i)) ha
  intro t
  have hnn : 0 ≤ ∑ i : α, Complex.normSq (v i - (t : ℂ) * u i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hterm : ∀ i : α,
      Complex.normSq (v i - (t : ℂ) * u i) =
        Complex.normSq (u i) * t ^ 2 - 2 * (star (u i) * v i).re * t + Complex.normSq (v i) := by
    intro i
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hmid :
      ∑ x : α, 2 * (star (u x) * v x).re * t =
        2 * (∑ i : α, (star (u i) * v i).re) * t := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hre : (∑ i : α, star (u i) * v i).re = ∑ i : α, (star (u i) * v i).re := by
    simp
  have hsum :
      ∑ i : α, Complex.normSq (v i - (t : ℂ) * u i) =
        (∑ i : α, Complex.normSq (u i)) * t ^ 2 -
          2 * (∑ i : α, star (u i) * v i).re * t + ∑ i : α, Complex.normSq (v i) := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hmid, ← hre]
  linarith

lemma c99_complex_exp_pow_conj (a b r : ℝ) :
    star (Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * (r : ℂ))) =
      Complex.exp (((a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) * (r : ℂ)) := by
  change starRingEnd ℂ (Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * (r : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma c99_complex_exp_pow_mul (a₁ b₁ a₂ b₂ r : ℝ) :
    Complex.exp (((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * (r : ℂ)) *
      Complex.exp (((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) * (r : ℂ)) =
      Complex.exp ((((a₁ + a₂ : ℝ) : ℂ) + ((b₁ + b₂ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma c99_phaseFlip_tstar_exp :
    Complex.exp (Complex.I * (((-Real.pi / (4 * Real.log 3)) * Real.log 3 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I ∧
    (1 + Complex.I) *
      Complex.exp (Complex.I * (((-Real.pi / (4 * Real.log 3)) * Real.log 3 : ℝ) : ℂ)) =
      ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hlog3_ne : Real.log (3 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have harg : (-Real.pi / (4 * Real.log 3)) * Real.log 3 = -(Real.pi / 4) := by
    field_simp [hlog3_ne]
  have hexp :
      Complex.exp (Complex.I * (((-Real.pi / (4 * Real.log 3)) * Real.log 3 : ℝ) : ℂ)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [harg, mul_comm, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  refine ⟨hexp, ?_⟩
  rw [hexp]
  ring_nf
  simp only [Complex.I_sq]
  push_cast
  ring

lemma c99_commute_diagonal_comp {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (d : n → ℂ) (f : ℂ → ℂ)
    (hcomm : M * Matrix.diagonal d = Matrix.diagonal d * M) :
    M * Matrix.diagonal (fun i => f (d i)) = Matrix.diagonal (fun i => f (d i)) * M := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hij : M i j * d j = d i * M i j := by
    have h := congr_fun (congr_fun hcomm i) j
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using h
  by_cases hM : M i j = 0
  · simp [hM]
  · have hd : d j = d i := by
      have hdiff : M i j * (d j - d i) = 0 := by
        linear_combination hij
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact False.elim (hM h0)
      · exact sub_eq_zero.mp h0
    rw [hd]
    ring

lemma c99_commute_unitary_functional_calculus {n : Type*} [Fintype n] [DecidableEq n]
    (A B U : Matrix n n ℂ) (d : n → ℂ) (f : ℂ → ℂ)
    (hAB : A * B = B * A)
    (hUUH : U * U.conjTranspose = 1)
    (_hUHU : U.conjTranspose * U = 1)
    (hdiag : U.conjTranspose * B * U = Matrix.diagonal d) :
    A * (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) =
      (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) * A := by
  have hM : (U.conjTranspose * A * U) * Matrix.diagonal d =
      Matrix.diagonal d * (U.conjTranspose * A * U) := by
    rw [← hdiag]
    calc
      U.conjTranspose * A * U * (U.conjTranspose * B * U)
          = U.conjTranspose * A * (U * U.conjTranspose) * B * U := by
            simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * (A * B) * U := by
            rw [hUUH, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * (B * A) * U := by rw [hAB]
      _ = U.conjTranspose * B * (U * U.conjTranspose) * A * U := by
            rw [hUUH, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * B * U * (U.conjTranspose * A * U) := by
            simp only [Matrix.mul_assoc]
  have hf := c99_commute_diagonal_comp (U.conjTranspose * A * U) d f hM
  calc
    A * (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose)
        = (U * U.conjTranspose) * A * U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose := by
          rw [hUUH, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = U * ((U.conjTranspose * A * U) * Matrix.diagonal (fun i => f (d i))) * U.conjTranspose := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => f (d i)) * (U.conjTranspose * A * U)) * U.conjTranspose := by
          rw [hf]
    _ = (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) * A * (U * U.conjTranspose) := by
          simp only [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (fun i => f (d i)) * U.conjTranspose) * A := by
          rw [hUUH, Matrix.mul_one]

lemma c99_jrsww_left_boundary_sum {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (A : Matrix n n ℂ) (U : Matrix m m ℂ)
    (hK : ∑ a : ι, (K a).conjTranspose * K a = 1)
    (hU : U * U.conjTranspose = 1) :
    ∑ a : ι, (A * (K a).conjTranspose * U) * (A * (K a).conjTranspose * U).conjTranspose =
      A * A.conjTranspose := by
  have hterm : ∀ a : ι,
      (A * (K a).conjTranspose * U) * (A * (K a).conjTranspose * U).conjTranspose =
        A * ((K a).conjTranspose * K a) * A.conjTranspose := by
    intro a
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U U.conjTranspose, hU, Matrix.one_mul]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hK, Matrix.mul_one]

lemma c99_jrsww_left_boundary_trace {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (A : Matrix n n ℂ) (U : Matrix m m ℂ)
    (hK : ∑ a : ι, (K a).conjTranspose * K a = 1)
    (hU : U * U.conjTranspose = 1) :
    ∑ a : ι, ((A * (K a).conjTranspose * U) * (A * (K a).conjTranspose * U).conjTranspose).trace =
      (A * A.conjTranspose).trace := by
  have hsum :
      ∑ a : ι, ((A * (K a).conjTranspose * U) * (A * (K a).conjTranspose * U).conjTranspose).trace =
        (∑ a : ι, (A * (K a).conjTranspose * U) * (A * (K a).conjTranspose * U).conjTranspose).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [hsum, c99_jrsww_left_boundary_sum K A U hK hU]

lemma c99_jrsww_right_boundary_sum {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (A S : Matrix n n ℂ) (T R : Matrix m m ℂ) :
    ∑ a : ι, (A * S * (K a).conjTranspose * T * R) * (A * S * (K a).conjTranspose * T * R).conjTranspose =
      A * (S * (∑ a : ι, (K a).conjTranspose * (T * (R * R.conjTranspose) * T.conjTranspose) * K a) *
        S.conjTranspose) * A.conjTranspose := by
  have hterm : ∀ a : ι,
      (A * S * (K a).conjTranspose * T * R) * (A * S * (K a).conjTranspose * T * R).conjTranspose =
        A * (S * ((K a).conjTranspose * (T * (R * R.conjTranspose) * T.conjTranspose) * K a) *
          S.conjTranspose) * A.conjTranspose := by
    intro a
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]

lemma c99_jrsww_deriv_slope_bound (g : ℝ → ℝ) (d M : ℝ)
    (hderiv : HasDerivAt g d 0)
    (hg0 : g 0 = 0)
    (hbound : ∀ θ : ℝ, 0 < θ → θ < 1 → g θ ≤ θ * M) :
    d ≤ M := by
  have htend := hderiv.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < t :=
    self_mem_nhdsWithin
  have hlt1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ • (g (0 + t) - g 0) ≤ M := by
    filter_upwards [hpos, hlt1] with t ht0 ht1
    have hgt := hbound t ht0 ht1
    rw [zero_add, hg0, sub_zero, smul_eq_mul]
    have hinv : 0 < t⁻¹ := inv_pos.mpr ht0
    have hmul : t⁻¹ * g t ≤ t⁻¹ * (t * M) :=
      mul_le_mul_of_nonneg_left hgt (le_of_lt hinv)
    have hcancel : t⁻¹ * (t * M) = M := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht0), one_mul]
    linarith
  exact le_of_tendsto htend hev

lemma c99_trace_conjTranspose_mul_self_re {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℂ) :
    (A.conjTranspose * A).trace.re = ∑ i : n, ∑ j : m, Complex.normSq (A i j) := by
  have htr : (A.conjTranspose * A).trace = ∑ i : n, ∑ j : m, star (A i j) * A i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  rw [htr]
  have hre : (∑ i : n, ∑ j : m, star (A i j) * A i j).re =
      ∑ i : n, ∑ j : m, (star (A i j) * A i j).re := by
    simp
  rw [hre]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma c99_trace_conjTranspose_mul_re_sq_le {n m : Type*} [Fintype n] [Fintype m]
    (A B : Matrix n m ℂ) :
    ((A.conjTranspose * B).trace.re) ^ 2 ≤
      (A.conjTranspose * A).trace.re * (B.conjTranspose * B).trace.re := by
  have hAB : (A.conjTranspose * B).trace = ∑ p : n × m, star (A p.1 p.2) * B p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  have hAA : (A.conjTranspose * A).trace.re = ∑ p : n × m, Complex.normSq (A p.1 p.2) := by
    rw [Fintype.sum_prod_type, c99_trace_conjTranspose_mul_self_re]
  have hBB : (B.conjTranspose * B).trace.re = ∑ p : n × m, Complex.normSq (B p.1 p.2) := by
    rw [Fintype.sum_prod_type, c99_trace_conjTranspose_mul_self_re]
  rw [hAB, hAA, hBB]
  exact c99_complex_inner_re_sq_le (fun p : n × m => A p.1 p.2) (fun p : n × m => B p.1 p.2)

lemma c99_pure_state_frob_fidelity_chain {n : Type*} [Fintype n]
    (ρ τ : Matrix n n ℂ)
    (hρ_herm : ρ.IsHermitian) (hρ_idem : ρ * ρ = ρ) (hρ_tr : ρ.trace = 1)
    (hτ_herm : τ.IsHermitian) (hτ_norm : (τ * τ).trace.re ≤ 1) :
    ((ρ - τ) * (ρ - τ)).trace.re = 1 + (τ * τ).trace.re - 2 * (ρ * τ).trace.re ∧
    (1 / 2 : ℝ) * ((ρ - τ) * (ρ - τ)).trace.re ≤ 1 - (ρ * τ).trace.re ∧
    (1 - (ρ * τ).trace.re) ^ 2 ≤ ((ρ - τ) * (ρ - τ)).trace.re := by
  have hexpand : (ρ - τ) * (ρ - τ) = ρ - ρ * τ - τ * ρ + τ * τ := by
    rw [sub_mul, mul_sub, mul_sub, hρ_idem]
    abel
  have htr_comm : (τ * ρ).trace = (ρ * τ).trace := Matrix.trace_mul_comm τ ρ
  have htr_eq : ((ρ - τ) * (ρ - τ)).trace = 1 + (τ * τ).trace - 2 * (ρ * τ).trace := by
    rw [hexpand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hρ_tr, htr_comm]
    ring
  have hre_eq : ((ρ - τ) * (ρ - τ)).trace.re = 1 + (τ * τ).trace.re - 2 * (ρ * τ).trace.re := by
    rw [htr_eq]
    simp
  have hupper : (1 / 2 : ℝ) * ((ρ - τ) * (ρ - τ)).trace.re ≤ 1 - (ρ * τ).trace.re := by
    linarith
  have hcs := c99_trace_conjTranspose_mul_re_sq_le ρ (ρ - τ)
  have hρ_ct : ρ.conjTranspose = ρ := hρ_herm
  have hdiff_ct : (ρ - τ).conjTranspose = ρ - τ := by
    rw [Matrix.conjTranspose_sub, hρ_herm, hτ_herm]
  have hinner : (ρ.conjTranspose * (ρ - τ)).trace.re = 1 - (ρ * τ).trace.re := by
    rw [hρ_ct, mul_sub, hρ_idem, Matrix.trace_sub, hρ_tr]
    simp only [Complex.sub_re, Complex.one_re]
  have hρnorm : (ρ.conjTranspose * ρ).trace.re = 1 := by
    rw [hρ_ct, hρ_idem, hρ_tr, Complex.one_re]
  rw [hinner, hρnorm, hdiff_ct, one_mul] at hcs
  exact ⟨hre_eq, hupper, hcs⟩

lemma c99_mixture_trace_re_linear {n : Type*} [Fintype n] {k : ℕ}
    (w : Fin k → ℝ) (M : Fin k → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (ρ * ∑ j : Fin k, ((w j : ℝ) : ℂ) • M j).trace.re =
      ∑ j : Fin k, w j * (ρ * M j).trace.re := by
  have hmul : ρ * ∑ j : Fin k, ((w j : ℝ) : ℂ) • M j =
      ∑ j : Fin k, ((w j : ℝ) : ℂ) • (ρ * M j) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul]
  have htr : (∑ j : Fin k, ((w j : ℝ) : ℂ) • (ρ * M j)).trace =
      ∑ j : Fin k, ((w j : ℝ) : ℂ) * (ρ * M j).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hmul, htr]
  have hre : (∑ j : Fin k, ((w j : ℝ) : ℂ) * (ρ * M j).trace).re =
      ∑ j : Fin k, (((w j : ℝ) : ℂ) * (ρ * M j).trace).re := by
    simp
  rw [hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma c99_jrsww_right_boundary_trace {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (A S : Matrix n n ℂ) (T R : Matrix m m ℂ) :
    ∑ a : ι,
      ((A * S * (K a).conjTranspose * T * R) *
        (A * S * (K a).conjTranspose * T * R).conjTranspose).trace =
      (A * (S * (∑ a : ι, (K a).conjTranspose * (T * (R * R.conjTranspose) * T.conjTranspose) * K a) *
        S.conjTranspose) * A.conjTranspose).trace := by
  have hsum :
      ∑ a : ι,
        ((A * S * (K a).conjTranspose * T * R) *
          (A * S * (K a).conjTranspose * T * R).conjTranspose).trace =
        (∑ a : ι,
          (A * S * (K a).conjTranspose * T * R) *
            (A * S * (K a).conjTranspose * T * R).conjTranspose).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [hsum, c99_jrsww_right_boundary_sum K A S T R]

lemma c99_jrsww_block_cauchy_schwarz {n m ι : Type*}
    [Fintype n] [Fintype m] [Fintype ι]
    (Y W : ι → Matrix n m ℂ) :
    ((∑ a : ι, ((Y a).conjTranspose * W a).trace).re) ^ 2 ≤
      (∑ a : ι, ((Y a).conjTranspose * Y a).trace.re) *
        (∑ a : ι, ((W a).conjTranspose * W a).trace.re) := by
  have hYW :
      ∑ a : ι, ((Y a).conjTranspose * W a).trace =
        ∑ p : ι × n × m, star (Y p.1 p.2.1 p.2.2) * W p.1 p.2.1 p.2.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  have hYY :
      ∑ a : ι, ((Y a).conjTranspose * Y a).trace.re =
        ∑ p : ι × n × m, Complex.normSq (Y p.1 p.2.1 p.2.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, c99_trace_conjTranspose_mul_self_re]
  have hWW :
      ∑ a : ι, ((W a).conjTranspose * W a).trace.re =
        ∑ p : ι × n × m, Complex.normSq (W p.1 p.2.1 p.2.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, c99_trace_conjTranspose_mul_self_re]
  rw [hYW, hYY, hWW]
  exact c99_complex_inner_re_sq_le
    (fun p : ι × n × m => Y p.1 p.2.1 p.2.2)
    (fun p : ι × n × m => W p.1 p.2.1 p.2.2)

lemma c99_exists_le_of_weighted_sum_le {k : ℕ} (w f : Fin k → ℝ) (M : ℝ)
    (hw_nonneg : ∀ j : Fin k, 0 ≤ w j) (hw_sum : ∑ j : Fin k, w j = 1)
    (hle : ∑ j : Fin k, w j * f j ≤ M) :
    ∃ j : Fin k, f j ≤ M := by
  by_contra h
  have hgt_all : ∀ j : Fin k, M < f j := fun j => lt_of_not_ge fun hj => h ⟨j, hj⟩
  have hgt : ∃ j₀ : Fin k, 0 < w j₀ := by
    by_contra hall
    have hzero : ∑ j : Fin k, w j = 0 :=
      Finset.sum_eq_zero fun j _ =>
        le_antisymm (le_of_not_gt fun hj => hall ⟨j, hj⟩) (hw_nonneg j)
    linarith
  rcases hgt with ⟨j₀, hj₀⟩
  have hstrict : ∑ j : Fin k, w j * M < ∑ j : Fin k, w j * f j := by
    refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · intro j _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hgt_all j)) (hw_nonneg j)
    · exact mul_lt_mul_of_pos_left (hgt_all j₀) hj₀
  rw [← Finset.sum_mul, hw_sum, one_mul] at hstrict
  linarith

lemma c99_jrsww_poisson_kernel_pos (θ t : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < Real.sin (Real.pi * θ) / (2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg0 : 0 < Real.pi * θ := mul_pos hpi hθ0
  have harg1 : Real.pi * θ < Real.pi := by nlinarith
  have hsin : 0 < Real.sin (Real.pi * θ) := Real.sin_pos_of_pos_of_lt_pi harg0 harg1
  have hcos_lt : -1 < Real.cos (Real.pi * θ) := by
    have hsq : Real.cos (Real.pi * θ) ^ 2 + Real.sin (Real.pi * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (Real.pi * θ)
    nlinarith
  have hcosh : 1 ≤ Real.cosh (Real.pi * t) := Real.one_le_cosh (Real.pi * t)
  have hden : 0 < 2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ)) := by linarith
  exact div_pos hsin hden

lemma c99_jrsww_log_deriv_slope_bound (f : ℝ → ℝ) (d M : ℝ)
    (hderiv : HasDerivAt f d 0)
    (hf0 : f 0 = 1)
    (hbound : ∀ θ : ℝ, 0 < θ → θ < 1 → Real.log (f θ) ≤ θ * M) :
    d ≤ M := by
  have h1 : HasDerivAt Real.log (f 0)⁻¹ (f 0) :=
    Real.hasDerivAt_log (by rw [hf0]; norm_num)
  have h2 := h1.comp 0 hderiv
  rw [hf0, inv_one, one_mul] at h2
  have hg0 : (Real.log ∘ f) 0 = 0 := by simp [hf0]
  exact c99_jrsww_deriv_slope_bound (Real.log ∘ f) d M h2 hg0 hbound

lemma c99_isometry_trace_mul_conj {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (A B : Matrix n n ℂ)
    (hV : V.conjTranspose * V = 1) :
    ((V * A * V.conjTranspose) * (V * B * V.conjTranspose)).trace = (A * B).trace := by
  calc
    ((V * A * V.conjTranspose) * (V * B * V.conjTranspose)).trace
        = (V * A * (V.conjTranspose * V) * B * V.conjTranspose).trace := by
          simp only [Matrix.mul_assoc]
    _ = (V * (A * B) * V.conjTranspose).trace := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (V.conjTranspose * V * (A * B)).trace := by
          rw [Matrix.trace_mul_cycle]
    _ = (A * B).trace := by
          rw [hV, Matrix.one_mul]

lemma c99_isometry_frob_norm_sq {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (A : Matrix n n ℂ)
    (hV : V.conjTranspose * V = 1) :
    ((V * A * V.conjTranspose).conjTranspose * (V * A * V.conjTranspose)).trace.re =
      (A.conjTranspose * A).trace.re := by
  have hct : (V * A * V.conjTranspose).conjTranspose = V * A.conjTranspose * V.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hct, c99_isometry_trace_mul_conj V A.conjTranspose A hV]

lemma c99_diag_density_frob_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ)
    (hU : U.conjTranspose * U = 1)
    (hd_nonneg : ∀ i : n, 0 ≤ d i)
    (hd_sum : ∑ i : n, d i = 1) :
    let τ := U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose
    (τ * τ).trace.re ≤ 1 := by
  intro τ
  have htr : (τ * τ).trace =
      (Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ))).trace :=
    c99_isometry_trace_mul_conj U _ _ hU
  rw [htr, Matrix.diagonal_mul_diagonal]
  have hdiag :
      (Matrix.diagonal (fun i => (d i : ℂ) * (d i : ℂ))).trace.re = ∑ i : n, d i * d i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
    have hre : (∑ i : n, (d i : ℂ) * (d i : ℂ)).re = ∑ i : n, ((d i : ℂ) * (d i : ℂ)).re := by
      simp
    rw [hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hdiag]
  have hle : ∑ i : n, d i * d i ≤ ∑ i : n, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi_le : d i ≤ 1 := by
      have h1 : d i ≤ ∑ j : n, d j :=
        Finset.single_le_sum (fun j _ => hd_nonneg j) (Finset.mem_univ i)
      linarith
    nlinarith [hd_nonneg i]
  linarith

lemma c99_matrix_sub_frob_eq_zero_iff {n m : Type*} [Fintype n] [Fintype m]
    (A B : Matrix n m ℂ) :
    ((A - B).conjTranspose * (A - B)).trace.re = 0 ↔ A = B := by
  constructor
  · intro h
    rw [c99_trace_conjTranspose_mul_self_re] at h
    have h1 : ∀ i ∈ (Finset.univ : Finset n), ∑ j : m, Complex.normSq ((A - B) i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _).mp h
    ext i j
    have h2 : Complex.normSq ((A - B) i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp
        (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have h3 : (A - B) i j = 0 := Complex.normSq_eq_zero.mp h2
    exact sub_eq_zero.mp h3
  · intro h
    subst h
    simp

lemma c99_hermitian_mul_trace_im_zero {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hstar : star (A * B).trace = (A * B).trace := by
    calc
      star (A * B).trace = ((A * B).conjTranspose).trace := by
        rw [← Matrix.trace_conjTranspose]
      _ = (B.conjTranspose * A.conjTranspose).trace := by
        rw [Matrix.conjTranspose_mul]
      _ = (B * A).trace := by
        rw [hA, hB]
      _ = (A * B).trace := Matrix.trace_mul_comm B A
  have him : (star (A * B).trace).im = (A * B).trace.im := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma c99_kraus_sum_adjoint_trace {n m ι : Type*}
    [Fintype n] [Fintype m] [Fintype ι]
    (K : ι → Matrix m n ℂ) (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    ((∑ a : ι, K a * X * (K a).conjTranspose) * Y).trace =
      (X * (∑ a : ι, (K a).conjTranspose * Y * K a)).trace := by
  rw [Matrix.sum_mul, Matrix.mul_sum]
  have hL : (∑ a : ι, K a * X * (K a).conjTranspose * Y).trace =
      ∑ a : ι, (K a * X * (K a).conjTranspose * Y).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  have hR : (∑ a : ι, X * ((K a).conjTranspose * Y * K a)).trace =
      ∑ a : ι, (X * ((K a).conjTranspose * Y * K a)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    (K a * X * (K a).conjTranspose * Y).trace
        = ((K a * X) * ((K a).conjTranspose * Y)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (((K a).conjTranspose * Y) * (K a * X)).trace :=
          Matrix.trace_mul_comm _ _
    _ = (((K a).conjTranspose * Y * K a) * X).trace := by
          simp only [Matrix.mul_assoc]
    _ = (X * ((K a).conjTranspose * Y * K a)).trace :=
          Matrix.trace_mul_comm _ _

lemma c99_log_100_lt_five : Real.log (100 : ℝ) < 5 := by
  have h1 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
    linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
  have h2 : (11 / 10 : ℝ) ^ 50 ≤ Real.exp (1 / 10) ^ 50 :=
    pow_le_pow_left₀ (by norm_num) h1 50
  have h3 : Real.exp (1 / 10) ^ 50 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : (100 : ℝ) < (11 / 10 : ℝ) ^ 50 := by norm_num
  have h5 : (100 : ℝ) < Real.exp 5 := by linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h5

lemma c99_dispersion_100_lt_coherence_defect :
    Real.sqrt (1 / 100 : ℝ) * Real.sqrt (2 * Real.log (100 : ℝ)) < jlmsCoherenceDefect 1 (1 / 4) := by
  have hcoh : (36 / 100 : ℝ) < jlmsCoherenceDefect 1 (1 / 4) := s7_pt_14.2.2.1
  have hlog : Real.log (100 : ℝ) < 5 := c99_log_100_lt_five
  have hsqrt1 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt (2 * Real.log (100 : ℝ)) < 36 / 10 := by
    have hlt : 2 * Real.log (100 : ℝ) < (36 / 10 : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_lt' (by norm_num)).mpr hlt
  rw [hsqrt1]
  linarith

lemma c99_heisenberg_vs_sql_threshold (c_H c_SQL : ℝ) (N : ℕ)
    (hcH : 0 < c_H) (hcSQL : 0 < c_SQL) (hN : 1 ≤ N) :
    c_H / (N : ℝ) < c_SQL / Real.sqrt (N : ℝ) ↔ (c_H / c_SQL) ^ 2 < (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hNpos)
  constructor
  · intro h
    have h1 : c_H * Real.sqrt (N : ℝ) < c_SQL * (N : ℝ) :=
      (div_lt_div_iff₀ hNpos hsqrt_pos).mp h
    have h2 : c_H < c_SQL * Real.sqrt (N : ℝ) := by
      have h1' : c_H * Real.sqrt (N : ℝ) < (c_SQL * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := by
        rw [mul_assoc, hsq]
        exact h1
      exact lt_of_mul_lt_mul_right h1' (le_of_lt hsqrt_pos)
    have h3 : c_H / c_SQL < Real.sqrt (N : ℝ) :=
      (div_lt_iff₀ hcSQL).mpr (by linarith)
    have h4 : (c_H / c_SQL) ^ 2 < Real.sqrt (N : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h3 (le_of_lt (div_pos hcH hcSQL)) (by norm_num)
    rw [Real.sq_sqrt (le_of_lt hNpos)] at h4
    exact h4
  · intro h
    have h3 : c_H / c_SQL < Real.sqrt (N : ℝ) := by
      have h' : (c_H / c_SQL) ^ 2 < Real.sqrt (N : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hNpos)]
        exact h
      nlinarith [div_pos hcH hcSQL, hsqrt_pos]
    have h2 : c_H < c_SQL * Real.sqrt (N : ℝ) := by
      have hm := (div_lt_iff₀ hcSQL).mp h3
      linarith
    have h1 : c_H * Real.sqrt (N : ℝ) < c_SQL * (N : ℝ) := by
      have hm := mul_lt_mul_of_pos_right h2 hsqrt_pos
      rw [mul_assoc, hsq] at hm
      exact hm
    exact (div_lt_div_iff₀ hNpos hsqrt_pos).mpr h1

lemma c99_pigeonhole_abs_sum_fin {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ) :
    ∃ j : Fin N, |∑ i : Fin N, f i| / (N : ℝ) ≤ |f j| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
    exact ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) hne
  refine ⟨j, ?_⟩
  rw [div_le_iff₀ hNpos]
  have htri : |∑ i : Fin N, f i| ≤ ∑ i : Fin N, |f i| := Finset.abs_sum_le_sum_abs f Finset.univ
  have hsum : ∑ i : Fin N, |f i| ≤ ∑ _i : Fin N, |f j| :=
    Finset.sum_le_sum fun i hi => hjmax i hi
  have hcard : ∑ _i : Fin N, |f j| = (N : ℝ) * |f j| := by
    simp [Finset.sum_const, nsmul_eq_mul]
  linarith

lemma c99_u1_charge_conservation_sum {n m : Type*} {N : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (T_L : Matrix n n ℂ) (T_phys : Fin N → Matrix m m ℂ) (ρ : Matrix n n ℂ)
    (hV : V.conjTranspose * V = 1)
    (hcov : V * T_L = (∑ j : Fin N, T_phys j) * V) :
    ∑ j : Fin N, (T_phys j * (V * ρ * V.conjTranspose)).trace = (T_L * ρ).trace := by
  have hsum :
      ∑ j : Fin N, (T_phys j * (V * ρ * V.conjTranspose)).trace =
        ((∑ j : Fin N, T_phys j) * (V * ρ * V.conjTranspose)).trace := by
    rw [Matrix.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [hsum]
  calc
    ((∑ j : Fin N, T_phys j) * (V * ρ * V.conjTranspose)).trace
        = (((∑ j : Fin N, T_phys j) * V) * ρ * V.conjTranspose).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((V * T_L) * ρ * V.conjTranspose).trace := by
          rw [← hcov]
    _ = (V * (T_L * ρ) * V.conjTranspose).trace := by
          simp only [Matrix.mul_assoc]
    _ = (V.conjTranspose * V * (T_L * ρ)).trace := by
          rw [Matrix.trace_mul_cycle]
    _ = (T_L * ρ).trace := by
          rw [hV, Matrix.one_mul]

lemma c99_u1_charge_diff_pigeonhole {n m : Type*} {N : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (hN : 1 ≤ N)
    (V : Matrix m n ℂ) (T_L : Matrix n n ℂ) (T_phys : Fin N → Matrix m m ℂ)
    (ρ₁ ρ₂ : Matrix n n ℂ)
    (hV : V.conjTranspose * V = 1)
    (hcov : V * T_L = (∑ j : Fin N, T_phys j) * V) :
    ∃ j : Fin N,
      |((T_L * ρ₁).trace - (T_L * ρ₂).trace).re| / (N : ℝ) ≤
        |((T_phys j * (V * ρ₁ * V.conjTranspose)).trace -
          (T_phys j * (V * ρ₂ * V.conjTranspose)).trace).re| := by
  have h1 := c99_u1_charge_conservation_sum V T_L T_phys ρ₁ hV hcov
  have h2 := c99_u1_charge_conservation_sum V T_L T_phys ρ₂ hV hcov
  let f : Fin N → ℝ := fun j =>
    ((T_phys j * (V * ρ₁ * V.conjTranspose)).trace -
      (T_phys j * (V * ρ₂ * V.conjTranspose)).trace).re
  have hsum : ∑ j : Fin N, f j = ((T_L * ρ₁).trace - (T_L * ρ₂).trace).re := by
    dsimp only [f]
    have hre :
        ((∑ j : Fin N, (T_phys j * (V * ρ₁ * V.conjTranspose)).trace) -
          (∑ j : Fin N, (T_phys j * (V * ρ₂ * V.conjTranspose)).trace)).re =
          ∑ j : Fin N,
            ((T_phys j * (V * ρ₁ * V.conjTranspose)).trace -
              (T_phys j * (V * ρ₂ * V.conjTranspose)).trace).re := by
      simp [Finset.sum_sub_distrib]
    rw [← h1, ← h2, hre]
  obtain ⟨j, hj⟩ := c99_pigeonhole_abs_sum_fin hN f
  rw [hsum] at hj
  exact ⟨j, hj⟩

lemma c99_eastin_knill_frob_lower_bound {ι : Type*} [Fintype ι]
    (E_env A B : Matrix ι ι ℂ) (ΔQ M_loc : ℝ) (N : ℕ)
    (hN : 1 ≤ N) (hM : 0 < M_loc) (hΔQ : 0 ≤ ΔQ)
    (hE_herm : E_env.IsHermitian)
    (hE_norm : (E_env.conjTranspose * E_env).trace.re ≤ M_loc ^ 2)
    (hgap : ΔQ / (N : ℝ) ≤ |(E_env * (A - B)).trace.re|) :
    (ΔQ / ((N : ℝ) * M_loc)) ^ 2 ≤ ((A - B).conjTranspose * (A - B)).trace.re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hMsq : 0 < M_loc ^ 2 := sq_pos_of_pos hM
  have hcs := c99_trace_conjTranspose_mul_re_sq_le E_env (A - B)
  have hE_ct : E_env.conjTranspose = E_env := hE_herm
  rw [hE_ct] at hcs
  have hAB_nn : 0 ≤ ((A - B).conjTranspose * (A - B)).trace.re := by
    rw [c99_trace_conjTranspose_mul_self_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hcs2 : ((E_env * (A - B)).trace.re) ^ 2 ≤
      M_loc ^ 2 * ((A - B).conjTranspose * (A - B)).trace.re := by
    have hE_norm' : (E_env * E_env).trace.re ≤ M_loc ^ 2 := by
      rwa [hE_ct] at hE_norm
    nlinarith
  have hgap_sq : (ΔQ / (N : ℝ)) ^ 2 ≤ ((E_env * (A - B)).trace.re) ^ 2 := by
    have hq_nn : 0 ≤ ΔQ / (N : ℝ) := div_nonneg hΔQ (le_of_lt hNpos)
    have h1 := pow_le_pow_left₀ hq_nn hgap 2
    rwa [sq_abs] at h1
  have hcomb : (ΔQ / (N : ℝ)) ^ 2 ≤ M_loc ^ 2 * ((A - B).conjTranspose * (A - B)).trace.re :=
    le_trans hgap_sq hcs2
  have hdiv : (ΔQ / (N : ℝ)) ^ 2 / M_loc ^ 2 ≤ ((A - B).conjTranspose * (A - B)).trace.re := by
    rw [div_le_iff₀ hMsq]
    linarith
  have heq : (ΔQ / ((N : ℝ) * M_loc)) ^ 2 = (ΔQ / (N : ℝ)) ^ 2 / M_loc ^ 2 := by
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hMne : M_loc ≠ 0 := ne_of_gt hM
    field_simp [hNne, hMne]
  rwa [heq]

lemma c99_second_order_rate_rewrite (V ε : ℝ) (N : ℕ) (hV : 0 ≤ V) :
    Real.sqrt (V / (N : ℝ)) * Real.sqrt (2 * Real.log (1 / ε)) =
      Real.sqrt (2 * V * Real.log (1 / ε)) / Real.sqrt (N : ℝ) := by
  rw [Real.sqrt_div hV, div_mul_eq_mul_div, ← Real.sqrt_mul hV]
  congr 2
  ring

lemma c99_jrsww_deriv_to_mixture_log_le {k : ℕ} (g : ℝ → ℝ) (w fid : Fin k → ℝ) (ΔD : ℝ)
    (hderiv : HasDerivAt g (-ΔD) 0)
    (hg0 : g 0 = 1)
    (hbound : ∀ θ : ℝ, 0 < θ → θ < 1 → Real.log (g θ) ≤ θ * ∑ j : Fin k, w j * Real.log (fid j)) :
    ∑ j : Fin k, w j * (-Real.log (fid j)) ≤ ΔD := by
  have h1 := c99_jrsww_log_deriv_slope_bound g (-ΔD) (∑ j : Fin k, w j * Real.log (fid j))
    hderiv hg0 hbound
  have hneg : ∑ j : Fin k, w j * (-Real.log (fid j)) = -(∑ j : Fin k, w j * Real.log (fid j)) := by
    simp [mul_neg, Finset.sum_neg_distrib]
  linarith

lemma c99_jrsww_block_duality_unit_ball {n m ι : Type*}
    [Fintype n] [Fintype m] [Fintype ι]
    (Y W : ι → Matrix n m ℂ)
    (hY : ∑ a : ι, ((Y a).conjTranspose * Y a).trace.re ≤ 1) :
    ((∑ a : ι, ((Y a).conjTranspose * W a).trace).re) ^ 2 ≤
      ∑ a : ι, ((W a).conjTranspose * W a).trace.re := by
  have hcs := c99_jrsww_block_cauchy_schwarz Y W
  have hW_nn : 0 ≤ ∑ a : ι, ((W a).conjTranspose * W a).trace.re := by
    refine Finset.sum_nonneg fun a _ => ?_
    rw [c99_trace_conjTranspose_mul_self_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  nlinarith

lemma c99_pure_state_frob_zero_iff_fid_one {n : Type*} [Fintype n]
    (ρ τ : Matrix n n ℂ)
    (hρ_herm : ρ.IsHermitian) (hρ_idem : ρ * ρ = ρ) (hρ_tr : ρ.trace = 1)
    (hτ_herm : τ.IsHermitian) (hτ_norm : (τ * τ).trace.re ≤ 1) :
    ((ρ - τ) * (ρ - τ)).trace.re = 0 ↔ (ρ * τ).trace.re = 1 := by
  have hchain := c99_pure_state_frob_fidelity_chain ρ τ hρ_herm hρ_idem hρ_tr hτ_herm hτ_norm
  have hdiff_ct : (ρ - τ).conjTranspose = ρ - τ := by
    rw [Matrix.conjTranspose_sub, hρ_herm, hτ_herm]
  have hnn : 0 ≤ ((ρ - τ) * (ρ - τ)).trace.re := by
    have h1 : (ρ - τ) * (ρ - τ) = (ρ - τ).conjTranspose * (ρ - τ) := by rw [hdiff_ct]
    rw [h1, c99_trace_conjTranspose_mul_self_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  constructor
  · intro h0
    have hsq : (1 - (ρ * τ).trace.re) ^ 2 ≤ 0 := by linarith [hchain.2.2]
    nlinarith
  · intro h1
    linarith [hchain.2.1]

lemma c99_eastin_knill_exact_impossibility {ι : Type*} [Fintype ι]
    (E_env A B : Matrix ι ι ℂ) (ΔQ M_loc : ℝ) (N : ℕ)
    (hN : 1 ≤ N) (hM : 0 < M_loc) (hΔQ : 0 < ΔQ)
    (hE_herm : E_env.IsHermitian)
    (hE_norm : (E_env.conjTranspose * E_env).trace.re ≤ M_loc ^ 2)
    (hgap : ΔQ / (N : ℝ) ≤ |(E_env * (A - B)).trace.re|) :
    A ≠ B := by
  intro hAB
  have hlb := c99_eastin_knill_frob_lower_bound E_env A B ΔQ M_loc N hN hM
    (le_of_lt hΔQ) hE_herm hE_norm hgap
  have hzero : ((A - B).conjTranspose * (A - B)).trace.re = 0 :=
    (c99_matrix_sub_frob_eq_zero_iff A B).mpr hAB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpos : 0 < (ΔQ / ((N : ℝ) * M_loc)) ^ 2 :=
    sq_pos_of_pos (div_pos hΔQ (mul_pos hNpos hM))
  linarith

lemma c99_dephase_comp_distinguishability_pos (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : q ≠ 1 / 2) :
    0 < (1 / 2 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 := by
  have hq' : 2 * q - 1 ≠ 0 := by
    intro h
    apply hq
    linarith
  have hsq : 0 < (2 * q - 1) ^ 2 := sq_pos_of_ne_zero hq'
  have hp2 : 0 < 2 - p := by linarith
  exact mul_pos (mul_pos (mul_pos (by norm_num) hp0) hp2) hsq

lemma c99_second_order_dispersion_threshold_iff (A δ : ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hN : 1 ≤ N) :
    Real.sqrt A / Real.sqrt (N : ℝ) ≤ δ ↔ A / δ ^ 2 ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [div_le_iff₀ hsqrt_pos, div_le_iff₀ hδsq]
  constructor
  · intro h
    have hsq : Real.sqrt A ^ 2 ≤ (δ * Real.sqrt (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg A) h 2
    rw [Real.sq_sqrt hA, mul_pow, Real.sq_sqrt (le_of_lt hNpos)] at hsq
    linarith
  · intro h
    have hnn : 0 ≤ δ * Real.sqrt (N : ℝ) := mul_nonneg (le_of_lt hδ) (le_of_lt hsqrt_pos)
    have hsq : Real.sqrt A ^ 2 ≤ (δ * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hA, mul_pow, Real.sq_sqrt (le_of_lt hNpos)]
      linarith
    nlinarith [Real.sqrt_nonneg A, hnn]

lemma c99_jrsww_single_point_of_weighted_log_le {k : ℕ} (w f : Fin k → ℝ) (ΔD : ℝ)
    (hw_nonneg : ∀ j : Fin k, 0 ≤ w j) (hw_sum : ∑ j : Fin k, w j = 1)
    (hf_pos : ∀ j : Fin k, 0 < f j)
    (hlog : ∑ j : Fin k, w j * (-Real.log (f j)) ≤ ΔD) :
    ∃ j : Fin k, Real.exp (-ΔD) ≤ f j ∧ 1 - f j ≤ ΔD := by
  obtain ⟨j, hj⟩ := c99_exists_le_of_weighted_sum_le w (fun i => -Real.log (f i)) ΔD
    hw_nonneg hw_sum hlog
  have hexp : Real.exp (-ΔD) ≤ f j := by
    have h1 : Real.exp (-ΔD) ≤ Real.exp (Real.log (f j)) :=
      Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log (hf_pos j)] at h1
  exact ⟨j, hexp, by linarith [Real.add_one_le_exp (-ΔD)]⟩

lemma c99_jrsww_rpow_log_bound (g : ℝ → ℝ) (M1 : ℝ)
    (hM1 : 0 < M1)
    (hg_pos : ∀ θ : ℝ, 0 < θ → θ < 1 → 0 < g θ)
    (hg_le : ∀ θ : ℝ, 0 < θ → θ < 1 → g θ ≤ M1 ^ θ) :
    ∀ θ : ℝ, 0 < θ → θ < 1 → Real.log (g θ) ≤ θ * Real.log M1 := by
  intro θ hθ0 hθ1
  have h1 : Real.log (g θ) ≤ Real.log (M1 ^ θ) :=
    Real.log_le_log (hg_pos θ hθ0 hθ1) (hg_le θ hθ0 hθ1)
  rwa [Real.log_rpow hM1] at h1

lemma c99_jrsww_weighted_log_le_log_sum {k : ℕ} (w f : Fin k → ℝ)
    (hw_nonneg : ∀ j : Fin k, 0 ≤ w j) (hw_sum : ∑ j : Fin k, w j = 1)
    (hf_pos : ∀ j : Fin k, 0 < f j) :
    ∑ j : Fin k, w j * Real.log (f j) ≤ Real.log (∑ j : Fin k, w j * f j) := by
  have hS_pos : 0 < ∑ j : Fin k, w j * f j := by
    have hgt : ∃ j₀ : Fin k, 0 < w j₀ := by
      by_contra hall
      have hzero : ∑ j : Fin k, w j = 0 :=
        Finset.sum_eq_zero fun j _ =>
          le_antisymm (le_of_not_gt fun hj => hall ⟨j, hj⟩) (hw_nonneg j)
      linarith
    rcases hgt with ⟨j₀, hj₀⟩
    have hterm : 0 < w j₀ * f j₀ := mul_pos hj₀ (hf_pos j₀)
    have hle : w j₀ * f j₀ ≤ ∑ j : Fin k, w j * f j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw_nonneg j) (le_of_lt (hf_pos j)))
        (Finset.mem_univ j₀)
    linarith
  have hstep : ∀ j : Fin k,
      w j * (Real.log (f j) - Real.log (∑ i : Fin k, w i * f i)) ≤
        w j * (f j / (∑ i : Fin k, w i * f i) - 1) := by
    intro j
    have hlog : Real.log (f j / (∑ i : Fin k, w i * f i)) ≤
        f j / (∑ i : Fin k, w i * f i) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hf_pos j) hS_pos)
    rw [Real.log_div (ne_of_gt (hf_pos j)) (ne_of_gt hS_pos)] at hlog
    exact mul_le_mul_of_nonneg_left hlog (hw_nonneg j)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j
  have hL :
      ∑ j : Fin k, w j * (Real.log (f j) - Real.log (∑ i : Fin k, w i * f i)) =
        (∑ j : Fin k, w j * Real.log (f j)) - Real.log (∑ i : Fin k, w i * f i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  have hR :
      ∑ j : Fin k, w j * (f j / (∑ i : Fin k, w i * f i) - 1) = 0 := by
    simp_rw [mul_sub, mul_one, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hw_sum, div_self (ne_of_gt hS_pos), sub_self]
  linarith

lemma c99_jrsww_bures_infidelity_le_neg_log (F ΔD : ℝ)
    (hF0 : 0 < F) (_hF1 : F ≤ 1) (hlog : -Real.log F ≤ ΔD) :
    2 * (1 - Real.sqrt F) ≤ ΔD ∧ 1 - F ≤ ΔD ∧ Real.exp (-ΔD) ≤ F := by
  have hsqrt_pos : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF0
  have hlog_sqrt : Real.log (Real.sqrt F) = Real.log F / 2 := Real.log_sqrt (le_of_lt hF0)
  have h1 : Real.log (Real.sqrt F) ≤ Real.sqrt F - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  have hbures : 2 * (1 - Real.sqrt F) ≤ ΔD := by linarith
  have hinfid : 1 - F ≤ 2 * (1 - Real.sqrt F) := by
    have hsq : Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt (le_of_lt hF0)
    nlinarith [sq_nonneg (1 - Real.sqrt F)]
  have hexp : Real.exp (-ΔD) ≤ F := by
    have h2 : Real.exp (-ΔD) ≤ Real.exp (Real.log F) := Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log hF0] at h2
  exact ⟨hbures, le_trans hinfid hbures, hexp⟩

lemma c99_complex_parallelogram_normSq (u v : ℂ) :
    Complex.normSq (u + v) + Complex.normSq (u - v) =
      2 * Complex.normSq u + 2 * Complex.normSq v := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

lemma c99_matrix_frob_triangle_sq {n m : Type*} [Fintype n] [Fintype m]
    (A B C : Matrix n m ℂ) :
    ((A - C).conjTranspose * (A - C)).trace.re ≤
      2 * ((A - B).conjTranspose * (A - B)).trace.re +
        2 * ((B - C).conjTranspose * (B - C)).trace.re := by
  rw [c99_trace_conjTranspose_mul_self_re, c99_trace_conjTranspose_mul_self_re,
    c99_trace_conjTranspose_mul_self_re]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsplit : (A - C) i j = (A - B) i j + (B - C) i j := by
    simp only [Matrix.sub_apply]
    ring
  rw [hsplit]
  have hpar := c99_complex_parallelogram_normSq ((A - B) i j) ((B - C) i j)
  have hnn : 0 ≤ Complex.normSq ((A - B) i j - (B - C) i j) := Complex.normSq_nonneg _
  linarith

lemma c99_tendsto_const_div_sqrt_nat (A : ℝ) :
    Filter.Tendsto (fun N : ℕ => A / Real.sqrt (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|A| / ε) ^ 2)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsqrt_pos, div_lt_iff₀ hsqrt_pos]
  have hlt : (|A| / ε) ^ 2 < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN0)
  have hlt_sq : (|A| / ε) ^ 2 < Real.sqrt (N : ℝ) ^ 2 := by
    rwa [Real.sq_sqrt (le_of_lt hNpos)]
  have hdiv : |A| / ε < Real.sqrt (N : ℝ) := by
    nlinarith [div_nonneg (abs_nonneg A) (le_of_lt hε), hsqrt_pos]
  have hmul := (div_lt_iff₀ hε).mp hdiv
  linarith

lemma c99_tendsto_sub_const_div_sqrt_nat (C A : ℝ) :
    Filter.Tendsto (fun N : ℕ => C - A / Real.sqrt (N : ℝ)) Filter.atTop (nhds C) := by
  have h := (tendsto_const_nhds (x := C)).sub (c99_tendsto_const_div_sqrt_nat A)
  simpa only [sub_zero] using h

lemma c99_tendsto_add_const_div_sqrt_nat (C A : ℝ) :
    Filter.Tendsto (fun N : ℕ => C + A / Real.sqrt (N : ℝ)) Filter.atTop (nhds C) := by
  have h := (tendsto_const_nhds (x := C)).add (c99_tendsto_const_div_sqrt_nat A)
  simpa only [add_zero] using h

lemma c99_heisenberg_div_sql_tendsto_zero (c_H c_SQL : ℝ) (hcSQL : 0 < c_SQL) :
    Filter.Tendsto (fun N : ℕ => (c_H / (N : ℝ)) / (c_SQL / Real.sqrt (N : ℝ)))
      Filter.atTop (nhds 0) := by
  refine (c99_tendsto_const_div_sqrt_nat (c_H / c_SQL)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  field_simp [ne_of_gt hNpos, ne_of_gt hcSQL, ne_of_gt hsqrt_pos]
  rw [Real.sq_sqrt (le_of_lt hNpos)]


-- =============================================================================
-- Stage VII-C Complex-Analytic Engine (Cycle 217 & 218)
-- =============================================================================

lemma c217_hadamard_three_lines_entire
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (B M₀ M₁ : ℝ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (hB : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ B)
    (h0 : ∀ y : ℝ, ‖g (Complex.I * (y : ℂ))‖ ≤ M₀)
    (h1 : ∀ y : ℝ, ‖g (1 + Complex.I * (y : ℂ))‖ ≤ M₁)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖g (θ : ℂ)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  set c₀ : ℝ := Real.log M₀
  set c₁ : ℝ := Real.log M₁
  have hrhs : M₀ ^ (1 - θ) * M₁ ^ θ = Real.exp ((1 - θ) * c₀ + θ * c₁) := by
    rw [Real.rpow_def_of_pos hM₀, Real.rpow_def_of_pos hM₁, ← Real.exp_add]
    congr 1; ring
  rw [hrhs]
  have hstep : ∀ ε : ℝ, 0 < ε →
      ‖g (θ : ℂ)‖ * Real.exp (-(1 - θ) * c₀ - θ * c₁) ≤ Real.exp ε := by
    intro ε hε
    let G : ℂ → ℂ := fun z =>
      g z * Complex.exp (-((1 : ℂ) - z) * (c₀ : ℂ) - z * (c₁ : ℂ) + (ε : ℂ) * (z ^ 2 - 1))
    have hG_diff : Differentiable ℂ G := by
      refine hg.mul (Complex.differentiable_exp.comp ?_)
      have h1d : Differentiable ℂ (fun z : ℂ => -((1 : ℂ) - z) * (c₀ : ℂ)) :=
        (((differentiable_const _).sub differentiable_id).neg).mul (differentiable_const _)
      have h2d : Differentiable ℂ (fun z : ℂ => z * (c₁ : ℂ)) :=
        differentiable_id.mul (differentiable_const _)
      have h3d : Differentiable ℂ (fun z : ℂ => (ε : ℂ) * (z ^ 2 - 1)) :=
        (differentiable_const _).mul ((differentiable_id.pow 2).sub (differentiable_const _))
      exact (h1d.sub h2d).add h3d
    have hG_norm : ∀ z : ℂ, ‖G z‖ = ‖g z‖ *
        Real.exp (-(1 - z.re) * c₀ - z.re * c₁ + ε * (z.re ^ 2 - z.im ^ 2 - 1)) := by
      intro z
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp]
      congr 2
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, sq]
      ring
    set B' : ℝ := max B 1
    have hB'pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hB_le : B ≤ B' := le_max_left B 1
    set K : ℝ := max (-c₀) (-c₁)
    set R : ℝ := Real.sqrt (max 1 ((Real.log B' + K) / ε + 1))
    have hR1 : 1 ≤ R := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ R := Real.sqrt_le_sqrt (le_max_left _ _)
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hRsq : (Real.log B' + K) / ε ≤ R ^ 2 := by
      have hnn : 0 ≤ max 1 ((Real.log B' + K) / ε + 1) := le_trans zero_le_one (le_max_left _ _)
      rw [Real.sq_sqrt hnn]
      exact le_trans (by linarith) (le_max_right _ _)
    let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < R}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hU_bdd : Bornology.IsBounded U := by
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + R)).subset ?_
      intro z hz
      simp only [Metric.mem_closedBall, Complex.dist_eq, sub_zero]
      have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have habs : z.im ^ 2 < R ^ 2 := by
        have := hz.2.2
        rw [abs_lt] at this
        nlinarith
      have hre : z.re ^ 2 < 1 := by nlinarith [hz.1, hz.2.1]
      nlinarith [norm_nonneg z]
    have hU_cl : closure U ⊆ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ R} := by
      refine closure_minimal ?_ ?_
      · intro z ⟨ha, hb, hc⟩; exact ⟨le_of_lt ha, le_of_lt hb, le_of_lt hc⟩
      · exact (isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hfront : ∀ z ∈ frontier U, ‖G z‖ ≤ 1 := by
      intro z hz
      have hcl := hU_cl hz.1
      have hnot : z ∉ U := by
        rw [frontier, hU_open.interior_eq] at hz
        exact hz.2
      rw [hG_norm]
      rcases lt_or_eq_of_le hcl.1 with hre0 | hre0
      · rcases lt_or_eq_of_le hcl.2.1 with hre1 | hre1
        · have him : |z.im| = R := by
            rcases lt_or_eq_of_le hcl.2.2 with hlt | heq
            · exact False.elim (hnot ⟨hre0, hre1, hlt⟩)
            · exact heq
          have hz_im_sq : z.im ^ 2 = R ^ 2 := by
            rw [← sq_abs, him]
          have hgB : ‖g z‖ ≤ B' := le_trans (hB z hcl.1 hcl.2.1) hB_le
          have hconv : -(1 - z.re) * c₀ - z.re * c₁ ≤ K := by
            have h1k : -c₀ ≤ K := le_max_left _ _
            have h2k : -c₁ ≤ K := le_max_right _ _
            nlinarith [hcl.1, hcl.2.1]
          have hexp_le : -(1 - z.re) * c₀ - z.re * c₁ + ε * (z.re ^ 2 - z.im ^ 2 - 1) ≤
              -Real.log B' := by
            have hεR : Real.log B' + K ≤ R ^ 2 * ε := (div_le_iff₀ hε).mp hRsq
            have hre_le : z.re ^ 2 - 1 ≤ 0 := by nlinarith [hcl.1, hcl.2.1]
            nlinarith
          calc ‖g z‖ * Real.exp (-(1 - z.re) * c₀ - z.re * c₁ + ε * (z.re ^ 2 - z.im ^ 2 - 1))
              ≤ B' * Real.exp (-Real.log B') := by
                exact mul_le_mul hgB (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) (le_of_lt hB'pos)
            _ = B' * B'⁻¹ := by rw [Real.exp_neg, Real.exp_log hB'pos]
            _ = 1 := mul_inv_cancel₀ (ne_of_gt hB'pos)
        · have hz_eq : z = 1 + Complex.I * (z.im : ℂ) := by
            apply Complex.ext <;> simp [hre1]
          have hgz : ‖g z‖ ≤ M₁ := by rw [hz_eq]; exact h1 z.im
          have hexp_le : -(1 - z.re) * c₀ - z.re * c₁ + ε * (z.re ^ 2 - z.im ^ 2 - 1) ≤ -c₁ := by
            rw [hre1]; nlinarith [sq_nonneg z.im]
          calc ‖g z‖ * Real.exp (-(1 - z.re) * c₀ - z.re * c₁ + ε * (z.re ^ 2 - z.im ^ 2 - 1))
              ≤ M₁ * Real.exp (-c₁) := by
                exact mul_le_mul hgz (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) (le_of_lt hM₁)
            _ = M₁ * M₁⁻¹ := by rw [Real.exp_neg, Real.exp_log hM₁]
            _ = 1 := mul_inv_cancel₀ (ne_of_gt hM₁)
      · have hz_eq : z = Complex.I * (z.im : ℂ) := by
          apply Complex.ext <;> simp [← hre0]
        have hgz : ‖g z‖ ≤ M₀ := by rw [hz_eq]; exact h0 z.im
        have hexp_le : -(1 - z.re) * c₀ - z.re * c₁ + ε * (z.re ^ 2 - z.im ^ 2 - 1) ≤ -c₀ := by
          rw [← hre0]; nlinarith [sq_nonneg z.im]
        calc ‖g z‖ * Real.exp (-(1 - z.re) * c₀ - z.re * c₁ + ε * (z.re ^ 2 - z.im ^ 2 - 1))
            ≤ M₀ * Real.exp (-c₀) := by
              exact mul_le_mul hgz (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) (le_of_lt hM₀)
          _ = M₀ * M₀⁻¹ := by rw [Real.exp_neg, Real.exp_log hM₀]
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hM₀)
    have hθ_cl : (θ : ℂ) ∈ closure U := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      set s : ℝ := min (δ / 2) (1 / 4)
      have hspos : 0 < s := lt_min (half_pos hδ) (by norm_num)
      have hs1 : s ≤ 1 / 4 := min_le_right _ _
      have hs2 : s ≤ δ / 2 := min_le_left _ _
      let t : ℝ := if θ ≤ 1 / 2 then θ + s else θ - s
      refine ⟨(t : ℂ), ?_, ?_⟩
      · show 0 < ((t : ℂ)).re ∧ ((t : ℂ)).re < 1 ∧ |((t : ℂ)).im| < R
        simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
        refine ⟨?_, ?_, hRpos⟩ <;> dsimp only [t] <;> split_ifs <;> linarith
      · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        dsimp only [t]
        split_ifs
        · have : θ - (θ + s) = -s := by ring
          rw [this, abs_neg, abs_of_pos hspos]; linarith
        · have : θ - (θ - s) = s := by ring
          rw [this, abs_of_pos hspos]; linarith
    have hGθ : ‖G (θ : ℂ)‖ ≤ 1 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hG_diff.diffContOnCl hfront hθ_cl
    rw [hG_norm] at hGθ
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hGθ
    have hexp_split : Real.exp (-(1 - θ) * c₀ - θ * c₁ + ε * (θ ^ 2 - 0 ^ 2 - 1)) =
        Real.exp (-(1 - θ) * c₀ - θ * c₁) * Real.exp (ε * (θ ^ 2 - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, ← mul_assoc] at hGθ
    have hge : Real.exp (-ε) ≤ Real.exp (ε * (θ ^ 2 - 1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg θ]
    have hmul : ‖g (θ : ℂ)‖ * Real.exp (-(1 - θ) * c₀ - θ * c₁) * Real.exp (-ε) ≤ 1 := by
      refine le_trans ?_ hGθ
      exact mul_le_mul_of_nonneg_left hge (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    calc ‖g (θ : ℂ)‖ * Real.exp (-(1 - θ) * c₀ - θ * c₁)
        = ‖g (θ : ℂ)‖ * Real.exp (-(1 - θ) * c₀ - θ * c₁) * Real.exp (-ε) * Real.exp ε := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 1 * Real.exp ε := mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
      _ = Real.exp ε := one_mul _
  set x : ℝ := ‖g (θ : ℂ)‖ * Real.exp (-(1 - θ) * c₀ - θ * c₁)
  have hx_le : x ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hlogpos : 0 < Real.log x := Real.log_pos hlt
    have hε : 0 < Real.log x / 2 := half_pos hlogpos
    have hbd := hstep (Real.log x / 2) hε
    have hexp_lt : Real.exp (Real.log x / 2) < x := by
      have : Real.exp (Real.log x / 2) < Real.exp (Real.log x) :=
        Real.exp_lt_exp.mpr (by linarith)
      rwa [Real.exp_log (lt_trans zero_lt_one hlt)] at this
    linarith
  have hinv : Real.exp (-(1 - θ) * c₀ - θ * c₁) * Real.exp ((1 - θ) * c₀ + θ * c₁) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc ‖g (θ : ℂ)‖
      = x * Real.exp ((1 - θ) * c₀ + θ * c₁) := by
        dsimp only [x]; rw [mul_assoc, hinv, mul_one]
    _ ≤ 1 * Real.exp ((1 - θ) * c₀ + θ * c₁) :=
        mul_le_mul_of_nonneg_right hx_le (Real.exp_nonneg _)
    _ = Real.exp ((1 - θ) * c₀ + θ * c₁) := one_mul _

lemma c217_schwarz_boundary_rigidity
    (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (hbd : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖h w‖ ≤ 1)
    (h1 : h 1 = 1) (hd : (deriv h 1).re = 0) :
    h (-1) = 1 := by
  set a : ℂ := h 0
  have ha_le : ‖a‖ ≤ 1 := hbd 0 (by simp)
  rcases lt_or_eq_of_le ha_le with ha_lt | ha_eq
  · exfalso
    let φ : ℂ → ℂ := fun w => (h w - a) / (1 - star a * h w)
    let V : Set ℂ := {w : ℂ | 1 - star a * h w ≠ 0}
    have hV_open : IsOpen V :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul hh.continuous))
    have hV_sub : Metric.closedBall (0 : ℂ) 1 ⊆ V := by
      intro w hw
      simp only [Metric.mem_closedBall, Complex.dist_eq, sub_zero] at hw
      show 1 - star a * h w ≠ 0
      intro hzero
      have heq : star a * h w = 1 := (sub_eq_zero.mp hzero).symm
      have hnorm : ‖star a * h w‖ = 1 := by rw [heq, norm_one]
      rw [norm_mul, norm_star] at hnorm
      have hhw : ‖h w‖ ≤ 1 := hbd w hw
      nlinarith [norm_nonneg a, norm_nonneg (h w)]
    have hφ_diff : DifferentiableOn ℂ φ V :=
      (hh.differentiableOn.sub (differentiableOn_const _)).div
        ((differentiableOn_const _).sub ((differentiableOn_const _).mul hh.differentiableOn))
        (fun _ hw => hw)
    have hds_diff : DifferentiableOn ℂ (dslope φ 0) V :=
      (Complex.differentiableOn_dslope
        (hV_open.mem_nhds (hV_sub (Metric.mem_closedBall_self zero_le_one)))).mpr hφ_diff
    have hcl_sub : closure (Metric.ball (0 : ℂ) 1) ⊆ Metric.closedBall 0 1 :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hds_dc : DiffContOnCl ℂ (dslope φ 0) (Metric.ball 0 1) :=
      ⟨hds_diff.mono (Metric.ball_subset_closedBall.trans hV_sub),
       hds_diff.continuousOn.mono (hcl_sub.trans hV_sub)⟩
    have hφ0 : φ 0 = 0 := by simp [φ, a]
    have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖dslope φ 0 w‖ ≤ 1 := by
      intro w hw
      have hw_le : ‖w‖ ≤ 1 := by
        have := hcl_sub hw.1
        simpa [Metric.mem_closedBall, Complex.dist_eq] using this
      have hw_not : ¬ ‖w‖ < 1 := by
        have := hw.2
        rw [Metric.isOpen_ball.interior_eq] at this
        simpa [Metric.mem_ball, Complex.dist_eq] using this
      have hw_eq : ‖w‖ = 1 := le_antisymm hw_le (not_lt.mp hw_not)
      have hw_ne : w ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hw_eq; norm_num at hw_eq
      rw [dslope_of_ne φ hw_ne, slope_def_field, hφ0, sub_zero, sub_zero, norm_div, hw_eq, div_one]
      have hden_ne : 1 - star a * h w ≠ 0 := hV_sub (hcl_sub hw.1)
      have hden_pos : 0 < ‖1 - star a * h w‖ := norm_pos_iff.mpr hden_ne
      dsimp only [φ]
      rw [norm_div, div_le_one hden_pos]
      have hns : Complex.normSq (h w - a) ≤ Complex.normSq (1 - star a * h w) := by
        have hid : Complex.normSq (1 - star a * h w) - Complex.normSq (h w - a) =
            (1 - Complex.normSq a) * (1 - Complex.normSq (h w)) := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
            Complex.conj_im]
          ring
        have ha_sq : Complex.normSq a < 1 := by
          rw [← Complex.sq_norm]; nlinarith [norm_nonneg a]
        have hu_sq : Complex.normSq (h w) ≤ 1 := by
          rw [← Complex.sq_norm]; nlinarith [hbd w hw_le, norm_nonneg (h w)]
        nlinarith
      have hsq : ‖h w - a‖ ^ 2 ≤ ‖1 - star a * h w‖ ^ 2 := by
        simpa [Complex.sq_norm] using hns
      nlinarith [norm_nonneg (h w - a), norm_nonneg (1 - star a * h w)]
    have hds_le : ∀ w ∈ closure (Metric.ball (0 : ℂ) 1), ‖dslope φ 0 w‖ ≤ 1 :=
      fun w hw => Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hds_dc hfront hw
    have hreal_le : ∀ r : ℝ, 0 < r → r < 1 → Complex.normSq (φ (r : ℂ)) ≤ r ^ 2 := by
      intro r hr0 hr1
      have hr_mem : (r : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) :=
        subset_closure (by simp [Metric.mem_ball, abs_of_pos hr0, hr1])
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
      have h1r := hds_le (r : ℂ) hr_mem
      rw [dslope_of_ne φ hr_ne, slope_def_field, hφ0, sub_zero, sub_zero, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_le_one hr0] at h1r
      rw [← Complex.sq_norm]
      nlinarith [norm_nonneg (φ (r : ℂ))]
    have h1V : (1 : ℂ) ∈ V := hV_sub (by simp [Metric.mem_closedBall])
    have hden1 : 1 - star a ≠ 0 := by simpa [V, h1] using h1V
    have h1a_ne : 1 - a ≠ 0 := by
      intro hz
      apply hden1
      have : star (1 - a) = 0 := by rw [hz, star_zero]
      simpa using this
    have hh1_deriv : HasDerivAt h (deriv h 1) 1 := hh.differentiableAt.hasDerivAt
    have hnum_deriv : HasDerivAt (fun w => h w - a) (deriv h 1) 1 :=
      hh1_deriv.sub_const a
    have hden_deriv : HasDerivAt (fun w => 1 - star a * h w) (-(star a * deriv h 1)) 1 :=
      (hh1_deriv.const_mul (star a)).const_sub 1
    have hφ_deriv_raw : HasDerivAt φ
        ((deriv h 1 * (1 - star a * h 1) - (h 1 - a) * (-(star a * deriv h 1))) /
          (1 - star a * h 1) ^ 2) 1 :=
      hnum_deriv.div hden_deriv (by simpa [V] using h1V)
    set dφ : ℂ := deriv h 1 * ((1 - Complex.normSq a : ℝ) : ℂ) / (1 - star a) ^ 2
    have hdφ_eq :
        (deriv h 1 * (1 - star a * h 1) - (h 1 - a) * (-(star a * deriv h 1))) /
          (1 - star a * h 1) ^ 2 = dφ := by
      rw [h1, mul_one]
      congr 1
      have hmul : a * star a = ((Complex.normSq a : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      push_cast
      linear_combination -deriv h 1 * hmul
    have hφ_deriv : HasDerivAt φ dφ 1 := hdφ_eq ▸ hφ_deriv_raw
    have hφR_deriv : HasDerivAt (fun r : ℝ => φ (r : ℂ)) dφ 1 := hφ_deriv.comp_ofReal
    have hre_deriv : HasDerivAt (fun r : ℝ => (φ (r : ℂ)).re) dφ.re 1 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 hφR_deriv
    have him_deriv : HasDerivAt (fun r : ℝ => (φ (r : ℂ)).im) dφ.im 1 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 1 hφR_deriv
    let g : ℝ → ℝ := fun r => Complex.normSq (φ (r : ℂ)) - r ^ 2
    have hg_eq : g = fun r : ℝ =>
        (φ (r : ℂ)).re * (φ (r : ℂ)).re + (φ (r : ℂ)).im * (φ (r : ℂ)).im - r ^ 2 := by
      ext r; simp only [g, Complex.normSq_apply]
    have hg_deriv : HasDerivAt g
        ((dφ.re * (φ 1).re + (φ 1).re * dφ.re) +
          (dφ.im * (φ 1).im + (φ 1).im * dφ.im) - (2 * (1 : ℝ) ^ (2 - 1))) 1 := by
      rw [hg_eq]
      exact ((hre_deriv.mul hre_deriv).add (him_deriv.mul him_deriv)).sub (hasDerivAt_pow 2 (1 : ℝ))
    have hdot_zero : (φ 1).re * dφ.re + (φ 1).im * dφ.im = 0 := by
      have hφ1 : φ 1 = (1 - a) / (1 - star a) := by simp [φ, h1]
      have hprod : star (φ 1) * dφ =
          deriv h 1 * (((1 - Complex.normSq a) / Complex.normSq (1 - a) : ℝ) : ℂ) := by
        rw [hφ1, star_div₀, star_sub, star_sub, star_one, star_star]
        dsimp only [dφ]
        have hns1a : (1 - a) * (1 - star a) = ((Complex.normSq (1 - a) : ℝ) : ℂ) := by
          have : (1 - a) * star (1 - a) = ((Complex.normSq (1 - a) : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          simpa using this
        have hns1a_ne : ((Complex.normSq (1 - a) : ℝ) : ℂ) ≠ 0 := by
          rw [← hns1a]; exact mul_ne_zero h1a_ne hden1
        push_cast
        field_simp [h1a_ne, hden1, hns1a_ne]
        linear_combination -deriv h 1 * (1 - (Complex.normSq a : ℂ)) * hns1a
      have hre_prod : (star (φ 1) * dφ).re = (φ 1).re * dφ.re + (φ 1).im * dφ.im := by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      rw [← hre_prod, hprod]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hd, zero_mul, mul_zero, sub_zero]
    have hg_deriv_neg2 : HasDerivAt g (-2) 1 := by
      have h1pow : (2 : ℝ) * (1 : ℝ) ^ (2 - 1) = 2 := by norm_num
      have hval : (dφ.re * (φ 1).re + (φ 1).re * dφ.re) +
          (dφ.im * (φ 1).im + (φ 1).im * dφ.im) - (2 * (1 : ℝ) ^ (2 - 1)) = -2 := by
        linarith [hdot_zero, h1pow]
      exact hval ▸ hg_deriv
    have hg1 : g 1 = 0 := by
      have hφ1 : φ 1 = (1 - a) / (1 - star a) := by simp [φ, h1]
      have hnorm1 : ‖φ 1‖ = 1 := by
        rw [hφ1, norm_div]
        have hst : 1 - star a = star (1 - a) := by simp
        rw [hst, norm_star, div_self (norm_ne_zero_iff.mpr h1a_ne)]
      dsimp only [g]
      rw [Complex.ofReal_one, ← Complex.sq_norm, hnorm1]
      norm_num
    have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv_neg2).eventually
      (Iio_mem_nhds (by norm_num : (-2 : ℝ) < 0))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
    rcases htend with ⟨δ, hδ, hδ_prop⟩
    set t : ℝ := -min (δ / 2) (1 / 2)
    have ht_neg : t < 0 := by
      dsimp only [t]; linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
    have ht_mem : t ∈ ({0}ᶜ : Set ℝ) := ne_of_lt ht_neg
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
      dsimp only [t]; linarith [min_le_left (δ / 2) (1 / 2)]
    have hlt0 : t⁻¹ * (g (1 + t) - g 1) < 0 := by
      simpa [smul_eq_mul] using @hδ_prop t ht_dist ht_mem
    have h1t_pos : 0 < 1 + t := by
      dsimp only [t]; linarith [min_le_right (δ / 2) (1 / 2)]
    have h1t_lt : 1 + t < 1 := by linarith
    have hg_le : g (1 + t) ≤ 0 := by
      dsimp only [g]
      linarith [hreal_le (1 + t) h1t_pos h1t_lt]
    have hge0 : 0 ≤ t⁻¹ * (g (1 + t) - g 1) := by
      rw [hg1, sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt ht_neg)) hg_le
    linarith
  · have heq : Set.EqOn h (Function.const ℂ a) (Metric.ball 0 1) := by
      refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hh.differentiableOn
        (Metric.mem_ball_self zero_lt_one) ?_
      intro w hw
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero] at hw
      show ‖h w‖ ≤ ‖h 0‖
      calc ‖h w‖ ≤ 1 := hbd w (le_of_lt hw)
        _ = ‖h 0‖ := ha_eq.symm
    have hcl_eq : closure (Metric.ball (0 : ℂ) 1) ⊆ {w : ℂ | h w = a} :=
      closure_minimal heq (isClosed_eq hh.continuous continuous_const)
    have hmem_unit : ∀ u : ℂ, ‖u‖ = 1 → u ∈ closure (Metric.ball (0 : ℂ) 1) := by
      intro u hu
      rw [Metric.mem_closure_iff]
      intro δ hδ
      set s : ℝ := min (δ / 2) (1 / 2)
      have hs0 : 0 < s := lt_min (half_pos hδ) (by norm_num)
      have hs1 : s ≤ 1 / 2 := min_le_right _ _
      have hs2 : s ≤ δ / 2 := min_le_left _ _
      refine ⟨((1 - s : ℝ) : ℂ) * u, ?_, ?_⟩
      · simp only [Metric.mem_ball, Complex.dist_eq, sub_zero, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, hu, mul_one, abs_of_pos (by linarith : 0 < 1 - s)]
        linarith
      · have hsub : u - ((1 - s : ℝ) : ℂ) * u = (s : ℂ) * u := by push_cast; ring
        rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one,
          abs_of_pos hs0]
        linarith
    have ha1 : h 1 = a := hcl_eq (hmem_unit 1 (by simp))
    have ham1 : h (-1) = a := hcl_eq (hmem_unit (-1) (by simp))
    rw [ham1, ← ha1, h1]



noncomputable def c218_holoMatPow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (z : ℂ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i =>
      if 0 < hA.eigenvalues i then Complex.exp (z * (Real.log (hA.eigenvalues i) : ℂ)) else 0) *
    (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose

noncomputable def c218_holoMatLog {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i =>
      if 0 < hA.eigenvalues i then (Real.log (hA.eigenvalues i) : ℂ) else 0) *
    (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose

lemma c218_holoMatPow_eq_petzMatPowComplex {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (z : ℂ) :
    c218_holoMatPow A hA z = petzMatPowComplex A hA z.re z.im := by
  unfold c218_holoMatPow petzMatPowComplex
  congr 2
  congr 1
  funext i
  rw [Complex.re_add_im]

lemma c218_holoMatPow_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (z₁ z₂ : ℂ) :
    c218_holoMatPow A hA z₁ * c218_holoMatPow A hA z₂ =
      c218_holoMatPow A hA (z₁ + z₂) := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hA.eigenvectorUnitary.prop.1
  unfold c218_holoMatPow
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  set D₁ : Matrix n n ℂ := Matrix.diagonal (fun i =>
    if 0 < hA.eigenvalues i then Complex.exp (z₁ * (Real.log (hA.eigenvalues i) : ℂ)) else 0)
  set D₂ : Matrix n n ℂ := Matrix.diagonal (fun i =>
    if 0 < hA.eigenvalues i then Complex.exp (z₂ * (Real.log (hA.eigenvalues i) : ℂ)) else 0)
  have hstep : U.conjTranspose * (U * (D₂ * U.conjTranspose)) = D₂ * U.conjTranspose := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc
    U * D₁ * U.conjTranspose * (U * D₂ * U.conjTranspose)
      = U * (D₁ * (U.conjTranspose * (U * (D₂ * U.conjTranspose)))) := by
          simp only [Matrix.mul_assoc]
    _ = U * (D₁ * (D₂ * U.conjTranspose)) := by rw [hstep]
    _ = U * (D₁ * D₂) * U.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i =>
          if 0 < hA.eigenvalues i then Complex.exp ((z₁ + z₂) * (Real.log (hA.eigenvalues i) : ℂ)) else 0) *
        U.conjTranspose := by
          simp only [D₁, D₂, Matrix.diagonal_mul_diagonal]
          congr 2
          congr 1
          funext i
          split_ifs with h
          · rw [← Complex.exp_add, add_mul]
          · simp

lemma c218_holoMatPow_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (z : ℂ) :
    (c218_holoMatPow A hA z).conjTranspose = c218_holoMatPow A hA (star z) := by
  unfold c218_holoMatPow
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp only [↓reduceIte]
    split_ifs with h
    · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← Complex.star_def]
    · simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, star_zero]

lemma c218_holoMatPow_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (z : ℂ) (i j : n) :
    c218_holoMatPow A hA z i j =
      ∑ k : n, (hA.eigenvectorUnitary : Matrix n n ℂ) i k *
        (if 0 < hA.eigenvalues k then Complex.exp (z * (Real.log (hA.eigenvalues k) : ℂ)) else 0) *
        star ((hA.eigenvectorUnitary : Matrix n n ℂ) j k) := by
  unfold c218_holoMatPow
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

lemma c218_holoMatLog_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (i j : n) :
    c218_holoMatLog A hA i j =
      ∑ k : n, (hA.eigenvectorUnitary : Matrix n n ℂ) i k *
        (if 0 < hA.eigenvalues k then (Real.log (hA.eigenvalues k) : ℂ) else 0) *
        star ((hA.eigenvectorUnitary : Matrix n n ℂ) j k) := by
  unfold c218_holoMatLog
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

lemma c218_holoMatPow_differentiable {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (i j : n) :
    Differentiable ℂ (fun z => c218_holoMatPow A hA z i j) := by
  have hfun : (fun z => c218_holoMatPow A hA z i j) =
      fun z => ∑ k : n, (hA.eigenvectorUnitary : Matrix n n ℂ) i k *
        (if 0 < hA.eigenvalues k then Complex.exp (z * (Real.log (hA.eigenvalues k) : ℂ)) else 0) *
        star ((hA.eigenvectorUnitary : Matrix n n ℂ) j k) := by
    funext z
    exact c218_holoMatPow_apply A hA z i j
  rw [hfun]
  refine Differentiable.fun_sum (fun k _ => ?_)
  split_ifs
  · exact ((differentiable_id.mul_const _).cexp.const_mul _).mul_const _
  · exact differentiable_const _

lemma c218_holoMatPow_hasDerivAt_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (i j : n) :
    HasDerivAt (fun z => c218_holoMatPow A hA z i j) (c218_holoMatLog A hA i j) 0 := by
  have hfun : (fun z => c218_holoMatPow A hA z i j) =
      fun z => ∑ k : n, (hA.eigenvectorUnitary : Matrix n n ℂ) i k *
        (if 0 < hA.eigenvalues k then Complex.exp (z * (Real.log (hA.eigenvalues k) : ℂ)) else 0) *
        star ((hA.eigenvectorUnitary : Matrix n n ℂ) j k) := by
    funext z
    exact c218_holoMatPow_apply A hA z i j
  rw [hfun, c218_holoMatLog_apply]
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  split_ifs
  · have h1 : HasDerivAt (fun z : ℂ => z * (Real.log (hA.eigenvalues k) : ℂ))
        ((Real.log (hA.eigenvalues k) : ℂ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (Real.log (hA.eigenvalues k) : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (z * (Real.log (hA.eigenvalues k) : ℂ)))
        ((Real.log (hA.eigenvalues k) : ℂ)) 0 := by
      simpa using h1.cexp
    simpa using (h2.const_mul ((hA.eigenvectorUnitary : Matrix n n ℂ) i k)).mul_const
      (star ((hA.eigenvectorUnitary : Matrix n n ℂ) j k))
  · simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)

lemma c218_isLocalMin_deriv_zero_of_nonneg (g : ℝ → ℝ) (d : ℝ)
    (hg : HasDerivAt g d 0) (hg0 : g 0 = 0) (hnonneg : ∀ θ : ℝ, 0 ≤ g θ) :
    d = 0 := by
  have hmin : IsLocalMin g 0 :=
    Filter.Eventually.of_forall (fun θ => by rw [hg0]; exact hnonneg θ)
  exact hmin.hasDerivAt_eq_zero hg

lemma c218_holoMatPow_zero_of_fullRank {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : aqecIsFullRankPos A hA) :
    c218_holoMatPow A hA 0 = 1 := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hA.eigenvectorUnitary.prop.2
  unfold c218_holoMatPow
  have hD : Matrix.diagonal (fun i =>
      if 0 < hA.eigenvalues i then Complex.exp (0 * (Real.log (hA.eigenvalues i) : ℂ)) else 0) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    simp [hPos i]
  rw [hD, Matrix.mul_one, hU]

lemma c218_holoMatPow_one_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : A.PosSemidef) :
    c218_holoMatPow A hA 1 = A := by
  have hspec := hA.spectral_theorem
  unfold c218_holoMatPow
  have hD : Matrix.diagonal (fun i =>
      if 0 < hA.eigenvalues i then Complex.exp (1 * (Real.log (hA.eigenvalues i) : ℂ)) else 0) =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    congr 1
    funext i
    change (if 0 < hA.eigenvalues i then Complex.exp (1 * (Real.log (hA.eigenvalues i) : ℂ)) else 0) =
      ((hA.eigenvalues i : ℝ) : ℂ)
    by_cases h : 0 < hA.eigenvalues i
    · simp only [h, ↓reduceIte, one_mul, ← Complex.ofReal_exp, Real.exp_log h]
    · have h0 : hA.eigenvalues i = 0 := le_antisymm (not_lt.mp h) (hPos.eigenvalues_nonneg i)
      simp [h0]
  rw [hD]
  simpa [Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hspec.symm

lemma c218_holoMatPow_zero_mul_self_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : A.PosSemidef) :
    c218_holoMatPow A hA 0 * A = A := by
  conv_lhs => rhs; rw [← c218_holoMatPow_one_of_posSemidef A hA hPos]
  rw [c218_holoMatPow_mul, zero_add, c218_holoMatPow_one_of_posSemidef A hA hPos]

lemma c218_sum_normSq_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) :
    ∑ i : m, ∑ j : n, Complex.normSq (X i j) = (X.conjTranspose * X).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
    Complex.normSq_apply]
  ring

lemma c218_trace_one_sub_proj_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (P : Matrix m m ℂ) (hPh : P.conjTranspose = P) (hPidem : P * P = P) (X : Matrix m n ℂ) :
    0 ≤ (X.conjTranspose * (1 - P) * X).trace.re ∧
      (X.conjTranspose * P * X).trace.re ≤ (X.conjTranspose * X).trace.re := by
  let Q : Matrix m m ℂ := 1 - P
  have hQh : Q.conjTranspose = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hQidem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPidem]
    abel
  have hQX : X.conjTranspose * Q * X = (Q * X).conjTranspose * (Q * X) := by
    rw [Matrix.conjTranspose_mul, hQh]
    calc
      X.conjTranspose * Q * X = X.conjTranspose * (Q * Q) * X := by rw [hQidem]
      _ = X.conjTranspose * Q * (Q * X) := by simp only [Matrix.mul_assoc]
  have hnn : 0 ≤ (X.conjTranspose * Q * X).trace.re := by
    rw [hQX, ← c218_sum_normSq_eq_trace_conjTranspose_mul (Q * X)]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hsub : X.conjTranspose * (1 - P) * X = X.conjTranspose * X - X.conjTranspose * P * X := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  refine ⟨hnn, ?_⟩
  have hnn' : 0 ≤ (X.conjTranspose * X - X.conjTranspose * P * X).trace.re := by
    simpa [Q, hsub] using hnn
  rw [Matrix.trace_sub, Complex.sub_re] at hnn'
  linarith

lemma c218_holoMatPow_entry_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ∀ i j : n, ‖c218_holoMatPow A hA z i j‖ ≤ C := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  let dB : n → ℝ := fun k => Real.exp (max (a * Real.log (hA.eigenvalues k)) (b * Real.log (hA.eigenvalues k)))
  let C : ℝ := ∑ i : n, ∑ j : n, ∑ k : n, ‖U i k‖ * dB k * ‖U j k‖
  have hterm_nn : ∀ i j k : n, 0 ≤ ‖U i k‖ * dB k * ‖U j k‖ := fun i j k =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _)
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hterm_nn i j k)))
  refine ⟨C, hC_nn, ?_⟩
  intro z hza hzb i j
  rw [c218_holoMatPow_apply]
  have h1 : ‖∑ k : n, U i k *
      (if 0 < hA.eigenvalues k then Complex.exp (z * (Real.log (hA.eigenvalues k) : ℂ)) else 0) *
      star (U j k)‖ ≤
      ∑ k : n, ‖U i k‖ * dB k * ‖U j k‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))
    rw [norm_mul, norm_mul, norm_star]
    have hd : ‖if 0 < hA.eigenvalues k then Complex.exp (z * (Real.log (hA.eigenvalues k) : ℂ)) else 0‖ ≤ dB k := by
      split_ifs with hk
      · rw [Complex.norm_exp]
        have hre : (z * (Real.log (hA.eigenvalues k) : ℂ)).re = z.re * Real.log (hA.eigenvalues k) := by
          simp [Complex.mul_re]
        rw [hre]
        apply Real.exp_le_exp.mpr
        by_cases hl : 0 ≤ Real.log (hA.eigenvalues k)
        · exact le_trans (mul_le_mul_of_nonneg_right hzb hl) (le_max_right _ _)
        · exact le_trans (mul_le_mul_of_nonpos_right hza (le_of_not_ge hl)) (le_max_left _ _)
      · rw [norm_zero]
        exact Real.exp_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (norm_nonneg _)
  have h2 : ∑ k : n, ‖U i k‖ * dB k * ‖U j k‖ ≤
      ∑ j' : n, ∑ k : n, ‖U i k‖ * dB k * ‖U j' k‖ :=
    Finset.single_le_sum (fun j' _ => Finset.sum_nonneg (fun k _ => hterm_nn i j' k)) (Finset.mem_univ j)
  have h3 : ∑ j' : n, ∑ k : n, ‖U i k‖ * dB k * ‖U j' k‖ ≤ C :=
    Finset.single_le_sum
      (fun i' _ => Finset.sum_nonneg (fun j' _ => Finset.sum_nonneg (fun k _ => hterm_nn i' j' k)))
      (Finset.mem_univ i)
  exact le_trans h1 (le_trans h2 h3)

lemma c218_trace_mul_holoMatLog_eq_neg_modEnergy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ) :
    (c218_holoMatLog σ hσ * ρ).trace.re = -aqecModEnergy ρ σ hσ := by
  have htr : (c218_holoMatLog σ hσ * ρ).trace =
      ∑ j : n, ((Real.log (hσ.eigenvalues j) : ℝ) : ℂ) *
        ∑ k : n, ∑ l : n,
          star (hσ.eigenvectorBasis j k) * ρ k l * hσ.eigenvectorBasis j l := by
    calc
      (c218_holoMatLog σ hσ * ρ).trace
        = ∑ l : n, ∑ k : n, c218_holoMatLog σ hσ l k * ρ k l := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = ∑ l : n, ∑ k : n, ∑ j : n,
            ((hσ.eigenvectorUnitary : Matrix n n ℂ) l j *
              ((Real.log (hσ.eigenvalues j) : ℝ) : ℂ) *
              star ((hσ.eigenvectorUnitary : Matrix n n ℂ) k j)) * ρ k l := by
            refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
            rw [c218_holoMatLog_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp only [hσPos j, ↓reduceIte]
      _ = ∑ l : n, ∑ j : n, ∑ k : n,
            ((hσ.eigenvectorUnitary : Matrix n n ℂ) l j *
              ((Real.log (hσ.eigenvalues j) : ℝ) : ℂ) *
              star ((hσ.eigenvectorUnitary : Matrix n n ℂ) k j)) * ρ k l := by
            refine Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
      _ = ∑ j : n, ∑ l : n, ∑ k : n,
            ((hσ.eigenvectorUnitary : Matrix n n ℂ) l j *
              ((Real.log (hσ.eigenvalues j) : ℝ) : ℂ) *
              star ((hσ.eigenvectorUnitary : Matrix n n ℂ) k j)) * ρ k l := by
            rw [Finset.sum_comm]
      _ = ∑ j : n, ((Real.log (hσ.eigenvalues j) : ℝ) : ℂ) *
            ∑ k : n, ∑ l : n,
              star (hσ.eigenvectorBasis j k) * ρ k l * hσ.eigenvectorBasis j l := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [Matrix.IsHermitian.eigenvectorUnitary_apply,
              Matrix.IsHermitian.eigenvectorUnitary_apply]
            ring
  rw [htr, aqecModEnergy, neg_neg, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma c218_trace_mul_holoMatLog_self_eq_neg_vnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : A.PosSemidef) :
    (c218_holoMatLog A hA * A).trace.re = -aqecVnEntropy A hA := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U.conjTranspose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U * U.conjTranspose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hL : c218_holoMatLog A hA =
      U * Matrix.diagonal (fun i => if 0 < hA.eigenvalues i then (Real.log (hA.eigenvalues i) : ℂ) else 0) *
        U.conjTranspose := rfl
  have hR : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * U.conjTranspose := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hmul : c218_holoMatLog A hA * A =
      U * Matrix.diagonal (fun i =>
        (if 0 < hA.eigenvalues i then (Real.log (hA.eigenvalues i) : ℂ) else 0) *
          (hA.eigenvalues i : ℂ)) * U.conjTranspose := by
    calc
      c218_holoMatLog A hA * A
        = (U * Matrix.diagonal (fun i => if 0 < hA.eigenvalues i then (Real.log (hA.eigenvalues i) : ℂ) else 0) *
            U.conjTranspose) *
          (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * U.conjTranspose) :=
            congrArg₂ (· * ·) hL hR
      _ = U * (Matrix.diagonal (fun i => if 0 < hA.eigenvalues i then (Real.log (hA.eigenvalues i) : ℂ) else 0) *
            (U.conjTranspose * U) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * U.conjTranspose := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i =>
            (if 0 < hA.eigenvalues i then (Real.log (hA.eigenvalues i) : ℂ) else 0) *
              (hA.eigenvalues i : ℂ)) * U.conjTranspose := by
            rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            rfl
  rw [hmul, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  unfold aqecVnEntropy
  rw [neg_neg]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hnn : 0 ≤ hA.eigenvalues i := hPos.eigenvalues_nonneg i
  split_ifs with h
  · simp [Complex.mul_re, mul_comm]
  · have h0 : hA.eigenvalues i = 0 := le_antisymm (le_of_not_gt h) hnn
    simp [h0]

lemma c218_vnEntropy_pure_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hρ_idem : ρ * ρ = ρ) :
    aqecVnEntropy ρ hρ = 0 := by
  have hU1 : (hρ.eigenvectorUnitary : Matrix n n ℂ).conjTranspose *
      (hρ.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hρ.eigenvectorUnitary.prop.1
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hρ.eigenvalues)
  have hspec : ρ = U * D * U.conjTranspose := by
    simpa [U, D, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hρ.spectral_theorem
  have hDsq : D * D = D := by
    have h1 : U.conjTranspose * (ρ * ρ) * U = U.conjTranspose * ρ * U := by
      rw [hρ_idem]
    have hUρU : U.conjTranspose * ρ * U = D := by
      rw [hspec]
      calc
        U.conjTranspose * (U * D * U.conjTranspose) * U
          = (U.conjTranspose * U) * D * (U.conjTranspose * U) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    have hUρ2U : U.conjTranspose * (ρ * ρ) * U = D * D := by
      rw [hspec]
      calc
        U.conjTranspose * (U * D * U.conjTranspose * (U * D * U.conjTranspose)) * U
          = (U.conjTranspose * U) * D * (U.conjTranspose * U) * D * (U.conjTranspose * U) := by
              simp only [Matrix.mul_assoc]
        _ = D * D := by rw [hU1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    rw [hUρ2U, hUρU] at h1
    exact h1
  unfold aqecVnEntropy
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hdi := congr_fun (congr_fun hDsq i) i
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply] at hdi
  have hre : hρ.eigenvalues i * hρ.eigenvalues i = hρ.eigenvalues i := by
    have hdi' : ((hρ.eigenvalues i : ℝ) : ℂ) * ((hρ.eigenvalues i : ℝ) : ℂ) =
        ((hρ.eigenvalues i : ℝ) : ℂ) := hdi
    have h := congr_arg Complex.re hdi'
    simpa [Complex.mul_re] using h
  have h01 : hρ.eigenvalues i = 0 ∨ hρ.eigenvalues i = 1 := by
    have hf : hρ.eigenvalues i * (hρ.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hf with h0 | h1
    · left; exact h0
    · right; linarith
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

lemma c218_matrix_mul_differentiable {p q r : Type*} [Fintype q]
    (F : ℂ → Matrix p q ℂ) (G : ℂ → Matrix q r ℂ)
    (hF : ∀ i j, Differentiable ℂ (fun z => F z i j))
    (hG : ∀ j k, Differentiable ℂ (fun z => G z j k)) :
    ∀ i k, Differentiable ℂ (fun z => (F z * G z) i k) := by
  intro i k
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun j _ => (hF i j).mul (hG j k))

lemma c218_matrix_mul_entry_bound {p q r : Type*} [Fintype q]
    (A : Matrix p q ℂ) (B : Matrix q r ℂ) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁)
    (hA : ∀ i j, ‖A i j‖ ≤ C₁) (hB : ∀ j k, ‖B j k‖ ≤ C₂) :
    ∀ i k, ‖(A * B) i k‖ ≤ (Fintype.card q : ℝ) * (C₁ * C₂) := by
  intro i k
  rw [Matrix.mul_apply]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    ∑ j : q, ‖A i j * B j k‖
      ≤ ∑ _j : q, (C₁ * C₂) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hA i j) (hB j k) (norm_nonneg _) hC₁
    _ = (Fintype.card q : ℝ) * (C₁ * C₂) := by
          simp [Finset.sum_const, nsmul_eq_mul]

lemma c218_hasDerivAt_matrix_mul {p q r : Type*} [Fintype q]
    (F : ℝ → Matrix p q ℂ) (G : ℝ → Matrix q r ℂ)
    (F' : Matrix p q ℂ) (G' : Matrix q r ℂ)
    (hF : ∀ i j, HasDerivAt (fun θ => F θ i j) (F' i j) 0)
    (hG : ∀ j k, HasDerivAt (fun θ => G θ j k) (G' j k) 0) :
    ∀ i k, HasDerivAt (fun θ => (F θ * G θ) i k) ((F' * G 0 + F 0 * G') i k) 0 := by
  intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun j _ => (hF i j).mul (hG j k))

lemma c218_hasDerivAt_matrix_const_mul {p q r : Type*} [Fintype q]
    (C : Matrix p q ℂ) (G : ℝ → Matrix q r ℂ) (G' : Matrix q r ℂ)
    (hG : ∀ j k, HasDerivAt (fun θ => G θ j k) (G' j k) 0) :
    ∀ i k, HasDerivAt (fun θ => (C * G θ) i k) ((C * G') i k) 0 := by
  intro i k
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum (fun j _ => (hG j k).const_mul (C i j))

lemma c218_hasDerivAt_matrix_mul_const {p q r : Type*} [Fintype q]
    (F : ℝ → Matrix p q ℂ) (F' : Matrix p q ℂ) (C : Matrix q r ℂ)
    (hF : ∀ i j, HasDerivAt (fun θ => F θ i j) (F' i j) 0) :
    ∀ i k, HasDerivAt (fun θ => (F θ * C) i k) ((F' * C) i k) 0 := by
  intro i k
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum (fun j _ => (hF i j).mul_const (C j k))


lemma s7c_petzMatSqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (petzMatSqrt A hA).IsHermitian := by
  unfold Matrix.IsHermitian petzMatSqrt
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

lemma s7c_petzMatSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hPos : A.PosSemidef) :
    petzMatSqrt A hA * petzMatSqrt A hA = A := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ).conjTranspose *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ))
  have h1 : petzMatSqrt A hA * petzMatSqrt A hA = U * (D * D) * U.conjTranspose := by
    unfold petzMatSqrt
    calc (U * D * U.conjTranspose) * (U * D * U.conjTranspose)
        = U * (D * (U.conjTranspose * U) * D) * U.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * U.conjTranspose := by rw [hU, Matrix.mul_one, Matrix.mul_assoc]
  rw [h1]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    simp only [D, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ) * ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ) =
      ((hA.eigenvalues i : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPos.eigenvalues_nonneg i)]
  rw [hDD]
  simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem.symm

lemma s7c_star_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  apply Complex.ext
  · simp [Complex.normSq_apply, Complex.mul_re]
  · simp [Complex.mul_im]; ring

lemma s7c_dotProduct_conjTranspose_mulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (x : n → ℂ) :
    (∑ j : n, star ((A.conjTranspose *ᵥ x) j) * (A.conjTranspose *ᵥ x) j) =
      star x ⬝ᵥ ((A * A.conjTranspose) *ᵥ x) := by
  have hstar : star (A.conjTranspose *ᵥ x) = (star x) ᵥ* A := by
    ext i
    simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  calc (∑ j : n, star ((A.conjTranspose *ᵥ x) j) * (A.conjTranspose *ᵥ x) j)
      = star (A.conjTranspose *ᵥ x) ⬝ᵥ (A.conjTranspose *ᵥ x) := rfl
    _ = ((star x) ᵥ* A) ⬝ᵥ (A.conjTranspose *ᵥ x) := by rw [hstar]
    _ = star x ⬝ᵥ (A *ᵥ (A.conjTranspose *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = star x ⬝ᵥ ((A * A.conjTranspose) *ᵥ x) := by rw [Matrix.mulVec_mulVec]

lemma s7c_uhlmannMat_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) (hρ : aqecIsDensityMatrix ρ) (hτ : aqecIsDensityMatrix τ) :
    (petzMatSqrt ρ hρ.1 * τ * petzMatSqrt ρ hρ.1).PosSemidef := by
  have hS : (petzMatSqrt ρ hρ.1).conjTranspose = petzMatSqrt ρ hρ.1 :=
    s7c_petzMatSqrt_isHermitian ρ hρ.1
  have h := hτ.2.1.conjTranspose_mul_mul_same (petzMatSqrt ρ hρ.1)
  simpa [hS, Matrix.mul_assoc] using h

lemma s7c_uhlmannMat_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) (hρ : aqecIsDensityMatrix ρ) (hτ : aqecIsDensityMatrix τ) :
    (petzMatSqrt ρ hρ.1 * τ * petzMatSqrt ρ hρ.1).IsHermitian :=
  (s7c_uhlmannMat_posSemidef ρ τ hρ hτ).isHermitian

noncomputable def s7cUhlmannFid {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) (hρ : aqecIsDensityMatrix ρ) (hτ : aqecIsDensityMatrix τ) : ℝ :=
  ∑ i : n, Real.sqrt ((s7c_uhlmannMat_isHermitian ρ τ hρ hτ).eigenvalues i)

lemma s7c_uhlmannFid_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) (hρ : aqecIsDensityMatrix ρ) (hτ : aqecIsDensityMatrix τ) :
    0 ≤ s7cUhlmannFid ρ τ hρ hτ :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

/-- Elementary ε → 0 limit: if `a ≤ b + C * √ε` for all `ε > 0`, then `a ≤ b`. -/
lemma s7c_le_of_forall_pos_add_mul_sqrt {a b C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + C * Real.sqrt ε) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := a - b
  have hδ : 0 < δ := sub_pos.mpr hlt
  by_cases hC0 : C = 0
  · have h1 := h 1 zero_lt_one
    rw [hC0, zero_mul, add_zero] at h1
    linarith
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    set r : ℝ := δ / (2 * C)
    have hr : 0 < r := div_pos hδ (by linarith)
    have h1 := h (r ^ 2) (sq_pos_of_pos hr)
    rw [Real.sqrt_sq (le_of_lt hr)] at h1
    have hCr : C * r = δ / 2 := by
      dsimp only [r]; field_simp [ne_of_gt hCpos]
    linarith

/-- For `λ ≥ 0` and `ε > 0`, `√λ - λ / √(λ + ε) ≤ √ε`. -/
lemma s7c_sqrt_sub_div_sqrt_add_le {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) :
    Real.sqrt lam - lam / Real.sqrt (lam + ε) ≤ Real.sqrt ε := by
  have hpos : 0 < Real.sqrt (lam + ε) := Real.sqrt_pos.mpr (by linarith)
  have hle : Real.sqrt (lam + ε) ≤ Real.sqrt lam + Real.sqrt ε := by
    have hsq : (Real.sqrt (lam + ε)) ^ 2 ≤ (Real.sqrt lam + Real.sqrt ε) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      have : (Real.sqrt lam + Real.sqrt ε) ^ 2 =
          (Real.sqrt lam) ^ 2 + (Real.sqrt ε) ^ 2 + 2 * Real.sqrt lam * Real.sqrt ε := by ring
      rw [this, Real.sq_sqrt hlam, Real.sq_sqrt (le_of_lt hε)]
      nlinarith [Real.sqrt_nonneg lam, Real.sqrt_nonneg ε]
    exact le_of_sq_le_sq hsq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hmul : Real.sqrt lam * Real.sqrt (lam + ε) - lam ≤ Real.sqrt ε * Real.sqrt (lam + ε) := by
    have h1 : Real.sqrt lam ≤ Real.sqrt (lam + ε) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt lam * Real.sqrt (lam + ε) - lam =
        Real.sqrt lam * (Real.sqrt (lam + ε) - Real.sqrt lam) := by
      rw [mul_sub, Real.mul_self_sqrt hlam]
    rw [h2]
    calc Real.sqrt lam * (Real.sqrt (lam + ε) - Real.sqrt lam)
        ≤ Real.sqrt (lam + ε) * Real.sqrt ε :=
          mul_le_mul h1 (by linarith) (sub_nonneg.mpr h1) (le_of_lt hpos)
      _ = Real.sqrt ε * Real.sqrt (lam + ε) := mul_comm _ _
  rw [sub_le_iff_le_add]
  have hdiv : (Real.sqrt lam * Real.sqrt (lam + ε) - lam) / Real.sqrt (lam + ε) ≤ Real.sqrt ε := by
    rw [div_le_iff₀ hpos]; exact hmul
  have hrew : (Real.sqrt lam * Real.sqrt (lam + ε) - lam) / Real.sqrt (lam + ε) =
      Real.sqrt lam - lam / Real.sqrt (lam + ε) := by
    rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
  linarith

/-- Complex Cauchy–Schwarz for finite sums. -/
lemma s7c_complex_cauchy_schwarz {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Complex.normSq (∑ i : ι, star (u i) * v i) ≤
      (∑ i : ι, Complex.normSq (u i)) * (∑ i : ι, Complex.normSq (v i)) := by
  by_cases hu : ∑ i : ι, Complex.normSq (u i) = 0
  · have hzero : ∀ i : ι, u i = 0 := by
      intro i
      have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (u j)) (Finset.mem_univ i)
      have h0 : Complex.normSq (u i) = 0 := le_antisymm (hu ▸ hle) (Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp h0
    simp [hzero]
  · have hu_pos : 0 < ∑ i : ι, Complex.normSq (u i) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (u i))) (Ne.symm hu)
    set S : ℂ := ∑ i : ι, star (u i) * v i
    set A : ℝ := ∑ i : ι, Complex.normSq (u i)
    set c : ℂ := S / (A : ℂ)
    have hnn : 0 ≤ ∑ i : ι, Complex.normSq (v i - c * u i) :=
      Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
    have hexp : ∑ i : ι, Complex.normSq (v i - c * u i) =
        (∑ i : ι, Complex.normSq (v i)) - Complex.normSq S / A := by
      have hterm : ∀ i : ι, Complex.normSq (v i - c * u i) =
          Complex.normSq (v i) + Complex.normSq c * Complex.normSq (u i) -
            2 * (star c * (star (u i) * v i)).re := by
        intro i
        have h1 : Complex.normSq (v i - c * u i) =
            Complex.normSq (v i) + Complex.normSq (c * u i) -
              2 * (star (c * u i) * v i).re := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rw [h1, map_mul, star_mul', mul_assoc]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Complex.re_sum, ← Finset.mul_sum]
      change (∑ i : ι, Complex.normSq (v i)) + Complex.normSq c * A - 2 * (star c * S).re =
        (∑ i : ι, Complex.normSq (v i)) - Complex.normSq S / A
      have hc_norm : Complex.normSq c = Complex.normSq S / A ^ 2 := by
        dsimp only [c]
        rw [map_div₀, Complex.normSq_ofReal, sq]
      have hsc : (star c * S).re = Complex.normSq S / A := by
        dsimp only [c]
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
          div_mul_eq_mul_div, s7c_star_mul_self, Complex.div_ofReal_re, Complex.ofReal_re]
      rw [hc_norm, hsc]
      field_simp [ne_of_gt hu_pos]
      ring
    rw [hexp, sub_nonneg, div_le_iff₀ hu_pos] at hnn
    linarith

/-- Measurement data-processing for Uhlmann fidelity:
    For any unitary `U`, `F(ρ, τ) ≤ ∑_k √((Uᴴ ρ U)_{kk}.re * (Uᴴ τ U)_{kk}.re)`. -/
lemma s7c_uhlmann_le_classical_bhattacharyya {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ U : Matrix n n ℂ)
    (hρ : aqecIsDensityMatrix ρ) (hτ : aqecIsDensityMatrix τ)
    (hU1 : U.conjTranspose * U = 1) (hU2 : U * U.conjTranspose = 1) :
    s7cUhlmannFid ρ τ hρ hτ ≤
      ∑ k : n, Real.sqrt ((U.conjTranspose * ρ * U) k k).re *
        Real.sqrt ((U.conjTranspose * τ * U) k k).re := by
  set hM := s7c_uhlmannMat_isHermitian ρ τ hρ hτ
  set hMpsd := s7c_uhlmannMat_posSemidef ρ τ hρ hτ
  set M : Matrix n n ℂ := petzMatSqrt ρ hρ.1 * τ * petzMatSqrt ρ hρ.1
  set sρ : Matrix n n ℂ := petzMatSqrt ρ hρ.1
  set sτ : Matrix n n ℂ := petzMatSqrt τ hτ.1
  have hsρ_h : sρ.conjTranspose = sρ := s7c_petzMatSqrt_isHermitian ρ hρ.1
  have hsτ_h : sτ.conjTranspose = sτ := s7c_petzMatSqrt_isHermitian τ hτ.1
  have hsρ_sq : sρ * sρ = ρ := s7c_petzMatSqrt_sq ρ hρ.1 hρ.2.1
  have hsτ_sq : sτ * sτ = τ := s7c_petzMatSqrt_sq τ hτ.1 hτ.2.1
  set W : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  have hW1 : W.conjTranspose * W = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hW2 : W * W.conjTranspose = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hMspec : M = W * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * W.conjTranspose := by
    simpa [M, W, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  -- Use ε → 0 limit
  refine s7c_le_of_forall_pos_add_mul_sqrt (Nat.cast_nonneg (Fintype.card n)) (fun ε hε => ?_)
  -- Define M_ε^{-1/2} = W * diag((λ_i + ε)^{-1/2}) * Wᴴ
  let Dinv : Matrix n n ℂ := Matrix.diagonal (fun i =>
    (((Real.sqrt (hM.eigenvalues i + ε))⁻¹ : ℝ) : ℂ))
  let Minv : Matrix n n ℂ := W * Dinv * W.conjTranspose
  have hMinv_h : Minv.conjTranspose = Minv := by
    dsimp only [Minv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc]
    congr 2
    ext i j
    simp only [Dinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij; simp [hij, hji]
  -- Step 1: Tr(Minv * M).re = ∑ i, λ_i / √(λ_i + ε)
  have hTr_Minv_M : (Minv * M).trace.re =
      ∑ i : n, hM.eigenvalues i / Real.sqrt (hM.eigenvalues i + ε) := by
    have hmul : Minv * M = W * (Dinv * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) * W.conjTranspose := by
      conv_lhs => rw [hMspec]
      dsimp only [Minv]
      calc (W * Dinv * W.conjTranspose) * (W * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * W.conjTranspose)
          = W * (Dinv * (W.conjTranspose * W) * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) * W.conjTranspose := by
              simp only [Matrix.mul_assoc]
        _ = W * (Dinv * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) * W.conjTranspose := by
              rw [hW1, Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hW1, Matrix.one_mul]
    simp only [Dinv, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
      Function.comp_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change ((((Real.sqrt (hM.eigenvalues i + ε))⁻¹ : ℝ) : ℂ) * ((hM.eigenvalues i : ℝ) : ℂ)).re =
      hM.eigenvalues i / Real.sqrt (hM.eigenvalues i + ε)
    rw [← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  -- Step 2: ∑ √λ_i ≤ Tr(Minv * M).re + card n * √ε
  have hF_le_Tr : s7cUhlmannFid ρ τ hρ hτ ≤ (Minv * M).trace.re + (Fintype.card n : ℝ) * Real.sqrt ε := by
    rw [hTr_Minv_M]
    unfold s7cUhlmannFid
    have hsum : ∑ i : n, (Real.sqrt (hM.eigenvalues i) - hM.eigenvalues i / Real.sqrt (hM.eigenvalues i + ε)) ≤
        ∑ _i : n, Real.sqrt ε :=
      Finset.sum_le_sum (fun i _ => s7c_sqrt_sub_div_sqrt_add_le (hMpsd.eigenvalues_nonneg i) hε)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    linarith
  -- Step 3: Show Tr(Minv * M).re ≤ ∑ k, √p_k * √q_k
  -- Let V := Minv * sρ * sτ. Then Minv * M = V * sτ * sρ.
  -- Rewrite Tr(V * sτ * sρ) = Tr((Uᴴ * sρ * V) * (sτ * U)) = ∑ k, ∑ j, (Uᴴ * sρ * V)_{kj} * (sτ * U)_{jk}
  let V : Matrix n n ℂ := Minv * sρ * sτ
  have hTr_eq : (Minv * M).trace = ((U.conjTranspose * sρ * V) * (sτ * U)).trace := by
    have h1 : Minv * M = V * sτ * sρ := by
      dsimp only [V, M, sρ]
      rw [← hsτ_sq]
      simp only [Matrix.mul_assoc]
    rw [h1]
    calc (V * sτ * sρ).trace
        = (sρ * (V * sτ)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((sρ * V) * sτ).trace := by simp only [Matrix.mul_assoc]
      _ = (((sρ * V) * sτ) * (U * U.conjTranspose)).trace := by rw [hU2, Matrix.mul_one]
      _ = (U.conjTranspose * ((sρ * V) * sτ * U)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((U.conjTranspose * sρ * V) * (sτ * U)).trace := by simp only [Matrix.mul_assoc]
  -- Check V * Vᴴ = Minv * M * Minv ≤ 1 in quadratic form:
  -- For any x : n → ℂ, ∑ j, normSq ((Vᴴ * x) j) = (xᴴ * V * Vᴴ * x).re ≤ ∑ j, normSq (x j)
  have hVV_quad : ∀ x : n → ℂ,
      ∑ j : n, Complex.normSq ((V.conjTranspose *ᵥ x) j) ≤ ∑ j : n, Complex.normSq (x j) := by
    intro x
    have hVV : V * V.conjTranspose =
        W * Matrix.diagonal (fun i =>
          ((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ)) * W.conjTranspose := by
      have hV_mul : V * V.conjTranspose = Minv * M * Minv := by
        dsimp only [V, M]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hsτ_h, hsρ_h, hMinv_h, ← hsτ_sq]
        dsimp only [sρ]
        simp only [Matrix.mul_assoc]
      rw [hV_mul]
      conv_lhs => rw [hMspec]
      dsimp only [Minv]
      calc (W * Dinv * W.conjTranspose) *
            (W * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * W.conjTranspose) *
            (W * Dinv * W.conjTranspose)
          = W * (Dinv * (W.conjTranspose * W) * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
              (W.conjTranspose * W) * Dinv) * W.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = W * (Dinv * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Dinv) * W.conjTranspose := by
              rw [hW1, Matrix.mul_one, Matrix.mul_one]
        _ = W * Matrix.diagonal (fun i =>
              ((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ)) * W.conjTranspose := by
              simp only [Dinv, Matrix.diagonal_mul_diagonal, Function.comp_apply]
              congr 2; congr 1; funext i
              have hnn : 0 ≤ hM.eigenvalues i + ε := by linarith [hMpsd.eigenvalues_nonneg i]
              change (((Real.sqrt (hM.eigenvalues i + ε))⁻¹ : ℝ) : ℂ) * ((hM.eigenvalues i : ℝ) : ℂ) *
                (((Real.sqrt (hM.eigenvalues i + ε))⁻¹ : ℝ) : ℂ) =
                ((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ)
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
              congr 1
              rw [mul_comm _ (hM.eigenvalues i), mul_assoc, ← mul_inv, Real.mul_self_sqrt hnn,
                div_eq_mul_inv]
    -- Compute LHS as ∑ i, (λ_i / (λ_i + ε)) * normSq ((Wᴴ *ᵥ x) i)
    set y : n → ℂ := W.conjTranspose *ᵥ x
    have hlhs : ∑ j : n, Complex.normSq ((V.conjTranspose *ᵥ x) j) =
        ∑ i : n, (hM.eigenvalues i / (hM.eigenvalues i + ε)) * Complex.normSq (y i) := by
      have h1 : (∑ j : n, star ((V.conjTranspose *ᵥ x) j) * (V.conjTranspose *ᵥ x) j) =
          star x ⬝ᵥ ((V * V.conjTranspose) *ᵥ x) := s7c_dotProduct_conjTranspose_mulVec V x
      have h2 : star x ⬝ᵥ ((V * V.conjTranspose) *ᵥ x) =
          ∑ i : n, ((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ) * (star (y i) * y i) := by
        rw [hVV]
        have h3 : (W * Matrix.diagonal (fun i =>
              ((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ)) * W.conjTranspose) *ᵥ x =
            W *ᵥ (Matrix.diagonal (fun i =>
              ((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ)) *ᵥ y) := by
          simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h3]
        have h4 : star x ⬝ᵥ (W *ᵥ (Matrix.diagonal (fun i =>
              ((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ)) *ᵥ y)) =
            star y ⬝ᵥ (Matrix.diagonal (fun i =>
              ((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ)) *ᵥ y) := by
          have hstar_y : star y = (star x) ᵥ* W := by
            ext i
            simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
              Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
          rw [hstar_y, Matrix.dotProduct_mulVec]
        rw [h4]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hre := congr_arg Complex.re (h1.trans h2)
      simp only [Complex.re_sum] at hre
      have hL : ∀ j : n, (star ((V.conjTranspose *ᵥ x) j) * (V.conjTranspose *ᵥ x) j).re =
          Complex.normSq ((V.conjTranspose *ᵥ x) j) := fun j => by
        rw [s7c_star_mul_self, Complex.ofReal_re]
      have hR : ∀ i : n, (((hM.eigenvalues i / (hM.eigenvalues i + ε) : ℝ) : ℂ) *
            (star (y i) * y i)).re =
          (hM.eigenvalues i / (hM.eigenvalues i + ε)) * Complex.normSq (y i) := fun i => by
        rw [s7c_star_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp_rw [hL, hR] at hre
      exact hre
    have hrhs : ∑ i : n, Complex.normSq (y i) = ∑ j : n, Complex.normSq (x j) := by
      have h1 : (∑ i : n, star (y i) * y i) = star x ⬝ᵥ ((W * W.conjTranspose) *ᵥ x) :=
        s7c_dotProduct_conjTranspose_mulVec W x
      rw [hW2, Matrix.one_mulVec] at h1
      have hre := congr_arg Complex.re h1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
      have hL : ∀ i : n, (star (y i) * y i).re = Complex.normSq (y i) := fun i => by
        rw [s7c_star_mul_self, Complex.ofReal_re]
      have hR : ∀ j : n, (star (x j) * x j).re = Complex.normSq (x j) := fun j => by
        rw [s7c_star_mul_self, Complex.ofReal_re]
      simp_rw [hL, hR] at hre
      exact hre
    rw [hlhs, ← hrhs]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hle1 : hM.eigenvalues i / (hM.eigenvalues i + ε) ≤ 1 := by
      rw [div_le_one (by linarith [hMpsd.eigenvalues_nonneg i])]
      linarith
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hle1
  -- Step 4: Bound Tr((Uᴴ sρ V) * (sτ U)).re by ∑ k, √p_k * √q_k via Cauchy-Schwarz
  have hTr_le : (Minv * M).trace.re ≤
      ∑ k : n, Real.sqrt ((U.conjTranspose * ρ * U) k k).re *
        Real.sqrt ((U.conjTranspose * τ * U) k k).re := by
    rw [hTr_eq]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [Matrix.mul_apply]
    let u : n → ℂ := fun j => star ((U.conjTranspose * sρ * V) k j)
    let v : n → ℂ := fun j => (sτ * U) j k
    have hsum_eq : ∑ j : n, (U.conjTranspose * sρ * V) k j * (sτ * U) j k =
        ∑ j : n, star (u j) * v j := by
      refine Finset.sum_congr rfl (fun j _ => by simp [u, v])
    rw [hsum_eq]
    have hcs := s7c_complex_cauchy_schwarz u v
    -- Show ∑ normSq (v j) = (Uᴴ * τ * U k k).re
    have hv_sum : ∑ j : n, Complex.normSq (v j) = ((U.conjTranspose * τ * U) k k).re := by
      have h1 : ((U.conjTranspose * τ * U) k k) = ∑ j : n, star (v j) * v j := by
        have hτ_eq : U.conjTranspose * τ * U = (sτ * U).conjTranspose * (sτ * U) := by
          rw [Matrix.conjTranspose_mul, hsτ_h, ← hsτ_sq]
          simp only [Matrix.mul_assoc]
        rw [hτ_eq, Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun j _ => by simp [v, Matrix.conjTranspose_apply])
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [s7c_star_mul_self, Complex.ofReal_re]
    -- Show ∑ normSq (u j) ≤ (Uᴴ * ρ * U k k).re using hVV_quad applied to x := (sρ * U) · k
    have hu_sum : ∑ j : n, Complex.normSq (u j) ≤ ((U.conjTranspose * ρ * U) k k).re := by
      let x : n → ℂ := fun i => (sρ * U) i k
      have hu_eq : ∀ j : n, u j = (V.conjTranspose *ᵥ x) j := by
        intro j
        dsimp only [u, x]
        rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        simp only [star_sum, star_mul', Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hrow : star ((U.conjTranspose * sρ) k l) = (sρ * U) l k := by
          have : (U.conjTranspose * sρ).conjTranspose = sρ * U := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hsρ_h]
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun this l) k
        rw [hrow, mul_comm]
      have hx_sum : ∑ i : n, Complex.normSq (x i) = ((U.conjTranspose * ρ * U) k k).re := by
        have h1 : ((U.conjTranspose * ρ * U) k k) = ∑ i : n, star (x i) * x i := by
          have hρ_eq : U.conjTranspose * ρ * U = (sρ * U).conjTranspose * (sρ * U) := by
            rw [Matrix.conjTranspose_mul, hsρ_h, ← hsρ_sq]
            simp only [Matrix.mul_assoc]
          rw [hρ_eq, Matrix.mul_apply]
          refine Finset.sum_congr rfl (fun i _ => by simp [x, Matrix.conjTranspose_apply])
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [s7c_star_mul_self, Complex.ofReal_re]
      calc ∑ j : n, Complex.normSq (u j)
          = ∑ j : n, Complex.normSq ((V.conjTranspose *ᵥ x) j) := by simp_rw [hu_eq]
        _ ≤ ∑ i : n, Complex.normSq (x i) := hVV_quad x
        _ = ((U.conjTranspose * ρ * U) k k).re := hx_sum
    have hre_sq : ((∑ j : n, star (u j) * v j).re) ^ 2 ≤
        Complex.normSq (∑ j : n, star (u j) * v j) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (∑ j : n, star (u j) * v j).im]
    have hprod : ((∑ j : n, star (u j) * v j).re) ^ 2 ≤
        (Real.sqrt ((U.conjTranspose * ρ * U) k k).re *
          Real.sqrt ((U.conjTranspose * τ * U) k k).re) ^ 2 := by
      have hp_nn : 0 ≤ ((U.conjTranspose * ρ * U) k k).re :=
        le_trans (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) hu_sum
      have hq_nn : 0 ≤ ((U.conjTranspose * τ * U) k k).re := by
        rw [← hv_sum]; exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
      rw [mul_pow, Real.sq_sqrt hp_nn, Real.sq_sqrt hq_nn]
      calc ((∑ j : n, star (u j) * v j).re) ^ 2
          ≤ Complex.normSq (∑ j : n, star (u j) * v j) := hre_sq
        _ ≤ (∑ j : n, Complex.normSq (u j)) * (∑ j : n, Complex.normSq (v j)) := hcs
        _ ≤ ((U.conjTranspose * ρ * U) k k).re * ((U.conjTranspose * τ * U) k k).re := by
            rw [hv_sum]; exact mul_le_mul_of_nonneg_right hu_sum hq_nn
    exact le_of_sq_le_sq hprod (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith

lemma s7c_uhlmannFid_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) (hρ : aqecIsDensityMatrix ρ) (hτ : aqecIsDensityMatrix τ) :
    s7cUhlmannFid ρ τ hρ hτ ≤ 1 := by
  have h1 := s7c_uhlmann_le_classical_bhattacharyya ρ τ 1 hρ hτ (by simp) (by simp)
  have hρ_diag_nn : ∀ k : n, 0 ≤ (ρ k k).re := by
    intro k
    have := hρ.2.1.diag_nonneg (i := k)
    exact (RCLike.nonneg_iff.mp this).1
  have hτ_diag_nn : ∀ k : n, 0 ≤ (τ k k).re := by
    intro k
    have := hτ.2.1.diag_nonneg (i := k)
    exact (RCLike.nonneg_iff.mp this).1
  have hρ_sum : ∑ k : n, (ρ k k).re = 1 := by
    have := congr_arg Complex.re hρ.2.2
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  have hτ_sum : ∑ k : n, (τ k k).re = 1 := by
    have := congr_arg Complex.re hτ.2.2
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  have hcs : (∑ k : n, Real.sqrt (ρ k k).re * Real.sqrt (τ k k).re) ^ 2 ≤
      (∑ k : n, (Real.sqrt (ρ k k).re) ^ 2) * (∑ k : n, (Real.sqrt (τ k k).re) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsq1 : ∑ k : n, (Real.sqrt (ρ k k).re) ^ 2 = 1 := by
    calc ∑ k : n, (Real.sqrt (ρ k k).re) ^ 2 = ∑ k : n, (ρ k k).re :=
          Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hρ_diag_nn k))
      _ = 1 := hρ_sum
  have hsq2 : ∑ k : n, (Real.sqrt (τ k k).re) ^ 2 = 1 := by
    calc ∑ k : n, (Real.sqrt (τ k k).re) ^ 2 = ∑ k : n, (τ k k).re :=
          Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hτ_diag_nn k))
      _ = 1 := hτ_sum
  rw [hsq1, hsq2, mul_one] at hcs
  have hle1 : ∑ k : n, Real.sqrt (ρ k k).re * Real.sqrt (τ k k).re ≤ 1 := by nlinarith
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h1
  exact le_trans h1 hle1

/-- Mixed-state Fuchs–van de Graaf + Frobenius bound:
    `(1 / 2) * ‖τ - ρ‖_F² ≤ 1 - F(ρ, τ)²`. -/
lemma s7c_frob_le_one_sub_uhlmann_sq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) (hρ : aqecIsDensityMatrix ρ) (hτ : aqecIsDensityMatrix τ) :
    (1 / 2 : ℝ) * aqecFrobDistSq τ ρ ≤ 1 - (s7cUhlmannFid ρ τ hρ hτ) ^ 2 := by
  have hΔ : (τ - ρ).IsHermitian := hτ.1.sub hρ.1
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : U.conjTranspose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
  have hU2 : U * U.conjTranspose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hΔ.eigenvectorUnitary
  set d : n → ℝ := hΔ.eigenvalues
  set p : n → ℝ := fun k => ((U.conjTranspose * ρ * U) k k).re
  set q : n → ℝ := fun k => ((U.conjTranspose * τ * U) k k).re
  have hΔspec : τ - ρ = U * Matrix.diagonal (RCLike.ofReal ∘ d) * U.conjTranspose := by
    simpa [U, d, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hΔ.spectral_theorem
  -- d k = q k - p k
  have hd_eq : ∀ k : n, d k = q k - p k := by
    intro k
    have hconj : U.conjTranspose * (τ - ρ) * U = Matrix.diagonal (RCLike.ofReal ∘ d) := by
      rw [hΔspec]
      calc U.conjTranspose * (U * Matrix.diagonal (RCLike.ofReal ∘ d) * U.conjTranspose) * U
          = (U.conjTranspose * U) * Matrix.diagonal (RCLike.ofReal ∘ d) * (U.conjTranspose * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ d) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    have hsub : U.conjTranspose * (τ - ρ) * U = U.conjTranspose * τ * U - U.conjTranspose * ρ * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hk := congr_arg Complex.re (congr_fun (congr_fun (hsub.symm.trans hconj) k) k)
    simpa [p, q, Matrix.sub_apply, Complex.sub_re, Matrix.diagonal_apply_eq] using hk.symm
  -- p k ≥ 0, q k ≥ 0, ∑ p k = 1, ∑ q k = 1
  have hp_nn : ∀ k : n, 0 ≤ p k := by
    intro k
    have hpsd : (U.conjTranspose * ρ * U).PosSemidef := hρ.2.1.conjTranspose_mul_mul_same U
    exact (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := k))).1
  have hq_nn : ∀ k : n, 0 ≤ q k := by
    intro k
    have hpsd : (U.conjTranspose * τ * U).PosSemidef := hτ.2.1.conjTranspose_mul_mul_same U
    exact (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := k))).1
  have hp_sum : ∑ k : n, p k = 1 := by
    have htr : (U.conjTranspose * ρ * U).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, hρ.2.2]
    have := congr_arg Complex.re htr
    simpa [p, Matrix.trace, Matrix.diag, Complex.re_sum] using this
  have hq_sum : ∑ k : n, q k = 1 := by
    have htr : (U.conjTranspose * τ * U).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, hτ.2.2]
    have := congr_arg Complex.re htr
    simpa [q, Matrix.trace, Matrix.diag, Complex.re_sum] using this
  -- 1. aqecFrobDistSq τ ρ = ∑ k, (d k)^2
  have hfrob_eq : aqecFrobDistSq τ ρ = ∑ k : n, (d k) ^ 2 := by
    have h1 : aqecFrobDistSq τ ρ = ((τ - ρ).conjTranspose * (τ - ρ)).trace.re := by
      unfold aqecFrobDistSq
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Matrix.sub_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
        Complex.normSq_apply]
      ring
    rw [h1, hΔ.eq, hΔspec]
    have h2 : (U * Matrix.diagonal (RCLike.ofReal ∘ d) * U.conjTranspose) *
        (U * Matrix.diagonal (RCLike.ofReal ∘ d) * U.conjTranspose) =
        U * (Matrix.diagonal (RCLike.ofReal ∘ d) * Matrix.diagonal (RCLike.ofReal ∘ d)) * U.conjTranspose := by
      calc (U * Matrix.diagonal (RCLike.ofReal ∘ d) * U.conjTranspose) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ d) * U.conjTranspose)
          = U * (Matrix.diagonal (RCLike.ofReal ∘ d) * (U.conjTranspose * U) *
              Matrix.diagonal (RCLike.ofReal ∘ d)) * U.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (RCLike.ofReal ∘ d) * Matrix.diagonal (RCLike.ofReal ∘ d)) * U.conjTranspose := by
              rw [hU1, Matrix.mul_one, Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    change (((d k : ℝ) : ℂ) * ((d k : ℝ) : ℂ)).re = (d k) ^ 2
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  -- 2. (1/2) ∑ d_k^2 ≤ ((1/2) ∑ |d_k|)^2 (since ∑ d_k = 0)
  have hd_sum : ∑ k : n, d k = 0 := by
    simp_rw [hd_eq, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self]
  have hfrob_le_tv : (1 / 2 : ℝ) * ∑ k : n, (d k) ^ 2 ≤ ((1 / 2 : ℝ) * ∑ k : n, |d k|) ^ 2 := by
    let pos_part : n → ℝ := fun k => max (d k) 0
    let neg_part : n → ℝ := fun k => max (-d k) 0
    have hsplit : ∀ k : n, d k = pos_part k - neg_part k ∧ |d k| = pos_part k + neg_part k ∧
        (d k) ^ 2 = (pos_part k) ^ 2 + (neg_part k) ^ 2 := by
      intro k
      dsimp only [pos_part, neg_part]
      by_cases h : 0 ≤ d k
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; refine ⟨by ring, by ring, by ring⟩
      · push Not at h
        rw [max_eq_right (le_of_lt h), max_eq_left (by linarith), abs_of_neg h]
        refine ⟨by ring, by ring, by ring⟩
    have hP_eq_N : ∑ k : n, pos_part k = ∑ k : n, neg_part k := by
      have : ∑ k : n, (pos_part k - neg_part k) = 0 := by
        simpa [fun k => (hsplit k).1.symm] using hd_sum
      rw [Finset.sum_sub_distrib] at this
      linarith
    have hS_eq : (1 / 2 : ℝ) * ∑ k : n, |d k| = ∑ k : n, pos_part k := by
      have : ∑ k : n, |d k| = ∑ k : n, pos_part k + ∑ k : n, neg_part k := by
        simp_rw [fun k => (hsplit k).2.1, Finset.sum_add_distrib]
      linarith
    have hsum_sq_le : ∀ f : n → ℝ, (∀ k, 0 ≤ f k) → ∑ k : n, (f k) ^ 2 ≤ (∑ k : n, f k) ^ 2 := by
      intro f hf
      have h1 : ∀ k : n, f k ≤ ∑ j : n, f j := fun k =>
        Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ k)
      calc ∑ k : n, (f k) ^ 2 = ∑ k : n, f k * f k := Finset.sum_congr rfl (fun k _ => sq _)
        _ ≤ ∑ k : n, f k * (∑ j : n, f j) :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h1 k) (hf k))
        _ = (∑ k : n, f k) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hP_sq := hsum_sq_le pos_part (fun k => le_max_right _ _)
    have hN_sq := hsum_sq_le neg_part (fun k => le_max_right _ _)
    have hd_sq : ∑ k : n, (d k) ^ 2 = ∑ k : n, (pos_part k) ^ 2 + ∑ k : n, (neg_part k) ^ 2 := by
      simp_rw [fun k => (hsplit k).2.2, Finset.sum_add_distrib]
    rw [hS_eq, hd_sq]
    rw [← hP_eq_N] at hN_sq
    linarith
  -- 3. Classical Fuchs–van de Graaf: ((1/2) ∑ |q_k - p_k|)^2 ≤ 1 - (∑ √p_k √q_k)^2
  have hcl_fvdg : ((1 / 2 : ℝ) * ∑ k : n, |d k|) ^ 2 ≤
      1 - (∑ k : n, Real.sqrt (p k) * Real.sqrt (q k)) ^ 2 := by
    have hcs : (∑ k : n, |d k|) ^ 2 ≤
        (∑ k : n, (Real.sqrt (q k) - Real.sqrt (p k)) ^ 2) *
        (∑ k : n, (Real.sqrt (q k) + Real.sqrt (p k)) ^ 2) := by
      have habs : ∀ k : n, |d k| = |Real.sqrt (q k) - Real.sqrt (p k)| * (Real.sqrt (q k) + Real.sqrt (p k)) := by
        intro k
        rw [hd_eq k]
        have hdiff : q k - p k = (Real.sqrt (q k) - Real.sqrt (p k)) * (Real.sqrt (q k) + Real.sqrt (p k)) := by
          have : (Real.sqrt (q k) - Real.sqrt (p k)) * (Real.sqrt (q k) + Real.sqrt (p k)) =
              (Real.sqrt (q k)) ^ 2 - (Real.sqrt (p k)) ^ 2 := by ring
          rw [this, Real.sq_sqrt (hq_nn k), Real.sq_sqrt (hp_nn k)]
        rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      simp_rw [habs]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => |Real.sqrt (q k) - Real.sqrt (p k)|)
        (fun k => Real.sqrt (q k) + Real.sqrt (p k))
      simpa [sq_abs] using h
    have hminus : ∑ k : n, (Real.sqrt (q k) - Real.sqrt (p k)) ^ 2 =
        2 - 2 * ∑ k : n, Real.sqrt (p k) * Real.sqrt (q k) := by
      have : ∀ k : n, (Real.sqrt (q k) - Real.sqrt (p k)) ^ 2 =
          q k + p k - 2 * (Real.sqrt (p k) * Real.sqrt (q k)) := by
        intro k
        have : (Real.sqrt (q k) - Real.sqrt (p k)) ^ 2 =
            (Real.sqrt (q k)) ^ 2 + (Real.sqrt (p k)) ^ 2 - 2 * (Real.sqrt (p k) * Real.sqrt (q k)) := by ring
        rw [this, Real.sq_sqrt (hq_nn k), Real.sq_sqrt (hp_nn k)]
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, hp_sum]
      ring
    have hplus : ∑ k : n, (Real.sqrt (q k) + Real.sqrt (p k)) ^ 2 =
        2 + 2 * ∑ k : n, Real.sqrt (p k) * Real.sqrt (q k) := by
      have : ∀ k : n, (Real.sqrt (q k) + Real.sqrt (p k)) ^ 2 =
          q k + p k + 2 * (Real.sqrt (p k) * Real.sqrt (q k)) := by
        intro k
        have : (Real.sqrt (q k) + Real.sqrt (p k)) ^ 2 =
            (Real.sqrt (q k)) ^ 2 + (Real.sqrt (p k)) ^ 2 + 2 * (Real.sqrt (p k) * Real.sqrt (q k)) := by ring
        rw [this, Real.sq_sqrt (hq_nn k), Real.sq_sqrt (hp_nn k)]
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, hp_sum]
      ring
    rw [hminus, hplus] at hcs
    nlinarith
  -- 4. Combine with s7c_uhlmann_le_classical_bhattacharyya
  have hF_le := s7c_uhlmann_le_classical_bhattacharyya ρ τ U hρ hτ hU1 hU2
  have hF_nn := s7c_uhlmannFid_nonneg ρ τ hρ hτ
  have hF_sq : (s7cUhlmannFid ρ τ hρ hτ) ^ 2 ≤ (∑ k : n, Real.sqrt (p k) * Real.sqrt (q k)) ^ 2 :=
    pow_le_pow_left₀ hF_nn hF_le 2
  rw [hfrob_eq]
  linarith



-- =============================================================================
-- Part 2: Scalar Hadamard Three-Lines Proof of General Full-Rank Mixed-State
--         JRSWW–Pinsker Theorem (Zero Bochner Integrals, Zero SVD!)
-- =============================================================================

/-- Block Cauchy–Schwarz for `∑ a, Tr(A a * B a)`:
    `‖∑ a, (A a * B a).trace‖² ≤ (∑ a, ((A a) * (A a)ᴴ).trace.re) * (∑ a, ((B a)ᴴ * (B a)).trace.re)`. -/
lemma s7c_block_trace_cauchy_schwarz {n m ι : Type*} [Fintype n] [Fintype m] [Fintype ι]
    (A : ι → Matrix n m ℂ) (B : ι → Matrix m n ℂ) :
    Complex.normSq (∑ a : ι, (A a * B a).trace) ≤
      (∑ a : ι, (A a * (A a).conjTranspose).trace.re) *
        (∑ a : ι, ((B a).conjTranspose * B a).trace.re) := by
  let u : ι × n × m → ℂ := fun p => star (A p.1 p.2.1 p.2.2)
  let v : ι × n × m → ℂ := fun p => B p.1 p.2.2 p.2.1
  have hsum_eq : ∑ a : ι, (A a * B a).trace = ∑ p : ι × n × m, star (u p) * v p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, u, v, star_star]
  have hu_eq : ∑ p : ι × n × m, Complex.normSq (u p) =
      ∑ a : ι, (A a * (A a).conjTranspose).trace.re := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, u]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Complex.star_def, Complex.normSq_conj, ← Complex.star_def, mul_comm, s7c_star_mul_self,
      Complex.ofReal_re]
  have hv_eq : ∑ p : ι × n × m, Complex.normSq (v p) =
      ∑ a : ι, ((B a).conjTranspose * B a).trace.re := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, v]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [s7c_star_mul_self, Complex.ofReal_re]
  rw [hsum_eq, ← hu_eq, ← hv_eq]
  exact s7c_complex_cauchy_schwarz u v

/-- Right-boundary Uhlmann fidelity bound via `M_ε^{±1/4}` + block Cauchy–Schwarz (Zero SVD!):
    If `∑ a, X a * (X a)ᴴ = M` (Hermitian PSD) and `∑ a, (W a)ᴴ * W a = 1`, then
    `‖∑ a, (X a * W a).trace‖ ≤ ∑ i, √(hM.eigenvalues i)`. -/
lemma s7c_block_trace_norm_le_uhlmann {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    (X : ι → Matrix n m ℂ) (W : ι → Matrix m n ℂ)
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (hMpsd : M.PosSemidef)
    (hX : ∑ a : ι, X a * (X a).conjTranspose = M)
    (hW : ∑ a : ι, (W a).conjTranspose * W a = 1) :
    ‖∑ a : ι, (X a * W a).trace‖ ≤ ∑ i : n, Real.sqrt (hM.eigenvalues i) := by
  set U : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : U.conjTranspose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU2 : U * U.conjTranspose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hMspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * U.conjTranspose := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  refine s7c_le_of_forall_pos_add_mul_sqrt (Nat.cast_nonneg (Fintype.card n)) (fun ε hε => ?_)
  let dp : n → ℝ := fun i => Real.sqrt (Real.sqrt (hM.eigenvalues i + ε))
  have hdp_pos : ∀ i : n, 0 < dp i := fun i =>
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith [hMpsd.eigenvalues_nonneg i]))
  have hdp_sq : ∀ i : n, dp i * dp i = Real.sqrt (hM.eigenvalues i + ε) := fun i =>
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  let Dp : Matrix n n ℂ := Matrix.diagonal (fun i => ((dp i : ℝ) : ℂ))
  let Dm : Matrix n n ℂ := Matrix.diagonal (fun i => (((dp i)⁻¹ : ℝ) : ℂ))
  let Mp : Matrix n n ℂ := U * Dp * U.conjTranspose
  let Mm : Matrix n n ℂ := U * Dm * U.conjTranspose
  have hMp_h : Mp.conjTranspose = Mp := by
    dsimp only [Mp]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc]
    congr 2; ext i j
    simp only [Dp, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij; simp [hij, hji]
  have hMm_h : Mm.conjTranspose = Mm := by
    dsimp only [Mm]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc]
    congr 2; ext i j
    simp only [Dm, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij; simp [hij, hji]
  have hMp_Mm : Mp * Mm = 1 := by
    dsimp only [Mp, Mm]
    calc (U * Dp * U.conjTranspose) * (U * Dm * U.conjTranspose)
        = U * (Dp * (U.conjTranspose * U) * Dm) * U.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = U * (Dp * Dm) * U.conjTranspose := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * 1 * U.conjTranspose := by
            congr 2
            simp only [Dp, Dm, Matrix.diagonal_mul_diagonal]
            rw [← Matrix.diagonal_one]; congr 1; funext i
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (hdp_pos i)), Complex.ofReal_one]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  have hrew : ∑ a : ι, (X a * W a).trace = ∑ a : ι, ((Mm * X a) * (W a * Mp)).trace := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    calc (X a * W a).trace = (1 * (X a * W a)).trace := by rw [Matrix.one_mul]
      _ = ((Mp * Mm) * (X a * W a)).trace := by rw [hMp_Mm]
      _ = (Mp * (Mm * X a * W a)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Mm * X a * W a) * Mp).trace := Matrix.trace_mul_comm _ _
      _ = ((Mm * X a) * (W a * Mp)).trace := by simp only [Matrix.mul_assoc]
  have hcs := s7c_block_trace_cauchy_schwarz (fun a => Mm * X a) (fun a => W a * Mp)
  rw [← hrew] at hcs
  have hf1 : ∑ a : ι, ((Mm * X a) * (Mm * X a).conjTranspose).trace.re ≤
      ∑ i : n, Real.sqrt (hM.eigenvalues i + ε) := by
    have hsum1 : ∑ a : ι, ((Mm * X a) * (Mm * X a).conjTranspose).trace =
        (Mm * M * Mm).trace := by
      have hterm : ∀ a : ι, (Mm * X a) * (Mm * X a).conjTranspose =
          Mm * (X a * (X a).conjTranspose) * Mm := fun a => by
        rw [Matrix.conjTranspose_mul, hMm_h]; simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hX]
    rw [← Complex.re_sum, hsum1]
    have hMmM : Mm * M * Mm =
        U * Matrix.diagonal (fun i =>
          ((hM.eigenvalues i / Real.sqrt (hM.eigenvalues i + ε) : ℝ) : ℂ)) * U.conjTranspose := by
      conv_lhs => rw [hMspec]
      dsimp only [Mm]
      calc (U * Dm * U.conjTranspose) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * U.conjTranspose) *
            (U * Dm * U.conjTranspose)
          = U * (Dm * (U.conjTranspose * U) * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
              (U.conjTranspose * U) * Dm) * U.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = U * (Dm * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Dm) * U.conjTranspose := by
              rw [hU1, Matrix.mul_one, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i =>
              ((hM.eigenvalues i / Real.sqrt (hM.eigenvalues i + ε) : ℝ) : ℂ)) * U.conjTranspose := by
              simp only [Dm, Matrix.diagonal_mul_diagonal, Function.comp_apply]
              congr 2; congr 1; funext i
              change (((dp i)⁻¹ : ℝ) : ℂ) * ((hM.eigenvalues i : ℝ) : ℂ) * (((dp i)⁻¹ : ℝ) : ℂ) =
                ((hM.eigenvalues i / Real.sqrt (hM.eigenvalues i + ε) : ℝ) : ℂ)
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
              congr 1
              rw [mul_comm _ (hM.eigenvalues i), mul_assoc, ← mul_inv, hdp_sq i, div_eq_mul_inv]
    rw [hMmM, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Complex.ofReal_re]
    have hpos : 0 < Real.sqrt (hM.eigenvalues i + ε) :=
      Real.sqrt_pos.mpr (by linarith [hMpsd.eigenvalues_nonneg i])
    rw [div_le_iff₀ hpos, Real.mul_self_sqrt (by linarith [hMpsd.eigenvalues_nonneg i])]
    linarith
  have hf2 : ∑ a : ι, ((W a * Mp).conjTranspose * (W a * Mp)).trace.re =
      ∑ i : n, Real.sqrt (hM.eigenvalues i + ε) := by
    have hsum2 : ∑ a : ι, ((W a * Mp).conjTranspose * (W a * Mp)).trace = (Mp * Mp).trace := by
      have hterm : ∀ a : ι, (W a * Mp).conjTranspose * (W a * Mp) =
          Mp * ((W a).conjTranspose * W a) * Mp := fun a => by
        rw [Matrix.conjTranspose_mul, hMp_h]; simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hW, Matrix.mul_one]
    rw [← Complex.re_sum, hsum2]
    have hMp2 : Mp * Mp =
        U * Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i + ε) : ℝ) : ℂ)) * U.conjTranspose := by
      dsimp only [Mp]
      calc (U * Dp * U.conjTranspose) * (U * Dp * U.conjTranspose)
          = U * (Dp * (U.conjTranspose * U) * Dp) * U.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = U * (Dp * Dp) * U.conjTranspose := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i + ε) : ℝ) : ℂ)) * U.conjTranspose := by
              simp only [Dp, Matrix.diagonal_mul_diagonal]
              congr 2; congr 1; funext i
              rw [← Complex.ofReal_mul, hdp_sq i]
    rw [hMp2, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Complex.ofReal_re _)
  have hS_nn : 0 ≤ ∑ i : n, Real.sqrt (hM.eigenvalues i + ε) :=
    Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hnorm_sq : ‖∑ a : ι, (X a * W a).trace‖ ^ 2 ≤ (∑ i : n, Real.sqrt (hM.eigenvalues i + ε)) ^ 2 := by
    rw [Complex.sq_norm]
    calc Complex.normSq (∑ a : ι, (X a * W a).trace)
        ≤ (∑ a : ι, ((Mm * X a) * (Mm * X a).conjTranspose).trace.re) *
            (∑ a : ι, ((W a * Mp).conjTranspose * (W a * Mp)).trace.re) := hcs
      _ ≤ (∑ i : n, Real.sqrt (hM.eigenvalues i + ε)) * (∑ i : n, Real.sqrt (hM.eigenvalues i + ε)) := by
            rw [hf2]; exact mul_le_mul_of_nonneg_right hf1 hS_nn
      _ = (∑ i : n, Real.sqrt (hM.eigenvalues i + ε)) ^ 2 := (sq _).symm
  have hnorm_le : ‖∑ a : ι, (X a * W a).trace‖ ≤ ∑ i : n, Real.sqrt (hM.eigenvalues i + ε) :=
    le_of_sq_le_sq hnorm_sq hS_nn
  have hsqrt_add : ∑ i : n, Real.sqrt (hM.eigenvalues i + ε) ≤
      (∑ i : n, Real.sqrt (hM.eigenvalues i)) + (Fintype.card n : ℝ) * Real.sqrt ε := by
    have hpt : ∀ i : n, Real.sqrt (hM.eigenvalues i + ε) ≤ Real.sqrt (hM.eigenvalues i) + Real.sqrt ε := by
      intro i
      have hsq : (Real.sqrt (hM.eigenvalues i + ε)) ^ 2 ≤
          (Real.sqrt (hM.eigenvalues i) + Real.sqrt ε) ^ 2 := by
        rw [Real.sq_sqrt (by linarith [hMpsd.eigenvalues_nonneg i])]
        have : (Real.sqrt (hM.eigenvalues i) + Real.sqrt ε) ^ 2 =
            (Real.sqrt (hM.eigenvalues i)) ^ 2 + (Real.sqrt ε) ^ 2 +
              2 * Real.sqrt (hM.eigenvalues i) * Real.sqrt ε := by ring
        rw [this, Real.sq_sqrt (hMpsd.eigenvalues_nonneg i), Real.sq_sqrt (le_of_lt hε)]
        nlinarith [Real.sqrt_nonneg (hM.eigenvalues i), Real.sqrt_nonneg ε]
      exact le_of_sq_le_sq hsq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc ∑ i : n, Real.sqrt (hM.eigenvalues i + ε)
        ≤ ∑ i : n, (Real.sqrt (hM.eigenvalues i) + Real.sqrt ε) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = (∑ i : n, Real.sqrt (hM.eigenvalues i)) + (Fintype.card n : ℝ) * Real.sqrt ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_trans hnorm_le hsqrt_add

/-- Complex matrix product derivative at `0 : ℂ`. -/
lemma s7c_hasDerivAt_matrix_mul_complex {p q r : Type*} [Fintype q]
    (F : ℂ → Matrix p q ℂ) (G : ℂ → Matrix q r ℂ)
    (F' : Matrix p q ℂ) (G' : Matrix q r ℂ)
    (hF : ∀ i j, HasDerivAt (fun z => F z i j) (F' i j) 0)
    (hG : ∀ j k, HasDerivAt (fun z => G z j k) (G' j k) 0) :
    ∀ i k, HasDerivAt (fun z => (F z * G z) i k) ((F' * G 0 + F 0 * G') i k) 0 := by
  intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun j _ => (hF i j).mul (hG j k))

/-- General full-rank mixed-state JRSWW–Pinsker theorem (single rotated Petz angle `t₀`):
    `∃ t₀ : ℝ, (1/2) * aqecFrobDistSq (rotatedPetzMap K σ hσ.1 hNσ.1 t₀ (𝒩(ρ))) ρ ≤ ΔD`. -/
lemma s7c_mixed_jrsww_pinsker_core
    {n m ι : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix m n ℂ) (ρ σ : Matrix n n ℂ)
    (hK : aqecIsCPTP K)
    (hρ : aqecIsDensityMatrix ρ) (hσ : aqecIsDensityMatrix σ)
    (hρPos : aqecIsFullRankPos ρ hρ.1) (hσPos : aqecIsFullRankPos σ hσ.1)
    (hNρ : aqecIsDensityMatrix (aqecKrausApply K ρ))
    (hNσ : aqecIsDensityMatrix (aqecKrausApply K σ))
    (hNρPos : aqecIsFullRankPos (aqecKrausApply K ρ) hNρ.1)
    (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ.1)
    (hRel_in : aqecQRelEntropy ρ σ hρ.1 hσ.1 = aqecModEnergy ρ σ hσ.1 - aqecVnEntropy ρ hρ.1)
    (hRel_out : aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1 =
      aqecModEnergy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNσ.1 -
        aqecVnEntropy (aqecKrausApply K ρ) hNρ.1)
    (hRot_dm : ∀ t : ℝ, aqecIsDensityMatrix (rotatedPetzMap K σ hσ.1 hNσ.1 t (aqecKrausApply K ρ))) :
    ∃ t₀ : ℝ,
      (1 / 2 : ℝ) * aqecFrobDistSq
        (rotatedPetzMap K σ hσ.1 hNσ.1 t₀ (aqecKrausApply K ρ)) ρ ≤
        aqecQRelEntropy ρ σ hρ.1 hσ.1 -
          aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1 := by
  have hK' : ∑ a : ι, (K a).conjTranspose * K a = 1 := hK
  set Nρ : Matrix m m ℂ := aqecKrausApply K ρ
  set Nσ : Matrix m m ℂ := aqecKrausApply K σ
  set ΔD : ℝ := aqecQRelEntropy ρ σ hρ.1 hσ.1 - aqecQRelEntropy Nρ Nσ hNρ.1 hNσ.1
  let A : ℂ → Matrix n n ℂ := fun z => c218_holoMatPow ρ hρ.1 (1 - z / 2)
  let B : ℂ → Matrix n n ℂ := fun z => c218_holoMatPow σ hσ.1 (z / 2)
  let C : ℂ → Matrix m m ℂ := fun z => c218_holoMatPow Nσ hNσ.1 (-(z / 2))
  let D : ℂ → Matrix m m ℂ := fun z => c218_holoMatPow Nρ hNρ.1 (z / 2)
  let E : ℂ → Matrix n n ℂ := fun z => aqecKrausAdjoint K (C z * D z)
  let g : ℂ → ℂ := fun z => (A z * B z * E z).trace
  -- 1. Differentiability of g
  have hA_diff : ∀ i j, Differentiable ℂ (fun z => A z i j) := fun i j =>
    (c218_holoMatPow_differentiable ρ hρ.1 i j).comp
      ((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const 2))
  have hB_diff : ∀ i j, Differentiable ℂ (fun z => B z i j) := fun i j =>
    (c218_holoMatPow_differentiable σ hσ.1 i j).comp (differentiable_id.div_const 2)
  have hC_diff : ∀ i j, Differentiable ℂ (fun z => C z i j) := fun i j =>
    (c218_holoMatPow_differentiable Nσ hNσ.1 i j).comp (differentiable_id.div_const 2).neg
  have hD_diff : ∀ i j, Differentiable ℂ (fun z => D z i j) := fun i j =>
    (c218_holoMatPow_differentiable Nρ hNρ.1 i j).comp (differentiable_id.div_const 2)
  have hCD_diff : ∀ i j, Differentiable ℂ (fun z => (C z * D z) i j) :=
    c218_matrix_mul_differentiable C D hC_diff hD_diff
  have hE_diff : ∀ i j, Differentiable ℂ (fun z => E z i j) := by
    intro i j
    have hfun : (fun z => E z i j) =
        fun z => ∑ a : ι, ((K a).conjTranspose * (C z * D z) * K a) i j := by
      funext z; simp [E, aqecKrausAdjoint, Matrix.sum_apply]
    rw [hfun]
    refine Differentiable.fun_sum (fun a _ => ?_)
    exact c218_matrix_mul_differentiable
      (fun z => (K a).conjTranspose * (C z * D z)) (fun _ => K a)
      (c218_matrix_mul_differentiable (fun _ => (K a).conjTranspose) (fun z => C z * D z)
        (fun _ _ => differentiable_const _) hCD_diff)
      (fun _ _ => differentiable_const _) i j
  have hABE_diff : ∀ i j, Differentiable ℂ (fun z => (A z * B z * E z) i j) :=
    c218_matrix_mul_differentiable (fun z => A z * B z) E
      (c218_matrix_mul_differentiable A B hA_diff hB_diff) hE_diff
  have hg_diff : Differentiable ℂ g := by
    show Differentiable ℂ (fun z => ∑ i : n, (A z * B z * E z) i i)
    exact Differentiable.fun_sum (fun i _ => hABE_diff i i)
  -- 2. Uniform strip bound ‖g z‖ ≤ M_strip on 0 ≤ z.re ≤ 1
  have hg_strip : ∃ M_strip : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ M_strip := by
    obtain ⟨cA, hcA_nn, hcA⟩ := c218_holoMatPow_entry_bound ρ hρ.1 (1 / 2) 1
    obtain ⟨cB, hcB_nn, hcB⟩ := c218_holoMatPow_entry_bound σ hσ.1 0 (1 / 2)
    obtain ⟨cC, hcC_nn, hcC⟩ := c218_holoMatPow_entry_bound Nσ hNσ.1 (-(1 / 2)) 0
    obtain ⟨cD, hcD_nn, hcD⟩ := c218_holoMatPow_entry_bound Nρ hNρ.1 0 (1 / 2)
    let cK : ℝ := ∑ a : ι, ∑ i : m, ∑ j : n, ‖K a i j‖
    have hcK_nn : 0 ≤ cK :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
    have hK_le : ∀ a i j, ‖K a i j‖ ≤ cK := fun a i j => by
      have h1 : ‖K a i j‖ ≤ ∑ j' : n, ‖K a i j'‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j' : n, ‖K a i j'‖ ≤ ∑ i' : m, ∑ j' : n, ‖K a i' j'‖ :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
      have h3 : ∑ i' : m, ∑ j' : n, ‖K a i' j'‖ ≤ cK :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
          (Finset.mem_univ a)
      exact le_trans h1 (le_trans h2 h3)
    set cCD : ℝ := (Fintype.card m : ℝ) * (cC * cD)
    set cE : ℝ := (Fintype.card ι : ℝ) * ((Fintype.card m : ℝ) * (((Fintype.card m : ℝ) * (cK * cCD)) * cK))
    set cAB : ℝ := (Fintype.card n : ℝ) * (cA * cB)
    set cABE : ℝ := (Fintype.card n : ℝ) * (cAB * cE)
    refine ⟨(Fintype.card n : ℝ) * cABE, fun z hz0 hz1 => ?_⟩
    have hA_bd : ∀ i j, ‖A z i j‖ ≤ cA := hcA (1 - z / 2)
      (by simp; linarith) (by simp; linarith)
    have hB_bd : ∀ i j, ‖B z i j‖ ≤ cB := hcB (z / 2)
      (by simp; linarith) (by simp; linarith)
    have hC_bd : ∀ i j, ‖C z i j‖ ≤ cC := hcC (-(z / 2))
      (by simp; linarith) (by simp; linarith)
    have hD_bd : ∀ i j, ‖D z i j‖ ≤ cD := hcD (z / 2)
      (by simp; linarith) (by simp; linarith)
    have hCD_bd : ∀ i j, ‖(C z * D z) i j‖ ≤ cCD :=
      c218_matrix_mul_entry_bound (C z) (D z) cC cD hcC_nn hC_bd hD_bd
    have hE_bd : ∀ i j, ‖E z i j‖ ≤ cE := by
      intro i j
      simp only [E, aqecKrausAdjoint, Matrix.sum_apply]
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ a : ι, ‖((K a).conjTranspose * (C z * D z) * K a) i j‖
          ≤ ∑ _a : ι, ((Fintype.card m : ℝ) * (((Fintype.card m : ℝ) * (cK * cCD)) * cK)) := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              have hKh : ∀ p q, ‖(K a).conjTranspose p q‖ ≤ cK := fun p q => by
                rw [Matrix.conjTranspose_apply, norm_star]; exact hK_le a q p
              have h1 := c218_matrix_mul_entry_bound (K a).conjTranspose (C z * D z) cK cCD hcK_nn hKh hCD_bd
              have hc1_nn : 0 ≤ (Fintype.card m : ℝ) * (cK * cCD) :=
                mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcK_nn (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcC_nn hcD_nn)))
              exact c218_matrix_mul_entry_bound ((K a).conjTranspose * (C z * D z)) (K a)
                ((Fintype.card m : ℝ) * (cK * cCD)) cK hc1_nn h1 (hK_le a) i j
        _ = cE := by simp [cE, Finset.sum_const, nsmul_eq_mul]
    have hAB_bd : ∀ i j, ‖(A z * B z) i j‖ ≤ cAB :=
      c218_matrix_mul_entry_bound (A z) (B z) cA cB hcA_nn hA_bd hB_bd
    have hcAB_nn : 0 ≤ cAB := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcA_nn hcB_nn)
    have hABE_bd : ∀ i j, ‖(A z * B z * E z) i j‖ ≤ cABE :=
      c218_matrix_mul_entry_bound (A z * B z) (E z) cAB cE hcAB_nn hAB_bd hE_bd
    show ‖∑ i : n, (A z * B z * E z) i i‖ ≤ (Fintype.card n : ℝ) * cABE
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ i : n, ‖(A z * B z * E z) i i‖ ≤ ∑ _i : n, cABE := Finset.sum_le_sum (fun i _ => hABE_bd i i)
      _ = (Fintype.card n : ℝ) * cABE := by simp [Finset.sum_const, nsmul_eq_mul]
  -- 3. g(0) = 1
  have hAdj_one : aqecKrausAdjoint K 1 = 1 := by
    unfold aqecKrausAdjoint
    simpa [Matrix.mul_one] using hK'
  have hA0 : A 0 = ρ := by
    simp only [A, zero_div, sub_zero]
    exact c218_holoMatPow_one_of_posSemidef ρ hρ.1 hρ.2.1
  have hB0 : B 0 = 1 := by
    simp only [B, zero_div]
    exact c218_holoMatPow_zero_of_fullRank σ hσ.1 hσPos
  have hC0 : C 0 = 1 := by
    simp only [C, zero_div, neg_zero]
    exact c218_holoMatPow_zero_of_fullRank Nσ hNσ.1 hNσPos
  have hD0 : D 0 = 1 := by
    simp only [D, zero_div]
    exact c218_holoMatPow_zero_of_fullRank Nρ hNρ.1 hNρPos
  have hE0 : E 0 = 1 := by
    simp only [E, hC0, hD0, Matrix.mul_one, hAdj_one]
  have hg0 : g 0 = 1 := by
    simp only [g, hA0, hB0, hE0, Matrix.mul_one, hρ.2.2]
  -- 4. Complex derivative at 0: HasDerivAt g ABE'.trace 0 and (deriv g 0).re = -(ΔD / 2)
  have hg_deriv_re : (deriv g 0).re = -(ΔD / 2) := by
    have hlin_pos : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
    have hlin_neg : HasDerivAt (fun z : ℂ => -(z / 2)) (-(1 / 2 : ℂ)) 0 :=
      hlin_pos.neg
    have hA_d : ∀ i j, HasDerivAt (fun z : ℂ => A z i j)
        ((-(1 / 2 : ℂ) • (ρ * c218_holoMatLog ρ hρ.1)) i j) 0 := by
      intro i j
      have hA_split : ∀ z : ℂ, A z = ρ * c218_holoMatPow ρ hρ.1 (-(z / 2)) := fun z => by
        have h := c218_holoMatPow_mul ρ hρ.1 1 (-(z / 2))
        rw [c218_holoMatPow_one_of_posSemidef ρ hρ.1 hρ.2.1, ← sub_eq_add_neg] at h
        exact h.symm
      have h0neg : (-(0 / 2 : ℂ)) = 0 := by norm_num
      have h1 : ∀ p q, HasDerivAt (fun z : ℂ => c218_holoMatPow ρ hρ.1 (-(z / 2)) p q)
          ((-(1 / 2 : ℂ) • c218_holoMatLog ρ hρ.1) p q) 0 := by
        intro p q
        have hpow : HasDerivAt (fun z => c218_holoMatPow ρ hρ.1 z p q)
            (c218_holoMatLog ρ hρ.1 p q) (-(0 / 2 : ℂ)) := by
          rw [h0neg]; exact c218_holoMatPow_hasDerivAt_zero ρ hρ.1 p q
        have hc := hpow.comp (0 : ℂ) hlin_neg
        simpa [Function.comp_def, Matrix.smul_apply, smul_eq_mul, mul_comm] using hc
      have h2 := s7c_hasDerivAt_matrix_mul_complex (fun _ => ρ)
        (fun z => c218_holoMatPow ρ hρ.1 (-(z / 2))) 0
        (-(1 / 2 : ℂ) • c218_holoMatLog ρ hρ.1)
        (fun _ _ => hasDerivAt_const _ _) h1 i j
      simpa [hA_split, Matrix.mul_smul] using h2
    have h0pos : ((0 : ℂ) / 2) = 0 := by norm_num
    have h0neg : (-(0 / 2 : ℂ)) = 0 := by norm_num
    have hB_d : ∀ i j, HasDerivAt (fun z : ℂ => B z i j)
        (((1 / 2 : ℂ) • c218_holoMatLog σ hσ.1) i j) 0 := by
      intro i j
      have hpow : HasDerivAt (fun z => c218_holoMatPow σ hσ.1 z i j)
          (c218_holoMatLog σ hσ.1 i j) ((0 : ℂ) / 2) := by
        rw [h0pos]; exact c218_holoMatPow_hasDerivAt_zero σ hσ.1 i j
      have hc := hpow.comp (0 : ℂ) hlin_pos
      simpa [B, Function.comp_def, Matrix.smul_apply, smul_eq_mul, mul_comm] using hc
    have hC_d : ∀ i j, HasDerivAt (fun z : ℂ => C z i j)
        ((-(1 / 2 : ℂ) • c218_holoMatLog Nσ hNσ.1) i j) 0 := by
      intro i j
      have hpow : HasDerivAt (fun z => c218_holoMatPow Nσ hNσ.1 z i j)
          (c218_holoMatLog Nσ hNσ.1 i j) (-(0 / 2 : ℂ)) := by
        rw [h0neg]; exact c218_holoMatPow_hasDerivAt_zero Nσ hNσ.1 i j
      have hc := hpow.comp (0 : ℂ) hlin_neg
      simpa [C, Function.comp_def, Matrix.smul_apply, smul_eq_mul, mul_comm] using hc
    have hD_d : ∀ i j, HasDerivAt (fun z : ℂ => D z i j)
        (((1 / 2 : ℂ) • c218_holoMatLog Nρ hNρ.1) i j) 0 := by
      intro i j
      have hpow : HasDerivAt (fun z => c218_holoMatPow Nρ hNρ.1 z i j)
          (c218_holoMatLog Nρ hNρ.1 i j) ((0 : ℂ) / 2) := by
        rw [h0pos]; exact c218_holoMatPow_hasDerivAt_zero Nρ hNρ.1 i j
      have hc := hpow.comp (0 : ℂ) hlin_pos
      simpa [D, Function.comp_def, Matrix.smul_apply, smul_eq_mul, mul_comm] using hc
    have hCD_d : ∀ i j, HasDerivAt (fun z : ℂ => (C z * D z) i j)
        ((-(1 / 2 : ℂ) • c218_holoMatLog Nσ hNσ.1 + (1 / 2 : ℂ) • c218_holoMatLog Nρ hNρ.1) i j) 0 := by
      have h := s7c_hasDerivAt_matrix_mul_complex C D _ _ hC_d hD_d
      simpa [hC0, hD0, Matrix.mul_one, Matrix.one_mul] using h
    let E' : Matrix n n ℂ :=
      aqecKrausAdjoint K (-(1 / 2 : ℂ) • c218_holoMatLog Nσ hNσ.1 + (1 / 2 : ℂ) • c218_holoMatLog Nρ hNρ.1)
    have hE_d : ∀ i j, HasDerivAt (fun z : ℂ => E z i j) (E' i j) 0 := by
      intro i j
      have hfun : (fun z : ℂ => E z i j) =
          fun z => ∑ a : ι, ((K a).conjTranspose * (C z * D z) * K a) i j := by
        funext z; simp [E, aqecKrausAdjoint, Matrix.sum_apply]
      rw [hfun]
      have hE'ij : E' i j = ∑ a : ι, ((K a).conjTranspose *
          (-(1 / 2 : ℂ) • c218_holoMatLog Nσ hNσ.1 + (1 / 2 : ℂ) • c218_holoMatLog Nρ hNρ.1) * K a) i j := by
        simp [E', aqecKrausAdjoint, Matrix.sum_apply]
      rw [hE'ij]
      refine HasDerivAt.fun_sum (fun a _ => ?_)
      have h1 := s7c_hasDerivAt_matrix_mul_complex (fun _ => (K a).conjTranspose) (fun z => C z * D z)
        0 _ (fun _ _ => hasDerivAt_const _ _) hCD_d
      have h2 := s7c_hasDerivAt_matrix_mul_complex (fun z => (K a).conjTranspose * (C z * D z))
        (fun _ => K a) _ 0 h1 (fun _ _ => hasDerivAt_const _ _) i j
      simpa using h2
    let AB' : Matrix n n ℂ :=
      -(1 / 2 : ℂ) • (ρ * c218_holoMatLog ρ hρ.1) + ρ * ((1 / 2 : ℂ) • c218_holoMatLog σ hσ.1)
    have hAB_d : ∀ i j, HasDerivAt (fun z : ℂ => (A z * B z) i j) (AB' i j) 0 := by
      have h := s7c_hasDerivAt_matrix_mul_complex A B _ _ hA_d hB_d
      simpa [AB', hA0, hB0, Matrix.mul_one] using h
    let ABE' : Matrix n n ℂ := AB' + ρ * E'
    have hABE_d : ∀ i j, HasDerivAt (fun z : ℂ => (A z * B z * E z) i j) (ABE' i j) 0 := by
      have h := s7c_hasDerivAt_matrix_mul_complex (fun z => A z * B z) E AB' E' hAB_d hE_d
      simpa [ABE', hA0, hB0, hE0, Matrix.mul_one] using h
    have hg_d : HasDerivAt g ABE'.trace 0 := by
      show HasDerivAt (fun z : ℂ => ∑ i : n, (A z * B z * E z) i i) (∑ i : n, ABE' i i) 0
      exact HasDerivAt.fun_sum (fun i _ => hABE_d i i)
    rw [hg_d.deriv]
    have hAdj_tr : ∀ Y : Matrix m m ℂ, (ρ * aqecKrausAdjoint K Y).trace = (Nρ * Y).trace := by
      intro Y
      dsimp only [Nρ, aqecKrausApply, aqecKrausAdjoint]
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      calc (ρ * ((K a).conjTranspose * Y * K a)).trace
          = ((ρ * (K a).conjTranspose) * (Y * K a)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Y * K a) * (ρ * (K a).conjTranspose)).trace := Matrix.trace_mul_comm _ _
        _ = (Y * (K a * ρ * (K a).conjTranspose)).trace := by simp only [Matrix.mul_assoc]
        _ = (K a * ρ * (K a).conjTranspose * Y).trace := Matrix.trace_mul_comm _ _
    have hABE_tr : ABE'.trace =
        -(1 / 2 : ℂ) * (c218_holoMatLog ρ hρ.1 * ρ).trace +
        (1 / 2 : ℂ) * (c218_holoMatLog σ hσ.1 * ρ).trace -
        (1 / 2 : ℂ) * (c218_holoMatLog Nσ hNσ.1 * Nρ).trace +
        (1 / 2 : ℂ) * (c218_holoMatLog Nρ hNρ.1 * Nρ).trace := by
      dsimp only [ABE', AB', E']
      rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
        hAdj_tr, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul]
      rw [Matrix.trace_mul_comm ρ (c218_holoMatLog ρ hρ.1),
        Matrix.trace_mul_comm ρ (c218_holoMatLog σ hσ.1),
        Matrix.trace_mul_comm Nρ (c218_holoMatLog Nσ hNσ.1),
        Matrix.trace_mul_comm Nρ (c218_holoMatLog Nρ hNρ.1)]
      simp only [smul_eq_mul]
      ring
    rw [hABE_tr]
    have hhalf_re : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
    have hnhalf_im : (-(1 / 2 : ℂ)).im = 0 := by norm_num
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      hhalf_re, hhalf_im, hnhalf_im, zero_mul, sub_zero,
      c218_trace_mul_holoMatLog_self_eq_neg_vnEntropy ρ hρ.1 hρ.2.1,
      c218_trace_mul_holoMatLog_eq_neg_modEnergy ρ σ hσ.1 hσPos,
      c218_trace_mul_holoMatLog_eq_neg_modEnergy Nρ Nσ hNσ.1 hNσPos,
      c218_trace_mul_holoMatLog_self_eq_neg_vnEntropy Nρ hNρ.1 hNρ.2.1]
    dsimp only [ΔD, Nρ, Nσ]
    rw [hRel_in, hRel_out]
    ring
  -- 5. Left boundary: ∀ y : ℝ, ‖g (I * y)‖ ≤ 1
  have hleft : ∀ y : ℝ, ‖g (Complex.I * (y : ℂ))‖ ≤ 1 := by
    intro y
    set z : ℂ := Complex.I * (y : ℂ)
    let P : ι → Matrix n m ℂ := fun a =>
      c218_holoMatPow ρ hρ.1 ((1 - z) / 2) * c218_holoMatPow σ hσ.1 (z / 2) *
        (K a).conjTranspose * c218_holoMatPow Nσ hNσ.1 (-(z / 2)) * c218_holoMatPow Nρ hNρ.1 (z / 2)
    let Q : ι → Matrix m n ℂ := fun a => K a * c218_holoMatPow ρ hρ.1 (1 / 2)
    have hg_eq : g z = ∑ a : ι, (P a * Q a).trace := by
      dsimp only [g, E, aqecKrausAdjoint]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hA_split : A z = c218_holoMatPow ρ hρ.1 (1 / 2) * c218_holoMatPow ρ hρ.1 ((1 - z) / 2) := by
        dsimp only [A]; rw [c218_holoMatPow_mul]; congr 1; ring
      rw [hA_split]
      calc (c218_holoMatPow ρ hρ.1 (1 / 2) * c218_holoMatPow ρ hρ.1 ((1 - z) / 2) * B z *
            ((K a).conjTranspose * (C z * D z) * K a)).trace
          = (c218_holoMatPow ρ hρ.1 (1 / 2) * (P a * K a)).trace := by
              dsimp only [P, B, C, D]; simp only [Matrix.mul_assoc]
        _ = ((P a * K a) * c218_holoMatPow ρ hρ.1 (1 / 2)).trace := Matrix.trace_mul_comm _ _
        _ = (P a * Q a).trace := by dsimp only [Q]; simp only [Matrix.mul_assoc]
    have hP_sum : ∑ a : ι, (P a * (P a).conjTranspose).trace.re = 1 := by
      have hstar_z : star z = -z := by
        dsimp only [z]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
      have hterm : ∀ a : ι, P a * (P a).conjTranspose =
          c218_holoMatPow ρ hρ.1 ((1 - z) / 2) * c218_holoMatPow σ hσ.1 (z / 2) *
            ((K a).conjTranspose * K a) *
            c218_holoMatPow σ hσ.1 (-(z / 2)) * c218_holoMatPow ρ hρ.1 ((1 + z) / 2) := by
        intro a
        dsimp only [P]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          c218_holoMatPow_conjTranspose, c218_holoMatPow_conjTranspose,
          c218_holoMatPow_conjTranspose, c218_holoMatPow_conjTranspose]
        have h1 : star (z / 2) = -(z / 2) := by rw [star_div₀, hstar_z]; simp [neg_div]
        have h2 : star (-(z / 2)) = z / 2 := by rw [star_neg, h1, neg_neg]
        have h3 : star ((1 - z) / 2) = (1 + z) / 2 := by
          rw [star_div₀, star_sub, star_one, hstar_z]; simp
        rw [h1, h2, h3]
        have hNρ_id : c218_holoMatPow Nρ hNρ.1 (z / 2) * c218_holoMatPow Nρ hNρ.1 (-(z / 2)) = 1 := by
          rw [c218_holoMatPow_mul, add_neg_cancel, c218_holoMatPow_zero_of_fullRank Nρ hNρ.1 hNρPos]
        have hNσ_id : c218_holoMatPow Nσ hNσ.1 (-(z / 2)) * c218_holoMatPow Nσ hNσ.1 (z / 2) = 1 := by
          rw [c218_holoMatPow_mul, neg_add_cancel, c218_holoMatPow_zero_of_fullRank Nσ hNσ.1 hNσPos]
        calc c218_holoMatPow ρ hρ.1 ((1 - z) / 2) * c218_holoMatPow σ hσ.1 (z / 2) *
              (K a).conjTranspose * c218_holoMatPow Nσ hNσ.1 (-(z / 2)) *
              c218_holoMatPow Nρ hNρ.1 (z / 2) *
              (c218_holoMatPow Nρ hNρ.1 (-(z / 2)) *
                (c218_holoMatPow Nσ hNσ.1 (z / 2) *
                  (K a * (c218_holoMatPow σ hσ.1 (-(z / 2)) * c218_holoMatPow ρ hρ.1 ((1 + z) / 2)))))
            = c218_holoMatPow ρ hρ.1 ((1 - z) / 2) * c218_holoMatPow σ hσ.1 (z / 2) *
              (K a).conjTranspose *
              (c218_holoMatPow Nσ hNσ.1 (-(z / 2)) *
                (c218_holoMatPow Nρ hNρ.1 (z / 2) * c218_holoMatPow Nρ hNρ.1 (-(z / 2))) *
                c218_holoMatPow Nσ hNσ.1 (z / 2)) *
              K a * c218_holoMatPow σ hσ.1 (-(z / 2)) * c218_holoMatPow ρ hρ.1 ((1 + z) / 2) := by
                simp only [Matrix.mul_assoc]
          _ = c218_holoMatPow ρ hρ.1 ((1 - z) / 2) * c218_holoMatPow σ hσ.1 (z / 2) *
              ((K a).conjTranspose * K a) *
              c218_holoMatPow σ hσ.1 (-(z / 2)) * c218_holoMatPow ρ hρ.1 ((1 + z) / 2) := by
                rw [hNρ_id, Matrix.mul_one, hNσ_id, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [← Complex.re_sum, ← Matrix.trace_sum]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hK', Matrix.mul_one]
      have hσ_id : c218_holoMatPow σ hσ.1 (z / 2) * c218_holoMatPow σ hσ.1 (-(z / 2)) = 1 := by
        rw [c218_holoMatPow_mul, add_neg_cancel, c218_holoMatPow_zero_of_fullRank σ hσ.1 hσPos]
      have hρ_id : c218_holoMatPow ρ hρ.1 ((1 + z) / 2) * c218_holoMatPow ρ hρ.1 ((1 - z) / 2) = ρ := by
        rw [c218_holoMatPow_mul]
        have : (1 + z) / 2 + (1 - z) / 2 = 1 := by ring
        rw [this, c218_holoMatPow_one_of_posSemidef ρ hρ.1 hρ.2.1]
      have htr : (c218_holoMatPow ρ hρ.1 ((1 - z) / 2) * c218_holoMatPow σ hσ.1 (z / 2) *
          c218_holoMatPow σ hσ.1 (-(z / 2)) * c218_holoMatPow ρ hρ.1 ((1 + z) / 2)).trace = 1 := by
        calc _ = (c218_holoMatPow ρ hρ.1 ((1 - z) / 2) *
                (c218_holoMatPow σ hσ.1 (z / 2) * c218_holoMatPow σ hσ.1 (-(z / 2))) *
                c218_holoMatPow ρ hρ.1 ((1 + z) / 2)).trace := by simp only [Matrix.mul_assoc]
          _ = (c218_holoMatPow ρ hρ.1 ((1 - z) / 2) * c218_holoMatPow ρ hρ.1 ((1 + z) / 2)).trace := by
                rw [hσ_id, Matrix.mul_one]
          _ = (c218_holoMatPow ρ hρ.1 ((1 + z) / 2) * c218_holoMatPow ρ hρ.1 ((1 - z) / 2)).trace :=
                Matrix.trace_mul_comm _ _
          _ = ρ.trace := by rw [hρ_id]
          _ = 1 := hρ.2.2
      rw [htr]; simp
    have hQ_sum : ∑ a : ι, ((Q a).conjTranspose * Q a).trace.re = 1 := by
      have hstar_half : star (1 / 2 : ℂ) = 1 / 2 := by simp
      have hterm : ∀ a : ι, (Q a).conjTranspose * Q a =
          c218_holoMatPow ρ hρ.1 (1 / 2) * ((K a).conjTranspose * K a) *
            c218_holoMatPow ρ hρ.1 (1 / 2) := fun a => by
        dsimp only [Q]
        rw [Matrix.conjTranspose_mul, c218_holoMatPow_conjTranspose, hstar_half]
        simp only [Matrix.mul_assoc]
      rw [← Complex.re_sum, ← Matrix.trace_sum]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hK', Matrix.mul_one]
      have hρ_id : c218_holoMatPow ρ hρ.1 (1 / 2) * c218_holoMatPow ρ hρ.1 (1 / 2) = ρ := by
        rw [c218_holoMatPow_mul]
        have : (1 / 2 : ℂ) + 1 / 2 = 1 := by ring
        rw [this, c218_holoMatPow_one_of_posSemidef ρ hρ.1 hρ.2.1]
      rw [hρ_id, hρ.2.2]; simp
    have hcs := s7c_block_trace_cauchy_schwarz P Q
    rw [← hg_eq, hP_sum, hQ_sum, mul_one] at hcs
    have hsq : ‖g z‖ ^ 2 ≤ 1 ^ 2 := by rw [Complex.sq_norm, one_pow]; exact hcs
    exact le_of_sq_le_sq hsq zero_le_one
  -- 6. Right boundary: ∀ y : ℝ, ‖g (1 + I * y)‖ ≤ s7cUhlmannFid ρ (τ (y / 2))
  have hright : ∀ y : ℝ,
      ‖g (1 + Complex.I * (y : ℂ))‖ ≤
        s7cUhlmannFid ρ (rotatedPetzMap K σ hσ.1 hNσ.1 (y / 2) Nρ) hρ (hRot_dm (y / 2)) := by
    intro y
    set t : ℝ := y / 2
    set z : ℂ := 1 + Complex.I * (y : ℂ)
    have hz_half : z / 2 = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp only [z, t]; push_cast; ring
    have h1_sub_z_half : 1 - z / 2 = ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      dsimp only [z, t]; push_cast; ring
    have hρ_half_eq : c218_holoMatPow ρ hρ.1 (1 / 2) = petzMatSqrt ρ hρ.1 := by
      unfold c218_holoMatPow petzMatSqrt
      congr 2; congr 1; funext i
      have hi := hρPos i
      simp only [hi, ↓reduceIte]
      have hhalf_cast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf_cast, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos hi]
      congr 2; ring
    let X : ι → Matrix n m ℂ := fun a =>
      petzMatSqrt ρ hρ.1 * c218_holoMatPow σ hσ.1 (z / 2) * (K a).conjTranspose *
        c218_holoMatPow Nσ hNσ.1 (-(z / 2)) * c218_holoMatPow Nρ hNρ.1 (z / 2)
    let W : ι → Matrix m n ℂ := fun a =>
      K a * c218_holoMatPow ρ hρ.1 (-(Complex.I * (t : ℂ)))
    have hg_eq : g z = ∑ a : ι, (X a * W a).trace := by
      dsimp only [g, E, aqecKrausAdjoint]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hA_split : A z = c218_holoMatPow ρ hρ.1 (-(Complex.I * (t : ℂ))) * petzMatSqrt ρ hρ.1 := by
        rw [← hρ_half_eq, c218_holoMatPow_mul]
        dsimp only [A]
        congr 1; rw [h1_sub_z_half]; push_cast; ring
      rw [hA_split]
      calc (c218_holoMatPow ρ hρ.1 (-(Complex.I * (t : ℂ))) * petzMatSqrt ρ hρ.1 * B z *
            ((K a).conjTranspose * (C z * D z) * K a)).trace
          = (c218_holoMatPow ρ hρ.1 (-(Complex.I * (t : ℂ))) * (X a * K a)).trace := by
              dsimp only [X, B, C, D]; simp only [Matrix.mul_assoc]
        _ = ((X a * K a) * c218_holoMatPow ρ hρ.1 (-(Complex.I * (t : ℂ)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (X a * W a).trace := by dsimp only [W]; simp only [Matrix.mul_assoc]
    have hX_sum : ∑ a : ι, X a * (X a).conjTranspose =
        petzMatSqrt ρ hρ.1 * rotatedPetzMap K σ hσ.1 hNσ.1 t Nρ * petzMatSqrt ρ hρ.1 := by
      have hsρ_h : (petzMatSqrt ρ hρ.1).conjTranspose = petzMatSqrt ρ hρ.1 :=
        s7c_petzMatSqrt_isHermitian ρ hρ.1
      have hstar_zh : star (z / 2) = ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
        rw [hz_half, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
          Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      have hstar_nzh : star (-(z / 2)) = ((-(1 / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I := by
        rw [star_neg, hstar_zh]; push_cast; ring
      have hNρ_mul : c218_holoMatPow Nρ hNρ.1 (z / 2) * c218_holoMatPow Nρ hNρ.1 (star (z / 2)) = Nρ := by
        rw [c218_holoMatPow_mul, hstar_zh, hz_half]
        have : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = 1 := by
          push_cast; ring
        rw [this, c218_holoMatPow_one_of_posSemidef Nρ hNρ.1 hNρ.2.1]
      have hpow_sL : c218_holoMatPow σ hσ.1 (z / 2) = petzMatPowComplex σ hσ.1 (1 / 2) t := by
        rw [c218_holoMatPow_eq_petzMatPowComplex, hz_half]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      have hpow_sR : c218_holoMatPow σ hσ.1 (star (z / 2)) = petzMatPowComplex σ hσ.1 (1 / 2) (-t) := by
        rw [c218_holoMatPow_eq_petzMatPowComplex, hstar_zh]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      have hpow_invL : c218_holoMatPow Nσ hNσ.1 (-(z / 2)) =
          petzMatPowComplex Nσ hNσ.1 (-(1 / 2)) (-t) := by
        rw [c218_holoMatPow_eq_petzMatPowComplex]
        have hre : (-(z / 2)).re = -(1 / 2) := by
          rw [Complex.neg_re, hz_half]; simp
        have him : (-(z / 2)).im = -t := by
          rw [Complex.neg_im, hz_half]; simp
        rw [hre, him]
      have hpow_invR : c218_holoMatPow Nσ hNσ.1 (star (-(z / 2))) =
          petzMatPowComplex Nσ hNσ.1 (-(1 / 2)) t := by
        rw [c218_holoMatPow_eq_petzMatPowComplex, hstar_nzh]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      have hterm : ∀ a : ι, X a * (X a).conjTranspose =
          petzMatSqrt ρ hρ.1 * petzMatPowComplex σ hσ.1 (1 / 2) t *
            ((K a).conjTranspose * (petzMatPowComplex Nσ hNσ.1 (-(1 / 2)) (-t) * Nρ *
              petzMatPowComplex Nσ hNσ.1 (-(1 / 2)) t) * K a) *
            petzMatPowComplex σ hσ.1 (1 / 2) (-t) * petzMatSqrt ρ hρ.1 := by
        intro a
        dsimp only [X]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hsρ_h,
          c218_holoMatPow_conjTranspose, c218_holoMatPow_conjTranspose,
          c218_holoMatPow_conjTranspose]
        calc petzMatSqrt ρ hρ.1 * c218_holoMatPow σ hσ.1 (z / 2) * (K a).conjTranspose *
              c218_holoMatPow Nσ hNσ.1 (-(z / 2)) * c218_holoMatPow Nρ hNρ.1 (z / 2) *
              (c218_holoMatPow Nρ hNρ.1 (star (z / 2)) *
                (c218_holoMatPow Nσ hNσ.1 (star (-(z / 2))) *
                  (K a * (c218_holoMatPow σ hσ.1 (star (z / 2)) * petzMatSqrt ρ hρ.1))))
            = petzMatSqrt ρ hρ.1 * c218_holoMatPow σ hσ.1 (z / 2) * (K a).conjTranspose *
              (c218_holoMatPow Nσ hNσ.1 (-(z / 2)) *
                (c218_holoMatPow Nρ hNρ.1 (z / 2) * c218_holoMatPow Nρ hNρ.1 (star (z / 2))) *
                c218_holoMatPow Nσ hNσ.1 (star (-(z / 2)))) *
              K a * c218_holoMatPow σ hσ.1 (star (z / 2)) * petzMatSqrt ρ hρ.1 := by
                simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [hNρ_mul, hpow_sL, hpow_sR, hpow_invL, hpow_invR]
                simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      unfold rotatedPetzMap aqecKrausAdjoint
      simp only [Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
      rfl
    have hW_sum : ∑ a : ι, (W a).conjTranspose * W a = 1 := by
      have hstar_it : star (-(Complex.I * (t : ℂ))) = Complex.I * (t : ℂ) := by
        rw [star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
      have hterm : ∀ a : ι, (W a).conjTranspose * W a =
          c218_holoMatPow ρ hρ.1 (Complex.I * (t : ℂ)) * ((K a).conjTranspose * K a) *
            c218_holoMatPow ρ hρ.1 (-(Complex.I * (t : ℂ))) := fun a => by
        dsimp only [W]
        rw [Matrix.conjTranspose_mul, c218_holoMatPow_conjTranspose, hstar_it]
        simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hK', Matrix.mul_one]
      rw [c218_holoMatPow_mul, add_neg_cancel, c218_holoMatPow_zero_of_fullRank ρ hρ.1 hρPos]
    rw [hg_eq]
    exact s7c_block_trace_norm_le_uhlmann X W _
      (s7c_uhlmannMat_isHermitian ρ _ hρ (hRot_dm t))
      (s7c_uhlmannMat_posSemidef ρ _ hρ (hRot_dm t))
      hX_sum hW_sum
  -- 7. Uniform strip bound ‖g z‖ ≤ 1 on 0 ≤ z.re ≤ 1 (gives DPI 0 ≤ ΔD AND Schwarz bound!)
  obtain ⟨M_strip, hM_strip⟩ := hg_strip
  have hright_one : ∀ y : ℝ, ‖g (1 + Complex.I * (y : ℂ))‖ ≤ 1 := fun y =>
    le_trans (hright y) (s7c_uhlmannFid_le_one ρ _ hρ (hRot_dm (y / 2)))
  have hg_le_one : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ 1 := by
    intro z hz0 hz1
    let g_shift : ℂ → ℂ := fun w => g (w + Complex.I * (z.im : ℂ))
    have hg_shift_diff : Differentiable ℂ g_shift :=
      hg_diff.comp (differentiable_id.add (differentiable_const _))
    have hbd_shift : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → ‖g_shift w‖ ≤ M_strip := fun w hw0 hw1 => by
      apply hM_strip
      · simpa [Complex.add_re, Complex.mul_re] using hw0
      · simpa [Complex.add_re, Complex.mul_re] using hw1
    have h0_shift : ∀ y : ℝ, ‖g_shift (Complex.I * (y : ℂ))‖ ≤ 1 := fun y => by
      have : Complex.I * (y : ℂ) + Complex.I * (z.im : ℂ) = Complex.I * ((y + z.im : ℝ) : ℂ) := by
        push_cast; ring
      simpa [g_shift, this] using hleft (y + z.im)
    have h1_shift : ∀ y : ℝ, ‖g_shift (1 + Complex.I * (y : ℂ))‖ ≤ 1 := fun y => by
      have : 1 + Complex.I * (y : ℂ) + Complex.I * (z.im : ℂ) =
          1 + Complex.I * ((y + z.im : ℝ) : ℂ) := by push_cast; ring
      simpa [g_shift, this] using hright_one (y + z.im)
    have h := c217_hadamard_three_lines_entire g_shift hg_shift_diff M_strip 1 1
      zero_lt_one zero_lt_one hbd_shift h0_shift h1_shift z.re hz0 hz1
    have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      apply Complex.ext <;> simp
    simpa [g_shift, hz_eq] using h
  -- Real derivative of (g θ).re at 0
  have hd_re : HasDerivAt (fun θ : ℝ => (g (θ : ℂ)).re) (-(ΔD / 2)) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => g (θ : ℂ)) (deriv g 0) 0 :=
      (hg_diff 0).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun θ : ℝ => Complex.reCLM (g (θ : ℂ))) (Complex.reCLM (deriv g 0)) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [hg_deriv_re] using h2
  -- Deduce 0 ≤ ΔD from ‖g θ‖ ≤ 1 and g 0 = 1
  have hΔD_nn : 0 ≤ ΔD := by
    have hre_le : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (g (θ : ℂ)).re ≤ 1 := fun θ h0 h1 => by
      calc (g (θ : ℂ)).re ≤ ‖g (θ : ℂ)‖ := Complex.re_le_norm _
        _ ≤ 1 := hg_le_one (θ : ℂ) (by simpa using h0) (by simpa using h1)
    have hf0 : (g ((0 : ℝ) : ℂ)).re = 1 := by simp [hg0]
    have hderiv_le : -(ΔD / 2) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hslope := hd_re.tendsto_slope_zero_right
      have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < θ⁻¹ • ((g ((0 + θ : ℝ) : ℂ)).re - (g ((0 : ℝ) : ℂ)).re) :=
        hslope.eventually (Ioi_mem_nhds hpos)
      have hev2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), θ ∈ Set.Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      obtain ⟨θ, hθ_pos_slope, hθ0, hθ1⟩ := (hev.and hev2).exists
      rw [zero_add, hf0, smul_eq_mul] at hθ_pos_slope
      have hle := hre_le θ (le_of_lt hθ0) (le_of_lt hθ1)
      have hinv : 0 < θ⁻¹ := inv_pos.mpr hθ0
      nlinarith
    linarith
  -- 8. Case split on ΔD: (a) ΔD ≥ 1, (b) 0 < ΔD < 1, (c) ΔD = 0
  by_cases hΔD_ge1 : 1 ≤ ΔD
  · refine ⟨0, ?_⟩
    have h1 := s7c_frob_le_one_sub_uhlmann_sq ρ (rotatedPetzMap K σ hσ.1 hNσ.1 0 Nρ) hρ (hRot_dm 0)
    nlinarith [sq_nonneg (s7cUhlmannFid ρ (rotatedPetzMap K σ hσ.1 hNσ.1 0 Nρ) hρ (hRot_dm 0))]
  · push Not at hΔD_ge1
    rcases lt_or_eq_of_le hΔD_nn with hΔD_pos | hΔD_zero
    · by_contra hno
      push Not at hno
      set M₁ : ℝ := Real.sqrt (1 - ΔD)
      have hM₁_pos : 0 < M₁ := Real.sqrt_pos.mpr (by linarith)
      have hF_le_M₁ : ∀ t : ℝ,
          s7cUhlmannFid ρ (rotatedPetzMap K σ hσ.1 hNσ.1 t Nρ) hρ (hRot_dm t) ≤ M₁ := by
        intro t
        have hlt := hno t
        have hfrob := s7c_frob_le_one_sub_uhlmann_sq ρ (rotatedPetzMap K σ hσ.1 hNσ.1 t Nρ) hρ (hRot_dm t)
        have hsq : (s7cUhlmannFid ρ (rotatedPetzMap K σ hσ.1 hNσ.1 t Nρ) hρ (hRot_dm t)) ^ 2 ≤ M₁ ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          linarith
        exact le_of_sq_le_sq hsq (le_of_lt hM₁_pos)
      have h1_M₁ : ∀ y : ℝ, ‖g (1 + Complex.I * (y : ℂ))‖ ≤ M₁ := fun y =>
        le_trans (hright y) (hF_le_M₁ (y / 2))
      have hθ_bd : ∀ θ : ℝ, 0 < θ → θ < 1 → (g (θ : ℂ)).re ≤ M₁ ^ θ := fun θ hθ0 hθ1 => by
        have h := c217_hadamard_three_lines_entire g hg_diff M_strip 1 M₁
          zero_lt_one hM₁_pos hM_strip hleft h1_M₁ θ (le_of_lt hθ0) (le_of_lt hθ1)
        simp only [Real.one_rpow, one_mul] at h
        exact le_trans (Complex.re_le_norm _) h
      have hlog_le : -(ΔD / 2) ≤ Real.log M₁ := by
        have hdiff_d : HasDerivAt (fun θ : ℝ => (g (θ : ℂ)).re - Real.exp (θ * Real.log M₁))
            (-(ΔD / 2) - Real.log M₁) 0 := by
          have hexp_d : HasDerivAt (fun θ : ℝ => Real.exp (θ * Real.log M₁)) (Real.log M₁) 0 := by
            have h := (hasDerivAt_id (0 : ℝ)).mul_const (Real.log M₁)
            simpa using h.exp
          exact hd_re.sub hexp_d
        have hdiff_0 : (g ((0 : ℝ) : ℂ)).re - Real.exp (0 * Real.log M₁) = 0 := by simp [hg0]
        by_contra hgt
        push Not at hgt
        have hslope := hdiff_d.tendsto_slope_zero_right
        have hev := (hslope.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))).and (Ioo_mem_nhdsGT zero_lt_one)
        obtain ⟨θ, hpos_slope, hθ0, hθ1⟩ := hev.exists
        rw [zero_add, hdiff_0, sub_zero, smul_eq_mul] at hpos_slope
        have hle := hθ_bd θ hθ0 hθ1
        rw [Real.rpow_def_of_pos hM₁_pos, mul_comm (Real.log M₁) θ] at hle
        have hinv : 0 < θ⁻¹ := inv_pos.mpr hθ0
        nlinarith
      have hlog_M₁ : Real.log M₁ = (1 / 2 : ℝ) * Real.log (1 - ΔD) := by
        dsimp only [M₁]; rw [Real.log_sqrt (by linarith)]; ring
      rw [hlog_M₁] at hlog_le
      have hexp_le : Real.exp (-ΔD) ≤ 1 - ΔD := by
        have h1 : -ΔD ≤ Real.log (1 - ΔD) := by linarith
        calc Real.exp (-ΔD) ≤ Real.exp (Real.log (1 - ΔD)) := Real.exp_le_exp.mpr h1
          _ = 1 - ΔD := Real.exp_log (by linarith)
      have hexp_gt : 1 - ΔD < Real.exp (-ΔD) := by
        have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hΔD_pos))
        linarith
      linarith
    · have hΔD0 : ΔD = 0 := hΔD_zero.symm
      let h : ℂ → ℂ := fun w => g ((1 - w) / 2)
      have hh_diff : Differentiable ℂ h :=
        hg_diff.comp (((differentiable_const (1 : ℂ)).sub differentiable_id).div_const 2)
      have hh_bd : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖h w‖ ≤ 1 := fun w hw => by
        have hre_le : w.re ≤ 1 := le_trans (Complex.re_le_norm w) hw
        have hre_ge : -1 ≤ w.re := by
          have := Complex.abs_re_le_norm w
          rw [abs_le] at this
          linarith
        apply hg_le_one
        · simp; linarith
        · simp; linarith
      have hh1 : h 1 = 1 := by simp [h, hg0]
      have hhd : (deriv h 1).re = 0 := by
        have hlin : HasDerivAt (fun w : ℂ => (1 - w) / 2) (-(1 / 2 : ℂ)) 1 := by
          have h1 := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))).div_const (2 : ℂ)
          have heq : ((0 - 1) / 2 : ℂ) = -(1 / 2) := by ring
          rw [heq] at h1
          exact h1
        have hcomp : HasDerivAt h (deriv g 0 * -(1 / 2 : ℂ)) 1 := by
          have h0 : ((1 : ℂ) - 1) / 2 = 0 := by norm_num
          have hg0d : HasDerivAt g (deriv g 0) (((1 : ℂ) - 1) / 2) := by
            rw [h0]; exact (hg_diff 0).hasDerivAt
          exact hg0d.comp 1 hlin
        rw [hcomp.deriv]
        have hhalf_re : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
        have hhalf_im : (-(1 / 2 : ℂ)).im = 0 := by norm_num
        rw [Complex.mul_re, hhalf_re, hhalf_im, hg_deriv_re, hΔD0]
        ring
      have hh_neg1 : h (-1) = 1 := c217_schwarz_boundary_rigidity h hh_diff hh_bd hh1 hhd
      have hg1 : g 1 = 1 := by
        have : ((1 : ℂ) - (-1)) / 2 = 1 := by norm_num
        simpa [h, this] using hh_neg1
      have hF0_ge : 1 ≤ s7cUhlmannFid ρ (rotatedPetzMap K σ hσ.1 hNσ.1 0 Nρ) hρ (hRot_dm 0) := by
        have hr0 := hright 0
        simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_div, hg1, norm_one] at hr0
        exact hr0
      refine ⟨0, ?_⟩
      have hfrob := s7c_frob_le_one_sub_uhlmann_sq ρ (rotatedPetzMap K σ hσ.1 hNσ.1 0 Nρ) hρ (hRot_dm 0)
      rw [hΔD0]
      nlinarith [s7c_uhlmannFid_nonneg ρ (rotatedPetzMap K σ hσ.1 hNσ.1 0 Nρ) hρ (hRot_dm 0)]


lemma s7c_inv_sqrt2_sq_c : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast; norm_num

lemma s7c_phaseFlip_cptp : aqecIsCPTP aqecPhaseFlipKraus := by
  unfold aqecIsCPTP
  ext i j
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [aqecPhaseFlipKraus]
  · linear_combination (2 : ℂ) * s7c_inv_sqrt2_sq_c
  · linear_combination (2 : ℂ) * s7c_inv_sqrt2_sq_c + (-((Real.sqrt 2 : ℂ)⁻¹) ^ 2) * Complex.I_sq

lemma s7c_phaseFlip_apply_diag34 :
    aqecKrausApply aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) =
      Matrix.diagonal (fun _ : Fin 2 => (((1 / 2 : ℝ) : ℝ) : ℂ)) := by
  have h2 := s7c_inv_sqrt2_sq_c
  have hI := Complex.I_sq
  ext i j
  simp only [aqecKrausApply, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [aqecPhaseFlipKraus, aqecDiagRef]
  · linear_combination (1 : ℂ) * h2
  · linear_combination (1 : ℂ) * h2 + (-(1 / 4 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2) * hI

lemma s7c_phaseFlip_apply_coh1 :
    aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1) =
      !![((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ) * (1 - Complex.I);
         ((1 / 4 : ℝ) : ℂ) * (1 + Complex.I), ((1 / 2 : ℝ) : ℂ)] := by
  have h2 := s7c_inv_sqrt2_sq_c
  have hI := Complex.I_sq
  ext i j
  simp only [aqecKrausApply, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [aqecPhaseFlipKraus, aqecCohState]
  · linear_combination (1 : ℂ) * h2
  · linear_combination ((1 / 2 : ℂ) * (1 - Complex.I)) * h2
  · linear_combination ((1 / 2 : ℂ) * (1 + Complex.I)) * h2
  · linear_combination (1 : ℂ) * h2 + (-(1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2) * hI

lemma s7c_phaseFlip_adjoint_apply_coh1 :
    aqecKrausAdjoint aqecPhaseFlipKraus (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1)) =
      !![((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ) * (1 + Complex.I);
         ((1 / 4 : ℝ) : ℂ) * (1 - Complex.I), ((1 / 2 : ℝ) : ℂ)] := by
  rw [s7c_phaseFlip_apply_coh1]
  have h2 := s7c_inv_sqrt2_sq_c
  have hI := Complex.I_sq
  ext i j
  simp only [aqecKrausAdjoint, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [aqecPhaseFlipKraus]
  · linear_combination (1 : ℂ) * h2
  · linear_combination ((1 / 2 : ℂ) * (1 + Complex.I)) * h2 + (-(1 / 4 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2) * hI
  · linear_combination ((1 / 2 : ℂ) * (1 - Complex.I)) * h2 + (-(1 / 4 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2) * hI
  · linear_combination (1 : ℂ) * h2 + (-(1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2) * hI

lemma s7c_t68_dephase_comp_witness :
    ∀ (r q p : ℝ), 0 < r → r ≤ 1 → 0 < q → q < 1 → q ≠ 1 / 2 → 0 < p → p < 1 →
      aqecFrobDistSq
        (aqecCompChannel (aqecDephaseKraus p) (aqecCohState r))
        (aqecCompChannel (aqecDephaseKraus p) (aqecDiagRef q)) =
          (1 / 2 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 ∧
      0 < (1 / 2 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 := by
  intro r q p _hr0 _hr1 _hq0 _hq1 hqne hp0 hp1
  set a : ℝ := Real.sqrt (1 - p / 2)
  set b : ℝ := Real.sqrt (p / 2)
  have h1p : 0 ≤ 1 - p / 2 := by linarith
  have hp2 : 0 ≤ p / 2 := by linarith
  have ha2 : a ^ 2 = 1 - p / 2 := Real.sq_sqrt h1p
  have hb2 : b ^ 2 = p / 2 := Real.sq_sqrt hp2
  have hb_eq : (b : ℂ) = (Real.sqrt p : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
    dsimp only [b]; rw [Real.sqrt_div (le_of_lt hp0)]; push_cast; ring
  have hdiff : aqecCompChannel (aqecDephaseKraus p) (aqecCohState r) -
      aqecCompChannel (aqecDephaseKraus p) (aqecDiagRef q) =
      !![0, (-(a * b * (2 * q - 1)) : ℂ);
         (-(a * b * (2 * q - 1)) : ℂ), 0] := by
    ext i j
    simp only [Matrix.sub_apply, aqecCompChannel, Matrix.of_apply, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [aqecDephaseKraus, aqecCohState, aqecDiagRef]
    · ring
    · rw [hb_eq]; dsimp only [a]; push_cast; ring
    · rw [hb_eq]; dsimp only [a]; push_cast; ring
    · ring
  refine ⟨?_, ?_⟩
  · have hrew : aqecFrobDistSq (aqecCompChannel (aqecDephaseKraus p) (aqecCohState r))
        (aqecCompChannel (aqecDephaseKraus p) (aqecDiagRef q)) =
        ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq
          ((aqecCompChannel (aqecDephaseKraus p) (aqecCohState r) -
            aqecCompChannel (aqecDephaseKraus p) (aqecDiagRef q)) i j) := rfl
    rw [hrew, hdiff]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Complex.normSq_zero, zero_add, add_zero]
    have hnorm : Complex.normSq (-(a * b * (2 * q - 1)) : ℂ) = (a * b * (2 * q - 1)) ^ 2 := by
      have : (-(a * b * (2 * q - 1)) : ℂ) = ((-(a * b * (2 * q - 1)) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.normSq_ofReal]
      ring
    rw [hnorm]
    have hsq : (a * b * (2 * q - 1)) ^ 2 = a ^ 2 * b ^ 2 * (2 * q - 1) ^ 2 := by ring
    rw [hsq, ha2, hb2]
    ring
  · have hq2 : 0 < (2 * q - 1) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hqne; linarith)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hp0) (by linarith)) hq2


-- =============================================================================
-- Stage VII-C Closing Assembly: target_67, target_68, target_69, target_70
-- =============================================================================

lemma s7c_petzMatPowComplex_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℝ) :
    petzMatPowComplex A hA a b = petzMatPowComplex B hB a b := by
  subst hAB; rfl

lemma s7c_t67_phase_flip_witness :
    aqecIsCPTP aqecPhaseFlipKraus ∧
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
        (aqecCohState 1 * R0).trace.re < (aqecCohState 1 * Rt).trace.re := by
  refine ⟨s7c_phaseFlip_cptp, c34_noncomm 1 (3 / 4) (by norm_num) (by norm_num), ?_⟩
  have hσ : (aqecDiagRef (3 / 4)).IsHermitian := c35_diag_hermitian (3 / 4)
  have hNσ : (aqecKrausApply aqecPhaseFlipKraus (aqecDiagRef (3 / 4))).IsHermitian :=
    c21_kraus_hermitian aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ
  refine ⟨hσ, hNσ, ?_⟩
  -- Compute rotatedPetzMap at arbitrary t : ℝ
  let f : ℝ → ℂ := fun t =>
    ((1 / 2 : ℝ) : ℂ) * (1 + Complex.I) *
      (Complex.exp ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (3 / 4 : ℝ) : ℂ)) *
        Complex.exp ((((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
          (Real.log (1 / 4 : ℝ) : ℂ)))
  have hR_entries : ∀ t : ℝ,
      let M := rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ t
        (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))
      M 0 0 = ((3 / 4 : ℝ) : ℂ) ∧ M 0 1 = f t ∧ M 1 0 = star (f t) ∧ M 1 1 = ((1 / 4 : ℝ) : ℂ) := by
    intro t
    dsimp only [rotatedPetzMap]
    -- Rewrite petzMatPowComplex of aqecDiagRef (3/4) and aqecKrausApply aqecPhaseFlipKraus (aqecDiagRef (3/4))
    let dσ : Fin 2 → ℝ := ![(3 / 4 : ℝ), (1 / 4 : ℝ)]
    have hσ_eq : aqecDiagRef (3 / 4) = Matrix.diagonal (fun i => (dσ i : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [aqecDiagRef, dσ] <;> norm_num
    have hDσ : (Matrix.diagonal (fun i => (dσ i : ℂ))).IsHermitian := hσ_eq ▸ hσ
    let dN : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
    have hN_eq : aqecKrausApply aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) =
        Matrix.diagonal (fun i => (dN i : ℂ)) := s7c_phaseFlip_apply_diag34
    have hDN : (Matrix.diagonal (fun i => (dN i : ℂ))).IsHermitian := hN_eq ▸ hNσ
    have hsL : petzMatPowComplex (aqecDiagRef (3 / 4)) hσ (1 / 2) t =
        Matrix.diagonal (fun i =>
          if 0 < dσ i then
            Complex.exp ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (dσ i) : ℂ))
          else 0) := by
      rw [s7c_petzMatPowComplex_congr hσ_eq hσ hDσ, c225_petzMatPowComplex_diagonal dσ hDσ]
    have hsR : petzMatPowComplex (aqecDiagRef (3 / 4)) hσ (1 / 2) (-t) =
        Matrix.diagonal (fun i =>
          if 0 < dσ i then
            Complex.exp ((((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (dσ i) : ℂ))
          else 0) := by
      rw [s7c_petzMatPowComplex_congr hσ_eq hσ hDσ, c225_petzMatPowComplex_diagonal dσ hDσ]
    -- Scalar diagonal powers of N(σ) = (1/2) • 1
    set cL : ℂ := Complex.exp (((-(1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (1 / 2 : ℝ) : ℂ))
    set cR : ℂ := Complex.exp (((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 / 2 : ℝ) : ℂ))
    have hcLR : cL * cR = (2 : ℂ) := by
      dsimp only [cL, cR]
      rw [← Complex.exp_add]
      have hexp : (((-(1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (1 / 2 : ℝ) : ℂ)) +
          (((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 / 2 : ℝ) : ℂ)) =
          ((-Real.log (1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num)]
      push_cast; norm_num
    have hinvL : petzMatPowComplex (aqecKrausApply aqecPhaseFlipKraus (aqecDiagRef (3 / 4))) hNσ (-(1 / 2)) (-t) =
        cL • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [s7c_petzMatPowComplex_congr hN_eq hNσ hDN, c225_petzMatPowComplex_diagonal dN hDN]
      ext i j; fin_cases i <;> fin_cases j <;> simp [dN, cL]
    have hinvR : petzMatPowComplex (aqecKrausApply aqecPhaseFlipKraus (aqecDiagRef (3 / 4))) hNσ (-(1 / 2)) t =
        cR • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [s7c_petzMatPowComplex_congr hN_eq hNσ hDN, c225_petzMatPowComplex_diagonal dN hDN]
      ext i j; fin_cases i <;> fin_cases j <;> simp [dN, cR]
    rw [hsL, hsR, hinvL, hinvR]
    -- Pull scalars cL, cR out of aqecKrausAdjoint
    have hmid : aqecKrausAdjoint aqecPhaseFlipKraus
        ((cL • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1) *
          (cR • (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
        (2 : ℂ) • aqecKrausAdjoint aqecPhaseFlipKraus (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        mul_comm cR cL, hcLR]
      unfold aqecKrausAdjoint
      simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [hmid, s7c_phaseFlip_adjoint_apply_coh1]
    -- Now evaluate the 4 entries of diag(a0, a1) * (2 • !![1/2, (1+I)/4; (1-I)/4, 1/2]) * diag(b0, b1)
    set a0 : ℂ := Complex.exp ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (3 / 4 : ℝ) : ℂ))
    set a1 : ℂ := Complex.exp ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 / 4 : ℝ) : ℂ))
    set b0 : ℂ := Complex.exp ((((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (3 / 4 : ℝ) : ℂ))
    set b1 : ℂ := Complex.exp ((((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (1 / 4 : ℝ) : ℂ))
    have hsL' : petzMatPowComplex (aqecDiagRef (3 / 4)) hσ (1 / 2) t = Matrix.diagonal ![a0, a1] := by
      rw [hsL]; congr 1; funext i; fin_cases i
      · simp [dσ, a0]
      · simp [dσ, a1]
    have hsR' : petzMatPowComplex (aqecDiagRef (3 / 4)) hσ (1 / 2) (-t) = Matrix.diagonal ![b0, b1] := by
      rw [hsR]; congr 1; funext i; fin_cases i
      · simp [dσ, b0]
      · simp [dσ, b1]
    have h34_mul : a0 * b0 = ((3 / 4 : ℝ) : ℂ) := by
      dsimp only [a0, b0]
      rw [← Complex.exp_add]
      have : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (3 / 4 : ℝ) : ℂ) +
          (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (3 / 4 : ℝ) : ℂ) =
          (Real.log (3 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    have h14_mul : a1 * b1 = ((1 / 4 : ℝ) : ℂ) := by
      dsimp only [a1, b1]
      rw [← Complex.exp_add]
      have : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 / 4 : ℝ) : ℂ) +
          (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (1 / 4 : ℝ) : ℂ) =
          (Real.log (1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    have hstar_f : star (f t) = ((1 / 2 : ℝ) : ℂ) * (1 - Complex.I) * (a1 * b0) := by
      dsimp only [f, a1, b0]
      rw [star_mul', star_mul', star_mul', c224_cexp_pow_conj, c224_cexp_pow_conj, neg_neg]
      simp only [star_add, star_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hf_eq : f t = ((1 / 2 : ℝ) : ℂ) * (1 + Complex.I) * (a0 * b1) := rfl
    rw [← hsL, ← hsR, hsL', hsR']
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp; push_cast at h34_mul; linear_combination (1 : ℂ) * h34_mul
    · rw [hf_eq]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp; ring
    · rw [hstar_f]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp; push_cast at h14_mul; linear_combination (1 : ℂ) * h14_mul
  have hoff := c224_witness_offdiag_eval
  dsimp only at hoff
  have hz := c224_witness_z0_zstar_eval
  dsimp only at hz
  have hgain := c224_phase_flip_strict_gain_bounds
  have hR0_e := hR_entries 0
  have hRt_e := hR_entries (-Real.pi / (4 * Real.log 3))
  have hcoh : aqecCohState 1 0 0 = ((1 / 2 : ℝ) : ℂ) ∧ aqecCohState 1 0 1 = ((1 / 2 : ℝ) : ℂ) ∧
      aqecCohState 1 1 0 = ((1 / 2 : ℝ) : ℂ) ∧ aqecCohState 1 1 1 = ((1 / 2 : ℝ) : ℂ) := by
    simp [aqecCohState]
  have h0_eval := c224_witness_2x2_frob_and_fidelity _ (aqecCohState 1) (f 0)
    hR0_e.1 hR0_e.2.1 hR0_e.2.2.1 hR0_e.2.2.2 hcoh.1 hcoh.2.1 hcoh.2.2.1 hcoh.2.2.2
  have ht_eval := c224_witness_2x2_frob_and_fidelity _ (aqecCohState 1) (f (-Real.pi / (4 * Real.log 3)))
    hRt_e.1 hRt_e.2.1 hRt_e.2.2.1 hRt_e.2.2.2 hcoh.1 hcoh.2.1 hcoh.2.2.1 hcoh.2.2.2
  have hf0_eq : f 0 = ((Real.sqrt 3 / 8 : ℝ) : ℂ) * (1 + Complex.I) := hoff.1
  have hft_eq : f (-Real.pi / (4 * Real.log 3)) = ((Real.sqrt 6 / 8 : ℝ) : ℂ) := hoff.2
  rw [hf0_eq] at h0_eval
  rw [hft_eq] at ht_eval
  have hfrob0 : aqecFrobDistSq
      (rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ 0
        (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))) (aqecCohState 1) =
      (13 / 16 : ℝ) - Real.sqrt 3 / 4 := by
    rw [c225_frob_distSq_eq_sum, h0_eval.1, hz.1]
  have hfrob_t : aqecFrobDistSq
      (rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ
        (-Real.pi / (4 * Real.log 3))
        (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))) (aqecCohState 1) =
      (13 / 16 : ℝ) - Real.sqrt 6 / 4 := by
    rw [c225_frob_distSq_eq_sum, ht_eval.1, hz.2.2.1]
  have hfid0 : (aqecCohState 1 *
      rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ 0
        (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))).trace.re =
      (1 / 2 : ℝ) + Real.sqrt 3 / 8 := by
    rw [h0_eval.2, hz.2.1]
  have hfid_t : (aqecCohState 1 *
      rotatedPetzMap aqecPhaseFlipKraus (aqecDiagRef (3 / 4)) hσ hNσ
        (-Real.pi / (4 * Real.log 3))
        (aqecKrausApply aqecPhaseFlipKraus (aqecCohState 1))).trace.re =
      (1 / 2 : ℝ) + Real.sqrt 6 / 8 := by
    rw [ht_eval.2, hz.2.2.2]
  exact ⟨hfrob0, hfrob_t, by rw [hfrob0, hfrob_t]; exact hgain.1,
    hfid0, hfid_t, by rw [hfid0, hfid_t]; exact hgain.2.1⟩

theorem target_67 :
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
  refine ⟨c225_t67_p1_rotated_petz, c225_t67_p1b_isometry_recovery, ?_,
    c225_t67_p2_pure_state_frob_chain, s7c_t67_phase_flip_witness⟩
  intro n m ι _ _ _ _ _ _ k w ts K σ hw0 hw1 hK hσ hσPos hNσ hNσPos
  have h := c225_t67_p2a_universal_mixture w ts K σ hw0 hw1 hK hσ hσPos hNσ hNσPos
  exact ⟨h.1, h.2.1, h.2.2.1, fun ρ X => h.2.2.2.2.2 X ρ⟩

lemma s7c_frobNorm_add_le {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    Real.sqrt (aqecFrobNormSq (A + B)) ≤ Real.sqrt (aqecFrobNormSq A) + Real.sqrt (aqecFrobNormSq B) := by
  have hA : 0 ≤ aqecFrobNormSq A := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hB : 0 ≤ aqecFrobNormSq B := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hAB : 0 ≤ aqecFrobNormSq (A + B) := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hsq : (Real.sqrt (aqecFrobNormSq (A + B))) ^ 2 ≤
      (Real.sqrt (aqecFrobNormSq A) + Real.sqrt (aqecFrobNormSq B)) ^ 2 := by
    rw [Real.sq_sqrt hAB]
    have hrhs : (Real.sqrt (aqecFrobNormSq A) + Real.sqrt (aqecFrobNormSq B)) ^ 2 =
        aqecFrobNormSq A + aqecFrobNormSq B + 2 * (Real.sqrt (aqecFrobNormSq A) * Real.sqrt (aqecFrobNormSq B)) := by
      have : (Real.sqrt (aqecFrobNormSq A) + Real.sqrt (aqecFrobNormSq B)) ^ 2 =
          (Real.sqrt (aqecFrobNormSq A)) ^ 2 + (Real.sqrt (aqecFrobNormSq B)) ^ 2 +
            2 * (Real.sqrt (aqecFrobNormSq A) * Real.sqrt (aqecFrobNormSq B)) := by ring
      rw [this, Real.sq_sqrt hA, Real.sq_sqrt hB]
    rw [hrhs]
    have hexp : aqecFrobNormSq (A + B) = aqecFrobNormSq A + aqecFrobNormSq B +
        2 * (∑ i : m, ∑ j : m, (star (A i j) * B i j).re) := by
      unfold aqecFrobNormSq
      have hpt : ∀ i j : m, Complex.normSq ((A + B) i j) =
          Complex.normSq (A i j) + Complex.normSq (B i j) + 2 * (star (A i j) * B i j).re := fun i j => by
        simp only [Matrix.add_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    have hcs : (∑ i : m, ∑ j : m, (star (A i j) * B i j).re) ≤
        Real.sqrt (aqecFrobNormSq A) * Real.sqrt (aqecFrobNormSq B) := by
      have hcs1 := s7c_complex_cauchy_schwarz (fun p : m × m => A p.1 p.2) (fun p : m × m => B p.1 p.2)
      have hre : (∑ i : m, ∑ j : m, (star (A i j) * B i j).re) =
          (∑ p : m × m, star (A p.1 p.2) * B p.1 p.2).re := by
        rw [Fintype.sum_prod_type, Complex.re_sum]
        refine Finset.sum_congr rfl (fun i _ => (Complex.re_sum _ _).symm)
      have hre_sq : ((∑ p : m × m, star (A p.1 p.2) * B p.1 p.2).re) ^ 2 ≤
          Complex.normSq (∑ p : m × m, star (A p.1 p.2) * B p.1 p.2) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (∑ p : m × m, star (A p.1 p.2) * B p.1 p.2).im]
      have hA' : ∑ p : m × m, Complex.normSq (A p.1 p.2) = aqecFrobNormSq A := by
        rw [Fintype.sum_prod_type]; rfl
      have hB' : ∑ p : m × m, Complex.normSq (B p.1 p.2) = aqecFrobNormSq B := by
        rw [Fintype.sum_prod_type]; rfl
      rw [hre]
      have hsq2 : ((∑ p : m × m, star (A p.1 p.2) * B p.1 p.2).re) ^ 2 ≤
          (Real.sqrt (aqecFrobNormSq A) * Real.sqrt (aqecFrobNormSq B)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, ← hA', ← hB']
        exact le_trans hre_sq hcs1
      exact le_of_sq_le_sq hsq2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma s7c_frobNorm_sum_le {m α : Type*} [Fintype m] (s : Finset α) (f : α → Matrix m m ℂ) :
    Real.sqrt (aqecFrobNormSq (∑ a ∈ s, f a)) ≤ ∑ a ∈ s, Real.sqrt (aqecFrobNormSq (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aqecFrobNormSq]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [s7c_frobNorm_add_le (f a) (∑ x ∈ s, f x)]

lemma s7c_beny_oreshkov_bound :
    ∀ {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
      (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (c : ι → ℝ),
      aqecIsCodeProj P → aqecIsCPTP K → (∀ a : ι, 0 < c a) →
      let lam : ι → ι → ℂ := fun x y => if x = y then (c x : ℂ) else 0
      ∀ ρ : Matrix m m ℂ, P * ρ * P = ρ →
        ∑ a : ι, c a = 1 →
          aqecFrobNormSq (klRecoveryMap K P c (aqecKrausApply K ρ) - ρ) ≤
            (∑ a : ι, ∑ b : ι, (c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b)) ^ 2 *
              aqecFrobNormSq ρ := by
  intro m ι _ _ _ _ K P c hP hK hcpos lam ρ hρP hcsum
  have hPh : P.conjTranspose = P := hP.1
  have hPP : P * P = P := hP.2.1
  have hsumB : ∑ a : ι, klDefect K P lam a a = 0 := by
    have h1 : ∀ a : ι, klDefect K P lam a a = P * ((K a).conjTranspose * K a) * P - (c a : ℂ) • P := by
      intro a; simp [klDefect, klGram, lam, Matrix.mul_assoc]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_smul]
    have hK' : ∑ a : ι, (K a).conjTranspose * K a = 1 := hK
    have hcsum' : ∑ a : ι, (c a : ℂ) = 1 := by exact_mod_cast hcsum
    rw [hK', hcsum', Matrix.mul_one, one_smul, hPP, sub_self]
  have hres : klRecoveryMap K P c (aqecKrausApply K ρ) - ρ =
      ∑ a : ι, ∑ b : ι, (((c a)⁻¹ : ℝ) : ℂ) • (klDefect K P lam a b * ρ * klDefect K P lam b a) := by
    have hrec : klRecoveryMap K P c (aqecKrausApply K ρ) =
        ∑ a : ι, ∑ b : ι, (((c a)⁻¹ : ℝ) : ℂ) • (klGram K P a b * ρ * klGram K P b a) := by
      unfold klRecoveryMap aqecKrausApply
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hinner : P * (K a).conjTranspose * (∑ b : ι, K b * ρ * (K b).conjTranspose) * K a * P =
          ∑ b : ι, klGram K P a b * ρ * klGram K P b a := by
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        calc P * (K a).conjTranspose * (K b * ρ * (K b).conjTranspose) * K a * P
            = P * (K a).conjTranspose * (K b * (P * ρ * P) * (K b).conjTranspose) * K a * P := by
                rw [hρP]
          _ = klGram K P a b * ρ * klGram K P b a := by
                unfold klGram; simp only [Matrix.mul_assoc]
      rw [hinner, Finset.smul_sum]
    have hsplit : ∀ a b : ι, klGram K P a b = klDefect K P lam a b + lam a b • P := fun a b => by
      simp [klDefect]
    have hPρ : P * ρ = ρ := by
      calc P * ρ = P * (P * ρ * P) := by rw [hρP]
        _ = (P * P) * ρ * P := by simp only [Matrix.mul_assoc]
        _ = P * ρ * P := by rw [hPP]
        _ = ρ := hρP
    have hρP' : ρ * P = ρ := by
      calc ρ * P = (P * ρ * P) * P := by rw [hρP]
        _ = P * ρ * (P * P) := by simp only [Matrix.mul_assoc]
        _ = P * ρ * P := by rw [hPP]
        _ = ρ := hρP
    have hterm : ∀ a b : ι,
        klGram K P a b * ρ * klGram K P b a =
          klDefect K P lam a b * ρ * klDefect K P lam b a +
            lam b a • (klDefect K P lam a b * ρ) +
            lam a b • (ρ * klDefect K P lam b a) +
            (lam a b * lam b a) • ρ := by
      intro a b
      rw [hsplit a b, hsplit b a]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc, hPρ, hρP', smul_add, smul_smul, mul_comm (lam b a) (lam a b)]
      abel
    rw [hrec]
    simp_rw [hterm, smul_add, Finset.sum_add_distrib]
    -- Simplify the 3 extra double sums
    have hS2 : ∑ a : ι, ∑ b : ι, (((c a)⁻¹ : ℝ) : ℂ) • (lam b a • (klDefect K P lam a b * ρ)) = 0 := by
      have h1 : ∀ a : ι, ∑ b : ι, (((c a)⁻¹ : ℝ) : ℂ) • (lam b a • (klDefect K P lam a b * ρ)) =
          klDefect K P lam a a * ρ := fun a => by
        rw [Finset.sum_eq_single a]
        · simp only [lam, ↓reduceIte, smul_smul]
          have hne : (c a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hcpos a)
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (hcpos a)), Complex.ofReal_one, one_smul]
        · intro b _ hba; simp [lam, hba]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      simp_rw [h1, ← Finset.sum_mul, hsumB, Matrix.zero_mul]
    have hS3 : ∑ a : ι, ∑ b : ι, (((c a)⁻¹ : ℝ) : ℂ) • (lam a b • (ρ * klDefect K P lam b a)) = 0 := by
      have h1 : ∀ a : ι, ∑ b : ι, (((c a)⁻¹ : ℝ) : ℂ) • (lam a b • (ρ * klDefect K P lam b a)) =
          ρ * klDefect K P lam a a := fun a => by
        rw [Finset.sum_eq_single a]
        · simp only [lam, ↓reduceIte, smul_smul]
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (hcpos a)), Complex.ofReal_one, one_smul]
        · intro b _ hba; simp [lam, Ne.symm hba]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      simp_rw [h1, ← Finset.mul_sum, hsumB, Matrix.mul_zero]
    have hS4 : ∑ a : ι, ∑ b : ι, (((c a)⁻¹ : ℝ) : ℂ) • ((lam a b * lam b a) • ρ) = ρ := by
      have h1 : ∀ a : ι, ∑ b : ι, (((c a)⁻¹ : ℝ) : ℂ) • ((lam a b * lam b a) • ρ) = (c a : ℂ) • ρ := fun a => by
        rw [Finset.sum_eq_single a]
        · simp only [lam, ↓reduceIte, smul_smul]
          have : (((c a)⁻¹ : ℝ) : ℂ) * ((c a : ℂ) * (c a : ℂ)) = (c a : ℂ) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (hcpos a)),
              Complex.ofReal_one, one_mul]
          rw [this]
        · intro b _ hba; simp [lam, hba]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      simp_rw [h1, ← Finset.sum_smul]
      have hcsum' : ∑ a : ι, (c a : ℂ) = 1 := by exact_mod_cast hcsum
      rw [hcsum', one_smul]
    rw [hS2, hS3, hS4]
    abel
  -- Bound √(aqecFrobNormSq (res)) ≤ (∑ a, ∑ b, (c a)⁻¹ * aqecFrobNormSq (B a b)) * √(aqecFrobNormSq ρ)
  have hB_adj : ∀ a b : ι, (klDefect K P lam a b).conjTranspose = klDefect K P lam b a := by
    intro a b
    unfold klDefect klGram
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh]
    have hlam : star (lam a b) = lam b a := by
      dsimp only [lam]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
    rw [hlam]
    simp only [Matrix.mul_assoc]
  have hB_frob_symm : ∀ a b : ι, aqecFrobNormSq (klDefect K P lam b a) = aqecFrobNormSq (klDefect K P lam a b) := by
    intro a b
    rw [← hB_adj a b]
    unfold aqecFrobNormSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  have hnorm_le : Real.sqrt (aqecFrobNormSq (klRecoveryMap K P c (aqecKrausApply K ρ) - ρ)) ≤
      (∑ a : ι, ∑ b : ι, (c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b)) * Real.sqrt (aqecFrobNormSq ρ) := by
    rw [hres, Finset.sum_mul]
    refine le_trans (s7c_frobNorm_sum_le Finset.univ _) (Finset.sum_le_sum (fun a _ => ?_))
    rw [Finset.sum_mul]
    refine le_trans (s7c_frobNorm_sum_le Finset.univ _) (Finset.sum_le_sum (fun b _ => ?_))
    -- Bound √(aqecFrobNormSq ((c a)⁻¹ • (B a b * ρ * B b a)))
    have hsmul : aqecFrobNormSq ((((c a)⁻¹ : ℝ) : ℂ) • (klDefect K P lam a b * ρ * klDefect K P lam b a)) =
        ((c a)⁻¹) ^ 2 * aqecFrobNormSq (klDefect K P lam a b * ρ * klDefect K P lam b a) := by
      unfold aqecFrobNormSq
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← sq,
        ← Finset.mul_sum]
    have hsub1 : aqecFrobNormSq (klDefect K P lam a b * ρ * klDefect K P lam b a) ≤
        aqecFrobNormSq (klDefect K P lam a b * ρ) * aqecFrobNormSq (klDefect K P lam b a) :=
      c224_hilbert_schmidt_submul (klDefect K P lam a b * ρ) (klDefect K P lam b a)
    have hsub2 : aqecFrobNormSq (klDefect K P lam a b * ρ) ≤
        aqecFrobNormSq (klDefect K P lam a b) * aqecFrobNormSq ρ :=
      c224_hilbert_schmidt_submul (klDefect K P lam a b) ρ
    have hsub : aqecFrobNormSq (klDefect K P lam a b * ρ * klDefect K P lam b a) ≤
        (aqecFrobNormSq (klDefect K P lam a b)) ^ 2 * aqecFrobNormSq ρ := by
      rw [hB_frob_symm a b] at hsub1
      have hnn := aqec58_frobSq_nonneg (klDefect K P lam a b)
      calc aqecFrobNormSq (klDefect K P lam a b * ρ * klDefect K P lam b a)
          ≤ aqecFrobNormSq (klDefect K P lam a b * ρ) * aqecFrobNormSq (klDefect K P lam a b) := hsub1
        _ ≤ (aqecFrobNormSq (klDefect K P lam a b) * aqecFrobNormSq ρ) * aqecFrobNormSq (klDefect K P lam a b) :=
            mul_le_mul_of_nonneg_right hsub2 hnn
        _ = (aqecFrobNormSq (klDefect K P lam a b)) ^ 2 * aqecFrobNormSq ρ := by ring
    rw [hsmul]
    have hc_inv_nn : 0 ≤ (c a)⁻¹ := inv_nonneg.mpr (le_of_lt (hcpos a))
    have hB_nn : 0 ≤ aqecFrobNormSq (klDefect K P lam a b) := aqec58_frobSq_nonneg _
    have hρ_nn : 0 ≤ aqecFrobNormSq ρ := aqec58_frobSq_nonneg ρ
    calc Real.sqrt (((c a)⁻¹) ^ 2 * aqecFrobNormSq (klDefect K P lam a b * ρ * klDefect K P lam b a))
        ≤ Real.sqrt (((c a)⁻¹) ^ 2 * ((aqecFrobNormSq (klDefect K P lam a b)) ^ 2 * aqecFrobNormSq ρ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsub (sq_nonneg _))
      _ = Real.sqrt (((c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b)) ^ 2 * aqecFrobNormSq ρ) := by
          congr 1; ring
      _ = Real.sqrt (((c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b)) ^ 2) * Real.sqrt (aqecFrobNormSq ρ) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b) * Real.sqrt (aqecFrobNormSq ρ) := by
          rw [Real.sqrt_sq (mul_nonneg hc_inv_nn hB_nn)]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_le 2
  rw [Real.sq_sqrt (aqec58_frobSq_nonneg _), mul_pow, Real.sq_sqrt (aqec58_frobSq_nonneg ρ)] at hsq
  exact hsq

lemma s7c_t68_p3_tradeoff :
    ∀ {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
      (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (c : ι → ℝ) (c₀ : ℝ),
      aqecIsCodeProj P → aqecIsCPTP K → 0 < c₀ → (∀ a : ι, c₀ ≤ c a) → (∑ a : ι, c a = 1) →
      let lam : ι → ι → ℂ := fun x y => if x = y then (c x : ℂ) else 0
      let D_KL : ℝ := ∑ a : ι, ∑ b : ι, aqecFrobNormSq (klDefect K P lam a b)
      ∀ ρ : Matrix m m ℂ, P * ρ * P = ρ →
        aqecFrobDistSq (aqecCompChannel K ρ) (ρ.trace • Matrix.of fun a b => lam b a) ≤
          D_KL * aqecFrobNormSq ρ ∧
        aqecFrobNormSq (klRecoveryMap K P c (aqecKrausApply K ρ) - ρ) ≤
          (c₀⁻¹ * D_KL) ^ 2 * aqecFrobNormSq ρ := by
  intro m ι _ _ _ _ K P c c₀ hP hK hc0 hca hcsum lam D_KL ρ hρP
  have hcpos : ∀ a : ι, 0 < c a := fun a => lt_of_lt_of_le hc0 (hca a)
  have hleak := (c225_t68_p2_kl_leakage K P lam hP hK).1 ρ hρP
  have hbo := s7c_beny_oreshkov_bound K P c hP hK hcpos ρ hρP hcsum
  refine ⟨hleak.2, ?_⟩
  have hsum_le : ∑ a : ι, ∑ b : ι, (c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b) ≤ c₀⁻¹ * D_KL := by
    dsimp only [D_KL]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    have hinv : (c a)⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc0 (hca a)
    exact mul_le_mul_of_nonneg_right hinv (aqec58_frobSq_nonneg _)
  have hsum_nn : 0 ≤ ∑ a : ι, ∑ b : ι, (c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b) :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      mul_nonneg (inv_nonneg.mpr (le_of_lt (hcpos a))) (aqec58_frobSq_nonneg _)))
  have hsq_le : (∑ a : ι, ∑ b : ι, (c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b)) ^ 2 ≤
      (c₀⁻¹ * D_KL) ^ 2 := pow_le_pow_left₀ hsum_nn hsum_le 2
  exact le_trans hbo (mul_le_mul_of_nonneg_right hsq_le (aqec58_frobSq_nonneg ρ))

lemma s7c_t68_p6_benchmark_50_9 :
    (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 10) < jlmsTotalDefect 1 (3 / 4) (1 / 10) ∧
    (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 5) < jlmsTotalDefect 1 (3 / 4) (1 / 5) ∧
    (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 4) < jlmsTotalDefect 1 (3 / 4) (1 / 4) ∧
    (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (1 / 2) < jlmsTotalDefect 1 (3 / 4) (1 / 2) ∧
    (50 / 9 : ℝ) * jlmsModDefect (3 / 4) (3 / 4) < jlmsTotalDefect 1 (3 / 4) (3 / 4) := by
  have hstep : ∀ p : ℝ, 0 < p → p ≤ 1 →
      (82 / 100 : ℝ) < jlmsCoherenceFrac 1 (3 / 4) p →
      (50 / 9 : ℝ) * jlmsModDefect (3 / 4) p < jlmsTotalDefect 1 (3 / 4) p := by
    intro p hp0 hp1 hfrac
    have htot_pos : 0 < jlmsTotalDefect 1 (3 / 4) p :=
      c49_total_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp0 hp1
    unfold jlmsCoherenceFrac at hfrac
    rw [lt_div_iff₀ htot_pos] at hfrac
    unfold jlmsTotalDefect at hfrac ⊢
    linarith
  have h56 := target_56.2.2.2
  exact ⟨hstep (1 / 10) (by norm_num) (by norm_num) (by linarith [h56.1.2.2.2.2.1]),
    hstep (1 / 5) (by norm_num) (by norm_num) (by linarith [h56.2.1.2.2.2.2.1]),
    hstep (1 / 4) (by norm_num) (by norm_num) (by linarith [h56.2.2.1.2.2.2.2.1]),
    hstep (1 / 2) (by norm_num) (by norm_num) (by linarith [h56.2.2.2.1.2.2.2.2.1]),
    hstep (3 / 4) (by norm_num) (by norm_num) (by linarith [h56.2.2.2.2.2.2.2.2.1])⟩

theorem target_68 :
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
        ∃ (k : ℕ) (w ts : Fin k → ℝ),
          (∀ j : Fin k, 0 ≤ w j) ∧ (∑ j : Fin k, w j = 1) ∧
          (1 / 2 : ℝ) * aqecFrobDistSq
            (universalRotatedPetzMap w ts K σ hσ.1 hNσ.1 (aqecKrausApply K ρ)) ρ ≤
            aqecQRelEntropy ρ σ hρ.1 hσ.1 -
              aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1) := by
  refine ⟨c225_t68_p1_comp_channel, c225_t68_p2_kl_leakage, s7c_t68_p3_tradeoff,
    s7c_t68_dephase_comp_witness,
    fun q p hq1 hq2 hp0 hp1 => (c221_t68_global_two_x_gap q p hq1 hq2 hp0 hp1).2,
    s7c_t68_p6_benchmark_50_9, c221_t68_unbounded_mult_separation,
    fun K ρ σ _hK hσ hσPos hNσ hNσPos => c225_t68_p5_commuting_rigidity K ρ σ hσ hσPos hNσ hNσPos,
    ?_⟩
  intro n m ι _ _ _ _ _ _ K ρ σ hK hρ hσ hρPos hσPos hNρ hNσ hNρPos hNσPos
  obtain ⟨t₀, ht₀⟩ := s7c_mixed_jrsww_pinsker_core K ρ σ hK hρ hσ hρPos hσPos hNρ hNσ hNρPos hNσPos
    (c47_qrel_eq_mod_sub_vn ρ σ hρ.1 hσ.1)
    (c47_qrel_eq_mod_sub_vn (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1)
    (fun t => (c225_t67_p1_rotated_petz K σ hK hσ.1 hσPos hNσ.1 hNσPos t).2.2.2.2.1 _ hNρ)
  exact c225_t68_p6_singleton_of_rotated_petz K ρ σ hρ.1 hσ.1 hNρ.1 hNσ.1 t₀ ht₀

theorem target_69 :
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
  ⟨c225_t69_p1_dispersion, c225_t69_p2_erasure,
   fun q p C₀ V ε _ _ hp0 hp1 hV hε0 hε1 => c225_t69_p3_coherence_sep C₀ V ε q p hV hε0 hε1 hp0 hp1,
   c224_certified_N100_gap, c225_t69_p4_eastin_knill, c225_t69_p5_heisenberg_sql⟩

theorem target_70 :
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
    (∀ {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m m ℂ) (P : Matrix m m ℂ) (c : ι → ℝ),
        aqecIsCodeProj P → aqecIsCPTP K → (∀ a : ι, 0 < c a) →
        let lam : ι → ι → ℂ := fun x y => if x = y then (c x : ℂ) else 0
        ∀ ρ : Matrix m m ℂ, P * ρ * P = ρ →
          ∑ a : ι, c a = 1 →
            aqecFrobNormSq (klRecoveryMap K P c (aqecKrausApply K ρ) - ρ) ≤
              (∑ a : ι, ∑ b : ι, (c a)⁻¹ * aqecFrobNormSq (klDefect K P lam a b)) ^ 2 *
                aqecFrobNormSq ρ) ∧
    (∀ {n m ι : Type}
        [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
        (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ)
        (hK : aqecIsCPTP K) (hσ : σ.IsHermitian) (hσPos : aqecIsFullRankPos σ hσ)
        (hNσ : (aqecKrausApply K σ).IsHermitian)
        (hNσPos : aqecIsFullRankPos (aqecKrausApply K σ) hNσ)
        (t : ℝ),
        aqecIsCPTP (rotatedPetzKraus K σ hσ hNσ t) ∧
        rotatedPetzMap K σ hσ hNσ t (aqecKrausApply K σ) = σ ∧
        (∀ X : Matrix m m ℂ, rotatedPetzMap K σ hσ hNσ 0 X = petzRecoveryMap K σ hσ hNσ X)) ∧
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
    (∀ (p M : ℝ), 0 < p → p ≤ 1 → 0 < M →
        ∃ q : ℝ, 1 / 2 < q ∧ q < 1 ∧
          M * jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
          M * jlmsModDefect q p < jlmsTotalDefect 1 q p) ∧
    (∀ (C V ε : ℝ), 0 < C → 0 < V → 0 < ε → ε < 1 / 2 →
        Filter.Tendsto (fun N : ℕ => aqecSecondOrderRate C V ε N) Filter.atTop (nhds C) ∧
        Filter.Tendsto (fun N : ℕ => aqecConverseRate C V ε N) Filter.atTop (nhds C)) ∧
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
  refine ⟨target_58.1, target_59.1,
    s7c_beny_oreshkov_bound,
    fun K σ hK hσ hσPos hNσ hNσPos t =>
      let h := target_67.1 K σ hK hσ hσPos hNσ hNσPos t
      ⟨h.1, h.2.2.1, h.2.2.2.2.2⟩,
    ?_,
    target_68.2.2.1, target_68.2.2.2.2.2.2.1,
    fun C V ε hC hV hε0 hε1 =>
      let h := target_69.1 C V ε hC hV hε0 hε1
      ⟨h.2.2.1, h.2.2.2.1⟩,
    target_69.2.2.2.1, target_69.2.2.2.2.1, target_69.2.2.2.2.2⟩
  obtain ⟨hσ, hNσ, hw⟩ := target_67.2.2.2.2.2.2
  exact ⟨hσ, hNσ, hw.2.2.1, hw.2.2.2.2.2⟩



lemma qte7_single_angle_jrsww_pinsker :
    ∀ {n m ι : Type}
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
            aqecQRelEntropy (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1 := by
  intro n m ι _ _ _ _ _ _ K ρ σ hK hρ hσ hρPos hσPos hNρ hNσ hNρPos hNσPos
  exact s7c_mixed_jrsww_pinsker_core K ρ σ hK hρ hσ hρPos hσPos hNρ hNσ hNρPos hNσPos
    (c47_qrel_eq_mod_sub_vn ρ σ hρ.1 hσ.1)
    (c47_qrel_eq_mod_sub_vn (aqecKrausApply K ρ) (aqecKrausApply K σ) hNρ.1 hNσ.1)
    (fun t => (c225_t67_p1_rotated_petz K σ hK hσ.1 hσPos hNσ.1 hNσPos t).2.2.2.2.1 _ hNρ)


end QTEQECLimits
