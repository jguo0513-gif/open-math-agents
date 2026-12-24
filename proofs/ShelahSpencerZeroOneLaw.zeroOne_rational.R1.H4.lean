import OMAReductions.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1

/-!
# Step H4: Asymptotic Parameter and Tail Bounds for Pattern Realization

Establishes the quantitative parameter choices (m, k_sf, t_sf, t_bad) and all eight
exponential tail and size inequalities needed in prob_realizePattern_fail_le.
-/

namespace ShelahSpencerStepH4

/-- Auxiliary numeric parameters for `prob_realizePattern_fail_le`. -/
private def patternCk (b E0 : ℕ) : ℕ := 40 * b + 8 * b * E0 + 2 * E0 + 4
private def patternCtb (b E0 v_max : ℕ) : ℕ :=
  12 * E0 * v_max * (Nat.factorial E0 + 1) * (patternCk b E0) ^ (E0 + 1)
private def patternCv (E0 v_max : ℕ) : ℕ :=
  (4 * E0 + 22) * (v_max + 2) + 2 * v_max * v_max + 20
private def patternQ0 (b E0 v_max : ℕ) : ℕ :=
  max (100 * (4 * E0 + 20) * patternCtb b E0 v_max + 100)
    (max (4 * b * patternCv E0 v_max + 100) (4 * E0 + 100))

private noncomputable def patternM (E0 n : ℕ) : ℕ :=
  Nat.ceil (32 * (Real.log (n : ℝ)) ^ (E0 + 2) * Real.exp (3 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)))
private noncomputable def patternKsf (b E0 n : ℕ) : ℕ :=
  Nat.ceil (40 * (b : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) + 8 * b * E0 + 2 * E0 + 2
private noncomputable def patternTsf (b E0 n : ℕ) : ℕ :=
  (2 * E0) * (Nat.factorial E0 * (patternKsf b E0 n - 1) ^ E0 + 1)
private noncomputable def patternTbad (b E0 v_max n : ℕ) : ℕ :=
  patternTsf b E0 n + patternKsf b E0 n * (2 * v_max * patternTsf b E0 n)

private lemma pattern_q_basics {b E0 v_max n : ℕ}
    (hE0_pos : 1 ≤ E0) (hn : Nat.ceil (Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4)) + 10 ≤ n) :
    let L := Real.log (n : ℝ)
    let q := L ^ ((1 : ℝ) / 4)
    (patternQ0 b E0 v_max : ℝ) ≤ q ∧ (100 : ℝ) ≤ q ∧
    q ^ 4 = L ∧ q ^ 5 = L ^ ((5 : ℝ) / 4) ∧
    (n : ℝ) = Real.exp (q ^ 4) ∧
    32 * q ^ (4 * E0 + 8) * Real.exp (3 * q) ≤ (patternM E0 n : ℝ) ∧
    1 ≤ patternM E0 n ∧
    (patternM E0 n : ℝ) ≤ Real.exp ((4 * E0 + 17) * q) := by
  intro L q
  have hQ0_100 : 100 ≤ patternQ0 b E0 v_max := le_trans (by omega) (le_max_left _ _)
  have hn_one : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_one
  have hn_ge_exp : Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4) ≤ (n : ℝ) := by
    have h1 : Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4) ≤ (Nat.ceil (Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4)) ≤ n)
    linarith only [h1, h2]
  have hL_ge : (patternQ0 b E0 v_max : ℝ) ^ 4 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hn_ge_exp
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := lt_of_lt_of_le (pow_pos (by exact_mod_cast (by omega : 0 < patternQ0 b E0 v_max)) 4) hL_ge
  have hq_ge : (patternQ0 b E0 v_max : ℝ) ≤ q := by
    have hQ0_nn : (0 : ℝ) ≤ (patternQ0 b E0 v_max : ℝ) := Nat.cast_nonneg _
    have h1 := Real.rpow_le_rpow (pow_nonneg hQ0_nn 4) hL_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((patternQ0 b E0 v_max : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = (patternQ0 b E0 v_max : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0_nn]; norm_num
    rwa [h2] at h1
  have hq_100 : (100 : ℝ) ≤ q := le_trans (by exact_mod_cast hQ0_100) hq_ge
  have hq_1 : (1 : ℝ) ≤ q := by linarith only [hq_100]
  have hq_pos : 0 < q := by linarith only [hq_1]
  have hq4 : q ^ 4 = L := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hq5 : q ^ 5 = L ^ ((5 : ℝ) / 4) := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hn_eq_exp : (n : ℝ) = Real.exp (q ^ 4) := by rw [hq4, Real.exp_log hn_pos]
  have hexp_1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hL_pow : L ^ (E0 + 2) = q ^ (4 * E0 + 8) := by
    rw [← hq4, ← pow_mul, show 4 * (E0 + 2) = 4 * E0 + 8 by ring]
  have hm_lb : 32 * q ^ (4 * E0 + 8) * Real.exp (3 * q) ≤ (patternM E0 n : ℝ) := by
    dsimp only [patternM]; rw [← hL_pow]; exact Nat.le_ceil _
  have hge1_m : (1 : ℝ) ≤ 32 * q ^ (4 * E0 + 8) * Real.exp (3 * q) := by
    have hqE : (1 : ℝ) ≤ q ^ (4 * E0 + 8) := one_le_pow₀ hq_1
    have he3 : (1 : ℝ) ≤ Real.exp (3 * q) := Real.one_le_exp (by linarith only [hq_pos])
    nlinarith only [hqE, he3]
  have hm_pos : 1 ≤ patternM E0 n := by
    have h1 : (1 : ℝ) ≤ (patternM E0 n : ℝ) := hge1_m.trans hm_lb
    exact_mod_cast h1
  have hm_ub : (patternM E0 n : ℝ) ≤ Real.exp ((4 * E0 + 17) * q) := by
    have hceil_lt : (patternM E0 n : ℝ) < 32 * L ^ (E0 + 2) * Real.exp (3 * q) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL_pos.le _)) (Real.exp_pos _).le)
    rw [hL_pow] at hceil_lt
    have h64 : (64 : ℝ) ≤ Real.exp (6 * q) := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) hexp_1_ge2 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (6 * q) := Real.exp_le_exp.mpr (by linarith only [hq_1])
    have hpow_exp : q ^ (4 * E0 + 8) ≤ Real.exp (((4 * E0 + 8 : ℕ) : ℝ) * q) := by
      have h1 : q ≤ Real.exp q := by linarith only [Real.add_one_le_exp q]
      calc q ^ (4 * E0 + 8) ≤ (Real.exp q) ^ (4 * E0 + 8) := pow_le_pow_left₀ hq_pos.le h1 _
        _ = Real.exp (((4 * E0 + 8 : ℕ) : ℝ) * q) := (Real.exp_nat_mul q _).symm
    calc (patternM E0 n : ℝ) ≤ 64 * q ^ (4 * E0 + 8) * Real.exp (3 * q) := by linarith only [hceil_lt, hge1_m]
      _ ≤ Real.exp (6 * q) * Real.exp (((4 * E0 + 8 : ℕ) : ℝ) * q) * Real.exp (3 * q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h64 hpow_exp (pow_nonneg hq_pos.le _) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp ((4 * E0 + 17) * q) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  exact ⟨hq_ge, hq_100, hq4, hq5, hn_eq_exp, hm_lb, hm_pos, hm_ub⟩

private lemma pattern_numeric_step1 {a b E0 v_max vP Ucard n : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hE0_pos : 1 ≤ E0) (hvmax_pos : 1 ≤ v_max)
    (hn : Nat.ceil (Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4)) + 10 ≤ n)
    (hvP_le : (vP : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4))
    (hU_le : (Ucard : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) :
    let m := patternM E0 n
    1 ≤ m ∧ 2 * Ucard ≤ n ∧ 2 * vP * (2 * m) + Ucard ≤ n ∧
    (16 * ((2 * m : ℕ) : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤ 1 / 16 ∧
    (1 / 4 : ℝ) ^ m ≤ (1 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) := by
  intro m
  set L : ℝ := Real.log (n : ℝ)
  set q : ℝ := L ^ ((1 : ℝ) / 4)
  obtain ⟨hq_ge, hq_100, hq4, hq5, hn_eq_exp, hm_lb, hm_pos, hm_ub⟩ :=
    pattern_q_basics (b := b) (v_max := v_max) hE0_pos hn
  have hQ0_v : 4 * b * patternCv E0 v_max + 100 ≤ patternQ0 b E0 v_max :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hQ0_E0 : 4 * E0 + 100 ≤ patternQ0 b E0 v_max :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hq_1 : (1 : ℝ) ≤ q := by linarith only [hq_100]
  have hq_pos : 0 < q := by linarith only [hq_1]
  have hn_rpow_eq : ∀ r : ℝ, (n : ℝ) ^ r = Real.exp (r * q ^ 4) := fun r => by
    rw [Real.rpow_def_of_pos hn_pos, ← hq4, mul_comm]
  have hexp_1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hexp_1_le4 : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 8 := by
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp_1_ge2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h3
  have hexp_neg4 : Real.exp (-4) ≤ 1 / 16 := by
    have h4 : (16 : ℝ) ≤ Real.exp 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp_1_ge2 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h4
  have hq_le_q3 : q ≤ q ^ 3 := by
    have h1 : q ^ 1 ≤ q ^ 3 := pow_le_pow_right₀ hq_1 (by norm_num)
    simpa only [pow_one] using h1
  have hU_half : 2 * Ucard ≤ n := by
    have h1 : (2 * Ucard : ℝ) ≤ (n : ℝ) := by
      rw [hn_eq_exp]
      have hq3_2 : (2 : ℝ) ≤ q ^ 3 := by linarith only [hq_100, hq_le_q3]
      have hq4_ge : 2 * q ≤ q ^ 4 := by
        rw [show q ^ 4 = q ^ 3 * q by ring]; nlinarith only [hq3_2, hq_pos]
      have hU2 : (2 * Ucard : ℝ) ≤ 2 * q := by linarith only [hU_le]
      linarith only [hU2, hq4_ge, Real.add_one_le_exp (q ^ 4)]
    exact_mod_cast h1
  have hnat_block : 2 * vP * (2 * m) + Ucard ≤ n := by
    have hr : (2 * vP * (2 * m) + Ucard : ℝ) ≤ (n : ℝ) := by
      have h5 : (5 : ℝ) ≤ Real.exp (3 * q) := by
        have : (5 : ℝ) ≤ 2 ^ 3 := by norm_num
        calc (5 : ℝ) ≤ (Real.exp 1) ^ 3 := this.trans (pow_le_pow_left₀ (by norm_num) hexp_1_ge2 3)
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (3 * q) := Real.exp_le_exp.mpr (by linarith only [hq_1])
      have h1 : (2 * vP * (2 * m) + Ucard : ℝ) ≤ 5 * (m : ℝ) * q := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        push_cast; nlinarith only [hm1, hvP_le, hU_le, hq_pos]
      have h2 : 5 * (m : ℝ) * q ≤ Real.exp ((4 * E0 + 21) * q) := by
        calc 5 * (m : ℝ) * q
            ≤ Real.exp (3 * q) * Real.exp ((4 * E0 + 17) * q) * Real.exp q :=
              mul_le_mul (mul_le_mul h5 hm_ub (Nat.cast_nonneg _) (Real.exp_pos _).le)
                (by linarith only [Real.add_one_le_exp q]) hq_pos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ = Real.exp ((4 * E0 + 21) * q) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 : (4 * E0 + 21 : ℝ) * q ≤ q ^ 4 := by
        have hE : (4 * E0 + 21 : ℝ) ≤ q := by
          have : (4 * E0 + 21 : ℝ) ≤ (patternQ0 b E0 v_max : ℝ) := by
            exact_mod_cast (by omega : 4 * E0 + 21 ≤ patternQ0 b E0 v_max)
          linarith only [this, hq_ge]
        rw [show q ^ 4 = q ^ 3 * q by ring]
        exact mul_le_mul_of_nonneg_right (hE.trans hq_le_q3) hq_pos.le
      rw [hn_eq_exp]; exact h1.trans (h2.trans (Real.exp_le_exp.mpr h3))
    exact_mod_cast hr
  have hsmall_s1 : (16 * ((2 * m : ℕ) : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤ 1 / 16 := by
    have h32 : (32 : ℝ) ≤ Real.exp (5 * q) := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) hexp_1_ge2 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (5 * q) := Real.exp_le_exp.mpr (by linarith only [hq_1])
    have hbase : 16 * ((2 * m : ℕ) : ℝ) * (vP : ℝ) ≤ Real.exp ((4 * E0 + 23) * q) := by
      have hmul : 16 * ((2 * m : ℕ) : ℝ) * (vP : ℝ) = 32 * (m : ℝ) * (vP : ℝ) := by push_cast; ring
      rw [hmul]
      calc 32 * (m : ℝ) * (vP : ℝ)
          ≤ Real.exp (5 * q) * Real.exp ((4 * E0 + 17) * q) * Real.exp q :=
            mul_le_mul (mul_le_mul h32 hm_ub (Nat.cast_nonneg _) (Real.exp_pos _).le)
              (hvP_le.trans (by linarith only [Real.add_one_le_exp q])) (Nat.cast_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp ((4 * E0 + 23) * q) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hpow : (16 * ((2 * m : ℕ) : ℝ) * (vP : ℝ)) ^ vP ≤ Real.exp ((4 * E0 + 23) * q ^ 2) := by
      calc (16 * ((2 * m : ℕ) : ℝ) * (vP : ℝ)) ^ vP
          ≤ (Real.exp ((4 * E0 + 23) * q)) ^ vP :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hbase vP
        _ = Real.exp ((vP : ℝ) * ((4 * E0 + 23) * q)) := (Real.exp_nat_mul _ vP).symm
        _ ≤ Real.exp ((4 * E0 + 23) * q ^ 2) := Real.exp_le_exp.mpr (by
            have hnn : (0 : ℝ) ≤ (4 * E0 + 23 : ℝ) * q :=
              mul_nonneg (by linarith only [show (0 : ℝ) ≤ (E0 : ℝ) by exact Nat.cast_nonneg _]) hq_pos.le
            have h1 : (vP : ℝ) * ((4 * E0 + 23) * q) ≤ q * ((4 * E0 + 23) * q) :=
              mul_le_mul_of_nonneg_right hvP_le hnn
            linarith only [h1, show q * ((4 * E0 + 23) * q) = (4 * E0 + 23) * q ^ 2 by ring])
    rw [hn_rpow_eq]
    have hexp_le : (4 * E0 + 23) * q ^ 2 + -(1 : ℝ) / (b : ℝ) * q ^ 4 ≤ -4 := by
      have hC_nat : b * (4 * E0 + 27) ≤ patternQ0 b E0 v_max := by
        have h1 : 4 * E0 + 27 ≤ patternCv E0 v_max := by
          have : (4 * E0 + 22) * 1 ≤ (4 * E0 + 22) * (v_max + 2) := Nat.mul_le_mul_left _ (by omega)
          dsimp only [patternCv]; omega
        have h2 : b * (4 * E0 + 27) ≤ b * patternCv E0 v_max := Nat.mul_le_mul_left b h1
        have h3 : b * patternCv E0 v_max ≤ 4 * b * patternCv E0 v_max :=
          Nat.mul_le_mul_right (patternCv E0 v_max) (by omega)
        omega
      have hC : (b : ℝ) * ((4 * E0 + 23 : ℝ) + 4) ≤ q ^ 2 := by
        have h1r : (b : ℝ) * ((4 * E0 + 23 : ℝ) + 4) ≤ (patternQ0 b E0 v_max : ℝ) := by
          have : ((b * (4 * E0 + 27) : ℕ) : ℝ) ≤ (patternQ0 b E0 v_max : ℝ) := by exact_mod_cast hC_nat
          push_cast at this; linarith only [this]
        have hq_q2 : q ≤ q ^ 2 := by nlinarith only [hq_1]
        linarith only [h1r, hq_ge, hq_q2]
      have hmul : (b : ℝ) * ((4 * E0 + 23) * q ^ 2 + 4) ≤ q ^ 4 := by
        have hq2_ge1 : (1 : ℝ) ≤ q ^ 2 := one_le_pow₀ hq_1
        have h1 : (b : ℝ) * ((4 * E0 + 23) * q ^ 2 + 4) ≤ (b : ℝ) * ((4 * E0 + 23 + 4) * q ^ 2) := by
          nlinarith only [hq2_ge1, hb_pos]
        have h2 : (b : ℝ) * ((4 * E0 + 23 + 4) * q ^ 2) = ((b : ℝ) * ((4 * E0 + 23) + 4)) * q ^ 2 := by ring
        have h3 : ((b : ℝ) * ((4 * E0 + 23) + 4)) * q ^ 2 ≤ q ^ 2 * q ^ 2 :=
          mul_le_mul_of_nonneg_right hC (sq_nonneg q)
        have h4 : q ^ 4 = q ^ 2 * q ^ 2 := by ring
        linarith only [h1, h2, h3, h4]
      rw [neg_div, neg_mul, div_mul_eq_mul_div, one_mul, le_neg_iff_add_nonpos_left]
      have hdiv : (4 * E0 + 23) * q ^ 2 + 4 ≤ q ^ 4 / (b : ℝ) := (le_div_iff₀ hb_pos).mpr (by linarith only [hmul])
      linarith only [hdiv]
    calc (16 * ((2 * m : ℕ) : ℝ) * (vP : ℝ)) ^ vP * Real.exp (-(1 : ℝ) / (b : ℝ) * q ^ 4)
        ≤ Real.exp ((4 * E0 + 23) * q ^ 2) * Real.exp (-(1 : ℝ) / (b : ℝ) * q ^ 4) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((4 * E0 + 23) * q ^ 2 + -(1 : ℝ) / (b : ℝ) * q ^ 4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 1 / 16 := hexp_neg4
  have hs1_bound : (1 / 4 : ℝ) ^ m ≤ (1 / 8 : ℝ) * Real.exp (-8 * L ^ ((5 : ℝ) / 4)) := by
    rw [← hq5]
    have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) hexp_1_le4
    have hm_ge5 : 8 * q ^ 5 + 3 ≤ (m : ℝ) := by
      have hqpow : q ^ 5 ≤ q ^ (4 * E0 + 8) := pow_le_pow_right₀ hq_1 (by omega)
      have he3 : (1 : ℝ) ≤ Real.exp (3 * q) := Real.one_le_exp (by linarith only [hq_pos])
      have hq5_ge : (1 : ℝ) ≤ q ^ 5 := one_le_pow₀ hq_1
      nlinarith only [hm_lb, hqpow, he3, hq5_ge]
    calc (1 / 4 : ℝ) ^ m ≤ (Real.exp (-1)) ^ m := pow_le_pow_left₀ (by norm_num) hquarter m
      _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(8 * q ^ 5 + 3)) := Real.exp_le_exp.mpr (by linarith only [hm_ge5])
      _ = Real.exp (-3) * Real.exp (-8 * q ^ 5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 8 : ℝ) * Real.exp (-8 * q ^ 5) := mul_le_mul_of_nonneg_right hexp_neg3 (Real.exp_pos _).le
  exact ⟨hm_pos, hU_half, hnat_block, hsmall_s1, hs1_bound⟩

private lemma pattern_numeric_step3a {a b E0 v_max vP Ucard mu_pat n : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hE0_pos : 1 ≤ E0) (hvmax_pos : 1 ≤ v_max)
    (hn : Nat.ceil (Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4)) + 10 ≤ n)
    (hvP_le : (vP : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4))
    (hU_le : (Ucard : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4))
    (hmu_le : (mu_pat : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) :
    let m := patternM E0 n
    let k_sf := patternKsf b E0 n
    let t_bad := patternTbad b E0 v_max n
    2 * E0 + 2 ≤ k_sf ∧ 2 * t_bad ≤ m ∧
    (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ 1 / 2 ∧
    (E0 : ℝ) * (n : ℝ) ^ (2 * E0) *
      ((m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (k_sf - 2 * E0) ≤
      (1 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) ∧
    ((m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf ≤
      (1 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) := by
  intro m k_sf t_bad
  set L : ℝ := Real.log (n : ℝ)
  set q : ℝ := L ^ ((1 : ℝ) / 4)
  set C_k := patternCk b E0
  set C_tb := patternCtb b E0 v_max
  set C_v := patternCv E0 v_max
  set t_sf := patternTsf b E0 n
  obtain ⟨hq_ge, hq_100, hq4, hq5, hn_eq_exp, hm_lb, hm_pos, hm_ub⟩ :=
    pattern_q_basics (b := b) (v_max := v_max) hE0_pos hn
  have hQ0_tb : 100 * (4 * E0 + 20) * C_tb + 100 ≤ patternQ0 b E0 v_max := le_max_left _ _
  have hQ0_v : 4 * b * C_v + 100 ≤ patternQ0 b E0 v_max := le_trans (le_max_left _ _) (le_max_right _ _)
  have hQ0_E0 : 4 * E0 + 100 ≤ patternQ0 b E0 v_max := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hq_1 : (1 : ℝ) ≤ q := by linarith only [hq_100]
  have hq_pos : 0 < q := by linarith only [hq_1]
  have hq_le_q3 : q ≤ q ^ 3 := by
    have h1 : q ^ 1 ≤ q ^ 3 := pow_le_pow_right₀ hq_1 (by norm_num)
    simpa only [pow_one] using h1
  have hn_rpow_eq : ∀ r : ℝ, (n : ℝ) ^ r = Real.exp (r * q ^ 4) := fun r => by
    rw [Real.rpow_def_of_pos hn_pos, ← hq4, mul_comm]
  have hexp_1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 8 := by
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp_1_ge2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h3
  have hk_lb : 40 * (b : ℝ) * q + 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 ≤ (k_sf : ℝ) := by
    have hc : 40 * (b : ℝ) * q ≤ (Nat.ceil (40 * (b : ℝ) * q) : ℝ) := Nat.le_ceil _
    have hkeq : (k_sf : ℝ) = (Nat.ceil (40 * (b : ℝ) * q) : ℝ) + 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 := by
      dsimp only [k_sf, patternKsf]; push_cast; ring
    linarith only [hc, hkeq]
  have hk_ub : (k_sf : ℝ) ≤ (C_k : ℝ) * q := by
    have hc : (Nat.ceil (40 * (b : ℝ) * q) : ℝ) ≤ 40 * (b : ℝ) * q + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) hb_pos.le) hq_pos.le))
    have hkeq : (k_sf : ℝ) = (Nat.ceil (40 * (b : ℝ) * q) : ℝ) + 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 := by
      dsimp only [k_sf, patternKsf]; push_cast; ring
    have hCk : (C_k : ℝ) = 40 * (b : ℝ) + 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 4 := by
      dsimp only [C_k, patternCk]; push_cast; ring
    have hnn : (0 : ℝ) ≤ 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 3 := by
      have h1 : (0 : ℝ) ≤ 8 * (b : ℝ) * (E0 : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hb_pos.le) (Nat.cast_nonneg _)
      linarith only [h1, show (0 : ℝ) ≤ (E0 : ℝ) by exact Nat.cast_nonneg _]
    rw [hkeq, hCk]; nlinarith only [hc, hq_1, hnn]
  have hk_ge : 2 * E0 + 2 ≤ k_sf := by dsimp only [k_sf, patternKsf]; omega
  have htsf_ub : (t_sf : ℝ) ≤ 4 * (E0 : ℝ) * ((Nat.factorial E0 + 1 : ℕ) : ℝ) * (C_k : ℝ) ^ E0 * q ^ E0 := by
    have hkm1 : ((k_sf - 1 : ℕ) : ℝ) ≤ (C_k : ℝ) * q := le_trans (by exact_mod_cast Nat.sub_le k_sf 1) hk_ub
    have hCk_ge1 : (1 : ℝ) ≤ (C_k : ℝ) := by exact_mod_cast (by dsimp only [C_k, patternCk]; omega : 1 ≤ C_k)
    have hpow1 : (1 : ℝ) ≤ (C_k : ℝ) ^ E0 * q ^ E0 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCk_ge1) (one_le_pow₀ hq_1)
    have hkm1p : ((k_sf - 1 : ℕ) : ℝ) ^ E0 ≤ (C_k : ℝ) ^ E0 * q ^ E0 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hkm1 E0
    have htsf_eq : (t_sf : ℝ) = 2 * (E0 : ℝ) * ((Nat.factorial E0 : ℝ) * ((k_sf - 1 : ℕ) : ℝ) ^ E0 + 1) := by
      dsimp only [t_sf, patternTsf]; push_cast; ring
    rw [htsf_eq]
    have h1 : (Nat.factorial E0 : ℝ) * ((k_sf - 1 : ℕ) : ℝ) ^ E0 + 1 ≤
        ((Nat.factorial E0 + 1 : ℕ) : ℝ) * ((C_k : ℝ) ^ E0 * q ^ E0) := by
      have hfnn : (0 : ℝ) ≤ (Nat.factorial E0 : ℝ) := Nat.cast_nonneg _
      push_cast; nlinarith only [hkm1p, hpow1, hfnn]
    have h2 : 2 * (E0 : ℝ) * ((Nat.factorial E0 : ℝ) * ((k_sf - 1 : ℕ) : ℝ) ^ E0 + 1) ≤
        2 * (E0 : ℝ) * (((Nat.factorial E0 + 1 : ℕ) : ℝ) * ((C_k : ℝ) ^ E0 * q ^ E0)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have h3 : (0 : ℝ) ≤ 2 * (E0 : ℝ) * (((Nat.factorial E0 + 1 : ℕ) : ℝ) * ((C_k : ℝ) ^ E0 * q ^ E0)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hq_pos.le _)))
    linarith only [h2, h3]
  have htbad_ub : (t_bad : ℝ) ≤ (C_tb : ℝ) * q ^ (E0 + 1) := by
    have htb_eq : (t_bad : ℝ) = (t_sf : ℝ) * (1 + 2 * (v_max : ℝ) * (k_sf : ℝ)) := by
      dsimp only [t_bad, patternTbad]; push_cast; ring
    have hv1 : (1 : ℝ) ≤ (v_max : ℝ) := by exact_mod_cast hvmax_pos
    have hCk1 : (1 : ℝ) ≤ (C_k : ℝ) := by exact_mod_cast (by dsimp only [C_k, patternCk]; omega : 1 ≤ C_k)
    have hvCk : (1 : ℝ) ≤ (v_max : ℝ) * ((C_k : ℝ) * q) := by
      have h1 : (1 : ℝ) ≤ (C_k : ℝ) * q := by nlinarith only [hCk1, hq_1]
      nlinarith only [hv1, h1]
    have hfac : 1 + 2 * (v_max : ℝ) * (k_sf : ℝ) ≤ 3 * (v_max : ℝ) * (C_k : ℝ) * q := by
      have h1 : (v_max : ℝ) * (k_sf : ℝ) ≤ (v_max : ℝ) * ((C_k : ℝ) * q) :=
        mul_le_mul_of_nonneg_left hk_ub (Nat.cast_nonneg _)
      linarith only [h1, hvCk]
    have hCtb_eq : (C_tb : ℝ) = 12 * (E0 : ℝ) * (v_max : ℝ) * ((Nat.factorial E0 + 1 : ℕ) : ℝ) * (C_k : ℝ) ^ (E0 + 1) := by
      dsimp only [C_tb, patternCtb]; push_cast; ring
    have hfac_nn : (0 : ℝ) ≤ 1 + 2 * (v_max : ℝ) * (k_sf : ℝ) :=
      add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have htsf_r_nn : (0 : ℝ) ≤ 4 * (E0 : ℝ) * ((Nat.factorial E0 + 1 : ℕ) : ℝ) * (C_k : ℝ) ^ E0 * q ^ E0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hq_pos.le _)
    rw [htb_eq]
    calc (t_sf : ℝ) * (1 + 2 * (v_max : ℝ) * (k_sf : ℝ))
        ≤ (4 * (E0 : ℝ) * ((Nat.factorial E0 + 1 : ℕ) : ℝ) * (C_k : ℝ) ^ E0 * q ^ E0) *
          (3 * (v_max : ℝ) * (C_k : ℝ) * q) := mul_le_mul htsf_ub hfac hfac_nn htsf_r_nn
      _ = (C_tb : ℝ) * q ^ (E0 + 1) := by rw [hCtb_eq, pow_succ, pow_succ]; ring
  have h2tbad_le_m : 2 * t_bad ≤ m := by
    have hr : (2 * t_bad : ℝ) ≤ (m : ℝ) := by
      have h1 : (2 * (C_tb : ℝ)) ≤ q := by
        have h2tb : 2 * C_tb ≤ patternQ0 b E0 v_max := by
          have hmul : 2 * C_tb ≤ 100 * (4 * E0 + 20) * C_tb := Nat.mul_le_mul_right C_tb (by omega)
          omega
        exact le_trans (by exact_mod_cast h2tb) hq_ge
      have hpow : q ^ (E0 + 2) ≤ q ^ (4 * E0 + 8) := pow_le_pow_right₀ hq_1 (by omega)
      have he3 : (1 : ℝ) ≤ Real.exp (3 * q) := Real.one_le_exp (by linarith only [hq_pos])
      have hqE_nn : (0 : ℝ) ≤ q ^ (4 * E0 + 8) := pow_nonneg hq_pos.le (4 * E0 + 8)
      calc (2 * t_bad : ℝ) = 2 * (t_bad : ℝ) := by push_cast; ring
        _ ≤ 2 * ((C_tb : ℝ) * q ^ (E0 + 1)) := by linarith only [htbad_ub]
        _ = (2 * (C_tb : ℝ)) * q ^ (E0 + 1) := by ring
        _ ≤ q * q ^ (E0 + 1) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq_pos.le _)
        _ = q ^ (E0 + 2) := by rw [← pow_succ']
        _ ≤ q ^ (4 * E0 + 8) := hpow
        _ ≤ 32 * q ^ (4 * E0 + 8) * Real.exp (3 * q) := by nlinarith only [hqE_nn, he3]
        _ ≤ (m : ℝ) := hm_lb
    exact_mod_cast hr
  have hp_half : (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ 1 / 2 := by
    rw [hn_rpow_eq]
    have hexp_le : -(a : ℝ) / (b : ℝ) * q ^ 4 ≤ -1 := by
      have h1 : (b : ℝ) ≤ q ^ 4 := by
        have hbQ_nat : b ≤ patternQ0 b E0 v_max := by
          have hCv1 : 1 ≤ C_v := by dsimp only [C_v, patternCv]; omega
          have hmul : b * 1 ≤ (4 * b) * C_v := Nat.mul_le_mul (by omega) hCv1
          omega
        have hbQ : (b : ℝ) ≤ (patternQ0 b E0 v_max : ℝ) := by exact_mod_cast hbQ_nat
        have hq_q4 : q ≤ q ^ 4 := by
          have : q ^ 1 ≤ q ^ 4 := pow_le_pow_right₀ hq_1 (by norm_num)
          simpa only [pow_one] using this
        linarith only [hbQ, hq_ge, hq_q4]
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      rw [neg_div, neg_mul, div_mul_eq_mul_div, le_neg_iff_add_nonpos_left]
      have hdiv : (1 : ℝ) ≤ (a : ℝ) * q ^ 4 / (b : ℝ) := (le_div_iff₀ hb_pos).mpr (by nlinarith only [h1, ha1, hb_pos])
      linarith only [hdiv]
    calc Real.exp (-(a : ℝ) / (b : ℝ) * q ^ 4) ≤ Real.exp (-1) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp_1_ge2
  have hCv_dom : (C_v : ℝ) * q ≤ q ^ 4 / (2 * (b : ℝ)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hb_pos)]
    have h1 : (2 * (b : ℝ)) * (C_v : ℝ) ≤ q := by
      have hnat : 2 * b * C_v ≤ patternQ0 b E0 v_max := by
        have hmul : 2 * b * C_v ≤ 4 * b * C_v := Nat.mul_le_mul_right C_v (by omega)
        omega
      exact le_trans (by exact_mod_cast hnat) hq_ge
    rw [show q ^ 4 = q ^ 3 * q by ring, show (C_v : ℝ) * q * (2 * (b : ℝ)) = ((2 * (b : ℝ)) * (C_v : ℝ)) * q by ring]
    exact mul_le_mul_of_nonneg_right (h1.trans hq_le_q3) hq_pos.le
  have hbase_taint : (m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤
      Real.exp (-(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4) := by
    have h6 : (6 : ℝ) ≤ Real.exp (3 * q) := by
      have : (6 : ℝ) ≤ 2 ^ 3 := by norm_num
      calc (6 : ℝ) ≤ (Real.exp 1) ^ 3 := this.trans (pow_le_pow_left₀ (by norm_num) hexp_1_ge2 3)
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (3 * q) := Real.exp_le_exp.mpr (by linarith only [hq_1])
    have hVsum : 2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ) ≤ Real.exp ((4 * E0 + 21) * q) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hE0q : (2 * E0 : ℝ) ≤ q := le_trans (by exact_mod_cast (by omega : 2 * E0 ≤ patternQ0 b E0 v_max)) hq_ge
      have hle6 : 2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ) ≤ 6 * (m : ℝ) * q := by
        push_cast; nlinarith only [hm1, hvP_le, hU_le, hE0q, hq_pos]
      calc 2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)
          ≤ 6 * (m : ℝ) * q := hle6
        _ ≤ Real.exp (3 * q) * Real.exp ((4 * E0 + 17) * q) * Real.exp q :=
            mul_le_mul (mul_le_mul h6 hm_ub (Nat.cast_nonneg _) (Real.exp_pos _).le)
              (by linarith only [Real.add_one_le_exp q]) hq_pos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp ((4 * E0 + 21) * q) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hVpow : (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max ≤ Real.exp (((4 * E0 + 21) * v_max : ℝ) * q) := by
      calc (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max
          ≤ (Real.exp ((4 * E0 + 21) * q)) ^ v_max :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hVsum v_max
        _ = Real.exp (((4 * E0 + 21) * v_max : ℝ) * q) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hprod : (m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max ≤ Real.exp ((C_v : ℝ) * q) := by
      have hcoeff : (4 * E0 + 17 : ℝ) + 1 + (4 * E0 + 21) * (v_max : ℝ) ≤ (C_v : ℝ) := by
        have hv_nn : (0 : ℝ) ≤ (v_max : ℝ) := Nat.cast_nonneg _
        have hE0_nn : (0 : ℝ) ≤ (E0 : ℝ) := Nat.cast_nonneg _
        dsimp only [C_v, patternCv]; push_cast; nlinarith only [hv_nn, hE0_nn]
      calc (m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max
          ≤ (Real.exp ((4 * E0 + 17) * q) * Real.exp q) * Real.exp (((4 * E0 + 21) * v_max : ℝ) * q) :=
            mul_le_mul (mul_le_mul hm_ub (hmu_le.trans (by linarith only [Real.add_one_le_exp q])) (Nat.cast_nonneg _) (Real.exp_pos _).le)
              hVpow (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (((4 * E0 + 17) + 1 + (4 * E0 + 21) * (v_max : ℝ)) * q) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((C_v : ℝ) * q) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoeff hq_pos.le)
    rw [hn_rpow_eq]
    calc (m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * Real.exp (-(1 : ℝ) / (b : ℝ) * q ^ 4)
        ≤ Real.exp ((C_v : ℝ) * q) * Real.exp (-(1 : ℝ) / (b : ℝ) * q ^ 4) :=
          mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      _ = Real.exp ((C_v : ℝ) * q + -(1 : ℝ) / (b : ℝ) * q ^ 4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4) := Real.exp_le_exp.mpr (by
          have h1 : -(1 : ℝ) / (b : ℝ) * q ^ 4 = -(2 : ℝ) * (q ^ 4 / (2 * (b : ℝ))) := by field_simp [hb_pos.ne']
          have h2 : -(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4 = -(q ^ 4 / (2 * (b : ℝ))) := by field_simp [hb_pos.ne']
          linarith only [hCv_dom, h1, h2])
  have hterm1 : (E0 : ℝ) * (n : ℝ) ^ (2 * E0) *
      ((m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (k_sf - 2 * E0) ≤
      (1 / 8 : ℝ) * Real.exp (-8 * L ^ ((5 : ℝ) / 4)) := by
    rw [← hq5]
    have hk' : 40 * (b : ℝ) * q + 8 * (b : ℝ) * (E0 : ℝ) ≤ ((k_sf - 2 * E0 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * E0 ≤ k_sf)]; push_cast; linarith only [hk_lb]
    have hE0_exp : (E0 : ℝ) ≤ Real.exp (E0 : ℝ) := by linarith only [Real.add_one_le_exp (E0 : ℝ)]
    have hn2E0 : (n : ℝ) ^ (2 * E0) = Real.exp ((2 * (E0 : ℝ)) * q ^ 4) := by
      rw [hn_eq_exp, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hpow : ((m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (k_sf - 2 * E0) ≤
        Real.exp (-((k_sf - 2 * E0 : ℕ) : ℝ) * (q ^ 4 / (2 * (b : ℝ)))) := by
      have hnn : 0 ≤ (m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)) (Real.rpow_nonneg hn_pos.le _)
      calc _ ≤ (Real.exp (-(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4)) ^ (k_sf - 2 * E0) := pow_le_pow_left₀ hnn hbase_taint _
        _ = Real.exp (-((k_sf - 2 * E0 : ℕ) : ℝ) * (q ^ 4 / (2 * (b : ℝ)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_le : (E0 : ℝ) + (2 * (E0 : ℝ)) * q ^ 4 + -((k_sf - 2 * E0 : ℕ) : ℝ) * (q ^ 4 / (2 * (b : ℝ))) ≤ -8 * q ^ 5 - 3 := by
      have hdiv_ge : 20 * q + 4 * (E0 : ℝ) ≤ ((k_sf - 2 * E0 : ℕ) : ℝ) / (2 * (b : ℝ)) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) hb_pos)]; linarith only [hk']
      have hprod_ge : (20 * q + 4 * (E0 : ℝ)) * q ^ 4 ≤ ((k_sf - 2 * E0 : ℕ) : ℝ) * (q ^ 4 / (2 * (b : ℝ))) := by
        rw [show ((k_sf - 2 * E0 : ℕ) : ℝ) * (q ^ 4 / (2 * (b : ℝ))) = (((k_sf - 2 * E0 : ℕ) : ℝ) / (2 * (b : ℝ))) * q ^ 4 by ring]
        exact mul_le_mul_of_nonneg_right hdiv_ge (pow_nonneg hq_pos.le 4)
      have hE0_le_q4 : (E0 : ℝ) ≤ (E0 : ℝ) * q ^ 4 := by
        have hq4_1 : (1 : ℝ) ≤ q ^ 4 := one_le_pow₀ hq_1
        have hE0_nn : (0 : ℝ) ≤ (E0 : ℝ) := Nat.cast_nonneg _
        nlinarith only [hq4_1, hE0_nn]
      have hq5_1 : (1 : ℝ) ≤ q ^ 5 := one_le_pow₀ hq_1
      have hmul_eq : (20 * q + 4 * (E0 : ℝ)) * q ^ 4 = 20 * q ^ 5 + 4 * (E0 : ℝ) * q ^ 4 := by ring
      linarith only [hprod_ge, hE0_le_q4, hq5_1, hmul_eq]
    calc (E0 : ℝ) * (n : ℝ) ^ (2 * E0) * _
        ≤ (Real.exp (E0 : ℝ) * Real.exp ((2 * (E0 : ℝ)) * q ^ 4)) *
            Real.exp (-((k_sf - 2 * E0 : ℕ) : ℝ) * (q ^ 4 / (2 * (b : ℝ)))) := by
          rw [hn2E0]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hE0_exp (Real.exp_pos _).le) hpow
            (pow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)) (Real.rpow_nonneg hn_pos.le _)) _)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp ((E0 : ℝ) + (2 * (E0 : ℝ)) * q ^ 4 + -((k_sf - 2 * E0 : ℕ) : ℝ) * (q ^ 4 / (2 * (b : ℝ)))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-8 * q ^ 5 - 3) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-3) * Real.exp (-8 * q ^ 5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 8 : ℝ) * Real.exp (-8 * q ^ 5) := mul_le_mul_of_nonneg_right hexp_neg3 (Real.exp_pos _).le
  have hterm2 : ((m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf ≤
      (1 / 8 : ℝ) * Real.exp (-8 * L ^ ((5 : ℝ) / 4)) := by
    rw [← hq5]
    have hmono : (m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤
        Real.exp (-(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4) := by
      refine le_trans ?_ hbase_taint
      have h1 : ((Ucard + m * vP : ℕ) : ℝ) ≤ ((Ucard + m * vP + 2 * E0 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left h1 (by norm_num)) _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Real.rpow_nonneg hn_pos.le _)
    have hnn : 0 ≤ (m : ℝ) * (mu_pat : ℝ) * (2 * ((Ucard + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)) (Real.rpow_nonneg hn_pos.le _)
    have hexp_le : -(k_sf : ℝ) * (q ^ 4 / (2 * (b : ℝ))) ≤ -8 * q ^ 5 - 3 := by
      have hdiv : 20 * q ≤ (k_sf : ℝ) / (2 * (b : ℝ)) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) hb_pos)]
        have h1 : (0 : ℝ) ≤ 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 :=
          add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb_pos.le) (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)
        linarith only [hk_lb, h1]
      have hprod : 20 * q ^ 5 ≤ (k_sf : ℝ) * (q ^ 4 / (2 * (b : ℝ))) := by
        rw [show (k_sf : ℝ) * (q ^ 4 / (2 * (b : ℝ))) = ((k_sf : ℝ) / (2 * (b : ℝ))) * q ^ 4 by ring,
            show 20 * q ^ 5 = (20 * q) * q ^ 4 by ring]
        exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg hq_pos.le 4)
      have hq5_1 : (1 : ℝ) ≤ q ^ 5 := one_le_pow₀ hq_1
      linarith only [hprod, hq5_1]
    calc _ ≤ (Real.exp (-(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4)) ^ k_sf := pow_le_pow_left₀ hnn hmono k_sf
      _ = Real.exp (-(k_sf : ℝ) * (q ^ 4 / (2 * (b : ℝ)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-8 * q ^ 5 - 3) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-3) * Real.exp (-8 * q ^ 5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 8 : ℝ) * Real.exp (-8 * q ^ 5) := mul_le_mul_of_nonneg_right hexp_neg3 (Real.exp_pos _).le
  exact ⟨hk_ge, h2tbad_le_m, hp_half, hterm1, hterm2⟩

private lemma pattern_numeric_step3b {a b E0 v_max mu_pat n : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hE0_pos : 1 ≤ E0) (hvmax_pos : 1 ≤ v_max)
    (hn : Nat.ceil (Real.exp ((patternQ0 b E0 v_max : ℝ) ^ 4)) + 10 ≤ n)
    (hmu_le : (mu_pat : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4))
    (h2tbad_le_m : 2 * patternTbad b E0 v_max n ≤ patternM E0 n) :
    let m := patternM E0 n
    let k_sf := patternKsf b E0 n
    let t_bad := patternTbad b E0 v_max n
    (n : ℝ) * ((m : ℝ) * (mu_pat : ℝ) * (v_max : ℝ) / (n : ℝ)) ^ k_sf ≤
      (1 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) ∧
    ((m : ℝ) ^ 2 * (mu_pat : ℝ) ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf ≤
      (1 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) ∧
    (m : ℝ) ^ t_bad * (1 - Real.exp (-2 * (mu_pat : ℝ))) ^ (m - t_bad) ≤
      (1 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) := by
  intro m k_sf t_bad
  set L : ℝ := Real.log (n : ℝ)
  set q : ℝ := L ^ ((1 : ℝ) / 4)
  set C_k := patternCk b E0
  set C_tb := patternCtb b E0 v_max
  set C_v := patternCv E0 v_max
  set t_sf := patternTsf b E0 n
  obtain ⟨hq_ge, hq_100, hq4, hq5, hn_eq_exp, hm_lb, hm_pos, hm_ub⟩ :=
    pattern_q_basics (b := b) (v_max := v_max) hE0_pos hn
  have hQ0_tb : 100 * (4 * E0 + 20) * C_tb + 100 ≤ patternQ0 b E0 v_max := le_max_left _ _
  have hQ0_v : 4 * b * C_v + 100 ≤ patternQ0 b E0 v_max := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hq_1 : (1 : ℝ) ≤ q := by linarith only [hq_100]
  have hq_pos : 0 < q := by linarith only [hq_1]
  have hq_le_q3 : q ≤ q ^ 3 := by
    have h1 : q ^ 1 ≤ q ^ 3 := pow_le_pow_right₀ hq_1 (by norm_num)
    simpa only [pow_one] using h1
  have hn_rpow_eq : ∀ r : ℝ, (n : ℝ) ^ r = Real.exp (r * q ^ 4) := fun r => by
    rw [Real.rpow_def_of_pos hn_pos, ← hq4, mul_comm]
  have hexp_1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 8 := by
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp_1_ge2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h3
  have hk_lb : 40 * (b : ℝ) * q + 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 ≤ (k_sf : ℝ) := by
    have hc : 40 * (b : ℝ) * q ≤ (Nat.ceil (40 * (b : ℝ) * q) : ℝ) := Nat.le_ceil _
    have hkeq : (k_sf : ℝ) = (Nat.ceil (40 * (b : ℝ) * q) : ℝ) + 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 := by
      dsimp only [k_sf, patternKsf]; push_cast; ring
    linarith only [hc, hkeq]
  have hk_ub : (k_sf : ℝ) ≤ (C_k : ℝ) * q := by
    have hc : (Nat.ceil (40 * (b : ℝ) * q) : ℝ) ≤ 40 * (b : ℝ) * q + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) hb_pos.le) hq_pos.le))
    have hkeq : (k_sf : ℝ) = (Nat.ceil (40 * (b : ℝ) * q) : ℝ) + 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 := by
      dsimp only [k_sf, patternKsf]; push_cast; ring
    have hCk : (C_k : ℝ) = 40 * (b : ℝ) + 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 4 := by
      dsimp only [C_k, patternCk]; push_cast; ring
    have hnn : (0 : ℝ) ≤ 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 3 := by
      have h1 : (0 : ℝ) ≤ 8 * (b : ℝ) * (E0 : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hb_pos.le) (Nat.cast_nonneg _)
      linarith only [h1, show (0 : ℝ) ≤ (E0 : ℝ) by exact Nat.cast_nonneg _]
    rw [hkeq, hCk]; nlinarith only [hc, hq_1, hnn]
  have hCv_dom : (C_v : ℝ) * q ≤ q ^ 4 / (2 * (b : ℝ)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hb_pos)]
    have h1 : (2 * (b : ℝ)) * (C_v : ℝ) ≤ q := by
      have hnat : 2 * b * C_v ≤ patternQ0 b E0 v_max := by
        have hmul : 2 * b * C_v ≤ 4 * b * C_v := Nat.mul_le_mul_right C_v (by omega)
        omega
      exact le_trans (by exact_mod_cast hnat) hq_ge
    rw [show q ^ 4 = q ^ 3 * q by ring, show (C_v : ℝ) * q * (2 * (b : ℝ)) = ((2 * (b : ℝ)) * (C_v : ℝ)) * q by ring]
    exact mul_le_mul_of_nonneg_right (h1.trans hq_le_q3) hq_pos.le
  have htbad_ub : (t_bad : ℝ) ≤ (C_tb : ℝ) * q ^ (E0 + 1) := by
    have hkm1 : ((k_sf - 1 : ℕ) : ℝ) ≤ (C_k : ℝ) * q := le_trans (by exact_mod_cast Nat.sub_le k_sf 1) hk_ub
    have hCk_ge1 : (1 : ℝ) ≤ (C_k : ℝ) := by exact_mod_cast (by dsimp only [C_k, patternCk]; omega : 1 ≤ C_k)
    have hpow1 : (1 : ℝ) ≤ (C_k : ℝ) ^ E0 * q ^ E0 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCk_ge1) (one_le_pow₀ hq_1)
    have hkm1p : ((k_sf - 1 : ℕ) : ℝ) ^ E0 ≤ (C_k : ℝ) ^ E0 * q ^ E0 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hkm1 E0
    have htsf_ub : (t_sf : ℝ) ≤ 4 * (E0 : ℝ) * ((Nat.factorial E0 + 1 : ℕ) : ℝ) * (C_k : ℝ) ^ E0 * q ^ E0 := by
      have htsf_eq : (t_sf : ℝ) = 2 * (E0 : ℝ) * ((Nat.factorial E0 : ℝ) * ((k_sf - 1 : ℕ) : ℝ) ^ E0 + 1) := by
        dsimp only [t_sf, patternTsf]; push_cast; ring
      rw [htsf_eq]
      have h1 : (Nat.factorial E0 : ℝ) * ((k_sf - 1 : ℕ) : ℝ) ^ E0 + 1 ≤
          ((Nat.factorial E0 + 1 : ℕ) : ℝ) * ((C_k : ℝ) ^ E0 * q ^ E0) := by
        have hfnn : (0 : ℝ) ≤ (Nat.factorial E0 : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith only [hkm1p, hpow1, hfnn]
      have h2 : 2 * (E0 : ℝ) * ((Nat.factorial E0 : ℝ) * ((k_sf - 1 : ℕ) : ℝ) ^ E0 + 1) ≤
          2 * (E0 : ℝ) * (((Nat.factorial E0 + 1 : ℕ) : ℝ) * ((C_k : ℝ) ^ E0 * q ^ E0)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      have h3 : (0 : ℝ) ≤ 2 * (E0 : ℝ) * (((Nat.factorial E0 + 1 : ℕ) : ℝ) * ((C_k : ℝ) ^ E0 * q ^ E0)) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hq_pos.le _)))
      linarith only [h2, h3]
    have htb_eq : (t_bad : ℝ) = (t_sf : ℝ) * (1 + 2 * (v_max : ℝ) * (k_sf : ℝ)) := by
      dsimp only [t_bad, patternTbad]; push_cast; ring
    have hv1 : (1 : ℝ) ≤ (v_max : ℝ) := by exact_mod_cast hvmax_pos
    have hvCk : (1 : ℝ) ≤ (v_max : ℝ) * ((C_k : ℝ) * q) := by
      have h1 : (1 : ℝ) ≤ (C_k : ℝ) * q := by nlinarith only [hCk_ge1, hq_1]
      nlinarith only [hv1, h1]
    have hfac : 1 + 2 * (v_max : ℝ) * (k_sf : ℝ) ≤ 3 * (v_max : ℝ) * (C_k : ℝ) * q := by
      have h1 : (v_max : ℝ) * (k_sf : ℝ) ≤ (v_max : ℝ) * ((C_k : ℝ) * q) :=
        mul_le_mul_of_nonneg_left hk_ub (Nat.cast_nonneg _)
      linarith only [h1, hvCk]
    have hCtb_eq : (C_tb : ℝ) = 12 * (E0 : ℝ) * (v_max : ℝ) * ((Nat.factorial E0 + 1 : ℕ) : ℝ) * (C_k : ℝ) ^ (E0 + 1) := by
      dsimp only [C_tb, patternCtb]; push_cast; ring
    have hfac_nn : (0 : ℝ) ≤ 1 + 2 * (v_max : ℝ) * (k_sf : ℝ) :=
      add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have htsf_r_nn : (0 : ℝ) ≤ 4 * (E0 : ℝ) * ((Nat.factorial E0 + 1 : ℕ) : ℝ) * (C_k : ℝ) ^ E0 * q ^ E0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hq_pos.le _)
    rw [htb_eq]
    calc (t_sf : ℝ) * (1 + 2 * (v_max : ℝ) * (k_sf : ℝ))
        ≤ (4 * (E0 : ℝ) * ((Nat.factorial E0 + 1 : ℕ) : ℝ) * (C_k : ℝ) ^ E0 * q ^ E0) *
          (3 * (v_max : ℝ) * (C_k : ℝ) * q) := mul_le_mul htsf_ub hfac hfac_nn htsf_r_nn
      _ = (C_tb : ℝ) * q ^ (E0 + 1) := by rw [hCtb_eq, pow_succ, pow_succ]; ring
  have hterm3 : (n : ℝ) * ((m : ℝ) * (mu_pat : ℝ) * (v_max : ℝ) / (n : ℝ)) ^ k_sf ≤
      (1 / 8 : ℝ) * Real.exp (-8 * L ^ ((5 : ℝ) / 4)) := by
    rw [← hq5]
    have hnum : (m : ℝ) * (mu_pat : ℝ) * (v_max : ℝ) ≤ Real.exp (q ^ 4 / 2) := by
      have hv_nn : (0 : ℝ) ≤ (v_max : ℝ) := Nat.cast_nonneg _
      have hv_exp : (v_max : ℝ) ≤ Real.exp ((v_max : ℝ) * q) := by
        have h1 : (v_max : ℝ) ≤ Real.exp (v_max : ℝ) := by linarith only [Real.add_one_le_exp (v_max : ℝ)]
        exact h1.trans (Real.exp_le_exp.mpr (by nlinarith only [hv_nn, hq_1]))
      have hcoeff : (4 * E0 + 17 : ℝ) + 1 + (v_max : ℝ) ≤ (C_v : ℝ) := by
        have hE0_nn : (0 : ℝ) ≤ (E0 : ℝ) := Nat.cast_nonneg _
        dsimp only [C_v, patternCv]; push_cast; nlinarith only [hv_nn, hE0_nn]
      have hdom2 : (C_v : ℝ) * q ≤ q ^ 4 / 2 := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
        have h1 : q ^ 4 / (2 * (b : ℝ)) ≤ q ^ 4 / 2 :=
          div_le_div_of_nonneg_left (pow_nonneg hq_pos.le 4) (by norm_num) (by linarith only [hb1])
        linarith only [hCv_dom, h1]
      calc (m : ℝ) * (mu_pat : ℝ) * (v_max : ℝ)
          ≤ (Real.exp ((4 * E0 + 17) * q) * Real.exp q) * Real.exp ((v_max : ℝ) * q) :=
            mul_le_mul (mul_le_mul hm_ub (hmu_le.trans (by linarith only [Real.add_one_le_exp q])) (Nat.cast_nonneg _) (Real.exp_pos _).le)
              hv_exp (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (((4 * E0 + 17) + 1 + (v_max : ℝ)) * q) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((C_v : ℝ) * q) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoeff hq_pos.le)
        _ ≤ Real.exp (q ^ 4 / 2) := Real.exp_le_exp.mpr hdom2
    have hfrac : (m : ℝ) * (mu_pat : ℝ) * (v_max : ℝ) / (n : ℝ) ≤ Real.exp (-(q ^ 4 / 2)) := by
      rw [hn_eq_exp, div_le_iff₀ (Real.exp_pos _)]
      calc (m : ℝ) * (mu_pat : ℝ) * (v_max : ℝ) ≤ Real.exp (q ^ 4 / 2) := hnum
        _ = Real.exp (-(q ^ 4 / 2)) * Real.exp (q ^ 4) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_le : q ^ 4 + -(k_sf : ℝ) * (q ^ 4 / 2) ≤ -8 * q ^ 5 - 3 := by
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
      have h1 : (0 : ℝ) ≤ 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 :=
        add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb_pos.le) (Nat.cast_nonneg _))
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)
      have hk40 : 40 * q ≤ (k_sf : ℝ) := by nlinarith only [hk_lb, hb2, hq_pos, h1]
      have hprod : 20 * q ^ 5 ≤ (k_sf : ℝ) * (q ^ 4 / 2) := by
        rw [show 20 * q ^ 5 = (40 * q) * (q ^ 4 / 2) by ring]
        exact mul_le_mul_of_nonneg_right hk40 (div_nonneg (pow_nonneg hq_pos.le 4) (by norm_num))
      have hq4_le_q5 : q ^ 4 ≤ q ^ 5 := pow_le_pow_right₀ hq_1 (by omega)
      have hq5_1 : (1 : ℝ) ≤ q ^ 5 := one_le_pow₀ hq_1
      linarith only [hprod, hq4_le_q5, hq5_1]
    have hnn : 0 ≤ (m : ℝ) * (mu_pat : ℝ) * (v_max : ℝ) / (n : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hn_pos.le
    calc (n : ℝ) * ((m : ℝ) * (mu_pat : ℝ) * (v_max : ℝ) / (n : ℝ)) ^ k_sf
        ≤ Real.exp (q ^ 4) * (Real.exp (-(q ^ 4 / 2))) ^ k_sf := by
          rw [← hn_eq_exp]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hfrac k_sf) hn_pos.le
      _ = Real.exp (q ^ 4 + -(k_sf : ℝ) * (q ^ 4 / 2)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-8 * q ^ 5 - 3) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-3) * Real.exp (-8 * q ^ 5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 8 : ℝ) * Real.exp (-8 * q ^ 5) := mul_le_mul_of_nonneg_right hexp_neg3 (Real.exp_pos _).le
  have hterm4 : ((m : ℝ) ^ 2 * (mu_pat : ℝ) ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf ≤
      (1 / 8 : ℝ) * Real.exp (-8 * L ^ ((5 : ℝ) / 4)) := by
    rw [← hq5]
    have h2v : (2 * (v_max : ℝ)) ^ v_max ≤ Real.exp ((2 * (v_max : ℝ) * (v_max : ℝ)) * q) := by
      have h1 : 2 * (v_max : ℝ) ≤ Real.exp (2 * (v_max : ℝ)) := by linarith only [Real.add_one_le_exp (2 * (v_max : ℝ))]
      calc (2 * (v_max : ℝ)) ^ v_max ≤ (Real.exp (2 * (v_max : ℝ))) ^ v_max :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h1 v_max
        _ = Real.exp (2 * (v_max : ℝ) * (v_max : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp ((2 * (v_max : ℝ) * (v_max : ℝ)) * q) := Real.exp_le_exp.mpr (by
            have hnn : 0 ≤ 2 * (v_max : ℝ) * (v_max : ℝ) :=
              mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
            nlinarith only [hnn, hq_1])
    have hbase4 : (m : ℝ) ^ 2 * (mu_pat : ℝ) ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤
        Real.exp (-(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4) := by
      have hm2 : (m : ℝ) ^ 2 ≤ Real.exp ((8 * E0 + 34) * q) := by
        calc (m : ℝ) ^ 2 ≤ (Real.exp ((4 * E0 + 17) * q)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_ub 2
          _ = Real.exp ((8 * E0 + 34) * q) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hmu2 : (mu_pat : ℝ) ^ 2 ≤ Real.exp (2 * q) := by
        calc (mu_pat : ℝ) ^ 2 ≤ (Real.exp q) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hmu_le.trans (by linarith only [Real.add_one_le_exp q])) 2
          _ = Real.exp (2 * q) := by rw [← Real.exp_nat_mul, Nat.cast_ofNat]
      have hcoeff : (8 * E0 + 34 : ℝ) + 2 + 2 * (v_max : ℝ) * (v_max : ℝ) ≤ (C_v : ℝ) := by
        dsimp only [C_v, patternCv]; push_cast
        have hv1 : (1 : ℝ) ≤ (v_max : ℝ) := by exact_mod_cast hvmax_pos
        have hE0_nn : (0 : ℝ) ≤ (E0 : ℝ) := Nat.cast_nonneg _
        nlinarith only [hv1, hE0_nn]
      rw [hn_rpow_eq]
      calc (m : ℝ) ^ 2 * (mu_pat : ℝ) ^ 2 * (2 * (v_max : ℝ)) ^ v_max * Real.exp (-(1 : ℝ) / (b : ℝ) * q ^ 4)
          ≤ ((Real.exp ((8 * E0 + 34) * q) * Real.exp (2 * q)) * Real.exp ((2 * (v_max : ℝ) * (v_max : ℝ)) * q)) *
              Real.exp (-(1 : ℝ) / (b : ℝ) * q ^ 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hm2 hmu2 (sq_nonneg _) (Real.exp_pos _).le) h2v
                (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (Real.exp_pos _).le
        _ = Real.exp (((8 * E0 + 34) + 2 + 2 * (v_max : ℝ) * (v_max : ℝ)) * q + -(1 : ℝ) / (b : ℝ) * q ^ 4) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((C_v : ℝ) * q + -(1 : ℝ) / (b : ℝ) * q ^ 4) :=
            Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right hcoeff hq_pos.le) le_rfl)
        _ ≤ Real.exp (-(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4) := Real.exp_le_exp.mpr (by
            have h1 : -(1 : ℝ) / (b : ℝ) * q ^ 4 = -(2 : ℝ) * (q ^ 4 / (2 * (b : ℝ))) := by field_simp [hb_pos.ne']
            have h2 : -(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4 = -(q ^ 4 / (2 * (b : ℝ))) := by field_simp [hb_pos.ne']
            linarith only [hCv_dom, h1, h2])
    have hnn : 0 ≤ (m : ℝ) ^ 2 * (mu_pat : ℝ) ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)) (Real.rpow_nonneg hn_pos.le _)
    have hexp_le : -(k_sf : ℝ) * (q ^ 4 / (2 * (b : ℝ))) ≤ -8 * q ^ 5 - 3 := by
      have hdiv : 20 * q ≤ (k_sf : ℝ) / (2 * (b : ℝ)) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) hb_pos)]
        have h1 : (0 : ℝ) ≤ 8 * (b : ℝ) * (E0 : ℝ) + 2 * (E0 : ℝ) + 2 :=
          add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb_pos.le) (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)
        linarith only [hk_lb, h1]
      have hprod : 20 * q ^ 5 ≤ (k_sf : ℝ) * (q ^ 4 / (2 * (b : ℝ))) := by
        rw [show (k_sf : ℝ) * (q ^ 4 / (2 * (b : ℝ))) = ((k_sf : ℝ) / (2 * (b : ℝ))) * q ^ 4 by ring,
            show 20 * q ^ 5 = (20 * q) * q ^ 4 by ring]
        exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg hq_pos.le 4)
      have hq5_1 : (1 : ℝ) ≤ q ^ 5 := one_le_pow₀ hq_1
      linarith only [hprod, hq5_1]
    calc _ ≤ (Real.exp (-(1 : ℝ) / (2 * (b : ℝ)) * q ^ 4)) ^ k_sf := pow_le_pow_left₀ hnn hbase4 k_sf
      _ = Real.exp (-(k_sf : ℝ) * (q ^ 4 / (2 * (b : ℝ)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-8 * q ^ 5 - 3) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-3) * Real.exp (-8 * q ^ 5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 8 : ℝ) * Real.exp (-8 * q ^ 5) := mul_le_mul_of_nonneg_right hexp_neg3 (Real.exp_pos _).le
  have hterm5 : (m : ℝ) ^ t_bad * (1 - Real.exp (-2 * (mu_pat : ℝ))) ^ (m - t_bad) ≤
      (1 / 8 : ℝ) * Real.exp (-8 * L ^ ((5 : ℝ) / 4)) := by
    rw [← hq5]
    have ht_le : t_bad ≤ m := by omega
    have h1_le_exp : 1 - Real.exp (-2 * (mu_pat : ℝ)) ≤ Real.exp (-Real.exp (-2 * q)) := by
      have h1 : 1 - Real.exp (-2 * (mu_pat : ℝ)) ≤ Real.exp (-Real.exp (-2 * (mu_pat : ℝ))) := by
        linarith only [Real.add_one_le_exp (-Real.exp (-2 * (mu_pat : ℝ)))]
      have h2 : Real.exp (-2 * q) ≤ Real.exp (-2 * (mu_pat : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hmu_le])
      exact h1.trans (Real.exp_le_exp.mpr (by linarith only [h2]))
    have h1_nn : 0 ≤ 1 - Real.exp (-2 * (mu_pat : ℝ)) := by
      have hmu0 : (0 : ℝ) ≤ (mu_pat : ℝ) := Nat.cast_nonneg _
      have h1 : Real.exp (-2 * (mu_pat : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hmu0])
      linarith only [h1]
    have hmt_ge : 16 * q ^ (4 * E0 + 8) * Real.exp (3 * q) ≤ ((m - t_bad : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht_le]
      have h2 : 2 * (t_bad : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2tbad_le_m
      linarith only [hm_lb, h2]
    have hpow2 : (1 - Real.exp (-2 * (mu_pat : ℝ))) ^ (m - t_bad) ≤ Real.exp (-16 * q ^ (4 * E0 + 8) * Real.exp q) := by
      calc (1 - Real.exp (-2 * (mu_pat : ℝ))) ^ (m - t_bad)
          ≤ (Real.exp (-Real.exp (-2 * q))) ^ (m - t_bad) := pow_le_pow_left₀ h1_nn h1_le_exp _
        _ = Real.exp (-((m - t_bad : ℕ) : ℝ) * Real.exp (-2 * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(16 * q ^ (4 * E0 + 8) * Real.exp (3 * q)) * Real.exp (-2 * q)) :=
            Real.exp_le_exp.mpr (by
              have h1 := mul_le_mul_of_nonneg_right hmt_ge (Real.exp_pos (-2 * q)).le
              linarith only [h1])
        _ = Real.exp (-16 * q ^ (4 * E0 + 8) * Real.exp q) := by
            congr 1
            rw [show -(16 * q ^ (4 * E0 + 8) * Real.exp (3 * q)) * Real.exp (-2 * q) =
              -16 * q ^ (4 * E0 + 8) * (Real.exp (3 * q) * Real.exp (-2 * q)) by ring, ← Real.exp_add]
            congr 2; ring
    have hpow1 : (m : ℝ) ^ t_bad ≤ Real.exp ((4 * E0 + 17) * (C_tb : ℝ) * q ^ (E0 + 2)) := by
      calc (m : ℝ) ^ t_bad ≤ (Real.exp ((4 * E0 + 17) * q)) ^ t_bad := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_ub _
        _ = Real.exp ((t_bad : ℝ) * ((4 * E0 + 17) * q)) := (Real.exp_nat_mul _ t_bad).symm
        _ ≤ Real.exp ((4 * E0 + 17) * (C_tb : ℝ) * q ^ (E0 + 2)) := Real.exp_le_exp.mpr (by
            have hnn : (0 : ℝ) ≤ (4 * E0 + 17 : ℝ) * q :=
              mul_nonneg (by linarith only [show (0 : ℝ) ≤ (E0 : ℝ) by exact Nat.cast_nonneg _]) hq_pos.le
            have h1 := mul_le_mul_of_nonneg_right htbad_ub hnn
            have h2 : (C_tb : ℝ) * q ^ (E0 + 1) * ((4 * E0 + 17) * q) = (4 * E0 + 17) * (C_tb : ℝ) * q ^ (E0 + 2) := by
              rw [pow_succ]; ring
            linarith only [h1, h2])
    have hexp_le : (4 * E0 + 17) * (C_tb : ℝ) * q ^ (E0 + 2) + -16 * q ^ (4 * E0 + 8) * Real.exp q ≤ -8 * q ^ 5 - 3 := by
      have hA : (4 * E0 + 17) * (C_tb : ℝ) * q ^ (E0 + 2) ≤ 8 * q ^ (4 * E0 + 8) * Real.exp q := by
        have h1 : (4 * E0 + 17) * (C_tb : ℝ) ≤ q := by
          have hnat : (4 * E0 + 17) * C_tb ≤ patternQ0 b E0 v_max := by
            have hle1 : 4 * E0 + 17 ≤ 100 * (4 * E0 + 20) := by omega
            have hle2 : (4 * E0 + 17) * C_tb ≤ 100 * (4 * E0 + 20) * C_tb := Nat.mul_le_mul_right C_tb hle1
            omega
          exact le_trans (by exact_mod_cast hnat) hq_ge
        have h2 : q ≤ Real.exp q := by linarith only [Real.add_one_le_exp q]
        have h3 : q ^ (E0 + 2) ≤ q ^ (4 * E0 + 8) := pow_le_pow_right₀ hq_1 (by omega)
        have h4 : (4 * E0 + 17) * (C_tb : ℝ) * q ^ (E0 + 2) ≤ Real.exp q * q ^ (4 * E0 + 8) :=
          mul_le_mul (h1.trans h2) h3 (pow_nonneg hq_pos.le _) (Real.exp_pos _).le
        have hnn : (0 : ℝ) ≤ q ^ (4 * E0 + 8) * Real.exp q :=
          mul_nonneg (pow_nonneg hq_pos.le (4 * E0 + 8)) (Real.exp_pos q).le
        linarith only [h4, hnn, show Real.exp q * q ^ (4 * E0 + 8) = q ^ (4 * E0 + 8) * Real.exp q by ring]
      have hB : 8 * q ^ 5 + 3 ≤ 8 * q ^ (4 * E0 + 8) * Real.exp q := by
        have h1 : q ^ 5 ≤ q ^ (4 * E0 + 8) := pow_le_pow_right₀ hq_1 (by omega)
        have h2 : (2 : ℝ) ≤ Real.exp q := hexp_1_ge2.trans (Real.exp_le_exp.mpr hq_1)
        have h3 : (1 : ℝ) ≤ q ^ 5 := one_le_pow₀ hq_1
        nlinarith only [h1, h2, h3]
      linarith only [hA, hB]
    calc (m : ℝ) ^ t_bad * (1 - Real.exp (-2 * (mu_pat : ℝ))) ^ (m - t_bad)
        ≤ Real.exp ((4 * E0 + 17) * (C_tb : ℝ) * q ^ (E0 + 2)) * Real.exp (-16 * q ^ (4 * E0 + 8) * Real.exp q) :=
          mul_le_mul hpow1 hpow2 (pow_nonneg h1_nn _) (Real.exp_pos _).le
      _ = Real.exp ((4 * E0 + 17) * (C_tb : ℝ) * q ^ (E0 + 2) + -16 * q ^ (4 * E0 + 8) * Real.exp q) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-8 * q ^ 5 - 3) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-3) * Real.exp (-8 * q ^ 5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 8 : ℝ) * Real.exp (-8 * q ^ 5) := mul_le_mul_of_nonneg_right hexp_neg3 (Real.exp_pos _).le
  exact ⟨hterm3, hterm4, hterm5⟩

/-- Universal Pattern Realization Failure Bound (Main Theorem of Module 3E):
For every rational a/b (1 ≤ a < b), there exists N0 such that for all n ≥ N0 and every
TreePattern P with |OmegaV|, |P.U|, |forbH1| + 2|forbH0| ≤ (log n)^(1/4) and any fixed
edges E_U on P.U, the failure probability of RealizePattern is ≤ exp(-8 * (log n)^(5/4)). -/

private theorem solve_H4 : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H4 := by
  intro a b E0 vmax ha hab hE0 hvmax
  refine ⟨Nat.ceil (Real.exp ((patternQ0 b E0 vmax : ℝ) ^ 4)) + 10, fun n hn => ?_⟩
  refine ⟨patternM E0 n, patternKsf b E0 n, ?_⟩
  have hlog_nn : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact Real.rpow_nonneg (Real.log_nonneg hn1) _
  have h0_le : ((0 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by simpa using hlog_nn
  obtain ⟨hm_pos, _, _, _, hs1_bound⟩ :=
    pattern_numeric_step1 (vP := 0) (Ucard := 0) ha hab hE0 hvmax hn h0_le h0_le
  obtain ⟨hk_ge, h2tbad_le_m, hp_half, _, _⟩ :=
    pattern_numeric_step3a (vP := 0) (Ucard := 0) (mu_pat := 0) ha hab hE0 hvmax hn h0_le h0_le h0_le
  refine ⟨hm_pos, hk_ge, h2tbad_le_m, hp_half, hs1_bound, fun vP Uc mu hvP hUc hmu => ?_⟩
  obtain ⟨_, hU_half, hnat_block, hsmall_s1, _⟩ :=
    pattern_numeric_step1 ha hab hE0 hvmax hn hvP hUc
  obtain ⟨_, _, _, hterm1, hterm2⟩ :=
    pattern_numeric_step3a ha hab hE0 hvmax hn hvP hUc hmu
  obtain ⟨hterm3, hterm4, hterm5⟩ :=
    pattern_numeric_step3b ha hab hE0 hvmax hn hmu h2tbad_le_m
  exact ⟨hU_half, hnat_block, hsmall_s1, hterm1, hterm2, hterm3, hterm4, hterm5⟩

end ShelahSpencerStepH4

theorem OMA.solution : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H4 :=
  ShelahSpencerStepH4.solve_H4
