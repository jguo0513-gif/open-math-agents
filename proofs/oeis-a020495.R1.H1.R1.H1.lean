import OMAReductions.R_oeis_a020495_R1_H1_R1
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Fixed-argument positive convergence of the prime-ordered Euler product for
Hardy-Littlewood Conjecture H (OEIS A020495), step R1.H1.R1.H1.

For any nonsquare natural number n >= 2, we construct the real non-principal
Dirichlet character modulo 4n given on odd coprime inputs by the Jacobi symbol
(n | m), deduce non-vanishing of L(1, chi) from Mathlib, apply Mertens' 1874
Dirichlet-hyperbola argument with Chebyshev's bounds to show convergence of
the prime sum of (n | p) / p, and exponentiate the logarithmic Euler product.
-/

namespace OeisA020495H1

open Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt

/-! ### Section 1: Discrete Abel summation -/

private lemma sum_by_parts (a g : ℕ → ℝ) (N₁ N₂ : ℕ) (h : N₁ < N₂) :
    let A := fun k => ∑ m ∈ Icc 1 k, a m
    ∑ k ∈ Ioc N₁ N₂, a k * g k =
      A N₂ * g N₂ - A N₁ * g (N₁ + 1) +
        ∑ k ∈ Ico (N₁ + 1) N₂, A k * (g k - g (k + 1)) := by
  intro A
  induction N₂, h using Nat.le_induction with
  | base =>
    have hIoc : Ioc N₁ (N₁ + 1) = {N₁ + 1} := by
      ext x; simp
    have hA : A (N₁ + 1) = A N₁ + a (N₁ + 1) := by
      change ∑ m ∈ Icc 1 (N₁ + 1), a m = ∑ m ∈ Icc 1 N₁, a m + a (N₁ + 1)
      have hset : Icc 1 (N₁ + 1) = insert (N₁ + 1) (Icc 1 N₁) := by
        ext x; simp; omega
      rw [hset, sum_insert (by simp)]
      ring
    rw [hIoc, sum_singleton, Ico_self, sum_empty, hA]
    ring
  | succ k hk ih =>
    have hIoc : Ioc N₁ (k + 1) = insert (k + 1) (Ioc N₁ k) := by
      ext x; simp; omega
    have hIco : Ico (N₁ + 1) (k + 1) = insert k (Ico (N₁ + 1) k) := by
      ext x; simp; omega
    have hA : A (k + 1) = A k + a (k + 1) := by
      change ∑ m ∈ Icc 1 (k + 1), a m = ∑ m ∈ Icc 1 k, a m + a (k + 1)
      have hset : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp; omega
      rw [hset, sum_insert (by simp)]
      ring
    rw [hIoc, sum_insert (by simp), ih, hIco, sum_insert (by simp), hA]
    ring

private lemma sum_Ico_telescope (g : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ k ∈ Ico a b, (g k - g (k + 1)) = g a - g b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Ico a (k + 1) = insert k (Ico a k) := by
      ext x; simp; omega
    rw [hIco, sum_insert (by simp), ih]
    ring

private lemma abel_sum_bound (a g : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ k, |∑ m ∈ Icc 1 k, a m| ≤ M)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hg_nonneg : ∀ k, N₁ + 1 ≤ k → k ≤ N₂ → 0 ≤ g k)
    (hg_anti : ∀ k, N₁ + 1 ≤ k → k < N₂ → g (k + 1) ≤ g k)
    (hg_start : 0 ≤ g (N₁ + 1)) :
    |∑ k ∈ Ioc N₁ N₂, a k * g k| ≤ 2 * M * g (N₁ + 1) := by
  rcases hN.eq_or_lt with rfl | hlt
  · simp; positivity
  · set A : ℕ → ℝ := fun k => ∑ m ∈ Icc 1 k, a m
    have hsbp := sum_by_parts a g N₁ N₂ hlt
    dsimp only at hsbp
    rw [hsbp]
    have h1 : |A N₂ * g N₂| ≤ M * g N₂ := by
      rw [abs_mul, abs_of_nonneg (hg_nonneg N₂ (by omega) le_rfl)]
      exact mul_le_mul_of_nonneg_right (hA N₂) (hg_nonneg N₂ (by omega) le_rfl)
    have h2 : |A N₁ * g (N₁ + 1)| ≤ M * g (N₁ + 1) := by
      rw [abs_mul, abs_of_nonneg hg_start]
      exact mul_le_mul_of_nonneg_right (hA N₁) hg_start
    have h3 : |∑ k ∈ Ico (N₁ + 1) N₂, A k * (g k - g (k + 1))| ≤
        M * (g (N₁ + 1) - g N₂) := by
      calc |∑ k ∈ Ico (N₁ + 1) N₂, A k * (g k - g (k + 1))|
          ≤ ∑ k ∈ Ico (N₁ + 1) N₂, |A k * (g k - g (k + 1))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Ico (N₁ + 1) N₂, M * (g k - g (k + 1)) := by
            refine sum_le_sum fun k hk => ?_
            have hk' := mem_Ico.mp hk
            have hd : 0 ≤ g k - g (k + 1) := sub_nonneg.mpr (hg_anti k hk'.1 hk'.2)
            rw [abs_mul, abs_of_nonneg hd]
            exact mul_le_mul_of_nonneg_right (hA k) hd
        _ = M * ∑ k ∈ Ico (N₁ + 1) N₂, (g k - g (k + 1)) := by rw [← mul_sum]
        _ = M * (g (N₁ + 1) - g N₂) := by
            rw [sum_Ico_telescope g (N₁ + 1) N₂ (by omega)]
    calc |A N₂ * g N₂ - A N₁ * g (N₁ + 1) +
            ∑ k ∈ Ico (N₁ + 1) N₂, A k * (g k - g (k + 1))|
        ≤ |A N₂ * g N₂ - A N₁ * g (N₁ + 1)| +
            |∑ k ∈ Ico (N₁ + 1) N₂, A k * (g k - g (k + 1))| := abs_add_le _ _
      _ ≤ |A N₂ * g N₂| + |A N₁ * g (N₁ + 1)| +
            |∑ k ∈ Ico (N₁ + 1) N₂, A k * (g k - g (k + 1))| := by
            linarith [abs_sub (A N₂ * g N₂) (A N₁ * g (N₁ + 1))]
      _ ≤ M * g N₂ + M * g (N₁ + 1) + M * (g (N₁ + 1) - g N₂) := by linarith
      _ = 2 * M * g (N₁ + 1) := by ring

/-! ### Section 2: Quadratic Dirichlet character modulo 4n -/

private lemma odd_of_coprime_four_mul {m n : ℕ} (h : m.Coprime (4 * n)) : Odd m := by
  have h2 : m.Coprime 2 := h.coprime_dvd_right (by use 2 * n; ring)
  rw [Nat.odd_iff]
  by_contra hc
  have hd : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  have : 2 ∣ Nat.gcd m 2 := Nat.dvd_gcd hd dvd_rfl
  rw [h2] at this
  omega

private def quadUnitHom (n : ℕ) (hn : 2 ≤ n) : (ZMod (4 * n))ˣ →* ℂˣ :=
  haveI : NeZero (4 * n) := ⟨by omega⟩
  { toFun := fun u =>
      let cop : u.val.val.Coprime (4 * n) :=
        (ZMod.isUnit_iff_coprime u.val.val (4 * n)).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      let cop_n : (n : ℤ).gcd u.val.val = 1 := by
        rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
        exact cop.coprime_dvd_right (dvd_mul_left n 4)
      let j : ℂ := (jacobiSym (n : ℤ) u.val.val : ℂ)
      have hj : j * j = 1 := by
        have hsq : jacobiSym (n : ℤ) u.val.val * jacobiSym (n : ℤ) u.val.val = 1 := by
          rw [← pow_two]; exact jacobiSym.sq_one cop_n
        change ((jacobiSym (n : ℤ) u.val.val : ℂ) * (jacobiSym (n : ℤ) u.val.val : ℂ)) = 1
        exact_mod_cast hsq
      ⟨j, j, hj, hj⟩
    map_one' := by
      ext
      simp only [Units.val_one, Units.val_mk]
      have hval : (1 : ZMod (4 * n)).val = 1 := by
        haveI : Fact (1 < 4 * n) := ⟨by omega⟩
        exact ZMod.val_one (4 * n)
      rw [hval, jacobiSym.one_right]
      simp
    map_mul' := fun u v => by
      ext
      simp only [Units.val_mul, Units.val_mk]
      have hu : u.val.val.Coprime (4 * n) :=
        (ZMod.isUnit_iff_coprime u.val.val (4 * n)).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      have hv : v.val.val.Coprime (4 * n) :=
        (ZMod.isUnit_iff_coprime v.val.val (4 * n)).mp (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)
      have hu_odd : Odd u.val.val := odd_of_coprime_four_mul hu
      have hv_odd : Odd v.val.val := odd_of_coprime_four_mul hv
      have hu_ne : u.val.val ≠ 0 := by rcases hu_odd with ⟨t, ht⟩; omega
      have hv_ne : v.val.val ≠ 0 := by rcases hv_odd with ⟨t, ht⟩; omega
      rw [ZMod.val_mul]
      have hmod := jacobiSym.mod_right' n (hu_odd.mul hv_odd)
      rw [← hmod, jacobiSym.mul_right' (n : ℤ) hu_ne hv_ne]
      push_cast
      rfl }

private noncomputable def quadChar (n : ℕ) (hn : 2 ≤ n) : DirichletCharacter ℂ (4 * n) :=
  MulChar.ofUnitHom (quadUnitHom n hn)

private lemma quadChar_apply_nat {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    quadChar n hn (m : ZMod (4 * n)) =
      if m.Coprime (4 * n) then (jacobiSym (n : ℤ) m : ℂ) else 0 := by
  haveI : NeZero (4 * n) := ⟨by omega⟩
  by_cases hm : m.Coprime (4 * n)
  · rw [if_pos hm]
    have hu : IsUnit (m : ZMod (4 * n)) := (ZMod.isUnit_iff_coprime m (4 * n)).mpr hm
    rw [show (m : ZMod (4 * n)) = (hu.unit : ZMod (4 * n)) from rfl]
    rw [quadChar, MulChar.ofUnitHom_coe]
    change (jacobiSym (n : ℤ) ((m : ZMod (4 * n)).val) : ℂ) = (jacobiSym (n : ℤ) m : ℂ)
    rw [ZMod.val_natCast]
    have hmod := jacobiSym.mod_right' n (odd_of_coprime_four_mul hm)
    exact_mod_cast hmod.symm
  · rw [if_neg hm]
    have hnu : ¬ IsUnit (m : ZMod (4 * n)) := mt (ZMod.isUnit_iff_coprime m (4 * n)).mp hm
    exact MulChar.map_nonunit (quadChar n hn) hnu

private noncomputable def quadReal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) : ℝ :=
  if m.Coprime (4 * n) then (jacobiSym (n : ℤ) m : ℝ) else 0

private lemma quadChar_eq_ofReal {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    quadChar n hn (m : ZMod (4 * n)) = (quadReal n hn m : ℂ) := by
  rw [quadChar_apply_nat, quadReal]
  split_ifs <;> simp

private lemma abs_quadReal_le_one {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    |quadReal n hn m| ≤ 1 := by
  unfold quadReal
  split_ifs
  · rcases jacobiSym.trichotomy (n : ℤ) m with h | h | h <;> simp [h]
  · norm_num

private lemma quadReal_mul {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) :
    quadReal n hn (a * b) = quadReal n hn a * quadReal n hn b := by
  have h := congrArg Complex.re (show quadChar n hn ((a * b : ℕ) : ZMod (4 * n)) =
      quadChar n hn (a : ZMod (4 * n)) * quadChar n hn (b : ZMod (4 * n)) by
    rw [Nat.cast_mul, map_mul])
  rw [quadChar_eq_ofReal, quadChar_eq_ofReal, quadChar_eq_ofReal] at h
  exact_mod_cast h

private lemma quadReal_prime {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    quadReal n hn p = (jacobiSym (n : ℤ) p : ℝ) := by
  unfold quadReal
  by_cases hd : p ∣ n
  · have hnc : ¬ p.Coprime (4 * n) := fun hc => by
      have hdvd : p ∣ Nat.gcd p (4 * n) := Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_right hd 4)
      rw [hc] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [if_neg hnc]
    haveI : NeZero p := ⟨by omega⟩
    have hj : jacobiSym (n : ℤ) p = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
      intro hg
      have hdvd : p ∣ Nat.gcd n p := Nat.dvd_gcd hd dvd_rfl
      rw [hg] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    simp [hj]
  · have hc4 : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr fun h4 => by
      have hp4 : p ≤ 4 := Nat.le_of_dvd (by omega) h4
      interval_cases p
      · exact absurd h4 (by decide)
      · exact absurd hp (by decide)
    have hcn : p.Coprime n := hp.coprime_iff_not_dvd.mpr hd
    rw [if_pos (hc4.mul_right hcn)]

/-! ### Section 3: Non-principality of quadChar for nonsquare n -/

private lemma exists_prime_odd_factorization {n : ℕ} (hn0 : n ≠ 0) (hn : ¬ IsSquare n) :
    ∃ r : ℕ, r.Prime ∧ Odd (n.factorization r) := by
  by_contra hall
  push_neg at hall
  have hev : ∀ r ∈ n.primeFactors, Even (n.factorization r) := fun r hr =>
    Nat.not_odd_iff_even.mp (hall r (Nat.prime_of_mem_primeFactors hr))
  set t : ℕ := ∏ r ∈ n.primeFactors, r ^ (n.factorization r / 2)
  have ht2 : t * t = n := by
    calc t * t = t ^ 2 := by ring
      _ = ∏ r ∈ n.primeFactors, (r ^ (n.factorization r / 2)) ^ 2 := by
          rw [Finset.prod_pow]
      _ = ∏ r ∈ n.primeFactors, r ^ (n.factorization r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          rw [← pow_mul]
          congr 1
          rcases hev r hr with ⟨j, hj⟩
          omega
      _ = n := by
          have := Nat.factorization_prod_pow_eq_self hn0
          simpa [Finsupp.prod, Nat.support_factorization] using this
  exact hn ⟨t, ht2.symm⟩

private lemma exists_nonsquare_zmod_prime {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∃ y : ZMod r, ¬ IsSquare y := by
  haveI : Fact r.Prime := ⟨hr⟩
  have hne : (1 : ZMod r) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod r) = 0 := by
      have : (1 : ZMod r) + 1 = 0 := by rw [← sub_neg_eq_add, sub_eq_zero]; exact h
      simpa [one_add_one_eq_two] using this
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2
    have hle := Nat.le_of_dvd (by omega) hd
    have hge := hr.two_le
    omega
  have hni : ¬ Function.Injective (fun x : ZMod r => x ^ 2) := by
    intro hinj
    exact hne (hinj (by ring : (1 : ZMod r) ^ 2 = (-1 : ZMod r) ^ 2))
  have hns : ¬ Function.Surjective (fun x : ZMod r => x ^ 2) :=
    mt Finite.injective_iff_surjective.mpr hni
  rw [Function.Surjective] at hns
  push_neg at hns
  obtain ⟨y, hy⟩ := hns
  refine ⟨y, ?_⟩
  rintro ⟨x, hx⟩
  exact hy x (by rw [pow_two, ← hx])

private lemma jacobiSym_two_eq_one_of_mod_eight {m : ℕ} (hm : m % 8 = 1) :
    jacobiSym (2 : ℤ) m = 1 := by
  have hodd : Odd m := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.at_two hodd]
  have : (m : ZMod 8) = 1 := by
    rw [← ZMod.natCast_mod, hm]
    rfl
  rw [this]
  decide

private lemma jacobiSym_two_eq_neg_one_of_mod_eight {m : ℕ} (hm : m % 8 = 5) :
    jacobiSym (2 : ℤ) m = -1 := by
  have hodd : Odd m := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.at_two hodd]
  have : (m : ZMod 8) = 5 := by
    rw [← ZMod.natCast_mod, hm]
    rfl
  rw [this]
  decide

private lemma quadChar_ne_one {n : ℕ} (hn2 : 2 ≤ n) (hn : ¬ IsSquare n) :
    quadChar n hn2 ≠ 1 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨r, hr, hk_odd⟩ := exists_prime_odd_factorization hn0 hn
  set k := n.factorization r
  set w := n / r ^ k
  have hpow_dvd : r ^ k ∣ n := Nat.ordProj_dvd n r
  have hnw : r ^ k * w = n := Nat.mul_div_cancel' hpow_dvd
  have hw0 : w ≠ 0 := by
    intro h; rw [h, mul_zero] at hnw; exact hn0 hnw.symm
  have hr_ndvd_w : ¬ r ∣ w := by
    intro hd
    have h1 : r ^ (k + 1) ∣ n := by
      rw [← hnw, pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
    have h2 : k + 1 ≤ n.factorization r :=
      (hr.pow_dvd_iff_le_factorization hn0).mp h1
    omega
  have hr_cop_w : r.Coprime w := hr.coprime_iff_not_dvd.mpr hr_ndvd_w
  have hex : ∃ m : ℕ, m.Coprime (4 * n) ∧ jacobiSym (n : ℤ) m = -1 := by
    by_cases hr2 : r = 2
    · subst hr2
      have hw_odd : Odd w := by
        rw [Nat.odd_iff]
        by_contra hc
        exact hr_ndvd_w (Nat.dvd_of_mod_eq_zero (by omega))
      have hcop8w : Nat.Coprime 8 w := by
        have h2w : Nat.Coprime 2 w := hr_cop_w
        simpa using h2w.pow_left 3
      let m := (Nat.chineseRemainder hcop8w 5 1).val
      have hm8 : m ≡ 5 [MOD 8] := (Nat.chineseRemainder hcop8w 5 1).property.1
      have hmw : m ≡ 1 [MOD w] := (Nat.chineseRemainder hcop8w 5 1).property.2
      have hm_mod8 : m % 8 = 5 := by simpa [Nat.ModEq] using hm8
      have hm_mod4 : m % 4 = 1 := by omega
      have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
      have hm_ne0 : m ≠ 0 := by omega
      have hm_cop4 : m.Coprime 4 := by
        have hm2 : m.Coprime 2 := by
          rw [Nat.coprime_comm]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        simpa using hm2.pow_right 2
      have hm_cop2k : m.Coprime (2 ^ k) := by
        have hm2 : m.Coprime 2 := by
          rw [Nat.coprime_comm]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        exact hm2.pow_right k
      have hm_copw : m.Coprime w := by
        rw [Nat.Coprime, Nat.ModEq.gcd_eq hmw]
        simp
      have hm_cop : m.Coprime (4 * n) := by
        rw [← hnw]
        exact hm_cop4.mul_right (hm_cop2k.mul_right hm_copw)
      refine ⟨m, hm_cop, ?_⟩
      have hsplit : jacobiSym (n : ℤ) m = jacobiSym (2 : ℤ) m ^ k * jacobiSym (w : ℤ) m := by
        rw [← hnw]
        push_cast
        rw [jacobiSym.mul_left, jacobiSym.pow_left]
      have h2m : jacobiSym (2 : ℤ) m = -1 := jacobiSym_two_eq_neg_one_of_mod_eight hm_mod8
      have hwm : jacobiSym (w : ℤ) m = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' hw_odd hm_mod4]
        rw [jacobiSym.mod_left' (show (m : ℤ) % w = (1 : ℤ) % w by
          exact_mod_cast hmw)]
        exact jacobiSym.one_left w
      rw [hsplit, h2m, hwm, mul_one, Odd.neg_one_pow hk_odd]
    · haveI : Fact r.Prime := ⟨hr⟩
      have hr_odd : Odd r := hr.odd_of_ne_two hr2
      obtain ⟨y, hy⟩ := exists_nonsquare_zmod_prime hr hr2
      set b : ℕ := y.val
      have hb_cast : ((b : ℤ) : ZMod r) = y := by
        simp [b, ZMod.natCast_zmod_val]
      have hjb : jacobiSym (b : ℤ) r = -1 := by
        rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, hb_cast]
        exact hy
      have hb_cop_r : b.Coprime r := by
        have hnz : jacobiSym (b : ℤ) r ≠ 0 := by rw [hjb]; norm_num
        have hg : (b : ℤ).gcd r = 1 := by
          by_contra hc
          exact hnz ((jacobiSym.eq_zero_iff_not_coprime).mpr hc)
        simpa [Int.gcd_natCast_natCast] using hg
      have hr_cop8 : r.Coprime 8 := by
        have hr_cop2 : r.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h; exact hr2 this.symm).symm
        simpa using hr_cop2.pow_right 3
      have hr_cop8w : r.Coprime (8 * w) := hr_cop8.mul_right hr_cop_w
      let m := (Nat.chineseRemainder hr_cop8w b 1).val
      have hmr : m ≡ b [MOD r] := (Nat.chineseRemainder hr_cop8w b 1).property.1
      have hm8w : m ≡ 1 [MOD 8 * w] := (Nat.chineseRemainder hr_cop8w b 1).property.2
      have hm8 : m ≡ 1 [MOD 8] := hm8w.of_dvd (dvd_mul_right 8 w)
      have hmw : m ≡ 1 [MOD w] := hm8w.of_dvd (dvd_mul_left w 8)
      have hm_mod8 : m % 8 = 1 := by simpa [Nat.ModEq] using hm8
      have hm_mod4 : m % 4 = 1 := by omega
      have hm_cop4 : m.Coprime 4 := by
        have hm2 : m.Coprime 2 := by
          rw [Nat.coprime_comm]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        simpa using hm2.pow_right 2
      have hm_copr : m.Coprime r := by
        rw [Nat.Coprime, Nat.ModEq.gcd_eq hmr]
        exact hb_cop_r
      have hm_copw : m.Coprime w := by
        rw [Nat.Coprime, Nat.ModEq.gcd_eq hmw]
        simp
      have hm_cop : m.Coprime (4 * n) := by
        rw [← hnw]
        exact hm_cop4.mul_right ((hm_copr.pow_right k).mul_right hm_copw)
      refine ⟨m, hm_cop, ?_⟩
      set a := w.factorization 2
      set w₀ := w / 2 ^ a
      have hw_split : 2 ^ a * w₀ = w := Nat.mul_div_cancel' (Nat.ordProj_dvd w 2)
      have hw₀_odd : Odd w₀ := by
        rw [Nat.odd_iff]
        by_contra hc
        have hd : 2 ∣ w₀ := Nat.dvd_of_mod_eq_zero (by omega)
        have h1 : 2 ^ (a + 1) ∣ w := by
          rw [← hw_split, pow_succ]
          exact Nat.mul_dvd_mul_left _ hd
        have h2 : a + 1 ≤ w.factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hw0).mp h1
        omega
      have hmw₀ : m ≡ 1 [MOD w₀] := hmw.of_dvd ⟨2 ^ a, by rw [mul_comm, hw_split]⟩
      have h2m : jacobiSym (2 : ℤ) m = 1 := jacobiSym_two_eq_one_of_mod_eight hm_mod8
      have hw₀m : jacobiSym (w₀ : ℤ) m = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' hw₀_odd hm_mod4]
        rw [jacobiSym.mod_left' (show (m : ℤ) % w₀ = (1 : ℤ) % w₀ by
          exact_mod_cast hmw₀)]
        exact jacobiSym.one_left w₀
      have hwm : jacobiSym (w : ℤ) m = 1 := by
        rw [← hw_split]
        push_cast
        rw [jacobiSym.mul_left, jacobiSym.pow_left, h2m, hw₀m]
        simp
      have hrm : jacobiSym (r : ℤ) m = -1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' hr_odd hm_mod4]
        rw [jacobiSym.mod_left' (show (m : ℤ) % r = (b : ℤ) % r by
          exact_mod_cast hmr)]
        exact hjb
      rw [← hnw]
      push_cast
      rw [jacobiSym.mul_left, jacobiSym.pow_left, hrm, hwm, mul_one, Odd.neg_one_pow hk_odd]
  obtain ⟨m, hm_cop, hjm⟩ := hex
  intro h1
  have hv := congrArg (fun ψ : DirichletCharacter ℂ (4 * n) => ψ (m : ZMod (4 * n))) h1
  rw [quadChar_apply_nat, if_pos hm_cop, hjm] at hv
  have hu : IsUnit (m : ZMod (4 * n)) := (ZMod.isUnit_iff_coprime m (4 * n)).mpr hm_cop
  rw [MulChar.one_apply hu] at hv
  norm_num at hv

/-! ### Section 4: Bounded character partial sums -/

private lemma quadReal_block_sum_zero {n : ℕ} (hn2 : 2 ≤ n) (hχ : quadChar n hn2 ≠ 1) (a : ℕ) :
    ∑ j ∈ range (4 * n), quadReal n hn2 (a + j) = 0 := by
  haveI : NeZero (4 * n) := ⟨by omega⟩
  have hsum_zmod : ∑ x : ZMod (4 * n), quadChar n hn2 x = 0 :=
    MulChar.sum_eq_zero_of_ne_one hχ
  have hbij : ∑ j ∈ range (4 * n), quadChar n hn2 ((a + j : ℕ) : ZMod (4 * n)) =
      ∑ x : ZMod (4 * n), quadChar n hn2 x := by
    refine Finset.sum_bij (fun j _ => ((a + j : ℕ) : ZMod (4 * n))) ?_ ?_ ?_ ?_
    · intro j _; exact mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := mem_range.mp hj₁
      have h2 := mem_range.mp hj₂
      have hm : (a + j₁) % (4 * n) = (a + j₂) % (4 * n) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
      have hme : (a + j₁) ≡ (a + j₂) [MOD 4 * n] := hm
      have hje : j₁ ≡ j₂ [MOD 4 * n] := Nat.ModEq.add_left_cancel' a hme
      change j₁ % (4 * n) = j₂ % (4 * n) at hje
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hje
    · intro x _
      set j : ℕ := (x - (a : ZMod (4 * n))).val
      refine ⟨j, mem_range.mpr (ZMod.val_lt _), ?_⟩
      simp [j, ZMod.natCast_zmod_val]
    · intro j _; rfl
  rw [hsum_zmod] at hbij
  have hre := congrArg Complex.re hbij
  simp only [Complex.zero_re] at hre
  convert hre using 1
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [quadChar_eq_ofReal]
  simp

private lemma abs_quadReal_partial_sum_le {n : ℕ} (hn2 : 2 ≤ n) (hχ : quadChar n hn2 ≠ 1)
    (N : ℕ) : |∑ m ∈ Icc 1 N, quadReal n hn2 m| ≤ (4 * n : ℝ) := by
  set q := 4 * n
  have hq : 0 < q := by omega
  have hblocks : ∀ t : ℕ, ∑ m ∈ Icc 1 (t * q), quadReal n hn2 m = 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hsplit : Icc 1 ((t + 1) * q) = Icc 1 (t * q) ∪ Ioc (t * q) ((t + 1) * q) := by
        ext x; simp only [mem_Icc, mem_union, mem_Ioc]
        have hle : t * q ≤ (t + 1) * q := Nat.mul_le_mul_right q (Nat.le_succ t)
        omega
      have hdisj : Disjoint (Icc 1 (t * q)) (Ioc (t * q) ((t + 1) * q)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      rw [hsplit, sum_union hdisj, ih, zero_add]
      have hshift : ∑ m ∈ Ioc (t * q) ((t + 1) * q), quadReal n hn2 m =
          ∑ j ∈ range q, quadReal n hn2 ((t * q + 1) + j) := by
        have hmul : (t + 1) * q = t * q + q := Nat.succ_mul t q
        refine Finset.sum_bij (fun m _ => m - (t * q + 1)) ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_Ioc, mem_range] at hm ⊢; omega
        · intro m₁ h₁ m₂ h₂ heq; simp only [mem_Ioc] at h₁ h₂; omega
        · intro j hj; simp only [mem_range] at hj
          exact ⟨t * q + 1 + j, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; simp only [mem_Ioc] at hm; congr 1; omega
      rw [hshift]
      exact quadReal_block_sum_zero hn2 hχ (t * q + 1)
  set t := N / q
  set r := N % q
  have hN : N = t * q + r := by
    have := Nat.div_add_mod N q
    rw [mul_comm] at this
    exact this.symm
  have hr : r < q := Nat.mod_lt N hq
  have hsplit : Icc 1 N = Icc 1 (t * q) ∪ Ioc (t * q) N := by
    ext x; simp; omega
  have hdisj : Disjoint (Icc 1 (t * q)) (Ioc (t * q) N) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  rw [hsplit, sum_union hdisj, hblocks t, zero_add]
  calc |∑ m ∈ Ioc (t * q) N, quadReal n hn2 m|
      ≤ ∑ m ∈ Ioc (t * q) N, |quadReal n hn2 m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Ioc (t * q) N, (1 : ℝ) := sum_le_sum fun m _ => abs_quadReal_le_one hn2 m
    _ = ((Ioc (t * q) N).card : ℝ) := by simp
    _ = (r : ℝ) := by rw [Nat.card_Ioc]; congr 1; omega
    _ ≤ (q : ℝ) := by exact_mod_cast hr.le
    _ = (4 * n : ℝ) := by push_cast [q]; ring

/-! ### Section 5: Convergence of S(N) to L(1, chi) != 0 -/

private lemma LFunction_one_eq_lim_and_ne_zero {n : ℕ} (hn2 : 2 ≤ n) (hn : ¬ IsSquare n) :
    let q : ℝ := (4 * n : ℝ)
    let S : ℕ → ℝ := fun N => ∑ m ∈ Icc 1 N, quadReal n hn2 m / (m : ℝ)
    ∃ L₀ : ℝ, L₀ ≠ 0 ∧ Tendsto S atTop (nhds L₀) ∧
      ∀ N : ℕ, |L₀ - S N| ≤ 2 * q / ((N : ℝ) + 1) := by
  intro q S
  haveI : NeZero (4 * n) := ⟨by omega⟩
  have hχ : quadChar n hn2 ≠ 1 := quadChar_ne_one hn2 hn
  have hq_pos : 0 < q := by positivity
  have hA : ∀ k, |∑ m ∈ Icc 1 k, quadReal n hn2 m| ≤ q := by
    intro k
    simpa [q] using abs_quadReal_partial_sum_le hn2 hχ k
  have hS_diff : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → |S N₂ - S N₁| ≤ 2 * q / ((N₁ : ℝ) + 1) := by
    intro N₁ N₂ hN
    have hsub : S N₂ - S N₁ = ∑ k ∈ Ioc N₁ N₂, quadReal n hn2 k * ((k : ℝ)⁻¹) := by
      have hsplit : Icc 1 N₂ = Icc 1 N₁ ∪ Ioc N₁ N₂ := by
        ext x; simp; omega
      have hdisj : Disjoint (Icc 1 N₁) (Ioc N₁ N₂) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      simp only [S, div_eq_mul_inv]
      rw [hsplit, sum_union hdisj]
      ring
    rw [hsub]
    have hb := abel_sum_bound (quadReal n hn2) (fun k => (k : ℝ)⁻¹) hq_pos.le hA hN
      (fun k _ _ => by positivity)
      (fun k hk _ => by
        refine inv_anti₀ ?_ ?_
        · exact_mod_cast (by omega : 0 < k)
        · exact_mod_cast (by omega : k ≤ k + 1))
      (by positivity)
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hb
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * q / ε)
    refine ⟨N, fun a ha b hb => ?_⟩
    have hbound : 2 * q / ((N : ℝ) + 1) < ε := by
      have h1 : 2 * q / ε < (N : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at h1
      linarith
    rcases le_total a b with hab | hba
    · rw [Real.dist_eq, abs_sub_comm]
      have h1 := hS_diff hab
      have h2 : 2 * q / ((a : ℝ) + 1) ≤ 2 * q / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast (by omega : N + 1 ≤ a + 1))
      linarith
    · rw [Real.dist_eq]
      have h1 := hS_diff hba
      have h2 : 2 * q / ((b : ℝ) + 1) ≤ 2 * q / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast (by omega : N + 1 ≤ b + 1))
      linarith
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htail : ∀ N : ℕ, |L₀ - S N| ≤ 2 * q / ((N : ℝ) + 1) := by
    intro N
    have ht : Tendsto (fun M => |S M - S N|) atTop (nhds |L₀ - S N|) :=
      (hL₀.sub_const (S N)).abs
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hS_diff hM
  -- Now identify L₀ = (LFunction (quadChar n hn2) 1).re and (LFunction (quadChar n hn2) 1).im = 0
  set L1 : ℂ := DirichletCharacter.LFunction (quadChar n hn2) 1
  have hL_sigma : ∀ σ : ℝ, 1 < σ →
      (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).im = 0 ∧
      ∀ N : ℕ, |(DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re -
          ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)| ≤ 2 * q / ((N : ℝ) + 1) := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    have heq := DirichletCharacter.LFunction_eq_LSeries (quadChar n hn2) hre
    have hsum : LSeriesSummable (fun m => quadChar n hn2 m) (σ : ℂ) := by
      refine LSeriesSummable_of_bounded_of_one_lt_real (m := 1) ?_ hσ
      intro m _
      exact DirichletCharacter.norm_le_one _ _
    have hhas : HasSum (LSeries.term (fun m => quadChar n hn2 m) (σ : ℂ))
        (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)) := by
      rw [heq]
      exact hsum.LSeriesHasSum
    have hterm_eq : ∀ m : ℕ,
        LSeries.term (fun k => quadChar n hn2 k) (σ : ℂ) m =
          Complex.ofReal (if m = 0 then (0 : ℝ) else quadReal n hn2 m / ((m : ℝ) ^ σ)) := by
      intro m
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term]
      · simp only [if_neg hm, LSeries.term_of_ne_zero hm, quadChar_eq_ofReal]
        have hcpow : ((m : ℂ) ^ (σ : ℂ)) = Complex.ofReal ((m : ℝ) ^ σ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg m)]
        rw [hcpow, ← Complex.ofReal_div]
    have hhas_real : HasSum (fun m : ℕ => if m = 0 then (0 : ℝ) else quadReal n hn2 m / ((m : ℝ) ^ σ))
        (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re := by
      have h1 := hhas.map Complex.reCLM Complex.reCLM.continuous
      exact h1.congr_fun fun m => by
        change _ = (LSeries.term (fun k => quadChar n hn2 k) (σ : ℂ) m).re
        rw [hterm_eq]
        by_cases hm : m = 0 <;> simp [hm]
    have him0 : (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).im = 0 := by
      have h1 := hhas.map Complex.imCLM Complex.imCLM.continuous
      have hzero : HasSum (fun _ : ℕ => (0 : ℝ)) (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).im := by
        exact h1.congr_fun fun m => by
          change (0 : ℝ) = (LSeries.term (fun k => quadChar n hn2 k) (σ : ℂ) m).im
          rw [hterm_eq]
          by_cases hm : m = 0 <;> simp [hm]
      exact hzero.unique hasSum_zero
    have htend_σ : Tendsto (fun N => ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ))
        atTop (nhds (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re) := by
      have h1 := hhas_real.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun N => ?_
      change ∑ i ∈ range (N + 1), _ = _
      have hset : range (N + 1) = insert 0 (Icc 1 N) := by
        ext x; simp; omega
      rw [hset, sum_insert (by simp)]
      simp only [if_true, zero_add]
      refine sum_congr rfl fun m hm => ?_
      have : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
      rw [if_neg this]
    refine ⟨him0, fun N => ?_⟩
    have htail_σ : ∀ M : ℕ, N ≤ M →
        |∑ m ∈ Icc 1 M, quadReal n hn2 m / ((m : ℝ) ^ σ) -
         ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)| ≤ 2 * q / ((N : ℝ) + 1) := by
      intro M hNM
      have hsub : ∑ m ∈ Icc 1 M, quadReal n hn2 m / ((m : ℝ) ^ σ) -
          ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ) =
          ∑ k ∈ Ioc N M, quadReal n hn2 k * (((k : ℝ) ^ σ)⁻¹) := by
        have hsplit : Icc 1 M = Icc 1 N ∪ Ioc N M := by ext x; simp; omega
        have hdisj : Disjoint (Icc 1 N) (Ioc N M) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
        simp only [div_eq_mul_inv]
        rw [hsplit, sum_union hdisj]
        ring
      rw [hsub]
      have hb := abel_sum_bound (quadReal n hn2) (fun k => ((k : ℝ) ^ σ)⁻¹) hq_pos.le hA hNM
        (fun k _ _ => by positivity)
        (fun k _ _ => by
          refine inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k)) σ) ?_
          exact Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast (by omega : k ≤ k + 1)) (by linarith))
        (by positivity)
      refine hb.trans ?_
      rw [div_eq_mul_inv]
      have hpow_ge : ((N : ℝ) + 1) ≤ ((N + 1 : ℕ) : ℝ) ^ σ := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        rw [Nat.cast_add, Nat.cast_one]
        calc (N : ℝ) + 1 = ((N : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((N : ℝ) + 1) ^ σ := Real.rpow_le_rpow_of_exponent_le h1 hσ.le
      have hinv : (((N + 1 : ℕ) : ℝ) ^ σ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) hpow_ge
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have ht : Tendsto (fun M => |∑ m ∈ Icc 1 M, quadReal n hn2 m / ((m : ℝ) ^ σ) -
        ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)|) atTop
        (nhds |(DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re -
          ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)|) :=
      (htend_σ.sub_const _).abs
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact htail_σ M hM
  have hcont_L : Continuous (fun σ : ℝ => DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
  have htend_L_re : Tendsto (fun σ : ℝ => (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (nhds L1.re) := by
    have h1 := (Complex.continuous_re.comp hcont_L).tendsto 1
    simpa [L1, Function.comp_def] using h1.mono_left nhdsWithin_le_nhds
  have htend_L_im : Tendsto (fun σ : ℝ => (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).im)
      (𝓝[>] (1 : ℝ)) (nhds L1.im) := by
    have h1 := (Complex.continuous_im.comp hcont_L).tendsto 1
    simpa [L1, Function.comp_def] using h1.mono_left nhdsWithin_le_nhds
  have hL1_im : L1.im = 0 := by
    have hev : (fun σ : ℝ => (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).im) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (hL_sigma σ hσ).1
    exact tendsto_nhds_unique htend_L_im (tendsto_const_nhds.congr' hev.symm)
  have hL0_eq : L₀ = L1.re := by
    by_contra hne
    set ε : ℝ := |L₀ - L1.re|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (6 * q / ε)
    have htail_N : 2 * q / ((N : ℝ) + 1) < ε / 3 := by
      have h1 : 6 * q / ε < (N : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at h1
      linarith
    have h1 : |L₀ - S N| < ε / 3 := (htail N).trans_lt htail_N
    have hcont_fin : Continuous (fun σ : ℝ => ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)) := by
      refine continuous_finset_sum _ fun m hm => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      exact continuous_const.div (continuous_const.rpow continuous_id fun _ => Or.inl hm_pos.ne')
        fun σ => (Real.rpow_pos_of_pos hm_pos σ).ne'
    have htend_fin : Tendsto (fun σ : ℝ => ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ))
        (𝓝[>] (1 : ℝ)) (nhds (S N)) := by
      have := hcont_fin.tendsto 1
      have heq_at_1 : (∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ (1 : ℝ))) = S N := by
        simp [S]
      rw [heq_at_1] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev1 : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        |(DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re - L1.re| < ε / 6 := by
      have := (Metric.tendsto_nhds.mp htend_L_re) (ε / 6) (by positivity)
      filter_upwards [this] with σ hσ
      simpa [Real.dist_eq] using hσ
    have hev2 : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        |(∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)) - S N| < ε / 6 := by
      have := (Metric.tendsto_nhds.mp htend_fin) (ε / 6) (by positivity)
      filter_upwards [this] with σ hσ
      simpa [Real.dist_eq] using hσ
    have hmem : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        (1 < σ) ∧
        |(DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re - L1.re| < ε / 6 ∧
        |(∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)) - S N| < ε / 6 := by
      filter_upwards [self_mem_nhdsWithin, hev1, hev2] with σ h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨σ, hσ_gt, hσ1, hσ2⟩ := hmem.exists
    have hσ3 : |(DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re -
        ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)| < ε / 3 :=
      (hL_sigma σ hσ_gt).2 N |>.trans_lt htail_N
    have : |L₀ - L1.re| < ε := by
      set Fσ : ℝ := ∑ m ∈ Icc 1 N, quadReal n hn2 m / ((m : ℝ) ^ σ)
      set Lσ : ℝ := (DirichletCharacter.LFunction (quadChar n hn2) (σ : ℂ)).re
      have h2' : |S N - Fσ| < ε / 6 := by rwa [abs_sub_comm]
      have h3' : |Fσ - Lσ| < ε / 3 := by rwa [abs_sub_comm]
      have h1' : |L₀ - S N| < ε / 3 := h1
      have h4' : |Lσ - L1.re| < ε / 6 := hσ1
      calc |L₀ - L1.re|
          = |(L₀ - S N) + ((S N - Fσ) + ((Fσ - Lσ) + (Lσ - L1.re)))| := by ring_nf
        _ ≤ |L₀ - S N| + |(S N - Fσ) + ((Fσ - Lσ) + (Lσ - L1.re))| := abs_add_le _ _
        _ ≤ |L₀ - S N| + (|S N - Fσ| + |(Fσ - Lσ) + (Lσ - L1.re)|) := by
            linarith [abs_add_le (S N - Fσ) ((Fσ - Lσ) + (Lσ - L1.re))]
        _ ≤ |L₀ - S N| + (|S N - Fσ| + (|Fσ - Lσ| + |Lσ - L1.re|)) := by
            linarith [abs_add_le (Fσ - Lσ) (Lσ - L1.re)]
        _ < ε := by linarith
    linarith
  have hL0_ne : L₀ ≠ 0 := by
    rw [hL0_eq]
    intro hre0
    have hL1_ne : L1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
    apply hL1_ne
    apply Complex.ext <;> simp [hre0, hL1_im]
  exact ⟨L₀, hL0_ne, hL₀, htail⟩

/-! ### Section 6: Uniform bound on T(N) = sum chi(m) log(m) / m -/

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he.le

private lemma log_div_self_anti {k : ℕ} (hk : 3 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have hlog_ge : (1 : ℝ) ≤ Real.log (k : ℝ) :=
    one_le_log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      push_cast; field_simp; ring
    linarith
  rw [div_le_div_iff₀ hk1_pos hk_pos]
  push_cast at hstep ⊢
  have : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hstep hk_pos.le
    field_simp at this
    exact this
  linarith

private lemma T_bounded {n : ℕ} (hn2 : 2 ≤ n) (hχ : quadChar n hn2 ≠ 1) :
    ∀ N : ℕ, |∑ m ∈ Icc 1 N, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ)| ≤
      2 * (4 * n : ℝ) + 1 := by
  intro N
  set q : ℝ := (4 * n : ℝ)
  have hq_pos : 0 < q := by positivity
  have hA : ∀ k, |∑ m ∈ Icc 1 k, quadReal n hn2 m| ≤ q := fun k => by
    simpa [q] using abs_quadReal_partial_sum_le hn2 hχ k
  have hlog2 : Real.log 2 / 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog3 : Real.log 3 / 3 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  by_cases hN2 : N ≤ 2
  · calc |∑ m ∈ Icc 1 N, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ)|
        ≤ ∑ m ∈ Icc 1 N, |quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Icc 1 2, |quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ)| :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hN2) fun _ _ _ => abs_nonneg _
      _ = |quadReal n hn2 2 * (Real.log 2 / 2)| := by
          have : Icc (1 : ℕ) 2 = {1, 2} := by decide
          rw [this, sum_pair (by decide)]
          simp [mul_div_assoc]
      _ ≤ 1 := by
          have hlog2_nn : 0 ≤ Real.log 2 / 2 :=
            div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
          rw [abs_mul, abs_of_nonneg hlog2_nn]
          calc |quadReal n hn2 2| * (Real.log 2 / 2) ≤ 1 * 1 :=
                mul_le_mul (abs_quadReal_le_one hn2 2) hlog2 hlog2_nn (by norm_num)
            _ = 1 := one_mul 1
      _ ≤ 2 * q + 1 := by linarith
  · push_neg at hN2
    have hsplit : Icc 1 N = Icc 1 2 ∪ Ioc 2 N := by ext x; simp; omega
    have hdisj : Disjoint (Icc 1 2) (Ioc 2 N) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have hhead : |∑ m ∈ Icc 1 2, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ)| ≤ 1 := by
      have : Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [this, sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, zero_add, Nat.cast_ofNat,
        mul_div_assoc]
      have hlog2_nn : 0 ≤ Real.log 2 / 2 :=
        div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
      rw [abs_mul, abs_of_nonneg hlog2_nn]
      calc |quadReal n hn2 2| * (Real.log 2 / 2) ≤ 1 * 1 :=
            mul_le_mul (abs_quadReal_le_one hn2 2) hlog2 hlog2_nn (by norm_num)
        _ = 1 := one_mul 1
    have htail : |∑ k ∈ Ioc 2 N, quadReal n hn2 k * (Real.log (k : ℝ) / (k : ℝ))| ≤ 2 * q := by
      have hb := abel_sum_bound (quadReal n hn2) (fun k => Real.log (k : ℝ) / (k : ℝ))
        hq_pos.le hA (by omega : 2 ≤ N)
        (fun k hk _ => by
          have h1 : (0 : ℝ) ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
          positivity)
        (fun k hk _ => log_div_self_anti (by omega))
        (by
          have h1 : (0 : ℝ) ≤ Real.log ((2 + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
          positivity)
      refine hb.trans ?_
      have hval : Real.log ((2 + 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ) = Real.log 3 / 3 := by norm_num
      rw [hval]
      nlinarith
    have hrewrite : ∑ m ∈ Ioc 2 N, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ) =
        ∑ k ∈ Ioc 2 N, quadReal n hn2 k * (Real.log (k : ℝ) / (k : ℝ)) := by
      refine sum_congr rfl fun k _ => by ring
    rw [hrewrite]
    linarith [abs_add_le (∑ m ∈ Icc 1 2, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ))
      (∑ k ∈ Ioc 2 N, quadReal n hn2 k * (Real.log (k : ℝ) / (k : ℝ)))]

/-! ### Section 7: Dirichlet hyperbola identity and bound on A(N) -/

private lemma T_eq_sum_vonMangoldt_mul_S {n : ℕ} (hn2 : 2 ≤ n) (N : ℕ) :
    ∑ m ∈ Icc 1 N, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ) =
      ∑ d ∈ Icc 1 N, (quadReal n hn2 d * Λ d / (d : ℝ)) *
        (∑ k ∈ Icc 1 (N / d), quadReal n hn2 k / (k : ℝ)) := by
  have h1 : ∑ m ∈ Icc 1 N, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ) =
      ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, quadReal n hn2 m * Λ d / (m : ℝ) := by
    refine sum_congr rfl fun m _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, Finset.sum_div]
  rw [h1]
  have h1s : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, quadReal n hn2 m * Λ d / (m : ℝ) =
      ∑ x ∈ (Icc 1 N).sigma (fun m => m.divisors), quadReal n hn2 x.1 * Λ x.2 / (x.1 : ℝ) := by
    rw [Finset.sum_sigma']
  rw [h1s]
  have h2 : ∑ d ∈ Icc 1 N, (quadReal n hn2 d * Λ d / (d : ℝ)) *
        (∑ k ∈ Icc 1 (N / d), quadReal n hn2 k / (k : ℝ)) =
      ∑ x ∈ (Icc 1 N).sigma (fun d => Icc 1 (N / d)),
        (quadReal n hn2 x.1 * Λ x.1 / (x.1 : ℝ)) * (quadReal n hn2 x.2 / (x.2 : ℝ)) := by
    trans ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d),
        (quadReal n hn2 d * Λ d / (d : ℝ)) * (quadReal n hn2 k / (k : ℝ))
    · refine sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_sigma']
  rw [h2]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, d⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hm1, hmN⟩, hd_dvd, _⟩ := hp
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd_dvd
    refine ⟨⟨hd_pos, hd_le.trans hmN⟩, ?_, ?_⟩
    · exact Nat.div_pos hd_le hd_pos
    · exact Nat.div_le_div_right hmN
  · intro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff] at heq
    obtain ⟨hd, hq⟩ := heq
    have hd' : d₁ = d₂ := hd
    subst hd'
    have hq' : m₁ / d₁ = m₂ / d₁ := eq_of_heq hq
    have hm' : m₁ = m₂ := by
      rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq']
    subst hm'
    rfl
  · intro ⟨d, k⟩ hdk
    simp only [mem_sigma, mem_Icc] at hdk
    obtain ⟨⟨hd1, hdN⟩, hk1, hkN⟩ := hdk
    have hmul_le : d * k ≤ N := by
      have := Nat.mul_le_mul_left d hkN
      exact this.trans (Nat.mul_div_le N d)
    have hmul_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    refine ⟨⟨d * k, d⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hmul_pos, hmul_le⟩, dvd_mul_right d k, by omega⟩
    · simp only [Sigma.mk.inj_iff]
      refine ⟨trivial, heq_of_eq (Nat.mul_div_cancel_left k (by omega : 0 < d))⟩
  · intro ⟨m, d⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    obtain ⟨⟨hm1, _⟩, hd_dvd, _⟩ := hp
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
    have hm_eq : quadReal n hn2 m = quadReal n hn2 d * quadReal n hn2 (m / d) := by
      conv_lhs => rw [← hmul]
      exact quadReal_mul hn2 d (m / d)
    have hm_cast : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    rw [hm_eq, hm_cast]
    ring

private lemma A_bounded {n : ℕ} (hn2 : 2 ≤ n) (hn : ¬ IsSquare n) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ N : ℕ, |∑ d ∈ Icc 1 N, quadReal n hn2 d * Λ d / (d : ℝ)| ≤ M := by
  have hχ : quadChar n hn2 ≠ 1 := quadChar_ne_one hn2 hn
  set q : ℝ := (4 * n : ℝ)
  set S : ℕ → ℝ := fun N => ∑ m ∈ Icc 1 N, quadReal n hn2 m / (m : ℝ)
  set A : ℕ → ℝ := fun N => ∑ d ∈ Icc 1 N, quadReal n hn2 d * Λ d / (d : ℝ)
  obtain ⟨L₀, hL₀_ne, _, htail⟩ := LFunction_one_eq_lim_and_ne_zero hn2 hn
  set Cψ : ℝ := Real.log 4 + 4
  have hCψ_pos : 0 ≤ Cψ := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hbound : ∀ N : ℕ, |L₀| * |A N| ≤ (2 * q + 1) + 2 * q * Cψ := by
    intro N
    by_cases hN0 : N = 0
    · subst hN0
      simp only [A, Icc_eq_empty (by omega : ¬ 1 ≤ 0), sum_empty, abs_zero, mul_zero]
      positivity
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hid := T_eq_sum_vonMangoldt_mul_S hn2 N
      have hsplit : ∑ d ∈ Icc 1 N, (quadReal n hn2 d * Λ d / (d : ℝ)) * S (N / d) =
          L₀ * A N + ∑ d ∈ Icc 1 N, (quadReal n hn2 d * Λ d / (d : ℝ)) * (S (N / d) - L₀) := by
        simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun d _ => by ring
      have hT := T_bounded hn2 hχ N
      have herr : |∑ d ∈ Icc 1 N, (quadReal n hn2 d * Λ d / (d : ℝ)) * (S (N / d) - L₀)| ≤
          2 * q * Cψ := by
        calc |∑ d ∈ Icc 1 N, (quadReal n hn2 d * Λ d / (d : ℝ)) * (S (N / d) - L₀)|
            ≤ ∑ d ∈ Icc 1 N, |(quadReal n hn2 d * Λ d / (d : ℝ)) * (S (N / d) - L₀)| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Icc 1 N, (Λ d / (d : ℝ)) * (2 * q * (d : ℝ) / (N : ℝ)) := by
              refine sum_le_sum fun d hd => ?_
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
              have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
              rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_pos hd_pos,
                abs_sub_comm (S (N / d)) L₀]
              have hdiv_lt : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
                have hlt : N < (N / d + 1) * d := by
                  have := Nat.lt_div_mul_add (a := N) (by exact (mem_Icc.mp hd).1 : 0 < d)
                  linarith
                rw [div_le_iff₀ hd_pos]
                exact_mod_cast hlt.le
              have hs_le : |L₀ - S (N / d)| ≤ 2 * q * (d : ℝ) / (N : ℝ) := by
                calc |L₀ - S (N / d)|
                    ≤ 2 * q / (((N / d : ℕ) : ℝ) + 1) := htail (N / d)
                  _ ≤ 2 * q / ((N : ℝ) / (d : ℝ)) :=
                      div_le_div_of_nonneg_left (by positivity) (div_pos hN_pos hd_pos) hdiv_lt
                  _ = 2 * q * (d : ℝ) / (N : ℝ) := by field_simp
              have h1 : |quadReal n hn2 d| * Λ d / (d : ℝ) ≤ Λ d / (d : ℝ) :=
                div_le_div_of_nonneg_right
                  (by nlinarith [abs_quadReal_le_one hn2 d]) hd_pos.le
              exact mul_le_mul h1 hs_le (abs_nonneg _) (by positivity)
          _ = (2 * q / (N : ℝ)) * ∑ d ∈ Icc 1 N, Λ d := by
              rw [Finset.mul_sum]
              refine sum_congr rfl fun d hd => ?_
              have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hd).1; omega : d ≠ 0)
              field_simp
          _ = (2 * q / (N : ℝ)) * Chebyshev.psi (N : ℝ) := by
              congr 1
              rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
              have hset : Icc 0 N = insert 0 (Icc 1 N) := by ext x; simp; omega
              rw [hset, sum_insert (by simp)]
              simp
          _ ≤ (2 * q / (N : ℝ)) * (Cψ * (N : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hN_pos.le) (by positivity)
          _ = 2 * q * Cψ := by field_simp
      rw [← abs_mul]
      have heq : L₀ * A N =
          (∑ m ∈ Icc 1 N, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ)) -
          ∑ d ∈ Icc 1 N, (quadReal n hn2 d * Λ d / (d : ℝ)) * (S (N / d) - L₀) := by
        linarith [hid, hsplit]
      rw [heq]
      linarith [abs_sub (∑ m ∈ Icc 1 N, quadReal n hn2 m * Real.log (m : ℝ) / (m : ℝ))
        (∑ d ∈ Icc 1 N, (quadReal n hn2 d * Λ d / (d : ℝ)) * (S (N / d) - L₀))]
  refine ⟨((2 * q + 1) + 2 * q * Cψ) / |L₀|, by positivity, fun N => ?_⟩
  rw [le_div_iff₀ (abs_pos.mpr hL₀_ne), mul_comm]
  exact hbound N

/-! ### Section 8: Convergence of the prime sum sum (n | p) / p -/

private lemma summable_non_prime_vonMangoldt_div :
    Summable (fun d : ℕ => if 2 ≤ d ∧ ¬ d.Prime then Λ d / (d : ℝ) else 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hnp_le : ∀ N : ℕ, ∑ d ∈ Ioc 0 N with ¬ d.Prime, Λ d ≤ C₀ * Real.sqrt (N : ℝ) := by
    intro N
    have h := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
    rw [Nat.floor_natCast] at h
    rw [← h]
    calc Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)
        ≤ C * Real.sqrt (N : ℝ) := hC (N : ℝ)
      _ ≤ C₀ * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  set a : ℕ → ℝ := fun d => if ¬ d.Prime then Λ d else 0
  set A : ℕ → ℝ := fun k => ∑ d ∈ Icc 1 k, a d
  have hA_eq : ∀ k : ℕ, A k = ∑ d ∈ Ioc 0 k with ¬ d.Prime, Λ d := by
    intro k
    have hset : Icc 1 k = Ioc 0 k := by ext x; simp; omega
    simp only [A, a, hset, sum_filter]
  have hA_bound : ∀ k : ℕ, A k ≤ C₀ * Real.sqrt (k : ℝ) := fun k => by
    rw [hA_eq]; exact hnp_le k
  have hA_nonneg : ∀ k : ℕ, 0 ≤ A k := fun k =>
    sum_nonneg fun d _ => by
      dsimp only [a]
      by_cases hp : d.Prime
      · simp [hp]
      · simp only [hp, not_false_eq_true, if_true]
        exact ArithmeticFunction.vonMangoldt_nonneg
  have hsum32 : Summable (fun k : ℕ => ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  refine summable_of_sum_range_le
    (c := C₀ + C₀ * ∑' k : ℕ, ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹)
    (fun d => by
      split_ifs
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
      · exact le_rfl)
    (fun N => ?_)
  by_cases hN0 : N = 0
  · subst hN0; simp; positivity
  · have hstep1 : ∑ d ∈ range N, (if 2 ≤ d ∧ ¬ d.Prime then Λ d / (d : ℝ) else 0) ≤
        ∑ d ∈ Ioc 0 N, a d * ((d : ℝ)⁻¹) := by
      have h1 : ∑ d ∈ range N, (if 2 ≤ d ∧ ¬ d.Prime then Λ d / (d : ℝ) else 0) =
          ∑ d ∈ range N, (if 2 ≤ d then a d * ((d : ℝ)⁻¹) else 0) := by
        refine sum_congr rfl fun d _ => ?_
        simp only [a]
        by_cases h2 : 2 ≤ d <;> by_cases hp : d.Prime <;> simp [h2, hp, div_eq_mul_inv]
      rw [h1]
      have hsub : (range N).filter (fun d => 2 ≤ d) ⊆ Ioc 0 N := by
        intro d hd; simp at hd ⊢; omega
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by
        dsimp only [a]
        by_cases hp : d.Prime
        · simp [hp]
        · simp only [hp, not_false_eq_true, if_true]
          exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    refine hstep1.trans ?_
    have hsbp := sum_by_parts a (fun k => (k : ℝ)⁻¹) 0 N (by omega)
    dsimp only at hsbp
    have hA0 : ∑ m ∈ Icc 1 0, a m = 0 := by simp
    rw [hsbp, hA0, zero_mul, sub_zero]
    have hterm1 : A N * (N : ℝ)⁻¹ ≤ C₀ := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * (N : ℝ)) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (N : ℝ) := Real.sqrt_mul_self hN_pos.le
      calc A N * (N : ℝ)⁻¹ ≤ (C₀ * Real.sqrt (N : ℝ)) * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hA_bound N) (by positivity)
        _ ≤ (C₀ * (N : ℝ)) * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC₀) (by positivity)
        _ = C₀ := by field_simp
    have hterm2 : ∑ k ∈ Ico 1 N, A k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) ≤
        C₀ * ∑' k : ℕ, ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      calc ∑ k ∈ Ico 1 N, A k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)
          ≤ ∑ k ∈ Ico 1 N, C₀ * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
            refine sum_le_sum fun k hk => ?_
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Ico.mp hk).1
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
            have hdiff : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ =
                1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            have hdiff_nn : 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
              rw [hdiff]; positivity
            have hle1 : A k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) ≤
                (C₀ * Real.sqrt (k : ℝ)) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
              rw [← hdiff]
              exact mul_le_mul_of_nonneg_right (hA_bound k) hdiff_nn
            have hle2 : Real.sqrt (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
                ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
              have hsq : Real.sqrt (k : ℝ) = (k : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (k : ℝ)
              have hk_le : (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
                push_cast; nlinarith
              calc Real.sqrt (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))
                  ≤ Real.sqrt (k : ℝ) / ((k : ℝ) ^ 2) :=
                    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hk_le
                _ = (k : ℝ) ^ ((1 : ℝ) / 2) / (k : ℝ) ^ (2 : ℝ) := by
                    rw [hsq, ← Real.rpow_natCast (k : ℝ) 2]; norm_num
                _ = (k : ℝ) ^ (((1 : ℝ) / 2) - 2) := (Real.rpow_sub hk_pos _ _).symm
                _ = ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
                    rw [show ((1 : ℝ) / 2) - 2 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hk_pos.le]
            calc A k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)
                ≤ (C₀ * Real.sqrt (k : ℝ)) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := hle1
              _ = C₀ * (Real.sqrt (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by ring
              _ ≤ C₀ * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := mul_le_mul_of_nonneg_left hle2 hC₀
        _ = C₀ * ∑ k ∈ Ico 1 N, ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by rw [← mul_sum]
        _ ≤ C₀ * ∑' k : ℕ, ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀
            exact hsum32.sum_le_tsum (Ico 1 N) fun k _ => by positivity
    linarith

private lemma prime_sum_converges {n : ℕ} (hn2 : 2 ≤ n) (hn : ¬ IsSquare n) :
    ∃ v : ℝ, Tendsto (fun m : ℕ =>
      ∑ p ∈ (Ico 3 (m + 1)).filter Nat.Prime, (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ))
      atTop (nhds v) := by
  obtain ⟨M, hM, hA⟩ := A_bounded hn2 hn
  set a : ℕ → ℝ := fun d => quadReal n hn2 d * Λ d / (d : ℝ)
  set F : ℕ → ℝ := fun N => ∑ d ∈ Icc 2 N, a d / Real.log (d : ℝ)
  have hF_diff : ∀ {N₁ N₂ : ℕ}, 1 ≤ N₁ → N₁ ≤ N₂ →
      |F N₂ - F N₁| ≤ 2 * M / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
    intro N₁ N₂ hN1 hN
    have hsub : F N₂ - F N₁ = ∑ d ∈ Ioc N₁ N₂, a d * (Real.log (d : ℝ))⁻¹ := by
      have hsplit : Icc 2 N₂ = Icc 2 N₁ ∪ Ioc N₁ N₂ := by
        ext x; simp; omega
      have hdisj : Disjoint (Icc 2 N₁) (Ioc N₁ N₂) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      simp only [F, div_eq_mul_inv]
      rw [hsplit, sum_union hdisj]
      ring
    rw [hsub]
    have hlog_pos : ∀ k, N₁ + 1 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hb := abel_sum_bound a (fun k => (Real.log (k : ℝ))⁻¹) hM hA hN
      (fun k hk _ => (inv_pos.mpr (hlog_pos k hk)).le)
      (fun k hk _ => inv_anti₀ (hlog_pos k hk)
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
          (by exact_mod_cast (by omega : k ≤ k + 1))))
      (inv_pos.mpr (hlog_pos (N₁ + 1) le_rfl)).le
    simpa [div_eq_mul_inv] using hb
  have hcauchy_F : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.exp (2 * M / ε))
    set K := max N₁ 1
    have hlogK : 2 * M / Real.log ((K + 1 : ℕ) : ℝ) < ε := by
      have hexp_lt : Real.exp (2 * M / ε) < ((K + 1 : ℕ) : ℝ) := by
        have h1 : (N₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left N₁ 1
        push_cast; linarith
      have hlog_gt : 2 * M / ε < Real.log ((K + 1 : ℕ) : ℝ) := by
        rw [← Real.log_exp (2 * M / ε)]
        exact Real.log_lt_log (Real.exp_pos _) hexp_lt
      have hpos : 0 < Real.log ((K + 1 : ℕ) : ℝ) := by
        exact Real.log_pos (by exact_mod_cast (by omega : 1 < K + 1))
      rw [div_lt_iff₀ hpos]
      rw [div_lt_iff₀ hε] at hlog_gt
      linarith
    refine ⟨K, fun x hx y hy => ?_⟩
    have hmono : ∀ z, K ≤ z → 2 * M / Real.log ((z + 1 : ℕ) : ℝ) ≤ 2 * M / Real.log ((K + 1 : ℕ) : ℝ) :=
      fun z hz => div_le_div_of_nonneg_left (by positivity)
        (Real.log_pos (by exact_mod_cast (by omega : 1 < K + 1)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < K + 1))
          (by exact_mod_cast (by omega : K + 1 ≤ z + 1)))
    rcases le_total x y with hxy | hyx
    · rw [Real.dist_eq, abs_sub_comm]
      have h1 := hF_diff (by omega) hxy
      have h2 := hmono x hx
      linarith
    · rw [Real.dist_eq]
      have h1 := hF_diff (by omega) hyx
      have h2 := hmono y hy
      linarith
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy_F
  -- Non-prime part is absolutely summable
  set f_np : ℕ → ℝ := fun d => if 2 ≤ d ∧ ¬ d.Prime then a d / Real.log (d : ℝ) else 0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf_np_summable : Summable f_np := by
    refine Summable.of_norm_bounded
      (g := fun d => (Real.log 2)⁻¹ * (if 2 ≤ d ∧ ¬ d.Prime then Λ d / (d : ℝ) else 0))
      (summable_non_prime_vonMangoldt_div.mul_left _) fun d => ?_
    simp only [f_np, Real.norm_eq_abs]
    split_ifs with hd
    · have hlogd : Real.log 2 ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hd.1)
      have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      simp only [a]
      rw [abs_div, abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_pos hd_pos,
        abs_of_pos (lt_of_lt_of_le hlog2_pos hlogd)]
      calc |quadReal n hn2 d| * Λ d / (d : ℝ) / Real.log (d : ℝ)
          ≤ 1 * Λ d / (d : ℝ) / Real.log (d : ℝ) := by
            gcongr; exact abs_quadReal_le_one hn2 d
        _ = (Real.log (d : ℝ))⁻¹ * (Λ d / (d : ℝ)) := by ring
        _ ≤ (Real.log 2)⁻¹ * (Λ d / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hlog2_pos hlogd) (by positivity)
    · simp
  have htend_np : Tendsto (fun m : ℕ => ∑ d ∈ Icc 2 m, f_np d) atTop (nhds (∑' d, f_np d)) := by
    have h1 := hf_np_summable.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun m : ℕ => ∑ d ∈ range (m + 1), f_np d) atTop (nhds (∑' d, f_np d)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun m => ?_
    by_cases hm : m < 2
    · rw [Icc_eq_empty (by omega), sum_empty]
      refine sum_eq_zero fun d hd => ?_
      have hd_lt := mem_range.mp hd
      simp only [f_np]; rw [if_neg (by omega)]
    · have hsub : range (m + 1) = ({0, 1} : Finset ℕ) ∪ Icc 2 m := by
        ext x; simp; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Icc 2 m) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      rw [hsub, sum_union hdisj]
      have hz : ∑ d ∈ ({0, 1} : Finset ℕ), f_np d = 0 := by
        refine sum_eq_zero fun d hd => ?_
        simp at hd; rcases hd with rfl | rfl <;> simp [f_np]
      rw [hz, zero_add]
  -- Subtract the non-prime part and the p = 2 term
  set c2 : ℝ := a 2 / Real.log 2
  refine ⟨u - (∑' d, f_np d) - c2, ?_⟩
  have hcomb : Tendsto (fun m : ℕ => F m - (∑ d ∈ Icc 2 m, f_np d) - c2)
      atTop (nhds (u - (∑' d, f_np d) - c2)) := (hu.sub htend_np).sub_const c2
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  have hdiff : F m - ∑ d ∈ Icc 2 m, f_np d =
      ∑ p ∈ (Icc 2 m).filter Nat.Prime, a p / Real.log (p : ℝ) := by
    simp only [F, ← Finset.sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun d hd => ?_
    have hd2 : 2 ≤ d := (mem_Icc.mp hd).1
    simp only [f_np]
    by_cases hp : d.Prime <;> simp [hd2, hp]
  rw [hdiff]
  have hsplit : (Icc 2 m).filter Nat.Prime = insert 2 ((Ico 3 (m + 1)).filter Nat.Prime) := by
    ext p; simp only [mem_filter, mem_Icc, mem_insert, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p = 2
      · exact Or.inl h
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨le_rfl, hm⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, by omega⟩, hp⟩
  have hnotmem : (2 : ℕ) ∉ (Ico 3 (m + 1)).filter Nat.Prime := by simp
  rw [hsplit, sum_insert hnotmem]
  have hc2' : a 2 / Real.log (2 : ℕ) = c2 := by simp [c2]
  rw [hc2']
  have hrest : ∑ p ∈ (Ico 3 (m + 1)).filter Nat.Prime, a p / Real.log (p : ℝ) =
      ∑ p ∈ (Ico 3 (m + 1)).filter Nat.Prime, (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hIco, hpr⟩ := mem_filter.mp hp
    have hp3 : 3 ≤ p := (mem_Ico.mp hIco).1
    have hlog_ne : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
    simp only [a, ArithmeticFunction.vonMangoldt_apply_prime hpr, quadReal_prime hn2 hpr hp3]
    field_simp
  rw [hrest]
  ring

/-! ### Section 9: From prime sum convergence to Euler product convergence -/

private lemma abs_log_one_sub_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 < 1 - x ∧ |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have h1mx : 1 / 2 ≤ 1 - x := by linarith [(abs_le.mp hx).2]
  have hpos : 0 < 1 - x := by linarith
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hstep : -Real.log (1 - x) ≤ x / (1 - x) := by
      have hpos_inv : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
      rw [← Real.log_inv]
      have h := Real.log_le_sub_one_of_pos hpos_inv
      have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
      linarith
    have hstep2 : x / (1 - x) - x ≤ 2 * x ^ 2 := by
      have heq : x / (1 - x) - x = x ^ 2 / (1 - x) := by field_simp; ring
      rw [heq, div_le_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    nlinarith [sq_nonneg x]

private lemma euler_product_converges {n : ℕ} (hn2 : 2 ≤ n) (hn : ¬ IsSquare n) :
    ∃ s : ℝ, 0 < s ∧
      Tendsto (fun m : ℕ =>
        ∏ p ∈ (Ico 3 (m + 1)).filter Nat.Prime,
          (1 - (jacobiSym (n : ℤ) p : ℝ) / ((p : ℝ) - 1)))
        atTop (nhds s) := by
  obtain ⟨v, hv⟩ := prime_sum_converges hn2 hn
  set x : ℕ → ℝ := fun p => (jacobiSym (n : ℤ) p : ℝ) / ((p : ℝ) - 1)
  set err : ℕ → ℝ := fun p =>
    if 3 ≤ p ∧ p.Prime then Real.log (1 - x p) + (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ) else 0
  have hx_bound : ∀ p : ℕ, 3 ≤ p → |x p| ≤ 1 / ((p : ℝ) - 1) := fun p hp => by
    have hj : |(jacobiSym (n : ℤ) p : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy (n : ℤ) p with h | h | h <;> simp [h]
    have hp1 : 0 < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    simp only [x, abs_div, abs_of_pos hp1]
    exact div_le_div_of_nonneg_right hj hp1.le
  have h1mx_pos : ∀ p : ℕ, 3 ≤ p → 0 < 1 - x p := fun p hp => by
    have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 : |x p| ≤ 1 / 2 := (hx_bound p hp).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    exact (abs_log_one_sub_add_le h1).1
  have herr_summable : Summable err := by
    have hsum_sq : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hmaj : Summable (fun p : ℕ => if 3 ≤ p then 3 * (((p - 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
      have hs : Summable (fun k : ℕ => 3 * (((k : ℝ) ^ 2)⁻¹)) := hsum_sq.mul_left 3
      have hshift : Summable (fun p : ℕ => 3 * ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹) := by
        rw [← summable_nat_add_iff 1]
        exact hs.congr fun k => by simp
      exact Summable.of_nonneg_of_le
        (fun p => by split_ifs <;> positivity)
        (fun p => by split_ifs <;> [exact le_rfl; positivity])
        hshift
    refine Summable.of_norm_bounded hmaj fun p => ?_
    simp only [err, Real.norm_eq_abs]
    by_cases hp : 3 ≤ p ∧ p.Prime
    · have hp3 : 3 ≤ p := hp.1
      rw [if_pos hp, if_pos hp3]
      have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hxp : |x p| ≤ 1 / ((p : ℝ) - 1) := hx_bound p hp3
      have hxp_half : |x p| ≤ 1 / 2 := hxp.trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
      have hlog_err := (abs_log_one_sub_add_le hxp_half).2
      have hdiff_x : |x p - (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)| ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
        have hj : |(jacobiSym (n : ℤ) p : ℝ)| ≤ 1 := by
          rcases jacobiSym.trichotomy (n : ℤ) p with h | h | h <;> simp [h]
        have heq : x p - (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ) =
            (jacobiSym (n : ℤ) p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          simp only [x]; field_simp; ring
        rw [heq, abs_div, abs_of_pos (mul_pos hp_pos hp1_pos)]
        calc |(jacobiSym (n : ℤ) p : ℝ)| / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
              div_le_div_of_nonneg_right hj (mul_pos hp_pos hp1_pos).le
          _ ≤ 1 / ((p : ℝ) - 1) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have hxsq : x p ^ 2 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
        calc x p ^ 2 = |x p| ^ 2 := (sq_abs _).symm
          _ ≤ (1 / ((p : ℝ) - 1)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hxp 2
          _ = 1 / ((p : ℝ) - 1) ^ 2 := by field_simp
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have htri : |Real.log (1 - x p) + (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)| ≤
          |Real.log (1 - x p) + x p| + |x p - (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)| := by
        have : Real.log (1 - x p) + (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ) =
            (Real.log (1 - x p) + x p) - (x p - (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)) := by ring
        rw [this]
        exact abs_sub _ _
      simp only [hcast]
      calc |Real.log (1 - x p) + (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)|
          ≤ 2 * x p ^ 2 + 1 / ((p : ℝ) - 1) ^ 2 := by linarith
        _ ≤ 2 * (1 / ((p : ℝ) - 1) ^ 2) + 1 / ((p : ℝ) - 1) ^ 2 := by linarith
        _ = 3 * (((p : ℝ) - 1) ^ 2)⁻¹ := by ring
    · simp only [if_neg hp, abs_zero]
      split_ifs <;> positivity
  have htend_err : Tendsto (fun m : ℕ => ∑ p ∈ (Ico 3 (m + 1)).filter Nat.Prime,
      (Real.log (1 - x p) + (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)))
      atTop (nhds (∑' p, err p)) := by
    have h1 := herr_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    change ∑ p ∈ range (m + 1), err p = _
    have hset : range (m + 1) = range 3 ∪ Ico 3 (m + 1) := by ext p; simp; omega
    have hdisj : Disjoint (range 3) (Ico 3 (m + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
    rw [hset, sum_union hdisj]
    have hz : ∑ p ∈ range 3, err p = 0 :=
      sum_eq_zero fun p hp => by simp only [err]; rw [if_neg (by have := mem_range.mp hp; omega)]
    rw [hz, zero_add, sum_filter]
    refine sum_congr rfl fun p hp => ?_
    have hp3 : 3 ≤ p := (mem_Ico.mp hp).1
    simp only [err, hp3, true_and]
  have htend_log : Tendsto (fun m : ℕ =>
      ∑ p ∈ (Ico 3 (m + 1)).filter Nat.Prime, Real.log (1 - x p))
      atTop (nhds ((∑' p, err p) - v)) := by
    refine (htend_err.sub hv).congr fun m => ?_
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun p _ => by ring
  refine ⟨Real.exp ((∑' p, err p) - v), Real.exp_pos _, ?_⟩
  refine htend_log.rexp.congr fun m => ?_
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact Real.exp_log (h1mx_pos p (mem_Ico.mp (mem_filter.mp hp).1).1)

end OeisA020495H1

theorem OMA.solution : OMA.R_oeis_a020495_R1_H1_R1.H1 := by
  intro n hn
  have hn2 : 2 ≤ n := by
    by_contra h
    interval_cases n
    · exact hn ⟨0, rfl⟩
    · exact hn ⟨1, rfl⟩
  exact OeisA020495H1.euler_product_converges hn2 hn
