import OMAReductions.R_oeis_a357039_R1

-- Step oeis-a357039.R1.H1: hypothesis H1 of reduction oeis-a357039.R1
-- Credit: @jguo0513-gif
-- H1 := ∀ n : ℕ, n ≤ 100 → 2 ≤ n → ∃ x : ℕ, ad x = 2 * n

private lemma ad_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    OMA.S_oeis_a357039.ad (p * q) = p + q := by
  unfold OMA.S_oeis_a357039.ad
  have hpf : (p * q).primeFactors = {p} ∪ {q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  have hfac : (p * q).factorization = Finsupp.single p 1 + Finsupp.single q 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization]
  by_cases h : p = q
  · subst h
    have hpf' : (p * p).primeFactors = {p} := by simpa using hpf
    rw [hpf', Finset.sum_singleton, hfac]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Nat.mul_div_cancel _ hp.pos]
    omega
  · have hpf' : (p * q).primeFactors = {p, q} := by
      rw [hpf]
      ext x
      simp
    rw [hpf', Finset.sum_pair h, hfac]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h),
      Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos]
    omega

private def witness : ℕ → ℕ × ℕ
  | 2 => (2, 2)
  | 3 => (3, 3)
  | 4 => (3, 5)
  | 5 => (3, 7)
  | 6 => (5, 7)
  | 7 => (3, 11)
  | 8 => (3, 13)
  | 9 => (5, 13)
  | 10 => (3, 17)
  | 11 => (3, 19)
  | 12 => (5, 19)
  | 13 => (3, 23)
  | 14 => (5, 23)
  | 15 => (7, 23)
  | 16 => (3, 29)
  | 17 => (3, 31)
  | 18 => (5, 31)
  | 19 => (7, 31)
  | 20 => (3, 37)
  | 21 => (5, 37)
  | 22 => (3, 41)
  | 23 => (3, 43)
  | 24 => (5, 43)
  | 25 => (3, 47)
  | 26 => (5, 47)
  | 27 => (7, 47)
  | 28 => (3, 53)
  | 29 => (5, 53)
  | 30 => (7, 53)
  | 31 => (3, 59)
  | 32 => (3, 61)
  | 33 => (5, 61)
  | 34 => (7, 61)
  | 35 => (3, 67)
  | 36 => (5, 67)
  | 37 => (3, 71)
  | 38 => (3, 73)
  | 39 => (5, 73)
  | 40 => (7, 73)
  | 41 => (3, 79)
  | 42 => (5, 79)
  | 43 => (3, 83)
  | 44 => (5, 83)
  | 45 => (7, 83)
  | 46 => (3, 89)
  | 47 => (5, 89)
  | 48 => (7, 89)
  | 49 => (19, 79)
  | 50 => (3, 97)
  | 51 => (5, 97)
  | 52 => (3, 101)
  | 53 => (3, 103)
  | 54 => (5, 103)
  | 55 => (3, 107)
  | 56 => (3, 109)
  | 57 => (5, 109)
  | 58 => (3, 113)
  | 59 => (5, 113)
  | 60 => (7, 113)
  | 61 => (13, 109)
  | 62 => (11, 113)
  | 63 => (13, 113)
  | 64 => (19, 109)
  | 65 => (3, 127)
  | 66 => (5, 127)
  | 67 => (3, 131)
  | 68 => (5, 131)
  | 69 => (7, 131)
  | 70 => (3, 137)
  | 71 => (3, 139)
  | 72 => (5, 139)
  | 73 => (7, 139)
  | 74 => (11, 137)
  | 75 => (11, 139)
  | 76 => (3, 149)
  | 77 => (3, 151)
  | 78 => (5, 151)
  | 79 => (7, 151)
  | 80 => (3, 157)
  | 81 => (5, 157)
  | 82 => (7, 157)
  | 83 => (3, 163)
  | 84 => (5, 163)
  | 85 => (3, 167)
  | 86 => (5, 167)
  | 87 => (7, 167)
  | 88 => (3, 173)
  | 89 => (5, 173)
  | 90 => (7, 173)
  | 91 => (3, 179)
  | 92 => (3, 181)
  | 93 => (5, 181)
  | 94 => (7, 181)
  | 95 => (11, 179)
  | 96 => (11, 181)
  | 97 => (3, 191)
  | 98 => (3, 193)
  | 99 => (5, 193)
  | 100 => (3, 197)
  | _ => (2, 2)

private lemma witness_ok :
    ∀ i : Fin 99,
      (witness (i.val + 2)).1.Prime ∧
      (witness (i.val + 2)).2.Prime ∧
      (witness (i.val + 2)).1 + (witness (i.val + 2)).2 = 2 * (i.val + 2) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hle hge
  obtain ⟨hp, hq, hsum⟩ := witness_ok ⟨n - 2, by omega⟩
  have hidx : n - 2 + 2 = n := by omega
  rw [hidx] at hp hq hsum
  exact ⟨(witness n).1 * (witness n).2, by rw [ad_mul_prime hp hq, hsum]⟩
