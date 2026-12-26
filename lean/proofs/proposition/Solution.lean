import Target
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

private theorem prime_of_sq_semiprime {r : ℕ} (h : mkSemiprime (r ^ 2)) : r.Prime := by
  obtain ⟨p, q, hp, hq, heq⟩ := h
  have h2p := hp.two_le
  have h2q := hq.two_le
  have hr : 1 < r := by
    by_contra hle
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · simp at heq
      omega
    · simp at heq
      nlinarith
  have hm : (r.minFac).Prime := Nat.minFac_prime (by omega)
  have hmd : r.minFac ∣ r := Nat.minFac_dvd r
  have hmd2 : r.minFac ∣ p * q := by
    rw [← heq]
    exact dvd_pow hmd (by norm_num)
  obtain ⟨k, hk⟩ := hmd
  rcases (hm.dvd_mul).mp hmd2 with hmp | hmq
  · have hpeq : r.minFac = p := (Nat.prime_dvd_prime_iff_eq hm hp).mp hmp
    have hcalc : p * (k * k * p) = p * q := by
      calc p * (k * k * p) = (p * k) ^ 2 := by ring
        _ = r ^ 2 := by rw [hk, hpeq]
        _ = p * q := heq
    have hqk : q = p * (k * k) := by
      have := Nat.eq_of_mul_eq_mul_left hp.pos hcalc
      rw [← this]; ring
    have hpdq : p ∣ q := ⟨k * k, hqk⟩
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpdq
    have hkk : k * k = 1 := by
      have : p * (k * k) = p * 1 := by rw [← hqk, ← hpq, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hk1 : k = 1 := by nlinarith
    rw [hk, hpeq, hk1, mul_one]
    exact hp
  · have hqeq : r.minFac = q := (Nat.prime_dvd_prime_iff_eq hm hq).mp hmq
    have hcalc : q * (k * k * q) = q * p := by
      calc q * (k * k * q) = (q * k) ^ 2 := by ring
        _ = r ^ 2 := by rw [hk, hqeq]
        _ = p * q := heq
        _ = q * p := by ring
    have hpk : p = q * (k * k) := by
      have := Nat.eq_of_mul_eq_mul_left hq.pos hcalc
      rw [← this]; ring
    have hqdp : q ∣ p := ⟨k * k, hpk⟩
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdp
    have hkk : k * k = 1 := by
      have : q * (k * k) = q * 1 := by rw [← hpk, ← hqp, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    have hk1 : k = 1 := by nlinarith
    rw [hk, hqeq, hk1, mul_one]
    exact hq

private theorem half_prime_of_even_semiprime {n : ℕ} (he : 2 ∣ n) (hs : mkSemiprime n) :
    (n / 2).Prime := by
  obtain ⟨p, q, hp, hq, heq⟩ := hs
  have h2 : 2 ∣ p * q := by rw [← heq]; exact he
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h2p | h2q
  · have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    have hn : n = 2 * q := by rw [heq, hp2]
    rw [hn, Nat.mul_div_cancel_left q (by norm_num)]
    exact hq
  · have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
    have hn : n = 2 * p := by rw [heq, hq2, mul_comm]
    rw [hn, Nat.mul_div_cancel_left p (by norm_num)]
    exact hp

private theorem eq_three_of_sq_add_one_ten {r : ℕ} (h : r ^ 2 + 1 = 10) : r = 3 := by
  have : r ^ 2 = 9 := by omega
  nlinarith

private theorem run_mod_five {r : ℕ} (hr : r.Prime) (h5 : 6 ≤ r) (hrun : mkRun r) :
    r % 5 = 1 ∨ r % 5 = 4 := by
  obtain ⟨_, hsemi, _⟩ := hrun
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  have heven : 2 ∣ r ^ 2 + 1 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm]
    exact ⟨2 * m * m + 2 * m + 1, by ring⟩
  have hhalf : ((r ^ 2 + 1) / 2).Prime := half_prime_of_even_semiprime heven hsemi
  have hmod : r % 5 < 5 := Nat.mod_lt _ (by norm_num)
  by_cases h0 : r % 5 = 0
  · exfalso
    have : 5 ∣ r := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hr).mp this
    omega
  by_cases h1 : r % 5 = 1
  · exact Or.inl h1
  by_cases h4 : r % 5 = 4
  · exact Or.inr h4
  exfalso
  have h23 : r % 5 = 2 ∨ r % 5 = 3 := by omega
  have hdiv5 : 5 ∣ r ^ 2 + 1 := by
    rcases h23 with h | h
    · have : r ^ 2 % 5 = 4 := by
        rw [Nat.pow_mod, h]
      omega
    · have : r ^ 2 % 5 = 4 := by
        rw [Nat.pow_mod, h]
      omega
  have hdivhalf : 5 ∣ (r ^ 2 + 1) / 2 := by
    have hmul : 5 ∣ 2 * ((r ^ 2 + 1) / 2) := by
      rw [Nat.mul_div_cancel' heven]
      exact hdiv5
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hmul with h | h
    · norm_num at h
    · exact h
  have heq5 : (r ^ 2 + 1) / 2 = 5 :=
    ((Nat.prime_dvd_prime_iff_eq (by norm_num) hhalf).mp hdivhalf).symm
  have hten : r ^ 2 + 1 = 10 := by
    have := Nat.mul_div_cancel' heven
    omega
  have := eq_three_of_sq_add_one_ten hten
  omega

private theorem not_semiprime_27 : ¬ mkSemiprime 27 := by
  rintro ⟨p, q, hp, hq, heq⟩
  have hpd : p ∣ 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num, heq]
    exact ⟨q, rfl⟩
  have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow hpd
  have hpe : p = 3 := ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp3)
  have hq9 : q = 9 := by
    rw [hpe] at heq
    omega
  rw [hq9] at hq
  norm_num at hq

theorem wishpool_solution : wishpool_target_prop := by
  intro r ht
  obtain ⟨hpos, hrun, hrun2⟩ := ht
  have hr : r.Prime := prime_of_sq_semiprime hrun.1
  have hr2 : (r + 2).Prime := prime_of_sq_semiprime hrun2.1
  have hr6 : 6 ≤ r := by
    by_contra hlt
    have : r ≤ 5 := by omega
    interval_cases r
    · exact absurd hr (by decide)
    · exact absurd hr2 (by decide)
    · exact not_semiprime_27 (by
        have e : (3 + 2) ^ 2 + 2 = 27 := by norm_num
        rw [← e]
        exact hrun2.2.2)
    · exact absurd hr (by decide)
    · exact not_semiprime_27 (by
        have e : 5 ^ 2 + 2 = 27 := by norm_num
        rw [← e]
        exact hrun.2.2)
  have hs5 : 6 ≤ r + 2 := by omega
  have m1 := run_mod_five hr hr6 hrun
  have m2 := run_mod_five hr2 hs5 hrun2
  have hmod5 : r % 5 = 4 := by
    rcases m1 with h1 | h4
    · rcases m2 with h1' | h4'
      · omega
      · have : (r + 2) % 5 = (r % 5 + 2) % 5 := Nat.add_mod r 2 5
        omega
    · exact h4
  have hodd : r % 2 = 1 := by
    have := hr.eq_two_or_odd
    omega
  have hmod3 : r % 3 = 2 := by
    have hn3 : ¬ 3 ∣ r := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hr).mp hd
      omega
    have hn3' : ¬ 3 ∣ r + 2 := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hr2).mp hd
      omega
    have : r % 3 ≠ 0 := fun h => hn3 (Nat.dvd_of_mod_eq_zero h)
    have : (r + 2) % 3 ≠ 0 := fun h => hn3' (Nat.dvd_of_mod_eq_zero h)
    have hadd : (r + 2) % 3 = (r % 3 + 2) % 3 := Nat.add_mod r 2 3
    omega
  have hres : r % 30 = 29 := by omega
  refine ⟨hres, ?_⟩
  omega
