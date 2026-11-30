/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.PsiBound

/-!
# An explicit bound for the prime-power part of Chebyshev's ψ

* `Chebotarev.PSI2.psi_sub_theta_le`: `ψ x - θ x ≤ 2 √x` for all real `x ≥ 0`.

Method: for `x ≥ 4096` use Mathlib's Costa-Pereira inequality
`ψ x - θ x ≤ ψ (x^(1/2)) + ψ (x^(1/3)) + ψ (x^(1/5))` together with `ψ t ≤ (3/2) t`
(`Chebotarev.PSI.psi_le_three_halves_mul`) and `x^(1/3) ≤ √x / 4`, `x^(1/5) ≤ √x / 12`.
For `x < 4096` use `ψ n - θ n = log (lcm (1..n)) - log (n#)` and a kernel computation
(`decide +kernel`, no `native_decide`) checking `lcm(1..n) ≤ n# * 7 ^ s` with `s * s ≤ n`.
-/

open Chebyshev Real

namespace Chebotarev.PSI2

/-- Kernel-friendly check. State: `n`, `L = lcm (1..n)`, `R ≤ n#` (product of the primes `≤ n`,
primes being detected by `gcd (lcm (1..n)) (n+1) = 1`), `s` with `s * s ≤ n`.
Checks `L ≤ R * 7 ^ s` for `fuel` consecutive values of `n`. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, n, L, R, s =>
    match Nat.ble L (R * 7 ^ s) with
    | true => chk fuel (n + 1) (Nat.lcm L (n + 1))
        (cond (Nat.beq (Nat.gcd L (n + 1)) 1) (R * (n + 1)) R)
        (cond (Nat.ble ((s + 1) * (s + 1)) (n + 1)) (s + 1) s)
    | false => false

theorem primorial_succ_prime {n : ℕ} (h : (n + 1).Prime) :
    primorial (n + 1) = primorial n * (n + 1) := by
  unfold primorial
  rw [Finset.prod_filter, Finset.prod_range_succ, ← Finset.prod_filter]
  simp only [h, ↓reduceIte]

theorem prime_succ_of_gcd_lcmUpto {n : ℕ} (hn : 1 ≤ n)
    (h : Nat.gcd (Nat.lcmUpto n) (n + 1) = 1) : (n + 1).Prime := by
  by_contra hnp
  have h2 : n + 1 ≠ 1 := by omega
  have hq : (Nat.minFac (n + 1)).Prime := Nat.minFac_prime h2
  have hqd : Nat.minFac (n + 1) ∣ n + 1 := Nat.minFac_dvd _
  have hqle : Nat.minFac (n + 1) ≤ n + 1 := Nat.minFac_le (by omega)
  have hqne : Nat.minFac (n + 1) ≠ n + 1 := by
    intro he
    exact hnp (he ▸ hq)
  have hqn : Nat.minFac (n + 1) ≤ n := by omega
  have hqL : Nat.minFac (n + 1) ∣ Nat.lcmUpto n := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨hq.one_le, hqn⟩)
  have := Nat.dvd_gcd hqL hqd
  rw [h] at this
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)

theorem chk_spec : ∀ fuel n L R s : ℕ, chk fuel n L R s = true → 1 ≤ n →
    L = Nat.lcmUpto n → R ≤ primorial n → s * s ≤ n →
    ∀ m : ℕ, n ≤ m → m < n + fuel →
      ∃ t : ℕ, t * t ≤ m ∧ Nat.lcmUpto m ≤ primorial m * 7 ^ t := by
  intro fuel
  induction fuel with
  | zero => intro n L R s _ _ _ _ _ m h1 h2; omega
  | succ fuel ih =>
    intro n L R s h hn hL hR hs m hnm hm
    simp only [chk] at h
    split at h
    · next hb =>
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · refine ⟨s, hs, ?_⟩
        have h1 := Nat.le_of_ble_eq_true hb
        rw [hL] at h1
        exact h1.trans (Nat.mul_le_mul_right _ hR)
      · refine ih (n + 1) _ _ _ h (by omega) ?_ ?_ ?_ m (by omega) (by omega)
        · rw [hL, Chebotarev.PSI.lcmUpto_succ]
        · cases hg : Nat.beq (Nat.gcd L (n + 1)) 1 with
          | true =>
            simp only [Bool.cond_true]
            have hg1 : Nat.gcd L (n + 1) = 1 := Nat.eq_of_beq_eq_true hg
            rw [hL] at hg1
            rw [primorial_succ_prime (prime_succ_of_gcd_lcmUpto hn hg1)]
            exact Nat.mul_le_mul_right _ hR
          | false =>
            simp only [Bool.cond_false]
            exact hR.trans (primorial_mono (Nat.le_succ n))
        · cases hq : Nat.ble ((s + 1) * (s + 1)) (n + 1) with
          | true =>
            simp only [Bool.cond_true]
            exact Nat.le_of_ble_eq_true hq
          | false =>
            simp only [Bool.cond_false]
            omega
    · cases h

theorem chk_4095 : chk 4095 1 1 1 1 = true := by decide +kernel

theorem lcmUpto_one : Nat.lcmUpto 1 = 1 := by
  simp [Nat.lcmUpto]

/-- Small range at integers. -/
theorem psi_sub_theta_nat_le {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 4096) :
    ψ (n : ℝ) - θ (n : ℝ) ≤ 2 * √(n : ℝ) := by
  obtain ⟨t, ht, hle⟩ := chk_spec 4095 1 1 1 1 chk_4095 le_rfl lcmUpto_one.symm
    (by simp) (by norm_num) n hn1 (by omega)
  have hprim : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  have hL : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have h1 : Real.log (Nat.lcmUpto n : ℝ) ≤ Real.log ((primorial n : ℝ) * (7 : ℝ) ^ t) := by
    apply Real.log_le_log hL
    exact_mod_cast hle
  rw [Real.log_mul hprim.ne' (by positivity), Real.log_pow] at h1
  have h2 : (t : ℝ) ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : ((t * t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht
    push_cast at this
    nlinarith
  have h3 : (t : ℝ) * Real.log 7 ≤ t * 2 :=
    mul_le_mul_of_nonneg_left Chebotarev.PSI.log_seven_le (Nat.cast_nonneg t)
  rw [psi_eq_log_lcmUpto, theta_eq_log_primorial, Nat.floor_natCast]
  linarith

/-- Small range. -/
theorem psi_sub_theta_le_of_small {x : ℝ} (hx : 0 ≤ x) (hx' : x < 4096) :
    ψ x - θ x ≤ 2 * √x := by
  rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
  · have hlt : x < 2 := by
      have := (Nat.floor_eq_zero.1 h0)
      linarith
    rw [psi_eq_zero_of_lt_two hlt, theta_eq_zero_of_lt_two hlt]
    simp
  · have hf : ⌊x⌋₊ < 4096 := (Nat.floor_lt hx).2 (by exact_mod_cast hx')
    have h := psi_sub_theta_nat_le hpos hf
    have h2 : √((⌊x⌋₊ : ℕ) : ℝ) ≤ √x := Real.sqrt_le_sqrt (Nat.floor_le hx)
    rw [psi_eq_psi_coe_floor x, theta_eq_theta_coe_floor x]
    linarith

/-- Large range. -/
theorem psi_sub_theta_le_of_large {x : ℝ} (hx : 4096 ≤ x) : ψ x - θ x ≤ 2 * √x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hs : (64 : ℝ) ≤ √x := by
    have h := Real.sqrt_le_sqrt (show (64 : ℝ) ^ 2 ≤ x by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hspos : (0 : ℝ) < √x := by linarith
  have h2 : x ^ (2 : ℝ)⁻¹ = √x := by rw [Real.sqrt_eq_rpow, one_div]
  have h3pow : (x ^ (3 : ℝ)⁻¹) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have h5pow : (x ^ (5 : ℝ)⁻¹) ^ 5 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have h3nn : (0 : ℝ) ≤ x ^ (3 : ℝ)⁻¹ := Real.rpow_nonneg hx0 _
  have h5nn : (0 : ℝ) ≤ x ^ (5 : ℝ)⁻¹ := Real.rpow_nonneg hx0 _
  have h3 : x ^ (3 : ℝ)⁻¹ ≤ √x / 4 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [h3pow]
    have : √x * √x * 64 ≤ √x * √x * √x :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have e : (√x / 4) ^ 3 = √x * √x * √x / 64 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    calc x * 64 = √x * √x * 64 := by rw [hss]
      _ ≤ _ := this
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ √x / 12 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [h5pow]
    have h64 : (248832 : ℝ) ≤ √x * √x * √x := by
      have a1 : (64 : ℝ) * 64 ≤ √x * √x := mul_le_mul hs hs (by norm_num) hspos.le
      have a2 : (64 : ℝ) * 64 * 64 ≤ √x * √x * √x := mul_le_mul a1 hs (by norm_num) (by positivity)
      linarith
    have : √x * √x * 248832 ≤ √x * √x * (√x * √x * √x) :=
      mul_le_mul_of_nonneg_left h64 (by positivity)
    have e : (√x / 12) ^ 5 = √x * √x * (√x * √x * √x) / 248832 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    calc x * 248832 = √x * √x * 248832 := by rw [hss]
      _ ≤ _ := this
  have hc := psi_sub_theta_le_psi_add_psi_add_psi x
  have b2 := Chebotarev.PSI.psi_le_three_halves_mul (x ^ (2 : ℝ)⁻¹) (by rw [h2]; exact hspos.le)
  have b3 := Chebotarev.PSI.psi_le_three_halves_mul (x ^ (3 : ℝ)⁻¹) h3nn
  have b5 := Chebotarev.PSI.psi_le_three_halves_mul (x ^ (5 : ℝ)⁻¹) h5nn
  rw [h2] at b2 hc
  linarith

/-- **Explicit bound for the prime-power part of ψ**: `ψ x - θ x ≤ 2 √x` for all `x ≥ 0`. -/
theorem psi_sub_theta_le (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x := by
  rcases lt_or_ge x 4096 with h | h
  · exact psi_sub_theta_le_of_small hx h
  · exact psi_sub_theta_le_of_large h

end Chebotarev.PSI2

#print axioms Chebotarev.PSI2.psi_sub_theta_le
