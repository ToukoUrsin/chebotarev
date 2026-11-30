/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# An explicit Chebyshev bound for Mathlib's ψ

* `Chebotarev.PSI.psi_le_two_mul`: `ψ t ≤ 2 t` for all real `t ≥ 0`.
* `Chebotarev.PSI.psi_le_three_halves_mul`: `ψ t ≤ (3/2) t` for all real `t ≥ 0`.

Method: for large `t` use `θ t ≤ log 4 * t` and Mathlib's bounds for `ψ - θ`; for small `t`
use `ψ n = log (lcm (1..n))` and a kernel computation (`decide +kernel`, no `native_decide`)
checking `lcm(1..n) ≤ 7 ^ n` (resp. `lcm(1..n) ^ 2 ≤ 20 ^ n`).
-/

open Chebyshev Real

namespace Chebotarev.PSI

/-- Kernel-friendly check: with `L = lcm (1..n)` and `P = a ^ n`, checks `lcm(1..m) ^ e ≤ a ^ m` for the
`fuel` consecutive values `m = n, n+1, …`. -/
def chk (a e : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, n, L, P =>
    match Nat.ble (L ^ e) P with
    | true => chk a e fuel (n + 1) (Nat.lcm L (n + 1)) (a * P)
    | false => false

theorem lcmUpto_succ (n : ℕ) : Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := by
  unfold Nat.lcmUpto
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.lcm_insert, Nat.lcm_comm]
  rfl

theorem lcmUpto_zero : Nat.lcmUpto 0 = 1 := by
  simp [Nat.lcmUpto]

theorem chk_spec (a e : ℕ) : ∀ fuel n : ℕ, chk a e fuel n (Nat.lcmUpto n) (a ^ n) = true →
    ∀ m : ℕ, n ≤ m → m < n + fuel → (Nat.lcmUpto m) ^ e ≤ a ^ m := by
  intro fuel
  induction fuel with
  | zero => intro n _ m h1 h2; omega
  | succ fuel ih =>
    intro n h m hnm hm
    simp only [chk] at h
    split at h
    · next hb =>
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · exact Nat.le_of_ble_eq_true hb
      · refine ih (n + 1) ?_ m (by omega) (by omega)
        rwa [lcmUpto_succ, pow_succ, mul_comm]
    · cases h

theorem chk_spec' (a e N : ℕ) (h : chk a e N 0 1 1 = true) (m : ℕ) (hm : m < N) :
    (Nat.lcmUpto m) ^ e ≤ a ^ m := by
  refine chk_spec a e N 0 ?_ m (Nat.zero_le _) (by omega)
  rwa [lcmUpto_zero, pow_zero]

theorem chk_7_1_400 : chk 7 1 400 0 1 1 = true := by decide +kernel

theorem chk_20_2_2809 : chk 20 2 2809 0 1 1 = true := by decide +kernel

theorem mul_psi_le_of_pow_le {a e n : ℕ} (h : (Nat.lcmUpto n) ^ e ≤ a ^ n) :
    (e : ℝ) * ψ (n : ℝ) ≤ n * Real.log a := by
  rw [psi_eq_log_lcmUpto, ← Real.log_pow, ← Real.log_pow]
  apply Real.log_le_log
  · have := Nat.lcmUpto_pos n
    positivity
  · exact_mod_cast h

theorem exp_one_sq_gt : (7.38 : ℝ) < Real.exp 1 * Real.exp 1 := by
  have := Real.exp_one_gt_d9
  nlinarith

theorem exp_two_gt : (7 : ℝ) < Real.exp 2 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h]; linarith [exp_one_sq_gt]

theorem exp_three_gt : (20 : ℝ) < Real.exp 3 := by
  have h : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have := Real.exp_one_gt_d9
  have := exp_one_sq_gt
  rw [h]; nlinarith

theorem log_seven_le : Real.log 7 ≤ 2 :=
  (Real.log_le_iff_le_exp (by norm_num)).2 exp_two_gt.le

theorem log_twenty_le : Real.log 20 ≤ 3 :=
  (Real.log_le_iff_le_exp (by norm_num)).2 exp_three_gt.le

theorem log_four_lt : Real.log 4 < 1.3862943616 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [(by norm_num : (4 : ℝ) = 2 ^ 2), Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_lt_d9]

/-- Small range for the constant `2`. -/
theorem psi_nat_le_two_mul {n : ℕ} (hn : n < 400) : ψ (n : ℝ) ≤ 2 * n := by
  have h := mul_psi_le_of_pow_le (a := 7) (e := 1) (chk_spec' 7 1 400 chk_7_1_400 n hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have := mul_le_mul_of_nonneg_left log_seven_le hn0
  push_cast at h
  linarith

/-- Small range for the constant `3/2`. -/
theorem psi_nat_le_three_halves_mul {n : ℕ} (hn : n < 2809) : ψ (n : ℝ) ≤ 3 / 2 * n := by
  have h := mul_psi_le_of_pow_le (a := 20) (e := 2)
    (chk_spec' 20 2 2809 chk_20_2_2809 n hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have := mul_le_mul_of_nonneg_left log_twenty_le hn0
  push_cast at h
  linarith

/-- Large range for the constant `2`. -/
theorem psi_le_two_mul_of_large {t : ℝ} (ht : 400 ≤ t) : ψ t ≤ 2 * t := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hs : (20 : ℝ) ≤ √t := by
    have h := Real.sqrt_le_sqrt (show (20 : ℝ) ^ 2 ≤ t by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hss : √t * √t = t := Real.mul_self_sqrt ht0
  have hlog : Real.log t = 2 * Real.log √t := by rw [Real.log_sqrt ht0]; ring
  have hspos : (0 : ℝ) < √t := by linarith
  have h1 : Real.log (√t / 20) ≤ √t / 20 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hspos.ne' (by norm_num)] at h1
  have h2 : Real.log √t ≤ 2 + √t / 20 := by linarith [log_twenty_le]
  have h3 := psi_le (x := t) (by linarith)
  have h4 : Real.log 4 * t ≤ 1.3862943616 * t := mul_le_mul_of_nonneg_right log_four_lt.le ht0
  have h5 : 2 * √t * Real.log t ≤ 2 * √t * (2 * (2 + √t / 20)) := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : 20 * √t ≤ √t * √t := mul_le_mul_of_nonneg_right hs hspos.le
  have h7 : 2 * √t * (2 * (2 + √t / 20)) = 8 * √t + (√t * √t) / 5 := by ring
  rw [hss] at h7
  nlinarith

/-- **Explicit Chebyshev bound**: `ψ t ≤ 2 t` for all `t ≥ 0`. -/
theorem psi_le_two_mul (t : ℝ) (ht : 0 ≤ t) : Chebyshev.psi t ≤ 2 * t := by
  rcases lt_or_ge t 400 with h | h
  · rw [psi_eq_psi_coe_floor]
    have hf : ⌊t⌋₊ < 400 := (Nat.floor_lt ht).2 (by exact_mod_cast h)
    have := psi_nat_le_two_mul hf
    have := Nat.floor_le ht
    linarith
  · exact psi_le_two_mul_of_large h

/-- Large range for the constant `3/2`. -/
theorem psi_le_three_halves_mul_of_large {t : ℝ} (ht : 2809 ≤ t) : ψ t ≤ 3 / 2 * t := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hs : (53 : ℝ) ≤ √t := by
    have h := Real.sqrt_le_sqrt (show (53 : ℝ) ^ 2 ≤ t by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hss : √t * √t = t := Real.mul_self_sqrt ht0
  have hspos : (0 : ℝ) < √t := by linarith
  have hroot : ∀ k : ℝ, 2 ≤ k → ψ (t ^ k⁻¹) ≤ 2 * √t := by
    intro k hk
    have hle : t ^ k⁻¹ ≤ √t := by
      rw [Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_le ht1
      rw [one_div]
      exact inv_anti₀ (by norm_num) hk
    exact (psi_mono hle).trans (psi_le_two_mul _ hspos.le)
  have h1 := psi_sub_theta_le_psi_add_psi_add_psi t
  have h2 := hroot 2 le_rfl
  have h3 := hroot 3 (by norm_num)
  have h5 := hroot 5 (by norm_num)
  have hθ := theta_le_log4_mul_x ht0
  have h4 : Real.log 4 * t ≤ 1.3862943616 * t := mul_le_mul_of_nonneg_right log_four_lt.le ht0
  have h6 : 53 * √t ≤ √t * √t := mul_le_mul_of_nonneg_right hs hspos.le
  nlinarith

/-- `ψ t ≤ (3/2) t` for all `t ≥ 0`. -/
theorem psi_le_three_halves_mul (t : ℝ) (ht : 0 ≤ t) : Chebyshev.psi t ≤ 3 / 2 * t := by
  rcases lt_or_ge t 2809 with h | h
  · rw [psi_eq_psi_coe_floor]
    have hf : ⌊t⌋₊ < 2809 := (Nat.floor_lt ht).2 (by exact_mod_cast h)
    have := psi_nat_le_three_halves_mul hf
    have := Nat.floor_le ht
    linarith
  · exact psi_le_three_halves_mul_of_large h

end Chebotarev.PSI

#print axioms Chebotarev.PSI.psi_le_two_mul
#print axioms Chebotarev.PSI.psi_le_three_halves_mul
