/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs3

/-!
# Sharp Stage 2 final inequality (Bach–Sorenson constants, general signature)

Abstract analytic step.  From the explicit formula for the kernel bsKer (complex coefficients
a i, zero multiplicities m ρ dominated by M ρ), the kernel bounds, the bound for the sum over
the critical zeros for a field with r₁ real and r₂ complex places and the bound for the "bad"
prime powers, we deduce that there is an index i with clean i, sel i and
t i ≤ (4 * log D + 2.5 * n + 5) ^ 2.

Main results:
* Chebotarev.S2.FI2S.final_ineq_core: polynomial core of the numerical inequality.
* Chebotarev.S2.FI2S.final_ineq_bs2: the numerical inequality in L, n, r₁, r₂, s, y.
* Chebotarev.S2.FI2S.exists_sel_le_bs_of_dec: the theorem for arbitrary Decidable instances
  (and with the trivial-zero bound in the weaker form M (-k) ≤ r₁ + r₂).
* Chebotarev.S2.FI2S.exists_sel_le_bs: the theorem, stated with open Classical.
-/

open Chebotarev

namespace Chebotarev.S2.FI2S

/-- The quadratic inequality at the heart of the argument (variables L = log D, r₁, r₂). -/
theorem quad_core (L r₁ r₂ : ℝ) (hL : 1.0985 ≤ L) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hn2 : 2 ≤ r₁ + 2 * r₂) (hn : r₁ + 2 * r₂ ≤ 2 * L) :
    0 < 0.203 * (4 * L + 2.5 * (r₁ + 2 * r₂) + 5) ^ 2
      - 1.2506 * ((4 * L + 2.5 * (r₁ + 2 * r₂) + 5)
          * (1 + L / 3 - 0.5478 * r₁ - 0.891 * r₂) + 0.0107)
      - 1.031 * (r₁ + r₂)
      - 0.36788 * (2.8856 * ((3.5456 + 0.125 * (4 * L + 2.5 * (r₁ + 2 * r₂) + 5)) * L)
          + 2 * (r₁ + 2 * r₂) * (4 * L + 2.5 * (r₁ + 2 * r₂) + 5)) := by
  have h01 := mul_nonneg (sub_nonneg.mpr hL) hr₁
  have h02 := mul_nonneg (sub_nonneg.mpr hL) hr₂
  have h03 := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hn2)
  have h04 := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hn)
  have h13 := mul_nonneg hr₁ (sub_nonneg.mpr hn2)
  have h23 := mul_nonneg hr₂ (sub_nonneg.mpr hn2)
  nlinarith [h01, h02, h03, h04, h13, h23]

/-- The main term. -/
theorem core_T0 (s y : ℝ) (hy : 5.3216 ≤ y) : y * (0.203 * s ^ 2) ≤ s ^ 2 * (y - 1) / 4 := by
  have h := mul_nonneg (sq_nonneg s) (show (0 : ℝ) ≤ (y - 1) / 4 - 0.203 * y by linarith)
  linarith

/-- The critical zeros (U is the upper bound for the critical zero sum C). -/
theorem core_T1 (L s y C U w : ℝ) (hs0 : 14.394 ≤ s) (hsL : 4 * L + 10 ≤ s)
    (hw0 : 0 ≤ w) (hw : w * s ^ 2 = 1) (hy : 5.3216 ≤ y)
    (hC0 : 0 ≤ C) (hC : C ≤ U) (hU : U ≤ 1 + L / 3) :
    (s + w) * (y + 4 / 3) * C ≤ y * (1.2506 * (s * U + 0.0107)) := by
  have hspos : 0 ≤ s := by linarith
  have hsC : s * C ≤ s * U := mul_le_mul_of_nonneg_left hC hspos
  have hss : 14.394 * s ≤ s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hs0 hspos
    linarith
  have hC1 : C ≤ 0.0107 * s ^ 2 := by linarith
  have hwC : w * C ≤ 0.0107 := by
    have h := mul_le_mul_of_nonneg_left hC1 hw0
    have e : w * (0.0107 * s ^ 2) = 0.0107 * (w * s ^ 2) := by ring
    rw [e, hw] at h
    linarith
  have hB : (s + w) * C ≤ s * U + 0.0107 := by linarith
  have hB0 : 0 ≤ (s + w) * C := mul_nonneg (by linarith) hC0
  have h1 : (s + w) * C * (y + 4 / 3) ≤ (s + w) * C * (1.2506 * y) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0
  have h2 : (s + w) * C * (1.2506 * y) ≤ (s * U + 0.0107) * (1.2506 * y) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  linarith

/-- The trivial zeros (N bounds the multiplicities). -/
theorem core_T2 (N s y w P : ℝ) (hN0 : 0 ≤ N)
    (hw0 : 0 ≤ w) (hw : w * s ^ 2 = 1) (hw1 : w ≤ 0.00483)
    (hy0 : 0 ≤ y) (hys : y ≤ 0.3714 * s) (hP : P ≤ 1.645) :
    N * (y + y ^ 3 * w / 6 + P * (y * w)) ≤ y * (1.031 * N) := by
  have hy2 : y ^ 2 ≤ 0.138 * s ^ 2 := by
    have h := pow_le_pow_left₀ hy0 hys 2
    have e : (0.3714 * s) ^ 2 = 0.13793796 * s ^ 2 := by ring
    rw [e] at h
    linarith [sq_nonneg s]
  have hy2w : y ^ 2 * w ≤ 0.138 := by
    have h := mul_le_mul_of_nonneg_right hy2 hw0
    have e : 0.138 * s ^ 2 * w = 0.138 * (w * s ^ 2) := by ring
    rw [e, hw] at h
    linarith
  have hPw : P * w ≤ 1.645 * 0.00483 := mul_le_mul hP hw1 hw0 (by norm_num)
  have hb : 1 + y ^ 2 * w / 6 + P * w ≤ 1.031 := by linarith
  have h := mul_le_mul_of_nonneg_left hb (mul_nonneg hy0 hN0)
  have e : N * (y + y ^ 3 * w / 6 + P * (y * w))
      = y * N * (1 + y ^ 2 * w / 6 + P * w) := by ring
  rw [e]
  linarith

/-- The prime side. -/
theorem core_T3 (L n s y E l2 : ℝ) (hL0 : 0 ≤ L) (hn0 : 0 ≤ n) (hs0 : 0 ≤ s)
    (hy0 : 0 ≤ y) (hy_hi : y ≤ 3.5456 + 0.125 * s)
    (hE0 : 0 ≤ E) (hE : E ≤ 0.36788) (hl2 : 0.6931 ≤ l2) :
    y * E * (2 * y * L / l2 + 2 * n * s)
      ≤ y * (0.36788 * (2.8856 * ((3.5456 + 0.125 * s) * L) + 2 * n * s)) := by
  have hyL : 0 ≤ y * L := mul_nonneg hy0 hL0
  have h3a : 2 * y * L / l2 ≤ 2.8856 * (y * L) := by
    rw [div_le_iff₀ (by linarith)]
    have h := mul_nonneg hyL (sub_nonneg.mpr hl2)
    linarith
  have h3b : y * L ≤ (3.5456 + 0.125 * s) * L := mul_le_mul_of_nonneg_right hy_hi hL0
  have hns : 0 ≤ n * s := mul_nonneg hn0 hs0
  have hsL : 0 ≤ s * L := mul_nonneg hs0 hL0
  have hJ0 : 0 ≤ 2.8856 * ((3.5456 + 0.125 * s) * L) + 2 * n * s := by linarith
  have h3c : 2 * y * L / l2 + 2 * n * s
      ≤ 2.8856 * ((3.5456 + 0.125 * s) * L) + 2 * n * s := by
    linarith
  have h3d : E * (2 * y * L / l2 + 2 * n * s)
      ≤ 0.36788 * (2.8856 * ((3.5456 + 0.125 * s) * L) + 2 * n * s) :=
    (mul_le_mul_of_nonneg_left h3c hE0).trans (mul_le_mul_of_nonneg_right hE hJ0)
  have h := mul_le_mul_of_nonneg_left h3d hy0
  linarith

/-- Polynomial core of the final inequality: all transcendental constants are replaced by
variables with rational bounds (E = 1/e, l2 = log 2, κ₁ = (log π + 1/2)/3,
κ₂ = 2 (log (2π) - 1/2)/3, P = π²/6, y = 2 log s). -/
theorem final_ineq_core (L n r₁ r₂ s y C E l2 κ₁ κ₂ P : ℝ)
    (hL : 1.0985 ≤ L) (hn2 : 2 ≤ n) (hn : n ≤ 2 * L) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hnr : n = r₁ + 2 * r₂) (hs : s = 4 * L + 2.5 * n + 5)
    (hy_lo : 5.3216 ≤ y) (hy_hi : y ≤ 3.5456 + 0.125 * s)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 + L / 3 - (κ₁ * r₁ + κ₂ * r₂))
    (hκ₁ : 0.5478 ≤ κ₁) (hκ₂ : 0.891 ≤ κ₂)
    (hE0 : 0 ≤ E) (hE : E ≤ 0.36788) (hl2 : 0.6931 ≤ l2) (hP : P ≤ 1.645) :
    (s + 1 / s ^ 2) * (y + 4 / 3) * C
        + (r₁ + r₂) * (y + y ^ 3 * (1 / s ^ 2) / 6 + P * (y * (1 / s ^ 2)))
        + y * E * (2 * y * L / l2 + 2 * n * s)
      < s ^ 2 * (y - 1) / 4 := by
  have hs0 : 14.394 ≤ s := by linarith
  have hsL : 4 * L + 10 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hy0 : 0 < y := by linarith
  have hx : 207.18 ≤ s ^ 2 := by
    have h := mul_le_mul hs0 hs0 (by norm_num) hspos.le
    linarith
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = 1 / s ^ 2 := ⟨_, rfl⟩
  rw [← hwdef]
  have hw0 : 0 ≤ w := by rw [hwdef]; positivity
  have hw : w * s ^ 2 = 1 := by rw [hwdef]; field_simp
  have hw1 : w ≤ 0.00483 := by
    have h := mul_le_mul_of_nonneg_left hx hw0
    linarith
  have hys : y ≤ 0.3714 * s := by linarith
  have hk1 : 0.5478 * r₁ ≤ κ₁ * r₁ := mul_le_mul_of_nonneg_right hκ₁ hr₁
  have hk2 : 0.891 * r₂ ≤ κ₂ * r₂ := mul_le_mul_of_nonneg_right hκ₂ hr₂
  have hT0 := core_T0 s y hy_lo
  have hT1 := core_T1 L s y C (1 + L / 3 - 0.5478 * r₁ - 0.891 * r₂) w hs0 hsL hw0 hw hy_lo
    hC0 (by linarith) (by linarith)
  have hT2 := core_T2 (r₁ + r₂) s y w P (by linarith) hw0 hw hw1 hy0.le hys hP
  have hT3 := core_T3 L n s y E l2 hL0 hn0 hspos.le hy0.le hy_hi hE0 hE hl2
  have hQ := quad_core L r₁ r₂ hL hr₁ hr₂ (by linarith) (by linarith)
  rw [← hnr, ← hs] at hQ
  have hfin := mul_pos hy0 hQ
  linarith only [hT0, hT1, hT2, hT3, hfin]

/-- The numerical inequality behind the Bach–Sorenson constants, general signature
(L = log D, s = √x, y = log x, C = the sum over the critical zeros). -/
theorem final_ineq_bs2 (L n r₁ r₂ s y C : ℝ) (hL : Real.log 3 ≤ L) (hn2 : 2 ≤ n)
    (hn : n ≤ 2 * L) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hnr : n = r₁ + 2 * r₂)
    (hs : s = 4 * L + 2.5 * n + 5) (hy : y = 2 * Real.log s) (hC0 : 0 ≤ C)
    (hC : C ≤ 1 + L / 3 - ((Real.log Real.pi + 1 / 2) / 3 * r₁
        + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * r₂)) :
    (s + 1 / s ^ 2) * (y + 4 / 3) * C
        + (r₁ + r₂) * (y + y ^ 3 / (6 * s ^ 2) + Real.pi ^ 2 / 6 * (y / s ^ 2))
        + y / Real.exp 1 * (2 * y * L / Real.log 2 + 2 * n * s)
      < s ^ 2 * (y - 1) / 4 := by
  have hl3 := Real.log_three_gt_d9
  have hl2lo := Real.log_two_gt_d9
  have hl2hi := Real.log_two_lt_d9
  have hL' : 1.0985 ≤ L := by linarith
  have hs0 : 14.394 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  have hs16 : 0 < s / 16 := by positivity
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast; ring
  have hdiv : Real.log (s / 16) = Real.log s - 4 * Real.log 2 := by
    rw [Real.log_div hspos.ne' (by norm_num), hlog16]
  have hup := Real.log_le_sub_one_of_pos hs16
  have hlo := Real.one_sub_inv_le_log_of_pos hs16
  have hinv : (s / 16)⁻¹ ≤ 1.1116 := by
    rw [inv_div, div_le_iff₀ hspos]
    linarith
  rw [hdiv] at hup hlo
  have hy_lo : 5.3216 ≤ y := by rw [hy]; linarith
  have hy_hi : y ≤ 3.5456 + 0.125 * s := by rw [hy]; linarith
  -- κ₁, κ₂
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hpi3 : 0 < Real.pi / 3 := by positivity
  have hlogpi := Real.one_sub_inv_le_log_of_pos hpi3
  have hinvpi : (Real.pi / 3)⁻¹ ≤ 0.955 := by
    rw [inv_div, div_le_iff₀ hpi0]
    linarith
  rw [Real.log_div hpi0.ne' (by norm_num)] at hlogpi
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) hpi0.ne'
  have hκ₁ : 0.5478 ≤ (Real.log Real.pi + 1 / 2) / 3 := by linarith
  have hκ₂ : 0.891 ≤ 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 := by
    rw [hlog2pi]; linarith
  -- 1/e
  have hE0 : 0 ≤ (Real.exp 1)⁻¹ := (inv_pos.mpr (Real.exp_pos 1)).le
  have hE : (Real.exp 1)⁻¹ ≤ 0.36788 := by
    rw [← one_div, div_le_iff₀ (Real.exp_pos 1)]
    have := Real.exp_one_gt_d9
    linarith
  -- π²/6
  have hP : Real.pi ^ 2 / 6 ≤ 1.645 := by
    have h : Real.pi ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ hpi0.le hpi'.le 2
    norm_num at h
    linarith
  have key := final_ineq_core L n r₁ r₂ s y C (Real.exp 1)⁻¹ (Real.log 2)
    ((Real.log Real.pi + 1 / 2) / 3) (2 * (Real.log (2 * Real.pi) - 1 / 2) / 3)
    (Real.pi ^ 2 / 6) hL' hn2 hn hr₁ hr₂ hnr hs hy_lo hy_hi hC0 hC hκ₁ hκ₂
    hE0 hE (by linarith) hP
  calc (s + 1 / s ^ 2) * (y + 4 / 3) * C
        + (r₁ + r₂) * (y + y ^ 3 / (6 * s ^ 2) + Real.pi ^ 2 / 6 * (y / s ^ 2))
        + y / Real.exp 1 * (2 * y * L / Real.log 2 + 2 * n * s)
      = (s + 1 / s ^ 2) * (y + 4 / 3) * C
        + (r₁ + r₂) * (y + y ^ 3 * (1 / s ^ 2) / 6 + Real.pi ^ 2 / 6 * (y * (1 / s ^ 2)))
        + y * (Real.exp 1)⁻¹ * (2 * y * L / Real.log 2 + 2 * n * s) := by ring
    _ < s ^ 2 * (y - 1) / 4 := key

/-- Bounds for the contribution of the trivial zeros ρ = -k: k = 0, k = 1, k ≥ 2
(copied from Chebotarev.FI3A). -/
noncomputable def trivC (x y : ℝ) : ℕ → ℝ
  | 0 => y
  | 1 => y ^ 3 / (6 * x)
  | (k + 2) => y / (x * ((k : ℝ) + 1) ^ 2)

theorem trivC_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) : ∀ k : ℕ, 0 ≤ trivC x y k
  | 0 => hy
  | 1 => by show 0 ≤ y ^ 3 / (6 * x); positivity
  | (k + 2) => by show 0 ≤ y / (x * ((k : ℝ) + 1) ^ 2); positivity

theorem hasSum_trivC (x y : ℝ) :
    HasSum (trivC x y) (y + y ^ 3 / (6 * x) + Real.pi ^ 2 / 6 * (y / x)) := by
  have h0 : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa using h
  have h2 : HasSum (fun k : ℕ => trivC x y (k + 2)) (Real.pi ^ 2 / 6 * (y / x)) := by
    have h := h0.mul_right (y / x)
    convert h using 1
    ext k
    show y / (x * ((k : ℝ) + 1) ^ 2) = 1 / ((k : ℝ) + 1) ^ 2 * (y / x)
    rw [div_mul_div_comm, one_mul, mul_comm x]
  have h3 := (hasSum_nat_add_iff 2).mp h2
  convert h3 using 1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  show _ = Real.pi ^ 2 / 6 * (y / x) + (y + y ^ 3 / (6 * x))
  ring

/-- **Sharp Stage 2 final inequality**, with arbitrary families of decidability instances for
the if-then-else in the hypotheses hcritsum, hcrit, hbad, and with the bound for the
multiplicities of the trivial zeros in the (weaker) uniform form M (-k) ≤ r₁ + r₂. -/
theorem exists_sel_le_bs_of_dec {ι : Type*} (t ℓ : ι → ℝ) (a : ι → ℂ) (m : ℂ → ℂ) (M : ℂ → ℝ)
    (sel clean : ι → Prop) (D n r₁ r₂ W : ℝ)
    (dec : ∀ (x : ℝ) (i : ι), Decidable (t i ≤ x ∧ ¬ clean i))
    (decρ : ∀ ρ : ℂ, Decidable (ρ.re = 1 / 2))
    (hD : 3 ≤ D) (hn2 : 2 ≤ n) (hn : n ≤ 2 * Real.log D) (hW : 0 ≤ W)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hnr : n = r₁ + 2 * r₂)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (ha : ∀ i, ‖a i‖ ≤ W * (ℓ i * Real.log (t i)))
    (hasel : ∀ i, clean i → a i ≠ 0 → sel i)
    (hmM : ∀ ρ, ‖m ρ‖ ≤ M ρ)
    (hzeros : ∀ ρ, M ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (htriv : ∀ k : ℕ, M (-(k : ℂ)) ≤ r₁ + r₂)
    (hcritsum : Summable (fun ρ : ℂ ↦ @ite ℝ (ρ.re = 1 / 2) (decρ ρ) (M ρ / ‖ρ + 1‖ ^ 2) 0))
    (hcrit : ∑' ρ : ℂ, (@ite ℝ (ρ.re = 1 / 2) (decρ ρ) (M ρ / ‖ρ + 1‖ ^ 2) 0)
        ≤ 1 + Real.log D / 3 - ((Real.log Real.pi + 1 / 2) / 3 * r₁
            + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * r₂))
    (hEF : ∀ x : ℝ, 1 < x → Summable (fun ρ : ℂ ↦ m ρ * bsInt x ρ) ∧
        ∑' i, a i * ((bsKer x (t i) : ℝ) : ℂ) = bsInt x 1 - ∑' ρ : ℂ, m ρ * bsInt x ρ)
    (hK1 : ∀ x : ℝ, 1 ≤ x → (bsInt x 1).im = 0 ∧ x * (Real.log x - 1) / 4 ≤ (bsInt x 1).re)
    (hKreal : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, (bsInt x (ω : ℂ)).im = 0 ∧ 0 ≤ (bsInt x (ω : ℂ)).re)
    (hK0 : ∀ x : ℝ, 1 ≤ x → (bsInt x 0).re ≤ Real.log x)
    (hKm1 : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω ≤ -1 → (bsInt x (ω : ℂ)).re ≤ Real.log x ^ 3 / (6 * x))
    (hKneg : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω < -1 →
        (bsInt x (ω : ℂ)).re ≤ Real.log x / (x * (ω + 1) ^ 2))
    (hKcrit : ∀ x : ℝ, 1 ≤ x → ∀ ρ : ℂ, ρ.re = 1 / 2 →
        ‖bsInt x ρ‖ ≤ (Real.sqrt x + 1 / x) * (Real.log x + 4 / 3) / ‖ρ + 1‖ ^ 2)
    (hKsup : ∀ x u : ℝ, 1 ≤ u → u ≤ x → Real.log u * bsKer x u ≤ Real.log x / Real.exp 1)
    (hbad : ∀ x : ℝ, 2 ≤ x → W * ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ clean i) (dec x i) (ℓ i) 0)
        ≤ 2 * Real.log x * Real.log D / Real.log 2 + 2 * n * Real.sqrt x) :
    ∃ i, clean i ∧ sel i ∧ t i ≤ (4 * Real.log D + 2.5 * n + 5) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : 0 ≤ n := by linarith
  have hN0 : 0 ≤ r₁ + r₂ := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log D := ⟨_, rfl⟩
  rw [← hLdef] at hn hcrit hcon
  have hL : Real.log 3 ≤ L := by
    rw [hLdef]; exact Real.log_le_log (by norm_num) hD
  have hL' : 1.0985 ≤ L := by have := Real.log_three_gt_d9; linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 4 * L + 2.5 * n + 5 := ⟨_, rfl⟩
  rw [← hsdef] at hcon
  have hs0 : 14.394 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = s ^ 2 := ⟨_, rfl⟩
  rw [← hxdef] at hcon
  have hx2 : 2 ≤ x := by rw [hxdef]; nlinarith
  have hx1 : 1 < x := by linarith
  have hx1' : 1 ≤ x := hx1.le
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hxpos.le
  have hsqrt : Real.sqrt x = s := by rw [hxdef]; exact Real.sqrt_sq hspos.le
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = Real.log x := ⟨_, rfl⟩
  have hys : y = 2 * Real.log s := by
    rw [hydef, hxdef, Real.log_pow]; push_cast; ring
  have hy0 : 0 ≤ y := by rw [hydef]; exact Real.log_nonneg hx1'
  have hye : 0 ≤ y / Real.exp 1 := div_nonneg hy0 (Real.exp_pos 1).le
  -- the prime-power side
  have hker0 : ∀ i, t i ≤ x → 0 ≤ bsKer x (t i) := by
    intro i hi
    have hti := ht i
    unfold bsKer
    rw [ite_eq_left hi]
    refine mul_nonneg (div_nonneg (by linarith) hx0) (Real.log_nonneg ?_)
    rw [le_div_iff₀ (by linarith)]; linarith
  have hkerz : ∀ i, ¬ t i ≤ x → bsKer x (t i) = 0 := by
    intro i hi
    unfold bsKer
    rw [ite_eq_right hi]
  have hFG : ∀ i, ‖a i * ((bsKer x (t i) : ℝ) : ℂ)‖
      ≤ y / Real.exp 1 * (W * @ite ℝ (t i ≤ x ∧ ¬ clean i) (dec x i) (ℓ i) 0) := by
    intro i
    by_cases hi : t i ≤ x
    · by_cases hc : clean i
      · have ha0 : a i = 0 := by
          by_contra h
          exact absurd (hcon i hc (hasel i hc h)) (not_lt.mpr hi)
        rw [ha0, ite_eq_right (fun h => h.2 hc)]; simp
      · rw [ite_eq_left ⟨hi, hc⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hker0 i hi)]
        have h1 := hKsup x (t i) (ht i) hi
        rw [← hydef] at h1
        have h2 := mul_le_mul_of_nonneg_right (ha i) (hker0 i hi)
        have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hW (hℓ i))
        calc ‖a i‖ * bsKer x (t i) ≤ W * (ℓ i * Real.log (t i)) * bsKer x (t i) := h2
          _ = W * ℓ i * (Real.log (t i) * bsKer x (t i)) := by ring
          _ ≤ W * ℓ i * (y / Real.exp 1) := h4
          _ = y / Real.exp 1 * (W * ℓ i) := by ring
    · rw [hkerz i hi, ite_eq_right (fun h => hi h.1)]; simp
  have hsupp : ∀ i, i ∉ (hfin x).toFinset → ¬ t i ≤ x := by
    intro i hi; simpa using hi
  have hFnsum : Summable (fun i => ‖a i * ((bsKer x (t i) : ℝ) : ℂ)‖) := by
    apply summable_of_ne_finset_zero (s := (hfin x).toFinset)
    intro i hi
    rw [hkerz i (hsupp i hi)]; simp
  have hGsum : Summable (fun i => @ite ℝ (t i ≤ x ∧ ¬ clean i) (dec x i) (ℓ i) 0) := by
    apply summable_of_ne_finset_zero (s := (hfin x).toFinset)
    intro i hi
    rw [ite_eq_right (fun h => hsupp i hi h.1)]
  have hG := hbad x hx2
  rw [← hLdef, ← hydef, hsqrt] at hG
  have hPrime : ‖∑' i, a i * ((bsKer x (t i) : ℝ) : ℂ)‖
      ≤ y / Real.exp 1 * (2 * y * L / Real.log 2 + 2 * n * s) := by
    calc ‖∑' i, a i * ((bsKer x (t i) : ℝ) : ℂ)‖
        ≤ ∑' i, ‖a i * ((bsKer x (t i) : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hFnsum
      _ ≤ ∑' i, y / Real.exp 1 * (W * @ite ℝ (t i ≤ x ∧ ¬ clean i) (dec x i) (ℓ i) 0) :=
          hFnsum.tsum_le_tsum hFG ((hGsum.mul_left W).mul_left _)
      _ = y / Real.exp 1 * (W * ∑' i, @ite ℝ (t i ≤ x ∧ ¬ clean i) (dec x i) (ℓ i) 0) := by
          rw [Summable.tsum_mul_left _ (hGsum.mul_left W), Summable.tsum_mul_left _ hGsum]
      _ ≤ y / Real.exp 1 * (2 * y * L / Real.log 2 + 2 * n * s) :=
          mul_le_mul_of_nonneg_left hG hye
  -- the zero side
  obtain ⟨hsum, heq⟩ := hEF x hx1
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (s + 1 / x) * (y + 4 / 3) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by
    rw [hBc]
    exact mul_nonneg (add_nonneg hspos.le (div_nonneg zero_le_one hx0)) (by linarith)
  have hM0 : ∀ ρ, 0 ≤ M ρ := fun ρ => (norm_nonneg _).trans (hmM ρ)
  -- critical zeros
  have hfc : ∀ ρ : ℂ, ‖@ite ℂ (ρ.re = 1 / 2) (decρ ρ) (m ρ * bsInt x ρ) 0‖
      ≤ Bc * @ite ℝ (ρ.re = 1 / 2) (decρ ρ) (M ρ / ‖ρ + 1‖ ^ 2) 0 := by
    intro ρ
    by_cases hρ : ρ.re = 1 / 2
    · rw [ite_eq_left hρ, ite_eq_left hρ, norm_mul]
      have h1 := hKcrit x hx1' ρ hρ
      rw [hsqrt, ← hydef, ← hBc] at h1
      calc ‖m ρ‖ * ‖bsInt x ρ‖ ≤ M ρ * (Bc / ‖ρ + 1‖ ^ 2) :=
            mul_le_mul (hmM ρ) h1 (norm_nonneg _) (hM0 ρ)
        _ = Bc * (M ρ / ‖ρ + 1‖ ^ 2) := by ring
    · rw [ite_eq_right hρ, ite_eq_right hρ]; simp
  have hcsum : Summable (fun ρ : ℂ => @ite ℂ (ρ.re = 1 / 2) (decρ ρ) (m ρ * bsInt x ρ) 0) :=
    Summable.of_norm_bounded (hcritsum.mul_left Bc) hfc
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ∑' ρ : ℂ, @ite ℝ (ρ.re = 1 / 2) (decρ ρ) (M ρ / ‖ρ + 1‖ ^ 2) 0 := ⟨_, rfl⟩
  rw [← hTdef] at hcrit
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    apply tsum_nonneg
    intro ρ
    by_cases hρ : ρ.re = 1 / 2
    · rw [ite_eq_left hρ]; exact div_nonneg (hM0 ρ) (by positivity)
    · rw [ite_eq_right hρ]
  have hCrit : ‖∑' ρ : ℂ, @ite ℂ (ρ.re = 1 / 2) (decρ ρ) (m ρ * bsInt x ρ) 0‖ ≤ Bc * T := by
    refine tsum_of_norm_bounded ?_ hfc
    rw [hTdef]; exact hcritsum.hasSum.mul_left Bc
  -- trivial zeros
  have htsum : Summable (fun ρ : ℂ => @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ)) := by
    refine (hsum.sub hcsum).congr ?_
    intro ρ
    by_cases hρ : ρ.re = 1 / 2
    · simp only [ite_eq_left hρ]; ring
    · simp only [ite_eq_right hρ]; ring
  have hsplit : ∑' ρ : ℂ, m ρ * bsInt x ρ
      = ∑' ρ : ℂ, @ite ℂ (ρ.re = 1 / 2) (decρ ρ) (m ρ * bsInt x ρ) 0
        + ∑' ρ : ℂ, @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ) := by
    rw [← hcsum.tsum_add htsum]
    apply tsum_congr
    intro ρ
    by_cases hρ : ρ.re = 1 / 2
    · rw [ite_eq_left hρ, ite_eq_left hρ, add_zero]
    · rw [ite_eq_right hρ, ite_eq_right hρ, zero_add]
  have hginj : Function.Injective (fun k : ℕ => -(k : ℂ)) := fun a b h => by simpa using h
  have hsupp2 : Function.support (fun ρ : ℂ => @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ))
      ⊆ Set.range (fun k : ℕ => -(k : ℂ)) := by
    intro ρ hρ
    have hρ' : @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ) ≠ 0 := hρ
    by_cases h12 : ρ.re = 1 / 2
    · rw [ite_eq_left h12] at hρ'; exact absurd rfl hρ'
    · rw [ite_eq_right h12] at hρ'
      have hMne : M ρ ≠ 0 := by
        intro h0
        have h1 : ‖m ρ‖ ≤ 0 := h0 ▸ hmM ρ
        have h2 : m ρ = 0 := norm_le_zero_iff.mp h1
        exact hρ' (by rw [h2, zero_mul])
      rcases hzeros ρ hMne with h | ⟨k, hk⟩
      · exact absurd h h12
      · exact ⟨k, hk.symm⟩
  have htrans : ∑' k : ℕ, (fun ρ : ℂ => @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ)) (-(k : ℂ))
      = ∑' ρ : ℂ, @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ) := hginj.tsum_eq hsupp2
  have hGtsum : HasSum (fun k : ℕ => (r₁ + r₂) * trivC x y k)
      ((r₁ + r₂) * (y + y ^ 3 / (6 * x) + Real.pi ^ 2 / 6 * (y / x))) :=
    (hasSum_trivC x y).mul_left (r₁ + r₂)
  have hreal : ∀ ω : ℝ, ‖bsInt x (ω : ℂ)‖ ≤ (bsInt x (ω : ℂ)).re := by
    intro ω
    obtain ⟨him, hre⟩ := hKreal x hx1' ω
    have h := Complex.norm_le_abs_re_add_abs_im (bsInt x (ω : ℂ))
    rw [him, abs_zero, add_zero, abs_of_nonneg hre] at h
    exact h
  have hkey : ∀ k : ℕ, (bsInt x (-(k : ℂ))).re ≤ trivC x y k := by
    intro k
    match k with
    | 0 =>
      have h1 := hK0 x hx1'
      rw [← hydef] at h1
      simpa [trivC] using h1
    | 1 =>
      have h1 := hKm1 x hx1' (-1) le_rfl
      rw [← hydef] at h1
      simpa [trivC] using h1
    | (k + 2) =>
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 := hKneg x hx1' (-((k : ℝ) + 2)) (by linarith)
      rw [← hydef] at h1
      have e1 : ((-((k : ℝ) + 2) : ℝ) : ℂ) = -(((k + 2 : ℕ) : ℕ) : ℂ) := by
        push_cast; ring
      have e2 : (-((k : ℝ) + 2) + 1) ^ 2 = ((k : ℝ) + 1) ^ 2 := by ring
      rw [e1, e2] at h1
      exact h1
  have hnk : ∀ k : ℕ, ‖(fun ρ : ℂ => @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ)) (-(k : ℂ))‖
      ≤ (r₁ + r₂) * trivC x y k := by
    intro k
    have hc : (-(k : ℂ)) = ((-(k : ℝ) : ℝ) : ℂ) := by simp
    have h1 : ‖(fun ρ : ℂ => @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ)) (-(k : ℂ))‖
        ≤ ‖m (-(k : ℂ)) * bsInt x (-(k : ℂ))‖ := by
      by_cases h12 : (-(k : ℂ)).re = 1 / 2
      · simp only [ite_eq_left h12, norm_zero]; exact norm_nonneg _
      · simp only [ite_eq_right h12]; exact le_rfl
    have h2 : ‖m (-(k : ℂ)) * bsInt x (-(k : ℂ))‖ ≤ (r₁ + r₂) * (bsInt x (-(k : ℂ))).re := by
      rw [norm_mul]
      have hb := hreal (-(k : ℝ))
      rw [← hc] at hb
      exact mul_le_mul ((hmM _).trans (htriv k)) hb (norm_nonneg _) hN0
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hkey k) hN0))
  have hTriv : ‖∑' ρ : ℂ, @ite ℂ (ρ.re = 1 / 2) (decρ ρ) 0 (m ρ * bsInt x ρ)‖
      ≤ (r₁ + r₂) * (y + y ^ 3 / (6 * x) + Real.pi ^ 2 / 6 * (y / x)) := by
    rw [← htrans]
    exact tsum_of_norm_bounded hGtsum hnk
  -- conclusion
  have hk1 := (hK1 x hx1').2
  rw [← hydef] at hk1
  have hre : (bsInt x 1).re = (∑' i, a i * ((bsKer x (t i) : ℝ) : ℂ)).re
      + (∑' ρ : ℂ, m ρ * bsInt x ρ).re := by
    rw [heq]; simp
  have hfinal := final_ineq_bs2 L n r₁ r₂ s y T hL hn2 hn hr₁ hr₂ hnr hsdef hys hT0 hcrit
  rw [← hxdef] at hfinal
  have h1 := Complex.re_le_norm (∑' i, a i * ((bsKer x (t i) : ℝ) : ℂ))
  have h2 := Complex.re_le_norm (∑' ρ : ℂ, m ρ * bsInt x ρ)
  have h3 : ‖∑' ρ : ℂ, m ρ * bsInt x ρ‖
      ≤ Bc * T + (r₁ + r₂) * (y + y ^ 3 / (6 * x) + Real.pi ^ 2 / 6 * (y / x)) := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hCrit hTriv)
  rw [hBc] at h3
  linarith

open Classical in
/-- **Sharp Stage 2 final inequality** (Bach–Sorenson constants, signature (r₁, r₂)): from the
explicit formula for the Bach–Sorenson kernel, the kernel bounds, the bound for the sum over
the critical zeros and the bound for the bad prime powers, there is an index i with clean i,
sel i and t i ≤ (4 * log D + 2.5 * n + 5) ^ 2. -/
theorem exists_sel_le_bs {ι : Type*} (t ℓ : ι → ℝ) (a : ι → ℂ) (m : ℂ → ℂ) (M : ℂ → ℝ)
    (sel clean : ι → Prop) (D n r₁ r₂ W : ℝ)
    (hD : 3 ≤ D) (hn2 : 2 ≤ n) (hn : n ≤ 2 * Real.log D) (hW : 0 ≤ W)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hnr : n = r₁ + 2 * r₂)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (ha : ∀ i, ‖a i‖ ≤ W * (ℓ i * Real.log (t i)))
    (hasel : ∀ i, clean i → a i ≠ 0 → sel i)
    (hmM : ∀ ρ, ‖m ρ‖ ≤ M ρ)
    (hzeros : ∀ ρ, M ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (htriv : ∀ k : ℕ, M (-(k : ℂ)) ≤ r₂ + (if Even k then r₁ else 0))
    (hcritsum : Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then M ρ / ‖ρ + 1‖ ^ 2 else 0))
    (hcrit : ∑' ρ : ℂ, (if ρ.re = 1 / 2 then M ρ / ‖ρ + 1‖ ^ 2 else 0)
        ≤ 1 + Real.log D / 3 - ((Real.log Real.pi + 1 / 2) / 3 * r₁
            + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * r₂))
    (hEF : ∀ x : ℝ, 1 < x → Summable (fun ρ : ℂ ↦ m ρ * bsInt x ρ) ∧
        ∑' i, a i * ((bsKer x (t i) : ℝ) : ℂ) = bsInt x 1 - ∑' ρ : ℂ, m ρ * bsInt x ρ)
    (hK1 : ∀ x : ℝ, 1 ≤ x → (bsInt x 1).im = 0 ∧ x * (Real.log x - 1) / 4 ≤ (bsInt x 1).re)
    (hKreal : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, (bsInt x (ω : ℂ)).im = 0 ∧ 0 ≤ (bsInt x (ω : ℂ)).re)
    (hK0 : ∀ x : ℝ, 1 ≤ x → (bsInt x 0).re ≤ Real.log x)
    (hKm1 : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω ≤ -1 → (bsInt x (ω : ℂ)).re ≤ Real.log x ^ 3 / (6 * x))
    (hKneg : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω < -1 →
        (bsInt x (ω : ℂ)).re ≤ Real.log x / (x * (ω + 1) ^ 2))
    (hKcrit : ∀ x : ℝ, 1 ≤ x → ∀ ρ : ℂ, ρ.re = 1 / 2 →
        ‖bsInt x ρ‖ ≤ (Real.sqrt x + 1 / x) * (Real.log x + 4 / 3) / ‖ρ + 1‖ ^ 2)
    (hKsup : ∀ x u : ℝ, 1 ≤ u → u ≤ x → Real.log u * bsKer x u ≤ Real.log x / Real.exp 1)
    (hbad : ∀ x : ℝ, 2 ≤ x → W * ∑' i, (if t i ≤ x ∧ ¬ clean i then ℓ i else 0)
        ≤ 2 * Real.log x * Real.log D / Real.log 2 + 2 * n * Real.sqrt x) :
    ∃ i, clean i ∧ sel i ∧ t i ≤ (4 * Real.log D + 2.5 * n + 5) ^ 2 :=
  exists_sel_le_bs_of_dec t ℓ a m M sel clean D n r₁ r₂ W (fun _ _ => inferInstance)
    (fun _ => inferInstance) hD hn2 hn hW hr₁ hr₂ hnr ht hℓ hfin ha hasel hmM hzeros
    (fun k => (htriv k).trans (by split_ifs <;> linarith)) hcritsum hcrit
    hEF hK1 hKreal hK0 hKm1 hKneg hKcrit hKsup hbad

end Chebotarev.S2.FI2S

#print axioms Chebotarev.S2.FI2S.exists_sel_le_bs
#print axioms Chebotarev.S2.FI2S.exists_sel_le_bs_of_dec
