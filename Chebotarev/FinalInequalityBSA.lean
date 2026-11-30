/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs3

/-!
# Final inequality with the Bach–Sorenson constants (abstract form)

From the explicit formula for the Bach–Sorenson kernel bsKer, the kernel bounds, the bound for
the sum over the critical zeros and the bound for the bad prime powers we deduce that there is a
good index i with  t i ≤ (4 * log D + 2.5 * n + 5) ^ 2.

Main results:
* Chebotarev.FI3A.final_ineq_core: the polynomial core of the numerical inequality.
* Chebotarev.FI3A.final_ineq_bs: the numerical inequality in the variables L, n, s, y.
* Chebotarev.FI3A.exists_good_le_bs_of_dec: the theorem for arbitrary Decidable instances.
* Chebotarev.FI3A.exists_good_le_bs: the theorem, stated with open Classical.
-/

open Chebotarev

namespace Chebotarev.FI3A

/-- The quadratic inequality at the heart of the argument (in the variables L = log D and n). -/
theorem quad_core (L n : ℝ) (hL : 1.0985 ≤ L) (hn2 : 2 ≤ n) :
    0 < 0.203 * (4 * L + 2.5 * n + 5) ^ 2
      - 1.2506 * ((4 * L + 2.5 * n + 5) * (1 + L / 3 - 0.4455 * n) + 0.0107)
      - 1.031 * n / 2
      - 0.36788 * (1.4428 * ((3.5456 + 0.125 * (4 * L + 2.5 * n + 5)) * L)
          + 2 * n * (4 * L + 2.5 * n + 5)) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hn2)
  have h2 := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hL)
  have h3 := mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr hn2)
  nlinarith [h1, h2, h3]

/-- The main term. -/
theorem core_T0 (s y : ℝ) (hy : 5.3216 ≤ y) : y * (0.203 * s ^ 2) ≤ s ^ 2 * (y - 1) / 4 := by
  have h := mul_nonneg (sq_nonneg s) (show (0 : ℝ) ≤ (y - 1) / 4 - 0.203 * y by linarith)
  linarith

/-- The critical zeros. -/
theorem core_T1 (L n s y C κ w : ℝ) (hn0 : 0 ≤ n) (hs0 : 14.394 ≤ s) (hsL : 4 * L + 10 ≤ s)
    (hw0 : 0 ≤ w) (hw : w * s ^ 2 = 1) (hy : 5.3216 ≤ y)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 + L / 3 - κ * n) (hκ : 0.4455 ≤ κ) :
    (s + w) * (y + 4 / 3) * C ≤ y * (1.2506 * (s * (1 + L / 3 - 0.4455 * n) + 0.0107)) := by
  have hspos : 0 ≤ s := by linarith
  have hκn : 0.4455 * n ≤ κ * n := mul_le_mul_of_nonneg_right hκ hn0
  have hsC : s * C ≤ s * (1 + L / 3 - 0.4455 * n) :=
    mul_le_mul_of_nonneg_left (by linarith) hspos
  have hss : 14.394 * s ≤ s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hs0 hspos
    linarith
  have hC1 : C ≤ 0.0107 * s ^ 2 := by linarith
  have hwC : w * C ≤ 0.0107 := by
    have h := mul_le_mul_of_nonneg_left hC1 hw0
    have e : w * (0.0107 * s ^ 2) = 0.0107 * (w * s ^ 2) := by ring
    rw [e, hw] at h
    linarith
  have hB : (s + w) * C ≤ s * (1 + L / 3 - 0.4455 * n) + 0.0107 := by linarith
  have hB0 : 0 ≤ (s + w) * C := mul_nonneg (by linarith) hC0
  have h1 : (s + w) * C * (y + 4 / 3) ≤ (s + w) * C * (1.2506 * y) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0
  have h2 : (s + w) * C * (1.2506 * y)
      ≤ (s * (1 + L / 3 - 0.4455 * n) + 0.0107) * (1.2506 * y) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  linarith

/-- The trivial zeros. -/
theorem core_T2 (n s y w P : ℝ) (hn0 : 0 ≤ n)
    (hw0 : 0 ≤ w) (hw : w * s ^ 2 = 1) (hw1 : w ≤ 0.00483)
    (hy0 : 0 ≤ y) (hys : y ≤ 0.3714 * s) (hP : P ≤ 1.645) :
    n / 2 * (y + y ^ 3 * w / 6 + P * (y * w)) ≤ y * (1.031 * n / 2) := by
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
  have h := mul_le_mul_of_nonneg_left hb (mul_nonneg hy0 (show 0 ≤ n / 2 by linarith))
  have e : n / 2 * (y + y ^ 3 * w / 6 + P * (y * w))
      = y * (n / 2) * (1 + y ^ 2 * w / 6 + P * w) := by ring
  rw [e]
  linarith

/-- The prime side. -/
theorem core_T3 (L n s y E l2 : ℝ) (hL0 : 0 ≤ L) (hn0 : 0 ≤ n) (hs0 : 0 ≤ s)
    (hy0 : 0 ≤ y) (hy_hi : y ≤ 3.5456 + 0.125 * s)
    (hE0 : 0 ≤ E) (hE : E ≤ 0.36788) (hl2 : 0.6931 ≤ l2) :
    y * E * (y * L / l2 + 2 * n * s)
      ≤ y * (0.36788 * (1.4428 * ((3.5456 + 0.125 * s) * L) + 2 * n * s)) := by
  have hyL : 0 ≤ y * L := mul_nonneg hy0 hL0
  have h3a : y * L / l2 ≤ 1.4428 * (y * L) := by
    rw [div_le_iff₀ (by linarith)]
    have h := mul_nonneg hyL (sub_nonneg.mpr hl2)
    linarith
  have h3b : y * L ≤ (3.5456 + 0.125 * s) * L := mul_le_mul_of_nonneg_right hy_hi hL0
  have hns : 0 ≤ n * s := mul_nonneg hn0 hs0
  have hsL : 0 ≤ s * L := mul_nonneg hs0 hL0
  have hJ0 : 0 ≤ 1.4428 * ((3.5456 + 0.125 * s) * L) + 2 * n * s := by linarith
  have h3c : y * L / l2 + 2 * n * s ≤ 1.4428 * ((3.5456 + 0.125 * s) * L) + 2 * n * s := by
    linarith
  have h3d : E * (y * L / l2 + 2 * n * s)
      ≤ 0.36788 * (1.4428 * ((3.5456 + 0.125 * s) * L) + 2 * n * s) :=
    (mul_le_mul_of_nonneg_left h3c hE0).trans (mul_le_mul_of_nonneg_right hE hJ0)
  have h := mul_le_mul_of_nonneg_left h3d hy0
  linarith

/-- Polynomial core of the final inequality: all transcendental constants are replaced by
variables with rational bounds (E = 1/e, l2 = log 2, κ = (log (2π) - 1/2)/3, P = π²/6,
y = 2 log s). -/
theorem final_ineq_core (L n s y C E l2 κ P : ℝ)
    (hL : 1.0985 ≤ L) (hn2 : 2 ≤ n) (hs : s = 4 * L + 2.5 * n + 5)
    (hy_lo : 5.3216 ≤ y) (hy_hi : y ≤ 3.5456 + 0.125 * s)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 + L / 3 - κ * n) (hκ : 0.4455 ≤ κ)
    (hE0 : 0 ≤ E) (hE : E ≤ 0.36788) (hl2 : 0.6931 ≤ l2) (hP : P ≤ 1.645) :
    (s + 1 / s ^ 2) * (y + 4 / 3) * C
        + n / 2 * (y + y ^ 3 * (1 / s ^ 2) / 6 + P * (y * (1 / s ^ 2)))
        + y * E * (y * L / l2 + 2 * n * s)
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
  have hT0 := core_T0 s y hy_lo
  have hT1 := core_T1 L n s y C κ w hn0 hs0 hsL hw0 hw hy_lo hC0 hC hκ
  have hT2 := core_T2 n s y w P hn0 hw0 hw hw1 hy0.le hys hP
  have hT3 := core_T3 L n s y E l2 hL0 hn0 hspos.le hy0.le hy_hi hE0 hE hl2
  have hQ := quad_core L n hL hn2
  rw [← hs] at hQ
  have hfin := mul_pos hy0 hQ
  linarith only [hT0, hT1, hT2, hT3, hfin]

/-- The numerical inequality behind the Bach–Sorenson constants
(L = log D, s = √x, y = log x, C = the sum over the critical zeros). -/
theorem final_ineq_bs (L n s y C : ℝ) (hL : Real.log 3 ≤ L) (hn2 : 2 ≤ n)
    (hs : s = 4 * L + 2.5 * n + 5) (hy : y = 2 * Real.log s) (hC0 : 0 ≤ C)
    (hC : C ≤ 1 + L / 3 - (Real.log (2 * Real.pi) - 1 / 2) / 3 * n) :
    (s + 1 / s ^ 2) * (y + 4 / 3) * C
        + n / 2 * (y + y ^ 3 / (6 * s ^ 2) + Real.pi ^ 2 / 6 * (y / s ^ 2))
        + y / Real.exp 1 * (y * L / Real.log 2 + 2 * n * s)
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
  -- κ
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
  have hκ : 0.4455 ≤ (Real.log (2 * Real.pi) - 1 / 2) / 3 := by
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
  have key := final_ineq_core L n s y C (Real.exp 1)⁻¹ (Real.log 2)
    ((Real.log (2 * Real.pi) - 1 / 2) / 3) (Real.pi ^ 2 / 6) hL' hn2 hs hy_lo hy_hi hC0 hC hκ
    hE0 hE (by linarith) hP
  calc (s + 1 / s ^ 2) * (y + 4 / 3) * C
        + n / 2 * (y + y ^ 3 / (6 * s ^ 2) + Real.pi ^ 2 / 6 * (y / s ^ 2))
        + y / Real.exp 1 * (y * L / Real.log 2 + 2 * n * s)
      = (s + 1 / s ^ 2) * (y + 4 / 3) * C
        + n / 2 * (y + y ^ 3 * (1 / s ^ 2) / 6 + Real.pi ^ 2 / 6 * (y * (1 / s ^ 2)))
        + y * (Real.exp 1)⁻¹ * (y * L / Real.log 2 + 2 * n * s) := by ring
    _ < s ^ 2 * (y - 1) / 4 := key

/-- Bounds for the contribution of the trivial zeros ρ = -k: k = 0, k = 1, k ≥ 2. -/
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

/-- **Final inequality with the Bach–Sorenson constants**, with arbitrary families of
decidability instances for the two if-then-else. -/
theorem exists_good_le_bs_of_dec {ι : Type*} (t ℓ : ι → ℝ) (good : ι → Prop) (m : ℂ → ℝ)
    (D n : ℝ)
    (dec1 : ∀ ρ : ℂ, Decidable (ρ.re = 1 / 2))
    (dec2 : ∀ (x : ℝ) (i : ι), Decidable (t i ≤ x ∧ ¬ good i))
    (hD : 3 ≤ D) (hn2 : 2 ≤ n) (_hn : n ≤ 2 * Real.log D)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hm : ∀ ρ, 0 ≤ m ρ)
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (hzeros : ∀ ρ, m ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (htriv : ∀ k : ℕ, m (-(k : ℂ)) ≤ n / 2)
    (hcritsum : Summable (fun ρ : ℂ ↦ @ite ℝ (ρ.re = 1 / 2) (dec1 ρ) (m ρ / ‖ρ + 1‖ ^ 2) 0))
    (hcrit : ∑' ρ : ℂ, (@ite ℝ (ρ.re = 1 / 2) (dec1 ρ) (m ρ / ‖ρ + 1‖ ^ 2) 0)
        ≤ 1 + Real.log D / 3 - (Real.log (2 * Real.pi) - 1 / 2) / 3 * n)
    (hEF : ∀ x : ℝ, 1 < x →
        Summable (fun ρ : ℂ ↦ (m ρ : ℂ) * bsInt x ρ) ∧
        ((∑' i, (ℓ i * Real.log (t i)) * bsKer x (t i) : ℝ) : ℂ) =
          bsInt x 1 + bsInt x 0 - ∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ)
    (hK1 : ∀ x : ℝ, 1 ≤ x → (bsInt x 1).im = 0 ∧ x * (Real.log x - 1) / 4 ≤ (bsInt x 1).re)
    (hKreal : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, (bsInt x (ω : ℂ)).im = 0 ∧ 0 ≤ (bsInt x (ω : ℂ)).re)
    (hK0 : ∀ x : ℝ, 1 ≤ x → (bsInt x 0).re ≤ Real.log x)
    (hKm1 : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω ≤ -1 →
        (bsInt x (ω : ℂ)).re ≤ Real.log x ^ 3 / (6 * x))
    (hKneg : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω < -1 →
        (bsInt x (ω : ℂ)).re ≤ Real.log x / (x * (ω + 1) ^ 2))
    (hKcrit : ∀ x : ℝ, 1 ≤ x → ∀ ρ : ℂ, ρ.re = 1 / 2 →
        ‖bsInt x ρ‖ ≤ (Real.sqrt x + 1 / x) * (Real.log x + 4 / 3) / ‖ρ + 1‖ ^ 2)
    (hKsup : ∀ x u : ℝ, 1 ≤ u → u ≤ x → Real.log u * bsKer x u ≤ Real.log x / Real.exp 1)
    (hbad : ∀ x : ℝ, 2 ≤ x → ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0)
        ≤ Real.log x * Real.log D / Real.log 2 + 2 * n * Real.sqrt x) :
    ∃ i, good i ∧ t i ≤ (4 * Real.log D + 2.5 * n + 5) ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log D := ⟨_, rfl⟩
  rw [← hLdef] at hcrit hcon
  have hL : Real.log 3 ≤ L := by
    rw [hLdef]; exact Real.log_le_log (by norm_num) hD
  have hL' : 1.0985 ≤ L := by have := Real.log_three_gt_d9; linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 4 * L + 2.5 * n + 5 := ⟨_, rfl⟩
  rw [← hsdef] at hcon
  have hs0 : 14.394 ≤ s := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = s ^ 2 := ⟨_, rfl⟩
  rw [← hxdef] at hcon
  have hx2 : 2 ≤ x := by rw [hxdef]; nlinarith
  have hx1 : 1 < x := by linarith
  have hx1' : 1 ≤ x := hx1.le
  have hx0 : 0 < x := by linarith
  have hsqrt : Real.sqrt x = s := by rw [hxdef]; exact Real.sqrt_sq (by linarith)
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = Real.log x := ⟨_, rfl⟩
  have hys : y = 2 * Real.log s := by
    rw [hydef, hxdef, Real.log_pow]; push_cast; ring
  have hy0 : 0 ≤ y := by rw [hydef]; exact Real.log_nonneg hx1'
  have he0 : 0 ≤ y / Real.exp 1 := div_nonneg hy0 (Real.exp_pos 1).le
  -- the prime-power side
  have hFG : ∀ i, ℓ i * Real.log (t i) * bsKer x (t i)
      ≤ y / Real.exp 1 * (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0) := by
    intro i
    by_cases hi : t i ≤ x
    · have hng : ¬ good i := fun hg => absurd (hcon i hg) (not_lt.mpr hi)
      have h := hKsup x (t i) (ht i) hi
      rw [← hydef] at h
      rw [ite_eq_left ⟨hi, hng⟩]
      calc ℓ i * Real.log (t i) * bsKer x (t i)
          = ℓ i * (Real.log (t i) * bsKer x (t i)) := by ring
        _ ≤ ℓ i * (y / Real.exp 1) := mul_le_mul_of_nonneg_left h (hℓ i)
        _ = y / Real.exp 1 * ℓ i := by ring
    · have hk : bsKer x (t i) = 0 := by unfold bsKer; rw [ite_eq_right hi]
      rw [hk, ite_eq_right (fun h => hi h.1)]; simp
  have hFsum : Summable (fun i => ℓ i * Real.log (t i) * bsKer x (t i)) := by
    apply summable_of_ne_finset_zero (s := (hfin x).toFinset)
    intro i hi
    have hi' : ¬ t i ≤ x := by simpa using hi
    have hk : bsKer x (t i) = 0 := by unfold bsKer; rw [ite_eq_right hi']
    rw [hk]; simp
  have hGsum : Summable (fun i => @ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0) := by
    apply summable_of_ne_finset_zero (s := (hfin x).toFinset)
    intro i hi
    have hi' : ¬ t i ≤ x := by simpa using hi
    rw [ite_eq_right (fun h => hi' h.1)]
  have hS : ∑' i, ℓ i * Real.log (t i) * bsKer x (t i)
      ≤ y / Real.exp 1 * ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0) := by
    rw [← hGsum.tsum_mul_left]
    exact hFsum.tsum_le_tsum hFG (hGsum.mul_left _)
  have hG := hbad x hx2
  rw [← hLdef, ← hydef, hsqrt] at hG
  have hyG : y / Real.exp 1 * ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0)
      ≤ y / Real.exp 1 * (y * L / Real.log 2 + 2 * n * s) :=
    mul_le_mul_of_nonneg_left hG he0
  -- the zero side
  obtain ⟨hsum, heq⟩ := hEF x hx1
  have hre := congrArg Complex.re heq
  rw [Complex.ofReal_re, Complex.sub_re, Complex.add_re] at hre
  have hSre : HasSum (fun ρ : ℂ => ((m ρ : ℂ) * bsInt x ρ).re)
      (∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ).re := Complex.hasSum_re hsum.hasSum
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (s + 1 / x) * (y + 4 / 3) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    have : 0 ≤ s := by linarith
    positivity
  obtain ⟨crit, hcritdef⟩ : ∃ crit : ℂ → ℝ,
      crit = fun ρ : ℂ => @ite ℝ (ρ.re = 1 / 2) (dec1 ρ) (m ρ / ‖ρ + 1‖ ^ 2) 0 := ⟨_, rfl⟩
  rw [← hcritdef] at hcritsum hcrit
  have hcr0 : ∀ ρ, 0 ≤ crit ρ := by
    intro ρ
    have hce : crit ρ = @ite ℝ (ρ.re = 1 / 2) (dec1 ρ) (m ρ / ‖ρ + 1‖ ^ 2) 0 := by
      rw [hcritdef]
    rw [hce]
    by_cases hρ : ρ.re = 1 / 2
    · rw [ite_eq_left hρ]; exact div_nonneg (hm ρ) (by positivity)
    · rw [ite_eq_right hρ]
  have hCs0 : 0 ≤ ∑' ρ : ℂ, crit ρ := tsum_nonneg hcr0
  have hinj : Function.Injective (fun k : ℕ => -(k : ℂ)) := by
    intro a b hab
    exact_mod_cast neg_injective hab
  obtain ⟨h, hhdef⟩ : ∃ h : ℂ → ℝ, h = Function.extend (fun k : ℕ => -(k : ℂ))
      (fun k : ℕ => n / 2 * trivC x y k) 0 := ⟨_, rfl⟩
  have hn0 : 0 ≤ n / 2 := by linarith
  have hc0 := trivC_nonneg x y hx0 hy0
  have hh0 : ∀ ρ, 0 ≤ h ρ := by
    intro ρ
    rw [hhdef]
    by_cases hex : ∃ k : ℕ, (fun k : ℕ => -(k : ℂ)) k = ρ
    · obtain ⟨k, rfl⟩ := hex
      rw [hinj.extend_apply]
      exact mul_nonneg hn0 (hc0 k)
    · rw [Function.extend_apply' _ _ _ hex]; simp
  have hhk : ∀ k : ℕ, h (-(k : ℂ)) = n / 2 * trivC x y k := by
    intro k
    rw [hhdef]
    exact hinj.extend_apply _ _ k
  have hhsum : HasSum h (n / 2 * (y + y ^ 3 / (6 * x) + Real.pi ^ 2 / 6 * (y / x))) := by
    rw [hhdef]
    exact (hasSum_extend_zero hinj).mpr ((hasSum_trivC x y).mul_left (n / 2))
  have hgsum : HasSum (fun ρ : ℂ => A * crit ρ + h ρ)
      (A * (∑' ρ : ℂ, crit ρ)
        + n / 2 * (y + y ^ 3 / (6 * x) + Real.pi ^ 2 / 6 * (y / x))) :=
    (hcritsum.hasSum.mul_left A).add hhsum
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
  have hpt : ∀ ρ : ℂ, ((m ρ : ℂ) * bsInt x ρ).re ≤ A * crit ρ + h ρ := by
    intro ρ
    rw [Complex.re_ofReal_mul]
    have hAc : 0 ≤ A * crit ρ := mul_nonneg hA0 (hcr0 ρ)
    by_cases hm0 : m ρ = 0
    · rw [hm0, zero_mul]
      linarith [hh0 ρ]
    rcases hzeros ρ hm0 with hρ | ⟨k, rfl⟩
    · have h1 := hKcrit x hx1' ρ hρ
      rw [hsqrt, ← hydef, ← hAdef] at h1
      have h2 : (bsInt x ρ).re ≤ A / ‖ρ + 1‖ ^ 2 := (Complex.re_le_norm _).trans h1
      have hce : crit ρ = m ρ / ‖ρ + 1‖ ^ 2 := by rw [hcritdef]; exact ite_eq_left hρ
      calc m ρ * (bsInt x ρ).re ≤ m ρ * (A / ‖ρ + 1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (hm ρ)
        _ = A * crit ρ := by rw [hce]; ring
        _ ≤ A * crit ρ + h ρ := by linarith [hh0 ρ]
    · have hreal := (hKreal x hx1' (-(k : ℝ))).2
      have hc : ((-(k : ℝ) : ℝ) : ℂ) = -(k : ℂ) := by push_cast; rfl
      rw [hc] at hreal
      calc m (-(k : ℂ)) * (bsInt x (-(k : ℂ))).re
          ≤ n / 2 * (bsInt x (-(k : ℂ))).re := mul_le_mul_of_nonneg_right (htriv k) hreal
        _ ≤ n / 2 * trivC x y k := mul_le_mul_of_nonneg_left (hkey k) hn0
        _ ≤ A * crit (-(k : ℂ)) + h (-(k : ℂ)) := by rw [hhk k]; linarith
  have hZ : (∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ).re
      ≤ A * (∑' ρ : ℂ, crit ρ)
        + n / 2 * (y + y ^ 3 / (6 * x) + Real.pi ^ 2 / 6 * (y / x)) :=
    hasSum_le hpt hSre hgsum
  have hk1 := (hK1 x hx1').2
  rw [← hydef] at hk1
  have hk0 : 0 ≤ (bsInt x 0).re := by simpa using (hKreal x hx1' 0).2
  have hfinal := final_ineq_bs L n s y (∑' ρ : ℂ, crit ρ) hL hn2 hsdef hys hCs0 hcrit
  rw [← hxdef, ← hAdef] at hfinal
  linarith

open Classical in
/-- **Final inequality with the Bach–Sorenson constants**: from the explicit formula for the
kernel bsKer, the kernel bounds, the bound for the sum over the critical zeros and the bound
for the bad prime powers, there is a good index i with
t i ≤ (4 * log D + 2.5 * n + 5) ^ 2. -/
theorem exists_good_le_bs {ι : Type*} (t ℓ : ι → ℝ) (good : ι → Prop) (m : ℂ → ℝ) (D n : ℝ)
    (hD : 3 ≤ D) (hn2 : 2 ≤ n) (hn : n ≤ 2 * Real.log D)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hm : ∀ ρ, 0 ≤ m ρ)
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (hzeros : ∀ ρ, m ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (htriv : ∀ k : ℕ, m (-(k : ℂ)) ≤ n / 2)
    (hcritsum : Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then m ρ / ‖ρ + 1‖ ^ 2 else 0))
    (hcrit : ∑' ρ : ℂ, (if ρ.re = 1 / 2 then m ρ / ‖ρ + 1‖ ^ 2 else 0)
        ≤ 1 + Real.log D / 3 - (Real.log (2 * Real.pi) - 1 / 2) / 3 * n)
    (hEF : ∀ x : ℝ, 1 < x →
        Summable (fun ρ : ℂ ↦ (m ρ : ℂ) * bsInt x ρ) ∧
        ((∑' i, (ℓ i * Real.log (t i)) * bsKer x (t i) : ℝ) : ℂ) =
          bsInt x 1 + bsInt x 0 - ∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ)
    (hK1 : ∀ x : ℝ, 1 ≤ x → (bsInt x 1).im = 0 ∧ x * (Real.log x - 1) / 4 ≤ (bsInt x 1).re)
    (hKreal : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, (bsInt x (ω : ℂ)).im = 0 ∧ 0 ≤ (bsInt x (ω : ℂ)).re)
    (hK0 : ∀ x : ℝ, 1 ≤ x → (bsInt x 0).re ≤ Real.log x)
    (hKm1 : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω ≤ -1 → (bsInt x (ω : ℂ)).re ≤ Real.log x ^ 3 / (6 * x))
    (hKneg : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω < -1 →
        (bsInt x (ω : ℂ)).re ≤ Real.log x / (x * (ω + 1) ^ 2))
    (hKcrit : ∀ x : ℝ, 1 ≤ x → ∀ ρ : ℂ, ρ.re = 1 / 2 →
        ‖bsInt x ρ‖ ≤ (Real.sqrt x + 1 / x) * (Real.log x + 4 / 3) / ‖ρ + 1‖ ^ 2)
    (hKsup : ∀ x u : ℝ, 1 ≤ u → u ≤ x → Real.log u * bsKer x u ≤ Real.log x / Real.exp 1)
    (hbad : ∀ x : ℝ, 2 ≤ x → ∑' i, (if t i ≤ x ∧ ¬ good i then ℓ i else 0)
        ≤ Real.log x * Real.log D / Real.log 2 + 2 * n * Real.sqrt x) :
    ∃ i, good i ∧ t i ≤ (4 * Real.log D + 2.5 * n + 5) ^ 2 :=
  exists_good_le_bs_of_dec t ℓ good m D n (fun _ => inferInstance) (fun _ _ => inferInstance)
    hD hn2 hn ht hℓ hm hfin hzeros htriv hcritsum hcrit hEF hK1 hKreal hK0 hKm1 hKneg hKcrit
    hKsup hbad

end Chebotarev.FI3A

#print axioms Chebotarev.FI3A.exists_good_le_bs
#print axioms Chebotarev.FI3A.exists_good_le_bs_of_dec
