/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# Final inequality: from the explicit formula to a small good prime

Abstract real-analysis step.  From the explicit formula, the kernel bounds,
the bound on the zero sum and the bound on the "bad" prime powers, we deduce that there is a
good index `i` with `t i ≤ 100000 * (log D)^2`.

Main results:
* `Chebotarev.FI.exists_good_le_of_dec`: version for an arbitrary family of `Decidable` instances
  in the `if … then … else` of the bad-prime hypothesis.
* `Chebotarev.FI.exists_good_le`: the same, stated with `open Classical`.
-/

open Chebotarev

namespace Chebotarev.FI

/-- The purely numerical inequality at the heart of the argument
(`s = √x`, `y = log x`, `L = log D`, `l2 = log 2`). -/
theorem final_ineq (L s y l2 n : ℝ) (hL : 1.0974 ≤ L) (hs : 316 * L ≤ s)
    (hy_lo : 11.55 ≤ y) (hy_hi : y ≤ s / 20) (hl2 : 0.6931 ≤ l2) (_hn0 : 0 ≤ n)
    (hn : n ≤ 2 * L) :
    y * (y * L / l2 + 4 * n * s) + 9 * (s * y + 3 * s + 8) * (13 / 4 + 2 / 3 * L)
      < s ^ 2 * y / 4 - s ^ 2 := by
  have hs0 : 346 < s := by linarith
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < L := by linarith
  have hyL : 0 ≤ y * L := by positivity
  have h1 : y * L / l2 ≤ 1.4428 * (y * L) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : y * (y * L / l2) ≤ 0.07214 * (s * y * L) := by
    have h2a : y * (y * L / l2) ≤ y * (1.4428 * (y * L)) :=
      mul_le_mul_of_nonneg_left h1 hy0.le
    have h2b : y * (y * L) ≤ (s / 20) * (y * L) := mul_le_mul_of_nonneg_right hy_hi hyL
    linarith
  have h3 : y * (4 * n * s) ≤ 8 * (s * y * L) := by
    have h3a : n * (s * y) ≤ (2 * L) * (s * y) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    linarith
  have h4 : 13 / 4 + 2 / 3 * L ≤ 3.629 * L := by linarith
  have hA : 0 ≤ 9 * (s * y + 3 * s + 8) := by positivity
  have h5 : 9 * (s * y + 3 * s + 8) * (13 / 4 + 2 / 3 * L)
      ≤ 9 * (s * y + 3 * s + 8) * (3.629 * L) := mul_le_mul_of_nonneg_left h4 hA
  have hbr : 0 ≤ 40.73314 * (s * y) + 97.983 * s + 261.288 := by positivity
  have h6 : L * (40.73314 * (s * y) + 97.983 * s + 261.288)
      ≤ (s / 316) * (40.73314 * (s * y) + 97.983 * s + 261.288) :=
    mul_le_mul_of_nonneg_right (by linarith) hbr
  have h7 : (s / 316) * (40.73314 * (s * y) + 97.983 * s + 261.288)
      < s ^ 2 * y / 4 - s ^ 2 := by
    have h7a : 11.55 * s ≤ s * y := by nlinarith
    have h7b : 40.73314 * (s * y) + 97.983 * s + 261.288 < 79 * (s * y) - 316 * s := by
      linarith
    have hs' : 0 < s / 316 := by positivity
    calc (s / 316) * (40.73314 * (s * y) + 97.983 * s + 261.288)
        < (s / 316) * (79 * (s * y) - 316 * s) := mul_lt_mul_of_pos_left h7b hs'
      _ = s ^ 2 * y / 4 - s ^ 2 := by ring
  have e : 0.07214 * (s * y * L) + 8 * (s * y * L) + 9 * (s * y + 3 * s + 8) * (3.629 * L)
      = L * (40.73314 * (s * y) + 97.983 * s + 261.288) := by ring
  have e2 : y * (y * L / l2 + 4 * n * s) = y * (y * L / l2) + y * (4 * n * s) := by ring
  linarith

/-- `log 3 ≥ 1.0974`, from `2^19 < 3^12`. -/
theorem log_three_ge : (1.0974 : ℝ) ≤ Real.log 3 := by
  have h1 : Real.log ((2 : ℝ) ^ 19) ≤ Real.log ((3 : ℝ) ^ 12) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  have := Real.log_two_gt_d9
  push_cast at h1
  linarith

/-- **Final inequality**, with an arbitrary family of decidability instances for the
`if … then … else` in the bad-prime bound `hbad`. -/
theorem exists_good_le_of_dec
    {ι : Type*} (t ℓ : ι → ℝ) (good : ι → Prop) (m : ℂ → ℝ) (D n : ℝ)
    (dec : ∀ (x : ℝ) (i : ι), Decidable (t i ≤ x ∧ ¬ good i))
    (hD : 3 ≤ D) (hn0 : 0 ≤ n) (hn : n ≤ 2 * Real.log D)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hm : ∀ ρ, 0 ≤ m ρ)
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (hzeros : ∀ ρ, m ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (hT : Summable (fun ρ : ℂ ↦ m ρ / ‖(2 : ℂ) - ρ‖ ^ 2))
    (hTle : ∑' ρ : ℂ, m ρ / ‖(2 : ℂ) - ρ‖ ^ 2 ≤ 13 / 4 + 2 / 3 * Real.log D)
    (hEF : ∀ x : ℝ, 1 < x →
      Summable (fun ρ : ℂ ↦ (m ρ : ℂ) * kerInt x ρ) ∧
      ((∑' i, (ℓ i * Real.log (t i)) * ker x (t i) : ℝ) : ℂ) =
        kerInt x 1 + kerInt x 0 - ∑' ρ : ℂ, (m ρ : ℂ) * kerInt x ρ)
    (hK1 : ∀ x : ℝ, 1 ≤ x → (kerInt x 1).im = 0 ∧ x * Real.log x / 4 - x ≤ (kerInt x 1).re)
    (hK0 : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, (kerInt x ω).im = 0 ∧ 0 ≤ (kerInt x ω).re)
    (hKnp : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω ≤ 0 → (kerInt x ω).re ≤ (Real.log x) ^ 2 / 2)
    (hKneg : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω < 0 → (kerInt x ω).re ≤ 1 / ω ^ 2)
    (hKc : ∀ x : ℝ, 1 ≤ x → ∀ ρ : ℂ, ρ.re = 1 / 2 →
      ‖kerInt x ρ‖ ≤ (Real.sqrt x * Real.log x + 3 * Real.sqrt x + 8) / ‖ρ‖ ^ 2)
    (hbad : ∀ x : ℝ, 2 ≤ x →
      ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec x i) (ℓ i) 0)
        ≤ Real.log x * Real.log D / Real.log 2 + 4 * n * Real.sqrt x) :
    ∃ i, good i ∧ t i ≤ 100000 * (Real.log D) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hl2lo : (0.6931 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2hi : Real.log 2 ≤ 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hl3 := log_three_ge
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log D := ⟨_, rfl⟩
  rw [← hLdef] at hn hTle hcon
  have hL : 1.0974 ≤ L := by
    rw [hLdef]; exact hl3.trans (Real.log_le_log (by norm_num) hD)
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 100000 * L ^ 2 := ⟨_, rfl⟩
  rw [← hxdef] at hcon
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt x := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = Real.log x := ⟨_, rfl⟩
  have hs : 316 * L ≤ s := by
    rw [hsdef]
    apply Real.le_sqrt_of_sq_le
    rw [hxdef]; nlinarith [sq_nonneg L]
  have hs346 : 346 ≤ s := by linarith
  have hsq : s ^ 2 = x := by rw [hsdef]; exact Real.sq_sqrt hx0
  have hx1 : 1 < x := by nlinarith
  have hx1' : 1 ≤ x := hx1.le
  have hys : y = 2 * Real.log s := by rw [hydef, hsdef, Real.log_sqrt hx0]; ring
  have hy_lo : 11.55 ≤ y := by
    have h324 : Real.log 324 ≤ Real.log s := Real.log_le_log (by norm_num) (by linarith)
    have e : Real.log 324 = 2 * Real.log 2 + 4 * Real.log 3 := by
      rw [show (324 : ℝ) = 2 ^ 2 * 3 ^ 4 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith
  have hy_hi : y ≤ s / 20 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s / 64 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have e : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      push_cast; ring
    linarith
  have hy0 : 0 ≤ y := by linarith
  have hA8 : 8 ≤ s * y + 3 * s + 8 := by
    have : 0 ≤ s * y := by positivity
    linarith
  -- the prime-power side
  have hFG : ∀ i, ℓ i * Real.log (t i) * ker x (t i)
      ≤ y * (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec x i) (ℓ i) 0) := by
    intro i
    by_cases hi : t i ≤ x
    · have hng : ¬ good i := fun hg => absurd (hcon i hg) (not_lt.mpr hi)
      have hti := ht i
      have hq0 : 0 ≤ 1 - t i / x := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hi
      have hq1 : 1 - t i / x ≤ 1 := by
        have : 0 ≤ t i / x := by positivity
        linarith
      have hk0 : 0 ≤ ker x (t i) := by
        unfold ker; rw [ite_eq_left hi]; positivity
      have hk1 : ker x (t i) ≤ 1 := by
        unfold ker; rw [ite_eq_left hi]; exact pow_le_one₀ hq0 hq1
      have hlog0 : 0 ≤ Real.log (t i) := Real.log_nonneg hti
      have hlog1 : Real.log (t i) ≤ y := by
        rw [hydef]; exact Real.log_le_log (by linarith) hi
      rw [ite_eq_left ⟨hi, hng⟩]
      have h1 : ℓ i * Real.log (t i) ≤ ℓ i * y := mul_le_mul_of_nonneg_left hlog1 (hℓ i)
      have h2 : ℓ i * Real.log (t i) * ker x (t i) ≤ ℓ i * Real.log (t i) * 1 :=
        mul_le_mul_of_nonneg_left hk1 (mul_nonneg (hℓ i) hlog0)
      linarith
    · have hk : ker x (t i) = 0 := by unfold ker; rw [ite_eq_right hi]
      rw [hk, ite_eq_right (fun h => hi h.1)]; simp
  have hFsum : Summable (fun i => ℓ i * Real.log (t i) * ker x (t i)) := by
    apply summable_of_ne_finset_zero (s := (hfin x).toFinset)
    intro i hi
    have hi' : ¬ t i ≤ x := by simpa using hi
    have hk : ker x (t i) = 0 := by unfold ker; rw [ite_eq_right hi']
    rw [hk]; simp
  have hGsum : Summable (fun i => @ite ℝ (t i ≤ x ∧ ¬ good i) (dec x i) (ℓ i) 0) := by
    apply summable_of_ne_finset_zero (s := (hfin x).toFinset)
    intro i hi
    have hi' : ¬ t i ≤ x := by simpa using hi
    rw [ite_eq_right (fun h => hi' h.1)]
  have hS : ∑' i, ℓ i * Real.log (t i) * ker x (t i)
      ≤ y * ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec x i) (ℓ i) 0) := by
    rw [← hGsum.tsum_mul_left]
    exact hFsum.tsum_le_tsum hFG (hGsum.mul_left y)
  have hx2 : 2 ≤ x := by nlinarith
  have hG := hbad x hx2
  rw [← hLdef, ← hydef, ← hsdef] at hG
  -- the zero side
  obtain ⟨hsum, heq⟩ := hEF x hx1
  have hre := congrArg Complex.re heq
  rw [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.re_tsum hsum] at hre
  have hpt : ∀ ρ : ℂ, ((m ρ : ℂ) * kerInt x ρ).re
      ≤ (9 * (s * y + 3 * s + 8)) * (m ρ / ‖(2 : ℂ) - ρ‖ ^ 2) := by
    intro ρ
    rw [Complex.re_ofReal_mul]
    by_cases hm0 : m ρ = 0
    · simp [hm0]
    have key : (kerInt x ρ).re ≤ (9 * (s * y + 3 * s + 8)) / ‖(2 : ℂ) - ρ‖ ^ 2 := by
      rcases hzeros ρ hm0 with hρ | ⟨k, rfl⟩
      · have h1 := hKc x hx1' ρ hρ
        rw [← hsdef, ← hydef] at h1
        have hn1 : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hρ]; ring
        have hn2 : ‖(2 : ℂ) - ρ‖ ^ 2 = 9 / 4 + ρ.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, hρ]
          norm_num
          ring
        have h2 : (kerInt x ρ).re ≤ (s * y + 3 * s + 8) / ‖ρ‖ ^ 2 :=
          (Complex.re_le_norm _).trans h1
        rw [hn1] at h2
        rw [hn2]
        refine h2.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ s * y + 3 * s + 8 by linarith) (sq_nonneg ρ.im)]
      · have hc : (-(k : ℂ)) = ((-(k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        have hn2 : ‖(2 : ℂ) - (-(k : ℂ))‖ ^ 2 = ((k : ℝ) + 2) ^ 2 := by
          have : (2 : ℂ) - (-(k : ℂ)) = (((k : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [hn2, hc]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have h1 := hKnp x hx1' (-((0 : ℕ) : ℝ)) (by simp)
          rw [← hydef] at h1
          refine h1.trans ?_
          have hyy : y * y ≤ (s / 20) * y := mul_le_mul_of_nonneg_right hy_hi hy0
          have hsy : 0 ≤ s * y := by positivity
          norm_num
          nlinarith
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          have h1 := hKneg x hx1' (-(k : ℝ)) (by linarith)
          refine h1.trans ?_
          rw [neg_sq, div_le_div_iff₀ (by positivity) (by positivity)]
          have h9 : ((k : ℝ) + 2) ^ 2 ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
          have h9' : 9 * (k : ℝ) ^ 2 ≤ (9 * (s * y + 3 * s + 8)) * (k : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
    have hmul := mul_le_mul_of_nonneg_left key (hm ρ)
    calc m ρ * (kerInt x ρ).re ≤ m ρ * ((9 * (s * y + 3 * s + 8)) / ‖(2 : ℂ) - ρ‖ ^ 2) := hmul
      _ = (9 * (s * y + 3 * s + 8)) * (m ρ / ‖(2 : ℂ) - ρ‖ ^ 2) := by ring
  have hresum : Summable (fun ρ : ℂ => ((m ρ : ℂ) * kerInt x ρ).re) :=
    (Complex.hasSum_re hsum.hasSum).summable
  have hZ : ∑' ρ : ℂ, ((m ρ : ℂ) * kerInt x ρ).re
      ≤ (9 * (s * y + 3 * s + 8)) * (13 / 4 + 2 / 3 * L) := by
    calc ∑' ρ : ℂ, ((m ρ : ℂ) * kerInt x ρ).re
        ≤ ∑' ρ : ℂ, (9 * (s * y + 3 * s + 8)) * (m ρ / ‖(2 : ℂ) - ρ‖ ^ 2) :=
          hresum.tsum_le_tsum hpt (hT.mul_left _)
      _ = (9 * (s * y + 3 * s + 8)) * ∑' ρ : ℂ, m ρ / ‖(2 : ℂ) - ρ‖ ^ 2 := hT.tsum_mul_left _
      _ ≤ (9 * (s * y + 3 * s + 8)) * (13 / 4 + 2 / 3 * L) :=
          mul_le_mul_of_nonneg_left hTle (by linarith)
  have hk1 := (hK1 x hx1').2
  rw [← hydef] at hk1
  have hk0 : 0 ≤ (kerInt x 0).re := by simpa using (hK0 x hx1' 0).2
  have hfinal := final_ineq L s y (Real.log 2) n hL hs hy_lo hy_hi hl2lo hn0 hn
  rw [hsq] at hfinal
  have hyG : y * ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec x i) (ℓ i) 0)
      ≤ y * (y * L / Real.log 2 + 4 * n * s) := mul_le_mul_of_nonneg_left hG hy0
  linarith

open Classical in
/-- **Final inequality**: from the explicit formula, the kernel bounds, the
bound for the sum over zeros and the bound for the bad prime powers, there is a good index `i`
with `t i ≤ 100000 * (log D)^2`. -/
theorem exists_good_le
    {ι : Type*} (t ℓ : ι → ℝ) (good : ι → Prop) (m : ℂ → ℝ) (D n : ℝ)
    (hD : 3 ≤ D) (hn0 : 0 ≤ n) (hn : n ≤ 2 * Real.log D)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hm : ∀ ρ, 0 ≤ m ρ)
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (hzeros : ∀ ρ, m ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (hT : Summable (fun ρ : ℂ ↦ m ρ / ‖(2 : ℂ) - ρ‖ ^ 2))
    (hTle : ∑' ρ : ℂ, m ρ / ‖(2 : ℂ) - ρ‖ ^ 2 ≤ 13 / 4 + 2 / 3 * Real.log D)
    (hEF : ∀ x : ℝ, 1 < x →
      Summable (fun ρ : ℂ ↦ (m ρ : ℂ) * kerInt x ρ) ∧
      ((∑' i, (ℓ i * Real.log (t i)) * ker x (t i) : ℝ) : ℂ) =
        kerInt x 1 + kerInt x 0 - ∑' ρ : ℂ, (m ρ : ℂ) * kerInt x ρ)
    (hK1 : ∀ x : ℝ, 1 ≤ x → (kerInt x 1).im = 0 ∧ x * Real.log x / 4 - x ≤ (kerInt x 1).re)
    (hK0 : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, (kerInt x ω).im = 0 ∧ 0 ≤ (kerInt x ω).re)
    (hKnp : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω ≤ 0 → (kerInt x ω).re ≤ (Real.log x) ^ 2 / 2)
    (hKneg : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω < 0 → (kerInt x ω).re ≤ 1 / ω ^ 2)
    (hKc : ∀ x : ℝ, 1 ≤ x → ∀ ρ : ℂ, ρ.re = 1 / 2 →
      ‖kerInt x ρ‖ ≤ (Real.sqrt x * Real.log x + 3 * Real.sqrt x + 8) / ‖ρ‖ ^ 2)
    (hbad : ∀ x : ℝ, 2 ≤ x →
      ∑' i, (if t i ≤ x ∧ ¬ good i then ℓ i else 0)
        ≤ Real.log x * Real.log D / Real.log 2 + 4 * n * Real.sqrt x) :
    ∃ i, good i ∧ t i ≤ 100000 * (Real.log D) ^ 2 :=
  exists_good_le_of_dec t ℓ good m D n (fun _ _ => inferInstance) hD hn0 hn ht hℓ hm hfin hzeros
    hT hTle hEF hK1 hK0 hKnp hKneg hKc hbad

end Chebotarev.FI

#print axioms Chebotarev.FI.exists_good_le
#print axioms Chebotarev.FI.exists_good_le_of_dec
