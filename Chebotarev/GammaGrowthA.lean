/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Growth of 1/Γ (via the Gauss/Euler limit formula)

‖(Γ s)⁻¹‖ ≤ C * exp (c * ‖s‖ ^ (3/2)) for all complex s, proved from
Complex.GammaSeq_tendsto_Gamma by bounding ‖(GammaSeq s n)⁻¹‖ uniformly in n.
-/

open Finset Filter Topology

namespace Chebotarev.GGA

/-- The real harmonic sum, sum over j < n of 1/(j+1). -/
noncomputable def hsum (n : ℕ) : ℝ := ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1)

lemma hsum_eq (n : ℕ) : hsum n = ((harmonic n : ℚ) : ℝ) := by
  simp [hsum, harmonic]

lemma hsum_nonneg (n : ℕ) : 0 ≤ hsum n :=
  Finset.sum_nonneg (fun j _ => by positivity)

lemma hsum_le (n : ℕ) : hsum n ≤ 1 + Real.log n := by
  rw [hsum_eq]; exact harmonic_le_one_add_log n

lemma log_le_hsum (n : ℕ) : Real.log n ≤ hsum n := by
  rw [hsum_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_trans (Real.log_le_log (by positivity) ?_) (log_add_one_le_harmonic n)
    push_cast; linarith

lemma tail_sq (J n : ℕ) (hJ : 1 ≤ J) (hn : J ≤ n) :
    ∑ j ∈ Ico J n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 1 / (J : ℝ) - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hJ hn)
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

lemma term_le_A (s : ℂ) (x : ℝ) (hx : 0 < x) :
    ‖s + (x : ℂ)‖ / x ≤ Real.exp (‖s‖ / x) := by
  have h1 : ‖s + (x : ℂ)‖ ≤ ‖s‖ + x := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  calc ‖s + (x : ℂ)‖ / x ≤ (‖s‖ + x) / x := by gcongr
    _ = ‖s‖ / x + 1 := by field_simp
    _ ≤ Real.exp (‖s‖ / x) := Real.add_one_le_exp _

lemma term_le_B (s : ℂ) (x : ℝ) (hx : 0 < x) :
    ‖s + (x : ℂ)‖ / x ≤ Real.exp (s.re / x + ‖s‖ ^ 2 / (2 * x ^ 2)) := by
  have hsq : (‖s + (x : ℂ)‖ / x) ^ 2 ≤ (Real.exp (s.re / x + ‖s‖ ^ 2 / (2 * x ^ 2))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : ‖s + (x : ℂ)‖ ^ 2 = x ^ 2 + 2 * s.re * x + ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    rw [div_pow, h1]
    have h2 : (x ^ 2 + 2 * s.re * x + ‖s‖ ^ 2) / x ^ 2 = (2 * s.re / x + ‖s‖ ^ 2 / x ^ 2) + 1 := by
      field_simp; ring
    rw [h2]
    refine (Real.add_one_le_exp _).trans (le_of_eq ?_)
    congr 1; push_cast; field_simp
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).mp hsq

lemma prod_bound (s : ℂ) (J n : ℕ) (hJ1 : 1 ≤ J) (hJR : ‖s‖ ≤ J) (hJn : J ≤ n) :
    (∏ j ∈ range n, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1)) *
        Real.exp (-(s.re * Real.log n))
      ≤ Real.exp (‖s‖ * (2 * hsum J + 3 / 2)) := by
  rw [← Finset.prod_range_mul_prod_Ico _ hJn]
  have hA : ∏ j ∈ range J, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1)
      ≤ Real.exp (‖s‖ * hsum J) := by
    rw [hsum, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
    have := term_le_A s ((j : ℝ) + 1) (by positivity)
    rwa [mul_one_div]
  have hB : ∏ j ∈ Ico J n, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1)
      ≤ Real.exp (s.re * (hsum n - hsum J) + ‖s‖ ^ 2 / 2 * (1 / (J : ℝ) - 1 / (n : ℝ))) := by
    have hsub : hsum n - hsum J = ∑ j ∈ Ico J n, (1 : ℝ) / ((j : ℝ) + 1) := by
      rw [hsum, hsum, Finset.sum_Ico_eq_sub _ hJn]
    calc ∏ j ∈ Ico J n, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1)
        ≤ ∏ j ∈ Ico J n, Real.exp (s.re / ((j : ℝ) + 1) + ‖s‖ ^ 2 / (2 * ((j : ℝ) + 1) ^ 2)) :=
          Finset.prod_le_prod₀ (fun j _ => by positivity)
            (fun j _ => term_le_B s _ (by positivity))
      _ = Real.exp (s.re * (hsum n - hsum J)
            + ‖s‖ ^ 2 / 2 * ∑ j ∈ Ico J n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
          rw [← Real.exp_sum, hsub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl (fun j _ => ?_); field_simp
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have := tail_sq J n hJ1 hJn
          gcongr
  have hR0 : 0 ≤ ‖s‖ := norm_nonneg s
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hσ1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have hσ2 : -‖s‖ ≤ s.re := (abs_le.mp (Complex.abs_re_le_norm s)).1
  have ha : 0 ≤ hsum J := hsum_nonneg J
  have ht0 : 0 ≤ hsum n - Real.log n := sub_nonneg.2 (log_le_hsum n)
  have ht1 : hsum n - Real.log n ≤ 1 := by linarith [hsum_le n]
  have h1 : s.re * (hsum n - Real.log n) ≤ ‖s‖ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hσ1) ht0, mul_nonneg hR0 (sub_nonneg.2 ht1)]
  have h2 : -(s.re * hsum J) ≤ ‖s‖ * hsum J := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ ‖s‖ + s.re) ha]
  have h3 : ‖s‖ ^ 2 / 2 * (1 / (J : ℝ) - 1 / (n : ℝ)) ≤ ‖s‖ / 2 := by
    have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hd : ‖s‖ / (J : ℝ) ≤ 1 := (div_le_one hJ0).2 hJR
    calc ‖s‖ ^ 2 / 2 * (1 / (J : ℝ) - 1 / (n : ℝ)) ≤ ‖s‖ ^ 2 / 2 * (1 / (J : ℝ)) := by
          gcongr; linarith
      _ = ‖s‖ / 2 * (‖s‖ / (J : ℝ)) := by ring
      _ ≤ ‖s‖ / 2 * 1 := by gcongr
      _ = ‖s‖ / 2 := mul_one _
  calc (∏ j ∈ range J, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1)) *
        (∏ j ∈ Ico J n, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1)) *
        Real.exp (-(s.re * Real.log n))
      ≤ Real.exp (‖s‖ * hsum J) *
        Real.exp (s.re * (hsum n - hsum J) + ‖s‖ ^ 2 / 2 * (1 / (J : ℝ) - 1 / (n : ℝ))) *
        Real.exp (-(s.re * Real.log n)) := by
        have hP1 : 0 ≤ ∏ j ∈ range J, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1) :=
          Finset.prod_nonneg (fun j _ => by positivity)
        have hP2 : 0 ≤ ∏ j ∈ Ico J n, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1) :=
          Finset.prod_nonneg (fun j _ => by positivity)
        gcongr
    _ = Real.exp (‖s‖ * hsum J +
          (s.re * (hsum n - hsum J) + ‖s‖ ^ 2 / 2 * (1 / (J : ℝ) - 1 / (n : ℝ))) +
          -(s.re * Real.log n)) := by
        simp only [Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith

lemma norm_inv_GammaSeq (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ‖(Complex.GammaSeq s n)⁻¹‖ = ‖s‖ *
      ((∏ j ∈ range n, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ / ((j : ℝ) + 1)) *
        Real.exp (-(s.re * Real.log n))) := by
  have hprod : ‖∏ j ∈ range (n + 1), (s + (j : ℂ))‖
      = ‖s‖ * ∏ j ∈ range n, ‖s + (((j : ℝ) + 1 : ℝ) : ℂ)‖ := by
    rw [Finset.prod_range_succ', norm_mul, norm_prod, mul_comm]
    simp
  have hfact : ((n.factorial : ℕ) : ℝ) = ∏ j ∈ range n, ((j : ℝ) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have hpow : ‖(n : ℂ) ^ s‖ = Real.exp (s.re * Real.log n) := by
    rw [Complex.norm_natCast_cpow_of_pos hn, Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]
  have hne : (∏ j ∈ range n, ((j : ℝ) + 1)) ≠ 0 :=
    (Finset.prod_pos (fun j _ => by positivity)).ne'
  rw [Complex.GammaSeq, norm_inv, norm_div, norm_mul, hprod, hpow, Complex.norm_natCast, hfact,
    Finset.prod_div_distrib, Real.exp_neg]
  have he : Real.exp (s.re * Real.log n) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Explicit bound: ‖(Γ s)⁻¹‖ ≤ R * exp (R * (2 log (R + 1) + 7/2)), R = ‖s‖. -/
lemma inv_Gamma_le (s : ℂ) :
    ‖(Complex.Gamma s)⁻¹‖ ≤
      ‖s‖ * Real.exp (‖s‖ * (2 * (1 + Real.log (‖s‖ + 1)) + 3 / 2)) := by
  by_cases hs : Complex.Gamma s = 0
  · rw [hs]; simp; positivity
  have hlim : Tendsto (fun n => ‖(Complex.GammaSeq s n)⁻¹‖) atTop (𝓝 ‖(Complex.Gamma s)⁻¹‖) :=
    ((Complex.GammaSeq_tendsto_Gamma s).inv₀ hs).norm
  refine le_of_tendsto hlim ?_
  have hR0 : 0 ≤ ‖s‖ := norm_nonneg s
  have hJ1 : 1 ≤ ⌊‖s‖⌋₊ + 1 := Nat.le_add_left _ _
  have hJR : ‖s‖ ≤ ((⌊‖s‖⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  have hJle : ((⌊‖s‖⌋₊ + 1 : ℕ) : ℝ) ≤ ‖s‖ + 1 := by
    push_cast; linarith [Nat.floor_le hR0]
  have hh : hsum (⌊‖s‖⌋₊ + 1) ≤ 1 + Real.log (‖s‖ + 1) := by
    refine (hsum_le _).trans ?_
    have : Real.log ((⌊‖s‖⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (‖s‖ + 1) :=
      Real.log_le_log (by positivity) hJle
    linarith
  filter_upwards [eventually_ge_atTop (⌊‖s‖⌋₊ + 1)] with n hn
  rw [norm_inv_GammaSeq s n (hJ1.trans hn)]
  refine mul_le_mul_of_nonneg_left ?_ hR0
  refine (prod_bound s _ n hJ1 hJR hn).trans ?_
  apply Real.exp_le_exp.mpr
  gcongr

/-- **Growth of 1/Γ**: the entire function 1/Γ has order at most 3/2 (in fact order 1). -/
theorem inv_Gamma_growth :
    ∃ C c : ℝ, ∀ s : ℂ, ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (c * ‖s‖ ^ (3 / 2 : ℝ)) := by
  refine ⟨Real.exp (9 / 2), 17 / 2, fun s => ?_⟩
  refine (inv_Gamma_le s).trans ?_
  have hR : 0 ≤ ‖s‖ := norm_nonneg s
  generalize ‖s‖ = R at hR ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt R := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg R
  have hqq : q * q = R := hq ▸ Real.mul_self_sqrt hR
  have hlog : Real.log (R + 1) ≤ 2 * q := by
    calc Real.log (R + 1) ≤ Real.log ((q + 1) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log (q + 1) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * q := by
          have := Real.log_le_sub_one_of_pos (show 0 < q + 1 by positivity)
          linarith
  have h32 : R ^ (3 / 2 : ℝ) = R * q := by
    rw [hq, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' hR (by norm_num), Real.rpow_one]
  have hRle : R ≤ 1 + R * q := by
    rcases le_total q 1 with h | h
    · have h' : q * q ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hR hq0]
    · nlinarith [mul_le_mul_of_nonneg_left h hR]
  have hRl : R * Real.log (R + 1) ≤ R * (2 * q) := mul_le_mul_of_nonneg_left hlog hR
  calc R * Real.exp (R * (2 * (1 + Real.log (R + 1)) + 3 / 2))
      ≤ Real.exp R * Real.exp (R * (2 * (1 + Real.log (R + 1)) + 3 / 2)) := by
        gcongr; linarith [Real.add_one_le_exp R]
    _ = Real.exp (R + R * (2 * (1 + Real.log (R + 1)) + 3 / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (9 / 2 + 17 / 2 * R ^ (3 / 2 : ℝ)) := by
        apply Real.exp_le_exp.mpr; rw [h32]; nlinarith
    _ = _ := Real.exp_add _ _

end Chebotarev.GGA

#print axioms Chebotarev.GGA.inv_Gamma_growth
