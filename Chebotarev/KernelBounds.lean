/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# Explicit evaluation and bounds of the kernel integrals 'kerInt'

'kerInt x ω = ∫ u in 1..x, u^(ω-1) * log u * (1 - u/x)^3'.

Main results (namespace 'Chebotarev.KB'):
* 'kerInt_formula'       : closed form for 'ω ∉ {0,-1,-2,-3}'
* 'kerInt_one_lower'     : 'x log x / 4 - x ≤ kerInt x 1'
* 'kerInt_real_nonneg'   : 'kerInt x ω' is real and '≥ 0' for real 'ω'
* 'kerInt_nonpos_le'     : 'kerInt x ω ≤ (log x)^2/2' for real 'ω ≤ 0'
* 'kerInt_neg_le'        : 'kerInt x ω ≤ 1/ω^2' for real 'ω < 0'
* 'norm_kerInt_critical' : '‖kerInt x ρ‖ ≤ (√x log x + 3 √x + 8)/‖ρ‖^2' on 'Re ρ = 1/2'
-/

open Chebotarev

namespace Chebotarev.KB

/-! ### Complex antiderivative and the closed formula -/

lemma cpow_pred_mul {u : ℝ} (hu : 0 < u) (z : ℂ) : (u : ℂ) ^ z = (u : ℂ) ^ (z - 1) * (u : ℂ) := by
  have h := Complex.cpow_add (z - 1) 1 (Complex.ofReal_ne_zero.mpr hu.ne')
  rwa [sub_add_cancel, Complex.cpow_one] at h

/-- Antiderivative of 'u ↦ u^(z-1) log u'. -/
noncomputable def G (z : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ z * (Real.log y : ℂ) / z - (y : ℂ) ^ z / z ^ 2

lemma hasDerivAt_G {z : ℂ} (hz : z ≠ 0) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G z) ((u : ℂ) ^ (z - 1) * (Real.log u : ℂ)) u := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) (z * (u : ℂ) ^ (z - 1)) u :=
    hasDerivAt_ofReal_cpow_const hu.ne' hz
  have h2 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
    (Real.hasDerivAt_log hu.ne').ofReal_comp
  have h3 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ z * (Real.log y : ℂ) / z - (y : ℂ) ^ z / z ^ 2)
      ((z * (u : ℂ) ^ (z - 1) * (Real.log u : ℂ) + (u : ℂ) ^ z * ((u⁻¹ : ℝ) : ℂ)) / z
        - z * (u : ℂ) ^ (z - 1) / z ^ 2) u :=
    ((h1.mul h2).div_const z).sub (h1.div_const (z ^ 2))
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have e : (u : ℂ) ^ (z - 1) * (Real.log u : ℂ) =
      (z * (u : ℂ) ^ (z - 1) * (Real.log u : ℂ) + (u : ℂ) ^ z * ((u⁻¹ : ℝ) : ℂ)) / z
        - z * (u : ℂ) ^ (z - 1) / z ^ 2 := by
    rw [cpow_pred_mul hu z]
    push_cast
    field_simp
    ring
  rw [e]
  exact h3

theorem kerInt_formula {x : ℝ} (hx : 1 ≤ x) {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ + 1 ≠ 0)
    (h2 : ρ + 2 ≠ 0) (h3 : ρ + 3 ≠ 0) :
    kerInt x ρ = (x : ℂ) ^ ρ * (Real.log x : ℂ) * (1 / ρ - 3 / (ρ + 1) + 3 / (ρ + 2) - 1 / (ρ + 3))
      - (x : ℂ) ^ ρ * (1 / ρ ^ 2 - 3 / (ρ + 1) ^ 2 + 3 / (ρ + 2) ^ 2 - 1 / (ρ + 3) ^ 2)
      + (1 / ρ ^ 2 - 3 / ((x : ℂ) * (ρ + 1) ^ 2) + 3 / ((x : ℂ) ^ 2 * (ρ + 2) ^ 2)
          - 1 / ((x : ℂ) ^ 3 * (ρ + 3) ^ 2)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have key : ∀ u ∈ Set.uIcc 1 x,
      HasDerivAt (fun y : ℝ => G ρ y - 3 / (x : ℂ) * G (ρ + 1) y + 3 / (x : ℂ) ^ 2 * G (ρ + 2) y
          - 1 / (x : ℂ) ^ 3 * G (ρ + 3) y)
        ((u : ℂ) ^ (ρ - 1) * ((Real.log u * (1 - u / x) ^ 3 : ℝ) : ℂ)) u := by
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have d0 := hasDerivAt_G h0 hu0
    have d1 := hasDerivAt_G h1 hu0
    have d2 := hasDerivAt_G h2 hu0
    have d3 := hasDerivAt_G h3 hu0
    have dF : HasDerivAt (fun y : ℝ => G ρ y - 3 / (x : ℂ) * G (ρ + 1) y
          + 3 / (x : ℂ) ^ 2 * G (ρ + 2) y - 1 / (x : ℂ) ^ 3 * G (ρ + 3) y)
        ((u : ℂ) ^ (ρ - 1) * (Real.log u : ℂ)
          - 3 / (x : ℂ) * ((u : ℂ) ^ (ρ + 1 - 1) * (Real.log u : ℂ))
          + 3 / (x : ℂ) ^ 2 * ((u : ℂ) ^ (ρ + 2 - 1) * (Real.log u : ℂ))
          - 1 / (x : ℂ) ^ 3 * ((u : ℂ) ^ (ρ + 3 - 1) * (Real.log u : ℂ))) u :=
      ((d0.sub (d1.const_mul (3 / (x : ℂ)))).add (d2.const_mul (3 / (x : ℂ) ^ 2))).sub
        (d3.const_mul (1 / (x : ℂ) ^ 3))
    have e1 : (u : ℂ) ^ (ρ + 1 - 1) = (u : ℂ) ^ (ρ - 1) * u := by
      rw [add_sub_cancel_right]; exact cpow_pred_mul hu0 ρ
    have e2 : (u : ℂ) ^ (ρ + 2 - 1) = (u : ℂ) ^ (ρ - 1) * (u : ℂ) ^ 2 := by
      rw [show ρ + 2 - 1 = ρ + 1 by ring, cpow_pred_mul hu0 (ρ + 1), e1]; ring
    have e3 : (u : ℂ) ^ (ρ + 3 - 1) = (u : ℂ) ^ (ρ - 1) * (u : ℂ) ^ 3 := by
      rw [show ρ + 3 - 1 = ρ + 2 by ring, cpow_pred_mul hu0 (ρ + 2), e2]; ring
    have e : (u : ℂ) ^ (ρ - 1) * ((Real.log u * (1 - u / x) ^ 3 : ℝ) : ℂ) =
        (u : ℂ) ^ (ρ - 1) * (Real.log u : ℂ)
          - 3 / (x : ℂ) * ((u : ℂ) ^ (ρ + 1 - 1) * (Real.log u : ℂ))
          + 3 / (x : ℂ) ^ 2 * ((u : ℂ) ^ (ρ + 2 - 1) * (Real.log u : ℂ))
          - 1 / (x : ℂ) ^ 3 * ((u : ℂ) ^ (ρ + 3 - 1) * (Real.log u : ℂ)) := by
      rw [e1, e2, e3]
      push_cast
      field_simp
      ring
    rw [e]
    exact dF
  have hint : IntervalIntegrable
      (fun u : ℝ => (u : ℂ) ^ (ρ - 1) * ((Real.log u * (1 - u / x) ^ 3 : ℝ) : ℂ))
      MeasureTheory.volume 1 x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn ?_
      intro a ha
      exact Complex.ofReal_mem_slitPlane.2 (by linarith [ha.1])
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      have hc : Continuous (fun u : ℝ => (1 - u / x) ^ 3) := by fun_prop
      have hlog : ContinuousOn Real.log (Set.Icc 1 x) :=
        Real.continuousOn_log.mono (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
      exact hlog.mul hc.continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt key hint
  rw [kerInt, hFTC]
  simp only [G]
  have ex1 : (x : ℂ) ^ (ρ + 1) = (x : ℂ) ^ ρ * x := by
    rw [cpow_pred_mul hx0 (ρ + 1), add_sub_cancel_right]
  have ex2 : (x : ℂ) ^ (ρ + 2) = (x : ℂ) ^ ρ * (x : ℂ) ^ 2 := by
    rw [cpow_pred_mul hx0 (ρ + 2), show ρ + 2 - 1 = ρ + 1 by ring, ex1]; ring
  have ex3 : (x : ℂ) ^ (ρ + 3) = (x : ℂ) ^ ρ * (x : ℂ) ^ 3 := by
    rw [cpow_pred_mul hx0 (ρ + 3), show ρ + 3 - 1 = ρ + 2 by ring, ex2]; ring
  rw [ex1, ex2, ex3]
  simp only [Complex.ofReal_one, Complex.one_cpow, Real.log_one, Complex.ofReal_zero]
  field_simp
  ring

/-! ### Real exponents -/

lemma kerInt_ofReal {x : ℝ} (hx : 1 ≤ x) (ω : ℝ) :
    kerInt x ω = ((∫ u in (1 : ℝ)..x, u ^ (ω - 1) * (Real.log u * (1 - u / x) ^ 3) : ℝ) : ℂ) := by
  rw [kerInt, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hx] at hu
  have hu0 : 0 ≤ u := by linarith [hu.1]
  show (u : ℂ) ^ ((ω : ℂ) - 1) * ((Real.log u * (1 - u / x) ^ 3 : ℝ) : ℂ) =
    ((u ^ (ω - 1) * (Real.log u * (1 - u / x) ^ 3) : ℝ) : ℂ)
  rw [Complex.ofReal_mul (u ^ (ω - 1)), Complex.ofReal_cpow hu0, Complex.ofReal_sub,
    Complex.ofReal_one]

lemma cube_mem {x u : ℝ} (hu : u ∈ Set.Icc 1 x) :
    0 ≤ (1 - u / x) ^ 3 ∧ (1 - u / x) ^ 3 ≤ 1 := by
  have hx0 : 0 < x := by linarith [hu.1, hu.2]
  have h1 : u / x ≤ 1 := (div_le_one hx0).2 hu.2
  have h2 : 0 ≤ u / x := div_nonneg (by linarith [hu.1]) hx0.le
  have a : 0 ≤ 1 - u / x := by linarith
  have b : 1 - u / x ≤ 1 := by linarith
  exact ⟨pow_nonneg a 3, pow_le_one₀ a b⟩

lemma integrand_nonneg {x u : ℝ} (ω : ℝ) (hu : u ∈ Set.Icc 1 x) :
    0 ≤ u ^ (ω - 1) * (Real.log u * (1 - u / x) ^ 3) :=
  mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)
    (mul_nonneg (Real.log_nonneg hu.1) (cube_mem hu).1)

lemma integrand_le {x u : ℝ} (ω : ℝ) (hu : u ∈ Set.Icc 1 x) :
    u ^ (ω - 1) * (Real.log u * (1 - u / x) ^ 3) ≤ u ^ (ω - 1) * Real.log u :=
  mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.log_nonneg hu.1) (cube_mem hu).2)
    (Real.rpow_nonneg (by linarith [hu.1]) _)

lemma contOn_integrand {x : ℝ} (ω : ℝ) :
    ContinuousOn (fun u : ℝ => u ^ (ω - 1) * (Real.log u * (1 - u / x) ^ 3)) (Set.Icc 1 x) := by
  have hc : Continuous (fun u : ℝ => (1 - u / x) ^ 3) := by fun_prop
  have hlog : ContinuousOn Real.log (Set.Icc 1 x) :=
    Real.continuousOn_log.mono (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
  have hp : ContinuousOn (fun u : ℝ => u ^ (ω - 1)) (Set.Icc 1 x) :=
    continuousOn_id.rpow_const (fun a ha => Or.inl (by linarith [ha.1] : (0 : ℝ) < a).ne')
  exact hp.mul (hlog.mul hc.continuousOn)

lemma contOn_rpow_log {x : ℝ} (ω : ℝ) :
    ContinuousOn (fun u : ℝ => u ^ (ω - 1) * Real.log u) (Set.Icc 1 x) := by
  have hlog : ContinuousOn Real.log (Set.Icc 1 x) :=
    Real.continuousOn_log.mono (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
  have hp : ContinuousOn (fun u : ℝ => u ^ (ω - 1)) (Set.Icc 1 x) :=
    continuousOn_id.rpow_const (fun a ha => Or.inl (by linarith [ha.1] : (0 : ℝ) < a).ne')
  exact hp.mul hlog

theorem kerInt_real_nonneg {x : ℝ} (hx : 1 ≤ x) (ω : ℝ) :
    (kerInt x ω).im = 0 ∧ 0 ≤ (kerInt x ω).re := by
  rw [kerInt_ofReal hx ω]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg hx (fun u hu => integrand_nonneg ω hu)

lemma hasDerivAt_rG {ω : ℝ} (hω : ω ≠ 0) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => y ^ ω * Real.log y / ω - y ^ ω / ω ^ 2)
      (u ^ (ω - 1) * Real.log u) u := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ ω) (ω * u ^ (ω - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 := Real.hasDerivAt_log hu.ne'
  have h3 : HasDerivAt (fun y : ℝ => y ^ ω * Real.log y / ω - y ^ ω / ω ^ 2)
      ((ω * u ^ (ω - 1) * Real.log u + u ^ ω * u⁻¹) / ω - ω * u ^ (ω - 1) / ω ^ 2) u :=
    ((h1.mul h2).div_const ω).sub (h1.div_const (ω ^ 2))
  have hp : u ^ ω = u ^ (ω - 1) * u := by
    rw [Real.rpow_sub_one hu.ne']; field_simp
  have e : u ^ (ω - 1) * Real.log u =
      (ω * u ^ (ω - 1) * Real.log u + u ^ ω * u⁻¹) / ω - ω * u ^ (ω - 1) / ω ^ 2 := by
    rw [hp]
    field_simp
    ring
  rw [e]
  exact h3

theorem kerInt_neg_le {x : ℝ} (hx : 1 ≤ x) {ω : ℝ} (hω : ω < 0) :
    (kerInt x ω).re ≤ 1 / ω ^ 2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [kerInt_ofReal hx ω, Complex.ofReal_re]
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    ((contOn_integrand ω).intervalIntegrable_of_Icc hx)
    ((contOn_rpow_log ω).intervalIntegrable_of_Icc hx) (fun u hu => integrand_le ω hu)
  have hF : ∫ u in (1 : ℝ)..x, u ^ (ω - 1) * Real.log u =
      (x ^ ω * Real.log x / ω - x ^ ω / ω ^ 2)
        - ((1 : ℝ) ^ ω * Real.log 1 / ω - (1 : ℝ) ^ ω / ω ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => y ^ ω * Real.log y / ω - y ^ ω / ω ^ 2)
    · intro u hu
      rw [Set.uIcc_of_le hx] at hu
      exact hasDerivAt_rG hω.ne (by linarith [hu.1])
    · exact (contOn_rpow_log ω).intervalIntegrable_of_Icc hx
  refine hmono.trans ?_
  rw [hF]
  simp only [Real.one_rpow, Real.log_one, mul_zero, zero_div, zero_sub]
  have hxω : 0 < x ^ ω := Real.rpow_pos_of_pos hx0 ω
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hω2 : 0 < ω ^ 2 := by
    have := mul_pos_of_neg_of_neg hω hω
    nlinarith
  have t1 : x ^ ω * Real.log x / ω ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_nonneg hxω.le hlog) hω.le
  have t2 : 0 ≤ x ^ ω / ω ^ 2 := div_nonneg hxω.le hω2.le
  linarith

theorem kerInt_nonpos_le {x : ℝ} (hx : 1 ≤ x) {ω : ℝ} (hω : ω ≤ 0) :
    (kerInt x ω).re ≤ (Real.log x) ^ 2 / 2 := by
  rw [kerInt_ofReal hx ω, Complex.ofReal_re]
  have hcont : ContinuousOn (fun u : ℝ => Real.log u * u⁻¹) (Set.Icc 1 x) := by
    have hlog : ContinuousOn Real.log (Set.Icc 1 x) :=
      Real.continuousOn_log.mono (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
    have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 x) :=
      continuousOn_inv₀.mono (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
    exact hlog.mul hinv
  have hle : ∀ u ∈ Set.Icc 1 x,
      u ^ (ω - 1) * (Real.log u * (1 - u / x) ^ 3) ≤ Real.log u * u⁻¹ := by
    intro u hu
    have hu1 : 1 ≤ u := hu.1
    have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hp : u ^ (ω - 1) ≤ u⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    calc u ^ (ω - 1) * (Real.log u * (1 - u / x) ^ 3) ≤ u ^ (ω - 1) * Real.log u :=
          integrand_le ω hu
      _ ≤ u⁻¹ * Real.log u := mul_le_mul_of_nonneg_right hp hlog
      _ = Real.log u * u⁻¹ := mul_comm _ _
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    ((contOn_integrand ω).intervalIntegrable_of_Icc hx)
    (hcont.intervalIntegrable_of_Icc hx) hle
  have hF : ∫ u in (1 : ℝ)..x, Real.log u * u⁻¹ =
      (Real.log x) ^ 2 / 2 - (Real.log 1) ^ 2 / 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (Real.log y) ^ 2 / 2)
    · intro u hu
      rw [Set.uIcc_of_le hx] at hu
      have h : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 / 2)
          (((2 : ℕ) : ℝ) * Real.log u ^ (2 - 1) * u⁻¹ / 2) u :=
        ((Real.hasDerivAt_log (by linarith [hu.1] : (0 : ℝ) < u).ne').pow 2).div_const 2
      have e : Real.log u * u⁻¹ = ((2 : ℕ) : ℝ) * Real.log u ^ (2 - 1) * u⁻¹ / 2 := by
        norm_num
        ring
      rw [e]
      exact h
    · exact hcont.intervalIntegrable_of_Icc hx
  refine hmono.trans (le_of_eq ?_)
  rw [hF]
  simp

theorem kerInt_one_lower {x : ℝ} (hx : 1 ≤ x) :
    (kerInt x 1).im = 0 ∧ x * Real.log x / 4 - x ≤ (kerInt x 1).re := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hval : kerInt x 1 = ((x * Real.log x / 4 - 25 * x / 48
      + (1 - 3 / (4 * x) + 1 / (3 * x ^ 2) - 1 / (16 * x ^ 3)) : ℝ) : ℂ) := by
    rw [kerInt_formula hx one_ne_zero (by norm_num) (by norm_num) (by norm_num),
      Complex.cpow_one]
    push_cast
    field_simp
    ring
  rw [hval]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have a1 : 3 / (4 * x) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have a2 : 0 ≤ 1 / (3 * x ^ 2) := by positivity
  have a3 : 1 / (16 * x ^ 3) ≤ 1 / 16 := by
    have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-! ### The critical line -/

lemma real_bound {N a1 a2 a3 s L x : ℝ} (hN : 1 / 2 ≤ N) (h1 : N ≤ a1) (h2 : 5 / 2 ≤ a2)
    (h3 : 7 / 2 ≤ a3) (h1' : 3 / 2 ≤ a1) (h2' : N ≤ a2) (h3' : N ≤ a3) (hs : 0 ≤ s)
    (hL : 0 ≤ L) (hx : 1 ≤ x) :
    s * L * (6 / (N * a1 * a2 * a3))
      + s * (6 * (1 / N + 1 / a1 + 1 / a2 + 1 / a3) / (N * a1 * a2 * a3))
      + (1 / N ^ 2 + 3 / (x * a1 ^ 2) + 3 / (x ^ 2 * a2 ^ 2) + 1 / (x ^ 3 * a3 ^ 2))
      ≤ (s * L + 3 * s + 8) / N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have ha1 : 0 < a1 := by linarith
  have ha2 : 0 < a2 := by linarith
  have ha3 : 0 < a3 := by linarith
  have hx0 : 0 < x := by linarith
  have h23 : 35 / 4 ≤ a2 * a3 := by nlinarith
  have hNa : N * N ≤ N * a1 := by nlinarith
  have hP : N ^ 2 * (35 / 4) ≤ N * a1 * a2 * a3 := by
    have := mul_le_mul hNa h23 (by norm_num) (by positivity)
    nlinarith
  have hPpos : 0 < N * a1 * a2 * a3 := by positivity
  have hN2 : 0 < N ^ 2 := by positivity
  have e1 : 6 / (N * a1 * a2 * a3) ≤ 1 / N ^ 2 := by
    rw [div_le_div_iff₀ hPpos hN2]; nlinarith
  have hS : 1 / N + 1 / a1 + 1 / a2 + 1 / a3 ≤ 352 / 105 := by
    have b0 : 1 / N ≤ 2 := by rw [div_le_iff₀ hN0]; linarith
    have b1 : 1 / a1 ≤ 2 / 3 := by rw [div_le_iff₀ ha1]; linarith
    have b2 : 1 / a2 ≤ 2 / 5 := by rw [div_le_iff₀ ha2]; linarith
    have b3 : 1 / a3 ≤ 2 / 7 := by rw [div_le_iff₀ ha3]; linarith
    linarith
  have e2 : 6 * (1 / N + 1 / a1 + 1 / a2 + 1 / a3) / (N * a1 * a2 * a3) ≤ 3 / N ^ 2 := by
    rw [div_le_div_iff₀ hPpos hN2]
    have : 6 * (1 / N + 1 / a1 + 1 / a2 + 1 / a3) * N ^ 2 ≤ 6 * (352 / 105) * N ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by norm_num)) hN2.le
    linarith
  have q1 : N ^ 2 ≤ x * a1 ^ 2 := by
    have := pow_le_pow_left₀ hN0.le h1 2
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ a1 ^ 2) hx
    linarith
  have q2 : N ^ 2 ≤ x ^ 2 * a2 ^ 2 := by
    have := pow_le_pow_left₀ hN0.le h2' 2
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ a2 ^ 2) (one_le_pow₀ hx : 1 ≤ x ^ 2)
    linarith
  have q3 : N ^ 2 ≤ x ^ 3 * a3 ^ 2 := by
    have := pow_le_pow_left₀ hN0.le h3' 2
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ a3 ^ 2) (one_le_pow₀ hx : 1 ≤ x ^ 3)
    linarith
  have c1 : 3 / (x * a1 ^ 2) ≤ 3 / N ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hN2]; linarith
  have c2 : 3 / (x ^ 2 * a2 ^ 2) ≤ 3 / N ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hN2]; linarith
  have c3 : 1 / (x ^ 3 * a3 ^ 2) ≤ 1 / N ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hN2]; linarith
  have E : (s * L + 3 * s + 8) / N ^ 2 =
      s * L * (1 / N ^ 2) + s * (3 / N ^ 2) + (1 / N ^ 2 + 3 / N ^ 2 + 3 / N ^ 2 + 1 / N ^ 2) := by
    field_simp
    ring
  rw [E]
  have f1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hs hL)
  have f2 := mul_le_mul_of_nonneg_left e2 hs
  linarith

theorem norm_kerInt_critical {x : ℝ} (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖kerInt x ρ‖ ≤ (Real.sqrt x * Real.log x + 3 * Real.sqrt x + 8) / ‖ρ‖ ^ 2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have nsq : ∀ j : ℝ, ‖ρ + (j : ℂ)‖ ^ 2 = (1 / 2 + j) ^ 2 + ρ.im ^ 2 := by
    intro j
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, hρ, add_zero]
    ring
  have n0 : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hρ]; ring
  have n1 : ‖ρ + 1‖ ^ 2 = 9 / 4 + ρ.im ^ 2 := by
    rw [show (ρ + 1 : ℂ) = ρ + ((1 : ℝ) : ℂ) by simp, nsq]; ring
  have n2 : ‖ρ + 2‖ ^ 2 = 25 / 4 + ρ.im ^ 2 := by
    rw [show (ρ + 2 : ℂ) = ρ + ((2 : ℝ) : ℂ) by simp, nsq]; ring
  have n3 : ‖ρ + 3‖ ^ 2 = 49 / 4 + ρ.im ^ 2 := by
    rw [show (ρ + 3 : ℂ) = ρ + ((3 : ℝ) : ℂ) by simp, nsq]; ring
  have him : 0 ≤ ρ.im ^ 2 := sq_nonneg _
  have hN : 1 / 2 ≤ ‖ρ‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [n0]; linarith)
  have b1 : 3 / 2 ≤ ‖ρ + 1‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [n1]; linarith)
  have b2 : 5 / 2 ≤ ‖ρ + 2‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [n2]; linarith)
  have b3 : 7 / 2 ≤ ‖ρ + 3‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [n3]; linarith)
  have m1 : ‖ρ‖ ≤ ‖ρ + 1‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [n0, n1]; linarith)
  have m2 : ‖ρ‖ ≤ ‖ρ + 2‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [n0, n2]; linarith)
  have m3 : ‖ρ‖ ≤ ‖ρ + 3‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [n0, n3]; linarith)
  have h0 : ρ ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 : ρ + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 : ρ + 2 ≠ 0 := norm_pos_iff.1 (by linarith)
  have h3 : ρ + 3 ≠ 0 := norm_pos_iff.1 (by linarith)
  have I1 : (1 / ρ - 3 / (ρ + 1) + 3 / (ρ + 2) - 1 / (ρ + 3)) =
      6 / (ρ * (ρ + 1) * (ρ + 2) * (ρ + 3)) := by
    field_simp
    ring
  have I2 : (1 / ρ ^ 2 - 3 / (ρ + 1) ^ 2 + 3 / (ρ + 2) ^ 2 - 1 / (ρ + 3) ^ 2) =
      6 * (1 / ρ + 1 / (ρ + 1) + 1 / (ρ + 2) + 1 / (ρ + 3)) / (ρ * (ρ + 1) * (ρ + 2) * (ρ + 3)) := by
    field_simp
    ring
  rw [kerInt_formula hx h0 h1 h2 h3, I1, I2]
  have hA : ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hρ, Real.sqrt_eq_rpow]
  have hLn : ‖(Real.log x : ℂ)‖ = Real.log x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hx)]
  have hxn : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have h6 : ‖(6 : ℂ)‖ = 6 := by simp
  have h3n : ‖(3 : ℂ)‖ = 3 := by simp
  have hP : ‖ρ * (ρ + 1) * (ρ + 2) * (ρ + 3)‖ = ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ := by
    simp only [norm_mul]
  have hSn : ‖1 / ρ + 1 / (ρ + 1) + 1 / (ρ + 2) + 1 / (ρ + 3)‖ ≤
      1 / ‖ρ‖ + 1 / ‖ρ + 1‖ + 1 / ‖ρ + 2‖ + 1 / ‖ρ + 3‖ := by
    have t1 := norm_add_le (1 / ρ + 1 / (ρ + 1) + 1 / (ρ + 2)) (1 / (ρ + 3))
    have t2 := norm_add_le (1 / ρ + 1 / (ρ + 1)) (1 / (ρ + 2))
    have t3 := norm_add_le (1 / ρ) (1 / (ρ + 1))
    calc ‖1 / ρ + 1 / (ρ + 1) + 1 / (ρ + 2) + 1 / (ρ + 3)‖
        ≤ ‖1 / ρ‖ + ‖1 / (ρ + 1)‖ + ‖1 / (ρ + 2)‖ + ‖1 / (ρ + 3)‖ := by linarith
      _ = 1 / ‖ρ‖ + 1 / ‖ρ + 1‖ + 1 / ‖ρ + 2‖ + 1 / ‖ρ + 3‖ := by
        simp only [norm_div, norm_one]
  have hT : ‖1 / ρ ^ 2 - 3 / ((x : ℂ) * (ρ + 1) ^ 2) + 3 / ((x : ℂ) ^ 2 * (ρ + 2) ^ 2)
        - 1 / ((x : ℂ) ^ 3 * (ρ + 3) ^ 2)‖ ≤
      1 / ‖ρ‖ ^ 2 + 3 / (x * ‖ρ + 1‖ ^ 2) + 3 / (x ^ 2 * ‖ρ + 2‖ ^ 2)
        + 1 / (x ^ 3 * ‖ρ + 3‖ ^ 2) := by
    have t1 := norm_sub_le (1 / ρ ^ 2 - 3 / ((x : ℂ) * (ρ + 1) ^ 2)
      + 3 / ((x : ℂ) ^ 2 * (ρ + 2) ^ 2)) (1 / ((x : ℂ) ^ 3 * (ρ + 3) ^ 2))
    have t2 := norm_add_le (1 / ρ ^ 2 - 3 / ((x : ℂ) * (ρ + 1) ^ 2))
      (3 / ((x : ℂ) ^ 2 * (ρ + 2) ^ 2))
    have t3 := norm_sub_le (1 / ρ ^ 2) (3 / ((x : ℂ) * (ρ + 1) ^ 2))
    calc ‖1 / ρ ^ 2 - 3 / ((x : ℂ) * (ρ + 1) ^ 2) + 3 / ((x : ℂ) ^ 2 * (ρ + 2) ^ 2)
          - 1 / ((x : ℂ) ^ 3 * (ρ + 3) ^ 2)‖
        ≤ ‖1 / ρ ^ 2‖ + ‖3 / ((x : ℂ) * (ρ + 1) ^ 2)‖ + ‖3 / ((x : ℂ) ^ 2 * (ρ + 2) ^ 2)‖
          + ‖1 / ((x : ℂ) ^ 3 * (ρ + 3) ^ 2)‖ := by linarith
      _ = 1 / ‖ρ‖ ^ 2 + 3 / (x * ‖ρ + 1‖ ^ 2) + 3 / (x ^ 2 * ‖ρ + 2‖ ^ 2)
          + 1 / (x ^ 3 * ‖ρ + 3‖ ^ 2) := by
        simp only [norm_div, norm_mul, norm_pow, norm_one, hxn, h3n]
  have hT1 : ‖(x : ℂ) ^ ρ * (Real.log x : ℂ) * (6 / (ρ * (ρ + 1) * (ρ + 2) * (ρ + 3)))‖ =
      Real.sqrt x * Real.log x * (6 / (‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖)) := by
    rw [norm_mul, norm_mul, norm_div, hA, hLn, hP, h6]
  have hT2 : ‖(x : ℂ) ^ ρ * (6 * (1 / ρ + 1 / (ρ + 1) + 1 / (ρ + 2) + 1 / (ρ + 3))
        / (ρ * (ρ + 1) * (ρ + 2) * (ρ + 3)))‖ ≤
      Real.sqrt x * (6 * (1 / ‖ρ‖ + 1 / ‖ρ + 1‖ + 1 / ‖ρ + 2‖ + 1 / ‖ρ + 3‖)
        / (‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖)) := by
    rw [norm_mul, norm_div, norm_mul, hA, hP, h6]
    gcongr
  have hfin := real_bound hN m1 b2 b3 b1 m2 m3 (Real.sqrt_nonneg x) (Real.log_nonneg hx) hx
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) hT).trans ?_
  rw [hT1]
  linarith

end Chebotarev.KB

#print axioms Chebotarev.KB.kerInt_formula
#print axioms Chebotarev.KB.kerInt_one_lower
#print axioms Chebotarev.KB.kerInt_real_nonneg
#print axioms Chebotarev.KB.kerInt_nonpos_le
#print axioms Chebotarev.KB.kerInt_neg_le
#print axioms Chebotarev.KB.norm_kerInt_critical
