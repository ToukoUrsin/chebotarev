/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs3
import Chebotarev.KernelBounds

/-!
# Closed form and bounds for the Bach–Sorenson kernel integral 'bsInt'

'bsInt x ω = ∫ u in 1..x, u^(ω-1) * (log u * (u/x * log (x/u)))'.

Main results (namespace 'Chebotarev.KB3'):
* 'bsInt_formula'           : closed form for 'ω ≠ -1'
* 'bsInt_one_lower'         : 'x (log x - 1)/4 ≤ bsInt x 1'
* 'bsInt_real_nonneg'       : 'bsInt x ω' is real and '≥ 0' for real 'ω'
* 'bsInt_zero_le'           : 'bsInt x 0 ≤ log x'
* 'bsInt_le_of_le_neg_one'  : 'bsInt x ω ≤ (log x)^3/(6x)' for real 'ω ≤ -1'
* 'bsInt_le_of_lt_neg_one'  : 'bsInt x ω ≤ log x/(x (ω+1)^2)' for real 'ω < -1'
* 'norm_bsInt_critical'     : bound on 'Re ρ = 1/2'
* 'log_mul_bsKer_le', 'bsKer_nonneg', 'bsKer_of_lt'
-/

open Chebotarev

namespace Chebotarev.KB3

/-! ### Complex antiderivative and the closed formula -/

/-- Antiderivative of 'u ↦ u^(z-1) (log u)^2'. -/
noncomputable def H (z : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ z * ((Real.log y : ℂ) * (Real.log y : ℂ)) / z
    - 2 * ((y : ℂ) ^ z * (Real.log y : ℂ)) / z ^ 2 + 2 * (y : ℂ) ^ z / z ^ 3

lemma hasDerivAt_H {z : ℂ} (hz : z ≠ 0) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (H z) ((u : ℂ) ^ (z - 1) * ((Real.log u : ℂ) * (Real.log u : ℂ))) u := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) (z * (u : ℂ) ^ (z - 1)) u :=
    hasDerivAt_ofReal_cpow_const hu.ne' hz
  have h2 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
    (Real.hasDerivAt_log hu.ne').ofReal_comp
  have h3 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ z * ((Real.log y : ℂ) * (Real.log y : ℂ)) / z
        - 2 * ((y : ℂ) ^ z * (Real.log y : ℂ)) / z ^ 2 + 2 * (y : ℂ) ^ z / z ^ 3)
      ((z * (u : ℂ) ^ (z - 1) * ((Real.log u : ℂ) * (Real.log u : ℂ))
          + (u : ℂ) ^ z * (((u⁻¹ : ℝ) : ℂ) * (Real.log u : ℂ)
            + (Real.log u : ℂ) * ((u⁻¹ : ℝ) : ℂ))) / z
        - 2 * (z * (u : ℂ) ^ (z - 1) * (Real.log u : ℂ) + (u : ℂ) ^ z * ((u⁻¹ : ℝ) : ℂ)) / z ^ 2
        + 2 * (z * (u : ℂ) ^ (z - 1)) / z ^ 3) u :=
    (((h1.mul (h2.mul h2)).div_const z).sub (((h1.mul h2).const_mul 2).div_const (z ^ 2))).add
      ((h1.const_mul 2).div_const (z ^ 3))
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have e : (u : ℂ) ^ (z - 1) * ((Real.log u : ℂ) * (Real.log u : ℂ)) =
      (z * (u : ℂ) ^ (z - 1) * ((Real.log u : ℂ) * (Real.log u : ℂ))
          + (u : ℂ) ^ z * (((u⁻¹ : ℝ) : ℂ) * (Real.log u : ℂ)
            + (Real.log u : ℂ) * ((u⁻¹ : ℝ) : ℂ))) / z
        - 2 * (z * (u : ℂ) ^ (z - 1) * (Real.log u : ℂ) + (u : ℂ) ^ z * ((u⁻¹ : ℝ) : ℂ)) / z ^ 2
        + 2 * (z * (u : ℂ) ^ (z - 1)) / z ^ 3 := by
    rw [KB.cpow_pred_mul hu z]
    push_cast
    field_simp
    ring
  rw [e]
  exact h3

lemma contOn_K {x : ℝ} (hx : 1 ≤ x) :
    ContinuousOn (fun u : ℝ => Real.log u * (u / x * Real.log (x / u))) (Set.Icc 1 x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : ContinuousOn Real.log (Set.Icc 1 x) :=
    Real.continuousOn_log.mono (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
  have hc : Continuous (fun u : ℝ => u / x) := by fun_prop
  have hq : ContinuousOn (fun u : ℝ => x / u) (Set.Icc 1 x) :=
    continuousOn_const.div continuousOn_id
      (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
  have hl2 : ContinuousOn (fun u : ℝ => Real.log (x / u)) (Set.Icc 1 x) :=
    hq.log (fun a ha => (div_pos hx0 (by linarith [ha.1] : (0 : ℝ) < a)).ne')
  exact hlog.mul (hc.continuousOn.mul hl2)

theorem bsInt_formula {x : ℝ} (hx : 1 ≤ x) {ω : ℂ} (hω : ω + 1 ≠ 0) :
    bsInt x ω = (x : ℂ)⁻¹ * ((Real.log x : ℂ) * ((x : ℂ) ^ (ω + 1) + 1) / (ω + 1) ^ 2
      - 2 * ((x : ℂ) ^ (ω + 1) - 1) / (ω + 1) ^ 3) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have key : ∀ u ∈ Set.uIcc 1 x,
      HasDerivAt (fun t : ℝ => (x : ℂ)⁻¹ * ((Real.log x : ℂ) * KB.G (ω + 1) t - H (ω + 1) t))
        ((u : ℂ) ^ (ω - 1) * ((Real.log u * (u / x * Real.log (x / u)) : ℝ) : ℂ)) u := by
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have dG := KB.hasDerivAt_G hω hu0
    have dH := hasDerivAt_H hω hu0
    have dF : HasDerivAt
        (fun t : ℝ => (x : ℂ)⁻¹ * ((Real.log x : ℂ) * KB.G (ω + 1) t - H (ω + 1) t))
        ((x : ℂ)⁻¹ * ((Real.log x : ℂ) * ((u : ℂ) ^ (ω + 1 - 1) * (Real.log u : ℂ))
          - (u : ℂ) ^ (ω + 1 - 1) * ((Real.log u : ℂ) * (Real.log u : ℂ)))) u :=
      ((dG.const_mul (Real.log x : ℂ)).sub dH).const_mul (x : ℂ)⁻¹
    have e : (u : ℂ) ^ (ω - 1) * ((Real.log u * (u / x * Real.log (x / u)) : ℝ) : ℂ) =
        (x : ℂ)⁻¹ * ((Real.log x : ℂ) * ((u : ℂ) ^ (ω + 1 - 1) * (Real.log u : ℂ))
          - (u : ℂ) ^ (ω + 1 - 1) * ((Real.log u : ℂ) * (Real.log u : ℂ))) := by
      rw [Real.log_div hx0.ne' hu0.ne', add_sub_cancel_right, KB.cpow_pred_mul hu0 ω]
      push_cast
      field_simp
    rw [e]
    exact dF
  have hint : IntervalIntegrable
      (fun u : ℝ => (u : ℂ) ^ (ω - 1) * ((Real.log u * (u / x * Real.log (x / u)) : ℝ) : ℂ))
      MeasureTheory.volume 1 x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn ?_
      intro a ha
      exact Complex.ofReal_mem_slitPlane.2 (by linarith [ha.1])
    · exact Complex.continuous_ofReal.comp_continuousOn (contOn_K hx)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt key hint
  rw [bsInt, hFTC]
  simp only [KB.G, H]
  simp only [Complex.ofReal_one, Complex.one_cpow, Real.log_one, Complex.ofReal_zero]
  field_simp
  ring

/-! ### Real exponents -/

lemma bsInt_ofReal {x : ℝ} (hx : 1 ≤ x) (ω : ℝ) :
    bsInt x ω =
      ((∫ u in (1 : ℝ)..x, u ^ (ω - 1) * (Real.log u * (u / x * Real.log (x / u))) : ℝ) : ℂ) := by
  rw [bsInt, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hx] at hu
  have hu0 : 0 ≤ u := by linarith [hu.1]
  show (u : ℂ) ^ ((ω : ℂ) - 1) * ((Real.log u * (u / x * Real.log (x / u)) : ℝ) : ℂ) =
    ((u ^ (ω - 1) * (Real.log u * (u / x * Real.log (x / u))) : ℝ) : ℂ)
  rw [Complex.ofReal_mul (u ^ (ω - 1)), Complex.ofReal_cpow hu0, Complex.ofReal_sub,
    Complex.ofReal_one]

lemma K_nonneg {x u : ℝ} (hu : u ∈ Set.Icc 1 x) :
    0 ≤ Real.log u * (u / x * Real.log (x / u)) := by
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hx0 : (0 : ℝ) < x := by linarith [hu.1, hu.2]
  have h1 : 1 ≤ x / u := by rw [le_div_iff₀ hu0]; linarith [hu.2]
  exact mul_nonneg (Real.log_nonneg hu.1)
    (mul_nonneg (div_pos hu0 hx0).le (Real.log_nonneg h1))

lemma integrand_nonneg {x u : ℝ} (ω : ℝ) (hu : u ∈ Set.Icc 1 x) :
    0 ≤ u ^ (ω - 1) * (Real.log u * (u / x * Real.log (x / u))) :=
  mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) (K_nonneg hu)

lemma contOn_integrand {x : ℝ} (hx : 1 ≤ x) (ω : ℝ) :
    ContinuousOn (fun u : ℝ => u ^ (ω - 1) * (Real.log u * (u / x * Real.log (x / u))))
      (Set.Icc 1 x) := by
  have hp : ContinuousOn (fun u : ℝ => u ^ (ω - 1)) (Set.Icc 1 x) :=
    continuousOn_id.rpow_const (fun a ha => Or.inl (by linarith [ha.1] : (0 : ℝ) < a).ne')
  exact hp.mul (contOn_K hx)

theorem bsInt_real_nonneg {x : ℝ} (hx : 1 ≤ x) (ω : ℝ) :
    (bsInt x (ω : ℂ)).im = 0 ∧ 0 ≤ (bsInt x (ω : ℂ)).re := by
  rw [bsInt_ofReal hx ω]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg hx (fun u hu => integrand_nonneg ω hu)

theorem bsInt_one_lower {x : ℝ} (hx : 1 ≤ x) :
    (bsInt x 1).im = 0 ∧ x * (Real.log x - 1) / 4 ≤ (bsInt x 1).re := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hx2 : (x : ℂ) ^ ((1 : ℂ) + 1) = (x : ℂ) ^ 2 := by
    rw [Complex.cpow_add _ _ hxc, Complex.cpow_one]; ring
  have hval : bsInt x 1 =
      (((x * Real.log x + Real.log x / x - x + 1 / x) / 4 : ℝ) : ℂ) := by
    rw [bsInt_formula hx (by norm_num), hx2]
    push_cast
    field_simp
    ring
  rw [hval]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have a1 : 0 ≤ Real.log x / x := div_nonneg (Real.log_nonneg hx) hx0.le
  have a2 : 0 ≤ 1 / x := by positivity
  linarith

theorem bsInt_zero_le {x : ℝ} (hx : 1 ≤ x) : (bsInt x 0).re ≤ Real.log x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hval : bsInt x 0 = ((Real.log x + Real.log x / x - 2 + 2 / x : ℝ) : ℂ) := by
    rw [bsInt_formula hx (by norm_num), zero_add, Complex.cpow_one]
    push_cast
    field_simp
    ring
  rw [hval, Complex.ofReal_re]
  have hl : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have key : Real.log x / x + 2 / x ≤ 2 := by
    rw [← add_div, div_le_iff₀ hx0]; linarith
  linarith

theorem bsInt_le_of_le_neg_one {x : ℝ} (hx : 1 ≤ x) {ω : ℝ} (hω : ω ≤ -1) :
    (bsInt x (ω : ℂ)).re ≤ Real.log x ^ 3 / (6 * x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [bsInt_ofReal hx ω, Complex.ofReal_re]
  have hcont : ContinuousOn (fun u : ℝ =>
      x⁻¹ * ((Real.log x * Real.log u - Real.log u * Real.log u) * u⁻¹)) (Set.Icc 1 x) := by
    have hlog : ContinuousOn Real.log (Set.Icc 1 x) :=
      Real.continuousOn_log.mono (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
    have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 x) :=
      continuousOn_inv₀.mono (fun a ha => (by linarith [ha.1] : (0 : ℝ) < a).ne')
    exact continuousOn_const.mul (((continuousOn_const.mul hlog).sub (hlog.mul hlog)).mul hinv)
  have hle : ∀ u ∈ Set.Icc 1 x,
      u ^ (ω - 1) * (Real.log u * (u / x * Real.log (x / u))) ≤
        x⁻¹ * ((Real.log x * Real.log u - Real.log u * Real.log u) * u⁻¹) := by
    intro u hu
    have hu1 : 1 ≤ u := hu.1
    have hu0 : (0 : ℝ) < u := by linarith
    have hp : u ^ (ω - 1) ≤ u⁻¹ * u⁻¹ := by
      have h := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith : ω - 1 ≤ (-1 : ℝ) + (-1))
      rwa [Real.rpow_add hu0, Real.rpow_neg_one] at h
    calc u ^ (ω - 1) * (Real.log u * (u / x * Real.log (x / u)))
        ≤ u⁻¹ * u⁻¹ * (Real.log u * (u / x * Real.log (x / u))) :=
          mul_le_mul_of_nonneg_right hp (K_nonneg hu)
      _ = x⁻¹ * ((Real.log x * Real.log u - Real.log u * Real.log u) * u⁻¹) := by
          rw [Real.log_div hx0.ne' hu0.ne']
          field_simp
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    ((contOn_integrand hx ω).intervalIntegrable_of_Icc hx)
    (hcont.intervalIntegrable_of_Icc hx) hle
  have hF : ∫ u in (1 : ℝ)..x,
        x⁻¹ * ((Real.log x * Real.log u - Real.log u * Real.log u) * u⁻¹) =
      x⁻¹ * (Real.log x * (Real.log x * Real.log x) / 2
          - Real.log x * Real.log x * Real.log x / 3)
        - x⁻¹ * (Real.log x * (Real.log 1 * Real.log 1) / 2
          - Real.log 1 * Real.log 1 * Real.log 1 / 3) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => x⁻¹ * (Real.log x * (Real.log t * Real.log t) / 2
          - Real.log t * Real.log t * Real.log t / 3))
    · intro u hu
      rw [Set.uIcc_of_le hx] at hu
      have hl := Real.hasDerivAt_log (by linarith [hu.1] : (0 : ℝ) < u).ne'
      have h : HasDerivAt (fun t : ℝ => x⁻¹ * (Real.log x * (Real.log t * Real.log t) / 2
            - Real.log t * Real.log t * Real.log t / 3))
          (x⁻¹ * (Real.log x * (u⁻¹ * Real.log u + Real.log u * u⁻¹) / 2
            - ((u⁻¹ * Real.log u + Real.log u * u⁻¹) * Real.log u
                + Real.log u * Real.log u * u⁻¹) / 3)) u :=
        ((((hl.mul hl).const_mul (Real.log x)).div_const 2).sub
          (((hl.mul hl).mul hl).div_const 3)).const_mul x⁻¹
      have e : x⁻¹ * ((Real.log x * Real.log u - Real.log u * Real.log u) * u⁻¹) =
          x⁻¹ * (Real.log x * (u⁻¹ * Real.log u + Real.log u * u⁻¹) / 2
            - ((u⁻¹ * Real.log u + Real.log u * u⁻¹) * Real.log u
                + Real.log u * Real.log u * u⁻¹) / 3) := by
        ring
      rw [e]
      exact h
    · exact hcont.intervalIntegrable_of_Icc hx
  refine hmono.trans (le_of_eq ?_)
  rw [hF]
  simp only [Real.log_one]
  field_simp
  ring

theorem bsInt_le_of_lt_neg_one {x : ℝ} (hx : 1 ≤ x) {ω : ℝ} (hω : ω < -1) :
    (bsInt x (ω : ℂ)).re ≤ Real.log x / (x * (ω + 1) ^ 2) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hw : ω + 1 < 0 := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [bsInt_ofReal hx ω, Complex.ofReal_re]
  have hle : ∀ u ∈ Set.Icc 1 x,
      u ^ (ω - 1) * (Real.log u * (u / x * Real.log (x / u))) ≤
        Real.log x / x * (u ^ (ω + 1 - 1) * Real.log u) := by
    intro u hu
    have hu1 : 1 ≤ u := hu.1
    have hu0 : (0 : ℝ) < u := by linarith
    have hl : Real.log (x / u) ≤ Real.log x :=
      Real.log_le_log (div_pos hx0 hu0) (div_le_self hx0.le hu1)
    have hp : u ^ (ω + 1 - 1) = u ^ (ω - 1) * u := by
      rw [add_sub_cancel_right, Real.rpow_sub_one hu0.ne']; field_simp
    have hr : 0 ≤ u ^ (ω - 1) := Real.rpow_nonneg hu0.le _
    calc u ^ (ω - 1) * (Real.log u * (u / x * Real.log (x / u)))
        ≤ u ^ (ω - 1) * (Real.log u * (u / x * Real.log x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hl (div_pos hu0 hx0).le) (Real.log_nonneg hu1)) hr
      _ = Real.log x / x * (u ^ (ω + 1 - 1) * Real.log u) := by
          rw [hp]; ring
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    ((contOn_integrand hx ω).intervalIntegrable_of_Icc hx)
    ((show ContinuousOn (fun u : ℝ => Real.log x / x * (u ^ (ω + 1 - 1) * Real.log u))
        (Set.Icc 1 x) from
      continuousOn_const.mul (KB.contOn_rpow_log (ω + 1))).intervalIntegrable_of_Icc hx) hle
  have hF : ∫ u in (1 : ℝ)..x, u ^ (ω + 1 - 1) * Real.log u =
      (x ^ (ω + 1) * Real.log x / (ω + 1) - x ^ (ω + 1) / (ω + 1) ^ 2)
        - ((1 : ℝ) ^ (ω + 1) * Real.log 1 / (ω + 1) - (1 : ℝ) ^ (ω + 1) / (ω + 1) ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => y ^ (ω + 1) * Real.log y / (ω + 1) - y ^ (ω + 1) / (ω + 1) ^ 2)
    · intro u hu
      rw [Set.uIcc_of_le hx] at hu
      exact KB.hasDerivAt_rG hw.ne (by linarith [hu.1])
    · exact (KB.contOn_rpow_log (ω + 1)).intervalIntegrable_of_Icc hx
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul, hF]
  simp only [Real.one_rpow, Real.log_one, mul_zero, zero_div, zero_sub]
  have hxω : 0 < x ^ (ω + 1) := Real.rpow_pos_of_pos hx0 _
  have hω2 : 0 < (ω + 1) ^ 2 := by
    have := mul_pos_of_neg_of_neg hw hw
    nlinarith
  have t1 : x ^ (ω + 1) * Real.log x / (ω + 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_nonneg hxω.le hlogx) hw.le
  have t2 : 0 ≤ x ^ (ω + 1) / (ω + 1) ^ 2 := div_nonneg hxω.le hω2.le
  have t3 : x ^ (ω + 1) * Real.log x / (ω + 1) - x ^ (ω + 1) / (ω + 1) ^ 2
      - -(1 / (ω + 1) ^ 2) ≤ 1 / (ω + 1) ^ 2 := by linarith
  have t4 := mul_le_mul_of_nonneg_left t3 (div_nonneg hlogx hx0.le)
  refine t4.trans (le_of_eq ?_)
  field_simp

/-! ### The critical line -/

lemma real_bound {N s y x : ℝ} (hN : 3 / 2 ≤ N) (hs : 0 ≤ s) (hy : 0 ≤ y) (hx : 1 ≤ x) :
    x⁻¹ * (y * (x * s + 1) / N ^ 2 + 2 * (x * s + 1) / N ^ 3)
      ≤ (s + 1 / x) * (y + 4 / 3) / N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hx0 : 0 < x := by linarith
  have c : 2 / N ^ 3 ≤ (4 / 3) / N ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg N) (by linarith : (0 : ℝ) ≤ 4 / 3 * N - 2)]
  have hxs : 0 ≤ x * s + 1 := by positivity
  have E : (s + 1 / x) * (y + 4 / 3) / N ^ 2 =
      x⁻¹ * (y * (x * s + 1) / N ^ 2 + (x * s + 1) * ((4 / 3) / N ^ 2)) := by
    field_simp
  have E2 : x⁻¹ * (y * (x * s + 1) / N ^ 2 + 2 * (x * s + 1) / N ^ 3) =
      x⁻¹ * (y * (x * s + 1) / N ^ 2 + (x * s + 1) * (2 / N ^ 3)) := by
    ring
  rw [E, E2]
  have c' := mul_le_mul_of_nonneg_left c hxs
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hx0.le)

theorem norm_bsInt_critical {x : ℝ} (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖bsInt x ρ‖ ≤ (Real.sqrt x + 1 / x) * (Real.log x + 4 / 3) / ‖ρ + 1‖ ^ 2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have n1 : ‖ρ + 1‖ ^ 2 = 9 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hρ, add_zero]
    ring
  have him : 0 ≤ ρ.im ^ 2 := sq_nonneg _
  have b1 : 3 / 2 ≤ ‖ρ + 1‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [n1]; linarith)
  have h1 : ρ + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [bsInt_formula hx h1]
  have hA : ‖(x : ℂ) ^ (ρ + 1)‖ = x * Real.sqrt x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.add_re, Complex.one_re, hρ,
      Real.rpow_add hx0, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  have hLn : ‖(Real.log x : ℂ)‖ = Real.log x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hx)]
  have hxn : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have h2n : ‖(2 : ℂ)‖ = 2 := by simp
  have hp1 : ‖(x : ℂ) ^ (ρ + 1) + 1‖ ≤ x * Real.sqrt x + 1 := by
    have := norm_add_le ((x : ℂ) ^ (ρ + 1)) 1
    rwa [hA, norm_one] at this
  have hm1 : ‖(x : ℂ) ^ (ρ + 1) - 1‖ ≤ x * Real.sqrt x + 1 := by
    have := norm_sub_le ((x : ℂ) ^ (ρ + 1)) 1
    rwa [hA, norm_one] at this
  have hN0 : 0 < ‖ρ + 1‖ := by linarith
  have hT1 : ‖(Real.log x : ℂ) * ((x : ℂ) ^ (ρ + 1) + 1) / (ρ + 1) ^ 2‖ ≤
      Real.log x * (x * Real.sqrt x + 1) / ‖ρ + 1‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, hLn]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp1 (Real.log_nonneg hx)) (by positivity)
  have hT2 : ‖2 * ((x : ℂ) ^ (ρ + 1) - 1) / (ρ + 1) ^ 3‖ ≤
      2 * (x * Real.sqrt x + 1) / ‖ρ + 1‖ ^ 3 := by
    rw [norm_div, norm_mul, norm_pow, h2n]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm1 (by norm_num)) (by positivity)
  have hfin := real_bound b1 (Real.sqrt_nonneg x) (Real.log_nonneg hx) hx
  rw [norm_mul, norm_inv, hxn]
  refine le_trans ?_ hfin
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hx0.le)
  exact (norm_sub_le _ _).trans (add_le_add hT1 hT2)

/-! ### The kernel itself -/

theorem bsKer_of_lt {x u : ℝ} (h : x < u) : bsKer x u = 0 := by
  unfold bsKer
  simp [not_le.2 h]

theorem bsKer_nonneg {x u : ℝ} (hu : 0 < u) (hx : 0 < x) : 0 ≤ bsKer x u := by
  unfold bsKer
  split_ifs with h
  · have h1 : 1 ≤ x / u := by rw [le_div_iff₀ hu]; linarith
    exact mul_nonneg (div_pos hu hx).le (Real.log_nonneg h1)
  · exact le_rfl

theorem log_mul_bsKer_le {x u : ℝ} (hu : 1 ≤ u) (hux : u ≤ x) :
    Real.log u * bsKer x u ≤ Real.log x / Real.exp 1 := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  rw [show bsKer x u = u / x * Real.log (x / u) from by unfold bsKer; simp [hux]]
  have hq : 0 < x / u := div_pos hx0 hu0
  have h := Real.add_one_le_exp (Real.log (x / u) - 1)
  rw [Real.exp_sub, Real.exp_log hq] at h
  have h1 : u / x * Real.log (x / u) ≤ (Real.exp 1)⁻¹ := by
    have h' : Real.log (x / u) ≤ x / u / Real.exp 1 := by linarith
    calc u / x * Real.log (x / u) ≤ u / x * (x / u / Real.exp 1) :=
          mul_le_mul_of_nonneg_left h' (div_pos hu0 hx0).le
      _ = (Real.exp 1)⁻¹ := by
          field_simp
  have h0 : 0 ≤ u / x * Real.log (x / u) :=
    mul_nonneg (div_pos hu0 hx0).le
      (Real.log_nonneg (by rw [le_div_iff₀ hu0]; linarith))
  calc Real.log u * (u / x * Real.log (x / u)) ≤ Real.log x * (Real.exp 1)⁻¹ :=
        mul_le_mul (Real.log_le_log hu0 hux) h1 h0 (Real.log_nonneg (hu.trans hux))
    _ = Real.log x / Real.exp 1 := (div_eq_mul_inv _ _).symm

end Chebotarev.KB3

#print axioms Chebotarev.KB3.bsInt_formula
#print axioms Chebotarev.KB3.bsInt_one_lower
#print axioms Chebotarev.KB3.bsInt_real_nonneg
#print axioms Chebotarev.KB3.bsInt_zero_le
#print axioms Chebotarev.KB3.bsInt_le_of_le_neg_one
#print axioms Chebotarev.KB3.bsInt_le_of_lt_neg_one
#print axioms Chebotarev.KB3.norm_bsInt_critical
#print axioms Chebotarev.KB3.log_mul_bsKer_le
#print axioms Chebotarev.KB3.bsKer_nonneg
#print axioms Chebotarev.KB3.bsKer_of_lt
