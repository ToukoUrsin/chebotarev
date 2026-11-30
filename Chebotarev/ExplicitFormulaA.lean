/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

open Complex MeasureTheory Set Filter Topology
open scoped Real

/-!
# Abstract explicit formula (via Mathlib's Mellin inversion)

For the test kernel `ker x u = (1 - u/x)^3` (`u ≤ x`), whose Mellin transform is
`Mx x s = 6 x^s / (s (s+1) (s+2) (s+3))`, we integrate the "Hadamard" identity `hid` against
`Mx` on the line `Re s = c > 1`; Mellin inversion and Fubini give `explicit_formula`.
-/

namespace Chebotarev.EFA

/-- Closed form of the Mellin transform of `ker x`. -/
noncomputable def Mx (x : ℝ) (s : ℂ) : ℂ :=
  6 * (x : ℂ) ^ s / (s * (s + 1) * (s + 2) * (s + 3))

lemma measurable_Mx (x : ℝ) : Measurable (Mx x) := by
  unfold Mx
  fun_prop

/-! ### The Mellin transform of the kernel -/

/-- `t ↦ t ^ a` cut off to `(0, 1]`. -/
noncomputable def pw (a : ℂ) : ℝ → ℂ := indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ a)

/-- `(1 - v)^3` on `(0, 1]`, expanded. -/
noncomputable def k1 (v : ℝ) : ℂ := pw 0 v - (3 : ℂ) • pw 1 v + (3 : ℂ) • pw 2 v - pw 3 v

lemma ker_eq_of_pos {x : ℝ} (hx : 0 < x) {u : ℝ} (hu : 0 < u) :
    (ker x u : ℂ) = k1 (x⁻¹ * u) := by
  have hxu : 0 < x⁻¹ * u := by positivity
  by_cases h : u ≤ x
  · have hmem : x⁻¹ * u ∈ Ioc (0 : ℝ) 1 := ⟨hxu, by rw [inv_mul_le_iff₀ hx]; simpa using h⟩
    simp only [ker, h, ↓reduceIte, k1, pw, indicator_of_mem hmem, cpow_zero, cpow_one, smul_eq_mul]
    simp only [cpow_ofNat]
    push_cast
    ring
  · have hmem : x⁻¹ * u ∉ Ioc (0 : ℝ) 1 := fun hm => h (by
      have := hm.2; rwa [inv_mul_le_iff₀ hx, mul_one] at this)
    simp [ker, h, k1, pw, indicator_of_notMem hmem]

lemma hasMellin_k1 {s : ℂ} (hs : 0 < s.re) :
    HasMellin k1 s (1 / (s + 0) - (3 : ℂ) • (1 / (s + 1)) + (3 : ℂ) • (1 / (s + 2)) - 1 / (s + 3)) := by
  have h (a : ℂ) (ha : 0 ≤ a.re) : HasMellin (pw a) s (1 / (s + a)) :=
    hasMellin_cpow_Ioc a (by linarith)
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have A1 := hasMellin_const_smul h1.1 (3 : ℂ)
  have A2 := hasMellin_const_smul h2.1 (3 : ℂ)
  have B1 := hasMellin_sub h0.1 A1.1
  have B2 := hasMellin_add B1.1 A2.1
  have B3 := hasMellin_sub B2.1 h3.1
  rw [B2.2, B1.2, A1.2, A2.2, h0.2, h1.2, h2.2, h3.2] at B3
  exact B3

lemma hasMellin_ker {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun u : ℝ => (ker x u : ℂ)) s (Mx x s) := by
  have hg' := hasMellin_k1 hs
  have hconv : MellinConvergent (fun u : ℝ => k1 (x⁻¹ * u)) s :=
    (MellinConvergent.comp_mul_left (inv_pos.2 hx)).2 hg'.1
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent at hconv ⊢
    refine hconv.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only
    rw [ker_eq_of_pos hx hu]
  · have : mellin (fun u : ℝ => (ker x u : ℂ)) s = mellin (fun u : ℝ => k1 (x⁻¹ * u)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      simp only
      rw [ker_eq_of_pos hx hu]
    rw [this, mellin_comp_mul_left k1 s (inv_pos.2 hx), hg'.2]
    have hpow : (((x⁻¹ : ℝ)) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
      rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
        cpow_neg, inv_inv]
    have s0 : s ≠ 0 := fun h => by simp [h] at hs
    have s1 : s + 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    have s2 : s + 2 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    have s3 : s + 3 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    rw [hpow]
    simp only [smul_eq_mul, add_zero, Mx]
    field_simp
    ring

/-! ### Bounds for `Mx` on a vertical line -/

lemma norm_le_norm_add_real {s : ℂ} (hs : 0 ≤ s.re) {j : ℝ} (hj : 0 ≤ j) : ‖s‖ ≤ ‖s + j‖ := by
  rw [norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

section line
variable {x c : ℝ}

lemma norm_line_sq (c y : ℝ) : ‖(c : ℂ) + y * I‖ ^ 2 = c ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, normSq_add_mul_I]

lemma one_le_norm_line (hc : 1 < c) (y : ℝ) : 1 ≤ ‖(c : ℂ) + y * I‖ :=
  calc (1 : ℝ) ≤ c := hc.le
    _ = ((c : ℂ) + y * I).re := by simp
    _ ≤ _ := re_le_norm _

lemma norm_Mx_le (hx : 0 < x) (hc : 1 < c) (y : ℝ) :
    ‖Mx x (c + y * I)‖ ≤ 6 * x ^ c / ‖(c : ℂ) + y * I‖ ^ 4 := by
  have hN := one_le_norm_line hc y
  set s : ℂ := (c : ℂ) + y * I with hs
  have hre : s.re = c := by simp [hs]
  have h1 := norm_le_norm_add_real (s := s) (by linarith) (j := 1) zero_le_one
  have h2 := norm_le_norm_add_real (s := s) (by linarith) (j := 2) (by norm_num)
  have h3 := norm_le_norm_add_real (s := s) (by linarith) (j := 3) (by norm_num)
  push_cast at h1 h2 h3
  have hnum : ‖(6 : ℂ) * (x : ℂ) ^ s‖ = 6 * x ^ c := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, hre]; simp
  unfold Mx
  rw [norm_div, hnum, norm_mul, norm_mul, norm_mul]
  have hxc : 0 ≤ 6 * x ^ c := by positivity
  have hs0 : 0 < ‖s‖ := by linarith
  apply div_le_div_of_nonneg_left hxc (by positivity)
  calc ‖s‖ ^ 4 = ‖s‖ * ‖s‖ * ‖s‖ * ‖s‖ := by ring
    _ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := by gcongr

lemma Mx_weight_bound (hx : 0 < x) (hc : 1 < c) (y : ℝ) :
    ‖Mx x (c + y * I)‖ * (3 + 2 * ‖(c : ℂ) + y * I‖) ^ 2 ≤ 150 * x ^ c * (1 + y ^ 2)⁻¹ := by
  have h := norm_Mx_le hx hc y
  have hN2 := norm_line_sq c y
  have hN := one_le_norm_line hc y
  set N := ‖(c : ℂ) + y * I‖ with hNdef
  have hN0 : N ≠ 0 := by linarith
  have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  calc ‖Mx x (c + y * I)‖ * (3 + 2 * N) ^ 2 ≤ (6 * x ^ c / N ^ 4) * (25 * N ^ 2) := by
        apply mul_le_mul h _ (by positivity) (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.2 hN) (by linarith : (0 : ℝ) ≤ 21 * N + 9)]
    _ = 150 * x ^ c / N ^ 2 := by field_simp; ring
    _ ≤ 150 * x ^ c * (1 + y ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply inv_anti₀ (by positivity)
        nlinarith

lemma integrable_weight (hx : 0 < x) (hc : 1 < c) :
    Integrable (fun y : ℝ => ‖Mx x (c + y * I)‖ * (3 + 2 * ‖(c : ℂ) + y * I‖) ^ 2) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (150 * x ^ c)) ?_
    (ae_of_all _ fun y => ?_)
  · exact Measurable.aestronglyMeasurable (by have := measurable_Mx x; fun_prop)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact Mx_weight_bound hx hc y

lemma norm_Mx_le_weight (y : ℝ) :
    ‖Mx x (c + y * I)‖ ≤ ‖Mx x (c + y * I)‖ * (3 + 2 * ‖(c : ℂ) + y * I‖) ^ 2 := by
  apply le_mul_of_one_le_right (norm_nonneg _)
  nlinarith [norm_nonneg ((c : ℂ) + y * I)]

lemma integrable_Mx (hx : 0 < x) (hc : 1 < c) : Integrable (fun y : ℝ => Mx x (c + y * I)) :=
  (integrable_weight hx hc).mono'
    (Measurable.aestronglyMeasurable (by have := measurable_Mx x; fun_prop))
    (ae_of_all _ fun y => norm_Mx_le_weight y)

/-! ### Mellin inversion for the kernel -/

lemma continuous_ker (hx : 0 < x) : Continuous (ker x) := by
  show Continuous (fun u : ℝ => if u ≤ x then (1 - u / x) ^ 3 else 0)
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro u hu
  have hu' : u = x := hu
  rw [hu', div_self hx.ne']
  norm_num

lemma inv_formula (hx : 0 < x) (hc : 1 < c) {u : ℝ} (hu : 0 < u) :
    ∫ y : ℝ, (u : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I) = 2 * π * (ker x u : ℂ) := by
  have hre : ∀ y : ℝ, 0 < ((c : ℂ) + y * I).re := fun y => by simp; linarith
  have hM : ∀ y : ℝ, mellin (fun u : ℝ => (ker x u : ℂ)) (c + y * I) = Mx x (c + y * I) :=
    fun y => (hasMellin_ker hx (hre y)).2
  have hconv : MellinConvergent (fun u : ℝ => (ker x u : ℂ)) c :=
    (hasMellin_ker hx (by simp; linarith)).1
  have hVI : VerticalIntegrable (mellin (fun u : ℝ => (ker x u : ℂ))) c := by
    unfold VerticalIntegrable
    simp_rw [hM]
    exact integrable_Mx hx hc
  have hcont : ContinuousAt (fun u : ℝ => (ker x u : ℂ)) u :=
    (continuous_ofReal.comp (continuous_ker hx)).continuousAt
  have := mellinInv_mellin_eq c (fun u : ℝ => (ker x u : ℂ)) hu hconv hVI hcont
  unfold mellinInv at this
  simp_rw [hM, smul_eq_mul] at this
  rw [← this, real_smul]
  generalize (∫ y : ℝ, (u : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I)) = J
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel h2π, one_mul]

end line

/-! ### The integral `∫_1^∞ u^(-z-1) log u du = 1/z^2` -/

lemma integrableOn_cpow_log {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ)) (Ioi 1) := by
  have hr : 0 < z.re / 2 := by linarith
  have hg : IntegrableOn (fun u : ℝ => u ^ (-(z.re / 2) - 1) / (z.re / 2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).div_const _
  refine Integrable.mono' hg (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  have hu0 : 0 < u := lt_trans one_pos hu
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu0, norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (le_of_lt hu))]
  have hlog := Real.log_le_rpow_div hu0.le hr
  have hre : (-z - 1).re = -z.re - 1 := by simp
  rw [hre]
  calc u ^ (-z.re - 1) * Real.log u ≤ u ^ (-z.re - 1) * (u ^ (z.re / 2) / (z.re / 2)) := by gcongr
    _ = u ^ (-(z.re / 2) - 1) / (z.re / 2) := by
      rw [← mul_div_assoc, ← Real.rpow_add hu0]; congr 2; ring

lemma integral_cpow_log {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ) = 1 / z ^ 2 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set f : ℝ → ℂ := fun u => -((u : ℂ) ^ (-z) / z) * (Real.log u : ℂ) - (u : ℂ) ^ (-z) / z ^ 2 with hf
  have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt f ((u : ℂ) ^ (-z - 1) * (Real.log u : ℂ)) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le one_pos hu
    have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-z)) (-z * (u : ℂ) ^ (-z - 1)) u :=
      hasDerivAt_ofReal_cpow_const hu0.ne' (neg_ne_zero.2 hz0)
    have h2 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      (Real.hasDerivAt_log hu0.ne').ofReal_comp
    have h3 := ((h1.div_const z).neg.mul h2).sub (h1.div_const (z ^ 2))
    convert h3 using 1
    simp only [Pi.neg_apply]
    have : (u : ℂ) ^ (-z) = (u : ℂ) ^ (-z - 1) * u := by
      rw [cpow_sub _ _ huc, cpow_one]; field_simp
    rw [this]
    push_cast
    field_simp
    ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    have t1 : Tendsto (fun u : ℝ => (u : ℂ) ^ (-z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_rpow_neg_atTop hz).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with u hu
      rw [norm_cpow_eq_rpow_re_of_pos hu, neg_re]
    have t2 : Tendsto (fun u : ℝ => (u : ℂ) ^ (-z) * (Real.log u : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine ((isLittleO_log_rpow_atTop hz).tendsto_div_nhds_zero).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with u hu
      have hu0 : 0 < u := by linarith
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu0, neg_re, norm_real,
        Real.norm_of_nonneg (Real.log_nonneg hu), Real.rpow_neg hu0.le]
      field_simp
    have hfe : f = fun u : ℝ => -(((u : ℂ) ^ (-z) * (Real.log u : ℂ)) / z) - (u : ℂ) ^ (-z) / z ^ 2 := by
      funext u; simp only [hf]; ring
    rw [hfe]
    simpa using ((t2.div_const z).neg).sub (t1.div_const (z ^ 2))
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_cpow_log hz) hlim
  rw [this]
  simp [hf]

/-! ### Step (iii): the transform of `1/(s-ω)^2` -/

section line
variable {x c : ℝ}

lemma integrable_Mx_div_sq (hx : 0 < x) (hc : 1 < c) {ω : ℂ} (hω : ω.re < c) :
    Integrable (fun y : ℝ => Mx x (c + y * I) / ((c + y * I) - ω) ^ 2) := by
  have hd : 0 < c - ω.re := by linarith
  refine Integrable.mono' ((integrable_Mx hx hc).norm.div_const ((c - ω.re) ^ 2))
    (Measurable.aestronglyMeasurable (by have := measurable_Mx x; fun_prop))
    (ae_of_all _ fun y => ?_)
  rw [norm_div, norm_pow]
  have : c - ω.re ≤ ‖(c : ℂ) + y * I - ω‖ :=
    calc c - ω.re = ((c : ℂ) + y * I - ω).re := by simp
      _ ≤ _ := re_le_norm _
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hd 2) (pow_le_pow_left₀ hd.le this 2)

lemma integral_Mx_div_sq (hx : 1 < x) (hc : 1 < c) {ω : ℂ} (hω : ω.re < c) :
    ∫ y : ℝ, Mx x (c + y * I) / ((c + y * I) - ω) ^ 2 = 2 * π * kerInt x ω := by
  have hx0 : 0 < x := by linarith
  let H : ℝ → ℝ → ℂ := fun y u =>
    Mx x (c + y * I) * ((u : ℂ) ^ (-((c + y * I) - ω) - 1) * (Real.log u : ℂ))
  have hre : ∀ y : ℝ, 0 < (((c : ℂ) + y * I) - ω).re := fun y => by simp; linarith
  have step1 : ∀ y : ℝ,
      ∫ u in Ioi (1 : ℝ), H y u = Mx x (c + y * I) / ((c + y * I) - ω) ^ 2 := by
    intro y
    simp only [H]
    rw [MeasureTheory.integral_const_mul, integral_cpow_log (hre y)]
    ring
  have hint : Integrable (Function.uncurry H)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    have hf : Integrable (fun y : ℝ => ‖Mx x (c + y * I)‖) := (integrable_Mx hx0 hc).norm
    have hg : Integrable
        (fun u : ℝ => ‖(u : ℂ) ^ (-((c - ω.re : ℝ) : ℂ) - 1) * (Real.log u : ℂ)‖)
        (volume.restrict (Ioi (1 : ℝ))) :=
      (integrableOn_cpow_log (z := ((c - ω.re : ℝ) : ℂ)) (by simpa using hω)).norm
    refine Integrable.mono' (hf.mul_prod hg) (Measurable.aestronglyMeasurable ?_) ?_
    · have := measurable_Mx x
      simp only [H, Function.uncurry_def]
      fun_prop
    · have hμ : (volume : Measure ℝ).prod (volume.restrict (Ioi (1 : ℝ))) =
          ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioi 1) := by
        have := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          univ (Ioi (1 : ℝ))
        simpa using this
      rw [hμ]
      refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).2
        (Eventually.of_forall fun z hz => ?_)
      have hu : 1 < z.2 := hz.2
      have hu0 : 0 < z.2 := by linarith
      simp only [Function.uncurry, H]
      rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu0,
        norm_cpow_eq_rpow_re_of_pos hu0]
      apply le_of_eq
      congr 3
      simp
  calc ∫ y : ℝ, Mx x (c + y * I) / ((c + y * I) - ω) ^ 2
      = ∫ y : ℝ, ∫ u in Ioi (1 : ℝ), H y u := by simp_rw [step1]
    _ = ∫ u in Ioi (1 : ℝ), ∫ y : ℝ, H y u := integral_integral_swap hint
    _ = ∫ u in Ioi (1 : ℝ),
          (2 * π : ℂ) * ((u : ℂ) ^ (ω - 1) * ((Real.log u * ker x u : ℝ) : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
        have hu0 : 0 < u := lt_trans one_pos hu
        have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
        have hH : ∀ y : ℝ, H y u = ((u : ℂ) ^ (ω - 1) * (Real.log u : ℂ)) *
            ((u : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I)) := by
          intro y
          simp only [H]
          rw [show -((c : ℂ) + y * I - ω) - 1 = (ω - 1) + -((c : ℂ) + y * I) by ring,
            cpow_add _ _ huc]
          ring
        simp only [hH]
        rw [MeasureTheory.integral_const_mul, inv_formula hx0 hc hu0]
        push_cast
        ring
    _ = 2 * π * ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (ω - 1) * ((Real.log u * ker x u : ℝ) : ℂ) :=
        MeasureTheory.integral_const_mul _ _
    _ = 2 * π * kerInt x ω := by
        congr 1
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (show Ioc (1 : ℝ) x ⊆ Ioi 1 from Ioc_subset_Ioi_self) ?_]
        · unfold kerInt
          rw [intervalIntegral.integral_of_le hx.le]
          refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
          simp [ker, hu.2]
        · intro u hu
          have : ¬ u ≤ x := fun h => hu.2 ⟨hu.1, h⟩
          simp [ker, this]

/-! ### Termwise bounds -/

lemma E_bound {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (y : ℝ) :
    ‖(a : ℂ) * ((t : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))‖ ≤
      a * t ^ (-c) * (‖Mx x (c + y * I)‖ * (3 + 2 * ‖(c : ℂ) + y * I‖) ^ 2) := by
  have h1 : 0 ≤ a * t ^ (-c) := by positivity
  have h2 := mul_le_mul_of_nonneg_left (norm_Mx_le_weight (x := x) (c := c) y) h1
  have hre : (-((c : ℂ) + y * I)).re = -c := by simp
  calc ‖(a : ℂ) * ((t : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))‖
      = a * t ^ (-c) * ‖Mx x (c + y * I)‖ := by
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ha,
          norm_cpow_eq_rpow_re_of_pos ht, hre]
        ring
    _ ≤ _ := h2

lemma F_bound (hc : 1 < c) {mρ : ℝ} (hm : 0 ≤ mρ) {ρ : ℂ}
    (hρ : mρ ≠ 0 → ρ.re ≤ 1 / 2) (y : ℝ) :
    ‖(mρ : ℂ) * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2)‖ ≤
      mρ / (1 + ‖ρ‖) ^ 2 * (‖Mx x (c + y * I)‖ * (3 + 2 * ‖(c : ℂ) + y * I‖) ^ 2) := by
  by_cases h0 : mρ = 0
  · simp [h0]
  have hre := hρ h0
  set sv : ℂ := (c : ℂ) + y * I with hsv
  have hd : 1 / 2 ≤ ‖sv - ρ‖ :=
    calc (1 : ℝ) / 2 ≤ c - ρ.re := by linarith
      _ = (sv - ρ).re := by simp [hsv]
      _ ≤ _ := re_le_norm _
  have hR : ‖ρ‖ ≤ ‖sv‖ + ‖sv - ρ‖ :=
    calc ‖ρ‖ = ‖sv - (sv - ρ)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hN := norm_nonneg sv
  have key : 1 + ‖ρ‖ ≤ (3 + 2 * ‖sv‖) * ‖sv - ρ‖ := by
    nlinarith [mul_nonneg hN (sub_nonneg.2 hd)]
  rw [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hm]
  have hdpos : 0 < ‖sv - ρ‖ := by linarith
  have hRpos : 0 < 1 + ‖ρ‖ := by positivity
  rw [show mρ * (‖Mx x sv‖ / ‖sv - ρ‖ ^ 2) = mρ * ‖Mx x sv‖ / ‖sv - ρ‖ ^ 2 by ring,
    show mρ / (1 + ‖ρ‖) ^ 2 * (‖Mx x sv‖ * (3 + 2 * ‖sv‖) ^ 2) =
      mρ * ‖Mx x sv‖ * (3 + 2 * ‖sv‖) ^ 2 / (1 + ‖ρ‖) ^ 2 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : (1 + ‖ρ‖) ^ 2 ≤ ((3 + 2 * ‖sv‖) * ‖sv - ρ‖) ^ 2 := pow_le_pow_left₀ hRpos.le key 2
  have hMm : 0 ≤ mρ * ‖Mx x sv‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq hMm]

end line

/-! ### Sum/integral interchange over an arbitrary index type -/

lemma hasSum_integral_of_bound {ι : Type*} {G : ι → ℝ → ℂ} {b : ι → ℝ} {w : ℝ → ℝ}
    (hb : Summable b) (hw : Integrable w) (hmeas : ∀ j, AEStronglyMeasurable (G j))
    (hbound : ∀ j y, ‖G j y‖ ≤ b j * w y) :
    HasSum (fun j => ∫ y, G j y) (∫ y, ∑' j, G j y) := by
  set S : Set ι := Function.support b with hS
  have hSc : S.Countable := hb.countable_support
  have : Countable S := hSc.to_subtype
  have h0 : ∀ j, j ∉ S → ∀ y, G j y = 0 := by
    intro j hj y
    have hbj : b j = 0 := by simpa [hS] using hj
    have := hbound j y
    rw [hbj, zero_mul] at this
    exact norm_le_zero_iff.1 this
  have hint : ∀ j, Integrable (G j) := fun j =>
    (hw.const_mul (b j)).mono' (hmeas j) (ae_of_all _ (hbound j))
  have hsum : Summable (fun j => ∫ y, ‖G j y‖) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _)
      (fun j => ?_) (hb.mul_right (∫ y, w y))
    calc ∫ y, ‖G j y‖ ≤ ∫ y, b j * w y :=
          integral_mono (hint j).norm (hw.const_mul _) (hbound j)
      _ = b j * ∫ y, w y := MeasureTheory.integral_const_mul _ _
  have h := hasSum_integral_of_summable_integral_norm (F := fun j : S => G j)
    (fun j => hint j) (hsum.comp_injective Subtype.val_injective)
  have e : ∀ y, ∑' j : S, G j y = ∑' j, G j y := fun y =>
    tsum_subtype_eq_of_support_subset (f := fun j => G j y) (fun j hj => by
      by_contra hn; exact hj (h0 j hn y))
  simp_rw [e] at h
  refine (hasSum_subtype_iff_of_support_subset (f := fun j => ∫ y, G j y) (s := S) ?_).1 h
  intro j hj
  by_contra hn
  apply hj
  show ∫ y, G j y = 0
  simp [h0 j hn]

/-- Two families whose pointwise sums add up to `R`: the integrals add up to `∫ R`. -/
lemma hasSum_integral_sum {ι κ : Type*} {E : ι → ℝ → ℂ} {F : κ → ℝ → ℂ} {bE : ι → ℝ}
    {bF : κ → ℝ} {w : ℝ → ℝ} {R : ℝ → ℂ}
    (hbE : Summable bE) (hbF : Summable bF) (hw : Integrable w)
    (hmE : ∀ i, AEStronglyMeasurable (E i)) (hmF : ∀ k, AEStronglyMeasurable (F k))
    (hE : ∀ i y, ‖E i y‖ ≤ bE i * w y) (hF : ∀ k y, ‖F k y‖ ≤ bF k * w y)
    (hpt : ∀ y, ∃ T, HasSum (fun i => E i y) T ∧ HasSum (fun k => F k y) (R y - T)) :
    Summable (fun i => ∫ y, E i y) ∧ Summable (fun k => ∫ y, F k y) ∧
      (∑' i, ∫ y, E i y) + (∑' k, ∫ y, F k y) = ∫ y, R y := by
  have hb : Summable (Sum.elim bE bF) := Summable.sum _ hbE hbF
  have H : HasSum (fun j : ι ⊕ κ => ∫ y, Sum.elim E F j y) (∫ y, ∑' j, Sum.elim E F j y) := by
    refine hasSum_integral_of_bound (G := fun j : ι ⊕ κ => Sum.elim E F j)
      (b := Sum.elim bE bF) hb hw ?_ ?_
    · rintro (i | k)
      · exact hmE i
      · exact hmF k
    · rintro (i | k) y
      · exact hE i y
      · exact hF k y
  have hval : ∀ y, ∑' j, Sum.elim E F j y = R y := by
    intro y
    obtain ⟨T, h1, h2⟩ := hpt y
    have := (HasSum.sum (f := fun j => Sum.elim E F j y) h1 h2).tsum_eq
    rw [this]
    ring
  simp_rw [hval] at H
  have S1 : Summable (fun i => ∫ y, E i y) := by
    have := H.summable.comp_injective Sum.inl_injective
    simpa [Function.comp_def] using this
  have S2 : Summable (fun k => ∫ y, F k y) := by
    have := H.summable.comp_injective Sum.inr_injective
    simpa [Function.comp_def] using this
  have h1 : HasSum ((fun j : ι ⊕ κ => ∫ y, Sum.elim E F j y) ∘ Sum.inl) (∑' i, ∫ y, E i y) := by
    simpa [Function.comp_def] using S1.hasSum
  have h2 : HasSum ((fun j : ι ⊕ κ => ∫ y, Sum.elim E F j y) ∘ Sum.inr) (∑' k, ∫ y, F k y) := by
    simpa [Function.comp_def] using S2.hasSum
  exact ⟨S1, S2, (h1.sum h2).unique H⟩

/-! ### The explicit formula -/

lemma measurable_E (x c a t : ℝ) :
    Measurable (fun y : ℝ => (a : ℂ) * ((t : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))) := by
  have := measurable_Mx x
  fun_prop

lemma measurable_F (x c mρ : ℝ) (ρ : ℂ) :
    Measurable (fun y : ℝ => (mρ : ℂ) * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2)) := by
  have := measurable_Mx x
  fun_prop

lemma pointwise_sums {ι : Type*} (t a : ι → ℝ) (m : ℂ → ℝ)
    (ht0 : ∀ i, 0 < t i) (ha : ∀ i, 0 ≤ a i)
    {c : ℝ} (hasum : Summable (fun i ↦ a i * t i ^ (-c)))
    (hid : ∀ s : ℂ, s.re = c → HasSum (fun ρ : ℂ ↦ (m ρ : ℂ) / (s - ρ) ^ 2)
        (1 / s ^ 2 + 1 / (s - 1) ^ 2 - ∑' i, (a i : ℂ) * (t i : ℂ) ^ (-s)))
    (x y : ℝ) :
    ∃ T, HasSum (fun i => (a i : ℂ) * ((t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))) T ∧
      HasSum (fun ρ : ℂ => (m ρ : ℂ) * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2))
        (Mx x (c + y * I) / ((c + y * I) - (0 : ℂ)) ^ 2 +
          Mx x (c + y * I) / ((c + y * I) - (1 : ℂ)) ^ 2 - T) := by
  have hsre : ((c : ℂ) + y * I).re = c := by simp
  have hEs : Summable (fun i => (a i : ℂ) * (t i : ℂ) ^ (-((c : ℂ) + y * I))) := by
    refine Summable.of_norm ?_
    refine hasum.congr (fun i => ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (ha i),
      norm_cpow_eq_rpow_re_of_pos (ht0 i), neg_re, hsre]
  refine ⟨(∑' i, (a i : ℂ) * (t i : ℂ) ^ (-((c : ℂ) + y * I))) * Mx x (c + y * I), ?_, ?_⟩
  · have e : (fun i => (a i : ℂ) * ((t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))) =
        fun i => (a i : ℂ) * (t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I) := by
      funext i; ring
    rw [e]
    exact hEs.hasSum.mul_right _
  · have e : (fun ρ : ℂ => (m ρ : ℂ) * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2)) =
        fun ρ : ℂ => Mx x (c + y * I) * ((m ρ : ℂ) / (((c : ℂ) + y * I) - ρ) ^ 2) := by
      funext ρ; ring
    have e2 : Mx x (c + y * I) / ((c + y * I) - (0 : ℂ)) ^ 2 +
          Mx x (c + y * I) / ((c + y * I) - (1 : ℂ)) ^ 2 -
          (∑' i, (a i : ℂ) * (t i : ℂ) ^ (-((c : ℂ) + y * I))) * Mx x (c + y * I) =
        Mx x (c + y * I) * (1 / ((c : ℂ) + y * I) ^ 2 + 1 / (((c : ℂ) + y * I) - 1) ^ 2 -
          ∑' i, (a i : ℂ) * (t i : ℂ) ^ (-((c : ℂ) + y * I))) := by
      rw [sub_zero]; ring
    rw [e, e2]
    exact (hid _ hsre).mul_left _

open Chebotarev in
theorem explicit_formula {ι : Type*} (t a : ι → ℝ) (m : ℂ → ℝ)
    (ht : ∀ i, 1 ≤ t i) (ha : ∀ i, 0 ≤ a i) (hm : ∀ ρ, 0 ≤ m ρ)
    (hmre : ∀ ρ, m ρ ≠ 0 → ρ.re ≤ 1 / 2)
    (hmsum : Summable (fun ρ : ℂ ↦ m ρ / (1 + ‖ρ‖) ^ 2))
    {c : ℝ} (hc : 1 < c) (hasum : Summable (fun i ↦ a i * t i ^ (-c)))
    (hid : ∀ s : ℂ, s.re = c → HasSum (fun ρ : ℂ ↦ (m ρ : ℂ) / (s - ρ) ^ 2)
        (1 / s ^ 2 + 1 / (s - 1) ^ 2 - ∑' i, (a i : ℂ) * (t i : ℂ) ^ (-s)))
    {x : ℝ} (hx : 1 < x) :
    Summable (fun ρ : ℂ ↦ (m ρ : ℂ) * kerInt x ρ) ∧
    Summable (fun i ↦ a i * ker x (t i)) ∧
    ((∑' i, a i * ker x (t i) : ℝ) : ℂ) =
      kerInt x 1 + kerInt x 0 - ∑' ρ : ℂ, (m ρ : ℂ) * kerInt x ρ := by
  have hx0 : 0 < x := by linarith
  have ht0 : ∀ i, 0 < t i := fun i => lt_of_lt_of_le one_pos (ht i)
  obtain ⟨S1, S2, hsumeq⟩ := hasSum_integral_sum
    (E := fun i y => (a i : ℂ) * ((t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I)))
    (F := fun (ρ : ℂ) y => (m ρ : ℂ) * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2))
    (R := fun y => Mx x (c + y * I) / ((c + y * I) - (0 : ℂ)) ^ 2 +
          Mx x (c + y * I) / ((c + y * I) - (1 : ℂ)) ^ 2)
    hasum hmsum (integrable_weight hx0 hc)
    (fun i => (measurable_E x c (a i) (t i)).aestronglyMeasurable)
    (fun ρ => (measurable_F x c (m ρ) ρ).aestronglyMeasurable)
    (fun i y => E_bound (ha i) (ht0 i) y)
    (fun ρ y => F_bound hc (hm ρ) (hmre ρ) y)
    (fun y => pointwise_sums t a m ht0 ha hasum hid x y)
  have hE2 : ∀ i, ∫ y : ℝ, (a i : ℂ) * ((t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I)) =
      2 * π * ((a i * ker x (t i) : ℝ) : ℂ) := by
    intro i
    rw [MeasureTheory.integral_const_mul, inv_formula hx0 hc (ht0 i)]
    push_cast
    ring
  have hF2 : ∀ ρ : ℂ, ∫ y : ℝ, (m ρ : ℂ) * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2) =
      2 * π * ((m ρ : ℂ) * kerInt x ρ) := by
    intro ρ
    rw [MeasureTheory.integral_const_mul]
    by_cases h0 : m ρ = 0
    · simp [h0]
    · rw [integral_Mx_div_sq hx hc (by linarith [hmre ρ h0])]
      ring
  have hval : ∫ y : ℝ, (Mx x (c + y * I) / ((c + y * I) - (0 : ℂ)) ^ 2 +
      Mx x (c + y * I) / ((c + y * I) - (1 : ℂ)) ^ 2) =
      2 * π * kerInt x 0 + 2 * π * kerInt x 1 := by
    rw [integral_add (integrable_Mx_div_sq hx0 hc (by simp; linarith))
      (integrable_Mx_div_sq hx0 hc (by simp; linarith)),
      integral_Mx_div_sq hx hc (by simp; linarith), integral_Mx_div_sq hx hc (by simp; linarith)]
  simp_rw [hE2] at S1 hsumeq
  simp_rw [hF2] at S2 hsumeq
  rw [hval] at hsumeq
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have S1' : Summable (fun i => ((a i * ker x (t i) : ℝ) : ℂ)) := (summable_mul_left_iff h2π).1 S1
  have S2' : Summable (fun ρ : ℂ => (m ρ : ℂ) * kerInt x ρ) := (summable_mul_left_iff h2π).1 S2
  refine ⟨S2', Complex.summable_ofReal.1 S1', ?_⟩
  rw [tsum_mul_left, tsum_mul_left, ← mul_add, ← mul_add] at hsumeq
  have := mul_left_cancel₀ h2π hsumeq
  rw [Complex.ofReal_tsum]
  linear_combination this

end Chebotarev.EFA

#print axioms Chebotarev.EFA.explicit_formula
