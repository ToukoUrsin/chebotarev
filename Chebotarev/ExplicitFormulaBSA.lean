/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.Defs3
import Chebotarev.ExplicitFormulaA

open Complex MeasureTheory Set Filter Topology
open scoped Real

/-!
# Abstract explicit formula for the Bach–Sorenson kernel

For the kernel `bsKer x u = (u/x) log (x/u)` (`u ≤ x`), whose Mellin transform is
`Mx x s = x^s / (s+1)^2`, we integrate the "Hadamard" identity `hid` against `Mx` on the line
`Re s = c > 1`; Mellin inversion and Fubini give `explicit_formula_bs`.  Since `Mx` only decays
like `|s|^(-2)`, the exchange of the zero sum with the line integral uses the pointwise bound
`1/(|s+1|^2 |s-ρ|^2) ≤ (2/|s+1|^2 + 8/|s-ρ|^2) / (1+|ρ|)^2`, whose right side has an integral over
the line bounded independently of `ρ`.
-/

namespace Chebotarev.EF3A

open Chebotarev.EFA (integrableOn_cpow_log integral_cpow_log norm_line_sq norm_le_norm_add_real)

/-- Closed form of the Mellin transform of `bsKer x`. -/
noncomputable def Mx (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s / (s + 1) ^ 2

lemma measurable_Mx (x : ℝ) : Measurable (Mx x) := by
  unfold Mx
  fun_prop

/-! ### The Mellin transform of the kernel -/

/-- `w ↦ w⁻¹ log w` cut off to `(1, ∞)`. -/
noncomputable def g : ℝ → ℂ := indicator (Ioi 1) (fun w : ℝ => (w : ℂ)⁻¹ * (Real.log w : ℂ))

/-- `v ↦ v log (1/v)` on `(0, 1)`. -/
noncomputable def k1 (v : ℝ) : ℂ := g v⁻¹

lemma bsKer_eq_of_pos {x : ℝ} (hx : 0 < x) {u : ℝ} (hu : 0 < u) :
    (bsKer x u : ℂ) = k1 (x⁻¹ * u) := by
  have hinv : (x⁻¹ * u)⁻¹ = x / u := by
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  unfold k1 g
  rw [hinv]
  rcases lt_trichotomy u x with h | h | h
  · have hmem : x / u ∈ Ioi (1 : ℝ) := by rw [mem_Ioi, lt_div_iff₀ hu]; linarith
    rw [indicator_of_mem hmem]
    simp only [bsKer, h.le, ↓reduceIte, ofReal_mul, ofReal_div, inv_div]
  · subst h
    have hmem : u / u ∉ Ioi (1 : ℝ) := by rw [div_self hu.ne']; simp
    rw [indicator_of_notMem hmem]
    simp [bsKer, div_self hu.ne']
  · have hmem : x / u ∉ Ioi (1 : ℝ) := by rw [mem_Ioi, not_lt, div_le_one hu]; exact h.le
    rw [indicator_of_notMem hmem]
    simp [bsKer, not_le.2 h]

lemma g_smul (s : ℂ) (w : ℝ) :
    (w : ℂ) ^ (-s - 1) • g w =
      indicator (Ioi (1 : ℝ)) (fun w : ℝ => (w : ℂ) ^ (-(s + 1) - 1) * (Real.log w : ℂ)) w := by
  unfold g
  by_cases h : w ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul]
    have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 (by have := mem_Ioi.1 h; linarith)
    have e : (w : ℂ) ^ (-(s + 1) - 1) = (w : ℂ) ^ (-s - 1) * (w : ℂ)⁻¹ := by
      rw [show -(s + 1) - 1 = (-s - 1) + (-1) by ring, cpow_add _ _ hw0, cpow_neg_one]
    rw [e]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]

lemma hasMellin_g {s : ℂ} (hs : -1 < s.re) : HasMellin g (-s) (1 / (s + 1) ^ 2) := by
  have hz : 0 < (s + 1).re := by simp; linarith
  have hI := integrableOn_cpow_log hz
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent
    simp_rw [g_smul]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hI).integrableOn
  · unfold mellin
    simp_rw [g_smul]
    rw [setIntegral_indicator measurableSet_Ioi,
      show Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 from inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
      integral_cpow_log hz]

lemma hasMellin_k1 {s : ℂ} (hs : -1 < s.re) : HasMellin k1 s (1 / (s + 1) ^ 2) := by
  have h := hasMellin_g hs
  refine ⟨?_, ?_⟩
  · have h1 : MellinConvergent g (s / ((-1 : ℝ) : ℂ)) := by
      have e : s / ((-1 : ℝ) : ℂ) = -s := by push_cast; ring
      rw [e]; exact h.1
    have := (MellinConvergent.comp_rpow (f := g) (s := s) (a := -1) (by norm_num)).2 h1
    show MellinConvergent (fun v : ℝ => g v⁻¹) s
    simp_rw [← Real.rpow_neg_one]
    exact this
  · show mellin (fun v : ℝ => g v⁻¹) s = _
    rw [mellin_comp_inv, h.2]

lemma hasMellin_bsKer {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    HasMellin (fun u : ℝ => (bsKer x u : ℂ)) s (Mx x s) := by
  have hg' := hasMellin_k1 hs
  have hconv : MellinConvergent (fun u : ℝ => k1 (x⁻¹ * u)) s :=
    (MellinConvergent.comp_mul_left (inv_pos.2 hx)).2 hg'.1
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent at hconv ⊢
    refine hconv.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only
    rw [bsKer_eq_of_pos hx hu]
  · have : mellin (fun u : ℝ => (bsKer x u : ℂ)) s = mellin (fun u : ℝ => k1 (x⁻¹ * u)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      simp only
      rw [bsKer_eq_of_pos hx hu]
    rw [this, mellin_comp_mul_left k1 s (inv_pos.2 hx), hg'.2]
    have hpow : (((x⁻¹ : ℝ)) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
      rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
        cpow_neg, inv_inv]
    rw [hpow]
    simp only [smul_eq_mul, Mx]
    ring

/-! ### Bounds for `Mx` on a vertical line -/

section line
variable {x c : ℝ}

lemma norm_Mx (hx : 0 < x) (s : ℂ) : ‖Mx x s‖ = x ^ s.re / ‖s + 1‖ ^ 2 := by
  unfold Mx
  rw [norm_div, norm_pow, norm_cpow_eq_rpow_re_of_pos hx]

lemma norm_add_one_sq (c y : ℝ) : ‖(c : ℂ) + y * I + 1‖ ^ 2 = (c + 1) ^ 2 + y ^ 2 := by
  have : (c : ℂ) + y * I + 1 = ((c + 1 : ℝ) : ℂ) + y * I := by push_cast; ring
  rw [this, norm_line_sq]

lemma norm_Mx_le (hx : 0 < x) (hc : 1 < c) (y : ℝ) :
    ‖Mx x (c + y * I)‖ ≤ x ^ c * (1 + y ^ 2)⁻¹ := by
  have hre : ((c : ℂ) + y * I).re = c := by simp
  rw [norm_Mx hx, norm_add_one_sq, div_eq_mul_inv, hre]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hx c).le
  apply inv_anti₀ (by positivity)
  nlinarith

lemma integrable_Mx (hx : 0 < x) (hc : 1 < c) : Integrable (fun y : ℝ => Mx x (c + y * I)) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (x ^ c))
    (Measurable.aestronglyMeasurable (by have := measurable_Mx x; fun_prop))
    (ae_of_all _ fun y => norm_Mx_le hx hc y)

/-! ### Mellin inversion for the kernel -/

lemma continuousAt_bsKer (hx : 0 < x) {u : ℝ} (hu : 0 < u) : ContinuousAt (bsKer x) u := by
  have h1 : ContinuousAt (fun u : ℝ => u / x * max (Real.log (x / u)) 0) u := by
    have h2 : ContinuousAt (fun u : ℝ => Real.log (x / u)) u :=
      ContinuousAt.log (continuousAt_const.div continuousAt_id hu.ne') (div_pos hx hu).ne'
    exact (continuousAt_id.div_const x).mul (h2.max continuousAt_const)
  refine h1.congr ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  have hv0 : 0 < v := hv
  unfold bsKer
  split_ifs with h
  · rw [max_eq_left (Real.log_nonneg (by rw [le_div_iff₀ hv0]; linarith))]
  · rw [max_eq_right (Real.log_nonpos (div_pos hx hv0).le (by rw [div_le_one hv0]; linarith))]
    simp

lemma inv_formula (hx : 0 < x) (hc : 1 < c) {u : ℝ} (hu : 0 < u) :
    ∫ y : ℝ, (u : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I) = 2 * π * (bsKer x u : ℂ) := by
  have hre : ∀ y : ℝ, -1 < ((c : ℂ) + y * I).re := fun y => by simp; linarith
  have hM : ∀ y : ℝ, mellin (fun u : ℝ => (bsKer x u : ℂ)) (c + y * I) = Mx x (c + y * I) :=
    fun y => (hasMellin_bsKer hx (hre y)).2
  have hconv : MellinConvergent (fun u : ℝ => (bsKer x u : ℂ)) c :=
    (hasMellin_bsKer hx (by simp; linarith)).1
  have hVI : VerticalIntegrable (mellin (fun u : ℝ => (bsKer x u : ℂ))) c := by
    unfold VerticalIntegrable
    simp_rw [hM]
    exact integrable_Mx hx hc
  have hcont : ContinuousAt (fun u : ℝ => (bsKer x u : ℂ)) u :=
    continuous_ofReal.continuousAt.comp (continuousAt_bsKer hx hu)
  have := mellinInv_mellin_eq c (fun u : ℝ => (bsKer x u : ℂ)) hu hconv hVI hcont
  unfold mellinInv at this
  simp_rw [hM, smul_eq_mul] at this
  rw [← this, real_smul]
  generalize (∫ y : ℝ, (u : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I)) = J
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel h2π, one_mul]

/-! ### The transform of `1/(s-ω)^2` -/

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
    ∫ y : ℝ, Mx x (c + y * I) / ((c + y * I) - ω) ^ 2 = 2 * π * bsInt x ω := by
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
          (2 * π : ℂ) * ((u : ℂ) ^ (ω - 1) * ((Real.log u * bsKer x u : ℝ) : ℂ)) := by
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
    _ = 2 * π * ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (ω - 1) * ((Real.log u * bsKer x u : ℝ) : ℂ) :=
        MeasureTheory.integral_const_mul _ _
    _ = 2 * π * bsInt x ω := by
        congr 1
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (show Ioc (1 : ℝ) x ⊆ Ioi 1 from Ioc_subset_Ioi_self) ?_]
        · unfold bsInt
          rw [intervalIntegral.integral_of_le hx.le]
          refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
          simp [bsKer, hu.2]
        · intro u hu
          have : ¬ u ≤ x := fun h => hu.2 ⟨hu.1, h⟩
          simp [bsKer, this]

/-! ### Termwise bounds -/

/-- The dominating weight on the line: its integral does not depend on `γ`. -/
noncomputable def wt (x c γ y : ℝ) : ℝ :=
  x ^ c * (2 * (1 + y ^ 2)⁻¹ + 32 * (1 + (y - γ) ^ 2)⁻¹)

lemma integrable_shift (γ : ℝ) : Integrable (fun y : ℝ => (1 + (y - γ) ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.comp_sub_right γ

lemma wt_integrable (x c γ : ℝ) : Integrable (wt x c γ) := by
  show Integrable (fun y : ℝ => x ^ c * (2 * (1 + y ^ 2)⁻¹ + 32 * (1 + (y - γ) ^ 2)⁻¹))
  exact ((integrable_inv_one_add_sq.const_mul 2).add ((integrable_shift γ).const_mul 32)).const_mul _

lemma wt_integral (x c γ : ℝ) : ∫ y, wt x c γ y = x ^ c * (34 * π) := by
  show ∫ y : ℝ, x ^ c * (2 * (1 + y ^ 2)⁻¹ + 32 * (1 + (y - γ) ^ 2)⁻¹) = _
  rw [MeasureTheory.integral_const_mul,
    integral_add (integrable_inv_one_add_sq.const_mul 2) ((integrable_shift γ).const_mul 32),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ => (1 + y ^ 2)⁻¹) γ, integral_univ_inv_one_add_sq]
  ring

lemma E_bound (hx : 0 < x) (hc : 1 < c) (a : ℂ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ‖a * ((t : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))‖ ≤
      ‖a‖ * t ^ (-c) * wt x c 0 y := by
  have hre : (-((c : ℂ) + y * I)).re = -c := by simp
  have h1 := norm_Mx_le hx hc y
  have hi : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
  have hxc := (Real.rpow_pos_of_pos hx c).le
  have h2 : x ^ c * (1 + y ^ 2)⁻¹ ≤ wt x c 0 y := by
    unfold wt
    rw [sub_zero]
    nlinarith [mul_nonneg hxc hi]
  have h3 : 0 ≤ ‖a‖ * t ^ (-c) := by positivity
  calc ‖a * ((t : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))‖
      = ‖a‖ * t ^ (-c) * ‖Mx x (c + y * I)‖ := by
        rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, hre]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) h3

lemma F_bound (hx : 0 < x) (hc : 1 < c) (mρ : ℂ) {ρ : ℂ}
    (hρ : mρ ≠ 0 → ρ.re ≤ 1 / 2) (y : ℝ) :
    ‖mρ * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2)‖ ≤
      ‖mρ‖ / (1 + ‖ρ‖) ^ 2 * wt x c ρ.im y := by
  by_cases h0 : mρ = 0
  · simp [h0]
  have hre := hρ h0
  have hsre : ((c : ℂ) + y * I).re = c := by simp
  have hN2 : ‖(c : ℂ) + y * I + 1‖ ^ 2 = (c + 1) ^ 2 + y ^ 2 := norm_add_one_sq c y
  have hd2 : ‖(c : ℂ) + y * I - ρ‖ ^ 2 = (c - ρ.re) ^ 2 + (y - ρ.im) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp
    ring
  have hR1 : ‖ρ‖ ≤ ‖(c : ℂ) + y * I‖ + ‖(c : ℂ) + y * I - ρ‖ :=
    calc ‖ρ‖ = ‖((c : ℂ) + y * I) - (((c : ℂ) + y * I) - ρ)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hR2 : ‖(c : ℂ) + y * I‖ ≤ ‖(c : ℂ) + y * I + 1‖ := by
    have := norm_le_norm_add_real (s := (c : ℂ) + y * I) (by rw [hsre]; linarith) (j := 1)
      zero_le_one
    simpa using this
  have hR3 : 1 ≤ ‖(c : ℂ) + y * I + 1‖ :=
    calc (1 : ℝ) ≤ ((c : ℂ) + y * I + 1).re := by simp; linarith
      _ ≤ _ := re_le_norm _
  have hd0 : 0 ≤ ‖(c : ℂ) + y * I - ρ‖ := norm_nonneg _
  rw [norm_mul, norm_div, norm_pow, norm_Mx hx, hsre]
  generalize ‖(c : ℂ) + y * I + 1‖ = N at *
  generalize ‖(c : ℂ) + y * I - ρ‖ = d at *
  generalize ‖(c : ℂ) + y * I‖ = S at *
  have hNpos : 0 < N := by linarith
  have hd4 : 1 / 4 ≤ d ^ 2 := by nlinarith
  have hdpos : 0 < d := by
    rcases hd0.eq_or_lt with h | h
    · rw [← h] at hd4
      norm_num at hd4
    · exact h
  have hR : 1 + ‖ρ‖ ≤ 2 * N + d := by linarith
  have hRsq : (1 + ‖ρ‖) ^ 2 ≤ 8 * N ^ 2 + 2 * d ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ‖ρ‖) hR 2
    nlinarith [sq_nonneg (2 * N - d)]
  have hA : (N ^ 2)⁻¹ ≤ (1 + y ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hB : (d ^ 2)⁻¹ ≤ 4 * (1 + (y - ρ.im) ^ 2)⁻¹ :=
    calc (d ^ 2)⁻¹ ≤ ((1 + (y - ρ.im) ^ 2) / 4)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
      _ = 4 * (1 + (y - ρ.im) ^ 2)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hkey : (N ^ 2)⁻¹ * (d ^ 2)⁻¹ * (1 + ‖ρ‖) ^ 2 ≤
      2 * (1 + y ^ 2)⁻¹ + 32 * (1 + (y - ρ.im) ^ 2)⁻¹ :=
    calc (N ^ 2)⁻¹ * (d ^ 2)⁻¹ * (1 + ‖ρ‖) ^ 2
        ≤ (N ^ 2)⁻¹ * (d ^ 2)⁻¹ * (8 * N ^ 2 + 2 * d ^ 2) :=
          mul_le_mul_of_nonneg_left hRsq (by positivity)
      _ = 2 * (N ^ 2)⁻¹ + 8 * (d ^ 2)⁻¹ := by field_simp; ring
      _ ≤ _ := by linarith
  have hxc := (Real.rpow_pos_of_pos hx c).le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ‖mρ‖ * (x ^ c / N ^ 2 / d ^ 2) * (1 + ‖ρ‖) ^ 2
      = ‖mρ‖ * x ^ c * ((N ^ 2)⁻¹ * (d ^ 2)⁻¹ * (1 + ‖ρ‖) ^ 2) := by ring
    _ ≤ ‖mρ‖ * x ^ c * (2 * (1 + y ^ 2)⁻¹ + 32 * (1 + (y - ρ.im) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = ‖mρ‖ * wt x c ρ.im y := by unfold wt; ring

end line

/-! ### Sum/integral interchange over an arbitrary index type -/

lemma hasSum_integral_of_bound {ι : Type*} {G : ι → ℝ → ℂ} {b : ι → ℝ} {w : ι → ℝ → ℝ} {W : ℝ}
    (hb : Summable b) (hb0 : ∀ j, 0 ≤ b j) (hw : ∀ j, Integrable (w j))
    (hW : ∀ j, ∫ y, w j y ≤ W) (hmeas : ∀ j, AEStronglyMeasurable (G j))
    (hbound : ∀ j y, ‖G j y‖ ≤ b j * w j y) :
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
    ((hw j).const_mul (b j)).mono' (hmeas j) (ae_of_all _ (hbound j))
  have hsum : Summable (fun j => ∫ y, ‖G j y‖) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _)
      (fun j => ?_) (hb.mul_right W)
    calc ∫ y, ‖G j y‖ ≤ ∫ y, b j * w j y :=
          integral_mono (hint j).norm ((hw j).const_mul _) (hbound j)
      _ = b j * ∫ y, w j y := MeasureTheory.integral_const_mul _ _
      _ ≤ b j * W := mul_le_mul_of_nonneg_left (hW j) (hb0 j)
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
    {bF : κ → ℝ} {wE : ι → ℝ → ℝ} {wF : κ → ℝ → ℝ} {W : ℝ} {R : ℝ → ℂ}
    (hbE : Summable bE) (hbF : Summable bF) (hbE0 : ∀ i, 0 ≤ bE i) (hbF0 : ∀ k, 0 ≤ bF k)
    (hwE : ∀ i, Integrable (wE i)) (hwF : ∀ k, Integrable (wF k))
    (hWE : ∀ i, ∫ y, wE i y ≤ W) (hWF : ∀ k, ∫ y, wF k y ≤ W)
    (hmE : ∀ i, AEStronglyMeasurable (E i)) (hmF : ∀ k, AEStronglyMeasurable (F k))
    (hE : ∀ i y, ‖E i y‖ ≤ bE i * wE i y) (hF : ∀ k y, ‖F k y‖ ≤ bF k * wF k y)
    (hpt : ∀ y, ∃ T, HasSum (fun i => E i y) T ∧ HasSum (fun k => F k y) (R y - T)) :
    Summable (fun i => ∫ y, E i y) ∧ Summable (fun k => ∫ y, F k y) ∧
      (∑' i, ∫ y, E i y) + (∑' k, ∫ y, F k y) = ∫ y, R y := by
  have hb : Summable (Sum.elim bE bF) := Summable.sum _ hbE hbF
  have H : HasSum (fun j : ι ⊕ κ => ∫ y, Sum.elim E F j y) (∫ y, ∑' j, Sum.elim E F j y) := by
    refine hasSum_integral_of_bound (G := fun j : ι ⊕ κ => Sum.elim E F j)
      (b := Sum.elim bE bF) (w := Sum.elim wE wF) (W := W) hb ?_ ?_ ?_ ?_ ?_
    · rintro (i | k)
      · exact hbE0 i
      · exact hbF0 k
    · rintro (i | k)
      · exact hwE i
      · exact hwF k
    · rintro (i | k)
      · exact hWE i
      · exact hWF k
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

lemma measurable_E (x c : ℝ) (a : ℂ) (t : ℝ) :
    Measurable (fun y : ℝ => a * ((t : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))) := by
  have := measurable_Mx x
  fun_prop

lemma measurable_F (x c : ℝ) (mρ ρ : ℂ) :
    Measurable (fun y : ℝ => mρ * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2)) := by
  have := measurable_Mx x
  fun_prop

lemma pointwise_sums {ι : Type*} (t : ι → ℝ) (a : ι → ℂ) (m : ℂ → ℂ) (A B : ℂ)
    (ht0 : ∀ i, 0 < t i)
    {c : ℝ} (hasum : Summable (fun i ↦ ‖a i‖ * t i ^ (-c)))
    (hid : ∀ s : ℂ, s.re = c → HasSum (fun ρ : ℂ ↦ m ρ / (s - ρ) ^ 2)
        (A / s ^ 2 + B / (s - 1) ^ 2 - ∑' i, a i * (t i : ℂ) ^ (-s)))
    (x y : ℝ) :
    ∃ T, HasSum (fun i => a i * ((t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))) T ∧
      HasSum (fun ρ : ℂ => m ρ * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2))
        (A * (Mx x (c + y * I) / ((c + y * I) - (0 : ℂ)) ^ 2) +
          B * (Mx x (c + y * I) / ((c + y * I) - (1 : ℂ)) ^ 2) - T) := by
  have hsre : ((c : ℂ) + y * I).re = c := by simp
  have hEs : Summable (fun i => a i * (t i : ℂ) ^ (-((c : ℂ) + y * I))) := by
    refine Summable.of_norm ?_
    refine hasum.congr (fun i => ?_)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (ht0 i), neg_re, hsre]
  refine ⟨(∑' i, a i * (t i : ℂ) ^ (-((c : ℂ) + y * I))) * Mx x (c + y * I), ?_, ?_⟩
  · have e : (fun i => a i * ((t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I))) =
        fun i => a i * (t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I) := by
      funext i; ring
    rw [e]
    exact hEs.hasSum.mul_right _
  · have e : (fun ρ : ℂ => m ρ * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2)) =
        fun ρ : ℂ => Mx x (c + y * I) * (m ρ / (((c : ℂ) + y * I) - ρ) ^ 2) := by
      funext ρ; ring
    have e2 : A * (Mx x (c + y * I) / ((c + y * I) - (0 : ℂ)) ^ 2) +
          B * (Mx x (c + y * I) / ((c + y * I) - (1 : ℂ)) ^ 2) -
          (∑' i, a i * (t i : ℂ) ^ (-((c : ℂ) + y * I))) * Mx x (c + y * I) =
        Mx x (c + y * I) * (A / ((c : ℂ) + y * I) ^ 2 + B / (((c : ℂ) + y * I) - 1) ^ 2 -
          ∑' i, a i * (t i : ℂ) ^ (-((c : ℂ) + y * I))) := by
      rw [sub_zero]; ring
    rw [e, e2]
    exact (hid _ hsre).mul_left _

open Chebotarev in
/-- **Explicit formula for the Bach–Sorenson kernel**, abstract form with complex data. -/
theorem explicit_formula_bs {ι : Type*} (t : ι → ℝ) (a : ι → ℂ) (m : ℂ → ℂ) (A B : ℂ)
    (ht : ∀ i, 1 ≤ t i)
    (hmre : ∀ ρ, m ρ ≠ 0 → ρ.re ≤ 1 / 2)
    (hmsum : Summable (fun ρ : ℂ ↦ ‖m ρ‖ / (1 + ‖ρ‖) ^ 2))
    {c : ℝ} (hc : 1 < c) (hasum : Summable (fun i ↦ ‖a i‖ * t i ^ (-c)))
    (hid : ∀ s : ℂ, s.re = c → HasSum (fun ρ : ℂ ↦ m ρ / (s - ρ) ^ 2)
        (A / s ^ 2 + B / (s - 1) ^ 2 - ∑' i, a i * (t i : ℂ) ^ (-s)))
    {x : ℝ} (hx : 1 < x) :
    Summable (fun ρ : ℂ ↦ m ρ * bsInt x ρ) ∧
    Summable (fun i ↦ a i * ((bsKer x (t i) : ℝ) : ℂ)) ∧
    ∑' i, a i * ((bsKer x (t i) : ℝ) : ℂ) =
      A * bsInt x 0 + B * bsInt x 1 - ∑' ρ : ℂ, m ρ * bsInt x ρ := by
  have hx0 : 0 < x := by linarith
  have ht0 : ∀ i, 0 < t i := fun i => lt_of_lt_of_le one_pos (ht i)
  obtain ⟨S1, S2, hsumeq⟩ := hasSum_integral_sum
    (E := fun i y => a i * ((t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I)))
    (F := fun (ρ : ℂ) y => m ρ * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2))
    (wE := fun _ => wt x c 0) (wF := fun ρ : ℂ => wt x c ρ.im) (W := x ^ c * (34 * π))
    (R := fun y => A * (Mx x (c + y * I) / ((c + y * I) - (0 : ℂ)) ^ 2) +
          B * (Mx x (c + y * I) / ((c + y * I) - (1 : ℂ)) ^ 2))
    hasum hmsum
    (fun i => by have := ht0 i; positivity) (fun ρ => by positivity)
    (fun _ => wt_integrable x c 0) (fun ρ => wt_integrable x c ρ.im)
    (fun _ => (wt_integral x c 0).le) (fun ρ => (wt_integral x c ρ.im).le)
    (fun i => (measurable_E x c (a i) (t i)).aestronglyMeasurable)
    (fun ρ => (measurable_F x c (m ρ) ρ).aestronglyMeasurable)
    (fun i y => E_bound hx0 hc (a i) (ht0 i) y)
    (fun ρ y => F_bound hx0 hc (m ρ) (hmre ρ) y)
    (fun y => pointwise_sums t a m A B ht0 hasum hid x y)
  have hE2 : ∀ i, ∫ y : ℝ, a i * ((t i : ℂ) ^ (-((c : ℂ) + y * I)) * Mx x (c + y * I)) =
      2 * π * (a i * ((bsKer x (t i) : ℝ) : ℂ)) := by
    intro i
    rw [MeasureTheory.integral_const_mul, inv_formula hx0 hc (ht0 i)]
    ring
  have hF2 : ∀ ρ : ℂ, ∫ y : ℝ, m ρ * (Mx x (c + y * I) / ((c + y * I) - ρ) ^ 2) =
      2 * π * (m ρ * bsInt x ρ) := by
    intro ρ
    rw [MeasureTheory.integral_const_mul]
    by_cases h0 : m ρ = 0
    · simp [h0]
    · rw [integral_Mx_div_sq hx hc (by linarith [hmre ρ h0])]
      ring
  have hval : ∫ y : ℝ, (A * (Mx x (c + y * I) / ((c + y * I) - (0 : ℂ)) ^ 2) +
      B * (Mx x (c + y * I) / ((c + y * I) - (1 : ℂ)) ^ 2)) =
      2 * π * (A * bsInt x 0 + B * bsInt x 1) := by
    rw [integral_add ((integrable_Mx_div_sq hx0 hc (by simp; linarith)).const_mul A)
      ((integrable_Mx_div_sq hx0 hc (by simp; linarith)).const_mul B),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Mx_div_sq hx hc (by simp; linarith), integral_Mx_div_sq hx hc (by simp; linarith)]
    ring
  simp_rw [hE2] at S1 hsumeq
  simp_rw [hF2] at S2 hsumeq
  rw [hval] at hsumeq
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have S1' : Summable (fun i => a i * ((bsKer x (t i) : ℝ) : ℂ)) :=
    (summable_mul_left_iff h2π).1 S1
  have S2' : Summable (fun ρ : ℂ => m ρ * bsInt x ρ) := (summable_mul_left_iff h2π).1 S2
  refine ⟨S2', S1', ?_⟩
  rw [tsum_mul_left, tsum_mul_left, ← mul_add] at hsumeq
  have := mul_left_cancel₀ h2π hsumeq
  linear_combination this

open Chebotarev in
/-- Real corollary: the shape of `EFA.explicit_formula` with `ker, kerInt` replaced by
`bsKer, bsInt`. -/
theorem explicit_formula_bs_real {ι : Type*} (t a : ι → ℝ) (m : ℂ → ℝ)
    (ht : ∀ i, 1 ≤ t i) (ha : ∀ i, 0 ≤ a i) (hm : ∀ ρ, 0 ≤ m ρ)
    (hmre : ∀ ρ, m ρ ≠ 0 → ρ.re ≤ 1 / 2)
    (hmsum : Summable (fun ρ : ℂ ↦ m ρ / (1 + ‖ρ‖) ^ 2))
    {c : ℝ} (hc : 1 < c) (hasum : Summable (fun i ↦ a i * t i ^ (-c)))
    (hid : ∀ s : ℂ, s.re = c → HasSum (fun ρ : ℂ ↦ (m ρ : ℂ) / (s - ρ) ^ 2)
        (1 / s ^ 2 + 1 / (s - 1) ^ 2 - ∑' i, (a i : ℂ) * (t i : ℂ) ^ (-s)))
    {x : ℝ} (hx : 1 < x) :
    Summable (fun ρ : ℂ ↦ (m ρ : ℂ) * bsInt x ρ) ∧
    Summable (fun i ↦ a i * bsKer x (t i)) ∧
    ((∑' i, a i * bsKer x (t i) : ℝ) : ℂ) =
      bsInt x 1 + bsInt x 0 - ∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ := by
  obtain ⟨S2, S1, heq⟩ := explicit_formula_bs t (fun i => (a i : ℂ)) (fun ρ => (m ρ : ℂ)) 1 1 ht
    (fun ρ h => hmre ρ (fun h0 => h (by simp [h0])))
    (hmsum.congr fun ρ => by rw [norm_real, Real.norm_of_nonneg (hm ρ)])
    hc (hasum.congr fun i => by rw [norm_real, Real.norm_of_nonneg (ha i)]) hid hx
  have S1' : Summable (fun i => ((a i * bsKer x (t i) : ℝ) : ℂ)) := by
    refine S1.congr fun i => ?_
    push_cast
    ring
  refine ⟨S2, Complex.summable_ofReal.1 S1', ?_⟩
  rw [Complex.ofReal_tsum]
  have e : ∀ i, ((a i * bsKer x (t i) : ℝ) : ℂ) = (a i : ℂ) * ((bsKer x (t i) : ℝ) : ℂ) :=
    fun i => by push_cast; ring
  simp_rw [e]
  rw [heq]
  ring

end Chebotarev.EF3A

#print axioms Chebotarev.EF3A.explicit_formula_bs
#print axioms Chebotarev.EF3A.explicit_formula_bs_real
