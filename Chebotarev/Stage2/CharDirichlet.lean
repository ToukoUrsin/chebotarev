/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.DedekindLogA
import DedekindZetaZeroFree.LFunctions.Dedekind.WeightedIdealEulerProducts

/-!
# Second logarithmic derivative of an L-function with completely multiplicative bounded
coefficients on ideals, as a Dirichlet series over prime powers (Stage 2)

Let χ : Ideal (𝓞 K) → ℂ be completely multiplicative with χ ⊤ = 1, χ ⊥ = 0, ‖χ‖ ≤ 1, and
f s = ∑_I χ(I) N(I)^(-s) on Re s > 1.  From the upstream Euler product
DedekindZetaZeroFree.AbelianQuotient.weightedIdealEulerProduct_hasProd we get f = exp (logL χ) on
Re s > 1, with logL χ s = ∑_{(𝔓,k)} χ(𝔓)^(k+1) (k+1)⁻¹ N(𝔓)^(-(k+1)s); hence f ≠ 0, f is
differentiable, f'/f = (logL χ)' and (f'/f)' = (logL χ)'', computed termwise
(model: Chebotarev/DedekindLogA.lean, whose generic lemmas are reused).
-/

open Chebotarev NumberField IsDedekindDomain
open Chebotarev.DLA

noncomputable section

namespace Chebotarev.S2.CD

variable (K : Type) [Field K] [NumberField K] (χ : Ideal (𝓞 K) → ℂ)

/-- Coefficient χ(𝔓)^(k+1)/(k+1) of N(𝔓)^(-(k+1)s) in log L(s, χ). -/
def coeff (i : PP K) : ℂ := χ i.1.asIdeal ^ (i.2 + 1) / ((i.2 : ℂ) + 1)

/-- logL χ s = ∑_{(𝔓,k)} χ(𝔓)^(k+1) (k+1)⁻¹ N(𝔓)^(-(k+1)s), a logarithm of L(s, χ) on Re s > 1. -/
def logL (s : ℂ) : ℂ := ∑' i : PP K, coeff K χ i * (ppNorm i : ℂ) ^ (-s)

variable {K χ}

lemma norm_coeff_le (hb : ∀ I, ‖χ I‖ ≤ 1) (i : PP K) : ‖coeff K χ i‖ ≤ 1 := by
  have h1 : ‖χ i.1.asIdeal ^ (i.2 + 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hb _)
  have h2 := norm_inv_succ_le i.2
  have h3 : coeff K χ i = χ i.1.asIdeal ^ (i.2 + 1) * (1 / ((i.2 : ℂ) + 1)) := by
    rw [coeff]
    ring
  rw [h3, norm_mul]
  calc ‖χ i.1.asIdeal ^ (i.2 + 1)‖ * ‖1 / ((i.2 : ℂ) + 1)‖
      ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma summable_coeff (hb : ∀ I, ‖χ I‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun i : PP K ↦ ‖coeff K χ i‖ * ppNorm i ^ (-σ) := by
  have hx0 : ∀ i : PP K, 0 < ppNorm i := fun i ↦ zero_lt_one.trans (one_lt_ppNorm K i)
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (summable_ppNorm_rpow K hσ)
  · exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hx0 i).le _)
  · exact mul_le_of_le_one_left (Real.rpow_nonneg (hx0 i).le _) (norm_coeff_le hb i)

lemma summable_logL_term (hb : ∀ I, ‖χ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : PP K ↦ coeff K χ i * (ppNorm i : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded (summable_coeff hb hs) fun i ↦ ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (one_lt_ppNorm K i)),
    Complex.neg_re]

lemma norm_euler_term_lt_one (hb : ∀ I, ‖χ I‖ ≤ 1) (P : HeightOneSpectrum (𝓞 K)) {s : ℂ}
    (hs : 1 < s.re) : ‖χ P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans_lt
    (norm_absNorm_cpow_lt_one K P hs)

/-- exp (logL χ s) is the Dirichlet series ∑_I χ(I) N(I)^(-s) on Re s > 1. -/
theorem exp_logL (hmul : ∀ I J, χ (I * J) = χ I * χ J) (h1 : χ ⊤ = 1) (h0 : χ ⊥ = 0)
    (hb : ∀ I, ‖χ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (logL K χ s) = ∑' I : Ideal (𝓞 K), χ I * (Ideal.absNorm I : ℂ) ^ (-s) := by
  have hsum : HasSum (fun i : PP K ↦ coeff K χ i * (ppNorm i : ℂ) ^ (-s)) (logL K χ s) :=
    (summable_logL_term hb hs).hasSum
  have hfib : ∀ P : HeightOneSpectrum (𝓞 K),
      HasSum (fun k : ℕ ↦ coeff K χ (P, k) * (ppNorm ((P, k) : PP K) : ℂ) ^ (-s))
        (-Complex.log (1 - χ P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
    intro P
    convert Complex.hasSum_taylorSeries_neg_log' (norm_euler_term_lt_one hb P hs) using 2 with k
    simp only [coeff, ppNorm_cpow, mul_pow]
    ring
  have h2 : HasSum (fun P : HeightOneSpectrum (𝓞 K) ↦
      -Complex.log (1 - χ P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) (logL K χ s) :=
    HasSum.prod_fiberwise hsum hfib
  have h3 := h2.cexp
  have h4 := DedekindZetaZeroFree.AbelianQuotient.weightedIdealEulerProduct_hasProd K χ hmul h1 h0
    hb s hs
  refine HasProd.unique ?_ h4
  convert h3 using 1
  funext P
  have hne : 1 - χ P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have h5 := norm_euler_term_lt_one hb P hs
    rw [← sub_eq_zero.mp h, norm_one] at h5
    exact lt_irrefl _ h5
  simp only [Function.comp_apply, Complex.exp_neg, Complex.exp_log hne]

theorem hasDerivAt_logL (hb : ∀ I, ‖χ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logL K χ)
      (-∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) * (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-s)) s := by
  obtain ⟨σ₀, h1, h2⟩ := exists_between hs
  have h := dirichlet_hasDerivAt (fun i : PP K ↦ coeff K χ i) (fun i ↦ ppNorm i)
    (fun i ↦ (one_lt_ppNorm K i).le) (summable_coeff hb h1) h2
  refine HasDerivAt.congr_deriv (f := logL K χ) h ?_
  rw [← tsum_neg]
  refine tsum_congr fun i ↦ ?_
  have hk : ((i.2 : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  rw [log_ppNorm, coeff]
  push_cast
  field_simp

section main

variable (hmul : ∀ I J, χ (I * J) = χ I * χ J) (h1 : χ ⊤ = 1) (h0 : χ ⊥ = 0)
  (hb : ∀ I, ‖χ I‖ ≤ 1) (f : ℂ → ℂ)
  (hf : ∀ s : ℂ, 1 < s.re →
    HasSum (fun I : Ideal (𝓞 K) ↦ χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s))

include hmul h1 h0 hb hf

lemma eq_exp_logL {s : ℂ} (hs : 1 < s.re) : f s = Complex.exp (logL K χ s) := by
  rw [exp_logL hmul h1 h0 hb hs]
  exact (hf s hs).tsum_eq.symm

lemma ne_zero {s : ℂ} (hs : 1 < s.re) : f s ≠ 0 := by
  rw [eq_exp_logL hmul h1 h0 hb f hf hs]
  exact Complex.exp_ne_zero _

/-- f'(s) = f(s) · (-∑ χ(𝔓)^(k+1) log N𝔓 · N𝔓^(-(k+1)s)) on Re s > 1. -/
theorem hasDerivAt_f {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt f (f s *
      (-∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) * (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-s))) s := by
  have hev : f =ᶠ[nhds s] fun w ↦ Complex.exp (logL K χ w) := by
    filter_upwards [eventually_one_lt_re hs] with w hw using eq_exp_logL hmul h1 h0 hb f hf hw
  have h := ((hasDerivAt_logL hb hs).cexp).congr_of_eventuallyEq hev
  rwa [← eq_exp_logL hmul h1 h0 hb f hf hs] at h

/-- -f'/f(s) = ∑ χ(𝔓)^(k+1) log N𝔓 · N𝔓^(-(k+1)s) on Re s > 1. -/
theorem logDeriv_eq {s : ℂ} (hs : 1 < s.re) :
    logDeriv f s =
      -∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) * (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-s) := by
  rw [logDeriv_apply, (hasDerivAt_f hmul h1 h0 hb f hf hs).deriv,
    mul_div_cancel_left₀ _ (ne_zero hmul h1 h0 hb f hf hs)]

/-- (f'/f)'(s) = ∑ χ(𝔓)^(k+1) (k+1) (log N𝔓)² N𝔓^(-(k+1)s) on Re s > 1, as a HasDerivAt. -/
theorem hasDerivAt_logDeriv {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logDeriv f) (∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) *
        ((((i.2 : ℝ) + 1) * ppLog i ^ 2 : ℝ) : ℂ) * (ppNorm i : ℂ) ^ (-s)) s := by
  have hx0 : ∀ i : PP K, 0 < ppNorm i := fun i ↦ zero_lt_one.trans (one_lt_ppNorm K i)
  have hev : logDeriv f =ᶠ[nhds s] fun w ↦
      -∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) * (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-w) := by
    filter_upwards [eventually_one_lt_re hs] with w hw using logDeriv_eq hmul h1 h0 hb f hf hw
  obtain ⟨σ₀, h1', h2⟩ := exists_between hs
  have hsum : Summable fun i : PP K ↦
      ‖χ i.1.asIdeal ^ (i.2 + 1) * (ppLog i : ℂ)‖ * ppNorm i ^ (-σ₀) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (summable_pp K σ₀ h1').2
    · exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hx0 i).le _)
    · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hx0 i).le _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ppLog_nonneg K i), norm_pow]
      exact mul_le_of_le_one_left (ppLog_nonneg K i) (pow_le_one₀ (norm_nonneg _) (hb _))
  have h := (dirichlet_hasDerivAt (fun i : PP K ↦ χ i.1.asIdeal ^ (i.2 + 1) * (ppLog i : ℂ))
    (fun i ↦ ppNorm i) (fun i ↦ (one_lt_ppNorm K i).le) hsum h2).neg
  have h' : HasDerivAt (fun w ↦
      -∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) * (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-w))
      (-∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) * (ppLog i : ℂ) * (-(Real.log (ppNorm i) : ℂ)) *
        (ppNorm i : ℂ) ^ (-s)) s := h
  refine (h'.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← tsum_neg]
  refine tsum_congr fun i ↦ ?_
  rw [log_ppNorm]
  push_cast
  ring

end main

end Chebotarev.S2.CD

/-- **Target.** For χ completely multiplicative on ideals with χ ⊤ = 1, χ ⊥ = 0, ‖χ‖ ≤ 1 and
f s = ∑_I χ(I) N(I)^(-s) on Re s > 1: f does not vanish, is differentiable, and
(f'/f)'(s) = ∑_{𝔓,k} χ(𝔓)^(k+1) (k+1) (log N𝔓)² N𝔓^(-(k+1)s) on Re s > 1. -/
theorem Chebotarev.S2.CD.deriv_logDeriv_of_multiplicative (K : Type) [Field K] [NumberField K]
    (χ : Ideal (NumberField.RingOfIntegers K) → ℂ)
    (hmul : ∀ I J, χ (I * J) = χ I * χ J) (h1 : χ ⊤ = 1) (h0 : χ ⊥ = 0) (hb : ∀ I, ‖χ I‖ ≤ 1)
    (f : ℂ → ℂ)
    (hf : ∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (NumberField.RingOfIntegers K) ↦
      χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s))
    {s : ℂ} (hs : 1 < s.re) :
    f s ≠ 0 ∧ DifferentiableAt ℂ f s ∧
    deriv (logDeriv f) s = ∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) *
        ((((i.2 : ℝ) + 1) * ppLog i ^ 2 : ℝ) : ℂ) * (ppNorm i : ℂ) ^ (-s) :=
  ⟨Chebotarev.S2.CD.ne_zero hmul h1 h0 hb f hf hs,
    (Chebotarev.S2.CD.hasDerivAt_f hmul h1 h0 hb f hf hs).differentiableAt,
    (Chebotarev.S2.CD.hasDerivAt_logDeriv hmul h1 h0 hb f hf hs).deriv⟩

/-- **Corollary (pole removed).** If moreover g s = (s - 1) * f s on Re s > 1, then on Re s > 1:
g does not vanish, is differentiable, and
(g'/g)'(s) = -1/(s-1)² + ∑_{𝔓,k} χ(𝔓)^(k+1) (k+1) (log N𝔓)² N𝔓^(-(k+1)s). -/
theorem Chebotarev.S2.CD.deriv_logDeriv_of_multiplicative_poleRemoved
    (K : Type) [Field K] [NumberField K]
    (χ : Ideal (NumberField.RingOfIntegers K) → ℂ)
    (hmul : ∀ I J, χ (I * J) = χ I * χ J) (h1 : χ ⊤ = 1) (h0 : χ ⊥ = 0) (hb : ∀ I, ‖χ I‖ ≤ 1)
    (f : ℂ → ℂ)
    (hf : ∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (NumberField.RingOfIntegers K) ↦
      χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s))
    (g : ℂ → ℂ) (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * f s)
    {s : ℂ} (hs : 1 < s.re) :
    g s ≠ 0 ∧ DifferentiableAt ℂ g s ∧
    deriv (logDeriv g) s = -1 / (s - 1) ^ 2 + ∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) *
        ((((i.2 : ℝ) + 1) * ppLog i ^ 2 : ℝ) : ℂ) * (ppNorm i : ℂ) ^ (-s) := by
  have hsub : ∀ w : ℂ, 1 < w.re → w - 1 ≠ 0 := by
    intro w hw h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at h'
    linarith
  have key : ∀ w : ℂ, 1 < w.re →
      g w ≠ 0 ∧ DifferentiableAt ℂ g w ∧ logDeriv g w = (w - 1)⁻¹ + logDeriv f w := by
    intro w hw
    have hw1 := hsub w hw
    have hfw := Chebotarev.S2.CD.hasDerivAt_f hmul h1 h0 hb f hf hw
    have hfne := Chebotarev.S2.CD.ne_zero hmul h1 h0 hb f hf hw
    have hev : g =ᶠ[nhds w] fun z ↦ (z - 1) * f z := by
      filter_upwards [Chebotarev.DLA.eventually_one_lt_re hw] with z hz using hg z hz
    have hd0 : HasDerivAt (fun z : ℂ ↦ (z - 1) * f z) (1 * f w + (w - 1) * deriv f w) w :=
      ((hasDerivAt_id w).sub_const 1).mul hfw.differentiableAt.hasDerivAt
    have hd := hd0.congr_of_eventuallyEq hev
    refine ⟨by rw [hg w hw]; exact mul_ne_zero hw1 hfne, hd.differentiableAt, ?_⟩
    rw [logDeriv_apply, hd.deriv, hg w hw, logDeriv_apply]
    field_simp
  refine ⟨(key s hs).1, (key s hs).2.1, ?_⟩
  have hev : logDeriv g =ᶠ[nhds s] fun w ↦ (w - 1)⁻¹ + logDeriv f w := by
    filter_upwards [Chebotarev.DLA.eventually_one_lt_re hs] with w hw using (key w hw).2.2
  have hinv : HasDerivAt (fun w : ℂ ↦ (w - 1)⁻¹) (-1 / (s - 1) ^ 2) s :=
    ((hasDerivAt_id s).sub_const 1).inv (hsub s hs)
  have hD : HasDerivAt (fun w : ℂ ↦ (w - 1)⁻¹ + logDeriv f w)
      (-1 / (s - 1) ^ 2 + ∑' i : PP K, χ i.1.asIdeal ^ (i.2 + 1) *
        ((((i.2 : ℝ) + 1) * ppLog i ^ 2 : ℝ) : ℂ) * (ppNorm i : ℂ) ^ (-s)) s :=
    hinv.add (Chebotarev.S2.CD.hasDerivAt_logDeriv hmul h1 h0 hb f hf hs)
  rw [hev.deriv_eq]
  exact hD.deriv

#print axioms Chebotarev.S2.CD.deriv_logDeriv_of_multiplicative
#print axioms Chebotarev.S2.CD.deriv_logDeriv_of_multiplicative_poleRemoved
