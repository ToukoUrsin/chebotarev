/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import DedekindZetaZeroFree.LFunctions.Dedekind.PrimeIdealEulerProduct

/-!
# Logarithmic derivative of the Dedekind zeta function as a Dirichlet series

On Re s > 1 we prove, from the Euler product
DedekindZetaZeroFree.Odlyzko.dedekindZeta_primeIdeal_eulerProduct_hasProd, that
ζ_K = exp G with G(s) = ∑_{(𝔓,k)} (k+1)⁻¹ N(𝔓)^(-(k+1)s), hence ζ_K ≠ 0,
ζ_K'/ζ_K = G' and (ζ_K'/ζ_K)' = G'', both computed termwise.
-/

open Chebotarev NumberField IsDedekindDomain
open DedekindZetaZeroFree.Odlyzko

noncomputable section

namespace Chebotarev.DLA

/-! ### Generic termwise differentiation of ∑ a_i x_i^(-s) -/

section generic

lemma hasDerivAt_term (c : ℂ) {y : ℝ} (hy : 0 < y) (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c * (y : ℂ) ^ (-w))
      (c * (-(Real.log y : ℂ)) * (y : ℂ) ^ (-s)) s := by
  have h : HasDerivAt (fun w : ℂ ↦ (y : ℂ) ^ (-w)) ((y : ℂ) ^ (-s) * Complex.log (y : ℂ) * (-1)) s :=
    ((hasDerivAt_id s).neg).const_cpow (c := (y : ℂ)) (Or.inl (by exact_mod_cast hy.ne'))
  refine (h.const_mul c).congr_deriv ?_
  rw [← Complex.ofReal_log hy.le]
  ring

lemma dirichlet_hasDerivAt {ι : Type*} (a : ι → ℂ) (x : ι → ℝ) (hx : ∀ i, 1 ≤ x i) {σ₀ : ℝ}
    (hsum : Summable fun i ↦ ‖a i‖ * x i ^ (-σ₀)) {s : ℂ} (hs : σ₀ < s.re) :
    HasDerivAt (fun w : ℂ ↦ ∑' i, a i * (x i : ℂ) ^ (-w))
      (∑' i, a i * (-(Real.log (x i) : ℂ)) * (x i : ℂ) ^ (-s)) s := by
  set U : Set ℂ := {w | σ₀ < w.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hx0 : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le one_pos (hx i)
  have hF : ∀ i, DifferentiableOn ℂ (fun w : ℂ ↦ a i * (x i : ℂ) ^ (-w)) U := fun i w _ ↦
    (hasDerivAt_term (a i) (hx0 i) w).differentiableAt.differentiableWithinAt
  have hle : ∀ i (w : ℂ), w ∈ U → ‖a i * (x i : ℂ) ^ (-w)‖ ≤ ‖a i‖ * x i ^ (-σ₀) := by
    intro i w hw
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx0 i), Complex.neg_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (hx i) (neg_le_neg (le_of_lt hw))
  have h1 := Complex.hasSum_deriv_of_summable_norm hsum hF hU hle hs
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ ∑' i, a i * (x i : ℂ) ^ (-w)) s :=
    (Complex.differentiableOn_tsum_of_summable_norm hsum hF hU hle).differentiableAt
      (hU.mem_nhds hs)
  have h3 : deriv (fun w : ℂ ↦ ∑' i, a i * (x i : ℂ) ^ (-w)) s =
      ∑' i, a i * (-(Real.log (x i) : ℂ)) * (x i : ℂ) ^ (-s) := by
    rw [← h1.tsum_eq]
    exact tsum_congr fun i ↦ (hasDerivAt_term (a i) (hx0 i) s).deriv
  exact h3 ▸ h2.hasDerivAt

lemma eventually_one_lt_re {s : ℂ} (hs : 1 < s.re) : ∀ᶠ w : ℂ in nhds s, 1 < w.re := by
  have hU : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact hU.mem_nhds hs

end generic

variable (K : Type*) [Field K] [NumberField K]

/-! ### Prime powers -/

lemma two_le_absNorm (P : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm P.asIdeal :=
  one_lt_primeIdealNorm K P

lemma one_lt_ppNorm (i : PP K) : 1 < ppNorm i := by
  unfold ppNorm
  have h : (2 : ℝ) ≤ Ideal.absNorm i.1.asIdeal := by exact_mod_cast two_le_absNorm K i.1
  exact one_lt_pow₀ (by linarith) (by omega)

lemma ppLog_nonneg (i : PP K) : 0 ≤ ppLog i := by
  unfold ppLog
  have h : (2 : ℝ) ≤ Ideal.absNorm i.1.asIdeal := by exact_mod_cast two_le_absNorm K i.1
  exact Real.log_nonneg (by linarith)

lemma log_ppNorm (i : PP K) : Real.log (ppNorm i) = ((i.2 : ℝ) + 1) * ppLog i := by
  simp [ppNorm, ppLog, Real.log_pow]

/-- The prime power ideal 𝔓^(k+1) indexed by i = (𝔓, k). -/
def ppIdeal (i : PP K) : Ideal (𝓞 K) := i.1.asIdeal ^ (i.2 + 1)

lemma ppIdeal_injective : Function.Injective (ppIdeal K) := by
  rintro ⟨P, k⟩ ⟨Q, l⟩ h
  simp only [ppIdeal] at h
  have hPQ : P = Q := by
    have h1 : Q.asIdeal ^ (l + 1) ≤ P.asIdeal := h ▸ Ideal.pow_le_self (by omega)
    have h2 : Q.asIdeal ≤ P.asIdeal := Ideal.IsPrime.le_of_pow_le h1
    exact HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P.isPrime.ne_top h2).symm
  subst hPQ
  have h3 := congrArg Ideal.absNorm h
  simp only [map_pow] at h3
  have h4 := Nat.pow_right_injective (two_le_absNorm K P) h3
  simp_all

lemma summable_ppNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun i : PP K ↦ ppNorm i ^ (-σ)) := by
  have h := (summable_ideal_absNorm_rpow K hσ).comp_injective (ppIdeal_injective K)
  refine h.congr fun i ↦ ?_
  simp [ppIdeal, ppNorm, map_pow]

theorem summable_pp (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun i : PP K ↦ ((i.2 : ℝ) + 1) * ppLog i ^ 2 * ppNorm i ^ (-σ)) ∧
    Summable (fun i : PP K ↦ ppLog i * ppNorm i ^ (-σ)) := by
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 < σ - (ε + ε) := ⟨(σ - 1) / 4, by linarith, by linarith⟩
  have hx0 : ∀ i : PP K, 0 < ppNorm i := fun i ↦ zero_lt_one.trans (one_lt_ppNorm K i)
  have hL : ∀ i : PP K, Real.log (ppNorm i) ≤ ppNorm i ^ ε / ε := fun i ↦
    Real.log_le_rpow_div (hx0 i).le hε0
  have hL0 : ∀ i : PP K, 0 ≤ Real.log (ppNorm i) := fun i ↦
    Real.log_nonneg (one_lt_ppNorm K i).le
  constructor
  · have hS := (summable_ppNorm_rpow K hε).mul_left (1 / ε ^ 2)
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hS
    · have := Real.rpow_nonneg (hx0 i).le (-σ)
      positivity
    · have hk : (0 : ℝ) ≤ (i.2 : ℝ) := Nat.cast_nonneg _
      have h1 : ((i.2 : ℝ) + 1) * ppLog i ^ 2 ≤ Real.log (ppNorm i) ^ 2 := by
        rw [log_ppNorm]
        nlinarith [mul_nonneg (mul_nonneg hk (by linarith : (0 : ℝ) ≤ (i.2 : ℝ) + 1))
          (sq_nonneg (ppLog i))]
      have h2 : Real.log (ppNorm i) ^ 2 ≤ (ppNorm i ^ ε / ε) ^ 2 :=
        pow_le_pow_left₀ (hL0 i) (hL i) 2
      have h3 : (ppNorm i ^ ε / ε) ^ 2 * ppNorm i ^ (-σ) =
          1 / ε ^ 2 * ppNorm i ^ (-(σ - (ε + ε))) := by
        rw [show -(σ - (ε + ε)) = ε + ε + -σ by ring, Real.rpow_add (hx0 i),
          Real.rpow_add (hx0 i)]
        field_simp
      calc ((i.2 : ℝ) + 1) * ppLog i ^ 2 * ppNorm i ^ (-σ)
          ≤ (ppNorm i ^ ε / ε) ^ 2 * ppNorm i ^ (-σ) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (hx0 i).le _)
        _ = _ := h3
  · have hε' : 1 < σ - ε := by linarith
    have hS := (summable_ppNorm_rpow K hε').mul_left (1 / ε)
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hS
    · exact mul_nonneg (ppLog_nonneg K i) (Real.rpow_nonneg (hx0 i).le (-σ))
    · have hk : (0 : ℝ) ≤ (i.2 : ℝ) := Nat.cast_nonneg _
      have h1 : ppLog i ≤ Real.log (ppNorm i) := by
        rw [log_ppNorm]
        nlinarith [mul_nonneg hk (ppLog_nonneg K i)]
      have h3 : ppNorm i ^ ε / ε * ppNorm i ^ (-σ) = 1 / ε * ppNorm i ^ (-(σ - ε)) := by
        rw [show -(σ - ε) = ε + -σ by ring, Real.rpow_add (hx0 i)]
        field_simp
      calc ppLog i * ppNorm i ^ (-σ)
          ≤ ppNorm i ^ ε / ε * ppNorm i ^ (-σ) :=
            mul_le_mul_of_nonneg_right (h1.trans (hL i)) (Real.rpow_nonneg (hx0 i).le _)
        _ = _ := h3

/-! ### The logarithm of ζ_K -/

/-- G(s) = ∑_{(𝔓,k)} (k+1)⁻¹ N(𝔓)^(-(k+1)s), a logarithm of ζ_K on Re s > 1. -/
def logZ (s : ℂ) : ℂ := ∑' i : PP K, (1 / ((i.2 : ℂ) + 1)) * (ppNorm i : ℂ) ^ (-s)

lemma ppNorm_cpow (i : PP K) (s : ℂ) :
    (ppNorm i : ℂ) ^ (-s) = ((Ideal.absNorm i.1.asIdeal : ℂ) ^ (-s)) ^ (i.2 + 1) := by
  rw [ppNorm, Complex.ofReal_pow, Complex.ofReal_natCast, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

lemma norm_inv_succ_le (k : ℕ) : ‖1 / ((k : ℂ) + 1)‖ ≤ 1 := by
  have h : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  rw [norm_div, norm_one, h]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  rw [div_le_one (by linarith)]
  linarith

lemma summable_logZ_coeff {σ : ℝ} (hσ : 1 < σ) :
    Summable fun i : PP K ↦ ‖1 / ((i.2 : ℂ) + 1)‖ * ppNorm i ^ (-σ) := by
  have hx0 : ∀ i : PP K, 0 < ppNorm i := fun i ↦ zero_lt_one.trans (one_lt_ppNorm K i)
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (summable_ppNorm_rpow K hσ)
  · exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hx0 i).le _)
  · exact mul_le_of_le_one_left (Real.rpow_nonneg (hx0 i).le _) (norm_inv_succ_le i.2)

lemma summable_logZ_term {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : PP K ↦ (1 / ((i.2 : ℂ) + 1)) * (ppNorm i : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded (summable_logZ_coeff K hs) fun i ↦ ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (one_lt_ppNorm K i)),
    Complex.neg_re]

lemma norm_absNorm_cpow_lt_one (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := two_le_absNorm K P
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2) ?_
  rw [Complex.neg_re]; linarith

theorem exp_logZ {s : ℂ} (hs : 1 < s.re) : Complex.exp (logZ K s) = dedekindZeta K s := by
  have hsum : HasSum (fun i : PP K ↦ (1 / ((i.2 : ℂ) + 1)) * (ppNorm i : ℂ) ^ (-s)) (logZ K s) :=
    (summable_logZ_term K hs).hasSum
  have hfib : ∀ P : HeightOneSpectrum (𝓞 K),
      HasSum (fun k : ℕ ↦ (1 / ((k : ℂ) + 1)) * (ppNorm ((P, k) : PP K) : ℂ) ^ (-s))
        (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
    intro P
    convert Complex.hasSum_taylorSeries_neg_log' (norm_absNorm_cpow_lt_one K P hs) using 2 with k
    rw [ppNorm_cpow]
    ring
  have h2 : HasSum (fun P : HeightOneSpectrum (𝓞 K) ↦
      -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) (logZ K s) :=
    HasSum.prod_fiberwise hsum hfib
  have h3 := h2.cexp
  have h4 := dedekindZeta_primeIdeal_eulerProduct_hasProd K hs
  refine HasProd.unique ?_ h4
  convert h3 using 1
  funext P
  have hne : 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have h5 := norm_absNorm_cpow_lt_one K P hs
    rw [← sub_eq_zero.mp h, norm_one] at h5
    exact lt_irrefl _ h5
  simp only [Function.comp_apply, Complex.exp_neg, Complex.exp_log hne]
  rfl

theorem hasDerivAt_logZ {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logZ K) (-∑' i : PP K, (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-s)) s := by
  obtain ⟨σ₀, h1, h2⟩ := exists_between hs
  have h := dirichlet_hasDerivAt (fun i : PP K ↦ 1 / ((i.2 : ℂ) + 1)) (fun i ↦ ppNorm i)
    (fun i ↦ (one_lt_ppNorm K i).le) (summable_logZ_coeff K h1) h2
  refine HasDerivAt.congr_deriv (f := logZ K) h ?_
  rw [← tsum_neg]
  refine tsum_congr fun i ↦ ?_
  have hk : ((i.2 : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  rw [log_ppNorm]
  push_cast
  field_simp

theorem hasDerivAt_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (dedekindZeta K)
      (dedekindZeta K s * (-∑' i : PP K, (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-s))) s := by
  have hev : dedekindZeta K =ᶠ[nhds s] fun w ↦ Complex.exp (logZ K w) := by
    filter_upwards [eventually_one_lt_re hs] with w hw using (exp_logZ K hw).symm
  have h := ((hasDerivAt_logZ K hs).cexp).congr_of_eventuallyEq hev
  rwa [exp_logZ K hs] at h

theorem dedekindZeta_differentiableOn : DifferentiableOn ℂ (dedekindZeta K) {s | 1 < s.re} :=
  fun _ hs ↦ (hasDerivAt_dedekindZeta K hs).differentiableAt.differentiableWithinAt

theorem dedekindZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [← exp_logZ K hs]
  exact Complex.exp_ne_zero _

theorem logDeriv_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    logDeriv (dedekindZeta K) s = -∑' i : PP K, (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-s) := by
  rw [logDeriv_apply, (hasDerivAt_dedekindZeta K hs).deriv,
    mul_div_cancel_left₀ _ (dedekindZeta_ne_zero K hs)]

theorem deriv_logDeriv_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv (dedekindZeta K)) s =
      ∑' i : PP K, ((((i.2 : ℝ) + 1) * ppLog i ^ 2 : ℝ) : ℂ) * (ppNorm i : ℂ) ^ (-s) := by
  have hev : logDeriv (dedekindZeta K) =ᶠ[nhds s]
      fun w ↦ -∑' i : PP K, (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-w) := by
    filter_upwards [eventually_one_lt_re hs] with w hw using logDeriv_dedekindZeta K hw
  rw [hev.deriv_eq]
  obtain ⟨σ₀, h1, h2⟩ := exists_between hs
  have hsum : Summable fun i : PP K ↦ ‖(ppLog i : ℂ)‖ * ppNorm i ^ (-σ₀) := by
    refine (summable_pp K σ₀ h1).2.congr fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (ppLog_nonneg K i)]
  have h := (dirichlet_hasDerivAt (fun i : PP K ↦ (ppLog i : ℂ)) (fun i ↦ ppNorm i)
    (fun i ↦ (one_lt_ppNorm K i).le) hsum h2).neg
  have h' : HasDerivAt (fun w ↦ -∑' i : PP K, (ppLog i : ℂ) * (ppNorm i : ℂ) ^ (-w))
      (-∑' i : PP K, (ppLog i : ℂ) * (-(Real.log (ppNorm i) : ℂ)) * (ppNorm i : ℂ) ^ (-s)) s := h
  rw [h'.deriv, ← tsum_neg]
  refine tsum_congr fun i ↦ ?_
  rw [log_ppNorm]
  push_cast
  ring

end Chebotarev.DLA

#print axioms Chebotarev.DLA.summable_pp
#print axioms Chebotarev.DLA.dedekindZeta_differentiableOn
#print axioms Chebotarev.DLA.dedekindZeta_ne_zero
#print axioms Chebotarev.DLA.logDeriv_dedekindZeta
#print axioms Chebotarev.DLA.deriv_logDeriv_dedekindZeta
