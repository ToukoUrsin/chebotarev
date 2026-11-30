/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# Three small independent lemmas

* `Chebotarev.SL.re_logDeriv_Gammaℂ_two_nonpos`: `Re (Γ_ℂ'/Γ_ℂ)(2) ≤ 0`.
* `Chebotarev.SL.three_le_abs_discr`: `3 ≤ |d_K|` for `K ≠ ℚ`.
* `Chebotarev.SL.finrank_le_two_mul_log_discr`: `[K:ℚ] ≤ 2 log |d_K|` for `K ≠ ℚ` (Minkowski).
* `Chebotarev.SL.nrComplexPlaces_eq_of_isTotallyComplex`: `2 r₂ = [K:ℚ]` for totally complex `K`.
-/

open NumberField
open scoped Real

namespace Chebotarev.SL

/-- `ψ(2) = 1 - γ`. -/
theorem digamma_two : Complex.digamma 2 = 1 - (Real.eulerMascheroniConstant : ℂ) := by
  have h1 : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h := Complex.digamma_apply_add_one 1 h1
  rw [one_add_one_eq_two, Complex.digamma_one] at h
  rw [h]
  simp
  ring

/-- `Γ_ℂ'/Γ_ℂ (2) = -log(2π) + 1 - γ`. -/
theorem logDeriv_Gammaℂ_two :
    logDeriv Complex.Gammaℂ 2 =
      ((-Real.log (2 * π) + 1 - Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  have hc : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hpow : ∀ s : ℂ, (2 * (π : ℂ)) ^ (-s) ≠ 0 := fun s => by
    simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero]
  have h2 : ∀ m : ℕ, (2 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd : HasDerivAt (fun s : ℂ => (2 * (π : ℂ)) ^ (-s))
      ((2 * (π : ℂ)) ^ (-(2 : ℂ)) * Complex.log (2 * π) * (-1)) 2 :=
    (hasDerivAt_neg' (2 : ℂ)).const_cpow (Or.inl hc)
  have hl : logDeriv (fun s : ℂ => (2 * (π : ℂ)) ^ (-s)) 2 = -Complex.log (2 * π) := by
    rw [logDeriv_apply, hd.deriv]
    have := hpow 2
    field_simp
  have hG : Complex.Gammaℂ = fun s => (2 * (2 * (π : ℂ)) ^ (-s)) * Complex.Gamma s := by
    funext s
    exact Complex.Gammaℂ_def s
  have hlog : Complex.log (2 * π) = ((Real.log (2 * π) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    rfl
  have hmul : logDeriv (fun s : ℂ => (2 * (2 * (π : ℂ)) ^ (-s)) * Complex.Gamma s) 2 =
      logDeriv (fun s : ℂ => 2 * (2 * (π : ℂ)) ^ (-s)) 2 + logDeriv Complex.Gamma 2 :=
    logDeriv_fun_mul (f := fun s : ℂ => 2 * (2 * (π : ℂ)) ^ (-s)) (g := Complex.Gamma) (2 : ℂ)
      (mul_ne_zero two_ne_zero (hpow 2)) (Complex.Gamma_ne_zero h2)
      (hd.differentiableAt.const_mul 2) (Complex.differentiableAt_Gamma _ h2)
  have hcm : logDeriv (fun s : ℂ => 2 * (2 * (π : ℂ)) ^ (-s)) 2 =
      logDeriv (fun s : ℂ => (2 * (π : ℂ)) ^ (-s)) 2 :=
    logDeriv_const_mul (f := fun s : ℂ => (2 * (π : ℂ)) ^ (-s)) 2 2 two_ne_zero
  rw [hG, hmul, hcm, hl, ← Complex.digamma_def, digamma_two, hlog]
  push_cast
  ring

/-- `Re (Γ_ℂ'/Γ_ℂ)(2) ≤ 0`. -/
theorem re_logDeriv_Gammaℂ_two_nonpos : (logDeriv Complex.Gammaℂ 2).re ≤ 0 := by
  rw [logDeriv_Gammaℂ_two, Complex.ofReal_re]
  have h1 : Real.log 2 ≤ Real.log (2 * π) :=
    Real.log_le_log (by norm_num) (by nlinarith [Real.pi_gt_three])
  have h2 := Real.log_two_gt_d9
  have h3 := Real.one_half_lt_eulerMascheroniConstant
  norm_num at h2
  linarith

/-- A number field other than `ℚ` has `|d_K| ≥ 3`. -/
theorem three_le_abs_discr (K : Type*) [Field K] [NumberField K]
    (h : 1 < Module.finrank ℚ K) : (3 : ℝ) ≤ |(discr K : ℝ)| := by
  have h2 : (2 : ℤ) < |discr K| := abs_discr_gt_two h
  have h3 : (3 : ℤ) ≤ |discr K| := by omega
  have : ((3 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := Int.cast_le.mpr h3
  simpa using this

/-- Minkowski: `[K:ℚ] ≤ 2 log |d_K|` for a number field `K ≠ ℚ`. -/
theorem finrank_le_two_mul_log_discr (K : Type*) [Field K] [NumberField K]
    (h : 1 < Module.finrank ℚ K) :
    (Module.finrank ℚ K : ℝ) ≤ 2 * Real.log |(discr K : ℝ)| := by
  have h3 := three_le_abs_discr K h
  have hl3 := Real.log_three_gt_d9
  have hl2 := Real.log_two_lt_d9
  norm_num at hl3 hl2
  rcases Nat.lt_or_ge (Module.finrank ℚ K) 3 with hn | hn
  · -- degree 2
    have hn2 : Module.finrank ℚ K = 2 := by omega
    have : Real.log 3 ≤ Real.log |(discr K : ℝ)| := Real.log_le_log (by norm_num) h3
    rw [hn2]
    push_cast
    linarith
  · -- degree ≥ 3
    have hge : (4 / 9 : ℝ) * (3 * π / 4) ^ Module.finrank ℚ K ≤ |(discr K : ℝ)| := by
      have := abs_discr_ge h
      rw [← Int.cast_abs]
      exact this
    have hpi : (9 / 4 : ℝ) ≤ 3 * π / 4 := by linarith [Real.pi_gt_three]
    have hge' : (4 / 9 : ℝ) * (9 / 4) ^ Module.finrank ℚ K ≤ |(discr K : ℝ)| := by
      refine le_trans ?_ hge
      gcongr
    have hlog := Real.log_le_log (by positivity) hge'
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    have h94 : Real.log (9 / 4 : ℝ) = 2 * Real.log 3 - 2 * Real.log 2 := by
      rw [show (9 / 4 : ℝ) = 3 ^ 2 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    have h49 : Real.log (4 / 9 : ℝ) = -Real.log (9 / 4 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    have hn' : (3 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hn
    have hL : (0.81 : ℝ) ≤ Real.log (9 / 4 : ℝ) := by rw [h94]; norm_num; linarith
    rw [h49] at hlog
    nlinarith

/-- For a totally complex field, `2 r₂ = [K:ℚ]`. -/
theorem nrComplexPlaces_eq_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] :
    2 * InfinitePlace.nrComplexPlaces K = Module.finrank ℚ K :=
  (IsTotallyComplex.finrank K).symm

end Chebotarev.SL

#print axioms Chebotarev.SL.re_logDeriv_Gammaℂ_two_nonpos
#print axioms Chebotarev.SL.finrank_le_two_mul_log_discr
#print axioms Chebotarev.SL.three_le_abs_discr
#print axioms Chebotarev.SL.nrComplexPlaces_eq_of_isTotallyComplex
