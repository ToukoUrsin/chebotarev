/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.GrowthOrderOne

/-!
# Facts about Γ_ℝ and the general-signature growth lemma

* `Chebotarev.GR.Gammaℝ_ne_zero_of_not_neg_nat`, `Chebotarev.GR.analyticOrderAt_Gammaℝ_inv`:
  `1/Γ_ℝ` has simple zeros exactly at `0, -2, -4, …`.
* `Chebotarev.GR.logDeriv_Gammaℝ_two`: `Γ_ℝ'/Γ_ℝ(2) = -(log π + γ)/2`.
* `Chebotarev.GR.growth_order_one_gen`: order-one growth of `G = s H` for a general signature.
-/

open scoped Real

namespace Chebotarev.GR

/-- `(Γ s)⁻¹ = (∏_{j<n} (s + j)) · (Γ (s + n))⁻¹`, valid for all `s`
(copied from `Chebotarev.ZS3.Gamma_inv_prod`). -/
lemma Gamma_inv_prod (n : ℕ) (s : ℂ) :
    (Complex.Gamma s)⁻¹ =
      (∏ j ∈ Finset.range n, (s + (j : ℂ))) * (Complex.Gamma (s + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : s + ((n + 1 : ℕ) : ℂ) = s + n + 1 := by push_cast; ring
    rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + n),
      Finset.prod_range_succ, e]
    ring

lemma differentiable_prod_half_shift (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ∏ j ∈ Finset.range k, (s / 2 + (j : ℂ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul (by fun_prop)

lemma pi_cpow_ne_zero (s : ℂ) : (π : ℂ) ^ s ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  exact Complex.exp_ne_zero _

/-- `Γ_ℝ(s)⁻¹ = π^(s/2) · Γ(s/2)⁻¹`, valid for all `s`. -/
lemma Gammaℝ_inv_eq (s : ℂ) :
    (Complex.Gammaℝ s)⁻¹ = (π : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ := by
  rw [Complex.Gammaℝ_def, mul_inv, show -s / 2 = -(s / 2) by ring, Complex.cpow_neg, inv_inv]

/-- `Γ_ℝ` does not vanish away from the non-positive integers. -/
theorem Gammaℝ_ne_zero_of_not_neg_nat {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    Complex.Gammaℝ s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
  exact hs (2 * n) (by rw [hn]; push_cast; ring)

/-- `Γ_ℝ` does not vanish at the odd non-positive integers. -/
theorem Gammaℝ_neg_nat_ne_zero_of_odd {k : ℕ} (hk : ¬ Even k) :
    Complex.Gammaℝ (-(k : ℂ)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
  have h' : (k : ℂ) = ((2 * n : ℕ) : ℂ) := by push_cast; linear_combination -hn
  exact hk ⟨n, by have := Nat.cast_injective h'; omega⟩

/-- `1/Γ_ℝ` has simple zeros exactly at `0, -2, -4, …` -/
theorem analyticOrderAt_Gammaℝ_inv (k : ℕ) :
    analyticOrderAt (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) (-(k : ℂ)) = if Even k then 1 else 0 := by
  have hf : AnalyticAt ℂ (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) (-(k : ℂ)) :=
    Complex.differentiable_Gammaℝ_inv.analyticAt _
  split_ifs with hk
  · obtain ⟨m, hm⟩ := hk
    obtain ⟨g, hgdef⟩ : ∃ g : ℂ → ℂ, ∀ s, g s = (π : ℂ) ^ (s / 2) *
        (2⁻¹ * ((∏ j ∈ Finset.range m, (s / 2 + (j : ℂ))) *
          (Complex.Gamma (s / 2 + m + 1))⁻¹)) :=
      ⟨_, fun _ ↦ rfl⟩
    have hg : Differentiable ℂ g := by
      have h1 : Differentiable ℂ (fun s : ℂ ↦ (π : ℂ) ^ (s / 2)) :=
        Differentiable.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have h3 : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma (s / 2 + m + 1))⁻¹) :=
        Complex.differentiable_one_div_Gamma.comp (by fun_prop)
      have e : g = fun s ↦ (π : ℂ) ^ (s / 2) *
          (2⁻¹ * ((∏ j ∈ Finset.range m, (s / 2 + (j : ℂ))) *
            (Complex.Gamma (s / 2 + m + 1))⁻¹)) :=
        funext hgdef
      rw [e]
      exact h1.mul ((differentiable_const _).mul ((differentiable_prod_half_shift m).mul h3))
    have hkm : (k : ℂ) = 2 * (m : ℂ) := by rw [hm]; push_cast; ring
    have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := by simp
    rw [h1, hf.analyticOrderAt_eq_natCast]
    refine ⟨g, hg.analyticAt _, ?_, Filter.Eventually.of_forall fun s ↦ ?_⟩
    · rw [hgdef]
      refine mul_ne_zero (pi_cpow_ne_zero _)
        (mul_ne_zero (inv_ne_zero two_ne_zero) (mul_ne_zero ?_ ?_))
      · rw [Finset.prod_ne_zero_iff]
        intro j hj h
        have hjm : j < m := Finset.mem_range.mp hj
        have h' : (j : ℂ) = (m : ℂ) := by rw [hkm] at h; linear_combination h
        exact hjm.ne (by exact_mod_cast h')
      · have e : -(k : ℂ) / 2 + m + 1 = 1 := by rw [hkm]; ring
        rw [e, Complex.Gamma_one]
        simp
    · have e : s / 2 + ((m + 1 : ℕ) : ℂ) = s / 2 + m + 1 := by push_cast; ring
      rw [Gammaℝ_inv_eq, Gamma_inv_prod (m + 1) (s / 2), Finset.prod_range_succ, e, hgdef, hkm]
      simp only [smul_eq_mul, pow_one, sub_neg_eq_add]
      ring
  · rw [hf.analyticOrderAt_eq_zero]
    exact inv_ne_zero (Gammaℝ_neg_nat_ne_zero_of_odd hk)

/-- `Γ_ℝ'/Γ_ℝ(2) = -(log π + γ)/2`. -/
theorem logDeriv_Gammaℝ_two :
    logDeriv Complex.Gammaℝ 2 =
      ((-(Real.log Real.pi + Real.eulerMascheroniConstant) / 2 : ℝ) : ℂ) := by
  have hc : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have e22 : (2 : ℂ) / 2 = 1 := by norm_num
  have hd : HasDerivAt (fun s : ℂ => (π : ℂ) ^ (-s / 2))
      ((π : ℂ) ^ (-(2 : ℂ) / 2) * Complex.log π * (-1 / 2)) 2 :=
    ((hasDerivAt_neg' (2 : ℂ)).div_const 2).const_cpow (Or.inl hc)
  have hl : logDeriv (fun s : ℂ => (π : ℂ) ^ (-s / 2)) 2 = -Complex.log π / 2 := by
    rw [logDeriv_apply, hd.deriv]
    have := pi_cpow_ne_zero (-(2 : ℂ) / 2)
    field_simp
  have hin : HasDerivAt (fun s : ℂ => s / 2) (1 / 2) 2 :=
    (hasDerivAt_id' (2 : ℂ)).div_const 2
  have hG1 : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) 1 :=
    (Complex.differentiableAt_Gamma 1 h1).hasDerivAt
  have hd2 : HasDerivAt (fun s : ℂ => Complex.Gamma (s / 2))
      (deriv Complex.Gamma 1 * (1 / 2)) 2 :=
    HasDerivAt.comp_of_eq (h := fun s : ℂ => s / 2) (2 : ℂ) hG1 hin e22.symm
  have hl2 : logDeriv (fun s : ℂ => Complex.Gamma (s / 2)) 2 =
      -(Real.eulerMascheroniConstant : ℂ) / 2 := by
    have hdig : deriv Complex.Gamma 1 = -(Real.eulerMascheroniConstant : ℂ) := by
      have := Complex.digamma_one
      rwa [Complex.digamma_def, logDeriv_apply, Complex.Gamma_one, div_one] at this
    rw [logDeriv_apply, hd2.deriv, e22, Complex.Gamma_one, hdig]
    ring
  have hG : Complex.Gammaℝ = fun s => (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    funext s
    exact Complex.Gammaℝ_def s
  have hlog : Complex.log π = ((Real.log π : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hmul : logDeriv (fun s : ℂ => (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) 2 =
      logDeriv (fun s : ℂ => (π : ℂ) ^ (-s / 2)) 2 +
        logDeriv (fun s : ℂ => Complex.Gamma (s / 2)) 2 :=
    logDeriv_fun_mul (f := fun s : ℂ => (π : ℂ) ^ (-s / 2))
      (g := fun s : ℂ => Complex.Gamma (s / 2)) (2 : ℂ)
      (pi_cpow_ne_zero _) (by rw [e22, Complex.Gamma_one]; exact one_ne_zero)
      hd.differentiableAt hd2.differentiableAt
  rw [hG, hmul, hl, hl2, hlog]
  push_cast
  ring

theorem re_logDeriv_Gammaℝ_two_le :
    (logDeriv Complex.Gammaℝ 2).re ≤ -(Real.log Real.pi + 1 / 2) / 2 := by
  rw [logDeriv_Gammaℝ_two, Complex.ofReal_re]
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith

/-- `‖Γ_ℝ(s)⁻¹‖ = π^(Re s / 2) · ‖Γ(s/2)⁻¹‖` (valid everywhere, as `0⁻¹ = 0`). -/
lemma norm_inv_Gammaℝ (s : ℂ) :
    ‖(Complex.Gammaℝ s)⁻¹‖ = π ^ (s.re / 2) * ‖(Complex.Gamma (s / 2))⁻¹‖ := by
  have hre : (s / 2).re = s.re / 2 := by simp
  rw [Complex.Gammaℝ_def, mul_inv, show -s / 2 = -(s / 2) by ring, Complex.cpow_neg, inv_inv,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hre]

/-- `‖Γ_ℝ(s)⁻¹‖ ≤ exp ((9/2 + log π) · ‖s‖ · (1 + log (‖s‖ + 1)))`. -/
lemma inv_Gammaℝ_exp (s : ℂ) :
    ‖(Complex.Gammaℝ s)⁻¹‖ ≤
      Real.exp ((9 / 2 + Real.log π) * ‖s‖ * (1 + Real.log (‖s‖ + 1))) := by
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hl : 0 ≤ Real.log π := Real.log_nonneg hpi1
  have hR : 0 ≤ ‖s‖ := norm_nonneg s
  have hL : 0 ≤ Real.log (‖s‖ + 1) := Real.log_nonneg (by linarith)
  have h2 : π ^ (s.re / 2) ≤ Real.exp (Real.log π * ‖s‖) := by
    rw [Real.rpow_def_of_pos Real.pi_pos]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith [Complex.re_le_norm s]) hl
  have h3 : 0 ≤ π ^ (s.re / 2) := Real.rpow_nonneg Real.pi_pos.le _
  have hn : ‖s / 2‖ = ‖s‖ / 2 := by simp
  have h4 : ‖(Complex.Gamma (s / 2))⁻¹‖ ≤
      Real.exp (9 / 2 * ‖s‖ * (1 + Real.log (‖s‖ + 1))) := by
    refine (Chebotarev.GO.inv_Gamma_exp (s / 2)).trans (Real.exp_le_exp.mpr ?_)
    rw [hn]
    have hL' : Real.log (‖s‖ / 2 + 1) ≤ Real.log (‖s‖ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hL'0 : 0 ≤ Real.log (‖s‖ / 2 + 1) := Real.log_nonneg (by linarith)
    have : 9 / 2 * (‖s‖ / 2) * (1 + Real.log (‖s‖ / 2 + 1)) ≤
        9 / 2 * ‖s‖ * (1 + Real.log (‖s‖ + 1)) := by
      gcongr
      linarith
    exact this
  rw [norm_inv_Gammaℝ]
  calc π ^ (s.re / 2) * ‖(Complex.Gamma (s / 2))⁻¹‖
      ≤ Real.exp (Real.log π * ‖s‖) *
          Real.exp (9 / 2 * ‖s‖ * (1 + Real.log (‖s‖ + 1))) :=
        mul_le_mul h2 h4 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (Real.log π * ‖s‖ + 9 / 2 * ‖s‖ * (1 + Real.log (‖s‖ + 1))) := by
        rw [Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (mul_nonneg hl hR) hL]

/-- **1/Γ_ℝ has order at most one.** -/
theorem inv_Gammaℝ_order_one : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
    ‖(Complex.Gammaℝ s)⁻¹‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)) := by
  intro ε hε
  have hl : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
  obtain ⟨C, hC⟩ := Chebotarev.GO.absorb_log ε (9 / 2 + Real.log π) hε (by linarith)
  refine ⟨Real.exp C, fun s => ?_⟩
  rw [← Real.exp_add]
  exact (inv_Gammaℝ_exp s).trans (Real.exp_le_exp.mpr (hC _ (norm_nonneg s)))

/-- Order-one growth of `G = s H`, general signature (generalises `GO.growth_order_one`). -/
theorem growth_order_one_gen (H E : ℂ → ℂ) (D : ℝ) (r₁ r₂ : ℕ) (hD : 1 ≤ D)
    (hEgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)))
    (hrel : ∀ s : ℂ, s * H s = E s * (D : ℂ) ^ (-s / 2) * ((Complex.Gammaℝ s)⁻¹) ^ r₁ *
      ((Complex.Gammaℂ s)⁻¹) ^ r₂) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖s * H s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨CE, hCE⟩ := hEgrowth (ε / 2) (by positivity)
  have hCE0 : 0 ≤ CE :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (E 0)).trans (hCE 0)) (Real.exp_pos _)
  have hl : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlπ : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hl2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 9 / 2 + Real.log π := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 9 / 2 + Real.log (2 * π) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.log D / 2 + r₁ * a + r₂ * b := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C1, hC1⟩ := Chebotarev.GO.absorb_log (ε / 2) K (by positivity) hK0
  obtain ⟨C2, hC2⟩ := Chebotarev.GO.absorb_pow ε 2 hε (by norm_num)
  refine ⟨CE * Real.exp (C1 + C2), fun s => ?_⟩
  have hR : 0 ≤ ‖s‖ := norm_nonneg s
  have hL : 0 ≤ Real.log (‖s‖ + 1) := Real.log_nonneg (by linarith)
  have hE0 : 0 ≤ CE * Real.exp (‖s‖ ^ (1 + ε / 2)) := (norm_nonneg _).trans (hCE s)
  have hΓR : ‖(Complex.Gammaℝ s)⁻¹‖ ≤ Real.exp (a * ‖s‖ * (1 + Real.log (‖s‖ + 1))) := by
    rw [ha]; exact inv_Gammaℝ_exp s
  have hΓC : ‖(Complex.Gammaℂ s)⁻¹‖ ≤ Real.exp (b * ‖s‖ * (1 + Real.log (‖s‖ + 1))) := by
    rw [hb]; exact Chebotarev.GO.inv_Gammaℂ_exp s
  rw [hrel s, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖E s‖ * ‖(D : ℂ) ^ (-s / 2)‖ * ‖(Complex.Gammaℝ s)⁻¹‖ ^ r₁ *
        ‖(Complex.Gammaℂ s)⁻¹‖ ^ r₂
      ≤ (CE * Real.exp (‖s‖ ^ (1 + ε / 2))) * Real.exp (Real.log D / 2 * ‖s‖) *
          (Real.exp (a * ‖s‖ * (1 + Real.log (‖s‖ + 1)))) ^ r₁ *
          (Real.exp (b * ‖s‖ * (1 + Real.log (‖s‖ + 1)))) ^ r₂ :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul (hCE s) (Chebotarev.GO.norm_D_cpow D hD s) (norm_nonneg _) hE0)
            (pow_le_pow_left₀ (norm_nonneg _) hΓR r₁)
            (by positivity) (mul_nonneg hE0 (Real.exp_pos _).le))
          (pow_le_pow_left₀ (norm_nonneg _) hΓC r₂)
          (by positivity)
          (mul_nonneg (mul_nonneg hE0 (Real.exp_pos _).le) (by positivity))
    _ = CE * Real.exp (‖s‖ ^ (1 + ε / 2) + Real.log D / 2 * ‖s‖ +
          r₁ * (a * ‖s‖ * (1 + Real.log (‖s‖ + 1))) +
          r₂ * (b * ‖s‖ * (1 + Real.log (‖s‖ + 1)))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ CE * Real.exp (C1 + C2 + ‖s‖ ^ (1 + ε)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCE0
        have h1 := hC1 ‖s‖ hR
        have h2 := hC2 ‖s‖ hR
        rw [hK] at h1
        nlinarith [mul_nonneg (mul_nonneg hl hR) hL]
    _ = _ := by rw [Real.exp_add]; ring

end Chebotarev.GR

#print axioms Chebotarev.GR.Gammaℝ_ne_zero_of_not_neg_nat
#print axioms Chebotarev.GR.analyticOrderAt_Gammaℝ_inv
#print axioms Chebotarev.GR.logDeriv_Gammaℝ_two
#print axioms Chebotarev.GR.re_logDeriv_Gammaℝ_two_le
#print axioms Chebotarev.GR.growth_order_one_gen
