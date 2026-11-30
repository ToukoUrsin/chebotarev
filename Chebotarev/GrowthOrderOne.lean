/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.GammaGrowthA

/-!
# Growth of order one for 1/Γ and for G(s) = s·H(s)

From the explicit bound `Chebotarev.GGA.inv_Gamma_le` we deduce
`‖(Γ s)⁻¹‖ ≤ C_ε exp (‖s‖ ^ (1 + ε))` for every real `ε > 0`, and the same type of bound for
`s * H s = E s * D ^ (-s/2) * (Γ_ℂ(s)⁻¹) ^ r` whenever `E` satisfies it.
-/

namespace Chebotarev.GO

/-- Absorbing `t log t`: `K t (1 + log (t+1)) ≤ C + t^(1+ε)` on `t ≥ 0`. -/
lemma absorb_log (ε K : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → K * t * (1 + Real.log (t + 1)) ≤ C + t ^ (1 + ε) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hε2 : δ + δ = ε := by rw [hδ]; ring
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K * (2 + 1 / δ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 1 (M ^ (1 / δ)) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ le_max_left _ _
  have hT2 : M ^ (1 / δ) ≤ T := hT ▸ le_max_right _ _
  refine ⟨K * T * (1 + Real.log (T + 1)), fun t ht => ?_⟩
  have hC : 0 ≤ K * T * (1 + Real.log (T + 1)) := by
    have : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
    positivity
  rcases le_total t T with h | h
  · have h1 : Real.log (t + 1) ≤ Real.log (T + 1) := Real.log_le_log (by linarith) (by linarith)
    have h2 : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
    have h3 : K * t * (1 + Real.log (t + 1)) ≤ K * T * (1 + Real.log (T + 1)) := by gcongr
    have h4 : 0 ≤ t ^ (1 + ε) := Real.rpow_nonneg ht _
    linarith
  · have ht1 : 1 ≤ t := hT1.trans h
    have ht0 : 0 < t := by linarith
    have hMt : M ≤ t ^ δ := by
      calc M = (M ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hM0, one_div, inv_mul_cancel₀ hδ0.ne', Real.rpow_one]
        _ ≤ t ^ δ := Real.rpow_le_rpow (by positivity) (hT2.trans h) hδ0.le
    have hlog : 1 + Real.log (t + 1) ≤ (2 + 1 / δ) * t ^ δ := by
      have h1 : Real.log (t + 1) ≤ Real.log 2 + Real.log t := by
        rw [← Real.log_mul (by norm_num) ht0.ne']
        exact Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      have h3 : Real.log t ≤ t ^ δ / δ := Real.log_le_rpow_div ht0.le hδ0
      have h4 : 1 ≤ t ^ δ := Real.one_le_rpow ht1 hδ0.le
      have h5 : (2 + 1 / δ) * t ^ δ = 2 * t ^ δ + t ^ δ / δ := by ring
      linarith
    have hpow : t ^ (1 + ε) = t * (t ^ δ * t ^ δ) := by
      rw [← hε2, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one]
    have htd : 0 ≤ t ^ δ := Real.rpow_nonneg ht0.le _
    calc K * t * (1 + Real.log (t + 1)) ≤ K * t * ((2 + 1 / δ) * t ^ δ) := by gcongr
      _ = t * (M * t ^ δ) := by rw [hM]; ring
      _ ≤ t * (t ^ δ * t ^ δ) := by gcongr
      _ = t ^ (1 + ε) := hpow.symm
      _ ≤ _ := by linarith

/-- Absorbing a constant factor: `m t^(1+ε/2) ≤ C + t^(1+ε)` on `t ≥ 0`. -/
lemma absorb_pow (ε m : ℝ) (hε : 0 < ε) (hm : 0 ≤ m) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → m * t ^ (1 + ε / 2) ≤ C + t ^ (1 + ε) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hε2 : δ + δ = ε := by rw [hδ]; ring
  rw [← hδ]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 1 (m ^ (1 / δ)) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ le_max_left _ _
  have hT2 : m ^ (1 / δ) ≤ T := hT ▸ le_max_right _ _
  refine ⟨m * T ^ (1 + δ), fun t ht => ?_⟩
  have hC : 0 ≤ m * T ^ (1 + δ) := by positivity
  rcases le_total t T with h | h
  · have h3 : m * t ^ (1 + δ) ≤ m * T ^ (1 + δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht h (by linarith)) hm
    have h4 : 0 ≤ t ^ (1 + ε) := Real.rpow_nonneg ht _
    linarith
  · have ht0 : 0 < t := by linarith
    have hMt : m ≤ t ^ δ := by
      calc m = (m ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hm, one_div, inv_mul_cancel₀ hδ0.ne', Real.rpow_one]
        _ ≤ t ^ δ := Real.rpow_le_rpow (by positivity) (hT2.trans h) hδ0.le
    have htd : 0 ≤ t ^ δ := Real.rpow_nonneg ht0.le _
    have hpow : t ^ (1 + ε) = t * (t ^ δ * t ^ δ) := by
      rw [← hε2, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one]
    calc m * t ^ (1 + δ) = t * (m * t ^ δ) := by
          rw [Real.rpow_add ht0, Real.rpow_one]; ring
      _ ≤ t * (t ^ δ * t ^ δ) := by gcongr
      _ = t ^ (1 + ε) := hpow.symm
      _ ≤ _ := by linarith

/-- `‖(Γ s)⁻¹‖ ≤ exp (9/2 · ‖s‖ · (1 + log (‖s‖ + 1)))`. -/
lemma inv_Gamma_exp (s : ℂ) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ Real.exp (9 / 2 * ‖s‖ * (1 + Real.log (‖s‖ + 1))) := by
  refine (Chebotarev.GGA.inv_Gamma_le s).trans ?_
  have hR : 0 ≤ ‖s‖ := norm_nonneg s
  generalize ‖s‖ = R at hR ⊢
  have hL : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
  calc R * Real.exp (R * (2 * (1 + Real.log (R + 1)) + 3 / 2))
      ≤ Real.exp R * Real.exp (R * (2 * (1 + Real.log (R + 1)) + 3 / 2)) := by
        gcongr; linarith [Real.add_one_le_exp R]
    _ = Real.exp (R + R * (2 * (1 + Real.log (R + 1)) + 3 / 2)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hR hL]

/-- `‖Γ_ℂ(s)⁻¹‖ = (2π)^(Re s) / 2 · ‖Γ(s)⁻¹‖` (valid everywhere, as `0⁻¹ = 0`). -/
lemma norm_inv_Gammaℂ (s : ℂ) :
    ‖(Complex.Gammaℂ s)⁻¹‖ = 2⁻¹ * (2 * Real.pi) ^ s.re * ‖(Complex.Gamma s)⁻¹‖ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.Gammaℂ_def, hcast]
  simp only [mul_inv, norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos h2pi,
    Complex.neg_re, Real.rpow_neg h2pi.le, inv_inv]
  simp

/-- `‖Γ_ℂ(s)⁻¹‖ ≤ exp ((9/2 + log 2π) · ‖s‖ · (1 + log (‖s‖ + 1)))`. -/
lemma inv_Gammaℂ_exp (s : ℂ) :
    ‖(Complex.Gammaℂ s)⁻¹‖ ≤
      Real.exp ((9 / 2 + Real.log (2 * Real.pi)) * ‖s‖ * (1 + Real.log (‖s‖ + 1))) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hl : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi1
  have hR : 0 ≤ ‖s‖ := norm_nonneg s
  have hL : 0 ≤ Real.log (‖s‖ + 1) := Real.log_nonneg (by linarith)
  have h2 : (2 * Real.pi) ^ s.re ≤ Real.exp (Real.log (2 * Real.pi) * ‖s‖) := by
    rw [Real.rpow_def_of_pos h2pi]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm s) hl
  have h3 : 0 ≤ (2 * Real.pi) ^ s.re := Real.rpow_nonneg h2pi.le _
  rw [norm_inv_Gammaℂ]
  calc 2⁻¹ * (2 * Real.pi) ^ s.re * ‖(Complex.Gamma s)⁻¹‖
      ≤ 1 * Real.exp (Real.log (2 * Real.pi) * ‖s‖) *
          Real.exp (9 / 2 * ‖s‖ * (1 + Real.log (‖s‖ + 1))) :=
        mul_le_mul (mul_le_mul (by norm_num) h2 h3 (by norm_num)) (inv_Gamma_exp s)
          (norm_nonneg _) (by positivity)
    _ = Real.exp (Real.log (2 * Real.pi) * ‖s‖ + 9 / 2 * ‖s‖ * (1 + Real.log (‖s‖ + 1))) := by
        rw [one_mul, Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (mul_nonneg hl hR) hL]

/-- `‖D^(-s/2)‖ ≤ exp (log D / 2 · ‖s‖)` for `D ≥ 1`. -/
lemma norm_D_cpow (D : ℝ) (hD : 1 ≤ D) (s : ℂ) :
    ‖(D : ℂ) ^ (-s / 2)‖ ≤ Real.exp (Real.log D / 2 * ‖s‖) := by
  have hD0 : 0 < D := by linarith
  have hre : (-s / 2).re = -s.re / 2 := by simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hD0, Real.rpow_def_of_pos hD0, hre]
  apply Real.exp_le_exp.mpr
  have h1 : -s.re ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    linarith [neg_abs_le s.re]
  have hl : 0 ≤ Real.log D := Real.log_nonneg hD
  nlinarith [mul_le_mul_of_nonneg_left h1 hl]

/-- **1/Γ has order at most one.** -/
theorem inv_Gamma_order_one : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
    ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨C, hC⟩ := absorb_log ε (9 / 2) hε (by norm_num)
  refine ⟨Real.exp C, fun s => ?_⟩
  rw [← Real.exp_add]
  exact (inv_Gamma_exp s).trans (Real.exp_le_exp.mpr (hC _ (norm_nonneg s)))

/-- **G(s) = s·H(s) has order at most one**, given the factorisation through `E`. -/
theorem growth_order_one (H E : ℂ → ℂ) (D : ℝ) (r : ℕ) (hD : 1 ≤ D)
    (hEgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)))
    (hrel : ∀ s : ℂ, s * H s = E s * (D : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖s * H s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨CE, hCE⟩ := hEgrowth (ε / 2) (by positivity)
  have hCE0 : 0 ≤ CE :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (E 0)).trans (hCE 0)) (Real.exp_pos _)
  have hl : 0 ≤ Real.log D := Real.log_nonneg hD
  have hl2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.log D / 2 + r * (9 / 2 + Real.log (2 * Real.pi)) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C1, hC1⟩ := absorb_log (ε / 2) K (by positivity) hK0
  obtain ⟨C2, hC2⟩ := absorb_pow ε 2 hε (by norm_num)
  refine ⟨CE * Real.exp (C1 + C2), fun s => ?_⟩
  have hR : 0 ≤ ‖s‖ := norm_nonneg s
  have hL : 0 ≤ Real.log (‖s‖ + 1) := Real.log_nonneg (by linarith)
  have hE0 : 0 ≤ CE * Real.exp (‖s‖ ^ (1 + ε / 2)) := (norm_nonneg _).trans (hCE s)
  rw [hrel s, norm_mul, norm_mul, norm_pow]
  calc ‖E s‖ * ‖(D : ℂ) ^ (-s / 2)‖ * ‖(Complex.Gammaℂ s)⁻¹‖ ^ r
      ≤ (CE * Real.exp (‖s‖ ^ (1 + ε / 2))) * Real.exp (Real.log D / 2 * ‖s‖) *
          (Real.exp ((9 / 2 + Real.log (2 * Real.pi)) * ‖s‖ *
            (1 + Real.log (‖s‖ + 1)))) ^ r :=
        mul_le_mul (mul_le_mul (hCE s) (norm_D_cpow D hD s) (norm_nonneg _) hE0)
          (pow_le_pow_left₀ (norm_nonneg _) (inv_Gammaℂ_exp s) r)
          (by positivity) (mul_nonneg hE0 (Real.exp_pos _).le)
    _ = CE * Real.exp (‖s‖ ^ (1 + ε / 2) + Real.log D / 2 * ‖s‖ +
          r * ((9 / 2 + Real.log (2 * Real.pi)) * ‖s‖ * (1 + Real.log (‖s‖ + 1)))) := by
        rw [← Real.exp_nat_mul, Real.exp_add, Real.exp_add]; ring
    _ ≤ CE * Real.exp (C1 + C2 + ‖s‖ ^ (1 + ε)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCE0
        have h1 := hC1 ‖s‖ hR
        have h2 := hC2 ‖s‖ hR
        rw [hK] at h1
        nlinarith [mul_nonneg (mul_nonneg hl hR) hL]
    _ = _ := by rw [Real.exp_add]; ring

/-- **Both `E` and `G(s) = s·H(s)` have order `< 2`** (the form consumed by HadamardLite). -/
theorem growth_lt_two (H E : ℂ → ℂ) (D : ℝ) (r : ℕ) (hD : 1 ≤ D)
    (hEgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)))
    (hrel : ∀ s : ℂ, s * H s = E s * (D : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r) :
    (∃ C c a : ℝ, a < 2 ∧ ∀ z : ℂ, ‖E z‖ ≤ C * Real.exp (c * ‖z‖ ^ a)) ∧
    (∃ C c a : ℝ, a < 2 ∧ ∀ z : ℂ, ‖z * H z‖ ≤ C * Real.exp (c * ‖z‖ ^ a)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hEgrowth (1 / 2) (by norm_num)
    exact ⟨C, 1, 1 + 1 / 2, by norm_num, fun z => by rw [one_mul]; exact hC z⟩
  · obtain ⟨C, hC⟩ := growth_order_one H E D r hD hEgrowth hrel (1 / 2) (by norm_num)
    exact ⟨C, 1, 1 + 1 / 2, by norm_num, fun z => by rw [one_mul]; exact hC z⟩

end Chebotarev.GO

#print axioms Chebotarev.GO.inv_Gamma_order_one
#print axioms Chebotarev.GO.growth_order_one
#print axioms Chebotarev.GO.growth_lt_two
