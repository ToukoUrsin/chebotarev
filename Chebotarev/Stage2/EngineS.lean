/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.Defs3
import Chebotarev.Stage2.FactorZeros
import Chebotarev.ExplicitFormulaBSA
import Chebotarev.KernelBoundsBS
import Chebotarev.Stage2.FinalInequality2S

/-!
# Stage 2 engine: from the factor data to a small selected index

Bookkeeping glue of `S2.FZ.combined_zero_sum` (zeros of a finite product, weighted Hadamard
expansions), `EF3A.explicit_formula_bs` (explicit formula for the Bach–Sorenson kernel), the
kernel bounds `KB3.*` and the sharp final inequality `S2.FI2S.exists_sel_le_bs` (Bach–Sorenson constants, any signature).
-/

open Chebotarev

namespace Chebotarev.S2.EngineS

open Classical in
/-- **Stage 2 engine**: the factor-wise Hadamard expansions, the Dirichlet series of the
logarithmic derivatives on `Re s = 2`, orthogonality of the weights `u` off the selected indices,
and the bounds on critical zeros and on bad prime powers give an index `i` with `clean i`,
`sel i` and `t i ≤ (4 log D + 2.5 n + 5)^2`. -/
theorem exists_sel_le_of_factors {X : Type*} [Fintype X] {ι : Type*}
    (f : X → ℂ → ℂ) (F : ℂ → ℂ) (u : X → ℂ) (χ₀ : X)
    (t ℓ w : ι → ℝ) (c : X → ι → ℂ) (M : ℂ → ℝ) (sel clean : ι → Prop) (D n r₁ r₂ : ℝ)
    (hD : 3 ≤ D) (hn2 : 2 ≤ n) (hn : n ≤ 2 * Real.log D)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hnr : n = r₁ + 2 * r₂)
    (hf : ∀ χ, Differentiable ℂ (f χ)) (hF : ∀ z, F z = ∏ χ, f χ z)
    (hu : ∀ χ, ‖u χ‖ ≤ 1) (hu0 : u χ₀ = 1)
    (HL : ∀ χ, Summable (fun ρ : ℂ ↦ (zmult (f χ) ρ : ℝ) / (1 + ‖ρ‖) ^ 2) ∧
        ∀ z, f χ z ≠ 0 → HasSum (fun ρ : ℂ ↦ (zmult (f χ) ρ : ℂ) / (z - ρ) ^ 2)
          (-deriv (logDeriv (f χ)) z))
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hw : ∀ i, w i = ℓ i * Real.log (t i))
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (hc : ∀ χ i, ‖c χ i‖ ≤ 1)
    (hsumw : Summable (fun i ↦ w i * t i ^ (-(2 : ℝ))))
    (hlog2 : ∀ χ (s : ℂ), s.re = 2 → f χ s ≠ 0 ∧
      deriv (logDeriv (f χ)) s = ∑' i, c χ i * (w i : ℂ) * (t i : ℂ) ^ (-s)
        - (if χ = χ₀ then 1 / (s - 1) ^ 2 else 0))
    (horth : ∀ i, clean i → ¬ sel i → ∑ χ, u χ * c χ i = 0)
    (hFM : ∀ ρ, (zmult F ρ : ℝ) ≤ M ρ)
    (hzeros : ∀ ρ, M ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (htriv : ∀ k : ℕ, M (-(k : ℂ)) ≤ r₂ + (if Even k then r₁ else 0))
    (hcritsum : Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then M ρ / ‖ρ + 1‖ ^ 2 else 0))
    (hcrit : ∑' ρ : ℂ, (if ρ.re = 1 / 2 then M ρ / ‖ρ + 1‖ ^ 2 else 0)
        ≤ 1 + Real.log D / 3 - ((Real.log Real.pi + 1 / 2) / 3 * r₁
            + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * r₂))
    (hbad : ∀ x : ℝ, 2 ≤ x →
        (Fintype.card X : ℝ) * ∑' i, (if t i ≤ x ∧ ¬ clean i then ℓ i else 0)
        ≤ 2 * Real.log x * Real.log D / Real.log 2 + 2 * n * Real.sqrt x) :
    ∃ i, clean i ∧ sel i ∧ t i ≤ (4 * Real.log D + 2.5 * n + 5) ^ 2 := by
  -- nonvanishing of the product on `Re s = 2`
  have hFne2 : ∀ s : ℂ, s.re = 2 → F s ≠ 0 := by
    intro s hs
    rw [hF]
    exact Finset.prod_ne_zero_iff.2 fun χ _ ↦ (hlog2 χ s hs).1
  have hFne : ∃ z, F z ≠ 0 := ⟨2, hFne2 2 (by simp)⟩
  -- the combined multiplicities and coefficients
  let m : ℂ → ℂ := fun ρ ↦ ∑ χ, u χ * (zmult (f χ) ρ : ℂ)
  let a : ι → ℂ := fun i ↦ (∑ χ, u χ * c χ i) * (w i : ℂ)
  have H := FZ.combined_zero_sum f F u hf hF hFne hu HL
  have hmF : ∀ ρ, ‖m ρ‖ ≤ (zmult F ρ : ℝ) := H.2.2.1
  have hmsum : Summable (fun ρ : ℂ ↦ ‖m ρ‖ / (1 + ‖ρ‖) ^ 2) := H.2.2.2.1
  have hsumid : ∀ z, F z ≠ 0 → HasSum (fun ρ : ℂ ↦ m ρ / (z - ρ) ^ 2)
      (-∑ χ, u χ * deriv (logDeriv (f χ)) z) := H.2.2.2.2
  have ht0 : ∀ i, 0 < t i := fun i ↦ lt_of_lt_of_le one_pos (ht i)
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by
    rw [hw i]; exact mul_nonneg (hℓ i) (Real.log_nonneg (ht i))
  have hmM : ∀ ρ, ‖m ρ‖ ≤ M ρ := fun ρ ↦ (hmF ρ).trans (hFM ρ)
  have hmre : ∀ ρ, m ρ ≠ 0 → ρ.re ≤ 1 / 2 := by
    intro ρ hρ
    have hM : M ρ ≠ 0 := (lt_of_lt_of_le (norm_pos_iff.2 hρ) (hmM ρ)).ne'
    rcases hzeros ρ hM with h | ⟨k, rfl⟩
    · exact h.le
    · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp only [Complex.neg_re, Complex.natCast_re]
      linarith
  -- size of the coefficients
  have hsumc : ∀ i, ‖∑ χ, u χ * c χ i‖ ≤ (Fintype.card X : ℝ) := by
    intro i
    calc ‖∑ χ, u χ * c χ i‖ ≤ ∑ χ, ‖u χ * c χ i‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : X, (1 : ℝ) := Finset.sum_le_sum fun χ _ ↦ by
          rw [norm_mul]
          exact (mul_le_mul (hu χ) (hc χ i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = (Fintype.card X : ℝ) := by simp
  have ha' : ∀ i, ‖a i‖ ≤ (Fintype.card X : ℝ) * w i := by
    intro i
    show ‖(∑ χ, u χ * c χ i) * (w i : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 i)]
    exact mul_le_mul_of_nonneg_right (hsumc i) (hw0 i)
  have ha : ∀ i, ‖a i‖ ≤ (Fintype.card X : ℝ) * (ℓ i * Real.log (t i)) := fun i ↦ by
    rw [← hw i]; exact ha' i
  have hasum : Summable (fun i ↦ ‖a i‖ * t i ^ (-(2 : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (ht0 i).le _)) (fun i ↦ ?_)
      (hsumw.mul_left (Fintype.card X : ℝ))
    have h := mul_le_mul_of_nonneg_right (ha' i) (Real.rpow_nonneg (ht0 i).le (-(2 : ℝ)))
    rw [mul_assoc] at h
    exact h
  have hasel : ∀ i, clean i → a i ≠ 0 → sel i := by
    intro i hci hai
    by_contra hns
    refine hai ?_
    show (∑ χ, u χ * c χ i) * (w i : ℂ) = 0
    rw [horth i hci hns, zero_mul]
  -- the identity on `Re s = 2`
  have hid : ∀ s : ℂ, s.re = 2 → HasSum (fun ρ : ℂ ↦ m ρ / (s - ρ) ^ 2)
      ((0 : ℂ) / s ^ 2 + (1 : ℂ) / (s - 1) ^ 2 - ∑' i, a i * (t i : ℂ) ^ (-s)) := by
    intro s hs
    have hterm : ∀ χ, Summable (fun i ↦ c χ i * (w i : ℂ) * (t i : ℂ) ^ (-s)) := by
      intro χ
      refine Summable.of_norm_bounded hsumw (fun i ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 i),
        Complex.norm_cpow_eq_rpow_re_of_pos (ht0 i), Complex.neg_re, hs]
      have h1 : ‖c χ i‖ * w i ≤ w i := mul_le_of_le_one_left (hw0 i) (hc χ i)
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (ht0 i).le _)
    have hS : HasSum (fun i ↦ ∑ χ, u χ * (c χ i * (w i : ℂ) * (t i : ℂ) ^ (-s)))
        (∑ χ, u χ * ∑' i, c χ i * (w i : ℂ) * (t i : ℂ) ^ (-s)) :=
      hasSum_sum fun χ _ ↦ (hterm χ).hasSum.mul_left (u χ)
    have hS' : ∑' i, a i * (t i : ℂ) ^ (-s)
        = ∑ χ, u χ * ∑' i, c χ i * (w i : ℂ) * (t i : ℂ) ^ (-s) := by
      rw [← hS.tsum_eq]
      refine tsum_congr fun i ↦ ?_
      show (∑ χ, u χ * c χ i) * (w i : ℂ) * (t i : ℂ) ^ (-s) = _
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun χ _ ↦ by ring
    have hite : ∑ χ, (if χ = χ₀ then (1 : ℂ) / (s - 1) ^ 2 else 0) = 1 / (s - 1) ^ 2 := by
      rw [Finset.sum_eq_single χ₀ (fun χ _ h ↦ by simp [h])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hχ : ∀ χ, u χ * deriv (logDeriv (f χ)) s
        = u χ * ∑' i, c χ i * (w i : ℂ) * (t i : ℂ) ^ (-s)
          - (if χ = χ₀ then (1 : ℂ) / (s - 1) ^ 2 else 0) := by
      intro χ
      rw [(hlog2 χ s hs).2]
      split_ifs with h
      · rw [h, hu0]; ring
      · ring
    have h := hsumid s (hFne2 s hs)
    convert h using 1
    rw [hS', Finset.sum_congr rfl (fun χ _ ↦ hχ χ), Finset.sum_sub_distrib, hite]
    ring
  -- the explicit formula
  have hEF : ∀ x : ℝ, 1 < x → Summable (fun ρ : ℂ ↦ m ρ * bsInt x ρ) ∧
      ∑' i, a i * ((bsKer x (t i) : ℝ) : ℂ) = bsInt x 1 - ∑' ρ : ℂ, m ρ * bsInt x ρ := by
    intro x hx
    obtain ⟨h1, -, h3⟩ := EF3A.explicit_formula_bs t a m 0 1 ht hmre hmsum (c := 2)
      (by norm_num) hasum hid hx
    exact ⟨h1, by rw [h3]; ring⟩
  exact FI2S.exists_sel_le_bs t ℓ a m M sel clean D n r₁ r₂ (Fintype.card X : ℝ) hD hn2 hn
    (Nat.cast_nonneg _) hr₁ hr₂ hnr ht hℓ hfin ha hasel hmM hzeros htriv hcritsum hcrit hEF
    (fun x hx ↦ KB3.bsInt_one_lower hx) (fun x hx ω ↦ KB3.bsInt_real_nonneg hx ω)
    (fun x hx ↦ KB3.bsInt_zero_le hx) (fun x hx ω hω ↦ KB3.bsInt_le_of_le_neg_one hx hω)
    (fun x hx ω hω ↦ KB3.bsInt_le_of_lt_neg_one hx hω)
    (fun x hx ρ hρ ↦ KB3.norm_bsInt_critical hx hρ)
    (fun x u hu hux ↦ KB3.log_mul_bsKer_le hu hux) hbad

end Chebotarev.S2.EngineS

#print axioms Chebotarev.S2.EngineS.exists_sel_le_of_factors
