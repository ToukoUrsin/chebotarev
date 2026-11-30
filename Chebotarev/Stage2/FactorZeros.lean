/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# Zeros of a finite product of entire functions (Stage 2)

For entire `f χ` (`χ` in a finite type) with `F = ∏ χ, f χ` not identically zero:
* `zmult F ρ = ∑ χ, zmult (f χ) ρ`;
* every zero of a factor is a zero of `F`;
* for weights `‖u χ‖ ≤ 1`, the combined multiplicity `m ρ = ∑ χ, u χ * zmult (f χ) ρ` is dominated
  by `zmult F ρ`, and the Hadamard expansions of the factors combine linearly.
-/

namespace Chebotarev.S2.FZ

open Chebotarev

/-- An entire function that is not identically zero has finite order at every point.
(Copied from `Chebotarev/LogDerivSymm.lean`.) -/
lemma analyticOrderAt_ne_top_of_entire {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hne : ∃ z, E z ≠ 0) (ρ : ℂ) : analyticOrderAt E ρ ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hne
  have hA : AnalyticOnNhd ℂ E Set.univ := fun w _ => hE.analyticAt w
  have hz' : analyticOrderAt E z ≠ ⊤ := by
    rw [(hE.analyticAt z).analyticOrderAt_eq_zero.2 hz]; exact ENat.zero_ne_top
  exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ z)
    (Set.mem_univ ρ) hz'

/-- The order of a finite product of entire functions is the sum of the orders. -/
lemma analyticOrderAt_finset_prod {X : Type*} (f : X → ℂ → ℂ)
    (hf : ∀ χ, Differentiable ℂ (f χ)) (s : Finset X) (ρ : ℂ) :
    analyticOrderAt (fun z ↦ ∏ χ ∈ s, f χ z) ρ = ∑ χ ∈ s, analyticOrderAt (f χ) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have e : (fun z ↦ f a z * ∏ χ ∈ s, f χ z) = f a * (fun z ↦ ∏ χ ∈ s, f χ z) := rfl
    rw [e, analyticOrderAt_mul ((hf a).analyticAt ρ)
      (s.analyticAt_fun_prod fun χ _ ↦ (hf χ).analyticAt ρ), ih]

/-- Companion: the product is entire and no factor is identically zero. -/
theorem combined_zero_sum_companion {X : Type*} [Fintype X] (f : X → ℂ → ℂ) (F : ℂ → ℂ)
    (hf : ∀ χ, Differentiable ℂ (f χ)) (hF : ∀ z, F z = ∏ χ, f χ z) (hFne : ∃ z, F z ≠ 0) :
    Differentiable ℂ F ∧ ∀ χ, ∃ z, f χ z ≠ 0 := by
  constructor
  · have hFeq : F = fun z ↦ ∏ χ, f χ z := funext hF
    rw [hFeq]
    exact fun z ↦ DifferentiableAt.fun_finsetProd fun χ _ ↦ hf χ z
  · obtain ⟨z, hz⟩ := hFne
    rw [hF] at hz
    exact fun χ ↦ ⟨z, fun h ↦ hz (Finset.prod_eq_zero (Finset.mem_univ χ) h)⟩

/-- Zeros of a finite product of entire functions, and the character-weighted combination of the
Hadamard expansions of the factors. -/
theorem combined_zero_sum {X : Type*} [Fintype X] (f : X → ℂ → ℂ) (F : ℂ → ℂ) (u : X → ℂ)
    (hf : ∀ χ, Differentiable ℂ (f χ)) (hF : ∀ z, F z = ∏ χ, f χ z) (hFne : ∃ z, F z ≠ 0)
    (hu : ∀ χ, ‖u χ‖ ≤ 1)
    (HL : ∀ χ, Summable (fun ρ : ℂ ↦ (zmult (f χ) ρ : ℝ) / (1 + ‖ρ‖) ^ 2) ∧
        ∀ z, f χ z ≠ 0 → HasSum (fun ρ : ℂ ↦ (zmult (f χ) ρ : ℂ) / (z - ρ) ^ 2)
          (-deriv (logDeriv (f χ)) z)) :
    let m : ℂ → ℂ := fun ρ ↦ ∑ χ, u χ * (zmult (f χ) ρ : ℂ)
    (∀ ρ, zmult F ρ = ∑ χ, zmult (f χ) ρ) ∧
    (∀ χ ρ, f χ ρ = 0 → F ρ = 0) ∧
    (∀ ρ, ‖m ρ‖ ≤ (zmult F ρ : ℝ)) ∧
    Summable (fun ρ : ℂ ↦ ‖m ρ‖ / (1 + ‖ρ‖) ^ 2) ∧
    (∀ z, F z ≠ 0 → HasSum (fun ρ : ℂ ↦ m ρ / (z - ρ) ^ 2)
        (-∑ χ, u χ * deriv (logDeriv (f χ)) z)) := by
  intro m
  have hFeq : F = fun z ↦ ∏ χ, f χ z := funext hF
  have hne : ∀ χ, ∃ z, f χ z ≠ 0 := (combined_zero_sum_companion f F hf hF hFne).2
  have hmult : ∀ ρ, zmult F ρ = ∑ χ, zmult (f χ) ρ := by
    intro ρ
    simp only [zmult]
    rw [hFeq, analyticOrderAt_finset_prod f hf,
      ENat.toNat_sum fun χ _ ↦ analyticOrderAt_ne_top_of_entire (hf χ) (hne χ) ρ]
  have hbound' : ∀ ρ, ‖m ρ‖ ≤ ∑ χ, (zmult (f χ) ρ : ℝ) := by
    intro ρ
    calc ‖m ρ‖ ≤ ∑ χ, ‖u χ * (zmult (f χ) ρ : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ χ, (zmult (f χ) ρ : ℝ) := Finset.sum_le_sum fun χ _ ↦ by
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hu χ)
  refine ⟨hmult, ?_, ?_, ?_, ?_⟩
  · intro χ ρ h
    rw [hF]
    exact Finset.prod_eq_zero (Finset.mem_univ χ) h
  · intro ρ
    rw [hmult ρ, Nat.cast_sum]
    exact hbound' ρ
  · have hS : Summable (fun ρ : ℂ ↦ ∑ χ, (zmult (f χ) ρ : ℝ) / (1 + ‖ρ‖) ^ 2) :=
      summable_sum fun χ _ ↦ (HL χ).1
    refine Summable.of_nonneg_of_le (fun ρ ↦ by positivity) (fun ρ ↦ ?_) hS
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hbound' ρ) (by positivity)
  · intro z hz
    have hfz : ∀ χ, f χ z ≠ 0 := fun χ h ↦ hz (by
      rw [hF]; exact Finset.prod_eq_zero (Finset.mem_univ χ) h)
    have h := hasSum_sum (s := Finset.univ) fun χ _ ↦ ((HL χ).2 z (hfz χ)).mul_left (u χ)
    convert h using 1
    · funext ρ
      simp only [m]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ ↦ by ring
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun χ _ ↦ by ring

end Chebotarev.S2.FZ

#print axioms Chebotarev.S2.FZ.combined_zero_sum
#print axioms Chebotarev.S2.FZ.combined_zero_sum_companion
