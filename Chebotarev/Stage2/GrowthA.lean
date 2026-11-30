/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file follow AxiomMath/DedekindZetaZeroFree,
https://github.com/AxiomMath/DedekindZetaZeroFree, commit 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
(Apache License, Version 2.0; copyright its authors; see the file NOTICE), with changes:
the statement and the first part of the proof of `partialRayZeta_ord1` are adapted from
`partialRayZetaRegularization`
(DedekindZetaZeroFree/LFunctions/Hecke/PartialRayZetaRegularization.lean), with the growth clause
added; the expression for the reciprocal Gamma factor in `ord1_hδ` is taken from
DedekindZetaZeroFree/LFunctions/Hecke/ParityReciprocalGammaFactors.lean; the two main theorems
follow the plan of `rayCharacterEntire`
(DedekindZetaZeroFree/LFunctions/Hecke/RayCharacterEntireContinuation.lean).
Adapted on 2026-11-29 and 2026-11-30; this notice was added on 2026-11-30.
-/
import Mathlib
import DedekindZetaZeroFree.LFunctions.Hecke.RayCharacterEntireContinuation
import DedekindZetaZeroFree.LFunctions.Hecke.Growth.FunctionalEquationRemainder
import DedekindZetaZeroFree.Theta.RayClasses.ZeroModeTail
import DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormSeries
import Chebotarev.Stage2.GrowthAClosure

/-!
# Hecke (ray class character) L-functions and the pole-removed Dedekind zeta function are entire
of order at most one (Stage 2)

We follow upstream's proof of rayCharacterEntire
(DedekindZetaZeroFree/LFunctions/Hecke/RayCharacterEntireContinuation.lean) and carry the growth
bound ‖f z‖ ≤ C_ε exp (‖z‖^(1+ε)) through each step of the explicit regularization
RayCompletedRegularization.entirePart of every ray-class partial zeta function.
No functional equation of the character is used.
-/

open scoped NumberField Classical
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient

namespace Chebotarev.S2.GrowthA

variable {K : Type} [Field K] [NumberField K]

/-- The functional-equation remainder Λ₀ of each parity channel has order ≤ 1. -/
theorem ord1_Eδ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    Ord1 (RayCompletedRegularization.Eδ D δ) := by
  intro ε hε
  obtain ⟨A, B, hA, hB, h⟩ := DedekindZetaZeroFree.rayTheta_zeroModeTail K D δ
  have hn : (0 : ℝ) < 2 / (Module.finrank ℚ K : ℝ) := by
    have h0 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    positivity
  exact DedekindZetaZeroFree.Hecke.WeakFEPair.orderOneBound_Λ₀ (RayTheta.Pδ D δ) rfl
    ⟨A, B, 2 / (Module.finrank ℚ K : ℝ), hA.le, hB, hn, fun t ht => h t ht⟩ ε hε

/-- The reciprocal Gamma factor of each parity channel has order ≤ 1. -/
theorem ord1_hδ (K : Type) [Field K] [NumberField K] (δ : Finset (RayCoset.RealPlaces K)) :
    Ord1 (RayParity.hδ K δ) := by
  have h : ∀ a : RayCoset.RealPlaces K → ℂ, Ord1 (fun s : ℂ =>
      (2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K *
        (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      (∏ v : RayCoset.RealPlaces K, (Complex.Gammaℝ (s + a v))⁻¹) *
      ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K) := by
    intro a
    refine Ord1.mul (Ord1.const_mul _ ?_) (ord1_inv_Gammaℂ.pow _)
    exact Ord1.prod _ _ fun v _ => ord1_inv_Gammaℝ.comp_add (a v)
  exact h _

/-- The entire part of each ray-class partial zeta function has order ≤ 1. -/
theorem ord1_entirePart (D : RayCoset.Data K) :
    Ord1 (RayCompletedRegularization.entirePart D) := by
  have hh := ord1_hδ K (∅ : Finset (RayCoset.RealPlaces K))
  have hd := RayParity.differentiable_hδ K (∅ : Finset (RayCoset.RealPlaces K))
  have h1 : Ord1 (entireDividedDifference (RayParity.hδ K ∅) 1) := hh.dividedDifference hd 1
  have h0 : Ord1 (entireDividedDifference (RayParity.hδ K ∅) 0) := hh.dividedDifference hd 0
  unfold RayCompletedRegularization.entirePart
  exact Ord1.const_mul _ (Ord1.sub
    (Ord1.add (Ord1.sum _ _ fun δ _ => (ord1_hδ K δ).mul (ord1_Eδ D δ)) (h1.const_mul _))
    (h0.const_mul _))

/-- Upstream's partialRayZetaRegularization with the growth clause added. -/
theorem partialRayZeta_ord1 (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    ∃ (ρ : ℂ) (F : RayIdealClass K m hm → ℂ → ℂ),
      (∀ c, Differentiable ℂ (F c)) ∧ (∀ c, Ord1 (F c)) ∧
      ∀ (c : RayIdealClass K m hm) (s : ℂ), 1 < s.re →
        HasSum
          (fun I : Ideal (𝓞 K) =>
            if rayIdealClass K m hm I = some c then
              (Ideal.absNorm I : ℂ) ^ (-s)
            else 0)
          (F c s + ρ / (s - 1)) := by
  choose a ha using fun c => exists_integral_inverse_rayIdealClass K m hm c
  choose b hb using fun c => exists_ray_congruence_basepoint K m (a c) (ha c).2.1
  let D : RayIdealClass K m hm → RayCoset.Data K := fun c =>
    { m := m
      modulus_ne_bot := hm
      a := a c
      ideal_ne_bot := (ha c).1
      coprime := (ha c).2.1
      b := b c
      basepoint_mem := (hb c).1
      basepoint_congruent_one := (hb c).2 }
  refine ⟨RayCompletedRegularization.residue K m hm,
    fun c => RayCompletedRegularization.entirePart (D c), ?_, ?_, ?_⟩
  · intro c
    exact (rayCompletedRegularization K m hm (D c) rfl c (ha c).2.2).1
  · intro c
    exact ord1_entirePart (D c)
  · intro c s hs
    exact (rayCompletedRegularization K m hm (D c) rfl c (ha c).2.2).2 s hs

/-- **Every nonprincipal ray class character L-function is entire of order at most one.** -/
theorem rayCharacter_entire_orderOne (K : Type) [Field K] [NumberField K]
    (m : Ideal (NumberField.RingOfIntegers K)) (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter K m) (hχ : ¬ χ.IsPrincipal) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re →
        HasSum (fun I : Ideal (NumberField.RingOfIntegers K) ↦
          χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))) := by
  obtain ⟨ψ, hψdesc, hψprinc⟩ := rayCharacterDescent K m hm χ
  have hψ : ψ ≠ 1 := fun h => hχ (hψprinc.mpr h)
  obtain ⟨ρ, F, hF, hFo, hpartial⟩ := partialRayZeta_ord1 K m hm
  have : Fintype (RayIdealClass K m hm) := Fintype.ofFinite _
  refine ⟨fun s => ∑ c : RayIdealClass K m hm, ψ c * F c s, ?_, ?_, ?_⟩
  · exact Differentiable.fun_sum fun c _ => (hF c).const_mul (ψ c)
  · intro s hs
    have hsum : HasSum (fun I : Ideal (𝓞 K) => ∑ c : RayIdealClass K m hm,
          ψ c * (if rayIdealClass K m hm I = some c then (Ideal.absNorm I : ℂ) ^ (-s) else 0))
        (∑ c : RayIdealClass K m hm, ψ c * (F c s + ρ / (s - 1))) :=
      hasSum_sum fun c _ => (hpartial c s hs).mul_left (ψ c)
    have hval : (∑ c : RayIdealClass K m hm, ψ c * (F c s + ρ / (s - 1))) =
        ∑ c : RayIdealClass K m hm, ψ c * F c s := by
      simp only [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_hom_units_eq_zero ψ hψ,
        zero_mul, add_zero]
    rw [hval] at hsum
    refine hsum.congr_fun fun I => ?_
    rw [hψdesc I]
    cases hq : rayIdealClass K m hm I with
    | none => simp
    | some c₀ => simp
  · exact Ord1.sum _ _ fun c _ => (hFo c).const_mul (ψ c)

/-- **The pole-removed Dedekind zeta function is entire of order at most one.** -/
theorem poleRemovedDedekindZeta_orderOne (K : Type) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))) := by
  have hm : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
  obtain ⟨ρ, F, hF, hFo, hpartial⟩ := partialRayZeta_ord1 K ⊤ hm
  have : Fintype (RayIdealClass K ⊤ hm) := Fintype.ofFinite _
  refine ⟨fun s => (s - 1) * (∑ c : RayIdealClass K ⊤ hm, F c s) +
    (Fintype.card (RayIdealClass K ⊤ hm) : ℂ) * ρ, ?_, ?_, ?_⟩
  · exact ((differentiable_id.sub_const 1).mul
      (Differentiable.fun_sum fun c _ => hF c)).add_const _
  · intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [h] at hs
      simp at hs
    have hsum : HasSum (fun I : Ideal (𝓞 K) => ∑ c : RayIdealClass K ⊤ hm,
          (if rayIdealClass K ⊤ hm I = some c then (Ideal.absNorm I : ℂ) ^ (-s) else 0))
        (∑ c : RayIdealClass K ⊤ hm, (F c s + ρ / (s - 1))) :=
      hasSum_sum fun c _ => hpartial c s hs
    have hz := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K hs
    have heq : (fun I : Ideal (𝓞 K) => ∑ c : RayIdealClass K ⊤ hm,
          (if rayIdealClass K ⊤ hm I = some c then (Ideal.absNorm I : ℂ) ^ (-s) else 0)) =
        DedekindZetaZeroFree.Odlyzko.idealInverseNormPower K s := by
      funext I
      rcases eq_or_ne I ⊥ with rfl | hI
      · have hnone : rayIdealClass K ⊤ hm ⊥ = none :=
          rayIdealClass_eq_none K ⊤ hm ⊥ (Or.inl rfl)
        rw [hnone]
        simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
      · have hsome := rayIdealClass_eq_some K ⊤ hm I hI (by simp)
        rw [hsome]
        simp [hI, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
    rw [heq] at hsum
    have hu := hsum.unique hz
    beta_reduce
    rw [← hu, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · exact ((Ord1.id.sub (Ord1.const 1)).mul (Ord1.sum _ _ fun c _ => hFo c)).add (Ord1.const _)

end Chebotarev.S2.GrowthA

#print axioms Chebotarev.S2.GrowthA.rayCharacter_entire_orderOne
#print axioms Chebotarev.S2.GrowthA.poleRemovedDedekindZeta_orderOne
