/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A few proof lines of this file follow AxiomMath/erh-totally-real
(https://github.com/AxiomMath/erh-totally-real, commit c578e9b1b80b7d649bde82eb8f0ff02d176ae301;
files lean/Lib/Analytic/AbelianDedekindZeta.lean, lean/New/Congruences/FirstOrder/OddClasses.lean
and lean/Lib/Analytic/HeckeHalfPlane.lean) and AxiomMath/DedekindZetaZeroFree
(https://github.com/AxiomMath/DedekindZetaZeroFree, commit 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4;
file DedekindZetaZeroFree/LFunctions/Hecke/FunctionalEquation/Principal.lean), both under the
Apache License, Version 2.0 (copyright their authors; see the file NOTICE), with changes: the
Mellin transform and reflection steps in `completedDedekindZeta_fe_growth`, and the
identity-theorem steps (`h_open`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) in
`exists_completed_entire` and `completed_zeta_anySignature`.
Adapted on 2026-11-29; this notice was added on 2026-11-30.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.CompletedB
import DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation.Principal

/-!
# Completed Dedekind zeta of a number field of ANY signature (FE + order-one growth)

Everything is assembled from DedekindZetaZeroFree's general-signature theta pair
DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair; the proof of
DedekindZetaZeroFree.Hecke.heckeFunctionalEquation_principal uses IsTotallyComplex only to drop the
Gammaℝ factor from zetaGammaFactor. No new mathematics.
-/

open New NumberField

namespace Chebotarev.CZG

/-- General-signature analogue of DedekindZetaZeroFree.Hecke.heckeFunctionalEquation_principal
(trivial character): completed zeta Λ, pole-cleared entire E = s (s - 1) Λ of order ≤ 1. -/
theorem completedDedekindZeta_fe_growth (K : Type) [Field K] [NumberField K] :
    ∃ (Λ E : ℂ → ℂ), DifferentiableOn ℂ Λ {s | s ≠ 0 ∧ s ≠ 1} ∧
      Differentiable ℂ E ∧
      (∀ s : ℂ, 1 < s.re → Λ s =
        ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
          Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
          Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K * dedekindZeta K s) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) * Λ s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))) := by
  classical
  set P := DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K with hP
  have hk : P.k = 1 := rfl
  refine ⟨P.Λ, DedekindZetaZeroFree.Hecke.poleCleared P,
    DedekindZetaZeroFree.Hecke.weakFEPair_differentiableOn_weightOne P hk,
    DedekindZetaZeroFree.Hecke.poleCleared_differentiable P hk, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hM := P.hasMellin (s := s) (by simpa [hk] using hs)
    have hZ := DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair K hs
    have hΛ : P.Λ s = DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s *
        dedekindZeta K s := hM.2.symm.trans hZ.2
    rw [hΛ, DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor]
  · exact fun s hs0 hs1 ↦ DedekindZetaZeroFree.Hecke.weakFEPair_selfDual_reflection P hk
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K) s hs0 hs1
  · exact fun s hs0 hs1 ↦ DedekindZetaZeroFree.Hecke.poleCleared_eq P hk s hs0 hs1
  · intro ε hε
    obtain ⟨hp, A, B, hA, hB, htail⟩ :=
      DedekindZetaZeroFree.Hecke.mixedThetaPair_exponential_tail K
    refine DedekindZetaZeroFree.Hecke.WeakFEPair.orderOneBound_poleClear P hk
      ⟨A, B, 2 / (Module.finrank ℚ K : ℝ), hA.le, hB, hp, ?_⟩
      (DedekindZetaZeroFree.Hecke.poleCleared P) (fun s => rfl) ε hε
    intro t ht
    exact htail t ht

/-- GRH-free core: an entire E of order ≤ 1 with E (1 - s) = E s and
s (s - 1) ζ_K(s) = E(s) |d_K|^(-s/2) Γ_ℝ(s)^(-r₁) Γ_ℂ(s)^(-r₂) on Re s > 1. -/
theorem exists_completed_entire (K : Type) [Field K] [NumberField K] :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s, E (1 - s) = E s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))) ∧
      (∀ s : ℂ, 1 < s.re → s * (s - 1) * dedekindZeta K s =
        E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
          ((Complex.Gammaℝ s)⁻¹) ^ InfinitePlace.nrRealPlaces K *
          ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K) := by
  obtain ⟨Λ, E, -, hE, hΛ, hΛfe, hEΛ, hEgrowth⟩ := completedDedekindZeta_fe_growth K
  have hDc : ((|(discr K : ℝ)| : ℝ) : ℂ) = ((|discr K| : ℤ) : ℂ) := by
    rw [← Int.cast_abs, Complex.ofReal_intCast]
  have hDne : ((|discr K| : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast abs_ne_zero.mpr (NumberField.discr_ne_zero K)
  have hne0 : ∀ s : ℂ, 1 < s.re → s ≠ 0 := by
    rintro s hs rfl
    norm_num at hs
  have hne1 : ∀ s : ℂ, 1 < s.re → s ≠ 1 := by
    rintro s hs rfl
    norm_num at hs
  have h_open : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hEsymm' : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → E (1 - s) = E s := by
    intro s h0 h1
    have h0' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h1' : 1 - s ≠ 1 := by
      intro h
      apply h0
      linear_combination -h
    rw [hEΛ s h0 h1, hEΛ (1 - s) h0' h1', ← hΛfe s h0 h1]
    ring
  have hEsymm : ∀ s : ℂ, E (1 - s) = E s := by
    have hE' : Differentiable ℂ (fun s : ℂ ↦ E (1 - s)) :=
      hE.comp ((differentiable_const (1 : ℂ)).sub differentiable_id)
    have h_eqOn : Set.EqOn (fun s : ℂ ↦ E (1 - s)) E Set.univ := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z _ ↦ hE'.analyticAt z) (fun z _ ↦ hE.analyticAt z) isPreconnected_univ
        (Set.mem_univ (2 : ℂ)) ?_
      filter_upwards [h_open] with s hs
      exact hEsymm' s (hne0 s hs) (hne1 s hs)
    exact fun s ↦ h_eqOn (Set.mem_univ s)
  refine ⟨E, hE, hEsymm, hEgrowth, ?_⟩
  intro s hs
  have hs0 : 0 < s.re := by linarith
  have hc : ((|discr K| : ℤ) : ℂ) ^ (s / 2) * ((|discr K| : ℤ) : ℂ) ^ (-s / 2) = 1 := by
    rw [neg_div, ← Complex.cpow_add _ _ hDne, add_neg_cancel, Complex.cpow_zero]
  have hR : Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
      ((Complex.Gammaℝ s)⁻¹) ^ InfinitePlace.nrRealPlaces K = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Complex.Gammaℝ_ne_zero_of_re_pos hs0), one_pow]
  have hG : Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K *
      ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (CZB.Gammaℂ_ne_zero_of_re_pos hs0), one_pow]
  rw [hEΛ s (hne0 s hs) (hne1 s hs), hΛ s hs, hDc]
  generalize ((|discr K| : ℤ) : ℂ) ^ (s / 2) = A at hc ⊢
  generalize ((|discr K| : ℤ) : ℂ) ^ (-s / 2) = B at hc ⊢
  generalize Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K = R at hR ⊢
  generalize ((Complex.Gammaℝ s)⁻¹) ^ InfinitePlace.nrRealPlaces K = Ri at hR ⊢
  generalize Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K = G at hG ⊢
  generalize ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K = Gi at hG ⊢
  linear_combination (-(s * (s - 1) * dedekindZeta K s) * (R * Ri * G * Gi)) * hc +
    (-(s * (s - 1) * dedekindZeta K s) * (G * Gi)) * hR +
    (-(s * (s - 1) * dedekindZeta K s)) * hG

/-- Drop-in generalisation of Chebotarev.CZB.completed_zeta to arbitrary signature
(no IsTotallyComplex hypothesis; extra factor Γ_ℝ(s)^(-r₁)). -/
theorem completed_zeta_anySignature (K : Type) [Field K] [NumberField K]
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re →
      entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0) :
    Differentiable ℂ (entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1))) ∧
    (∀ s : ℂ, 1 < s.re →
      entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) s =
        (s - 1) * dedekindZeta K s) ∧
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s, E (1 - s) = E s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))) ∧
      (∀ s : ℂ, s * entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) s =
        E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
          ((Complex.Gammaℝ s)⁻¹) ^ InfinitePlace.nrRealPlaces K *
          ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K) := by
  have hex : ∃ L : ℂ → ℂ,
      IsEntireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) L := by
    by_contra hne
    refine hGRH 1 (by norm_num) ?_
    rw [entireRayHeckeL, dite_eq_right hne]
    rfl
  obtain ⟨L, hL⟩ := hex
  rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
  have hprin := CZB.normRayClassChar_one_isPrincipal K
  have hLdiff : Differentiable ℂ L := hL.1
  have hLzeta : ∀ s : ℂ, 1 < s.re → L s = (s - 1) * dedekindZeta K s := by
    intro s hs
    rw [hL.2 s hs, ite_eq_left hprin, (CZB.hasSum_normRayClassChar_one K hs).tsum_eq]
  obtain ⟨E, hE, hEsymm, hEgrowth, hcore⟩ := exists_completed_entire K
  refine ⟨hLdiff, hLzeta, E, hE, hEsymm, hEgrowth, ?_⟩
  have hDne : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [← Int.cast_abs, Complex.ofReal_intCast]
    exact_mod_cast abs_ne_zero.mpr (NumberField.discr_ne_zero K)
  have h_open : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hF1 : Differentiable ℂ (fun s : ℂ ↦ s * L s) := differentiable_id.mul hLdiff
  have hF2 : Differentiable ℂ (fun s : ℂ ↦ E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
      ((Complex.Gammaℝ s)⁻¹) ^ InfinitePlace.nrRealPlaces K *
      ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K) :=
    ((hE.mul (Differentiable.const_cpow (differentiable_id.neg.div_const 2) (Or.inl hDne))).mul
      (Complex.differentiable_Gammaℝ_inv.pow _)).mul (Complex.differentiable_Gammaℂ_inv.pow _)
  have h_eqOn : Set.EqOn (fun s : ℂ ↦ s * L s)
      (fun s : ℂ ↦ E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
        ((Complex.Gammaℝ s)⁻¹) ^ InfinitePlace.nrRealPlaces K *
        ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K) Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ ↦ hF1.analyticAt z) (fun z _ ↦ hF2.analyticAt z) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) ?_
    filter_upwards [h_open] with s hs
    show s * L s = E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
        ((Complex.Gammaℝ s)⁻¹) ^ InfinitePlace.nrRealPlaces K *
        ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K
    rw [hLzeta s hs, ← hcore s hs]
    ring
  exact fun s ↦ h_eqOn (Set.mem_univ s)

/-- GRH for ζ_L, L totally real, directly from the existing axiom
LiteratureERH.centralConj_poleRemovedZeta: its hypothesis holds with y := x because every complex
embedding of a totally real field is real. (No new axiom; no L(i).) -/
theorem poleRemovedZeta_ne_zero_of_isTotallyReal (L : Type) [Field L] [NumberField L]
    [IsTotallyReal L] {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL L (normRayClassChar L (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  LiteratureERH.centralConj_poleRemovedZeta L
    (fun x ↦ ⟨x, fun φ ↦ (RingHom.congr_fun
      (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal φ)) x).symm⟩) hρ

/-- **Totally real fields, directly.** H = (s - 1) ζ_L is entire and
s H(s) = E(s) |d_L|^(-s/2) Γ_ℝ(s)^(-[L:ℚ]) with E entire of order ≤ 1, E (1 - s) = E s.
Depends only on the axiom LiteratureERH.centralConj_poleRemovedZeta. -/
theorem completed_zeta_totallyReal (L : Type) [Field L] [NumberField L] [IsTotallyReal L] :
    Differentiable ℂ (entireRayHeckeL L (normRayClassChar L (1 : DirichletCharacter ℂ 1))) ∧
    (∀ s : ℂ, 1 < s.re →
      entireRayHeckeL L (normRayClassChar L (1 : DirichletCharacter ℂ 1)) s =
        (s - 1) * dedekindZeta L s) ∧
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s, E (1 - s) = E s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))) ∧
      (∀ s : ℂ, s * entireRayHeckeL L (normRayClassChar L (1 : DirichletCharacter ℂ 1)) s =
        E s * ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
          ((Complex.Gammaℝ s)⁻¹) ^ Module.finrank ℚ L) := by
  obtain ⟨h1, h2, E, hE, hsymm, hgrowth, hid⟩ := completed_zeta_anySignature L
    (fun ρ hρ ↦ poleRemovedZeta_ne_zero_of_isTotallyReal L hρ)
  refine ⟨h1, h2, E, hE, hsymm, hgrowth, fun s ↦ ?_⟩
  rw [hid s, IsTotallyReal.nrComplexPlaces_eq_zero L, pow_zero, mul_one, IsTotallyReal.finrank L]

end Chebotarev.CZG

#print axioms Chebotarev.CZG.completedDedekindZeta_fe_growth
#print axioms Chebotarev.CZG.exists_completed_entire
#print axioms Chebotarev.CZG.completed_zeta_anySignature
#print axioms Chebotarev.CZG.poleRemovedZeta_ne_zero_of_isTotallyReal
#print axioms Chebotarev.CZG.completed_zeta_totallyReal

#print axioms Chebotarev.CZG.completed_zeta_anySignature
#print axioms Chebotarev.CZG.completed_zeta_totallyReal
