/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A few proof lines of `completed_zeta` in this file (the identity-theorem steps `h_open` and
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) follow AxiomMath/erh-totally-real
(https://github.com/AxiomMath/erh-totally-real, commit c578e9b1b80b7d649bde82eb8f0ff02d176ae301;
files lean/Lib/Analytic/AbelianDedekindZeta.lean, lean/New/Congruences/FirstOrder/OddClasses.lean
and lean/Lib/Analytic/HeckeHalfPlane.lean; Apache License, Version 2.0; copyright its authors; see
the file NOTICE), with changes. Adapted on 2026-11-29; this notice was added on 2026-11-30.
-/
import Mathlib
import Chebotarev.Upstream
import DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation.Principal

/-!
# The completed Dedekind zeta function of a totally complex field

Functional equation, growth bound and the link between the pole-removed zeta function
New.entireRayHeckeL K (New.normRayClassChar K 1) and the completed entire function E
of DedekindZetaZeroFree.Hecke.heckeFunctionalEquation_principal.
-/

open New NumberField

namespace Chebotarev.CZB

/-- The Deligne Gamma factor has no zero in the right half plane. -/
lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h1 : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact h2π h.1
  exact mul_ne_zero (mul_ne_zero two_ne_zero h1) (Complex.Gamma_ne_zero_of_re_pos hs)

/-- The trivial Dirichlet character of modulus 1 takes the value 1 everywhere. -/
lemma one_dirichlet_apply (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

/-- The norm character attached to the trivial Dirichlet character is principal. -/
lemma normRayClassChar_one_isPrincipal (K : Type) [Field K] [NumberField K] :
    (normRayClassChar K (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
  rw [normRayClassChar_isPrincipal_iff]
  intro I _ _
  exact one_dirichlet_apply _

lemma span_natCast_one_eq_top (K : Type) [Field K] [NumberField K] :
    Ideal.span {((1 : ℕ) : 𝓞 K)} = ⊤ := by
  simp

/-- The norm character attached to the trivial Dirichlet character is primitive (its modulus is
the unit ideal, so the condition is vacuous). -/
lemma normRayClassChar_one_isPrimitive (K : Type) [Field K] [NumberField K] :
    (normRayClassChar K (1 : DirichletCharacter ℂ 1)).IsPrimitive := by
  intro f hf
  exfalso
  rw [span_natCast_one_eq_top K] at hf
  exact not_top_lt hf

/-- The ideal series of the trivial norm character is the Dedekind zeta function. -/
lemma hasSum_normRayClassChar_one (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦
      normRayClassChar K (1 : DirichletCharacter ℂ 1) I * (Ideal.absNorm I : ℂ) ^ (-s))
      (dedekindZeta K s) := by
  have h := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K hs
  convert h using 1
  funext I
  by_cases hI : I = ⊥
  · simp [hI, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
  · simp [hI, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]

/-- **Completed Dedekind zeta function** of a totally complex number field K, assuming that the
pole-removed zeta function H = entireRayHeckeL K (normRayClassChar K 1) has no zero with
real part > 1/2: H is entire, H s = (s - 1) ζ_K(s) for Re s > 1, and there is an entire E of
order ≤ 1 with E (1 - s) = E s and s H(s) = E(s) |d_K|^(-s/2) Γ_ℂ(s)^(-r₂). -/
theorem completed_zeta (K : Type) [Field K] [NumberField K] (hK : NumberField.IsTotallyComplex K)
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
          ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K) := by
  have hex : ∃ L : ℂ → ℂ,
      IsEntireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) L := by
    by_contra hne
    refine hGRH 1 (by norm_num) ?_
    rw [entireRayHeckeL, dite_eq_right hne]
    rfl
  obtain ⟨L, hL⟩ := hex
  rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
  have hprin := normRayClassChar_one_isPrincipal K
  have hLdiff : Differentiable ℂ L := hL.1
  have hLzeta : ∀ s : ℂ, 1 < s.re → L s = (s - 1) * dedekindZeta K s := by
    intro s hs
    rw [hL.2 s hs, ite_eq_left hprin, (hasSum_normRayClassChar_one K hs).tsum_eq]
  have hm : Ideal.span {((1 : ℕ) : 𝓞 K)} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [span_natCast_one_eq_top K]
    exact top_ne_bot
  obtain ⟨Λ, E, -, hE, hΛsum, hΛfe, hEΛ, hEgrowth⟩ :=
    DedekindZetaZeroFree.Hecke.heckeFunctionalEquation_principal K hK _ hm
      (normRayClassChar K (1 : DirichletCharacter ℂ 1))
      (normRayClassChar_one_isPrimitive K) hprin
  -- the discriminant factor
  have hDc : ((|(discr K : ℝ)| : ℝ) : ℂ) = ((|discr K| : ℤ) : ℂ) := by
    rw [← Int.cast_abs, Complex.ofReal_intCast]
  have hDne : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [hDc]
    exact_mod_cast abs_ne_zero.mpr (NumberField.discr_ne_zero K)
  have hpre : ((|discr K| : ℤ) : ℂ) * (Ideal.absNorm (Ideal.span {((1 : ℕ) : 𝓞 K)}) : ℂ) =
      ((|(discr K : ℝ)| : ℝ) : ℂ) := by
    rw [span_natCast_one_eq_top K, Ideal.absNorm_top, Nat.cast_one, mul_one, hDc]
  -- Λ on the half plane of convergence
  have hΛ : ∀ s : ℂ, 1 < s.re → Λ s =
      ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
        Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K * dedekindZeta K s := by
    intro s hs
    have h1 := hΛsum s hs
    rw [hpre] at h1
    exact h1.unique ((hasSum_normRayClassChar_one K hs).mul_left _)
  have hne0 : ∀ s : ℂ, 1 < s.re → s ≠ 0 := by
    rintro s hs rfl
    norm_num at hs
  have hne1 : ∀ s : ℂ, 1 < s.re → s ≠ 1 := by
    rintro s hs rfl
    norm_num at hs
  have h_open : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  -- symmetry of E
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
  refine ⟨hLdiff, hLzeta, E, hE, hEsymm, hEgrowth, ?_⟩
  -- the entire identity
  have hF1 : Differentiable ℂ (fun s : ℂ ↦ s * L s) := differentiable_id.mul hLdiff
  have hF2 : Differentiable ℂ (fun s : ℂ ↦ E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
      ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K) :=
    (hE.mul (Differentiable.const_cpow (differentiable_id.neg.div_const 2) (Or.inl hDne))).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)
  have h_eqOn : Set.EqOn (fun s : ℂ ↦ s * L s)
      (fun s : ℂ ↦ E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
        ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K) Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ ↦ hF1.analyticAt z) (fun z _ ↦ hF2.analyticAt z) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) ?_
    filter_upwards [h_open] with s hs
    have hX : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      intro h
      rw [Complex.cpow_eq_zero_iff] at h
      exact hDne h.1
    have hG : Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K ≠ 0 :=
      pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos (by linarith))
    have e1 := mul_inv_cancel₀ hX
    have e2 := mul_inv_cancel₀ hG
    show s * L s = E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
        ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K
    rw [hLzeta s hs, hEΛ s (hne0 s hs) (hne1 s hs), hΛ s hs, neg_div, Complex.cpow_neg, inv_pow]
    linear_combination (-(s * (s - 1) * dedekindZeta K s *
      (Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K *
        (Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K)⁻¹))) * e1 -
      (s * (s - 1) * dedekindZeta K s) * e2
  exact fun s ↦ h_eqOn (Set.mem_univ s)

/-- The statement of completed_zeta with the growth bound quantified over natural numbers ε, which
is how the binder "∀ ε > 0, ∃ C, ∀ s, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))" elaborates when the
type of ε is left implicit. Strictly weaker than completed_zeta; use that one. -/
theorem completed_zeta_natExponent (K : Type) [Field K] [NumberField K]
    (hK : NumberField.IsTotallyComplex K)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re →
      entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0) :
    Differentiable ℂ (entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1))) ∧
    (∀ s : ℂ, 1 < s.re →
      entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) s =
        (s - 1) * dedekindZeta K s) ∧
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s, E (1 - s) = E s) ∧
      (∀ ε > 0, ∃ C, ∀ s, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))) ∧
      (∀ s : ℂ, s * entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) s =
        E s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
          ((Complex.Gammaℂ s)⁻¹) ^ InfinitePlace.nrComplexPlaces K) := by
  obtain ⟨h1, h2, E, hE, hsymm, hgrowth, hid⟩ := completed_zeta K hK hGRH
  refine ⟨h1, h2, E, hE, hsymm, ?_, hid⟩
  intro ε hε
  obtain ⟨C, hC⟩ := hgrowth (ε : ℝ) (by exact_mod_cast hε)
  refine ⟨C, fun s ↦ ?_⟩
  have h := hC s
  rwa [show (1 : ℝ) + (ε : ℝ) = ((1 + ε : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h

end Chebotarev.CZB

#print axioms Chebotarev.CZB.completed_zeta
#print axioms Chebotarev.CZB.completed_zeta_natExponent
