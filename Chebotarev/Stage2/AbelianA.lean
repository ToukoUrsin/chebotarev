/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Stage2Deps
import Chebotarev.Defs
import Chebotarev.Stage2.Defs
import Chebotarev.TheoremA
import Chebotarev.CompletedGen
import Chebotarev.ZeroData
import Chebotarev.Stage2.AbelianA1
import Chebotarev.Stage2.GrowthA

/-!
# Stage 2, the abelian case: the Bach–Sorenson bound for the least prime with a
given Frobenius in an abelian extension L/E of number fields, under GRH for ζ_L

Assembly: upstream's conductorRayRealization gives ray class characters χ ρ of E whose values at
primes are the Artin values; the growth theorems give entire functions f ρ of order at most one
(f 1 = (s-1) ζ_E, f ρ = L(s, χ ρ)); poleRemoved_eq_prod gives poleRemovedZeta L = ∏ ρ, f ρ;
ZD.zeroData gives the zero data; the core S2.AbA.hasSmallFrobPrime_of_family (AbelianA1.lean)
runs the Stage 2 engine.

The first section proves the product formula poleRemovedZeta L = ∏ ρ, f ρ.
-/

open scoped NumberField BigOperators Topology
open Chebotarev NumberField IsDedekindDomain DedekindZetaZeroFree
  DedekindZetaZeroFree.AbelianQuotient

namespace Chebotarev.S2.AbA

/-! ### Product formula -/

/-- Identity theorem for a finite product of entire functions: agreement on Re s > 1 implies
agreement everywhere. -/
theorem entire_eq_prod_of_halfplane {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h : ∀ s : ℂ, 1 < s.re → F s = ∏ i, f i s) : ∀ z : ℂ, F z = ∏ i, f i z := by
  have hG : Differentiable ℂ (fun z : ℂ => ∏ i, f i z) := by fun_prop
  have hFa : AnalyticOnNhd ℂ F Set.univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have hGa : AnalyticOnNhd ℂ (fun z : ℂ => ∏ i, f i z) Set.univ :=
    hG.differentiableOn.analyticOnNhd isOpen_univ
  have hev : F =ᶠ[𝓝 (2 : ℂ)] (fun z : ℂ => ∏ i, f i z) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with s hs
    exact h s hs
  intro z
  exact congrFun (hFa.eq_of_eventuallyEq hGa hev) z

/-- A sum over the complement of a point, rewritten as a sum over everything with an indicator
weight. -/
theorem hasSum_indicator_of_subtype {α : Type*} [DecidableEq α] (g : α → ℂ) (b : α) (a : ℂ)
    (h : HasSum (fun I : {I : α // I ≠ b} => g I) a) :
    HasSum (fun I : α => (if I = b then 0 else 1) * g I) a := by
  have hsupp : Function.support (fun I : α => (if I = b then (0 : ℂ) else 1) * g I) ⊆
      {I : α | I ≠ b} := by
    intro I hI
    simp only [Function.mem_support] at hI
    intro hb
    apply hI
    simp [hb]
  refine (hasSum_subtype_iff_of_support_subset hsupp).1 ?_
  convert h using 1
  funext I
  have hI : (I : α) ≠ b := I.2
  simp [hI]

section Char

variable {E : Type} [Field E] [NumberField E] {m : Ideal (𝓞 E)}

theorem rayChar_map_mul (χ : RayClassCharacter E m) (I J : Ideal (𝓞 E)) :
    χ (I * J) = χ I * χ J := χ.map_mul' I J

theorem rayChar_map_top (χ : RayClassCharacter E m) : χ ⊤ = 1 := χ.map_top'

theorem rayChar_map_bot (χ : RayClassCharacter E m) : χ ⊥ = 0 :=
  (χ.eq_zero_iff' ⊥).2 (Or.inl rfl)

theorem rayChar_norm_le_one (hm : m ≠ ⊥) (χ : RayClassCharacter E m) (I : Ideal (𝓞 E)) :
    ‖χ I‖ ≤ 1 := by
  obtain ⟨ψ, hψ, -⟩ := rayCharacterDescent E m hm χ
  rw [hψ I]
  cases h : rayIdealClass E m hm I with
  | none => simp
  | some c =>
    exact le_of_eq <|
      IsOfFinOrder.norm_eq_one (ψ.isOfFinOrder (isOfFinOrder_of_finite c))

end Char

/-- ζ_E(s) = Σ_I w(I) N(I)^(-s) on Re s > 1 for the weight w = [I ≠ ⊥]. -/
theorem dedekindZeta_hasSum_trivialChar (E : Type) [Field E] [NumberField E]
    (w : Ideal (𝓞 E) → ℂ) (hw : ∀ I : Ideal (𝓞 E), w I = if I = ⊥ then 0 else 1)
    (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 E) => w I * (Ideal.absNorm I : ℂ) ^ (-s))
      (NumberField.dedekindZeta E s) := by
  classical
  have h := hasSum_indicator_of_subtype
    (fun I : Ideal (𝓞 E) => (Ideal.absNorm I : ℂ) ^ (-s)) ⊥ _
    (dedekindZeta_hasSum_nonzeroIdeals E s hs)
  refine h.congr_fun fun I => ?_
  by_cases hI : I = ⊥
  · subst hI
    have h0 : w ⊥ = 0 := by simpa using hw ⊥
    simp [h0]
  · have h1 : w I = 1 := by simpa [hI] using hw I
    simp [h1, hI]

section Family

variable (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L]
  [Algebra E L] [IsAbelianGalois E L]

/-- On Re s > 1: (s - 1) ζ_L(s) = ∏ ρ, f ρ s. -/
theorem poleRemoved_eq_prod_of_one_lt_re
    (m : ComplexDual (L ≃ₐ[E] L) → Ideal (𝓞 E))
    (χ : (ρ : ComplexDual (L ≃ₐ[E] L)) → DedekindZetaZeroFree.RayClassCharacter E (m ρ))
    (hm : ∀ ρ, m ρ ≠ ⊥)
    (h1 : ∀ I : Ideal (𝓞 E), χ 1 I = if I = ⊥ then 0 else 1)
    (hprime : ∀ (ρ : ComplexDual (L ≃ₐ[E] L)) (p : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
      (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
      W.asIdeal.LiesOver p.asIdeal → χ ρ p.asIdeal = primeArtinValue ρ W)
    (f : ComplexDual (L ≃ₐ[E] L) → ℂ → ℂ)
    (hf1 : ∀ s : ℂ, 1 < s.re → f 1 s = (s - 1) * NumberField.dedekindZeta E s)
    (hfρ : ∀ ρ, ρ ≠ 1 → ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : Ideal (𝓞 E) ↦ χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f ρ s))
    (s : ℂ) (hs : 1 < s.re) :
    (s - 1) * NumberField.dedekindZeta L s = ∏ ρ, f ρ s := by
  classical
  have hfac := allCharacterFactorization E L m χ hm hprime s hs
  have hone : (∑' I : Ideal (𝓞 E), χ 1 I * (Ideal.absNorm I : ℂ) ^ (-s)) =
      NumberField.dedekindZeta E s :=
    (dedekindZeta_hasSum_trivialChar E (fun I => χ 1 I) h1 s hs).tsum_eq
  rw [hfac, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : ComplexDual (L ≃ₐ[E] L))),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : ComplexDual (L ≃ₐ[E] L))),
    hone, hf1 s hs, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun ρ hρ => ?_
  exact (hfρ ρ (Finset.ne_of_mem_erase hρ) s hs).tsum_eq

/-- The pole-removed Dedekind zeta function of L is the product of the entire Hecke
L-functions of E, as entire functions (identity theorem). -/
theorem poleRemoved_eq_prod
    (m : ComplexDual (L ≃ₐ[E] L) → Ideal (𝓞 E))
    (χ : (ρ : ComplexDual (L ≃ₐ[E] L)) → DedekindZetaZeroFree.RayClassCharacter E (m ρ))
    (hm : ∀ ρ, m ρ ≠ ⊥)
    (h1 : ∀ I : Ideal (𝓞 E), χ 1 I = if I = ⊥ then 0 else 1)
    (hprime : ∀ (ρ : ComplexDual (L ≃ₐ[E] L)) (p : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
      (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
      W.asIdeal.LiesOver p.asIdeal → χ ρ p.asIdeal = primeArtinValue ρ W)
    (f : ComplexDual (L ≃ₐ[E] L) → ℂ → ℂ) (hf : ∀ ρ, Differentiable ℂ (f ρ))
    (hf1 : ∀ s : ℂ, 1 < s.re → f 1 s = (s - 1) * NumberField.dedekindZeta E s)
    (hfρ : ∀ ρ, ρ ≠ 1 → ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : Ideal (𝓞 E) ↦ χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f ρ s))
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hFZ : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * NumberField.dedekindZeta L s) :
    ∀ z : ℂ, F z = ∏ ρ, f ρ z := by
  refine entire_eq_prod_of_halfplane f hf F hF fun s hs => ?_
  rw [hFZ s hs]
  exact poleRemoved_eq_prod_of_one_lt_re E L m χ hm h1 hprime f hf1 hfρ s hs

end Family

/-! ### The abelian case -/

/-- The abelian case with the two growth theorems (order at most one for nonprincipal ray class
character L-functions and for the pole-removed Dedekind zeta function) as explicit hypotheses. -/
theorem hasSmallFrobPrime_abelian_of_growth
    (hGrowthChar : ∀ (K : Type) [Field K] [NumberField K] (m : Ideal (𝓞 K)) (_ : m ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter K m) (_ : ¬ χ.IsPrincipal),
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        (∀ s : ℂ, 1 < s.re →
          HasSum (fun I : Ideal (𝓞 K) ↦ χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))))
    (hGrowthZeta : ∀ (K : Type) [Field K] [NumberField K],
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        (∀ s : ℂ, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))))
    (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsAbelianGalois E L] (hdeg : 1 < Module.finrank ℚ L)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → poleRemovedZeta L ρ ≠ 0) (σ : L ≃ₐ[E] L) :
    HasSmallFrobPrime E L σ
      ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2) := by
  classical
  obtain ⟨m, χ, hm, -, hχ1, hnp, hprime⟩ := conductorRayRealization E L
  have H : ∀ ρ : ComplexDual (L ≃ₐ[E] L), ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))) ∧
      (ρ = 1 → ∀ s : ℂ, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta E s) ∧
      (ρ ≠ 1 → ∀ s : ℂ, 1 < s.re →
        HasSum (fun I : Ideal (𝓞 E) ↦ χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) := by
    intro ρ
    by_cases hρ : ρ = 1
    · obtain ⟨f, h1, h2, h3⟩ := hGrowthZeta E
      exact ⟨f, h1, h3, fun _ ↦ h2, fun h ↦ absurd hρ h⟩
    · obtain ⟨f, h1, h2, h3⟩ := hGrowthChar E (m ρ) (hm ρ) (χ ρ) (hnp ρ hρ)
      exact ⟨f, h1, h3, fun h ↦ absurd h hρ, fun _ ↦ h2⟩
  choose f hfd hfg hf1 hfρ using H
  obtain ⟨hFd, hFZ, -⟩ := CZG.completed_zeta_anySignature L hGRH
  have hF : ∀ z : ℂ, poleRemovedZeta L z = ∏ ρ, f ρ z :=
    poleRemoved_eq_prod E L m χ hm hχ1 hprime f hfd (hf1 1 rfl) hfρ
      (poleRemovedZeta L) hFd hFZ
  exact hasSmallFrobPrime_of_family E L hdeg σ (fun ρ I ↦ χ ρ I)
    (fun ρ ↦ rayChar_map_mul (χ ρ)) (fun ρ ↦ rayChar_map_top (χ ρ))
    (fun ρ ↦ rayChar_map_bot (χ ρ)) (fun ρ ↦ rayChar_norm_le_one (hm ρ) (χ ρ))
    hprime f hfd hfg
    (dedekindZeta_hasSum_trivialChar E (fun I ↦ χ 1 I) hχ1)
    (hf1 1 rfl) hfρ (poleRemovedZeta L) hF (ZD.zeroData L hdeg hGRH)

/-- **Stage 2, abelian case (Bach–Sorenson).**  Let L/E be an abelian extension of number fields,
L ≠ ℚ, and assume GRH for the Dedekind zeta function of L.  Then every σ in Gal(L/E) is the
Frobenius of a prime P of L, unramified over ℚ, lying over a prime of E of residue degree one
and of norm at most (4 log |d_L| + 2.5 [L:ℚ] + 5)². -/
theorem hasSmallFrobPrime_abelian (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsAbelianGalois E L] (hdeg : 1 < Module.finrank ℚ L)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → poleRemovedZeta L ρ ≠ 0) (σ : L ≃ₐ[E] L) :
    HasSmallFrobPrime E L σ
      ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2) :=
  hasSmallFrobPrime_abelian_of_growth
    (fun K _ _ m hm χ hχ ↦ Chebotarev.S2.GrowthA.rayCharacter_entire_orderOne K m hm χ hχ)
    (fun K _ _ ↦ Chebotarev.S2.GrowthA.poleRemovedDedekindZeta_orderOne K) E L hdeg hGRH σ

end Chebotarev.S2.AbA

#print axioms Chebotarev.S2.AbA.hasSmallFrobPrime_abelian_of_growth
#print axioms Chebotarev.S2.AbA.hasSmallFrobPrime_abelian
