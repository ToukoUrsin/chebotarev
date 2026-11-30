/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.Defs
import Chebotarev.Descent
import Chebotarev.RelativeSplit
import Chebotarev.CompletedGen
import Chebotarev.TheoremA3Gen

/-!
# Stage 3: the least prime splitting completely, with the Bach–Sorenson constants

For a number field L of degree n > 1 which is totally real or CM (GRH for ζ_L enters only through the
axioms of Chebotarev/Upstream.lean):

* Chebotarev.exists_small_degreeOne_prime_bs: L has a prime ideal, unramified and of residue degree one
  over ℚ, of norm ≤ (4 log |d_L| + 2.5 n + 5)².
* Chebotarev.exists_small_prime_splitsCompletely_bs: if L/ℚ is Galois, some rational prime
  p ≤ (4 log |d_L| + 2.5 n + 5)² splits completely in L.
* Chebotarev.exists_small_prime_splitsCompletelyRel_bs: if L/K is Galois, some prime 𝔭 of K with
  N𝔭 ≤ (4 log |d_L| + 2.5 n + 5)² splits completely in L.
-/

open Chebotarev NumberField New

namespace Chebotarev

/-- GRH for the Dedekind zeta function of a totally real or CM field, from the upstream axioms. -/
theorem poleRemovedZeta_ne_zero_of_real_or_CM (L : Type) [Field L] [NumberField L]
    (hL : IsTotallyReal L ∨ IsCMField L) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) : poleRemovedZeta L ρ ≠ 0 := by
  rcases hL with hreal | hCM
  · exact CZG.poleRemovedZeta_ne_zero_of_isTotallyReal L hρ
  · exact LiteratureERH.cm_poleRemovedZeta L hρ

/-- Let L be a number field of degree n > 1 which is totally real or CM. Then L has a prime ideal
which is unramified and of residue degree one over ℚ, of norm at most (4 log |d_L| + 2.5 n + 5)². -/
theorem exists_small_degreeOne_prime_bs (L : Type) [Field L] [NumberField L]
    (hdeg : 1 < Module.finrank ℚ L) (hL : IsTotallyReal L ∨ IsCMField L) :
    ∃ P : Ideal (𝓞 L), IsDegreeOneUnramified P ∧
      (Ideal.absNorm P : ℝ) ≤ (4 * Real.log |(discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2 :=
  exists_degreeOne_prime_le_bs_gen L hdeg
    (fun _ hρ ↦ poleRemovedZeta_ne_zero_of_real_or_CM L hL hρ)

/-- **Main theorem (Stage 3, Bach–Sorenson constants).** Let L/ℚ be a Galois number field of degree
n > 1 which is totally real or CM. Then some rational prime p ≤ (4 log |d_L| + 2.5 n + 5)² splits
completely in L. -/
theorem exists_small_prime_splitsCompletely_bs (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hdeg : 1 < Module.finrank ℚ L) (hL : IsTotallyReal L ∨ IsCMField L) :
    ∃ p : ℕ, p.Prime ∧ SplitsCompletely p L ∧
      (p : ℝ) ≤ (4 * Real.log |(discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2 := by
  obtain ⟨P, hP, hPle⟩ := exists_small_degreeOne_prime_bs L hdeg hL
  exact ⟨Ideal.absNorm P, (DSC.absNorm_prime_of_isDegreeOneUnramified hP).1,
    DSC.splitsCompletely_of_isGalois L hP, hPle⟩

/-- Relative form: L/K Galois, L totally real or CM of degree n > 1 over ℚ. Some nonzero prime 𝔭 of K
of residue degree one over ℚ (N𝔭 is a rational prime) with N𝔭 ≤ (4 log |d_L| + 2.5 n + 5)² splits
completely in L. -/
theorem exists_small_prime_splitsCompletelyRel_bs (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hdeg : 1 < Module.finrank ℚ L) (hL : IsTotallyReal L ∨ IsCMField L) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ RS.SplitsCompletelyRel 𝔭 L ∧ (Ideal.absNorm 𝔭).Prime ∧
      (Ideal.absNorm 𝔭 : ℝ) ≤ (4 * Real.log |(discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2 := by
  obtain ⟨P, hP, hPle⟩ := exists_small_degreeOne_prime_bs L hdeg hL
  obtain ⟨h1, h2, h3, h4⟩ := RS.splitsCompletelyRel_under K L hP
  exact ⟨P.under (𝓞 K), h1, h2, h3,
    by rw [h4]; exact (DSC.absNorm_prime_of_isDegreeOneUnramified hP).1, by rw [h4]; exact hPle⟩

end Chebotarev

#print axioms Chebotarev.exists_small_degreeOne_prime_bs
#print axioms Chebotarev.exists_small_prime_splitsCompletely_bs
#print axioms Chebotarev.exists_small_prime_splitsCompletelyRel_bs
