/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Main
import Chebotarev.RelativeSplit

/-!
# Relative version: a small prime of K splitting completely in a Galois extension L/K
(the trivial Frobenius class; L totally real or CM)
-/

open Chebotarev NumberField

namespace Chebotarev

/-- Let L/K be a Galois extension of number fields with L totally real or CM, L ≠ ℚ. Then some
nonzero prime 𝔭 of K with N𝔭 ≤ 2300000 · (log |d_L|)² splits completely in L. -/
theorem exists_small_prime_splitsCompletelyRel (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hdeg : 1 < Module.finrank ℚ L) (hL : IsTotallyReal L ∨ IsCMField L) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ RS.SplitsCompletelyRel 𝔭 L ∧
      (Ideal.absNorm 𝔭 : ℝ) ≤ 2300000 * (Real.log |(discr L : ℝ)|) ^ 2 := by
  obtain ⟨P, hP, hPle⟩ := exists_small_degreeOne_prime L hdeg hL
  obtain ⟨h1, h2, h3, h4⟩ := RS.splitsCompletelyRel_under K L hP
  exact ⟨P.under (𝓞 K), h1, h2, h3, by rw [h4]; exact hPle⟩

/-- The same in Frobenius form: the set of Frobenius elements at the primes of L above 𝔭 is {1}. -/
theorem exists_small_prime_frobenius_eq_one (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hdeg : 1 < Module.finrank ℚ L) (hL : IsTotallyReal L ∨ IsCMField L) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
      {σ : Gal(L/K) | ∃ Q ∈ 𝔭.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q} = {1} ∧
      (Ideal.absNorm 𝔭 : ℝ) ≤ 2300000 * (Real.log |(discr L : ℝ)|) ^ 2 := by
  obtain ⟨P, hP, hPle⟩ := exists_small_degreeOne_prime L hdeg hL
  obtain ⟨h1, h2, h3, h4⟩ := RS.frobeniusClass_under K L hP
  exact ⟨P.under (𝓞 K), h1, h2, h3, by rw [h4]; exact hPle⟩

end Chebotarev

#print axioms Chebotarev.exists_small_prime_splitsCompletelyRel
#print axioms Chebotarev.exists_small_prime_frobenius_eq_one
