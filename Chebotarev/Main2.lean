/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.Defs
import Chebotarev.Stage2.Defs
import Chebotarev.TheoremA
import Chebotarev.CompletedGen
import Chebotarev.Main3
import Chebotarev.Stage2.Frobenius
import Chebotarev.Stage2.Sanity
import Chebotarev.Stage2.AbelianA

/-!
# Stages 2 and 3: the least prime with a given Frobenius, Bach–Sorenson constants

* Chebotarev.bach_sorenson_of_GRH: Bach–Sorenson, Math. Comp. 65 (1996), Theorem 5.1, for an arbitrary
  Galois extension L/K of number fields, with GRH for ζ_L as an explicit hypothesis.
* Chebotarev.bach_sorenson: the same for L totally real or CM, where GRH for ζ_L is supplied by the
  axioms of Chebotarev/Upstream.lean.

Proof: Deuring's reduction to the cyclic (abelian) extension L / L^⟨σ⟩ (S2.Frob), then class field
theory (upstream conductorRayRealization) to write ζ_L as a product of ray class L-functions of the
fixed field, and the explicit formula with the Bach–Sorenson kernel for the σ-twisted combination.
-/

open Chebotarev NumberField New

namespace Chebotarev

/-- **Bach–Sorenson, Theorem 5.1 (GRH as a hypothesis).** Let L/K be a Galois extension of number
fields, n = [L:ℚ] > 1, and assume that ζ_L has no zero in Re s > 1/2. Then for every σ ∈ Gal(L/K)
there is a prime 𝔓 of L, unramified over ℚ, such that 𝔭 = 𝔓 ∩ K has residue degree one over ℚ,
σ is the Frobenius automorphism of 𝔓 over K, and N𝔭 ≤ (4 log |d_L| + 2.5 n + 5)². -/
theorem bach_sorenson_of_GRH (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hdeg : 1 < Module.finrank ℚ L)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → poleRemovedZeta L ρ ≠ 0) (σ : L ≃ₐ[K] L) :
    HasSmallFrobPrime K L σ
      ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2) :=
  S2.Frob.hasSmallFrobPrime_of_abelian L _
    (fun E _ _ _ _ τ ↦ S2.AbA.hasSmallFrobPrime_abelian E L hdeg hGRH τ) K σ

/-- **Main theorem (effective Chebotarev with the Bach–Sorenson constants, totally real and CM
fields).** Let L/K be a Galois extension of number fields with L totally real or CM. Then for every
σ ∈ Gal(L/K) there is a prime 𝔓 of L, unramified over ℚ, such that 𝔭 = 𝔓 ∩ K has residue degree one
over ℚ, σ is the Frobenius automorphism of 𝔓 over K, and N𝔭 ≤ (4 log |d_L| + 2.5 [L:ℚ] + 5)².
(The case L = ℚ is trivial and included.) -/
theorem bach_sorenson (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hL : IsTotallyReal L ∨ IsCMField L) (σ : L ≃ₐ[K] L) :
    HasSmallFrobPrime K L σ
      ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2) := by
  rcases Nat.lt_or_ge 1 (Module.finrank ℚ L) with hdeg | h1
  · exact bach_sorenson_of_GRH K L hdeg
      (fun _ hρ ↦ poleRemovedZeta_ne_zero_of_real_or_CM L hL hρ) σ
  · exact S2.Sanity.bach_sorenson_of_finrank_eq_one K L (le_antisymm h1 Module.finrank_pos) σ

/-- The main theorem in textbook form: there is a nonzero prime 𝔭 of K, of degree one and unramified
over ℚ, unramified in L, with N𝔭 a rational prime ≤ (4 log |d_L| + 2.5 [L:ℚ] + 5)², whose Frobenius
class in Gal(L/K) is the conjugacy class of σ. -/
theorem bach_sorenson_frobeniusClass (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hL : IsTotallyReal L ∨ IsCMField L)
    (σ : L ≃ₐ[K] L) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1 ∧
      (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔭 → Q.ramificationIdx (𝓞 K) = 1) ∧
      {τ : L ≃ₐ[K] L | ∃ Q ∈ 𝔭.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) τ Q} = {τ | IsConj σ τ} ∧
      (Ideal.absNorm 𝔭).Prime ∧
      ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ≤
        ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2) :=
  (S2.Sanity.hasSmallFrobPrime_iff_frobeniusClass K L σ _).mp (bach_sorenson K L hL σ)

end Chebotarev

#print axioms Chebotarev.bach_sorenson_of_GRH
#print axioms Chebotarev.bach_sorenson
#print axioms Chebotarev.bach_sorenson_frobeniusClass
