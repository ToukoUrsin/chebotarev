/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# Definitions for Stage 2 (least prime with a given Frobenius)
-/

open scoped NumberField

namespace Chebotarev

/-- There is a prime P of L, unramified over ℤ, whose restriction 𝔭 = P ∩ 𝓞_K has residue degree one
over ℤ and norm at most B, and at which σ is an arithmetic Frobenius (σ x ≡ x^(N𝔭) mod P).
Since P is unramified, σ is then THE Frobenius of P over K, and the Frobenius class of 𝔭 in
Gal(L/K) is the conjugacy class of σ. -/
def HasSmallFrobPrime (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (σ : L ≃ₐ[K] L) (B : ℝ) : Prop :=
  ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P ≠ ⊥ ∧ P.ramificationIdx ℤ = 1 ∧
    (P.under (𝓞 K)).inertiaDeg ℤ = 1 ∧ IsArithFrobAt (𝓞 K) σ P ∧
    ((Ideal.absNorm (P.under (𝓞 K)) : ℕ) : ℝ) ≤ B

/-- A prime 𝔮 of E is clean for L: nonzero, of residue degree one over ℤ, and every prime of L above it
is unramified over ℤ (so 𝔮 is unramified over ℚ and unramified in L). -/
def IsCleanPrime {E : Type*} [Field E] [NumberField E] (L : Type*) [Field L] [NumberField L]
    [Algebra E L] (𝔮 : Ideal (𝓞 E)) : Prop :=
  𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 𝔮.inertiaDeg ℤ = 1 ∧
    ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔮 → Q.ramificationIdx ℤ = 1

end Chebotarev
