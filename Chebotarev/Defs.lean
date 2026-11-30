/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Definitions used in the statements of this project
-/

open scoped NumberField

namespace Chebotarev

/-- A nonzero prime ideal `P` of `𝓞 K` which is unramified and of residue degree one over `ℤ`
(so its norm is a rational prime `p`, and `P` is a "split" prime above `p`). -/
def IsDegreeOneUnramified {K : Type*} [Field K] [NumberField K] (P : Ideal (𝓞 K)) : Prop :=
  P.IsPrime ∧ P ≠ ⊥ ∧ P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

/-- The rational prime `p` splits completely in the number field `L`: every prime ideal of
`𝓞 L` containing `p` is unramified of residue degree one over `ℤ`. -/
def SplitsCompletely (p : ℕ) (L : Type*) [Field L] [NumberField L] : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P → P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

/-- Multiplicity of `ρ` as a zero of `f` (`0` if `f ρ ≠ 0`; junk `0` if `f` vanishes near `ρ`). -/
noncomputable def zmult (f : ℂ → ℂ) (ρ : ℂ) : ℕ := (analyticOrderAt f ρ).toNat

/-- The test kernel `u ↦ (1 - u/x)^3` on `u ≤ x`, zero beyond. -/
noncomputable def ker (x u : ℝ) : ℝ := if u ≤ x then (1 - u / x) ^ 3 else 0

/-- `kerInt x ω = ∫_1^x u^(ω-1) · log u · (1 - u/x)^3 du`. -/
noncomputable def kerInt (x : ℝ) (ω : ℂ) : ℂ :=
  ∫ u in (1 : ℝ)..x, (u : ℂ) ^ (ω - 1) * ((Real.log u * (1 - u / x) ^ 3 : ℝ) : ℂ)

/-- Index set for prime ideal powers `𝔓^(k+1)` of `𝓞 K`. -/
abbrev PP (K : Type*) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ

/-- Norm `N(𝔓)^(k+1)` of the prime power indexed by `i = (𝔓, k)`. -/
noncomputable def ppNorm {K : Type*} [Field K] [NumberField K] (i : PP K) : ℝ :=
  (Ideal.absNorm i.1.asIdeal : ℝ) ^ (i.2 + 1)

/-- `log N(𝔓)` for `i = (𝔓, k)` (the von Mangoldt weight of the prime power). -/
noncomputable def ppLog {K : Type*} [Field K] [NumberField K] (i : PP K) : ℝ :=
  Real.log (Ideal.absNorm i.1.asIdeal)

end Chebotarev
