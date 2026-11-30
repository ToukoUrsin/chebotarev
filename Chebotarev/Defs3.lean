/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Definitions for the Bach–Sorenson kernel
-/

namespace Chebotarev

/-- The Bach–Sorenson test kernel (with parameter a = 1): u ↦ (u/x) · log (x/u) on u ≤ x, zero beyond. -/
noncomputable def bsKer (x u : ℝ) : ℝ := if u ≤ x then u / x * Real.log (x / u) else 0

/-- bsInt x ω = ∫_1^x u^(ω-1) · log u · (u/x) · log (x/u) du. -/
noncomputable def bsInt (x : ℝ) (ω : ℂ) : ℂ :=
  ∫ u in (1 : ℝ)..x, (u : ℂ) ^ (ω - 1) * ((Real.log u * (u / x * Real.log (x / u)) : ℝ) : ℂ)

end Chebotarev
