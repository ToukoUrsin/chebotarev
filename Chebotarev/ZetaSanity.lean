/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.CompletedB
import Chebotarev.TheoremA
import Chebotarev.Stage2.GrowthA

/-!
# Sanity: the GRH hypothesis is about the genuine function (s - 1) ζ_K(s)

Upstream's entireRayHeckeL is defined by choice (and is 0 if no entire continuation exists). Here we
check, unconditionally and for every number field K, that poleRemovedZeta K is entire and equals
(s - 1) ζ_K(s) on Re s > 1. So the hypothesis "poleRemovedZeta K has no zero in Re s > 1/2" used in
this project is exactly GRH for ζ_K.
-/

open Chebotarev NumberField New

namespace Chebotarev

theorem poleRemovedZeta_spec (K : Type) [Field K] [NumberField K] :
    Differentiable ℂ (poleRemovedZeta K) ∧
      ∀ s : ℂ, 1 < s.re → poleRemovedZeta K s = (s - 1) * dedekindZeta K s := by
  obtain ⟨f, hf, hfz, -⟩ := S2.GrowthA.poleRemovedDedekindZeta_orderOne K
  have hprin := CZB.normRayClassChar_one_isPrincipal K
  have hL : IsEntireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) f :=
    ⟨hf, fun s hs ↦ by
      rw [ite_eq_left hprin, (CZB.hasSum_normRayClassChar_one K hs).tsum_eq]
      exact hfz s hs⟩
  rw [show poleRemovedZeta K = f from entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
  exact ⟨hf, hfz⟩

end Chebotarev

#print axioms Chebotarev.poleRemovedZeta_spec
