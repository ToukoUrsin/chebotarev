/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.Defs
import Chebotarev.SmallLemmas
import Chebotarev.DedekindLogA
import Chebotarev.CompletedGen
import Chebotarev.LogDerivSymm
import Chebotarev.HadamardLiteD
import Chebotarev.TheoremA
import Chebotarev.GammaRFacts
import Chebotarev.ZeroStructure3GenA

/-!
# Zeros of the pole-removed Dedekind zeta function under GRH, any signature

For a number field K of degree > 1 whose pole-removed zeta function H = (s - 1) ζ_K has no zero in
Re s > 1/2: the zeros of G = s H lie on Re s = 1/2 or at -k (k ≥ 0, multiplicity
r₂ + [k even] r₁), the Hadamard expansion of (log G)'' and the bound for the critical zero sum.
-/

open Chebotarev NumberField New

namespace Chebotarev.ZD

open Classical in
theorem zero_structure (K : Type) [Field K] [NumberField K] (hdeg : 1 < Module.finrank ℚ K)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → poleRemovedZeta K ρ ≠ 0) :
    (∀ ρ, (fun s : ℂ ↦ s * poleRemovedZeta K s) ρ = 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ)) ∧
    Summable (fun ρ : ℂ ↦ (zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) ρ : ℝ) / (1 + ‖ρ‖) ^ 2) ∧
    (∀ s : ℂ, 1 < s.re → HasSum (fun ρ : ℂ ↦ (zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) ρ : ℂ) / (s - ρ) ^ 2)
        (1 / s ^ 2 + 1 / (s - 1) ^ 2
          - ∑' i : PP K, ((((i.2 : ℝ) + 1) * ppLog i ^ 2 : ℝ) : ℂ) * ((ppNorm i : ℝ) : ℂ) ^ (-s))) ∧
    (∀ k : ℕ, zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) (-(k : ℂ)) =
        InfinitePlace.nrComplexPlaces K + if Even k then InfinitePlace.nrRealPlaces K else 0) ∧
    (∀ ρ : ℂ, zmult (poleRemovedZeta K) ρ ≤ zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) ρ) ∧
    Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then (zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) ρ : ℝ) / ‖ρ + 1‖ ^ 2 else 0) ∧
    ∑' ρ : ℂ, (if ρ.re = 1 / 2 then (zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) ρ : ℝ) / ‖ρ + 1‖ ^ 2 else 0)
      ≤ 1 + Real.log |(discr K : ℝ)| / 3
        - ((Real.log Real.pi + 1 / 2) / 3 * (InfinitePlace.nrRealPlaces K : ℝ)
          + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * (InfinitePlace.nrComplexPlaces K : ℝ)) := by
  obtain ⟨hH, hZ, E, hE, hsymm, hEg, hrel⟩ := CZG.completed_zeta_anySignature K hGRH
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := SL.three_le_abs_discr K hdeg
  have hw0 : ∀ i : PP K, 0 ≤ ((i.2 : ℝ) + 1) * ppLog i ^ 2 := fun i ↦ by positivity
  have hΓC : (logDeriv Complex.Gammaℂ 2).re ≤ -(Real.log (2 * Real.pi) - 1 / 2) := by
    rw [SL.logDeriv_Gammaℂ_two, Complex.ofReal_re]
    have := Real.one_half_lt_eulerMascheroniConstant
    linarith
  obtain ⟨O1, O2, O3, O6, O5, O7, O8⟩ := ZS3GA.zero_structure_bs_gen (poleRemovedZeta K) E
    (dedekindZeta K) |(discr K : ℝ)| (InfinitePlace.nrRealPlaces K) (InfinitePlace.nrComplexPlaces K)
    (fun i : PP K ↦ ppNorm i) (fun i : PP K ↦ ppLog i) (fun i : PP K ↦ ((i.2 : ℝ) + 1) * ppLog i ^ 2)
    (by linarith) hH hE hsymm
    (fun f : ℂ → ℂ ↦ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε)))
    hEg
    (GR.growth_order_one_gen (poleRemovedZeta K) E |(discr K : ℝ)| (InfinitePlace.nrRealPlaces K)
      (InfinitePlace.nrComplexPlaces K) (by linarith) hEg hrel)
    hrel hGRH hZ one_le_ppNorm ppLog_nonneg hw0
    (fun σ hσ ↦ (DLA.summable_pp K σ hσ).2) (fun σ hσ ↦ (DLA.summable_pp K σ hσ).1)
    (fun s hs ↦ DLA.logDeriv_dedekindZeta K hs) (fun s hs ↦ DLA.deriv_logDeriv_dedekindZeta K hs)
    (-(Real.log Real.pi + 1 / 2) / 2) (-(Real.log (2 * Real.pi) - 1 / 2))
    GR.re_logDeriv_Gammaℝ_two_le hΓC
    (fun f hf hne hg ↦ HLD.hadamard_lite_order_one hf hne hg)
    (fun F hF hne hs hsum hHL hcrit σ hσ ↦ LDS.re_logDeriv_critical hF hne hs hsum hHL hcrit hσ)
  refine ⟨O1, O2, O3, O6, O5, O7, ?_⟩
  have h9 := O8
  have h8 : (2 : ℝ) / 3 * ((InfinitePlace.nrRealPlaces K : ℝ) * (-(Real.log Real.pi + 1 / 2) / 2)
        + (InfinitePlace.nrComplexPlaces K : ℝ) * (-(Real.log (2 * Real.pi) - 1 / 2)))
      = -((Real.log Real.pi + 1 / 2) / 3 * (InfinitePlace.nrRealPlaces K : ℝ)
          + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * (InfinitePlace.nrComplexPlaces K : ℝ)) := by ring
  linarith

open Classical in
theorem zeroData (K : Type) [Field K] [NumberField K] (hdeg : 1 < Module.finrank ℚ K)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → poleRemovedZeta K ρ ≠ 0) :
    ∃ M : ℂ → ℝ, (∀ ρ, (zmult (poleRemovedZeta K) ρ : ℝ) ≤ M ρ) ∧
      (∀ ρ, M ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ)) ∧
      (∀ k : ℕ, M (-(k : ℂ)) ≤ (InfinitePlace.nrComplexPlaces K : ℝ)
          + (if Even k then (InfinitePlace.nrRealPlaces K : ℝ) else 0)) ∧
      Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then M ρ / ‖ρ + 1‖ ^ 2 else 0) ∧
      ∑' ρ : ℂ, (if ρ.re = 1 / 2 then M ρ / ‖ρ + 1‖ ^ 2 else 0)
        ≤ 1 + Real.log |(discr K : ℝ)| / 3
          - ((Real.log Real.pi + 1 / 2) / 3 * (InfinitePlace.nrRealPlaces K : ℝ)
            + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * (InfinitePlace.nrComplexPlaces K : ℝ)) := by
  obtain ⟨O1, -, -, O6, O5, O7, O8⟩ := zero_structure K hdeg hGRH
  refine ⟨fun ρ ↦ (zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) ρ : ℝ), fun ρ ↦ Nat.cast_le.mpr (O5 ρ), fun ρ hρ ↦ ?_, fun k ↦ ?_,
    O7, O8⟩
  · have hρ' : ((zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) ρ : ℕ) : ℝ) ≠ 0 := hρ
    exact O1 ρ (eq_zero_of_zmult_ne_zero (f := (fun s : ℂ ↦ s * poleRemovedZeta K s)) (by exact_mod_cast hρ'))
  · refine le_of_eq ?_
    show ((zmult (fun s : ℂ ↦ s * poleRemovedZeta K s) (-(k : ℂ)) : ℕ) : ℝ) = _
    rw [O6 k]
    push_cast
    split_ifs <;> simp

end Chebotarev.ZD

#print axioms Chebotarev.ZD.zero_structure
#print axioms Chebotarev.ZD.zeroData
