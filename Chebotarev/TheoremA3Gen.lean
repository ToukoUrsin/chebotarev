/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.Defs
import Chebotarev.Defs3
import Chebotarev.SmallLemmas
import Chebotarev.DedekindLogA
import Chebotarev.BadPrimesB
import Chebotarev.TheoremA
import Chebotarev.ZeroData
import Chebotarev.ExplicitFormulaBSA
import Chebotarev.KernelBoundsBS
import Chebotarev.BadPrimes3
import Chebotarev.PsiBound
import Chebotarev.FinalInequalityBSGen

/-!
# Theorem A with the Bach–Sorenson constants, any signature (assembly)
-/

open Chebotarev NumberField New

namespace Chebotarev

/-- **Theorem A, Bach–Sorenson constants, any signature.** Let K be a number field of degree n > 1
whose pole-removed Dedekind zeta function (s - 1) ζ_K(s) has no zero in Re s > 1/2. Then K has a prime
ideal, unramified and of degree one over ℚ, of norm at most (4 log |d_K| + 2.5 n + 5)². -/
theorem exists_degreeOne_prime_le_bs_gen (K : Type) [Field K] [NumberField K]
    (hdeg : 1 < Module.finrank ℚ K)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → poleRemovedZeta K ρ ≠ 0) :
    ∃ P : Ideal (𝓞 K), IsDegreeOneUnramified P ∧
      (Ideal.absNorm P : ℝ) ≤
        (4 * Real.log |(discr K : ℝ)| + 2.5 * (Module.finrank ℚ K : ℝ) + 5) ^ 2 := by
  classical
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := SL.three_le_abs_discr K hdeg
  have hw0 : ∀ i : PP K, 0 ≤ ((i.2 : ℝ) + 1) * ppLog i ^ 2 := fun i ↦ by positivity
  obtain ⟨O1, O2, O3, O6, -, O7, O8⟩ := ZD.zero_structure K hdeg hGRH
  set G : ℂ → ℂ := fun s ↦ s * poleRemovedZeta K s with hG
  have hmG : ∀ ρ, ((zmult G ρ : ℕ) : ℝ) ≠ 0 → G ρ = 0 := fun ρ h ↦
    eq_zero_of_zmult_ne_zero (by exact_mod_cast h)
  have hmre : ∀ ρ, ((zmult G ρ : ℕ) : ℝ) ≠ 0 → ρ.re ≤ 1 / 2 := by
    intro ρ h
    rcases O1 ρ (hmG ρ h) with h1 | ⟨k, rfl⟩
    · exact h1.le
    · simp only [Complex.neg_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hEF : ∀ x : ℝ, 1 < x →
      Summable (fun ρ : ℂ ↦ (((zmult G ρ : ℕ) : ℝ) : ℂ) * bsInt x ρ) ∧
      ((∑' i : PP K, (ppLog i * Real.log (ppNorm i)) * bsKer x (ppNorm i) : ℝ) : ℂ) =
        bsInt x 1 + bsInt x 0 - ∑' ρ : ℂ, (((zmult G ρ : ℕ) : ℝ) : ℂ) * bsInt x ρ := by
    intro x hx
    have h := EF3A.explicit_formula_bs_real (fun i : PP K ↦ ppNorm i)
      (fun i : PP K ↦ ((i.2 : ℝ) + 1) * ppLog i ^ 2) (fun ρ ↦ ((zmult G ρ : ℕ) : ℝ))
      one_le_ppNorm hw0 (fun ρ ↦ Nat.cast_nonneg _) hmre O2 (c := 2) (by norm_num)
      (DLA.summable_pp K 2 (by norm_num)).1
      (fun s hs ↦ by
        have := O3 s (by rw [hs]; norm_num)
        simpa using this) hx
    refine ⟨h.1, ?_⟩
    rw [← h.2.2]
    congr 2
    funext i
    rw [log_ppNorm]
    ring
  have hbad : ∀ x : ℝ, 2 ≤ x →
      ∑' i : PP K, (if ppNorm i ≤ x ∧ ¬ IsDegreeOneUnramified i.1.asIdeal then ppLog i else 0)
        ≤ Real.log x * Real.log |(discr K : ℝ)| / Real.log 2
          + 2 * (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
    intro x hx
    have h1 := BP3.bad_prime_bound_psi K hx
    have h2 := PSI.psi_le_two_mul (Real.sqrt x) (Real.sqrt_nonneg x)
    have h3 : (Module.finrank ℚ K : ℝ) * Chebyshev.psi (Real.sqrt x)
        ≤ 2 * (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Module.finrank ℚ K) : (0 : ℝ) ≤ _)
      linarith
    refine le_trans (b := Real.log x * Real.log |(discr K : ℝ)| / Real.log 2
      + (Module.finrank ℚ K : ℝ) * Chebyshev.psi (Real.sqrt x)) ?_ (by linarith)
    convert h1
  have hnr : (Module.finrank ℚ K : ℝ) =
      (InfinitePlace.nrRealPlaces K : ℝ) + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    exact_mod_cast this.symm
  obtain ⟨i, hiP, hile⟩ := FI3G.exists_good_le_bs_gen (fun i : PP K ↦ ppNorm i)
    (fun i : PP K ↦ ppLog i)
    (fun i : PP K ↦ IsDegreeOneUnramified i.1.asIdeal) (fun ρ ↦ ((zmult G ρ : ℕ) : ℝ))
    |(discr K : ℝ)| (Module.finrank ℚ K : ℝ)
    (InfinitePlace.nrRealPlaces K : ℝ) (InfinitePlace.nrComplexPlaces K : ℝ)
    hD3 (by exact_mod_cast hdeg) (SL.finrank_le_two_mul_log_discr K hdeg)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hnr one_le_ppNorm ppLog_nonneg
    (fun ρ ↦ Nat.cast_nonneg _) (fun x ↦ BPB.finite_ppNorm_le K x)
    (fun ρ hρ ↦ O1 ρ (hmG ρ hρ))
    (fun k ↦ le_of_eq (by
      show ((zmult G (-(k : ℂ)) : ℕ) : ℝ) = _
      rw [O6 k]; push_cast; split_ifs <;> simp))
    (by convert O7)
    (by convert O8)
    hEF
    (fun x hx ↦ KB3.bsInt_one_lower hx) (fun x hx ω ↦ KB3.bsInt_real_nonneg hx ω)
    (fun x hx ↦ KB3.bsInt_zero_le hx)
    (fun x hx ω hω ↦ KB3.bsInt_le_of_le_neg_one hx hω)
    (fun x hx ω hω ↦ KB3.bsInt_le_of_lt_neg_one hx hω)
    (fun x hx ρ hρ ↦ KB3.norm_bsInt_critical hx hρ)
    (fun x u hu hux ↦ KB3.log_mul_bsKer_le hu hux)
    (fun x hx ↦ by convert hbad x hx)
  refine ⟨i.1.asIdeal, hiP, le_trans ?_ hile⟩
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm i.1.asIdeal : ℝ) := by
    exact_mod_cast one_le_absNorm_heightOne i.1
  simpa [ppNorm] using le_self_pow₀ h1 (Nat.succ_ne_zero i.2)

end Chebotarev

#print axioms Chebotarev.exists_degreeOne_prime_le_bs_gen
