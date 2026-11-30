/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.Defs
import Chebotarev.SmallLemmas
import Chebotarev.Descent
import Chebotarev.QuadDiscA
import Chebotarev.ImagQuadExt
import Chebotarev.TheoremA

/-!
# Stage 1: the least prime splitting completely in a totally real or CM Galois field
(GRH-conditional bound of Lagarias–Odlyzko type; the GRH input is the pair of upstream axioms)

The constant 2300000 is this project's own, not taken from a paper. These theorems are superseded
by the Bach–Sorenson bound of Main3.lean and Main2.lean and are kept as proved.

* Chebotarev.exists_small_degreeOne_prime: a totally real or CM number field L of degree > 1 has a
  prime ideal, unramified and of residue degree one over ℚ, of norm ≤ 2300000 · (log |d_L|)².
* Chebotarev.exists_small_prime_splitsCompletely: if moreover L/ℚ is Galois, some rational prime
  p ≤ 2300000 · (log |d_L|)² splits completely in L.
-/

open Chebotarev NumberField New

namespace Chebotarev

/-- **Theorem B.** Let L be a number field of degree > 1 which is totally real or CM. Then L has a
prime ideal which is unramified and of residue degree one over ℚ, of norm at most
2300000 · (log |d_L|)². (No Galois hypothesis. Conditional on GRH for the Dedekind zeta function of
L resp. L(i), which enters only through the two axioms of Chebotarev/Upstream.lean.) -/
theorem exists_small_degreeOne_prime (L : Type) [Field L] [NumberField L]
    (hdeg : 1 < Module.finrank ℚ L) (hL : IsTotallyReal L ∨ IsCMField L) :
    ∃ P : Ideal (𝓞 L), IsDegreeOneUnramified P ∧
      (Ideal.absNorm P : ℝ) ≤ 2300000 * (Real.log |(discr L : ℝ)|) ^ 2 := by
  have hDL : (3 : ℝ) ≤ |(discr L : ℝ)| := SL.three_le_abs_discr L hdeg
  have hlogL : 0 < Real.log |(discr L : ℝ)| := Real.log_pos (by linarith)
  rcases hL with hreal | hCM
  · -- totally real: pass to K = L(i)
    obtain ⟨K, _, _, _, i, hi, hrank, hiL, hKc, hconj⟩ := IQE.exists_totallyComplex_quadratic_ext L
    obtain ⟨P, hP, hPle⟩ := exists_degreeOne_prime_le K hKc
      (fun ρ hρ ↦ LiteratureERH.centralConj_poleRemovedZeta K hconj hρ)
    refine ⟨P.under (𝓞 L), DSC.isDegreeOneUnramified_under L K hP, ?_⟩
    rw [DSC.absNorm_under_eq L K hP]
    -- discriminant comparison
    have hdisc := QDA.natAbs_discr_le_of_sq_eq_neg_one L K hrank i hi hiL
    have hKdeg : 1 < Module.finrank ℚ K := by
      have := Module.finrank_mul_finrank ℚ L K
      rw [hrank] at this
      omega
    have hDK : (3 : ℝ) ≤ |(discr K : ℝ)| := SL.three_le_abs_discr K hKdeg
    have hcast : ∀ z : ℤ, |(z : ℝ)| = ((z.natAbs : ℕ) : ℝ) := fun z ↦ by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hDKle : |(discr K : ℝ)| ≤ 4 ^ Module.finrank ℚ L * |(discr L : ℝ)| ^ 2 := by
      rw [hcast, hcast]
      exact_mod_cast hdisc
    have hlogK : Real.log |(discr K : ℝ)| ≤
        (Module.finrank ℚ L : ℝ) * Real.log 4 + 2 * Real.log |(discr L : ℝ)| := by
      have h0 : (0 : ℝ) < |(discr L : ℝ)| := by linarith
      calc Real.log |(discr K : ℝ)|
          ≤ Real.log (4 ^ Module.finrank ℚ L * |(discr L : ℝ)| ^ 2) :=
            Real.log_le_log (by linarith) hDKle
        _ = (Module.finrank ℚ L : ℝ) * Real.log 4 + 2 * Real.log |(discr L : ℝ)| := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            push_cast
            ring
    have hn := SL.finrank_le_two_mul_log_discr L hdeg
    have hlog4 : Real.log 4 ≤ 1.39 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]
      have := Real.log_two_lt_d9
      linarith
    have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlogK0 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by linarith)
    have hlogK' : Real.log |(discr K : ℝ)| ≤ 4.78 * Real.log |(discr L : ℝ)| := by
      have h1 : (Module.finrank ℚ L : ℝ) * Real.log 4 ≤ (2 * Real.log |(discr L : ℝ)|) * 1.39 :=
        mul_le_mul hn hlog4 hlog4' (by positivity)
      linarith
    have hsq : (Real.log |(discr K : ℝ)|) ^ 2 ≤ 23 * (Real.log |(discr L : ℝ)|) ^ 2 := by
      have := pow_le_pow_left₀ hlogK0 hlogK' 2
      nlinarith [sq_nonneg (Real.log |(discr L : ℝ)|)]
    calc (Ideal.absNorm P : ℝ) ≤ 100000 * (Real.log |(discr K : ℝ)|) ^ 2 := hPle
      _ ≤ 100000 * (23 * (Real.log |(discr L : ℝ)|) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 2300000 * (Real.log |(discr L : ℝ)|) ^ 2 := by ring
  · -- CM: apply Theorem A to L itself
    obtain ⟨P, hP, hPle⟩ := exists_degreeOne_prime_le L IsCMField.to_isTotallyComplex
      (fun ρ hρ ↦ LiteratureERH.cm_poleRemovedZeta L hρ)
    refine ⟨P, hP, hPle.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- **Main theorem (Stage 1).** Let L/ℚ be a Galois number field of degree > 1 which is totally real
or CM. Then some rational prime p ≤ 2300000 · (log |d_L|)² splits completely in L.
(Conditional on GRH for the Dedekind zeta function of L resp. L(i), which enters only through the
two axioms of Chebotarev/Upstream.lean.) -/
theorem exists_small_prime_splitsCompletely (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hdeg : 1 < Module.finrank ℚ L) (hL : IsTotallyReal L ∨ IsCMField L) :
    ∃ p : ℕ, p.Prime ∧ SplitsCompletely p L ∧
      (p : ℝ) ≤ 2300000 * (Real.log |(discr L : ℝ)|) ^ 2 := by
  obtain ⟨P, hP, hPle⟩ := exists_small_degreeOne_prime L hdeg hL
  exact ⟨Ideal.absNorm P, (DSC.absNorm_prime_of_isDegreeOneUnramified hP).1,
    DSC.splitsCompletely_of_isGalois L hP, hPle⟩

end Chebotarev

#print axioms Chebotarev.exists_small_degreeOne_prime
#print axioms Chebotarev.exists_small_prime_splitsCompletely
