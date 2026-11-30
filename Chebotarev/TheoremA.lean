/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.Defs
import Chebotarev.SmallLemmas
import Chebotarev.DedekindLogA
import Chebotarev.CompletedB
import Chebotarev.FinalInequality
import Chebotarev.LogDerivSymm
import Chebotarev.BadPrimesB
import Chebotarev.KernelBounds
import Chebotarev.GrowthOrderOne
import Chebotarev.ZeroStructureA
import Chebotarev.ExplicitFormulaA
import Chebotarev.HadamardLiteD

/-!
# Theorem A: a small degree-one unramified prime in a totally complex field, under GRH for its zeta
(assembly of the preceding files)
-/

open Chebotarev NumberField New

namespace Chebotarev

/-- The pole-removed Dedekind zeta function of upstream (entire; equals (s-1)·ζ_K(s) on Re s > 1). -/
noncomputable abbrev poleRemovedZeta (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1))

section aux
variable {K : Type*} [Field K] [NumberField K]

lemma one_le_absNorm_heightOne (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    1 ≤ Ideal.absNorm v.asIdeal := by
  rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

lemma one_le_ppNorm (i : PP K) : 1 ≤ ppNorm i :=
  one_le_pow₀ (by exact_mod_cast one_le_absNorm_heightOne i.1)

lemma ppLog_nonneg (i : PP K) : 0 ≤ ppLog i := Real.log_natCast_nonneg _

lemma log_ppNorm (i : PP K) : Real.log (ppNorm i) = ((i.2 : ℝ) + 1) * ppLog i := by
  unfold ppNorm ppLog
  rw [Real.log_pow]
  push_cast
  ring

end aux

lemma eq_zero_of_zmult_ne_zero {f : ℂ → ℂ} {ρ : ℂ} (h : zmult f ρ ≠ 0) : f ρ = 0 := by
  apply apply_eq_zero_of_analyticOrderAt_ne_zero
  intro h0
  exact h (by simp [zmult, h0])

/-- **Theorem A.** Let K be a totally complex number field whose pole-removed Dedekind zeta function
has no zero in Re s > 1/2. Then K has a prime ideal, unramified and of degree one over ℚ, of norm
at most 100000 · (log |d_K|)². -/
theorem exists_degreeOne_prime_le (K : Type) [Field K] [NumberField K] (hK : IsTotallyComplex K)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → poleRemovedZeta K ρ ≠ 0) :
    ∃ P : Ideal (𝓞 K), IsDegreeOneUnramified P ∧
      (Ideal.absNorm P : ℝ) ≤ 100000 * (Real.log |(discr K : ℝ)|) ^ 2 := by
  classical
  haveI := hK
  have hdeg : 1 < Module.finrank ℚ K := by
    have h2 := SL.nrComplexPlaces_eq_of_isTotallyComplex K
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    omega
  obtain ⟨hH, hZ, E, hE, hsymm, hEg, hrel⟩ := CZB.completed_zeta K hK hGRH
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := SL.three_le_abs_discr K hdeg
  have hw0 : ∀ i : PP K, 0 ≤ ((i.2 : ℝ) + 1) * ppLog i ^ 2 := fun i ↦ by positivity
  obtain ⟨O1, O2, O3, O4, O5⟩ := ZSA.zero_structure_gen (poleRemovedZeta K) E (dedekindZeta K)
    |(discr K : ℝ)| (InfinitePlace.nrComplexPlaces K)
    (fun i : PP K ↦ ppNorm i) (fun i : PP K ↦ ppLog i) (fun i : PP K ↦ ((i.2 : ℝ) + 1) * ppLog i ^ 2)
    (by linarith) hH hE hsymm
    (fun f : ℂ → ℂ ↦ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε)))
    hEg
    (GO.growth_order_one (poleRemovedZeta K) E |(discr K : ℝ)| (InfinitePlace.nrComplexPlaces K)
      (by linarith) hEg hrel)
    hrel hGRH hZ one_le_ppNorm ppLog_nonneg hw0
    (fun σ hσ ↦ (DLA.summable_pp K σ hσ).2) (fun σ hσ ↦ (DLA.summable_pp K σ hσ).1)
    (fun s hs ↦ DLA.logDeriv_dedekindZeta K hs) (fun s hs ↦ DLA.deriv_logDeriv_dedekindZeta K hs)
    SL.re_logDeriv_Gammaℂ_two_nonpos
    (fun f hf hne hg ↦ HLD.hadamard_lite_order_one hf hne hg)
    (fun F hF hne hs hsum hHL hcrit σ hσ ↦ LDS.re_logDeriv_critical hF hne hs hsum hHL hcrit hσ)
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
      Summable (fun ρ : ℂ ↦ (((zmult G ρ : ℕ) : ℝ) : ℂ) * kerInt x ρ) ∧
      ((∑' i : PP K, (ppLog i * Real.log (ppNorm i)) * ker x (ppNorm i) : ℝ) : ℂ) =
        kerInt x 1 + kerInt x 0 - ∑' ρ : ℂ, (((zmult G ρ : ℕ) : ℝ) : ℂ) * kerInt x ρ := by
    intro x hx
    have h := EFA.explicit_formula (fun i : PP K ↦ ppNorm i)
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
  obtain ⟨i, ⟨hi0, hiP⟩, hile⟩ := FI.exists_good_le (fun i : PP K ↦ ppNorm i) (fun i : PP K ↦ ppLog i)
    (fun i : PP K ↦ i.2 = 0 ∧ IsDegreeOneUnramified i.1.asIdeal) (fun ρ ↦ ((zmult G ρ : ℕ) : ℝ))
    |(discr K : ℝ)| (Module.finrank ℚ K : ℝ)
    hD3 (Nat.cast_nonneg _) (SL.finrank_le_two_mul_log_discr K hdeg) one_le_ppNorm ppLog_nonneg
    (fun ρ ↦ Nat.cast_nonneg _) (fun x ↦ BPB.finite_ppNorm_le K x)
    (fun ρ hρ ↦ O1 ρ (hmG ρ hρ)) O4 O5 hEF
    (fun x hx ↦ KB.kerInt_one_lower hx) (fun x hx ω ↦ KB.kerInt_real_nonneg hx ω)
    (fun x hx ω hω ↦ KB.kerInt_nonpos_le hx hω) (fun x hx ω hω ↦ KB.kerInt_neg_le hx hω)
    (fun x hx ρ hρ ↦ KB.norm_kerInt_critical hx hρ)
    (fun x hx ↦ by convert BPB.bad_prime_powers_bound K hx)
  refine ⟨i.1.asIdeal, hiP, ?_⟩
  have h1 : ppNorm i = (Ideal.absNorm i.1.asIdeal : ℝ) := by simp [ppNorm, hi0]
  rw [← h1]
  exact hile

end Chebotarev

#print axioms Chebotarev.exists_degreeOne_prime_le
