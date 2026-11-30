/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Upstream
import Chebotarev.Defs
import Chebotarev.Descent
import Chebotarev.RelativeSplit
import Chebotarev.Stage2.Defs
import Chebotarev.Stage2.Frobenius

/-!
# Sanity lemmas for HasSmallFrobPrime (textbook form of the definition; the degree-one case)
-/

open scoped NumberField Pointwise
open Chebotarev NumberField

namespace Chebotarev.S2.Sanity

section
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- S1: monotone in the bound. -/
theorem hasSmallFrobPrime_mono (σ : L ≃ₐ[K] L) {B B' : ℝ} (h : B ≤ B')
    (H : HasSmallFrobPrime K L σ B) : HasSmallFrobPrime K L σ B' := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := H
  exact ⟨P, h1, h2, h3, h4, h5, h6.trans h⟩

/-- S2: the case σ = 1 does not depend on K: it says exactly that L has a prime ideal,
unramified of degree one over ℤ, of norm ≤ B (the conclusion of Main3.exists_small_degreeOne_prime_bs). -/
theorem hasSmallFrobPrime_one_iff_degreeOne (B : ℝ) :
    HasSmallFrobPrime K L (1 : L ≃ₐ[K] L) B ↔
      ∃ P : Ideal (𝓞 L), IsDegreeOneUnramified P ∧ ((Ideal.absNorm P : ℕ) : ℝ) ≤ B := by
  constructor
  · rintro ⟨P, hP, hne, he, hf, hfrob, hB⟩
    have hfrel : P.inertiaDeg (𝓞 K) = 1 := (RS.isArithFrobAt_one_iff K L hne).mp hfrob
    have htow := Ideal.inertiaDeg_tower (R := ℤ) (P.under (𝓞 K)) P
    rw [hf, hfrel] at htow
    have hn := Ideal.absNorm_pow_inertiaDeg (P.under (𝓞 K)) P
    rw [hfrel, pow_one] at hn
    exact ⟨P, ⟨hP, hne, he, htow⟩, by rw [← hn]; exact hB⟩
  · rintro ⟨P, hP, hB⟩
    have hrel := RS.relative_eq_one K L hP
    have hu := DSC.isDegreeOneUnramified_under K L hP
    have hn := DSC.absNorm_under_eq K L hP
    obtain ⟨hprime, hne, he, hf⟩ := hP
    exact ⟨P, hprime, hne, he, hu.2.2.2, (RS.isArithFrobAt_one_iff K L hne).mpr hrel.2,
      by rw [hn]; exact hB⟩

/-- S3: HasSmallFrobPrime in textbook form: there is a nonzero prime 𝔭 of K, of degree one and
unramified over ℚ, unramified in L, with N𝔭 a rational prime ≤ B, whose Frobenius class
(the set of all Frobenius elements at primes of L above 𝔭) is the conjugacy class of σ. -/
theorem hasSmallFrobPrime_iff_frobeniusClass (σ : L ≃ₐ[K] L) (B : ℝ) :
    HasSmallFrobPrime K L σ B ↔
      ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1 ∧
        (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔭 → Q.ramificationIdx (𝓞 K) = 1) ∧
        {τ : Gal(L/K) | ∃ Q ∈ 𝔭.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) τ Q} = {τ | IsConj σ τ} ∧
        (Ideal.absNorm 𝔭).Prime ∧ ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ≤ B := by
  constructor
  · rintro ⟨P, hP, hne, he, hf, hfrob, hB⟩
    have hrel := S2.Frob.ramificationIdx_eq_one_of_int K L he
    have h𝔭 : (P.under (𝓞 K)).IsPrime := hP.under _
    have h𝔭ne : P.under (𝓞 K) ≠ ⊥ := Ideal.under_ne_bot (𝓞 K) hne
    have hPo : P.LiesOver (P.under (𝓞 K)) := ⟨rfl⟩
    have hunram : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver (P.under (𝓞 K)) →
        Q.ramificationIdx (𝓞 K) = 1 := by
      intro Q hQ hQo
      rw [← hrel.1]
      exact Ideal.ramificationIdx_eq_of_isGaloisGroup (P.under (𝓞 K)) Q P Gal(L/K)
    refine ⟨P.under (𝓞 K), h𝔭, h𝔭ne, hrel.2, hf, hunram, ?_,
      (DSC.absNorm_prime_of_isDegreeOneUnramified ⟨h𝔭, h𝔭ne, hrel.2, hf⟩).1, hB⟩
    ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Q, ⟨hQ, hQo⟩, hτ⟩
      obtain ⟨g, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 K)) P Q Gal(L/K)
      have hne' : g • P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭ne (g • P)
      have he' : (g • P).ramificationIdx ℤ = 1 := by rw [Ideal.ramificationIdx_smul]; exact he
      have := S2.Frob.isArithFrobAt_unique K L hne' he' (hfrob.conj g) hτ
      exact isConj_iff.mpr ⟨g, this⟩
    · intro hc
      obtain ⟨g, rfl⟩ := isConj_iff.mp hc
      exact ⟨g • P, ⟨Ideal.IsPrime.smul g, ⟨(Ideal.under_smul (𝓞 K) P g).symm⟩⟩, hfrob.conj g⟩
  · rintro ⟨𝔭, h𝔭, hne, he, hf, hunram, hset, -, hB⟩
    have hσ : σ ∈ {τ : Gal(L/K) | ∃ Q ∈ 𝔭.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) τ Q} := by
      rw [hset]; exact IsConj.refl σ
    obtain ⟨Q, ⟨hQ, hQo⟩, hfrob⟩ := hσ
    have hu : Q.under (𝓞 K) = 𝔭 := hQo.over.symm
    have hQo' : Q.LiesOver (Q.under (𝓞 K)) := ⟨rfl⟩
    have htow := Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q
    rw [hu, he, hunram Q hQ hQo] at htow
    exact ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot hne Q, htow, hu ▸ hf, hfrob, hu ▸ hB⟩

end

/-! ### S4: the excluded case [L : ℚ] = 1 is trivially true (prime 2) -/

section DegreeOne
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem hasSmallFrobPrime_two_of_finrank_eq_one (hL : Module.finrank ℚ L = 1) (σ : L ≃ₐ[K] L) :
    HasSmallFrobPrime K L σ 2 := by
  -- σ = 1
  have hKL : Module.finrank K L = 1 := by
    have h := Module.finrank_mul_finrank ℚ K L
    rw [hL] at h
    exact Nat.eq_one_of_mul_eq_one_left h
  have hcard : Nat.card Gal(L/K) = 1 := by rw [IsGalois.card_aut_eq_finrank, hKL]
  have hsub : Subsingleton Gal(L/K) := (Nat.card_eq_one_iff_unique.mp hcard).1
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  -- a prime above 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨Q, hQ, hQo⟩⟩ := (Ideal.span {((2 : ℕ) : ℤ)}).nonempty_primesOver (S := 𝓞 L)
  have h2 : ((2 : ℕ) : 𝓞 L) ∈ Q := DSC.mem_of_liesOver_span hQo
  have hsplit := RS.splitsCompletely_of_finrank_eq_one L hL 2 Q hQ h2
  have hp0 : Ideal.span {((2 : ℕ) : ℤ)} ≠ ⊥ := by simp
  have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q
  have hdeg : IsDegreeOneUnramified Q := ⟨hQ, hQne, hsplit.1, hsplit.2⟩
  have hnorm : Ideal.absNorm Q = 2 := by
    rw [DSC.absNorm_eq_absNorm_under hdeg, ← hQo.over]
    simp
  refine (hasSmallFrobPrime_one_iff_degreeOne K L 2).mpr ⟨Q, hdeg, ?_⟩
  rw [hnorm]; norm_num

/-- So the main theorem also holds, trivially, when [L : ℚ] = 1 (bound ≥ 7.5² = 56.25). -/
theorem bach_sorenson_of_finrank_eq_one (hL : Module.finrank ℚ L = 1) (σ : L ≃ₐ[K] L) :
    HasSmallFrobPrime K L σ
      ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2) := by
  refine hasSmallFrobPrime_mono K L σ ?_ (hasSmallFrobPrime_two_of_finrank_eq_one K L hL σ)
  have h1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    exact_mod_cast this
  have h0 : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := Real.log_nonneg h1
  rw [hL]
  push_cast
  nlinarith

end DegreeOne

/-! ### S5: non-vacuity of the hypotheses and of the bound -/

example : IsTotallyReal ℚ := inferInstance
/-- for L = ℚ the bound is 7.5² = 56.25 (so hdeg is not needed for truth). -/
example : (4 * Real.log |(NumberField.discr ℚ : ℝ)| + 2.5 * (Module.finrank ℚ ℚ : ℝ) + 5) ^ 2
    = 56.25 := by
  rw [Rat.numberField_discr]; simp; norm_num

end Chebotarev.S2.Sanity

#print axioms Chebotarev.S2.Sanity.hasSmallFrobPrime_mono
#print axioms Chebotarev.S2.Sanity.hasSmallFrobPrime_one_iff_degreeOne
#print axioms Chebotarev.S2.Sanity.hasSmallFrobPrime_iff_frobeniusClass
#print axioms Chebotarev.S2.Sanity.bach_sorenson_of_finrank_eq_one