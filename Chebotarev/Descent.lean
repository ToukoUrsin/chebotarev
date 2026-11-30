/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# Descent of degree-one unramified primes; Galois implies splits completely; sanity lemmas
-/

open Chebotarev NumberField

namespace Chebotarev.DSC

/-- A degree-one unramified prime of the ring of integers of K restricts to a degree-one
unramified prime of the ring of integers of any subfield L. -/
theorem isDegreeOneUnramified_under (L K : Type*) [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] {P : Ideal (𝓞 K)} (hP : IsDegreeOneUnramified P) :
    IsDegreeOneUnramified (P.under (𝓞 L)) := by
  obtain ⟨hprime, hne, he, hf⟩ := hP
  have hq : (P.under (𝓞 L)).IsPrime := hprime.under _
  refine ⟨hq, Ideal.under_ne_bot (𝓞 L) hne, ?_, ?_⟩
  · have h := Ideal.ramificationIdx_below_dvd (R := ℤ) (P.under (𝓞 L)) P
    rw [he] at h
    exact Nat.dvd_one.mp h
  · have h := Ideal.inertiaDeg_below_dvd (R := ℤ) (P.under (𝓞 L)) P
    rw [hf] at h
    exact Nat.dvd_one.mp h

/-- The norm of a degree-one unramified prime is the (generator of the) rational prime below it. -/
theorem absNorm_eq_absNorm_under {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP : IsDegreeOneUnramified P) : Ideal.absNorm P = Ideal.absNorm (P.under ℤ) := by
  obtain ⟨hprime, hne, he, hf⟩ := hP
  have h := Ideal.pow_inertiaDeg (Ideal.absNorm (P.under ℤ)) P
  rw [hf, pow_one] at h
  exact h.symm

/-- The norm of a degree-one unramified prime P is a rational prime, and it lies in P. -/
theorem absNorm_prime_of_isDegreeOneUnramified {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : IsDegreeOneUnramified P) :
    (Ideal.absNorm P).Prime ∧ ((Ideal.absNorm P : ℕ) : 𝓞 K) ∈ P := by
  refine ⟨?_, Ideal.absNorm_mem P⟩
  rw [absNorm_eq_absNorm_under hP]
  obtain ⟨hprime, hne, he, hf⟩ := hP
  have : NeZero P := ⟨hne⟩
  exact Nat.absNorm_under_prime P

/-- A prime ideal of the ring of integers containing the rational prime p lies over (p). -/
theorem liesOver_span_of_mem {L : Type*} [Field L] [NumberField L] {p : ℕ} (hp : p.Prime)
    {Q : Ideal (𝓞 L)} (hQ : Q.IsPrime) (hpQ : (p : 𝓞 L) ∈ Q) :
    Q.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact (Ideal.liesOver_span_iff hQ.ne_top hp').mpr (by simpa using hpQ)

/-- An ideal lying over (p) contains p. -/
theorem mem_of_liesOver_span {L : Type*} [Field L] [NumberField L] {p : ℕ}
    {Q : Ideal (𝓞 L)} (hQ : Q.LiesOver (Ideal.span {(p : ℤ)})) : (p : 𝓞 L) ∈ Q := by
  have h : (p : ℤ) ∈ Q.under ℤ := by
    rw [← hQ.over]; exact Ideal.mem_span_singleton_self _
  simpa [Ideal.under_def] using h

/-- In a Galois number field, the rational prime below a degree-one unramified prime
splits completely. -/
theorem splitsCompletely_of_isGalois (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} (hP : IsDegreeOneUnramified P) : SplitsCompletely (Ideal.absNorm P) L := by
  obtain ⟨hpp, hmem⟩ := absNorm_prime_of_isDegreeOneUnramified hP
  obtain ⟨hprime, hne, he, hf⟩ := hP
  intro Q hQ hpQ
  have hQo := liesOver_span_of_mem hpp hQ hpQ
  have hPo := liesOver_span_of_mem hpp hprime hmem
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {((Ideal.absNorm P : ℕ) : ℤ)}) Q P
      Gal(L/ℚ)
  · rw [← hf]
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {((Ideal.absNorm P : ℕ) : ℤ)}) Q P
      Gal(L/ℚ)

/-- p splits completely in L iff every prime of the ring of integers over (p) has e = f = 1. -/
theorem splitsCompletely_iff_forall_primesOver (L : Type*) [Field L] [NumberField L] {p : ℕ}
    (hp : p.Prime) :
    SplitsCompletely p L ↔ ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L),
      Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := by
  constructor
  · rintro h Q ⟨hQ, hQo⟩
    exact h Q hQ (mem_of_liesOver_span hQo)
  · intro h Q hQ hpQ
    exact h Q ⟨hQ, liesOver_span_of_mem hp hQ hpQ⟩

/-- Sanity check for SplitsCompletely: p splits completely in L iff there are exactly
[L : ℚ] primes of the ring of integers of L above p. -/
theorem splitsCompletely_iff_ncard (L : Type*) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    SplitsCompletely p L ↔
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = Module.finrank ℚ L := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpI : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have hfin : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  have : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 L)
  rw [RingOfIntegers.rank] at hsum
  have hpos : ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L),
      1 ≤ Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := fun Q =>
    Nat.mul_pos (Q.1.ramificationIdx_pos ℤ) (Q.1.inertiaDeg_pos ℤ)
  rw [splitsCompletely_iff_forall_primesOver L hp, ← hsum, ← Set.fintypeCard_eq_ncard,
    ← Finset.card_univ]
  constructor
  · intro h
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun Q _ => ?_
    obtain ⟨h1, h2⟩ := h Q.1 Q.2
    rw [h1, h2]
  · intro h Q hQ
    by_contra hcon
    have hlt : 1 < (⟨Q, hQ⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).1.ramificationIdx ℤ *
        (⟨Q, hQ⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).1.inertiaDeg ℤ := by
      have := hQ.1
      have h1 := Q.ramificationIdx_pos ℤ
      have h2 := Q.inertiaDeg_pos ℤ
      rcases Nat.lt_or_ge 1 (Q.ramificationIdx ℤ) with h3 | h3
      · exact lt_of_lt_of_le h3 (Nat.le_mul_of_pos_right _ h2)
      rcases Nat.lt_or_ge 1 (Q.inertiaDeg ℤ) with h4 | h4
      · exact lt_of_lt_of_le h4 (Nat.le_mul_of_pos_left _ h1)
      exact absurd ⟨le_antisymm h3 h1, le_antisymm h4 h2⟩ hcon
    have := Finset.sum_lt_sum (s := Finset.univ) (fun Q _ => hpos Q) ⟨⟨Q, hQ⟩, Finset.mem_univ _, hlt⟩
    rw [← Finset.card_eq_sum_ones, h] at this
    exact lt_irrefl _ this

/-- The norm of the restriction of a degree-one unramified prime equals its norm. -/
theorem absNorm_under_eq (L K : Type*) [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] {P : Ideal (𝓞 K)} (hP : IsDegreeOneUnramified P) :
    Ideal.absNorm (P.under (𝓞 L)) = Ideal.absNorm P := by
  rw [absNorm_eq_absNorm_under hP, absNorm_eq_absNorm_under (isDegreeOneUnramified_under L K hP),
    Ideal.under_under]

/-- Combined form used for the totally real case: if L is Galois over ℚ and K is any number field
containing L, then the norm of a degree-one unramified prime of K is a rational prime that
splits completely in L. -/
theorem splitsCompletely_of_isGalois_of_under (L K : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] [Field K] [NumberField K] [Algebra L K] {P : Ideal (𝓞 K)}
    (hP : IsDegreeOneUnramified P) :
    (Ideal.absNorm P).Prime ∧ SplitsCompletely (Ideal.absNorm P) L := by
  refine ⟨(absNorm_prime_of_isDegreeOneUnramified hP).1, ?_⟩
  rw [← absNorm_under_eq L K hP]
  exact splitsCompletely_of_isGalois L (isDegreeOneUnramified_under L K hP)

end Chebotarev.DSC

#print axioms Chebotarev.DSC.isDegreeOneUnramified_under
#print axioms Chebotarev.DSC.absNorm_prime_of_isDegreeOneUnramified
#print axioms Chebotarev.DSC.splitsCompletely_of_isGalois
#print axioms Chebotarev.DSC.splitsCompletely_iff_ncard
#print axioms Chebotarev.DSC.splitsCompletely_of_isGalois_of_under
