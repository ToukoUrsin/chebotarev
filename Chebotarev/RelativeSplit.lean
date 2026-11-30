/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.Descent

/-!
# Relative version: a prime of K splitting completely in a Galois extension L/K

If P is a prime of 𝓞 L that is unramified of degree one over ℤ and L/K is Galois, then
𝔭 = P ∩ 𝓞 K splits completely in L, i.e. 𝔭 has trivial Frobenius class in Gal(L/K)
(the identity-class case of the Chebotarev density theorem for L/K).
-/

open Chebotarev NumberField

namespace Chebotarev.RS

/-- the prime 𝔭 of K splits completely in L -/
def SplitsCompletelyRel {K : Type*} [Field K] [NumberField K] (𝔭 : Ideal (𝓞 K)) (L : Type*)
    [Field L] [NumberField L] [Algebra K L] : Prop :=
  ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔭 →
    Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1

section Basic

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A prime of 𝓞 L that is unramified of degree one over ℤ is unramified of degree one over
𝓞 K (multiplicativity of e and f in the tower ℤ ⊆ 𝓞 K ⊆ 𝓞 L). -/
theorem relative_eq_one {P : Ideal (𝓞 L)} (hP : IsDegreeOneUnramified P) :
    P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1 := by
  obtain ⟨hprime, hne, he, hf⟩ := hP
  constructor
  · have h := Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 K)) P
    rw [he] at h
    exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)
  · have h := Ideal.inertiaDeg_tower (R := ℤ) (P.under (𝓞 K)) P
    rw [hf] at h
    exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)

/-- **Main theorem of this file.** Let L/K be a Galois extension of number fields and P a
prime of 𝓞 L which is unramified of degree one over ℤ. Then 𝔭 = P ∩ 𝓞 K is a nonzero prime
of 𝓞 K which splits completely in L, and N𝔭 = N P. -/
theorem splitsCompletelyRel_under [IsGalois K L]
    {P : Ideal (𝓞 L)} (hP : IsDegreeOneUnramified P) :
    (P.under (𝓞 K)).IsPrime ∧ P.under (𝓞 K) ≠ ⊥ ∧ SplitsCompletelyRel (P.under (𝓞 K)) L ∧
      Ideal.absNorm (P.under (𝓞 K)) = Ideal.absNorm P := by
  have hrel := relative_eq_one K L hP
  have hnorm := DSC.absNorm_under_eq K L hP
  obtain ⟨hprime, hne, he, hf⟩ := hP
  have hq : (P.under (𝓞 K)).IsPrime := hprime.under _
  refine ⟨hq, Ideal.under_ne_bot (𝓞 K) hne, ?_, hnorm⟩
  intro Q hQ hQo
  refine ⟨?_, ?_⟩
  · rw [← hrel.1]
    exact Ideal.ramificationIdx_eq_of_isGaloisGroup (P.under (𝓞 K)) Q P Gal(L/K)
  · rw [← hrel.2]
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup (P.under (𝓞 K)) Q P Gal(L/K)

/-- Unfolding SplitsCompletelyRel in terms of Ideal.primesOver. -/
theorem splitsCompletelyRel_iff_forall_primesOver (𝔭 : Ideal (𝓞 K)) :
    SplitsCompletelyRel 𝔭 L ↔ ∀ Q ∈ 𝔭.primesOver (𝓞 L),
      Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1 :=
  ⟨fun h Q hQ => h Q hQ.1 hQ.2, fun h Q hQ hQo => h Q ⟨hQ, hQo⟩⟩

/-- [𝓞 L : 𝓞 K] = [L : K]. -/
theorem finrank_ringOfIntegers :
    Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L :=
  (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

/-- Sanity check (i) for SplitsCompletelyRel: a prime 𝔭 of 𝓞 K splits completely in L
iff there are exactly [L : K] primes of 𝓞 L above 𝔭. (No Galois hypothesis.) -/
theorem splitsCompletelyRel_iff_ncard (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] :
    SplitsCompletelyRel 𝔭 L ↔ (𝔭.primesOver (𝓞 L)).ncard = Module.finrank K L := by
  have hfin : (𝔭.primesOver (𝓞 L)).Finite := Algebra.QuasiFinite.finite_primesOver _
  have : Fintype (𝔭.primesOver (𝓞 L)) := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔭 (𝓞 L)
  rw [finrank_ringOfIntegers K L] at hsum
  have hpos : ∀ Q : 𝔭.primesOver (𝓞 L),
      1 ≤ Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) := fun Q =>
    have := Q.2.1
    Nat.mul_pos (Q.1.ramificationIdx_pos (𝓞 K)) (Q.1.inertiaDeg_pos (𝓞 K))
  rw [splitsCompletelyRel_iff_forall_primesOver, ← hsum, ← Set.fintypeCard_eq_ncard,
    ← Finset.card_univ]
  constructor
  · intro h
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun Q _ => ?_
    obtain ⟨h1, h2⟩ := h Q.1 Q.2
    rw [h1, h2]
  · intro h Q hQ
    by_contra hcon
    have hlt : 1 < (⟨Q, hQ⟩ : 𝔭.primesOver (𝓞 L)).1.ramificationIdx (𝓞 K) *
        (⟨Q, hQ⟩ : 𝔭.primesOver (𝓞 L)).1.inertiaDeg (𝓞 K) := by
      have := hQ.1
      have h1 := Q.ramificationIdx_pos (𝓞 K)
      have h2 := Q.inertiaDeg_pos (𝓞 K)
      rcases Nat.lt_or_ge 1 (Q.ramificationIdx (𝓞 K)) with h3 | h3
      · exact lt_of_lt_of_le h3 (Nat.le_mul_of_pos_right _ h2)
      rcases Nat.lt_or_ge 1 (Q.inertiaDeg (𝓞 K)) with h4 | h4
      · exact lt_of_lt_of_le h4 (Nat.le_mul_of_pos_left _ h1)
      exact absurd ⟨le_antisymm h3 h1, le_antisymm h4 h2⟩ hcon
    have := Finset.sum_lt_sum (s := Finset.univ) (fun Q _ => hpos Q)
      ⟨⟨Q, hQ⟩, Finset.mem_univ _, hlt⟩
    rw [← Finset.card_eq_sum_ones, h] at this
    exact lt_irrefl _ this

/-- Sanity check (ii), transitivity in the tower ℚ ⊆ K ⊆ L: the rational number p splits
completely in L (in the sense of Chebotarev.SplitsCompletely) iff it splits completely in K
and every prime of 𝓞 K containing p splits completely in L. -/
theorem splitsCompletely_iff_splitsCompletelyRel (p : ℕ) :
    SplitsCompletely p L ↔ SplitsCompletely p K ∧
      ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → (p : 𝓞 K) ∈ 𝔭 → SplitsCompletelyRel 𝔭 L := by
  have hmem : ∀ Q : Ideal (𝓞 L), (p : 𝓞 L) ∈ Q ↔ (p : 𝓞 K) ∈ Q.under (𝓞 K) := by
    intro Q
    simp [Ideal.under_def]
  have htow : ∀ Q : Ideal (𝓞 L),
      Q.ramificationIdx ℤ = (Q.under (𝓞 K)).ramificationIdx ℤ * Q.ramificationIdx (𝓞 K) ∧
      Q.inertiaDeg ℤ = (Q.under (𝓞 K)).inertiaDeg ℤ * Q.inertiaDeg (𝓞 K) := fun Q =>
    ⟨Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q,
      Ideal.inertiaDeg_tower (R := ℤ) (Q.under (𝓞 K)) Q⟩
  constructor
  · intro h
    refine ⟨fun 𝔭 h𝔭 hp => ?_, fun 𝔭 h𝔭 hp Q hQ hQo => ?_⟩
    · obtain ⟨⟨Q, hQ, hQo⟩⟩ := 𝔭.nonempty_primesOver (S := 𝓞 L)
      have hu : Q.under (𝓞 K) = 𝔭 := hQo.over.symm
      obtain ⟨h1, h2⟩ := h Q hQ ((hmem Q).mpr (hu ▸ hp))
      obtain ⟨t1, t2⟩ := htow Q
      rw [h1, hu] at t1
      rw [h2, hu] at t2
      exact ⟨Nat.dvd_one.mp (Dvd.intro _ t1.symm), Nat.dvd_one.mp (Dvd.intro _ t2.symm)⟩
    · have hu : Q.under (𝓞 K) = 𝔭 := hQo.over.symm
      obtain ⟨h1, h2⟩ := h Q hQ ((hmem Q).mpr (hu ▸ hp))
      obtain ⟨t1, t2⟩ := htow Q
      rw [h1] at t1
      rw [h2] at t2
      exact ⟨Nat.dvd_one.mp (Dvd.intro_left _ t1.symm), Nat.dvd_one.mp (Dvd.intro_left _ t2.symm)⟩
  · rintro ⟨hK, hrel⟩ Q hQ hp
    have hq : (Q.under (𝓞 K)).IsPrime := hQ.under _
    obtain ⟨h1, h2⟩ := hK _ hq ((hmem Q).mp hp)
    obtain ⟨r1, r2⟩ := hrel _ hq ((hmem Q).mp hp) Q hQ ⟨rfl⟩
    obtain ⟨t1, t2⟩ := htow Q
    rw [t1, t2, h1, h2, r1, r2]
    exact ⟨rfl, rfl⟩

/-- Every prime of 𝓞 K is unramified of degree one over ℤ when [K : ℚ] = 1; in particular
every natural number "splits completely" in such a K (e.g. K = ℚ). -/
theorem splitsCompletely_of_finrank_eq_one (hK : Module.finrank ℚ K = 1) (p : ℕ) :
    SplitsCompletely p K := by
  intro Q hQ _
  have hq : (Q.under ℤ).IsPrime := hQ.under _
  have hfin : ((Q.under ℤ).primesOver (𝓞 K)).Finite := Algebra.QuasiFinite.finite_primesOver _
  have : Fintype ((Q.under ℤ).primesOver (𝓞 K)) := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Q.under ℤ) (𝓞 K)
  rw [RingOfIntegers.rank, hK] at hsum
  have hle := Finset.single_le_sum (f := fun q : (Q.under ℤ).primesOver (𝓞 K) =>
    q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨Q, hQ, ⟨rfl⟩⟩ : (Q.under ℤ).primesOver (𝓞 K)))
  rw [hsum] at hle
  have h1 := Q.ramificationIdx_pos ℤ
  have h2 := Q.inertiaDeg_pos ℤ
  have h3 : Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 1 := le_antisymm hle (Nat.mul_pos h1 h2)
  exact ⟨Nat.dvd_one.mp (Dvd.intro _ h3), Nat.dvd_one.mp (Dvd.intro_left _ h3)⟩

/-- Sanity check (ii), base field ℚ: Chebotarev.SplitsCompletely p L is the same as: every
prime of 𝓞 ℚ containing p splits completely in L in the relative sense. -/
theorem splitsCompletely_iff_splitsCompletelyRel_rat (p : ℕ) :
    SplitsCompletely p L ↔
      ∀ 𝔭 : Ideal (𝓞 ℚ), 𝔭.IsPrime → (p : 𝓞 ℚ) ∈ 𝔭 → SplitsCompletelyRel 𝔭 L := by
  rw [splitsCompletely_iff_splitsCompletelyRel ℚ L p]
  exact and_iff_right (splitsCompletely_of_finrank_eq_one ℚ (Module.finrank_self ℚ) p)

end Basic

section Frobenius

open scoped Pointwise

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- In a Galois extension it suffices to test one prime above 𝔭. -/
theorem splitsCompletelyRel_of_exists {𝔭 : Ideal (𝓞 K)}
    (h : ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver 𝔭 ∧
      P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1) :
    SplitsCompletelyRel 𝔭 L := by
  obtain ⟨P, hP, hPo, he, hf⟩ := h
  intro Q hQ hQo
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact Ideal.ramificationIdx_eq_of_isGaloisGroup 𝔭 Q P Gal(L/K)
  · rw [← hf]
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup 𝔭 Q P Gal(L/K)

/-- For a nonzero prime Q of 𝓞 L, the order of the inertia subgroup of Gal(L/K) at Q is the
ramification index of Q over 𝓞 K. -/
theorem card_inertia_eq_ramificationIdx {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Nat.card (Q.inertia Gal(L/K)) = Q.ramificationIdx (𝓞 K) := by
  have : NeZero (Q.under (𝓞 K)) := ⟨Ideal.under_ne_bot (𝓞 K) hQ⟩
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(L/K)]

/-- For a nonzero prime Q of 𝓞 L: the identity of Gal(L/K) is an arithmetic Frobenius at Q
iff the residue degree of Q over 𝓞 K is one. -/
theorem isArithFrobAt_one_iff {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥) :
    IsArithFrobAt (𝓞 K) (1 : Gal(L/K)) Q ↔ Q.inertiaDeg (𝓞 K) = 1 := by
  classical
  have : NeZero Q := ⟨hQ⟩
  have : NeZero (Q.under (𝓞 K)) := ⟨Ideal.under_ne_bot (𝓞 K) hQ⟩
  have : Q.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot Q hQ
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) = Nat.card (𝓞 L ⧸ Q) := by
    have := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)) Q
    rwa [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply] at this
  have hq1 : 1 < Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := Finite.one_lt_card
  have key : IsArithFrobAt (𝓞 K) (1 : Gal(L/K)) Q ↔
      ∀ x : 𝓞 L ⧸ Q, x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = x := by
    constructor
    · intro H x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      have := H x
      rw [← map_pow, eq_comm, Ideal.Quotient.eq]
      simpa using this
    · intro H x
      have := H (Ideal.Quotient.mk Q x)
      rw [← map_pow, eq_comm, Ideal.Quotient.eq] at this
      simpa using this
  rw [key]
  generalize Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = q at hcard hq1
  constructor
  · intro H
    have hle : Nat.card (𝓞 L ⧸ Q) ≤ q := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      calc (Finset.univ : Finset (𝓞 L ⧸ Q)).card
          ≤ (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 L ⧸ Q)).roots.toFinset.card := by
            apply Finset.card_le_card
            intro x _
            rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq1)]
            simp [H x]
        _ ≤ (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 L ⧸ Q)).roots.card :=
            Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 L ⧸ Q)).natDegree :=
            Polynomial.card_roots' _
        _ = q := Polynomial.natDegree_X_pow_sub_X hq1
    rw [← hcard] at hle
    have hf : Q.inertiaDeg (𝓞 K) ≤ 1 := by
      by_contra hcon
      have h2 : q ^ 1 < q ^ Q.inertiaDeg (𝓞 K) := Nat.pow_lt_pow_right hq1 (not_le.mp hcon)
      rw [pow_one] at h2
      exact absurd hle (not_le.mpr h2)
    exact le_antisymm hf (Q.inertiaDeg_pos (𝓞 K))
  · intro hf x
    rw [hf, pow_one] at hcard
    rw [hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x

/-- For a nonzero prime Q of 𝓞 L with e(Q | 𝓞 K) = f(Q | 𝓞 K) = 1, an element of Gal(L/K) is
an arithmetic Frobenius at Q iff it is the identity. -/
theorem isArithFrobAt_iff_eq_one_of_eq_one {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    (he : Q.ramificationIdx (𝓞 K) = 1) (hf : Q.inertiaDeg (𝓞 K) = 1) (σ : Gal(L/K)) :
    IsArithFrobAt (𝓞 K) σ Q ↔ σ = 1 := by
  have H1 : IsArithFrobAt (𝓞 K) (1 : Gal(L/K)) Q := (isArithFrobAt_one_iff K L hQ).mpr hf
  constructor
  · intro H
    have hmem := H.mul_inv_mem_inertia H1
    have hbot : Q.inertia Gal(L/K) = ⊥ :=
      Subgroup.card_eq_one.mp ((card_inertia_eq_ramificationIdx K L hQ).trans he)
    rw [hbot, Subgroup.mem_bot] at hmem
    simpa using hmem
  · rintro rfl
    exact H1

/-- Conversely: if the identity is the only arithmetic Frobenius at the nonzero prime Q, then
e(Q | 𝓞 K) = f(Q | 𝓞 K) = 1. -/
theorem eq_one_of_isArithFrobAt_iff_eq_one {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    (h : ∀ σ : Gal(L/K), IsArithFrobAt (𝓞 K) σ Q ↔ σ = 1) :
    Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1 := by
  have H1 : IsArithFrobAt (𝓞 K) (1 : Gal(L/K)) Q := (h 1).mpr rfl
  refine ⟨?_, (isArithFrobAt_one_iff K L hQ).mp H1⟩
  rw [← card_inertia_eq_ramificationIdx K L hQ, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  intro τ hτ
  refine (h τ).mp fun x => ?_
  have h1 := Ideal.mem_inertia.mp hτ x
  have h2 := H1 x
  have h3 := Q.add_mem h1 h2
  simpa using h3

variable {K L}

/-- **Sanity check (iii), trivial Frobenius.** Let L/K be Galois, 𝔭 a nonzero prime of 𝓞 K which
splits completely in L and Q a prime of 𝓞 L above 𝔭. Then σ ∈ Gal(L/K) is an arithmetic
Frobenius at Q (Mathlib's IsArithFrobAt, for the action of Gal(L/K) on 𝓞 L) iff σ = 1. -/
theorem isArithFrobAt_iff_eq_one {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊥) (h : SplitsCompletelyRel 𝔭 L)
    {Q : Ideal (𝓞 L)} [hQ : Q.IsPrime] [hQo : Q.LiesOver 𝔭] (σ : Gal(L/K)) :
    IsArithFrobAt (𝓞 K) σ Q ↔ σ = 1 :=
  isArithFrobAt_iff_eq_one_of_eq_one K L (Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭 Q)
    (h Q hQ hQo).1 (h Q hQ hQo).2 σ

/-- Under the same hypotheses, the identity is an arithmetic Frobenius at Q. -/
theorem isArithFrobAt_one {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊥) (h : SplitsCompletelyRel 𝔭 L)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭] :
    IsArithFrobAt (𝓞 K) (1 : Gal(L/K)) Q :=
  (isArithFrobAt_iff_eq_one h𝔭 h 1).mpr rfl

/-- Under the same hypotheses, Mathlib's chosen Frobenius element arithFrobAt at Q is the
identity. -/
theorem arithFrobAt_eq_one {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊥) (h : SplitsCompletelyRel 𝔭 L)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭] [Finite (𝓞 L ⧸ Q)] :
    arithFrobAt (𝓞 K) Gal(L/K) Q = 1 :=
  (isArithFrobAt_iff_eq_one h𝔭 h _).mp (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q)

/-- **The Frobenius class of a completely split prime is trivial**: for L/K Galois and 𝔭 a
nonzero prime of 𝓞 K splitting completely in L, the set of all arithmetic Frobenius elements
at primes of 𝓞 L above 𝔭 (the Frobenius conjugacy class of 𝔭 in Gal(L/K)) is {1}. -/
theorem frobeniusClass_eq_one {𝔭 : Ideal (𝓞 K)} [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (h : SplitsCompletelyRel 𝔭 L) :
    {σ : Gal(L/K) | ∃ Q ∈ 𝔭.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q} = {1} := by
  refine Set.ext fun σ => ⟨?_, ?_⟩
  · rintro ⟨Q, ⟨hQ, hQo⟩, hσ⟩
    exact (isArithFrobAt_iff_eq_one h𝔭 h σ).mp hσ
  · intro hσ
    obtain rfl : σ = 1 := hσ
    obtain ⟨⟨Q, hQ, hQo⟩⟩ := 𝔭.nonempty_primesOver (S := 𝓞 L)
    exact ⟨Q, ⟨hQ, hQo⟩, isArithFrobAt_one h𝔭 h Q⟩

/-- **Characterisation of complete splitting by Frobenius elements**: for L/K Galois and 𝔭 a
nonzero prime of 𝓞 K, 𝔭 splits completely in L iff at every prime Q of 𝓞 L above 𝔭 the
arithmetic Frobenius elements in Gal(L/K) are exactly the identity. -/
theorem splitsCompletelyRel_iff_isArithFrobAt {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊥) :
    SplitsCompletelyRel 𝔭 L ↔ ∀ Q ∈ 𝔭.primesOver (𝓞 L), ∀ σ : Gal(L/K),
      IsArithFrobAt (𝓞 K) σ Q ↔ σ = 1 := by
  constructor
  · rintro h Q ⟨hQ, hQo⟩ σ
    exact isArithFrobAt_iff_eq_one h𝔭 h σ
  · intro h Q hQ hQo
    exact eq_one_of_isArithFrobAt_iff_eq_one K L (Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭 Q)
      (h Q ⟨hQ, hQo⟩)

variable (K L)

/-- **Main theorem, Frobenius form.** Let L/K be a Galois extension of number fields and P a
prime of 𝓞 L which is unramified of degree one over ℤ. Then 𝔭 = P ∩ 𝓞 K is a nonzero prime of
𝓞 K with N𝔭 = N P whose Frobenius class in Gal(L/K) is trivial. -/
theorem frobeniusClass_under {P : Ideal (𝓞 L)} (hP : IsDegreeOneUnramified P) :
    (P.under (𝓞 K)).IsPrime ∧ P.under (𝓞 K) ≠ ⊥ ∧
      {σ : Gal(L/K) | ∃ Q ∈ (P.under (𝓞 K)).primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q} = {1} ∧
      Ideal.absNorm (P.under (𝓞 K)) = Ideal.absNorm P := by
  obtain ⟨h1, h2, h3, h4⟩ := splitsCompletelyRel_under K L hP
  exact ⟨h1, h2, frobeniusClass_eq_one h2 h3, h4⟩

end Frobenius

end Chebotarev.RS

#print axioms Chebotarev.RS.splitsCompletelyRel_iff_ncard
#print axioms Chebotarev.RS.splitsCompletely_iff_splitsCompletelyRel
#print axioms Chebotarev.RS.splitsCompletely_iff_splitsCompletelyRel_rat
#print axioms Chebotarev.RS.isArithFrobAt_iff_eq_one
#print axioms Chebotarev.RS.arithFrobAt_eq_one
#print axioms Chebotarev.RS.frobeniusClass_eq_one
#print axioms Chebotarev.RS.splitsCompletelyRel_iff_isArithFrobAt
#print axioms Chebotarev.RS.frobeniusClass_under
#print axioms Chebotarev.RS.splitsCompletelyRel_under
