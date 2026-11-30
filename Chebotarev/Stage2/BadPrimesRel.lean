/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.Stage2.Defs
import Chebotarev.BadPrimesB

/-!
# Bad-prime bound for a Galois extension L/E, summed over prime powers of E (Stage 2)

Main results: Chebotarev.S2.BPR.finite_ppNorm_le and Chebotarev.S2.BPR.bad_prime_powers_bound_rel.

W = [L:E]. The primes 𝔮 of E are split into
(A) RamAbove: some (hence, L/E being Galois, every) prime Q of L above 𝔮 is ramified over ℤ.
    Each contributes at most log x, and 2 ^ (W * #A) ≤ d_L ^ 2 (through the different of 𝓞 L/ℤ:
    Q ^ (e_Q - 1) divides it, and ∏_{Q | 𝔮} N(Q)^(2 (e_Q - 1)) ≥ 2 ^ (∑ e(Q/𝔮) f(Q/𝔮)) = 2 ^ W).
(B) the others, which are unramified over ℤ, and are bounded as in BadPrimesB for the field E.
-/

open Chebotarev NumberField IsDedekindDomain

namespace Chebotarev.S2.BPR

/-- Only finitely many prime powers have norm at most x (restated from BPB). -/
theorem finite_ppNorm_le (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    {i : PP K | ppNorm i ≤ x}.Finite :=
  BPB.finite_ppNorm_le K x

section different

variable (L : Type) [Field L] [NumberField L]

/-- Q ^ (e - 1) divides the different, e the ramification index of Q over ℤ. -/
lemma pow_dvd_different (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Q ^ (Q.ramificationIdx ℤ - 1) ∣ differentIdeal ℤ (𝓞 L) := by
  have hp0 : Q.under ℤ ≠ ⊥ := Ideal.under_ne_bot ℤ hQ
  have hpp : (Q.under ℤ).IsPrime := inferInstance
  have : (Q.under ℤ).IsMaximal := hpp.isMaximal hp0
  have hmap : (Q.under ℤ).map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  apply pow_sub_one_dvd_differentIdeal (A := ℤ) Q _ hp0
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Q.under ℤ) Q hmap]
  exact pow_multiplicity_dvd _ _

lemma prod_norm_le (T : Finset (Ideal (𝓞 L))) (hT : ∀ Q ∈ T, Q.IsPrime ∧ Q ≠ ⊥) :
    ∏ Q ∈ T, Ideal.absNorm Q ^ (Q.ramificationIdx ℤ - 1) ≤ (discr L).natAbs := by
  have h1 : ∏ Q ∈ T, Q ^ (Q.ramificationIdx ℤ - 1) ∣ differentIdeal ℤ (𝓞 L) := by
    apply Finset.prod_dvd_of_coprime
    · intro Q hQ Q' hQ' hne
      have := (hT Q hQ).1.isMaximal (hT Q hQ).2
      have := (hT Q' hQ').1.isMaximal (hT Q' hQ').2
      exact IsCoprime.pow (Ideal.isCoprime_of_isMaximal hne)
    · intro Q hQ
      have := (hT Q hQ).1
      exact pow_dvd_different L Q (hT Q hQ).2
  have h2 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h1)
  rw [absNorm_differentIdeal L, map_prod] at h2
  simp only [map_pow] at h2
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero L))) h2

end different

variable (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]

/-- Some prime of L above v is ramified over ℤ. -/
def RamAbove (v : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧ Q.ramificationIdx ℤ ≠ 1

/-- the primes of L above v, as a Finset -/
noncomputable def primesAbove (v : HeightOneSpectrum (𝓞 E)) : Finset (Ideal (𝓞 L)) :=
  (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).toFinset

variable {E L} in
lemma mem_primesAbove {v : HeightOneSpectrum (𝓞 E)} {Q : Ideal (𝓞 L)} :
    Q ∈ primesAbove E L v ↔ Q.IsPrime ∧ Q.LiesOver v.asIdeal := by
  rw [primesAbove, Set.Finite.mem_toFinset]; rfl

omit [NumberField L] in
lemma tower_e (v : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) [Q.LiesOver v.asIdeal] :
    Q.ramificationIdx ℤ = v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 E) :=
  Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal Q

lemma sum_primesAbove (v : HeightOneSpectrum (𝓞 E)) :
    ∑ Q ∈ primesAbove E L v, Q.ramificationIdx (𝓞 E) * Q.inertiaDeg (𝓞 E)
      = Module.finrank E L := by
  have hfin : (v.asIdeal.primesOver (𝓞 L)).Finite := Algebra.QuasiFinite.finite_primesOver _
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) := hfin.fintype
  have := v.isPrime
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 L) L] at hsum
  rw [← hsum]
  exact Finset.sum_subtype (primesAbove E L v) (fun Q => mem_primesAbove)
    (fun Q : Ideal (𝓞 L) => Q.ramificationIdx (𝓞 E) * Q.inertiaDeg (𝓞 E))

lemma two_pow_f_le (v : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] : 2 ^ Q.inertiaDeg (𝓞 E) ≤ Ideal.absNorm Q := by
  rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal Q]
  exact Nat.pow_le_pow_left (NumberField.HeightOneSpectrum.one_lt_absNorm v) _

omit [NumberField L] in
lemma e_eq_one_of_not_ramAbove {v : HeightOneSpectrum (𝓞 E)} (hv : ¬ RamAbove E L v) :
    v.asIdeal.ramificationIdx ℤ = 1 := by
  have := v.isPrime
  obtain ⟨⟨Q, hQ, hQo⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  have h1 : Q.ramificationIdx ℤ = 1 := by
    by_contra h; exact hv ⟨Q, hQ, hQo, h⟩
  have h2 := tower_e E L v Q
  rw [h1] at h2
  exact Nat.dvd_one.mp (Dvd.intro _ h2.symm)

section galois

variable [IsGalois E L]

lemma two_le_e {v : HeightOneSpectrum (𝓞 E)} (hv : RamAbove E L v) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver v.asIdeal] : 2 ≤ Q.ramificationIdx ℤ := by
  obtain ⟨Q0, hQ0, hQ0o, hne⟩ := hv
  have h1 := tower_e E L v Q
  have h2 := tower_e E L v Q0
  have h3 : Q.ramificationIdx (𝓞 E) = Q0.ramificationIdx (𝓞 E) :=
    Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal Q Q0 Gal(L/E)
  have h4 := Q.ramificationIdx_pos ℤ
  rw [h3, ← h2] at h1
  omega

lemma two_pow_W_le {v : HeightOneSpectrum (𝓞 E)} (hv : RamAbove E L v) :
    2 ^ Module.finrank E L
      ≤ ∏ Q ∈ primesAbove E L v, Ideal.absNorm Q ^ (2 * (Q.ramificationIdx ℤ - 1)) := by
  rw [← sum_primesAbove E L v, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun Q hQ => ?_
  obtain ⟨hp, ho⟩ := mem_primesAbove.mp hQ
  have h1 := two_pow_f_le E L v Q
  have h2 := two_le_e E L hv Q
  have h3 := tower_e E L v Q
  have := v.isPrime
  have h4 : 0 < v.asIdeal.ramificationIdx ℤ := v.asIdeal.ramificationIdx_pos ℤ
  have h5 : Q.ramificationIdx (𝓞 E) ≤ Q.ramificationIdx ℤ := by
    rw [h3]; exact Nat.le_mul_of_pos_left _ h4
  have hN : 1 ≤ Ideal.absNorm Q := le_trans (Nat.one_le_two_pow) h1
  calc 2 ^ (Q.ramificationIdx (𝓞 E) * Q.inertiaDeg (𝓞 E))
      = (2 ^ Q.inertiaDeg (𝓞 E)) ^ Q.ramificationIdx (𝓞 E) := by rw [← pow_mul, mul_comm]
    _ ≤ Ideal.absNorm Q ^ Q.ramificationIdx (𝓞 E) := Nat.pow_le_pow_left h1 _
    _ ≤ Ideal.absNorm Q ^ (2 * (Q.ramificationIdx ℤ - 1)) :=
        Nat.pow_le_pow_right hN (by omega)

lemma two_pow_card_le (R : Finset (HeightOneSpectrum (𝓞 E)))
    (hR : ∀ v ∈ R, RamAbove E L v) :
    2 ^ (Module.finrank E L * R.card) ≤ (discr L).natAbs ^ 2 := by
  classical
  have hdisj : (R : Set (HeightOneSpectrum (𝓞 E))).PairwiseDisjoint (primesAbove E L) := by
    intro v _ w _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQv hQw
    apply hne
    have h1 := (mem_primesAbove.mp hQv).2
    have h2 := (mem_primesAbove.mp hQw).2
    exact HeightOneSpectrum.ext (h1.over.trans h2.over.symm)
  have hT : ∀ Q ∈ R.biUnion (primesAbove E L), Q.IsPrime ∧ Q ≠ ⊥ := by
    intro Q hQ
    obtain ⟨v, hv, hQv⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨hp, ho⟩ := mem_primesAbove.mp hQv
    exact ⟨hp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have h1 := prod_norm_le L _ hT
  calc 2 ^ (Module.finrank E L * R.card) = ∏ _v ∈ R, 2 ^ Module.finrank E L := by
        rw [Finset.prod_const, ← pow_mul]
    _ ≤ ∏ v ∈ R, ∏ Q ∈ primesAbove E L v,
          Ideal.absNorm Q ^ (2 * (Q.ramificationIdx ℤ - 1)) :=
        Finset.prod_le_prod (fun v hv => two_pow_W_le E L (hR v hv))
    _ = ∏ Q ∈ R.biUnion (primesAbove E L),
          Ideal.absNorm Q ^ (2 * (Q.ramificationIdx ℤ - 1)) := (Finset.prod_biUnion hdisj).symm
    _ = (∏ Q ∈ R.biUnion (primesAbove E L),
          Ideal.absNorm Q ^ (Q.ramificationIdx ℤ - 1)) ^ 2 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl (fun Q _ => by rw [← pow_mul, mul_comm])
    _ ≤ (discr L).natAbs ^ 2 := Nat.pow_le_pow_left h1 2

lemma ram_part {x : ℝ} (hx : 1 ≤ x) (R : Finset (HeightOneSpectrum (𝓞 E)))
    (hR : ∀ v ∈ R, RamAbove E L v) :
    (Module.finrank E L : ℝ) * ∑ _v ∈ R, Real.log x
      ≤ 2 * Real.log x * Real.log |(discr L : ℝ)| / Real.log 2 := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Finset.sum_const, nsmul_eq_mul]
  have h2 := two_pow_card_le E L R hR
  have h2' : (2:ℝ) ^ (Module.finrank E L * R.card) ≤ |(discr L : ℝ)| ^ 2 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
  have h3 := Real.log_le_log (by positivity) h2'
  rw [Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  nlinarith [mul_le_mul_of_nonneg_left h3 hlogx]

end galois

open Classical in
lemma inner_le {x : ℝ} (hx : 1 ≤ x) (v : HeightOneSpectrum (𝓞 E)) (B : ℕ) :
    ∑ k ∈ Finset.range B,
      (if ppNorm (v, k) ≤ x ∧ ¬ (k = 0 ∧ IsCleanPrime L v.asIdeal) then ppLog (v, k) else 0)
      ≤ if RamAbove E L v then Real.log x
        else (v.asIdeal.inertiaDeg ℤ : ℝ) * BPB.g x (BPB.pUnder E v) := by
  have hN : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  by_cases he : RamAbove E L v
  · rw [ite_eq_left he]
    refine le_trans (le_of_eq ?_) (BPB.sum_ram_le (Ideal.absNorm v.asIdeal) hN hx B
      (fun k => ¬ (k = 0 ∧ IsCleanPrime L v.asIdeal)))
    exact Finset.sum_congr rfl (fun k _ => if_congr Iff.rfl rfl rfl)
  · rw [ite_eq_right he]
    have hiff : IsCleanPrime L v.asIdeal ↔ v.asIdeal.inertiaDeg ℤ = 1 :=
      ⟨fun h => h.2.2.1, fun h => ⟨v.isPrime, v.ne_bot, h, fun Q hQ hQo => by
        by_contra hc; exact he ⟨Q, hQ, hQo, hc⟩⟩⟩
    have hNorm : Ideal.absNorm v.asIdeal = BPB.pUnder E v ^ v.asIdeal.inertiaDeg ℤ :=
      BPB.absNorm_eq E v
    refine le_trans (le_of_eq ?_) (BPB.sum_unram_le (BPB.pUnder E v) (v.asIdeal.inertiaDeg ℤ)
      (BPB.pUnder_prime E v).two_le (BPB.inertiaDeg_pos E v) hx B)
    refine Finset.sum_congr rfl (fun k _ =>
      if_congr (and_congr ?_ (not_congr (and_congr Iff.rfl hiff))) ?_ rfl)
    · show (Ideal.absNorm v.asIdeal : ℝ) ^ (k + 1) ≤ x ↔ _
      rw [hNorm]
    · show Real.log (Ideal.absNorm v.asIdeal : ℝ) = _
      rw [hNorm]

open Classical in
/-- Bound for the contribution of the prime powers of E that are not (first power of a clean
prime), weighted by [L:E]. -/
theorem bad_prime_powers_bound_rel (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] {x : ℝ} (hx : 2 ≤ x) :
    (Module.finrank E L : ℝ) *
      ∑' i : PP E, (if ppNorm i ≤ x ∧ ¬ (i.2 = 0 ∧ IsCleanPrime L i.1.asIdeal) then ppLog i else 0)
      ≤ 2 * Real.log x * Real.log |(NumberField.discr L : ℝ)| / Real.log 2
        + 4 * (Module.finrank ℚ L : ℝ) * Real.sqrt x := by
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hfin := Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 E) ⌊x⌋₊
  rw [tsum_eq_sum (s := hfin.toFinset ×ˢ Finset.range ⌊x⌋₊) ?_]
  swap
  · rintro ⟨v, k⟩ hi
    apply ite_eq_right
    rintro ⟨h, -⟩
    apply hi
    have := BPB.ppNorm_le_bounds E v k h
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_range]
    exact this
  rw [Finset.sum_product]
  have hW : (0:ℝ) ≤ Module.finrank E L := Nat.cast_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun v _ => inner_le E L hx1 v ⌊x⌋₊)) hW) ?_
  rw [Finset.sum_ite, mul_add]
  have hdeg : (Module.finrank ℚ L : ℝ) = Module.finrank E L * Module.finrank ℚ E := by
    rw [← Module.finrank_mul_finrank ℚ E L]; push_cast; ring
  refine add_le_add (ram_part E L hx1 _ (fun v hv => (Finset.mem_filter.mp hv).2)) ?_
  have hU := BPB.unram_part E hx1 (hfin.toFinset.filter (fun v => ¬ RamAbove E L v))
    (fun v hv => e_eq_one_of_not_ramAbove E L (Finset.mem_filter.mp hv).2)
  calc (Module.finrank E L : ℝ) * ∑ v ∈ hfin.toFinset.filter (fun v => ¬ RamAbove E L v),
          (v.asIdeal.inertiaDeg ℤ : ℝ) * BPB.g x (BPB.pUnder E v)
      ≤ (Module.finrank E L : ℝ) * (4 * (Module.finrank ℚ E : ℝ) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hU hW
    _ = 4 * (Module.finrank ℚ L : ℝ) * Real.sqrt x := by rw [hdeg]; ring

end Chebotarev.S2.BPR

#check @Chebotarev.S2.BPR.finite_ppNorm_le
#check @Chebotarev.S2.BPR.bad_prime_powers_bound_rel
#print axioms Chebotarev.S2.BPR.finite_ppNorm_le
#print axioms Chebotarev.S2.BPR.bad_prime_powers_bound_rel
