/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# Bound for ramified / higher-degree prime powers

Main results: Chebotarev.BPB.finite_ppNorm_le and Chebotarev.BPB.bad_prime_powers_bound.

Organisation: a per-prime-ideal bound (inner_le) by either log x (ramified) or
f(𝔓) * g x p (unramified, p the rational prime below), then the ramified primes are counted through
the different ideal, and the unramified ones are summed fibrewise over rational primes using
∑ e f = n and Chebyshev's bound θ(y) ≤ y log 4.
-/

open Chebotarev NumberField IsDedekindDomain

namespace Chebotarev.BPB

section analytic

open Finset Real

/-- weight function -/
noncomputable def g (x : ℝ) (p : ℕ) : ℝ :=
  (if (p:ℝ)^2 ≤ x then Real.log p else 0) + (if (p:ℝ)^3 ≤ x then Real.log x else 0)

lemma g_nonneg {x : ℝ} (hx : 1 ≤ x) (p : ℕ) : 0 ≤ g x p := by
  unfold g
  have h1 : 0 ≤ Real.log (p:ℝ) := Real.log_natCast_nonneg p
  have h2 : 0 ≤ Real.log x := Real.log_nonneg hx
  split_ifs <;> linarith

lemma card_pow_le (N : ℕ) (hN : 2 ≤ N) {x : ℝ} (hx : 1 ≤ x) (B : ℕ) :
    (((range B).filter (fun k => (N:ℝ)^(k+1) ≤ x)).card : ℝ) * Real.log N ≤ Real.log x := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N:ℝ) := Real.log_pos hN'
  have hsub : (range B).filter (fun k => (N:ℝ)^(k+1) ≤ x) ⊆ range ⌊Real.log x / Real.log N⌋₊ := by
    intro k hk
    rw [mem_filter] at hk
    rw [mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff (div_nonneg (Real.log_nonneg hx) hlogN.le)]
    rw [le_div_iff₀ hlogN]
    have := Real.log_le_log (by positivity) hk.2
    rw [Real.log_pow] at this
    exact_mod_cast this
  have hc := card_le_card hsub
  rw [card_range] at hc
  have : ((((range B).filter (fun k => (N:ℝ)^(k+1) ≤ x)).card : ℝ)) ≤ Real.log x / Real.log N :=
    le_trans (by exact_mod_cast hc) (Nat.floor_le (div_nonneg (Real.log_nonneg hx) hlogN.le))
  rwa [le_div_iff₀ hlogN] at this

lemma sum_ram_le (N : ℕ) (hN : 2 ≤ N) {x : ℝ} (hx : 1 ≤ x) (B : ℕ) (Q : ℕ → Prop)
    [DecidablePred Q] :
    ∑ k ∈ range B, (if (N:ℝ)^(k+1) ≤ x ∧ Q k then Real.log N else 0) ≤ Real.log x := by
  have hlogN : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg N
  calc ∑ k ∈ range B, (if (N:ℝ)^(k+1) ≤ x ∧ Q k then Real.log N else 0)
      ≤ ∑ k ∈ range B, (if (N:ℝ)^(k+1) ≤ x then Real.log N else 0) := by
        apply sum_le_sum; intro k _
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact hlogN
        · exact le_rfl
    _ = (((range B).filter (fun k => (N:ℝ)^(k+1) ≤ x)).card : ℝ) * Real.log N := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ Real.log x := card_pow_le N hN hx B

lemma sum_unram_le (p f : ℕ) (hp : 2 ≤ p) (hf : 1 ≤ f) {x : ℝ} (hx : 1 ≤ x) (B : ℕ) :
    ∑ k ∈ range B, (if ((p ^ f : ℕ) : ℝ)^(k+1) ≤ x ∧ ¬ (k = 0 ∧ f = 1)
        then Real.log ((p^f : ℕ) : ℝ) else 0) ≤ f * g x p := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hlogp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hlogx := Real.log_nonneg hx
  set T := (range B).filter (fun k => ((p ^ f : ℕ) : ℝ)^(k+1) ≤ x ∧ ¬ (k = 0 ∧ f = 1)) with hT
  have hsum : ∑ k ∈ range B, (if ((p ^ f : ℕ) : ℝ)^(k+1) ≤ x ∧ ¬ (k = 0 ∧ f = 1)
        then Real.log ((p^f : ℕ) : ℝ) else 0) = T.card * (f * Real.log p) := by
    have hlog : Real.log ((p^f : ℕ) : ℝ) = f * Real.log p := by rw [Nat.cast_pow, Real.log_pow]
    rw [← sum_filter, sum_const, nsmul_eq_mul, hlog]
  rw [hsum]
  have hmem : ∀ k ∈ T, (p:ℝ)^(f*(k+1)) ≤ x ∧ 2 ≤ f*(k+1) := by
    intro k hk
    rw [hT, mem_filter] at hk
    obtain ⟨-, h1, h2⟩ := hk
    refine ⟨by rw [pow_mul]; exact_mod_cast h1, ?_⟩
    by_contra hlt
    have hpos : 0 < f * (k+1) := Nat.mul_pos hf (Nat.succ_pos k)
    have h1' : f * (k+1) = 1 := by omega
    have hf1 : f = 1 := Nat.eq_one_of_mul_eq_one_right h1'
    have hk1 : k + 1 = 1 := Nat.eq_one_of_mul_eq_one_left h1'
    exact h2 ⟨by omega, hf1⟩
  have key : (T.card : ℝ) * Real.log p ≤ g x p := by
    unfold g
    by_cases h3 : (p:ℝ)^3 ≤ x
    · have hsub : T ⊆ (range B).filter (fun k => (p:ℝ)^(k+1) ≤ x) := by
        intro k hk
        have hk' := hmem k hk
        rw [hT, mem_filter] at hk
        rw [mem_filter]
        refine ⟨hk.1, le_trans (pow_le_pow_right₀ hp1 ?_) hk'.1⟩
        exact Nat.le_mul_of_pos_left _ (by omega)
      have h := card_pow_le p hp hx B
      have hc : (T.card:ℝ) ≤ ((range B).filter (fun k => (p:ℝ)^(k+1) ≤ x)).card := by
        exact_mod_cast card_le_card hsub
      rw [ite_eq_left h3]
      have h0 : 0 ≤ (if (p:ℝ)^2 ≤ x then Real.log p else 0) := by
        split_ifs
        · exact hlogp.le
        · exact le_rfl
      have := mul_le_mul_of_nonneg_right hc hlogp.le
      linarith
    · rw [ite_eq_right h3, add_zero]
      have h2 : ∀ k ∈ T, f * (k+1) = 2 := by
        intro k hk
        obtain ⟨h1, h2⟩ := hmem k hk
        by_contra hne
        have h3' : 3 ≤ f*(k+1) := by omega
        exact h3 (le_trans (pow_le_pow_right₀ hp1 h3') h1)
      have hcard : T.card ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        have := (h2 a ha).trans (h2 b hb).symm
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) this
        omega
      rcases T.eq_empty_or_nonempty with he | ⟨k, hk⟩
      · rw [he]
        simp only [card_empty, Nat.cast_zero, zero_mul]
        split_ifs
        · exact hlogp.le
        · exact le_rfl
      · have hx2 : (p:ℝ)^2 ≤ x := by have := (hmem k hk).1; rwa [h2 k hk] at this
        rw [ite_eq_left hx2]
        have : (T.card:ℝ) ≤ 1 := by exact_mod_cast hcard
        nlinarith
  calc (T.card:ℝ) * (f * Real.log p) = f * (T.card * Real.log p) := by ring
    _ ≤ f * g x p := by gcongr

lemma sum_g_le {x : ℝ} (hx : 1 ≤ x) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, g x p ≤ 4 * Real.sqrt x := by
  obtain ⟨t, ht1, htx⟩ : ∃ t : ℝ, 1 ≤ t ∧ t^6 = x := by
    refine ⟨x ^ ((6:ℝ)⁻¹), Real.one_le_rpow hx (by norm_num), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have ht0 : 0 < t := by linarith
  have hsqrt : Real.sqrt x = t^3 := by
    rw [← htx, show t^6 = (t^3)^2 by ring, Real.sqrt_sq (by positivity)]
  have hlogx : Real.log x = 6 * Real.log t := by rw [← htx, Real.log_pow]; norm_num
  unfold g
  rw [sum_add_distrib]
  have h1 : ∑ p ∈ S, (if (p:ℝ)^2 ≤ x then Real.log p else 0) ≤ Real.log 4 * Real.sqrt x := by
    rw [← sum_filter]
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x))
    rw [Chebyshev.theta]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨mem_Ioc.mpr ⟨(hS p hp.1).pos, Nat.le_floor ?_⟩, hS p hp.1⟩
      exact Real.le_sqrt_of_sq_le hp.2
    · intros; exact Real.log_natCast_nonneg _
  have h2 : ∑ p ∈ S, (if (p:ℝ)^3 ≤ x then Real.log x else 0) ≤ 6 / Real.exp 1 * Real.sqrt x := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (((S.filter (fun p : ℕ => (p:ℝ)^3 ≤ x)).card : ℕ) : ℝ) ≤ t^2 := by
      have hsub : S.filter (fun p : ℕ => (p:ℝ)^3 ≤ x) ⊆ Ioc 0 ⌊t^2⌋₊ := by
        intro p hp
        rw [mem_filter] at hp
        refine mem_Ioc.mpr ⟨(hS p hp.1).pos, Nat.le_floor ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        have h3 : (t^2)^3 < (p:ℝ)^3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        have h4 : (t^2)^3 = t^6 := by ring
        linarith [hp.2]
      have := card_le_card hsub
      rw [Nat.card_Ioc] at this
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
    have hlogt : Real.log t ≤ t / Real.exp 1 := by
      have := Real.log_le_sub_one_of_pos (div_pos ht0 (Real.exp_pos 1))
      rw [Real.log_div ht0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
      linarith
    have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
    rw [hlogx, hsqrt]
    calc (((S.filter (fun p : ℕ => (p:ℝ)^3 ≤ x)).card : ℕ) : ℝ) * (6 * Real.log t)
        ≤ t^2 * (6 * (t / Real.exp 1)) := by gcongr
      _ = 6 / Real.exp 1 * t^3 := by ring
  have hnum : Real.log 4 + 6 / Real.exp 1 ≤ 4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    have he := Real.exp_one_gt_d9
    have : 6 / Real.exp 1 ≤ 2.21 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have := Real.sqrt_nonneg x
  nlinarith

end analytic

variable (K : Type*) [Field K] [NumberField K]

/-- rational prime below -/
noncomputable def pUnder (v : HeightOneSpectrum (𝓞 K)) : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)

omit [NumberField K] in
lemma pUnder_prime (v : HeightOneSpectrum (𝓞 K)) : (pUnder K v).Prime := by
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  exact Nat.absNorm_under_prime v.asIdeal

lemma absNorm_eq (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm v.asIdeal = pUnder K v ^ v.asIdeal.inertiaDeg ℤ :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma inertiaDeg_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < v.asIdeal.inertiaDeg ℤ :=
  Ideal.inertiaDeg_pos _ _

lemma dvd_different (v : HeightOneSpectrum (𝓞 K)) (h : v.asIdeal.ramificationIdx ℤ ≠ 1) :
    v.asIdeal ∣ differentIdeal ℤ (𝓞 K) := by
  rw [dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff]; exact h

lemma two_pow_card_le (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∈ s, v.asIdeal.ramificationIdx ℤ ≠ 1) :
    2 ^ s.card ≤ (discr K).natAbs := by
  classical
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal (R := 𝓞 K)) :=
    fun v w h => HeightOneSpectrum.ext h
  have h1 : ∏ v ∈ s, v.asIdeal ∣ differentIdeal ℤ (𝓞 K) := by
    have := Finset.prod_primes_dvd (s := s.image HeightOneSpectrum.asIdeal)
      (differentIdeal ℤ (𝓞 K)) (by
        intro a ha
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ha
        exact v.prime) (by
        intro a ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
        exact dvd_different K v (hs v hv))
    rwa [Finset.prod_image (fun _ _ _ _ h => hinj h)] at this
  have h2 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h1)
  rw [absNorm_differentIdeal K, map_prod] at h2
  have h3 : 2 ^ s.card ≤ ∏ v ∈ s, Ideal.absNorm v.asIdeal :=
    Finset.pow_card_le_prod s _ 2 (fun v _ => NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hne : (discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
  exact h3.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h2)

lemma sum_ef_le (p : ℕ) (hp : p.Prime) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∈ s, pUnder K v = p) :
    ∑ v ∈ s, v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  classical
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal (R := 𝓞 K)) :=
    fun v w h => HeightOneSpectrum.ext h
  set P : Ideal ℤ := Ideal.span {(p : ℤ)} with hP
  have hPprime : P.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have hPbot : P ≠ ⊥ := by
    rw [hP, Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hPmax : P.IsMaximal := hPprime.isMaximal hPbot
  have key := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  rw [RingOfIntegers.rank] at key
  rw [← key, Finset.sum_set_coe (s := P.primesOver (𝓞 K))
    (f := fun q : Ideal (𝓞 K) => q.ramificationIdx ℤ * q.inertiaDeg ℤ),
    ← Finset.sum_image (f := fun q : Ideal (𝓞 K) => q.ramificationIdx ℤ * q.inertiaDeg ℤ)
      (g := HeightOneSpectrum.asIdeal) (fun _ _ _ _ h => hinj h)]
  apply Finset.sum_le_sum_of_subset
  intro a ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
  rw [Set.mem_toFinset]
  refine ⟨v.isPrime, ⟨?_⟩⟩
  rw [hP, ← hs v hv, pUnder, Int.ideal_span_absNorm_eq_self]

lemma ppNorm_le_bounds {x : ℝ} (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (h : ppNorm (v, k) ≤ x) :
    Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊ ∧ k < ⌊x⌋₊ := by
  have hN : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hN' : (2:ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast hN
  have h' : (Ideal.absNorm v.asIdeal : ℝ) ^ (k + 1) ≤ x := h
  constructor
  · apply Nat.le_floor
    refine le_trans ?_ h'
    exact le_self_pow₀ (by linarith) (Nat.succ_ne_zero k)
  · rw [Nat.lt_iff_add_one_le]
    apply Nat.le_floor
    have h1 : ((k+1 : ℕ):ℝ) ≤ 2^(k+1) := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2:ℝ)^(k+1) ≤ (Ideal.absNorm v.asIdeal:ℝ)^(k+1) :=
      pow_le_pow_left₀ (by norm_num) hN' _
    linarith

/-- Only finitely many prime powers have norm at most x. -/
theorem finite_ppNorm_le (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    {i : PP K | ppNorm i ≤ x}.Finite := by
  have hV := Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊x⌋₊
  refine (hV.prod (Set.finite_Iio ⌊x⌋₊)).subset ?_
  rintro ⟨v, k⟩ hi
  exact ppNorm_le_bounds K v k hi

open Classical in
lemma inner_le {x : ℝ} (hx : 1 ≤ x) (v : HeightOneSpectrum (𝓞 K)) (B : ℕ) :
    ∑ k ∈ Finset.range B,
      (if ppNorm (v, k) ≤ x ∧ ¬ (k = 0 ∧ IsDegreeOneUnramified v.asIdeal) then ppLog (v, k) else 0)
      ≤ if v.asIdeal.ramificationIdx ℤ ≠ 1 then Real.log x
        else (v.asIdeal.inertiaDeg ℤ : ℝ) * g x (pUnder K v) := by
  have hN : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  by_cases he : v.asIdeal.ramificationIdx ℤ = 1
  · rw [ite_eq_right (not_not.mpr he)]
    have hiff : IsDegreeOneUnramified v.asIdeal ↔ v.asIdeal.inertiaDeg ℤ = 1 :=
      ⟨fun h => h.2.2.2, fun h => ⟨v.isPrime, v.ne_bot, he, h⟩⟩
    have hNorm : Ideal.absNorm v.asIdeal = pUnder K v ^ v.asIdeal.inertiaDeg ℤ := absNorm_eq K v
    refine le_trans (le_of_eq ?_) (sum_unram_le (pUnder K v) (v.asIdeal.inertiaDeg ℤ)
      (pUnder_prime K v).two_le (inertiaDeg_pos K v) hx B)
    refine Finset.sum_congr rfl (fun k _ => if_congr (and_congr ?_ (not_congr (and_congr Iff.rfl hiff))) ?_ rfl)
    · show (Ideal.absNorm v.asIdeal : ℝ) ^ (k + 1) ≤ x ↔ _
      rw [hNorm]
    · show Real.log (Ideal.absNorm v.asIdeal : ℝ) = _
      rw [hNorm]
  · rw [ite_eq_left he]
    refine le_trans (le_of_eq ?_) (sum_ram_le (Ideal.absNorm v.asIdeal) hN hx B
      (fun k => ¬ (k = 0 ∧ IsDegreeOneUnramified v.asIdeal)))
    exact Finset.sum_congr rfl (fun k _ => if_congr Iff.rfl rfl rfl)

lemma ram_part {x : ℝ} (hx : 1 ≤ x) (R : Finset (HeightOneSpectrum (𝓞 K)))
    (hR : ∀ v ∈ R, v.asIdeal.ramificationIdx ℤ ≠ 1) :
    ∑ _v ∈ R, Real.log x ≤ Real.log x * Real.log |(discr K : ℝ)| / Real.log 2 := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Finset.sum_const, nsmul_eq_mul]
  have h2 := two_pow_card_le K R hR
  have h2' : (2:ℝ)^R.card ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
  have h3 := Real.log_le_log (by positivity) h2'
  rw [Real.log_pow] at h3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_div_assoc, mul_comm]
  apply mul_le_mul_of_nonneg_left _ hlogx
  rw [le_div_iff₀ hl2]; exact h3

lemma unram_part {x : ℝ} (hx : 1 ≤ x) (U : Finset (HeightOneSpectrum (𝓞 K)))
    (hU : ∀ v ∈ U, v.asIdeal.ramificationIdx ℤ = 1) :
    ∑ v ∈ U, (v.asIdeal.inertiaDeg ℤ : ℝ) * g x (pUnder K v)
      ≤ 4 * (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
  classical
  have hmaps : ∀ v ∈ U, pUnder K v ∈ U.image (pUnder K) := fun v hv => Finset.mem_image_of_mem _ hv
  have hprime : ∀ p ∈ U.image (pUnder K), p.Prime := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    exact pUnder_prime K v
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ U.image (pUnder K),
      ∑ v ∈ U with pUnder K v = p, (v.asIdeal.inertiaDeg ℤ : ℝ) * g x (pUnder K v)
        ≤ (Module.finrank ℚ K : ℝ) * g x p := by
    intro p hp
    have h1 := sum_ef_le K p (hprime p hp) (U.filter (fun v => pUnder K v = p))
      (fun v hv => (Finset.mem_filter.mp hv).2)
    calc ∑ v ∈ U with pUnder K v = p, (v.asIdeal.inertiaDeg ℤ : ℝ) * g x (pUnder K v)
        = ∑ v ∈ U with pUnder K v = p,
            ((v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) * g x p := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.mem_filter] at hv
          rw [hv.2, hU v hv.1, one_mul]
      _ = ((∑ v ∈ U with pUnder K v = p,
            v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) * g x p := by
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * g x p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (g_nonneg hx p)
  refine le_trans (Finset.sum_le_sum hfib) ?_
  rw [← Finset.mul_sum]
  have hS := sum_g_le hx (U.image (pUnder K)) hprime
  have hn : (0:ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  calc (Module.finrank ℚ K : ℝ) * ∑ p ∈ U.image (pUnder K), g x p
      ≤ (Module.finrank ℚ K : ℝ) * (4 * Real.sqrt x) := mul_le_mul_of_nonneg_left hS hn
    _ = 4 * (Module.finrank ℚ K : ℝ) * Real.sqrt x := by ring

open Classical in
/-- Bound for the contribution of ramified / higher-degree prime powers. -/
theorem bad_prime_powers_bound (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 2 ≤ x) :
    ∑' i : PP K, (if ppNorm i ≤ x ∧ ¬ (i.2 = 0 ∧ IsDegreeOneUnramified i.1.asIdeal)
        then ppLog i else 0)
      ≤ Real.log x * Real.log |(discr K : ℝ)| / Real.log 2
        + 4 * (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hfin := Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊x⌋₊
  rw [tsum_eq_sum (s := hfin.toFinset ×ˢ Finset.range ⌊x⌋₊) ?_]
  swap
  · rintro ⟨v, k⟩ hi
    apply ite_eq_right
    rintro ⟨h, -⟩
    apply hi
    have := ppNorm_le_bounds K v k h
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_range]
    exact this
  rw [Finset.sum_product]
  refine le_trans (Finset.sum_le_sum (fun v _ => inner_le K hx1 v ⌊x⌋₊)) ?_
  rw [Finset.sum_ite]
  exact add_le_add
    (ram_part K hx1 _ (fun v hv => (Finset.mem_filter.mp hv).2))
    (unram_part K hx1 _ (fun v hv => not_not.mp (Finset.mem_filter.mp hv).2))

end Chebotarev.BPB

#check @Chebotarev.BPB.finite_ppNorm_le
#check @Chebotarev.BPB.bad_prime_powers_bound
#print axioms Chebotarev.BPB.finite_ppNorm_le
#print axioms Chebotarev.BPB.bad_prime_powers_bound
