/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.Stage2.Defs
import Chebotarev.BadPrimesB
import Chebotarev.Stage2.BadPrimesRel

/-!
# Sharp bad-prime bound for a Galois extension L/E (Stage 2): second term n_L (ψ(x) - θ(x))

Main result: Chebotarev.S2.BPRS.bad_prime_powers_bound_rel_psi.

Same organisation as Chebotarev.S2.BPR (which is imported and reused for the ramified part):
the primes 𝔮 of E with RamAbove contribute at most log x each, and [L:E] * #(those) is bounded
through the different of L.  For the others (unramified over ℤ, residue degree f over p) the bad
exponents k (k ≥ 1 or f ≥ 2, N𝔮^(k+1) ≤ x) inject into {j ≥ 2 : p^j ≤ x} by k ↦ f (k+1), so
their contribution is ≤ f * J x p * log p, and ∑_{𝔮 | p} f ≤ [E:ℚ], and
∑_p J x p * log p ≤ ∑_{n ≤ x, n not prime} Λ n = ψ x - θ x.
-/

open Chebotarev NumberField IsDedekindDomain

namespace Chebotarev.S2.BPRS

section analytic

open Finset Real

/-- number of exponents j ≥ 2 with p ^ j ≤ x -/
noncomputable def J (x : ℝ) (p : ℕ) : ℕ :=
  ((Icc 2 ⌊x⌋₊).filter (fun j : ℕ => (p:ℝ) ^ j ≤ x)).card

/-- weight function: (number of exponents j ≥ 2 with p ^ j ≤ x) * log p -/
noncomputable def h (x : ℝ) (p : ℕ) : ℝ := (J x p : ℝ) * Real.log p

lemma h_nonneg (x : ℝ) (p : ℕ) : 0 ≤ h x p :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma sum_unram_le (p f : ℕ) (hp : 2 ≤ p) (hf : 1 ≤ f) {x : ℝ} (B : ℕ) :
    ∑ k ∈ range B, (if ((p ^ f : ℕ) : ℝ)^(k+1) ≤ x ∧ ¬ (k = 0 ∧ f = 1)
        then Real.log ((p^f : ℕ) : ℝ) else 0) ≤ f * h x p := by
  have hlogp : 0 ≤ Real.log (p:ℝ) := Real.log_natCast_nonneg p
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
  have hcard : T.card ≤ J x p := by
    unfold J
    apply Finset.card_le_card_of_injOn (fun k => f * (k+1))
    · intro k hk
      obtain ⟨h1, h2⟩ := hmem k hk
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, ?_⟩, h1⟩)
      apply Nat.le_floor
      have h3 : ((f*(k+1) : ℕ):ℝ) ≤ 2^(f*(k+1)) := by exact_mod_cast (Nat.lt_two_pow_self).le
      have h4 : (2:ℝ)^(f*(k+1)) ≤ (p:ℝ)^(f*(k+1)) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) _
      linarith
    · intro a _ b _ hab
      have hab' : f * (a+1) = f * (b+1) := hab
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) hab'
      omega
  have hcard' : (T.card : ℝ) ≤ J x p := by exact_mod_cast hcard
  calc (T.card:ℝ) * (f * Real.log p) = f * (T.card * Real.log p) := by ring
    _ ≤ f * h x p := by unfold h; gcongr

/-- The explicit sum over prime powers p ^ j ≤ x, j ≥ 2, of log p is at most ψ x - θ x. -/
lemma sum_h_le (x : ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, h x p ≤ Chebyshev.psi x - Chebyshev.theta x := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have h1 : ∑ p ∈ S, h x p = ∑ p ∈ S, ∑ j ∈ (Icc 2 ⌊x⌋₊).filter (fun j : ℕ => (p:ℝ) ^ j ≤ x),
      ArithmeticFunction.vonMangoldt (p ^ j) := by
    refine sum_congr rfl fun p hp => ?_
    unfold h J
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j hj => ?_
    have hj2 := (mem_Icc.mp (mem_filter.mp hj).1).1
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime (hS p hp)]
  rw [h1, Finset.sum_sigma' S (fun p => (Icc 2 ⌊x⌋₊).filter (fun j : ℕ => (p:ℝ) ^ j ≤ x))
    (fun p j => ArithmeticFunction.vonMangoldt (p ^ j))]
  have hinj : Set.InjOn (fun y : (_ : ℕ) × ℕ => y.1 ^ y.2)
      (S.sigma (fun p => (Icc 2 ⌊x⌋₊).filter (fun j : ℕ => (p:ℝ) ^ j ≤ x)) :
        Finset ((_ : ℕ) × ℕ)) := by
    rintro ⟨p, j⟩ hy ⟨q, i⟩ hz hyz
    rw [Finset.mem_coe, Finset.mem_sigma] at hy hz
    have hj2 : 2 ≤ j := (mem_Icc.mp (mem_filter.mp hy.2).1).1
    have hi2 : 2 ≤ i := (mem_Icc.mp (mem_filter.mp hz.2).1).1
    have hyz' : p ^ j = q ^ i := hyz
    obtain ⟨rfl, rfl⟩ := (hS p hy.1).pow_inj' (hS q hz.1) (by omega) (by omega) hyz'
    rfl
  rw [← Finset.sum_image (f := fun n => ArithmeticFunction.vonMangoldt n) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨⟨p, j⟩, hy, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_sigma] at hy
    have hj := mem_filter.mp hy.2
    have hj2 : 2 ≤ j := (mem_Icc.mp hj.1).1
    have hpp := hS p hy.1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hpp.pos j, Nat.le_floor ?_⟩, ?_⟩
    · push_cast; exact hj.2
    · show ¬ (p ^ j).Prime
      exact Nat.Prime.not_prime_pow hj2
  · intros; exact ArithmeticFunction.vonMangoldt_nonneg

end analytic

variable (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]

open Classical in
lemma inner_le {x : ℝ} (hx : 1 ≤ x) (v : HeightOneSpectrum (𝓞 E)) (B : ℕ) :
    ∑ k ∈ Finset.range B,
      (if ppNorm (v, k) ≤ x ∧ ¬ (k = 0 ∧ IsCleanPrime L v.asIdeal) then ppLog (v, k) else 0)
      ≤ if BPR.RamAbove E L v then Real.log x
        else (v.asIdeal.inertiaDeg ℤ : ℝ) * h x (BPB.pUnder E v) := by
  have hN : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  by_cases he : BPR.RamAbove E L v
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
    refine le_trans (le_of_eq ?_) (sum_unram_le (BPB.pUnder E v) (v.asIdeal.inertiaDeg ℤ)
      (BPB.pUnder_prime E v).two_le (BPB.inertiaDeg_pos E v) B)
    refine Finset.sum_congr rfl (fun k _ =>
      if_congr (and_congr ?_ (not_congr (and_congr Iff.rfl hiff))) ?_ rfl)
    · show (Ideal.absNorm v.asIdeal : ℝ) ^ (k + 1) ≤ x ↔ _
      rw [hNorm]
    · show Real.log (Ideal.absNorm v.asIdeal : ℝ) = _
      rw [hNorm]

lemma unram_part (x : ℝ) (U : Finset (HeightOneSpectrum (𝓞 E)))
    (hU : ∀ v ∈ U, v.asIdeal.ramificationIdx ℤ = 1) :
    ∑ v ∈ U, (v.asIdeal.inertiaDeg ℤ : ℝ) * h x (BPB.pUnder E v)
      ≤ (Module.finrank ℚ E : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
  classical
  have hmaps : ∀ v ∈ U, BPB.pUnder E v ∈ U.image (BPB.pUnder E) :=
    fun v hv => Finset.mem_image_of_mem _ hv
  have hprime : ∀ p ∈ U.image (BPB.pUnder E), p.Prime := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    exact BPB.pUnder_prime E v
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ U.image (BPB.pUnder E),
      ∑ v ∈ U with BPB.pUnder E v = p, (v.asIdeal.inertiaDeg ℤ : ℝ) * h x (BPB.pUnder E v)
        ≤ (Module.finrank ℚ E : ℝ) * h x p := by
    intro p hp
    have h1 := BPB.sum_ef_le E p (hprime p hp) (U.filter (fun v => BPB.pUnder E v = p))
      (fun v hv => (Finset.mem_filter.mp hv).2)
    calc ∑ v ∈ U with BPB.pUnder E v = p, (v.asIdeal.inertiaDeg ℤ : ℝ) * h x (BPB.pUnder E v)
        = ∑ v ∈ U with BPB.pUnder E v = p,
            ((v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) * h x p := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.mem_filter] at hv
          rw [hv.2, hU v hv.1, one_mul]
      _ = ((∑ v ∈ U with BPB.pUnder E v = p,
            v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) * h x p := by
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ (Module.finrank ℚ E : ℝ) * h x p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (h_nonneg x p)
  refine le_trans (Finset.sum_le_sum hfib) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_h_le x (U.image (BPB.pUnder E)) hprime) (Nat.cast_nonneg _)

open Classical in
/-- Bound for the contribution of the prime powers of E that are not (first power of a clean
prime), weighted by [L:E], with second term [L:ℚ] (ψ(x) - θ(x)). -/
theorem bad_prime_powers_bound_rel_psi (E L : Type) [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] [IsGalois E L] {x : ℝ} (hx : 2 ≤ x) :
    (Module.finrank E L : ℝ) *
      ∑' i : PP E, (if ppNorm i ≤ x ∧ ¬ (i.2 = 0 ∧ IsCleanPrime L i.1.asIdeal) then ppLog i else 0)
      ≤ 2 * Real.log x * Real.log |(NumberField.discr L : ℝ)| / Real.log 2
        + (Module.finrank ℚ L : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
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
  refine add_le_add (BPR.ram_part E L hx1 _ (fun v hv => (Finset.mem_filter.mp hv).2)) ?_
  have hU := unram_part E x (hfin.toFinset.filter (fun v => ¬ BPR.RamAbove E L v))
    (fun v hv => BPR.e_eq_one_of_not_ramAbove E L (Finset.mem_filter.mp hv).2)
  calc (Module.finrank E L : ℝ) * ∑ v ∈ hfin.toFinset.filter (fun v => ¬ BPR.RamAbove E L v),
          (v.asIdeal.inertiaDeg ℤ : ℝ) * h x (BPB.pUnder E v)
      ≤ (Module.finrank E L : ℝ)
          * ((Module.finrank ℚ E : ℝ) * (Chebyshev.psi x - Chebyshev.theta x)) :=
        mul_le_mul_of_nonneg_left hU hW
    _ = (Module.finrank ℚ L : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by rw [hdeg]; ring

end Chebotarev.S2.BPRS

#check @Chebotarev.S2.BPRS.bad_prime_powers_bound_rel_psi
#print axioms Chebotarev.S2.BPRS.bad_prime_powers_bound_rel_psi
