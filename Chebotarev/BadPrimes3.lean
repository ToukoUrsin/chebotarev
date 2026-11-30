/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.BadPrimesB

/-!
# Sharper bad-prime bound with Chebyshev's ψ

Main result: Chebotarev.BP3.bad_prime_bound_psi.

All powers of a prime ideal which is unramified of degree one over ℤ are excluded from the sum.
Ramified primes are counted through the different ideal (lemmas of Chebotarev.BPB); an unramified
prime 𝔓 of residue degree f ≥ 2 above p contributes at most f times the contribution of p to
ψ(√x), and ∑ f ≤ n over the primes above p.
-/

open Chebotarev NumberField IsDedekindDomain

namespace Chebotarev.BP3

open Chebotarev.BPB

section analytic

open Finset Real

/-- contribution of the powers p, p^2, …, p^B which are ≤ √x to ψ(√x) -/
noncomputable def h (x : ℝ) (B p : ℕ) : ℝ :=
  ∑ j ∈ range B, (if (p:ℝ)^(j+1) ≤ Real.sqrt x then Real.log p else 0)

lemma h_nonneg (x : ℝ) (B p : ℕ) : 0 ≤ h x B p := by
  unfold h
  refine sum_nonneg (fun j _ => ?_)
  split_ifs
  · exact Real.log_natCast_nonneg p
  · exact le_rfl

lemma sum_unram_le (p f : ℕ) (hp : 2 ≤ p) {x : ℝ} (B : ℕ) :
    ∑ k ∈ range B, (if ((p ^ f : ℕ) : ℝ)^(k+1) ≤ x ∧ ¬ (f = 1)
        then Real.log ((p^f : ℕ) : ℝ) else 0) ≤ f * h x B p := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hlogp : 0 ≤ Real.log (p:ℝ) := Real.log_natCast_nonneg p
  have hf0 : (0:ℝ) ≤ f := Nat.cast_nonneg f
  have hlog : Real.log ((p^f : ℕ) : ℝ) = f * Real.log p := by rw [Nat.cast_pow, Real.log_pow]
  unfold h
  rw [mul_sum]
  refine sum_le_sum (fun k _ => ?_)
  by_cases hc : ((p ^ f : ℕ) : ℝ)^(k+1) ≤ x ∧ ¬ (f = 1)
  · rw [ite_eq_left hc, hlog]
    by_cases hf : f = 0
    · subst hf; simp
    have hf2 : 2 ≤ f := by have := hc.2; omega
    have h1 : ((p:ℝ)^(k+1))^2 ≤ x := by
      refine le_trans ?_ hc.1
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hp1 (by nlinarith)
    rw [ite_eq_left (Real.le_sqrt_of_sq_le h1)]
  · rw [ite_eq_right hc]
    split_ifs
    · exact mul_nonneg hf0 hlogp
    · simp

lemma sum_h_le (x : ℝ) (B : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, h x B p ≤ Chebyshev.psi (Real.sqrt x) := by
  classical
  unfold h
  rw [← sum_product', ← sum_filter]
  set T := (S ×ˢ range B).filter (fun q : ℕ × ℕ => (q.1:ℝ)^(q.2+1) ≤ Real.sqrt x) with hT
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 ^ (q.2+1)) (T : Set (ℕ × ℕ)) := by
    rintro ⟨p₁, k₁⟩ h₁ ⟨p₂, k₂⟩ h₂ H
    rw [mem_coe, hT, mem_filter, mem_product] at h₁ h₂
    have := (hS p₁ h₁.1.1).pow_inj' (hS p₂ h₂.1.1) (Nat.succ_ne_zero k₁) (Nat.succ_ne_zero k₂) H
    simp only [Prod.mk.injEq]
    omega
  have hΛ : ∀ q ∈ T, Real.log (q.1:ℝ) = ArithmeticFunction.vonMangoldt (q.1 ^ (q.2+1)) := by
    rintro ⟨p, k⟩ hq
    rw [hT, mem_filter, mem_product] at hq
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime (hS p hq.1.1)]
  rw [sum_congr rfl hΛ, ← sum_image (f := fun n => ArithmeticFunction.vonMangoldt n) hinj,
    Chebyshev.psi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨⟨p, k⟩, hq, rfl⟩ := mem_image.mp hn
    rw [hT, mem_filter, mem_product] at hq
    refine mem_Ioc.mpr ⟨pow_pos (hS p hq.1.1).pos _, Nat.le_floor ?_⟩
    exact_mod_cast hq.2
  · intros; exact ArithmeticFunction.vonMangoldt_nonneg

end analytic

variable (K : Type*) [Field K] [NumberField K]

open Classical in
lemma inner_le {x : ℝ} (hx : 1 ≤ x) (v : HeightOneSpectrum (𝓞 K)) (B : ℕ) :
    ∑ k ∈ Finset.range B,
      (if ppNorm (v, k) ≤ x ∧ ¬ IsDegreeOneUnramified v.asIdeal then ppLog (v, k) else 0)
      ≤ if v.asIdeal.ramificationIdx ℤ ≠ 1 then Real.log x
        else (v.asIdeal.inertiaDeg ℤ : ℝ) * h x B (pUnder K v) := by
  have hN : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  by_cases he : v.asIdeal.ramificationIdx ℤ = 1
  · rw [ite_eq_right (not_not.mpr he)]
    have hiff : IsDegreeOneUnramified v.asIdeal ↔ v.asIdeal.inertiaDeg ℤ = 1 :=
      ⟨fun h => h.2.2.2, fun h => ⟨v.isPrime, v.ne_bot, he, h⟩⟩
    have hNorm : Ideal.absNorm v.asIdeal = pUnder K v ^ v.asIdeal.inertiaDeg ℤ := absNorm_eq K v
    refine le_trans (le_of_eq ?_) (sum_unram_le (pUnder K v) (v.asIdeal.inertiaDeg ℤ)
      (pUnder_prime K v).two_le B)
    refine Finset.sum_congr rfl (fun k _ => if_congr (and_congr ?_ (not_congr hiff)) ?_ rfl)
    · show (Ideal.absNorm v.asIdeal : ℝ) ^ (k + 1) ≤ x ↔ _
      rw [hNorm]
    · show Real.log (Ideal.absNorm v.asIdeal : ℝ) = _
      rw [hNorm]
  · rw [ite_eq_left he]
    refine le_trans (le_of_eq ?_) (sum_ram_le (Ideal.absNorm v.asIdeal) hN hx B
      (fun _ => ¬ IsDegreeOneUnramified v.asIdeal))
    exact Finset.sum_congr rfl (fun k _ => if_congr Iff.rfl rfl rfl)

lemma unram_part (x : ℝ) (B : ℕ) (U : Finset (HeightOneSpectrum (𝓞 K)))
    (hU : ∀ v ∈ U, v.asIdeal.ramificationIdx ℤ = 1) :
    ∑ v ∈ U, (v.asIdeal.inertiaDeg ℤ : ℝ) * h x B (pUnder K v)
      ≤ (Module.finrank ℚ K : ℝ) * Chebyshev.psi (Real.sqrt x) := by
  classical
  have hmaps : ∀ v ∈ U, pUnder K v ∈ U.image (pUnder K) := fun v hv => Finset.mem_image_of_mem _ hv
  have hprime : ∀ p ∈ U.image (pUnder K), p.Prime := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    exact pUnder_prime K v
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ U.image (pUnder K),
      ∑ v ∈ U with pUnder K v = p, (v.asIdeal.inertiaDeg ℤ : ℝ) * h x B (pUnder K v)
        ≤ (Module.finrank ℚ K : ℝ) * h x B p := by
    intro p hp
    have h1 := sum_ef_le K p (hprime p hp) (U.filter (fun v => pUnder K v = p))
      (fun v hv => (Finset.mem_filter.mp hv).2)
    calc ∑ v ∈ U with pUnder K v = p, (v.asIdeal.inertiaDeg ℤ : ℝ) * h x B (pUnder K v)
        = ∑ v ∈ U with pUnder K v = p,
            ((v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) * h x B p := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.mem_filter] at hv
          rw [hv.2, hU v hv.1, one_mul]
      _ = ((∑ v ∈ U with pUnder K v = p,
            v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) * h x B p := by
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * h x B p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (h_nonneg x B p)
  refine le_trans (Finset.sum_le_sum hfib) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_h_le x B (U.image (pUnder K)) hprime) (Nat.cast_nonneg _)

open Classical in
/-- Bound for the contribution of the prime powers 𝔓^k, N𝔓^k ≤ x, with 𝔓 not (unramified of
degree one over ℤ): at most log x · log|d_K| / log 2 + n ψ(√x). -/
theorem bad_prime_bound_psi (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 2 ≤ x) :
    ∑' i : PP K, (if ppNorm i ≤ x ∧ ¬ IsDegreeOneUnramified i.1.asIdeal then ppLog i else 0)
      ≤ Real.log x * Real.log |(NumberField.discr K : ℝ)| / Real.log 2
        + (Module.finrank ℚ K : ℝ) * Chebyshev.psi (Real.sqrt x) := by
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
    (unram_part K x ⌊x⌋₊ _ (fun v hv => not_not.mp (Finset.mem_filter.mp hv).2))

end Chebotarev.BP3

#check @Chebotarev.BP3.bad_prime_bound_psi
#print axioms Chebotarev.BP3.bad_prime_bound_psi
