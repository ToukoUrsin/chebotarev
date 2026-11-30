/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs3
import Chebotarev.FinalInequalityBSA

/-!
# Final inequality with the Bach–Sorenson constants, general signature (abstract form)

Generalisation of Chebotarev.FI3A.exists_good_le_bs (the totally complex case r₁ = 0) to a field
with r₁ real and r₂ complex places, n = r₁ + 2 r₂: the trivial zero at -k has multiplicity at most
r₂ + (r₁ if k is even), and the sum over the critical zeros is at most
1 + log D / 3 - ((log π + 1/2)/3 · r₁ + 2 (log 2π - 1/2)/3 · r₂).

The proof reduces to the totally complex numerical inequality FI3A.final_ineq_bs: the extra
contribution r₁ (y + π²/6 · y/x) - (r₁/2)(y + y³/(6x) + π²/6 · y/x) of the trivial zeros is paid
for by the gain Δ r₁ (√x + 1/x)(y + 4/3), Δ = (1 - log 2)/3, in the critical zero sum.

Main results:
* Chebotarev.FI3G.real_triv_le: the elementary comparison.
* Chebotarev.FI3G.exists_good_le_bs_gen_of_dec: the theorem for arbitrary Decidable instances.
* Chebotarev.FI3G.exists_good_le_bs_gen: the theorem, stated with open Classical.
-/

open Chebotarev

namespace Chebotarev.FI3G

/-- (log π + 1/2)/3 = (log 2π - 1/2)/3 + (1 - log 2)/3. -/
theorem kappa_real_eq :
    (Real.log Real.pi + 1 / 2) / 3 =
      (Real.log (2 * Real.pi) - 1 / 2) / 3 + (1 - Real.log 2) / 3 := by
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  ring

/-- The contribution of the real places to the trivial zeros is at most half the totally complex
one plus the gain in the critical zero sum. -/
theorem real_triv_le (r s y : ℝ) (hr : 0 ≤ r) (hs : 14 ≤ s) (hy : 0 ≤ y) :
    r * (y + Real.pi ^ 2 / 6 * (y / s ^ 2))
      ≤ (1 - Real.log 2) / 3 * r * ((s + 1 / s ^ 2) * (y + 4 / 3))
        + r / 2 * (y + y ^ 3 / (6 * s ^ 2) + Real.pi ^ 2 / 6 * (y / s ^ 2)) := by
  have hl2 := Real.log_two_lt_d9
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hs0 : 0 < s := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / s ^ 2 := ⟨_, rfl⟩
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = (1 - Real.log 2) / 3 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw1 : w ≤ 1 / 196 := by
    rw [hw]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hΔ : 0.1022 ≤ Δ := by rw [hΔdef]; linarith
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
  have h1 : Real.pi ^ 2 / 12 * w ≤ 0.01 := by nlinarith
  have h2 : 1 / 2 + Real.pi ^ 2 / 12 * w ≤ Δ * s := by nlinarith
  have h3 : y * (1 / 2 + Real.pi ^ 2 / 12 * w) ≤ y * (Δ * s) := mul_le_mul_of_nonneg_left h2 hy
  have hΔ0 : 0 ≤ Δ := by linarith
  have h4 : 0 ≤ Δ * (s * (4 / 3) + w * (y + 4 / 3)) :=
    mul_nonneg hΔ0 (by positivity)
  have h5 : 0 ≤ y ^ 3 * w / 12 := by positivity
  have key : y + Real.pi ^ 2 / 6 * (y * w)
      ≤ Δ * ((s + w) * (y + 4 / 3)) + 1 / 2 * (y + y ^ 3 * w / 6 + Real.pi ^ 2 / 6 * (y * w)) := by
    linarith
  have e1 : y / s ^ 2 = y * w := by rw [hw]; ring
  have e2 : y ^ 3 / (6 * s ^ 2) = y ^ 3 * w / 6 := by rw [hw]; ring
  rw [e1, e2, ← hw, ← hΔdef]
  calc r * (y + Real.pi ^ 2 / 6 * (y * w))
      ≤ r * (Δ * ((s + w) * (y + 4 / 3)) +
          1 / 2 * (y + y ^ 3 * w / 6 + Real.pi ^ 2 / 6 * (y * w))) :=
        mul_le_mul_of_nonneg_left key hr
    _ = _ := by ring

/-- Bounds for the contribution of the trivial zeros ρ = -k coming from the real places:
k = 0, nothing at k = 1, k ≥ 2 (the odd k ≥ 3 are counted too, which is harmless). -/
noncomputable def trivR (x y : ℝ) : ℕ → ℝ
  | 0 => y
  | 1 => 0
  | (k + 2) => y / (x * ((k : ℝ) + 1) ^ 2)

theorem trivR_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) : ∀ k : ℕ, 0 ≤ trivR x y k
  | 0 => hy
  | 1 => le_rfl
  | (k + 2) => by show 0 ≤ y / (x * ((k : ℝ) + 1) ^ 2); positivity

theorem trivC_eq_trivR (x y : ℝ) : ∀ k : ℕ, k ≠ 1 → FI3A.trivC x y k = trivR x y k
  | 0, _ => rfl
  | 1, h => absurd rfl h
  | (_ + 2), _ => rfl

theorem hasSum_trivR (x y : ℝ) :
    HasSum (trivR x y) (y + Real.pi ^ 2 / 6 * (y / x)) := by
  have h0 : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa using h
  have h2 : HasSum (fun k : ℕ => trivR x y (k + 2)) (Real.pi ^ 2 / 6 * (y / x)) := by
    have h := h0.mul_right (y / x)
    convert h using 1
    ext k
    show y / (x * ((k : ℝ) + 1) ^ 2) = 1 / ((k : ℝ) + 1) ^ 2 * (y / x)
    rw [div_mul_div_comm, one_mul, mul_comm x]
  have h3 := (hasSum_nat_add_iff 2).mp h2
  convert h3 using 1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  show _ = Real.pi ^ 2 / 6 * (y / x) + (y + 0)
  ring

/-- **Final inequality with the Bach–Sorenson constants, general signature**, with arbitrary
families of decidability instances for the three if-then-else. -/
theorem exists_good_le_bs_gen_of_dec {ι : Type*} (t ℓ : ι → ℝ) (good : ι → Prop) (m : ℂ → ℝ)
    (D n r₁ r₂ : ℝ)
    (dec1 : ∀ ρ : ℂ, Decidable (ρ.re = 1 / 2))
    (dec2 : ∀ (x : ℝ) (i : ι), Decidable (t i ≤ x ∧ ¬ good i))
    (dec3 : ∀ k : ℕ, Decidable (Even k))
    (hD : 3 ≤ D) (hn2 : 2 ≤ n) (_hn : n ≤ 2 * Real.log D)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hnr : n = r₁ + 2 * r₂)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hm : ∀ ρ, 0 ≤ m ρ)
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (hzeros : ∀ ρ, m ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (htriv : ∀ k : ℕ, m (-(k : ℂ)) ≤ r₂ + @ite ℝ (Even k) (dec3 k) r₁ 0)
    (hcritsum : Summable (fun ρ : ℂ ↦ @ite ℝ (ρ.re = 1 / 2) (dec1 ρ) (m ρ / ‖ρ + 1‖ ^ 2) 0))
    (hcrit : ∑' ρ : ℂ, (@ite ℝ (ρ.re = 1 / 2) (dec1 ρ) (m ρ / ‖ρ + 1‖ ^ 2) 0)
        ≤ 1 + Real.log D / 3 - ((Real.log Real.pi + 1 / 2) / 3 * r₁
            + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * r₂))
    (hEF : ∀ x : ℝ, 1 < x →
        Summable (fun ρ : ℂ ↦ (m ρ : ℂ) * bsInt x ρ) ∧
        ((∑' i, (ℓ i * Real.log (t i)) * bsKer x (t i) : ℝ) : ℂ) =
          bsInt x 1 + bsInt x 0 - ∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ)
    (hK1 : ∀ x : ℝ, 1 ≤ x → (bsInt x 1).im = 0 ∧ x * (Real.log x - 1) / 4 ≤ (bsInt x 1).re)
    (hKreal : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, (bsInt x (ω : ℂ)).im = 0 ∧ 0 ≤ (bsInt x (ω : ℂ)).re)
    (hK0 : ∀ x : ℝ, 1 ≤ x → (bsInt x 0).re ≤ Real.log x)
    (hKm1 : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω ≤ -1 →
        (bsInt x (ω : ℂ)).re ≤ Real.log x ^ 3 / (6 * x))
    (hKneg : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω < -1 →
        (bsInt x (ω : ℂ)).re ≤ Real.log x / (x * (ω + 1) ^ 2))
    (hKcrit : ∀ x : ℝ, 1 ≤ x → ∀ ρ : ℂ, ρ.re = 1 / 2 →
        ‖bsInt x ρ‖ ≤ (Real.sqrt x + 1 / x) * (Real.log x + 4 / 3) / ‖ρ + 1‖ ^ 2)
    (hKsup : ∀ x u : ℝ, 1 ≤ u → u ≤ x → Real.log u * bsKer x u ≤ Real.log x / Real.exp 1)
    (hbad : ∀ x : ℝ, 2 ≤ x → ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0)
        ≤ Real.log x * Real.log D / Real.log 2 + 2 * n * Real.sqrt x) :
    ∃ i, good i ∧ t i ≤ (4 * Real.log D + 2.5 * n + 5) ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log D := ⟨_, rfl⟩
  rw [← hLdef] at hcrit hcon
  have hL : Real.log 3 ≤ L := by
    rw [hLdef]; exact Real.log_le_log (by norm_num) hD
  have hL' : 1.0985 ≤ L := by have := Real.log_three_gt_d9; linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 4 * L + 2.5 * n + 5 := ⟨_, rfl⟩
  rw [← hsdef] at hcon
  have hs0 : 14.394 ≤ s := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = s ^ 2 := ⟨_, rfl⟩
  rw [← hxdef] at hcon
  have hx2 : 2 ≤ x := by rw [hxdef]; nlinarith
  have hx1 : 1 < x := by linarith
  have hx1' : 1 ≤ x := hx1.le
  have hx0 : 0 < x := by linarith
  have hsqrt : Real.sqrt x = s := by rw [hxdef]; exact Real.sqrt_sq (by linarith)
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = Real.log x := ⟨_, rfl⟩
  have hys : y = 2 * Real.log s := by
    rw [hydef, hxdef, Real.log_pow]; push_cast; ring
  have hy0 : 0 ≤ y := by rw [hydef]; exact Real.log_nonneg hx1'
  have he0 : 0 ≤ y / Real.exp 1 := div_nonneg hy0 (Real.exp_pos 1).le
  -- the prime-power side
  have hFG : ∀ i, ℓ i * Real.log (t i) * bsKer x (t i)
      ≤ y / Real.exp 1 * (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0) := by
    intro i
    by_cases hi : t i ≤ x
    · have hng : ¬ good i := fun hg => absurd (hcon i hg) (not_lt.mpr hi)
      have h := hKsup x (t i) (ht i) hi
      rw [← hydef] at h
      rw [ite_eq_left ⟨hi, hng⟩]
      calc ℓ i * Real.log (t i) * bsKer x (t i)
          = ℓ i * (Real.log (t i) * bsKer x (t i)) := by ring
        _ ≤ ℓ i * (y / Real.exp 1) := mul_le_mul_of_nonneg_left h (hℓ i)
        _ = y / Real.exp 1 * ℓ i := by ring
    · have hk : bsKer x (t i) = 0 := by unfold bsKer; rw [ite_eq_right hi]
      rw [hk, ite_eq_right (fun h => hi h.1)]; simp
  have hFsum : Summable (fun i => ℓ i * Real.log (t i) * bsKer x (t i)) := by
    apply summable_of_ne_finset_zero (s := (hfin x).toFinset)
    intro i hi
    have hi' : ¬ t i ≤ x := by simpa using hi
    have hk : bsKer x (t i) = 0 := by unfold bsKer; rw [ite_eq_right hi']
    rw [hk]; simp
  have hGsum : Summable (fun i => @ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0) := by
    apply summable_of_ne_finset_zero (s := (hfin x).toFinset)
    intro i hi
    have hi' : ¬ t i ≤ x := by simpa using hi
    rw [ite_eq_right (fun h => hi' h.1)]
  have hS : ∑' i, ℓ i * Real.log (t i) * bsKer x (t i)
      ≤ y / Real.exp 1 * ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0) := by
    rw [← hGsum.tsum_mul_left]
    exact hFsum.tsum_le_tsum hFG (hGsum.mul_left _)
  have hG := hbad x hx2
  rw [← hLdef, ← hydef, hsqrt] at hG
  have hyG : y / Real.exp 1 * ∑' i, (@ite ℝ (t i ≤ x ∧ ¬ good i) (dec2 x i) (ℓ i) 0)
      ≤ y / Real.exp 1 * (y * L / Real.log 2 + 2 * n * s) :=
    mul_le_mul_of_nonneg_left hG he0
  -- the zero side
  obtain ⟨hsum, heq⟩ := hEF x hx1
  have hre := congrArg Complex.re heq
  rw [Complex.ofReal_re, Complex.sub_re, Complex.add_re] at hre
  have hSre : HasSum (fun ρ : ℂ => ((m ρ : ℂ) * bsInt x ρ).re)
      (∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ).re := Complex.hasSum_re hsum.hasSum
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (s + 1 / x) * (y + 4 / 3) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    have : 0 ≤ s := by linarith
    positivity
  obtain ⟨crit, hcritdef⟩ : ∃ crit : ℂ → ℝ,
      crit = fun ρ : ℂ => @ite ℝ (ρ.re = 1 / 2) (dec1 ρ) (m ρ / ‖ρ + 1‖ ^ 2) 0 := ⟨_, rfl⟩
  rw [← hcritdef] at hcritsum hcrit
  have hcr0 : ∀ ρ, 0 ≤ crit ρ := by
    intro ρ
    have hce : crit ρ = @ite ℝ (ρ.re = 1 / 2) (dec1 ρ) (m ρ / ‖ρ + 1‖ ^ 2) 0 := by
      rw [hcritdef]
    rw [hce]
    by_cases hρ : ρ.re = 1 / 2
    · rw [ite_eq_left hρ]; exact div_nonneg (hm ρ) (by positivity)
    · rw [ite_eq_right hρ]
  have hCs0 : 0 ≤ ∑' ρ : ℂ, crit ρ := tsum_nonneg hcr0
  have hinj : Function.Injective (fun k : ℕ => -(k : ℂ)) := by
    intro a b hab
    exact_mod_cast neg_injective hab
  obtain ⟨Tc, hTcdef⟩ : ∃ Tc : ℝ,
      Tc = y + y ^ 3 / (6 * x) + Real.pi ^ 2 / 6 * (y / x) := ⟨_, rfl⟩
  obtain ⟨Tr, hTrdef⟩ : ∃ Tr : ℝ, Tr = y + Real.pi ^ 2 / 6 * (y / x) := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : ℂ → ℝ, h = Function.extend (fun k : ℕ => -(k : ℂ))
      (fun k : ℕ => r₂ * FI3A.trivC x y k + r₁ * trivR x y k) 0 := ⟨_, rfl⟩
  have hc0 := FI3A.trivC_nonneg x y hx0 hy0
  have hR0 := trivR_nonneg x y hx0 hy0
  have hh0 : ∀ ρ, 0 ≤ h ρ := by
    intro ρ
    rw [hhdef]
    by_cases hex : ∃ k : ℕ, (fun k : ℕ => -(k : ℂ)) k = ρ
    · obtain ⟨k, rfl⟩ := hex
      rw [hinj.extend_apply]
      exact add_nonneg (mul_nonneg hr₂ (hc0 k)) (mul_nonneg hr₁ (hR0 k))
    · rw [Function.extend_apply' _ _ _ hex]; simp
  have hhk : ∀ k : ℕ, h (-(k : ℂ)) = r₂ * FI3A.trivC x y k + r₁ * trivR x y k := by
    intro k
    rw [hhdef]
    exact hinj.extend_apply _ _ k
  have hhsum : HasSum h (r₂ * Tc + r₁ * Tr) := by
    rw [hhdef, hTcdef, hTrdef]
    exact (hasSum_extend_zero hinj).mpr
      (((FI3A.hasSum_trivC x y).mul_left r₂).add ((hasSum_trivR x y).mul_left r₁))
  have hgsum : HasSum (fun ρ : ℂ => A * crit ρ + h ρ)
      (A * (∑' ρ : ℂ, crit ρ) + (r₂ * Tc + r₁ * Tr)) :=
    (hcritsum.hasSum.mul_left A).add hhsum
  have hkey : ∀ k : ℕ, (bsInt x (-(k : ℂ))).re ≤ FI3A.trivC x y k := by
    intro k
    match k with
    | 0 =>
      have h1 := hK0 x hx1'
      rw [← hydef] at h1
      simpa [FI3A.trivC] using h1
    | 1 =>
      have h1 := hKm1 x hx1' (-1) le_rfl
      rw [← hydef] at h1
      simpa [FI3A.trivC] using h1
    | (k + 2) =>
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 := hKneg x hx1' (-((k : ℝ) + 2)) (by linarith)
      rw [← hydef] at h1
      have e1 : ((-((k : ℝ) + 2) : ℝ) : ℂ) = -(((k + 2 : ℕ) : ℕ) : ℂ) := by
        push_cast; ring
      have e2 : (-((k : ℝ) + 2) + 1) ^ 2 = ((k : ℝ) + 1) ^ 2 := by ring
      rw [e1, e2] at h1
      exact h1
  have htk : ∀ k : ℕ, m (-(k : ℂ)) * (bsInt x (-(k : ℂ))).re
      ≤ r₂ * FI3A.trivC x y k + r₁ * trivR x y k := by
    intro k
    have hreal := (hKreal x hx1' (-(k : ℝ))).2
    have hc : ((-(k : ℝ) : ℝ) : ℂ) = -(k : ℂ) := by push_cast; rfl
    rw [hc] at hreal
    have hmk := htriv k
    by_cases hk1 : k = 1
    · have hne : ¬ Even k := by rw [hk1]; exact Nat.not_even_one
      rw [ite_eq_right hne, add_zero] at hmk
      have hR := mul_nonneg hr₁ (hR0 k)
      calc m (-(k : ℂ)) * (bsInt x (-(k : ℂ))).re
          ≤ r₂ * (bsInt x (-(k : ℂ))).re := mul_le_mul_of_nonneg_right hmk hreal
        _ ≤ r₂ * FI3A.trivC x y k := mul_le_mul_of_nonneg_left (hkey k) hr₂
        _ ≤ r₂ * FI3A.trivC x y k + r₁ * trivR x y k := by linarith
    · have hmk' : m (-(k : ℂ)) ≤ r₂ + r₁ := by
        by_cases he : Even k
        · rw [ite_eq_left he] at hmk; exact hmk
        · rw [ite_eq_right he] at hmk; linarith
      calc m (-(k : ℂ)) * (bsInt x (-(k : ℂ))).re
          ≤ (r₂ + r₁) * (bsInt x (-(k : ℂ))).re := mul_le_mul_of_nonneg_right hmk' hreal
        _ ≤ (r₂ + r₁) * FI3A.trivC x y k :=
            mul_le_mul_of_nonneg_left (hkey k) (by linarith)
        _ = r₂ * FI3A.trivC x y k + r₁ * trivR x y k := by
            rw [← trivC_eq_trivR x y k hk1]; ring
  have hpt : ∀ ρ : ℂ, ((m ρ : ℂ) * bsInt x ρ).re ≤ A * crit ρ + h ρ := by
    intro ρ
    rw [Complex.re_ofReal_mul]
    have hAc : 0 ≤ A * crit ρ := mul_nonneg hA0 (hcr0 ρ)
    by_cases hm0 : m ρ = 0
    · rw [hm0, zero_mul]
      linarith [hh0 ρ]
    rcases hzeros ρ hm0 with hρ | ⟨k, rfl⟩
    · have h1 := hKcrit x hx1' ρ hρ
      rw [hsqrt, ← hydef, ← hAdef] at h1
      have h2 : (bsInt x ρ).re ≤ A / ‖ρ + 1‖ ^ 2 := (Complex.re_le_norm _).trans h1
      have hce : crit ρ = m ρ / ‖ρ + 1‖ ^ 2 := by rw [hcritdef]; exact ite_eq_left hρ
      calc m ρ * (bsInt x ρ).re ≤ m ρ * (A / ‖ρ + 1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (hm ρ)
        _ = A * crit ρ := by rw [hce]; ring
        _ ≤ A * crit ρ + h ρ := by linarith [hh0 ρ]
    · have h1 := htk k
      rw [hhk k]
      linarith
  have hZ : (∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ).re
      ≤ A * (∑' ρ : ℂ, crit ρ) + (r₂ * Tc + r₁ * Tr) :=
    hasSum_le hpt hSre hgsum
  have hk1 := (hK1 x hx1').2
  rw [← hydef] at hk1
  have hk0 : 0 ≤ (bsInt x 0).re := by simpa using (hKreal x hx1' 0).2
  -- reduction to the totally complex numerical inequality
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = (1 - Real.log 2) / 3 := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by
    have := Real.log_two_lt_d9
    rw [hΔdef]; linarith
  have hkap := kappa_real_eq
  rw [← hΔdef] at hkap
  have hC' : (∑' ρ : ℂ, crit ρ) + Δ * r₁
      ≤ 1 + L / 3 - (Real.log (2 * Real.pi) - 1 / 2) / 3 * n := by
    rw [hkap] at hcrit
    rw [hnr]
    linarith
  have hC'0 : 0 ≤ (∑' ρ : ℂ, crit ρ) + Δ * r₁ := add_nonneg hCs0 (mul_nonneg hΔ0 hr₁)
  have hfinal := FI3A.final_ineq_bs L n s y ((∑' ρ : ℂ, crit ρ) + Δ * r₁) hL hn2 hsdef hys
    hC'0 hC'
  have hrt := real_triv_le r₁ s y hr₁ (by linarith) hy0
  rw [← hxdef, ← hAdef, ← hTcdef] at hfinal
  rw [← hxdef, ← hAdef, ← hTcdef, ← hTrdef, ← hΔdef] at hrt
  have e1 : A * ((∑' ρ : ℂ, crit ρ) + Δ * r₁) = A * (∑' ρ : ℂ, crit ρ) + Δ * r₁ * A := by ring
  have e2 : n / 2 * Tc = r₂ * Tc + r₁ / 2 * Tc := by rw [hnr]; ring
  rw [e1, e2] at hfinal
  linarith

open Classical in
/-- **Final inequality with the Bach–Sorenson constants, general signature**: from the explicit
formula for the kernel bsKer, the kernel bounds, the bound for the sum over the critical zeros
and the bound for the bad prime powers, there is a good index i with
t i ≤ (4 * log D + 2.5 * n + 5) ^ 2.  Here r₁, r₂ are the numbers of real and complex places
(n = r₁ + 2 r₂) and the trivial zero at -k has multiplicity at most r₂ + (r₁ if k is even). -/
theorem exists_good_le_bs_gen {ι : Type*} (t ℓ : ι → ℝ) (good : ι → Prop) (m : ℂ → ℝ)
    (D n r₁ r₂ : ℝ)
    (hD : 3 ≤ D) (hn2 : 2 ≤ n) (hn : n ≤ 2 * Real.log D)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hnr : n = r₁ + 2 * r₂)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hm : ∀ ρ, 0 ≤ m ρ)
    (hfin : ∀ x : ℝ, {i | t i ≤ x}.Finite)
    (hzeros : ∀ ρ, m ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ))
    (htriv : ∀ k : ℕ, m (-(k : ℂ)) ≤ r₂ + (if Even k then r₁ else 0))
    (hcritsum : Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then m ρ / ‖ρ + 1‖ ^ 2 else 0))
    (hcrit : ∑' ρ : ℂ, (if ρ.re = 1 / 2 then m ρ / ‖ρ + 1‖ ^ 2 else 0)
        ≤ 1 + Real.log D / 3 - ((Real.log Real.pi + 1 / 2) / 3 * r₁
            + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * r₂))
    (hEF : ∀ x : ℝ, 1 < x →
        Summable (fun ρ : ℂ ↦ (m ρ : ℂ) * bsInt x ρ) ∧
        ((∑' i, (ℓ i * Real.log (t i)) * bsKer x (t i) : ℝ) : ℂ) =
          bsInt x 1 + bsInt x 0 - ∑' ρ : ℂ, (m ρ : ℂ) * bsInt x ρ)
    (hK1 : ∀ x : ℝ, 1 ≤ x → (bsInt x 1).im = 0 ∧ x * (Real.log x - 1) / 4 ≤ (bsInt x 1).re)
    (hKreal : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, (bsInt x (ω : ℂ)).im = 0 ∧ 0 ≤ (bsInt x (ω : ℂ)).re)
    (hK0 : ∀ x : ℝ, 1 ≤ x → (bsInt x 0).re ≤ Real.log x)
    (hKm1 : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω ≤ -1 → (bsInt x (ω : ℂ)).re ≤ Real.log x ^ 3 / (6 * x))
    (hKneg : ∀ x : ℝ, 1 ≤ x → ∀ ω : ℝ, ω < -1 →
        (bsInt x (ω : ℂ)).re ≤ Real.log x / (x * (ω + 1) ^ 2))
    (hKcrit : ∀ x : ℝ, 1 ≤ x → ∀ ρ : ℂ, ρ.re = 1 / 2 →
        ‖bsInt x ρ‖ ≤ (Real.sqrt x + 1 / x) * (Real.log x + 4 / 3) / ‖ρ + 1‖ ^ 2)
    (hKsup : ∀ x u : ℝ, 1 ≤ u → u ≤ x → Real.log u * bsKer x u ≤ Real.log x / Real.exp 1)
    (hbad : ∀ x : ℝ, 2 ≤ x → ∑' i, (if t i ≤ x ∧ ¬ good i then ℓ i else 0)
        ≤ Real.log x * Real.log D / Real.log 2 + 2 * n * Real.sqrt x) :
    ∃ i, good i ∧ t i ≤ (4 * Real.log D + 2.5 * n + 5) ^ 2 :=
  exists_good_le_bs_gen_of_dec t ℓ good m D n r₁ r₂ (fun _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ => inferInstance)
    hD hn2 hn hr₁ hr₂ hnr ht hℓ hm hfin hzeros htriv hcritsum hcrit hEF hK1 hKreal hK0 hKm1
    hKneg hKcrit hKsup hbad

end Chebotarev.FI3G

#print axioms Chebotarev.FI3G.exists_good_le_bs_gen
#print axioms Chebotarev.FI3G.exists_good_le_bs_gen_of_dec
