/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.ZeroStructureA

/-!
# Zero structure, sharper version for the Bach–Sorenson kernel

Same abstract glue as `Chebotarev.ZSA.zero_structure_gen`, but keeping track of
* the exact multiplicity `r` of the trivial zeros `-k` of `G s = s * H s`,
* the comparison `zmult H ≤ zmult G`,
* the sum over the critical-line zeros of `m_ρ / |ρ + 1|²`, with the constant
  `Re Γ_ℂ'/Γ_ℂ(2) ≤ cΓ` left as a parameter.
-/

open Chebotarev Chebotarev.ZSA
open scoped Topology

namespace Chebotarev.ZS3

noncomputable section

/-- `(Γ s)⁻¹ = (∏_{j<n} (s + j)) · (Γ (s + n))⁻¹`, valid for all `s`. -/
lemma Gamma_inv_prod (n : ℕ) (s : ℂ) :
    (Complex.Gamma s)⁻¹ =
      (∏ j ∈ Finset.range n, (s + (j : ℂ))) * (Complex.Gamma (s + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : s + ((n + 1 : ℕ) : ℂ) = s + n + 1 := by push_cast; ring
    rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + n),
      Finset.prod_range_succ, e]
    ring

lemma differentiable_prod_shift (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ∏ j ∈ Finset.range k, (s + (j : ℂ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul (by fun_prop)

/-- `1/Γ_ℂ` has a simple zero at each `-k`. -/
lemma analyticOrderAt_Gammaℂ_inv (k : ℕ) :
    analyticOrderAt (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) (-(k : ℂ)) = 1 := by
  have hf : AnalyticAt ℂ (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) (-(k : ℂ)) :=
    Complex.differentiable_Gammaℂ_inv.analyticAt _
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hc : ∀ s : ℂ, (2 * (2 * (Real.pi : ℂ)) ^ (-s)) ≠ 0 := fun s ↦
    mul_ne_zero two_ne_zero
      (by rw [Complex.cpow_def_of_ne_zero h2π]; exact Complex.exp_ne_zero _)
  obtain ⟨g, hgdef⟩ : ∃ g : ℂ → ℂ, ∀ s, g s = (2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹ *
      ((∏ j ∈ Finset.range k, (s + (j : ℂ))) * (Complex.Gamma (s + k + 1))⁻¹) :=
    ⟨_, fun _ ↦ rfl⟩
  have hg : Differentiable ℂ g := by
    have h1 : Differentiable ℂ (fun s : ℂ ↦ (2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹) :=
      Differentiable.inv ((differentiable_const _).mul
        (Differentiable.const_cpow (by fun_prop) (Or.inl h2π))) hc
    have h3 : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma (s + k + 1))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp (by fun_prop)
    have e : g = fun s ↦ (2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹ *
        ((∏ j ∈ Finset.range k, (s + (j : ℂ))) * (Complex.Gamma (s + k + 1))⁻¹) :=
      funext hgdef
    rw [e]
    exact h1.mul ((differentiable_prod_shift k).mul h3)
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := by simp
  rw [h1, hf.analyticOrderAt_eq_natCast]
  refine ⟨g, hg.analyticAt _, ?_, Filter.Eventually.of_forall fun s ↦ ?_⟩
  · rw [hgdef]
    refine mul_ne_zero (inv_ne_zero (hc _)) (mul_ne_zero ?_ ?_)
    · rw [Finset.prod_ne_zero_iff]
      intro j hj h
      have hjk : j < k := Finset.mem_range.mp hj
      have h' : (j : ℂ) = (k : ℂ) := by linear_combination h
      exact hjk.ne (by exact_mod_cast h')
    · have e : -(k : ℂ) + k + 1 = 1 := by ring
      rw [e, Complex.Gamma_one]
      simp
  · have e : s + ((k + 1 : ℕ) : ℂ) = s + k + 1 := by push_cast; ring
    rw [Complex.Gammaℂ_def, mul_inv, Gamma_inv_prod (k + 1) s, Finset.prod_range_succ, e,
      hgdef]
    simp only [smul_eq_mul, pow_one, sub_neg_eq_add]
    ring

/-- The weight `W` has a zero of order exactly `r` at each `-k`. -/
lemma analyticOrderAt_W_neg_nat {D : ℝ} (hD : 1 ≤ D) (r k : ℕ) :
    analyticOrderAt (W D r) (-(k : ℂ)) = r := by
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < D).ne'
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (D : ℂ) ^ (-s / 2)) :=
    Differentiable.const_cpow (by fun_prop) (Or.inl hDc)
  have h2 : AnalyticAt ℂ (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) (-(k : ℂ)) :=
    Complex.differentiable_Gammaℂ_inv.analyticAt _
  have e : W D r =
      (fun s : ℂ ↦ (D : ℂ) ^ (-s / 2)) * (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) ^ r := rfl
  rw [e, analyticOrderAt_mul (h1.analyticAt _) (h2.pow r), analyticOrderAt_pow h2,
    analyticOrderAt_Gammaℂ_inv, (h1.analyticAt _).analyticOrderAt_eq_zero.mpr (Dpow_ne_zero hD _)]
  simp

/-- On the critical line, `|ρ + 1| = |2 - ρ|`. -/
lemma norm_add_one_eq {ρ : ℂ} (hre : ρ.re = 1 / 2) : ‖ρ + 1‖ = ‖(2 : ℂ) - ρ‖ := by
  have e : (2 : ℂ) - ρ = (starRingEnd ℂ) (ρ + 1) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.re_ofNat, Complex.conj_re, Complex.add_re,
        Complex.one_re]
      linarith
    · simp
  rw [e, Complex.norm_conj]

open Classical in
/-- Sharper zero structure for `G s = s * H s`: exact multiplicity `r` at the trivial zeros,
and the critical-line zero sum `∑ m_ρ / |ρ + 1|²` with `Re Γ_ℂ'/Γ_ℂ(2) ≤ cΓ` as a parameter. -/
theorem zero_structure_bs
    (H E Z : ℂ → ℂ) (D : ℝ) (r : ℕ) {ι : Type*} (t ℓ w : ι → ℝ)
    (hD : 1 ≤ D)
    (hH : Differentiable ℂ H) (hE : Differentiable ℂ E) (hsymm : ∀ s, E (1 - s) = E s)
    (Gr : (ℂ → ℂ) → Prop) (hGrE : Gr E) (hGrG : Gr (fun s ↦ s * H s))
    (hrel : ∀ s : ℂ, s * H s = E s * (D : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → H ρ ≠ 0)
    (hZ : ∀ s : ℂ, 1 < s.re → H s = (s - 1) * Z s)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hw : ∀ i, 0 ≤ w i)
    (hsumℓ : ∀ σ : ℝ, 1 < σ → Summable (fun i ↦ ℓ i * t i ^ (-σ)))
    (hsumw : ∀ σ : ℝ, 1 < σ → Summable (fun i ↦ w i * t i ^ (-σ)))
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv Z s = -∑' i, (ℓ i : ℂ) * (t i : ℂ) ^ (-s))
    (hlog2 : ∀ s : ℂ, 1 < s.re →
      deriv (logDeriv Z) s = ∑' i, (w i : ℂ) * (t i : ℂ) ^ (-s))
    (cΓ : ℝ) (hΓ2 : (logDeriv Complex.Gammaℂ 2).re ≤ cΓ)
    (HL : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ z, f z ≠ 0) → Gr f →
        Summable (fun ρ : ℂ ↦ (zmult f ρ : ℝ) / (1 + ‖ρ‖) ^ 2) ∧
        ∀ z, f z ≠ 0 →
          HasSum (fun ρ : ℂ ↦ (zmult f ρ : ℂ) / (z - ρ) ^ 2) (-deriv (logDeriv f) z))
    (LDS : ∀ F : ℂ → ℂ, Differentiable ℂ F → (∃ z, F z ≠ 0) → (∀ s, F (1 - s) = F s) →
        Summable (fun ρ : ℂ ↦ (zmult F ρ : ℝ) / (1 + ‖ρ‖) ^ 2) →
        (∀ z, F z ≠ 0 →
          HasSum (fun ρ : ℂ ↦ (zmult F ρ : ℂ) / (z - ρ) ^ 2) (-deriv (logDeriv F) z)) →
        (∀ ρ, F ρ = 0 → ρ.re = 1 / 2) → ∀ σ : ℝ, 1 / 2 < σ →
        HasSum (fun ρ : ℂ ↦ (zmult F ρ : ℝ) / ‖(σ : ℂ) - ρ‖ ^ 2)
          ((logDeriv F σ).re / (σ - 1 / 2))) :
    let G : ℂ → ℂ := fun s ↦ s * H s
    (∀ ρ, G ρ = 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ)) ∧
    Summable (fun ρ : ℂ ↦ (zmult G ρ : ℝ) / (1 + ‖ρ‖) ^ 2) ∧
    (∀ s : ℂ, 1 < s.re → HasSum (fun ρ : ℂ ↦ (zmult G ρ : ℂ) / (s - ρ) ^ 2)
        (1 / s ^ 2 + 1 / (s - 1) ^ 2 - ∑' i, (w i : ℂ) * (t i : ℂ) ^ (-s))) ∧
    (∀ k : ℕ, zmult G (-(k : ℂ)) = r) ∧
    (∀ ρ : ℂ, zmult H ρ ≤ zmult G ρ) ∧
    Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then (zmult G ρ : ℝ) / ‖ρ + 1‖ ^ 2 else 0) ∧
    ∑' ρ : ℂ, (if ρ.re = 1 / 2 then (zmult G ρ : ℝ) / ‖ρ + 1‖ ^ 2 else 0)
      ≤ 1 + Real.log D / 3 + 2 * r / 3 * cΓ := by
  intro G
  have hGH : G = fun s ↦ s * H s := rfl
  clear_value G
  have hGW : G = fun s ↦ E s * W D r s := by
    funext s; rw [hGH]; simp only [W]; rw [hrel s, mul_assoc]
  have hW : Differentiable ℂ (W D r) := differentiable_W hD r
  have hG : Differentiable ℂ G := by rw [hGW]; exact hE.mul hW
  -- nonvanishing to the right of the critical line
  have hGne : ∀ s : ℂ, 1 / 2 < s.re → G s ≠ 0 := by
    intro s hs
    rw [hGH]
    refine mul_ne_zero ?_ (hGRH s hs)
    rintro rfl
    norm_num at hs
  have hEne : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0 := by
    intro s hs h
    apply hGne s hs
    rw [hGW]; simp [h]
  have hEline : ∀ ρ, E ρ = 0 → ρ.re = 1 / 2 := by
    intro ρ hρ
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine hEne (1 - ρ) ?_ ((hsymm ρ).trans hρ)
      rw [Complex.sub_re, Complex.one_re]; linarith
    · exact hEne ρ h hρ
  -- (1) location of zeros of G
  have hzeros : ∀ ρ, G ρ = 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ) := by
    intro ρ hρ
    by_cases hk : ∃ k : ℕ, ρ = -(k : ℂ)
    · exact Or.inr hk
    · left
      have hWρ := W_ne_zero hD r (fun k hk' ↦ hk ⟨k, hk'⟩)
      rw [hGW] at hρ
      exact hEline ρ ((mul_eq_zero.mp hρ).resolve_right hWρ)
  have hE2 : E 2 ≠ 0 := hEne 2 (by norm_num)
  have hG2 : G 2 ≠ 0 := hGne 2 (by norm_num)
  obtain ⟨hEsum, hEhs⟩ := HL E hE ⟨2, hE2⟩ hGrE
  obtain ⟨hGsum, hGhs⟩ := HL G hG ⟨2, hG2⟩ (hGH ▸ hGrG)
  -- (3) the explicit second logarithmic derivative on Re s > 1
  have hB := logDeriv_G_local hH (fun s hs ↦ hGRH s (by linarith)) hZ
  rw [← hGH] at hB
  have h3 : ∀ s : ℂ, 1 < s.re → HasSum (fun ρ : ℂ ↦ (zmult G ρ : ℂ) / (s - ρ) ^ 2)
      (1 / s ^ 2 + 1 / (s - 1) ^ 2 - ∑' i, (w i : ℂ) * (t i : ℂ) ^ (-s)) := by
    intro s hs
    have h := hGhs s (hGne s (by linarith))
    rw [hB.2 s hs, hlog2 s hs] at h
    convert h using 1; ring
  have hGW' : G = E * W D r := hGW
  -- (4) multiplicity exactly r at the trivial zeros
  have h4 : ∀ k : ℕ, zmult G (-(k : ℂ)) = r := by
    intro k
    have hEk : E (-(k : ℂ)) ≠ 0 := by
      have h := hsymm (1 + (k : ℂ))
      have e : (1 : ℂ) - (1 + k) = -(k : ℂ) := by ring
      rw [e] at h
      rw [h]
      refine hEne _ ?_
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    unfold zmult
    rw [hGW', analyticOrderAt_mul (hE.analyticAt _) (hW.analyticAt _),
      (hE.analyticAt _).analyticOrderAt_eq_zero.mpr hEk, analyticOrderAt_W_neg_nat hD, zero_add]
    simp
  -- (5) multiplicities of H are dominated by those of G
  have h5 : ∀ ρ : ℂ, zmult H ρ ≤ zmult G ρ := by
    intro ρ
    unfold zmult
    have hGtop : analyticOrderAt G ρ ≠ ⊤ := by
      rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero ρ (fun z ↦ hG.analyticAt z)]
      intro h0
      apply hG2
      rw [h0]; rfl
    have e : G = (fun s : ℂ ↦ s) * H := hGH
    have hle : analyticOrderAt H ρ ≤ analyticOrderAt G ρ := by
      have hid : AnalyticAt ℂ (fun s : ℂ ↦ s) ρ := analyticAt_id
      rw [e, analyticOrderAt_mul hid (hH.analyticAt ρ)]
      exact le_add_self
    exact ENat.toNat_le_toNat hle hGtop
  -- the real Dirichlet sum at s = 2
  set Sℓ : ℝ := ∑' i, ℓ i * t i ^ (-(2 : ℝ)) with hSℓ
  have hSℓ0 : 0 ≤ Sℓ := tsum_real_nonneg ℓ t hℓ ht
  -- logDeriv E at 2
  have hW2 : W D r 2 ≠ 0 := W_ne_zero hD r two_ne_neg_nat
  have hLG : logDeriv G 2 = logDeriv E 2 + logDeriv (W D r) 2 := by
    rw [hGW']; exact logDeriv_mul 2 hE2 hW2 (hE 2) (hW 2)
  have hLG2 : logDeriv G 2 = ((3 / 2 - Sℓ : ℝ) : ℂ) := by
    rw [hB.1 2 (by norm_num), hlog 2 (by norm_num), tsum_real ℓ t ht, ← hSℓ]
    push_cast; ring
  have hreE : (logDeriv E 2).re =
      (3 / 2 - Sℓ) + Real.log D / 2 + r * (logDeriv Complex.Gammaℂ 2).re := by
    have h := congrArg Complex.re hLG
    rw [hLG2, Complex.ofReal_re, Complex.add_re, logDeriv_W_two_re hD r] at h
    linarith
  have hrΓ : (r : ℝ) * (logDeriv Complex.Gammaℂ 2).re ≤ r * cΓ :=
    mul_le_mul_of_nonneg_left hΓ2 (Nat.cast_nonneg r)
  -- LDS for E at σ = 2
  have hLDS := LDS E hE ⟨2, hE2⟩ hsymm hEsum hEhs hEline 2 (by norm_num)
  simp only [Complex.ofReal_ofNat] at hLDS
  -- (6), (7): the critical-line sum is the full zero sum of E at σ = 2
  have hfeq : (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then (zmult G ρ : ℝ) / ‖ρ + 1‖ ^ 2 else 0) =
      fun ρ : ℂ ↦ (zmult E ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2 := by
    funext ρ
    split_ifs with hre
    · have hk : ∀ k : ℕ, ρ ≠ -(k : ℂ) := by
        intro k hk
        rw [hk] at hre
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hWρ : W D r ρ ≠ 0 := W_ne_zero hD r hk
      have hm : zmult G ρ = zmult E ρ := by
        rw [hGW]; exact zmult_mul_of_ne_zero hE hW hWρ
      rw [hm, norm_add_one_eq hre]
    · have hEρ : E ρ ≠ 0 := fun h ↦ hre (hEline ρ h)
      rw [zmult_eq_zero hE hEρ]
      simp
  refine ⟨hzeros, hGsum, h3, h4, h5, ?_, ?_⟩
  · rw [hfeq]; exact hLDS.summable
  · rw [hfeq, hLDS.tsum_eq, div_le_iff₀ (by norm_num)]
    linarith

end

end Chebotarev.ZS3

#print axioms Chebotarev.ZS3.zero_structure_bs
