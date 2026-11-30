/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.ZeroStructureA
import Chebotarev.ZeroStructure3

/-!
# Zero structure for general signature

Generalisation of `Chebotarev.ZS3.zero_structure_bs` to the weight
`D^(-s/2) · Γ_ℝ(s)^(-r₁) · Γ_ℂ(s)^(-r₂)` (a field with `r₁` real and `r₂` complex places):
* the trivial zero of `G s = s * H s` at `-k` has multiplicity `r₂ + (r₁ if k even else 0)`,
* the critical-line zero sum `∑ m_ρ / |ρ + 1|²` is at most
  `1 + log D / 3 + 2/3 (r₁ cR + r₂ cC)` where `Re Γ_ℝ'/Γ_ℝ(2) ≤ cR`, `Re Γ_ℂ'/Γ_ℂ(2) ≤ cC`.

The `Γ_ℝ` facts needed (nonvanishing, zero orders of `1/Γ_ℝ`, `logDeriv`) are proved locally.
-/

open Chebotarev Chebotarev.ZSA Chebotarev.ZS3
open scoped Topology

namespace Chebotarev.ZS3GA

noncomputable section

/-- The entire weight `W(s) = D^(-s/2) · (Γ_ℝ(s)⁻¹)^r₁ · (Γ_ℂ(s)⁻¹)^r₂`. -/
def Wg (D : ℝ) (r₁ r₂ : ℕ) : ℂ → ℂ :=
  fun s ↦ (D : ℂ) ^ (-s / 2) * ((Complex.Gammaℝ s)⁻¹) ^ r₁ * ((Complex.Gammaℂ s)⁻¹) ^ r₂

/-! ### `Γ_ℝ` facts -/

lemma Gammaℝ_ne_zero' {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) : Complex.Gammaℝ s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
  exact hs (2 * n) (by rw [hn]; push_cast; ring)

/-- `1/Γ_ℝ` has a simple zero at `-k` for `k` even and does not vanish at `-k` for `k` odd. -/
lemma analyticOrderAt_Gammaℝ_inv (k : ℕ) :
    analyticOrderAt (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) (-(k : ℂ)) = if Even k then 1 else 0 := by
  have hR : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) :=
    Complex.differentiable_Gammaℝ_inv
  split_ifs with hk
  · have hR1 : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gammaℝ (s + 1))⁻¹) :=
      hR.comp (f := fun s : ℂ ↦ s + 1) (by fun_prop)
    have hne : Complex.Gammaℝ (-(k : ℂ) + 1) ≠ 0 := by
      intro h
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
      obtain ⟨m, rfl⟩ := hk
      push_cast at hn
      have h1 : ((m + m : ℕ) : ℂ) = ((2 * n + 1 : ℕ) : ℂ) := by
        push_cast; linear_combination -hn
      have h2 : m + m = 2 * n + 1 := by exact_mod_cast h1
      omega
    have e : (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) =
        (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) * (fun s : ℂ ↦ (Complex.Gammaℝ (s + 1))⁻¹) := by
      funext s
      simp only [Pi.mul_apply]
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    have h := ZS3.analyticOrderAt_Gammaℂ_inv k
    rw [e, analyticOrderAt_mul (hR.analyticAt _) (hR1.analyticAt _),
      (hR1.analyticAt _).analyticOrderAt_eq_zero.mpr (inv_ne_zero hne), add_zero] at h
    exact h
  · have hne : Complex.Gammaℝ (-(k : ℂ)) ≠ 0 := by
      intro h
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
      apply hk
      have h1 : (k : ℂ) = ((2 * n : ℕ) : ℂ) := by
        push_cast; linear_combination -hn
      have h2 : k = 2 * n := by exact_mod_cast h1
      exact ⟨n, by omega⟩
    exact (hR.analyticAt _).analyticOrderAt_eq_zero.mpr (inv_ne_zero hne)

lemma logDeriv_Gammaℝ_inv_two :
    logDeriv (fun s ↦ (Complex.Gammaℝ s)⁻¹) 2 = -logDeriv Complex.Gammaℝ 2 := by
  have hne : (Complex.Gammaℝ 2)⁻¹ ≠ 0 := inv_ne_zero (Gammaℝ_ne_zero' two_ne_neg_nat)
  have e : Complex.Gammaℝ = (fun x : ℂ ↦ x⁻¹) ∘ (fun s ↦ (Complex.Gammaℝ s)⁻¹) := by
    funext s; simp
  have h := logDeriv_comp (f := fun x : ℂ ↦ x⁻¹) (g := fun s ↦ (Complex.Gammaℝ s)⁻¹) (x := 2)
    (differentiableAt_inv hne) (Complex.differentiable_Gammaℝ_inv 2)
  rw [← e, logDeriv_inv] at h
  rw [h, logDeriv_apply]
  field_simp

/-! ### The weight `Wg` -/

lemma Wg_eq (D : ℝ) (r₁ r₂ : ℕ) :
    Wg D r₁ r₂ = fun s ↦ W D r₂ s * ((Complex.Gammaℝ s)⁻¹) ^ r₁ := by
  funext s; simp only [Wg, W]; ring

lemma differentiable_Wg {D : ℝ} (hD : 1 ≤ D) (r₁ r₂ : ℕ) : Differentiable ℂ (Wg D r₁ r₂) := by
  rw [Wg_eq]
  exact (differentiable_W hD r₂).mul (Complex.differentiable_Gammaℝ_inv.pow r₁)

lemma Wg_ne_zero {D : ℝ} (hD : 1 ≤ D) (r₁ r₂ : ℕ) {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    Wg D r₁ r₂ s ≠ 0 := by
  rw [Wg_eq]
  exact mul_ne_zero (W_ne_zero hD r₂ hs) (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero' hs)))

/-- The weight `Wg` has a zero of order exactly `r₂ + (r₁ if k even else 0)` at `-k`. -/
lemma analyticOrderAt_Wg_neg_nat {D : ℝ} (hD : 1 ≤ D) (r₁ r₂ k : ℕ) :
    analyticOrderAt (Wg D r₁ r₂) (-(k : ℂ)) = ((r₂ + if Even k then r₁ else 0 : ℕ) : ℕ∞) := by
  have hW : AnalyticAt ℂ (W D r₂) (-(k : ℂ)) := (differentiable_W hD r₂).analyticAt _
  have hR : AnalyticAt ℂ (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) (-(k : ℂ)) :=
    Complex.differentiable_Gammaℝ_inv.analyticAt _
  have e : Wg D r₁ r₂ = W D r₂ * (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) ^ r₁ := Wg_eq D r₁ r₂
  rw [e, analyticOrderAt_mul hW (hR.pow r₁), analyticOrderAt_pow hR,
    analyticOrderAt_Gammaℝ_inv, analyticOrderAt_W_neg_nat hD]
  split_ifs <;> simp

lemma logDeriv_Wg_two_re {D : ℝ} (hD : 1 ≤ D) (r₁ r₂ : ℕ) :
    (logDeriv (Wg D r₁ r₂) 2).re = -(Real.log D) / 2 - r₁ * (logDeriv Complex.Gammaℝ 2).re -
      r₂ * (logDeriv Complex.Gammaℂ 2).re := by
  have hΓ2 : Complex.Gammaℝ 2 ≠ 0 := Gammaℝ_ne_zero' two_ne_neg_nat
  have hlg : logDeriv (fun s ↦ ((Complex.Gammaℝ s)⁻¹) ^ r₁) 2 =
      r₁ * logDeriv (fun s ↦ (Complex.Gammaℝ s)⁻¹) 2 :=
    logDeriv_fun_pow (Complex.differentiable_Gammaℝ_inv 2) r₁
  have hW : logDeriv (Wg D r₁ r₂) 2 = logDeriv (W D r₂) 2 +
      logDeriv (fun s ↦ ((Complex.Gammaℝ s)⁻¹) ^ r₁) 2 := by
    rw [Wg_eq]
    exact logDeriv_mul (f := W D r₂) (g := fun s ↦ ((Complex.Gammaℝ s)⁻¹) ^ r₁) 2
      (W_ne_zero hD r₂ two_ne_neg_nat) (pow_ne_zero _ (inv_ne_zero hΓ2))
      (differentiable_W hD r₂ 2) ((Complex.differentiable_Gammaℝ_inv 2).pow r₁)
  rw [hW, Complex.add_re, logDeriv_W_two_re hD r₂, hlg, logDeriv_Gammaℝ_inv_two]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  ring

/-! ### Main theorem -/

open Classical in
/-- Zero structure for `G s = s * H s` with weight `D^(-s/2) Γ_ℝ^(-r₁) Γ_ℂ^(-r₂)`: exact
multiplicity `r₂ + (r₁ if k even)` at the trivial zeros `-k`, and the critical-line zero sum
`∑ m_ρ / |ρ + 1|²` with `Re Γ_ℝ'/Γ_ℝ(2) ≤ cR`, `Re Γ_ℂ'/Γ_ℂ(2) ≤ cC` as parameters. -/
theorem zero_structure_bs_gen
    (H E Z : ℂ → ℂ) (D : ℝ) (r₁ r₂ : ℕ) {ι : Type*} (t ℓ w : ι → ℝ)
    (hD : 1 ≤ D)
    (hH : Differentiable ℂ H) (hE : Differentiable ℂ E) (hsymm : ∀ s, E (1 - s) = E s)
    (Gr : (ℂ → ℂ) → Prop) (hGrE : Gr E) (hGrG : Gr (fun s ↦ s * H s))
    (hrel : ∀ s : ℂ, s * H s = E s * (D : ℂ) ^ (-s / 2) * ((Complex.Gammaℝ s)⁻¹) ^ r₁ *
      ((Complex.Gammaℂ s)⁻¹) ^ r₂)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → H ρ ≠ 0)
    (hZ : ∀ s : ℂ, 1 < s.re → H s = (s - 1) * Z s)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hw : ∀ i, 0 ≤ w i)
    (hsumℓ : ∀ σ : ℝ, 1 < σ → Summable (fun i ↦ ℓ i * t i ^ (-σ)))
    (hsumw : ∀ σ : ℝ, 1 < σ → Summable (fun i ↦ w i * t i ^ (-σ)))
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv Z s = -∑' i, (ℓ i : ℂ) * (t i : ℂ) ^ (-s))
    (hlog2 : ∀ s : ℂ, 1 < s.re →
      deriv (logDeriv Z) s = ∑' i, (w i : ℂ) * (t i : ℂ) ^ (-s))
    (cR cC : ℝ) (hΓR : (logDeriv Complex.Gammaℝ 2).re ≤ cR) (hΓC : (logDeriv Complex.Gammaℂ 2).re ≤ cC)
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
    (∀ k : ℕ, zmult G (-(k : ℂ)) = r₂ + if Even k then r₁ else 0) ∧
    (∀ ρ : ℂ, zmult H ρ ≤ zmult G ρ) ∧
    Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then (zmult G ρ : ℝ) / ‖ρ + 1‖ ^ 2 else 0) ∧
    ∑' ρ : ℂ, (if ρ.re = 1 / 2 then (zmult G ρ : ℝ) / ‖ρ + 1‖ ^ 2 else 0)
      ≤ 1 + Real.log D / 3 + 2 / 3 * (r₁ * cR + r₂ * cC) := by
  intro G
  have hGH : G = fun s ↦ s * H s := rfl
  clear_value G
  have hGW : G = fun s ↦ E s * Wg D r₁ r₂ s := by
    funext s; rw [hGH]; simp only [Wg]; rw [hrel s]; ring
  have hW : Differentiable ℂ (Wg D r₁ r₂) := differentiable_Wg hD r₁ r₂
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
      have hWρ := Wg_ne_zero hD r₁ r₂ (fun k hk' ↦ hk ⟨k, hk'⟩)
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
  have hGW' : G = E * Wg D r₁ r₂ := hGW
  -- (4) multiplicity at the trivial zeros
  have h4 : ∀ k : ℕ, zmult G (-(k : ℂ)) = r₂ + if Even k then r₁ else 0 := by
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
      (hE.analyticAt _).analyticOrderAt_eq_zero.mpr hEk, analyticOrderAt_Wg_neg_nat hD, zero_add]
    exact ENat.toNat_natCast _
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
  have hW2 : Wg D r₁ r₂ 2 ≠ 0 := Wg_ne_zero hD r₁ r₂ two_ne_neg_nat
  have hLG : logDeriv G 2 = logDeriv E 2 + logDeriv (Wg D r₁ r₂) 2 := by
    rw [hGW']; exact logDeriv_mul 2 hE2 hW2 (hE 2) (hW 2)
  have hLG2 : logDeriv G 2 = ((3 / 2 - Sℓ : ℝ) : ℂ) := by
    rw [hB.1 2 (by norm_num), hlog 2 (by norm_num), tsum_real ℓ t ht, ← hSℓ]
    push_cast; ring
  have hreE : (logDeriv E 2).re =
      (3 / 2 - Sℓ) + Real.log D / 2 + r₁ * (logDeriv Complex.Gammaℝ 2).re +
        r₂ * (logDeriv Complex.Gammaℂ 2).re := by
    have h := congrArg Complex.re hLG
    rw [hLG2, Complex.ofReal_re, Complex.add_re, logDeriv_Wg_two_re hD r₁ r₂] at h
    linarith
  have hrR : (r₁ : ℝ) * (logDeriv Complex.Gammaℝ 2).re ≤ r₁ * cR :=
    mul_le_mul_of_nonneg_left hΓR (Nat.cast_nonneg r₁)
  have hrC : (r₂ : ℝ) * (logDeriv Complex.Gammaℂ 2).re ≤ r₂ * cC :=
    mul_le_mul_of_nonneg_left hΓC (Nat.cast_nonneg r₂)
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
      have hWρ : Wg D r₁ r₂ ρ ≠ 0 := Wg_ne_zero hD r₁ r₂ hk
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

end Chebotarev.ZS3GA

#print axioms Chebotarev.ZS3GA.zero_structure_bs_gen
