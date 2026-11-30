/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# Zero structure and zero-sum bound (abstract glue)

Pure complex-analysis glue: from the factorisation `s * H s = E s * D^(-s/2) * (Γ_ℂ(s)⁻¹)^r`,
the symmetry of `E`, GRH for `H`, the Dirichlet series for `logDeriv Z`, and abstract
Hadamard-type inputs (`HL`, `LDS`), deduce the zero structure of `G s = s * H s` and the bound
`∑ m_ρ / |2 - ρ|² ≤ 13/4 + (2/3) log D`.
-/

open Chebotarev
open scoped Topology

namespace Chebotarev.ZSA

noncomputable section

/-- The entire weight `W(s) = D^(-s/2) · (Γ_ℂ(s)⁻¹)^r`. -/
def W (D : ℝ) (r : ℕ) : ℂ → ℂ := fun s ↦ (D : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r

/-! ### Growth bookkeeping -/

lemma le_one_add_rpow {x : ℝ} (hx : 0 ≤ x) : x ≤ 1 + x ^ (3 / 2 : ℝ) := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_nonneg hx (3 / 2 : ℝ); linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    rw [Real.rpow_one] at this; linarith

/-- Growth of order at most `3/2`. -/
def Growth32 (f : ℂ → ℂ) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖ ^ (3 / 2 : ℝ))

lemma Growth32.of_bound {f : ℂ → ℂ} {C c : ℝ}
    (h : ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖ ^ (3 / 2 : ℝ))) : Growth32 f := by
  refine ⟨|C|, |c|, abs_nonneg _, abs_nonneg _, fun z ↦ (h z).trans ?_⟩
  have hz : 0 ≤ ‖z‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have h1 : Real.exp (c * ‖z‖ ^ (3 / 2 : ℝ)) ≤ Real.exp (|c| * ‖z‖ ^ (3 / 2 : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self c) hz)
  calc C * Real.exp (c * ‖z‖ ^ (3 / 2 : ℝ)) ≤ |C| * Real.exp (c * ‖z‖ ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

lemma Growth32.mul {f g : ℂ → ℂ} (hf : Growth32 f) (hg : Growth32 g) :
    Growth32 (fun z ↦ f z * g z) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := hf
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, c₁ + c₂, mul_nonneg hC₁ hC₂, add_nonneg hc₁ hc₂, fun z ↦ ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  calc ‖f z‖ * ‖g z‖
      ≤ (C₁ * Real.exp (c₁ * ‖z‖ ^ (3 / 2 : ℝ))) * (C₂ * Real.exp (c₂ * ‖z‖ ^ (3 / 2 : ℝ))) :=
        mul_le_mul (h₁ z) (h₂ z) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma Growth32.pow {f : ℂ → ℂ} (hf : Growth32 f) (n : ℕ) : Growth32 (fun z ↦ f z ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, zero_le_one, le_rfl, fun z ↦ by simp⟩
  | succ n ih =>
    have := ih.mul hf
    simp only [← pow_succ] at this
    exact this

lemma Growth32.of_exp_linear {f : ℂ → ℂ} {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (h : ∀ z, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) : Growth32 f := by
  refine ⟨C * Real.exp a, a, by positivity, ha, fun z ↦ (h z).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  have := mul_le_mul_of_nonneg_left (le_one_add_rpow (norm_nonneg z)) ha
  linarith

lemma growth_Dpow {D : ℝ} (hD : 1 ≤ D) : Growth32 (fun s : ℂ ↦ (D : ℂ) ^ (-s / 2)) := by
  have hD0 : 0 < D := by linarith
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  refine Growth32.of_exp_linear (C := 1) (a := Real.log D / 2) zero_le_one (by positivity)
    fun z ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hD0, Real.rpow_def_of_pos hD0, one_mul]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (-z / 2).re = -z.re / 2 := by simp
  have h2 : -z.re ≤ ‖z‖ := by
    have h3 := Complex.abs_re_le_norm z
    have h4 := neg_abs_le z.re
    linarith
  rw [h1]
  have := mul_le_mul_of_nonneg_left h2 hlog
  linarith

lemma growth_Gammaℂ_inv
    (hΓ : ∃ C c : ℝ, ∀ s : ℂ, ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (c * ‖s‖ ^ (3 / 2 : ℝ))) :
    Growth32 (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) := by
  obtain ⟨C, c, h⟩ := hΓ
  have h1 : Growth32 (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) := Growth32.of_bound h
  have h2 : Growth32 (fun s : ℂ ↦ (2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹) := by
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have hl : 0 ≤ |Real.log (2 * Real.pi)| := abs_nonneg _
    refine Growth32.of_exp_linear (C := 1) (a := |Real.log (2 * Real.pi)|) zero_le_one hl
      fun z ↦ ?_
    have e : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have e2 : ‖(2 : ℂ)‖ = 2 := by simp
    have hre : (-z).re = -z.re := by simp
    rw [norm_inv, norm_mul, e, Complex.norm_cpow_eq_rpow_re_of_pos h2π,
      Real.rpow_def_of_pos h2π, one_mul, e2, hre]
    have hb : Real.log (2 * Real.pi) * z.re ≤ |Real.log (2 * Real.pi)| * ‖z‖ := by
      calc Real.log (2 * Real.pi) * z.re ≤ |Real.log (2 * Real.pi) * z.re| := le_abs_self _
        _ = |Real.log (2 * Real.pi)| * |z.re| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) hl
    have e3 : -(Real.log (2 * Real.pi) * -z.re) = Real.log (2 * Real.pi) * z.re := by ring
    calc (2 * Real.exp (Real.log (2 * Real.pi) * -z.re))⁻¹
        = Real.exp (Real.log (2 * Real.pi) * z.re) / 2 := by
          rw [mul_inv, ← Real.exp_neg, e3]; ring
      _ ≤ Real.exp (Real.log (2 * Real.pi) * z.re) := by
          have := Real.exp_pos (Real.log (2 * Real.pi) * z.re); linarith
      _ ≤ _ := Real.exp_le_exp.mpr hb
  have h3 := h2.mul h1
  have e : (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) =
      fun z ↦ (2 * (2 * (Real.pi : ℂ)) ^ (-z))⁻¹ * (Complex.Gamma z)⁻¹ := by
    funext s; rw [Complex.Gammaℂ_def, mul_inv]
  rw [e]; exact h3

/-! ### The weight `W` -/

lemma two_ne_neg_nat (k : ℕ) : (2 : ℂ) ≠ -(k : ℂ) := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re, Complex.re_ofNat] at h1
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

lemma Gammaℂ_ne_zero' {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
  · have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [Complex.cpow_def_of_ne_zero h2π]; exact Complex.exp_ne_zero _
  · intro h
    obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff s).mp h
    exact hs m hm

lemma Dpow_ne_zero {D : ℝ} (hD : 1 ≤ D) (s : ℂ) : (D : ℂ) ^ s ≠ 0 := by
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < D).ne'
  rw [Complex.cpow_def_of_ne_zero hDc]; exact Complex.exp_ne_zero _

lemma differentiable_W {D : ℝ} (hD : 1 ≤ D) (r : ℕ) : Differentiable ℂ (W D r) := by
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < D).ne'
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (D : ℂ) ^ (-s / 2)) :=
    Differentiable.const_cpow (by fun_prop) (Or.inl hDc)
  exact h1.mul (Complex.differentiable_Gammaℂ_inv.pow r)

lemma W_ne_zero {D : ℝ} (hD : 1 ≤ D) (r : ℕ) {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    W D r s ≠ 0 :=
  mul_ne_zero (Dpow_ne_zero hD _) (pow_ne_zero _ (inv_ne_zero (Gammaℂ_ne_zero' hs)))

lemma logDeriv_Gammaℂ_inv_two :
    logDeriv (fun s ↦ (Complex.Gammaℂ s)⁻¹) 2 = -logDeriv Complex.Gammaℂ 2 := by
  have hne : (Complex.Gammaℂ 2)⁻¹ ≠ 0 := inv_ne_zero (Gammaℂ_ne_zero' two_ne_neg_nat)
  have e : Complex.Gammaℂ = (fun x : ℂ ↦ x⁻¹) ∘ (fun s ↦ (Complex.Gammaℂ s)⁻¹) := by
    funext s; simp
  have h := logDeriv_comp (f := fun x : ℂ ↦ x⁻¹) (g := fun s ↦ (Complex.Gammaℂ s)⁻¹) (x := 2)
    (differentiableAt_inv hne) (Complex.differentiable_Gammaℂ_inv 2)
  rw [← e, logDeriv_inv] at h
  rw [h, logDeriv_apply]
  field_simp

lemma logDeriv_W_two_re {D : ℝ} (hD : 1 ≤ D) (r : ℕ) :
    (logDeriv (W D r) 2).re = -(Real.log D) / 2 - r * (logDeriv Complex.Gammaℂ 2).re := by
  have hD0 : 0 < D := by linarith
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0.ne'
  have hΓ2 : Complex.Gammaℂ 2 ≠ 0 := Gammaℂ_ne_zero' two_ne_neg_nat
  have hf : HasDerivAt (fun s : ℂ ↦ (D : ℂ) ^ (-s / 2))
      ((D : ℂ) ^ (-(2 : ℂ) / 2) * Complex.log D * (-1 / 2)) 2 :=
    ((hasDerivAt_neg' (2 : ℂ)).div_const 2).const_cpow (Or.inl hDc)
  have hfne : (D : ℂ) ^ (-(2 : ℂ) / 2) ≠ 0 := Dpow_ne_zero hD _
  have hlf : logDeriv (fun s : ℂ ↦ (D : ℂ) ^ (-s / 2)) 2 = ((-(Real.log D) / 2 : ℝ) : ℂ) := by
    rw [logDeriv_apply, hf.deriv, mul_assoc, mul_div_cancel_left₀ _ hfne]
    push_cast
    rw [Complex.ofReal_log hD0.le]
    ring
  have hlg : logDeriv (fun s ↦ ((Complex.Gammaℂ s)⁻¹) ^ r) 2 =
      r * logDeriv (fun s ↦ (Complex.Gammaℂ s)⁻¹) 2 :=
    logDeriv_fun_pow (Complex.differentiable_Gammaℂ_inv 2) r
  have hW : logDeriv (W D r) 2 = logDeriv (fun s : ℂ ↦ (D : ℂ) ^ (-s / 2)) 2 +
      logDeriv (fun s ↦ ((Complex.Gammaℂ s)⁻¹) ^ r) 2 :=
    logDeriv_mul (f := fun s : ℂ ↦ (D : ℂ) ^ (-s / 2))
      (g := fun s ↦ ((Complex.Gammaℂ s)⁻¹) ^ r) 2 hfne (pow_ne_zero _ (inv_ne_zero hΓ2))
      hf.differentiableAt ((Complex.differentiable_Gammaℂ_inv 2).pow r)
  rw [hW, hlf, hlg, logDeriv_Gammaℂ_inv_two]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  ring

/-! ### Multiplicities -/

lemma zmult_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ : ℂ} (h : f ρ ≠ 0) :
    zmult f ρ = 0 := by
  unfold zmult
  rw [(hf.analyticAt ρ).analyticOrderAt_eq_zero.mpr h]
  rfl

lemma zmult_mul_of_ne_zero {E W : ℂ → ℂ} (hE : Differentiable ℂ E) (hW : Differentiable ℂ W)
    {ρ : ℂ} (h : W ρ ≠ 0) : zmult (fun s ↦ E s * W s) ρ = zmult E ρ := by
  unfold zmult
  have h1 := analyticOrderAt_mul (hE.analyticAt ρ) (hW.analyticAt ρ)
  have h0 := (hW.analyticAt ρ).analyticOrderAt_eq_zero.mpr h
  have e : (fun s ↦ E s * W s) = E * W := rfl
  rw [e, h1, h0, add_zero]

/-! ### Elementary facts about real parts -/

lemma re_div_sq_ge (m : ℕ) (z : ℂ) : -((m : ℝ) / ‖z‖ ^ 2) ≤ ((m : ℂ) / z ^ 2).re := by
  have h := Complex.abs_re_le_norm ((m : ℂ) / z ^ 2)
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  have := neg_abs_le ((m : ℂ) / z ^ 2).re
  linarith

lemma re_div_sq_real (m k : ℕ) :
    ((m : ℂ) / ((2 : ℂ) - -(k : ℂ)) ^ 2).re = (m : ℝ) / ‖(2 : ℂ) - -(k : ℂ)‖ ^ 2 := by
  have e : (2 : ℂ) - -(k : ℂ) = ((2 + k : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : (m : ℂ) / ((2 + k : ℝ) : ℂ) ^ 2 = (((m : ℝ) / (2 + k) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e2, Complex.ofReal_re]

lemma tsum_real {ι : Type*} (a t : ι → ℝ) (ht : ∀ i, 1 ≤ t i) :
    ∑' i, (a i : ℂ) * (t i : ℂ) ^ (-(2 : ℂ)) = ((∑' i, a i * t i ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [ht i])]
  simp

lemma tsum_real_nonneg {ι : Type*} (a t : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ht : ∀ i, 1 ≤ t i) :
    0 ≤ ∑' i, a i * t i ^ (-(2 : ℝ)) :=
  tsum_nonneg fun i ↦ mul_nonneg (ha i) (Real.rpow_nonneg (by linarith [ht i]) _)

/-! ### Logarithmic derivative of `s * H s` on `Re s > 1` -/

lemma logDeriv_G_local {H Z : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hHne : ∀ s : ℂ, 1 < s.re → H s ≠ 0)
    (hZ : ∀ s : ℂ, 1 < s.re → H s = (s - 1) * Z s) :
    (∀ s : ℂ, 1 < s.re →
      logDeriv (fun s ↦ s * H s) s = 1 / s + 1 / (s - 1) + logDeriv Z s) ∧
    (∀ s : ℂ, 1 < s.re → deriv (logDeriv (fun s ↦ s * H s)) s =
      -1 / s ^ 2 - 1 / (s - 1) ^ 2 + deriv (logDeriv Z) s) := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG : Differentiable ℂ (fun s : ℂ ↦ s * H s) := by fun_prop
  have hne0 : ∀ z : ℂ, 1 < z.re → z ≠ 0 := by
    rintro z hz rfl; norm_num at hz
  have hne1 : ∀ z : ℂ, 1 < z.re → z - 1 ≠ 0 := by
    intro z hz h
    have h1 : z = 1 := sub_eq_zero.mp h
    rw [h1] at hz; norm_num at hz
  have h1 : ∀ z : ℂ, 1 < z.re →
      logDeriv (fun s ↦ s * H s) z = 1 / z + 1 / (z - 1) + logDeriv Z z := by
    intro z hz
    have hz0 := hne0 z hz
    have hz1 := hne1 z hz
    have hGz : logDeriv (fun s ↦ s * H s) z = 1 / z + logDeriv H z := by
      have h := logDeriv_mul (f := fun s : ℂ ↦ s) (g := H) z hz0 (hHne z hz)
        differentiableAt_fun_id (hH z)
      rw [logDeriv_id'] at h
      exact h
    have hZev : Z =ᶠ[𝓝 z] fun s ↦ H s / (s - 1) := by
      filter_upwards [hU.mem_nhds hz] with s hs
      have hs1 := hne1 s hs
      rw [hZ s hs]; field_simp
    have e1 : logDeriv Z z = logDeriv (H / fun s : ℂ ↦ s - 1) z := by
      simp only [logDeriv_apply]
      rw [hZev.deriv_eq, hZev.eq_of_nhds]
      rfl
    have e2 : logDeriv (fun s : ℂ ↦ s - 1) z = 1 / (z - 1) := by
      simp [logDeriv_apply]
    rw [hGz, e1, logDeriv_div z (hHne z hz) hz1 (hH z) (by fun_prop), e2]
    ring
  refine ⟨h1, fun s hs ↦ ?_⟩
  have hs0 := hne0 s hs
  have hs1 := hne1 s hs
  have hGs : (fun s : ℂ ↦ s * H s) s ≠ 0 := mul_ne_zero hs0 (hHne s hs)
  have hLG : DifferentiableAt ℂ (logDeriv (fun s : ℂ ↦ s * H s)) s :=
    ((hG.analyticAt s).deriv.differentiableAt).div (hG s) hGs
  have hev : logDeriv Z =ᶠ[𝓝 s] fun z ↦ logDeriv (fun s ↦ s * H s) z - z⁻¹ - (z - 1)⁻¹ := by
    filter_upwards [hU.mem_nhds hs] with z hz
    rw [h1 z hz]; ring
  have hd : HasDerivAt (fun z ↦ logDeriv (fun s ↦ s * H s) z - z⁻¹ - (z - 1)⁻¹)
      (deriv (logDeriv (fun s ↦ s * H s)) s - (-(s ^ 2)⁻¹) - (-((s - 1) ^ 2)⁻¹)) s :=
    (hLG.hasDerivAt.sub (hasDerivAt_inv hs0)).sub ((hasDerivAt_inv hs1).comp_sub_const s 1)
  rw [hev.deriv_eq, hd.deriv]
  ring

/-! ### Main theorems -/

/-- Generic version: the growth class `Gr` and the Hadamard-type input `HL` for it are
abstract; no growth estimate is proved here. -/
theorem zero_structure_gen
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
    (hΓ2 : (logDeriv Complex.Gammaℂ 2).re ≤ 0)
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
    Summable (fun ρ : ℂ ↦ (zmult G ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2) ∧
    ∑' ρ : ℂ, (zmult G ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2 ≤ 13 / 4 + 2 / 3 * Real.log D := by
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
  -- the two real Dirichlet sums at s = 2
  set Sℓ : ℝ := ∑' i, ℓ i * t i ^ (-(2 : ℝ)) with hSℓ
  set Sw : ℝ := ∑' i, w i * t i ^ (-(2 : ℝ)) with hSw
  have hSℓ0 : 0 ≤ Sℓ := tsum_real_nonneg ℓ t hℓ ht
  have hSw0 : 0 ≤ Sw := tsum_real_nonneg w t hw ht
  -- logDeriv E at 2
  have hW2 : W D r 2 ≠ 0 := W_ne_zero hD r two_ne_neg_nat
  have hGW' : G = E * W D r := hGW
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
  have hreE' : (logDeriv E 2).re ≤ 3 / 2 + Real.log D / 2 := by
    have : (r : ℝ) * (logDeriv Complex.Gammaℂ 2).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hΓ2
    linarith
  -- LDS for E at σ = 2
  have hLDS := LDS E hE ⟨2, hE2⟩ hsymm hEsum hEhs hEline 2 (by norm_num)
  simp only [Complex.ofReal_ofNat] at hLDS
  -- (4) summability at 2
  have hnorm : ∀ ρ : ℂ, G ρ = 0 → 1 + ‖ρ‖ ≤ 3 * ‖(2 : ℂ) - ρ‖ := by
    intro ρ hρ
    have hre : ρ.re ≤ 1 / 2 := by
      by_contra h; exact hGne ρ (not_le.mp h) hρ
    have h1 : 3 / 2 ≤ ‖(2 : ℂ) - ρ‖ := by
      have h := Complex.re_le_norm ((2 : ℂ) - ρ)
      rw [Complex.sub_re, Complex.re_ofNat] at h
      linarith
    have h2 : ‖ρ‖ ≤ 2 + ‖(2 : ℂ) - ρ‖ := by
      have h : ‖(2 : ℂ) - (2 - ρ)‖ ≤ ‖(2 : ℂ)‖ + ‖(2 : ℂ) - ρ‖ := norm_sub_le _ _
      have e2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [sub_sub_cancel, e2] at h
      exact h
    linarith
  have h4 : Summable (fun ρ : ℂ ↦ (zmult G ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun ρ ↦ by positivity) (fun ρ ↦ ?_) (hGsum.mul_left 9)
    by_cases hρ : G ρ = 0
    · have h := hnorm ρ hρ
      have hpos : 0 < ‖(2 : ℂ) - ρ‖ := by linarith [norm_nonneg ρ]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm : (0 : ℝ) ≤ zmult G ρ := Nat.cast_nonneg _
      have h9 : (1 + ‖ρ‖) ^ 2 ≤ 9 * ‖(2 : ℂ) - ρ‖ ^ 2 := by nlinarith [norm_nonneg ρ]
      nlinarith [mul_le_mul_of_nonneg_left h9 hm]
    · rw [zmult_eq_zero hG hρ]; simp
  -- (5) the bound
  have hb : HasSum (fun ρ : ℂ ↦ ((zmult G ρ : ℂ) / ((2 : ℂ) - ρ) ^ 2).re) (5 / 4 - Sw) := by
    have h := Complex.hasSum_re (h3 2 (by norm_num))
    rw [tsum_real w t ht, ← hSw] at h
    have e : (1 / (2 : ℂ) ^ 2 + 1 / ((2 : ℂ) - 1) ^ 2 - ((Sw : ℝ) : ℂ)) =
        ((5 / 4 - Sw : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re] at h
    exact h
  have hpt : ∀ ρ : ℂ, (zmult G ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2 ≤
      ((zmult G ρ : ℂ) / ((2 : ℂ) - ρ) ^ 2).re + 2 * ((zmult E ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2) := by
    intro ρ
    have he : 0 ≤ (zmult E ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2 := by positivity
    by_cases hre : ρ.re = 1 / 2
    · have hk : ∀ k : ℕ, ρ ≠ -(k : ℂ) := by
        intro k hk
        rw [hk] at hre
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hWρ : W D r ρ ≠ 0 := W_ne_zero hD r hk
      have hm : zmult G ρ = zmult E ρ := by
        rw [hGW]; exact zmult_mul_of_ne_zero hE hW hWρ
      rw [hm]
      have := re_div_sq_ge (zmult E ρ) ((2 : ℂ) - ρ)
      linarith
    · by_cases hρ : G ρ = 0
      · rcases hzeros ρ hρ with h | ⟨k, rfl⟩
        · exact absurd h hre
        · rw [re_div_sq_real]; linarith
      · rw [zmult_eq_zero hG hρ]
        simp only [Nat.cast_zero, zero_div, Complex.zero_re, zero_add]
        linarith
  have hle : ∑' ρ : ℂ, (zmult G ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2 ≤
      (5 / 4 - Sw) + 2 * ((logDeriv E 2).re / (2 - 1 / 2)) :=
    hasSum_le hpt h4.hasSum (hb.add (hLDS.mul_left 2))
  refine ⟨hzeros, hGsum, h3, h4, ?_⟩
  have hfin : (logDeriv E 2).re / (2 - 1 / 2) ≤ 1 + Real.log D / 3 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith


/-- Version with the growth step (order `< 2`) carried out. -/
theorem zero_structure
    (H E Z : ℂ → ℂ) (D : ℝ) (r : ℕ) {ι : Type*} (t ℓ w : ι → ℝ)
    (hD : 1 ≤ D)
    (hH : Differentiable ℂ H) (hE : Differentiable ℂ E) (hsymm : ∀ s, E (1 - s) = E s)
    (hEgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)))
    (hrel : ∀ s : ℂ, s * H s = E s * (D : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → H ρ ≠ 0)
    (hZ : ∀ s : ℂ, 1 < s.re → H s = (s - 1) * Z s)
    (ht : ∀ i, 1 ≤ t i) (hℓ : ∀ i, 0 ≤ ℓ i) (hw : ∀ i, 0 ≤ w i)
    (hsumℓ : ∀ σ : ℝ, 1 < σ → Summable (fun i ↦ ℓ i * t i ^ (-σ)))
    (hsumw : ∀ σ : ℝ, 1 < σ → Summable (fun i ↦ w i * t i ^ (-σ)))
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv Z s = -∑' i, (ℓ i : ℂ) * (t i : ℂ) ^ (-s))
    (hlog2 : ∀ s : ℂ, 1 < s.re →
      deriv (logDeriv Z) s = ∑' i, (w i : ℂ) * (t i : ℂ) ^ (-s))
    (hΓ2 : (logDeriv Complex.Gammaℂ 2).re ≤ 0)
    (hΓgrowth : ∃ C c : ℝ, ∀ s : ℂ,
      ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (c * ‖s‖ ^ (3 / 2 : ℝ)))
    (HL : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ z, f z ≠ 0) →
        (∃ C c a : ℝ, a < 2 ∧ ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖ ^ a)) →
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
    Summable (fun ρ : ℂ ↦ (zmult G ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2) ∧
    ∑' ρ : ℂ, (zmult G ρ : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2 ≤ 13 / 4 + 2 / 3 * Real.log D := by
  -- growth of `E` and of `s * H s` (order at most `3/2 < 2`)
  have hEg32 : Growth32 E := by
    obtain ⟨C, hC⟩ := hEgrowth (1 / 2) (by norm_num)
    refine Growth32.of_bound (C := C) (c := 1) fun z ↦ ?_
    have h := hC z
    have e : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
    rw [e] at h
    rw [one_mul]; exact h
  have hEg : ∃ C c a : ℝ, a < 2 ∧ ∀ z, ‖E z‖ ≤ C * Real.exp (c * ‖z‖ ^ a) := by
    obtain ⟨C, c, -, -, h⟩ := hEg32
    exact ⟨C, c, 3 / 2, by norm_num, h⟩
  have hGg : ∃ C c a : ℝ, a < 2 ∧
      ∀ z, ‖(fun s : ℂ ↦ s * H s) z‖ ≤ C * Real.exp (c * ‖z‖ ^ a) := by
    obtain ⟨C, c, -, -, h⟩ :=
      hEg32.mul ((growth_Dpow hD).mul ((growth_Gammaℂ_inv hΓgrowth).pow r))
    refine ⟨C, c, 3 / 2, by norm_num, fun z ↦ ?_⟩
    have hz := h z
    show ‖z * H z‖ ≤ _
    rw [hrel z, mul_assoc]; exact hz
  exact zero_structure_gen H E Z D r t ℓ w hD hH hE hsymm
    (fun f ↦ ∃ C c a : ℝ, a < 2 ∧ ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖ ^ a)) hEg hGg
    hrel hGRH hZ ht hℓ hw hsumℓ hsumw hlog hlog2 hΓ2 HL LDS

end

end Chebotarev.ZSA

#print axioms Chebotarev.ZSA.zero_structure_gen
#print axioms Chebotarev.ZSA.zero_structure
