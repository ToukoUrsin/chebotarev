/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.Complex.Hadamard.RealPart
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Hadamard-lite at order at most one, derived from the TauCeti dependency

Main result: Chebotarev.HLD.hadamard_lite_order_one. For an entire function f, not identically
zero, with |f z| ≤ C_ε exp (|z| ^ (1 + ε)) for every real ε > 0:
the zeros ρ (with multiplicity zmult f ρ) satisfy Σ m_ρ / (1 + |ρ|)² < ∞, and off the zeros
(log f)'' (z) = - Σ_ρ m_ρ / (z - ρ)².

Proof: the growth hypothesis is TauCeti.OrderLE f 1; translate so that f 0 ≠ 0; TauCeti's Hadamard
factorization gives the partial fraction expansion of logDeriv f, locally uniformly off the zeros
(TauCeti.OrderLE.hasSumLocallyUniformlyOn_logDeriv_sub); differentiate termwise
(TendstoLocallyUniformlyOn.deriv); summability is
TauCeti.OrderLE.summable_divisor_toNat_mul_norm_inv_sq.
-/

open Chebotarev Filter Topology

namespace Chebotarev.HLD

/-- The growth hypothesis of the target (all real exponents 1 + ε) gives TauCeti.OrderLE f 1. -/
theorem orderLE_one_of_growth {f : ℂ → ℂ}
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))) :
    TauCeti.OrderLE f 1 := by
  intro A' hA'
  obtain ⟨C, hC⟩ := hgrowth (A' - 1) (by linarith)
  refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun z ↦ ?_)
  have h := hC z
  rw [show 1 + (A' - 1) = A' by ring] at h
  rwa [Real.norm_eq_abs, Real.abs_exp]

/-- Mathlib's whole-plane divisor of an entire function is the zero multiplicity zmult. -/
theorem divisor_toNat_eq_zmult {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ρ : ℂ) :
    (MeromorphicOn.divisor f Set.univ ρ).toNat = zmult f ρ := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfa (Set.mem_univ ρ), zmult]
  cases h : analyticOrderAt f ρ with
  | top => simp
  | coe n => simp

/-- zmult of a translate. -/
theorem zmult_comp_add_const (f : ℂ → ℂ) (c ρ : ℂ) :
    zmult (fun z ↦ f (z + c)) ρ = zmult f (ρ + c) := by
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun z : ℂ ↦ z + c) (z₀ := ρ)
    (by fun_prop) (by simp)
  simp only [zmult]
  rw [← h]
  rfl

/-- Hadamard-lite at order at most one, normalised case f 0 ≠ 0. -/
theorem hadamard_lite_of_orderLE_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : TauCeti.OrderLE f 1) (hf0 : f 0 ≠ 0) :
    Summable (fun ρ : ℂ ↦ (zmult f ρ : ℝ) / (1 + ‖ρ‖) ^ 2) ∧
    ∀ z, f z ≠ 0 → HasSum (fun ρ : ℂ ↦ (zmult f ρ : ℂ) / (z - ρ) ^ 2) (-deriv (logDeriv f) z) := by
  set d := MeromorphicOn.divisor f Set.univ with hd
  have hdz : ∀ ρ, (d ρ).toNat = zmult f ρ := divisor_toNat_eq_zmult hf
  have hsupp : ∀ ρ, ρ ∉ d.support → zmult f ρ = 0 := by
    intro ρ hρ
    rw [← hdz, Function.notMem_support.mp hρ]
    rfl
  have h0 : (0 : ℂ) ∉ d.support := (hf.analyticAt _).notMem_divisor_support_of_ne_zero hf0
  constructor
  · have hsum : Summable (fun ρ : d.support ↦ ((d ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2) :=
      h.summable_divisor_toNat_mul_norm_inv_sq hf (by norm_num)
    have h1 : Summable (fun ρ : d.support ↦ (zmult f ρ : ℝ) / (1 + ‖(ρ : ℂ)‖) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun ρ ↦ by positivity) (fun ρ ↦ ?_) hsum
      have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ h0 (h ▸ ρ.property)
      have hpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      rw [hdz, norm_inv, inv_pow, div_eq_mul_inv]
      gcongr
      linarith
    refine (Subtype.val_injective.summable_iff (f := fun ρ : ℂ ↦ (zmult f ρ : ℝ) / (1 + ‖ρ‖) ^ 2)
      fun ρ hρ ↦ ?_).mp h1
    rw [Subtype.range_coe] at hρ
    simp [hsupp ρ hρ]
  · intro z hz
    have hU : IsOpen (d.support)ᶜ := (d.closedSupport isClosed_univ).isOpen_compl
    have hzU : z ∈ (d.support)ᶜ := (hf.analyticAt _).notMem_divisor_support_of_ne_zero hz
    have hloc := h.hasSumLocallyUniformlyOn_logDeriv_sub hf hf0
    have ht := hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hloc
    have hder : ∀ (ρ : d.support) (w : ℂ), w ∈ (d.support)ᶜ →
        HasDerivAt (fun z : ℂ ↦ ((d ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ))
          (-(((zmult f ρ : ℕ) : ℂ) / (w - ρ) ^ 2)) w := by
      intro ρ w hw
      have hne : w - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hw (h ▸ ρ.property)
      have h1 := ((((hasDerivAt_id w).sub_const (ρ : ℂ)).inv hne).add_const
        (1 / (ρ : ℂ))).const_mul ((d ρ).toNat : ℂ)
      convert h1 using 1
      · ext y
        simp [one_div]
      · rw [hdz]
        simp
        ring
    have hdiff : ∀ ρ : d.support, DifferentiableOn ℂ
        (fun z : ℂ ↦ ((d ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ)) (d.support)ᶜ :=
      fun ρ w hw ↦ (hder ρ w hw).differentiableAt.differentiableWithinAt
    have hS : HasSum (fun ρ : d.support ↦
        deriv (fun z : ℂ ↦ ((d ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ)) z)
        (deriv (fun z ↦ logDeriv f z - logDeriv f 0) z) := by
      rw [HasSum]
      convert! (ht.deriv (Eventually.of_forall fun s ↦
        DifferentiableOn.fun_sum fun i _ ↦ hdiff i) hU).tendsto_at hzU using 1
      ext1 s
      exact (deriv_fun_sum fun i _ ↦ (hdiff i).differentiableAt (hU.mem_nhds hzU)).symm
    rw [deriv_sub_const] at hS
    have hS' : HasSum (fun ρ : d.support ↦ ((zmult f ρ : ℕ) : ℂ) / (z - ρ) ^ 2)
        (-deriv (logDeriv f) z) := by
      have h2 := hS.neg
      have h3 : (fun ρ : d.support ↦
          -deriv (fun z : ℂ ↦ ((d ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ)) z) =
          fun ρ : d.support ↦ ((zmult f ρ : ℕ) : ℂ) / (z - ρ) ^ 2 := by
        funext ρ
        rw [(hder ρ z hzU).deriv, neg_neg]
      rwa [h3] at h2
    refine (hasSum_subtype_iff_of_support_subset (f := fun ρ : ℂ ↦ (zmult f ρ : ℂ) / (z - ρ) ^ 2)
      fun ρ hρ ↦ ?_).mp hS'
    by_contra hns
    exact hρ (by simp [hsupp ρ hns])

/-- **Hadamard-lite at order at most one** (derived from TauCeti's Hadamard factorization). -/
theorem hadamard_lite_order_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))) :
    Summable (fun ρ : ℂ ↦ (zmult f ρ : ℝ) / (1 + ‖ρ‖) ^ 2) ∧
    ∀ z, f z ≠ 0 → HasSum (fun ρ : ℂ ↦ (zmult f ρ : ℂ) / (z - ρ) ^ 2) (-deriv (logDeriv f) z) := by
  obtain ⟨z₀, hz₀⟩ := hne
  set g : ℂ → ℂ := fun z ↦ f (z + z₀) with hg
  have hgd : Differentiable ℂ g := by
    simp only [hg]
    fun_prop
  have hgO : TauCeti.OrderLE g 1 := by
    simpa using (orderLE_one_of_growth hgrowth).comp_mul_add 1 z₀
  have hg0 : g 0 ≠ 0 := by simpa [hg] using hz₀
  have hzm : ∀ ρ, zmult g ρ = zmult f (ρ + z₀) := zmult_comp_add_const f z₀
  have hlog : logDeriv g = fun z ↦ logDeriv f (z + z₀) := by
    ext z
    simp only [logDeriv_apply, hg]
    rw [deriv_comp_add_const]
  obtain ⟨hs, hH⟩ := hadamard_lite_of_orderLE_of_ne_zero hgd hgO hg0
  constructor
  · rw [← (Equiv.addRight z₀).summable_iff]
    refine Summable.of_nonneg_of_le (fun ρ ↦ ?_) (fun ρ ↦ ?_) (hs.mul_left ((1 + ‖z₀‖) ^ 2))
    · simp only [Function.comp_apply]
      positivity
    · simp only [Function.comp_apply, Equiv.coe_addRight, ← hzm]
      have hA : 1 + ‖ρ‖ ≤ (1 + ‖z₀‖) * (1 + ‖ρ + z₀‖) := by
        have h1 : ‖ρ‖ ≤ ‖ρ + z₀‖ + ‖z₀‖ := by
          simpa using norm_sub_le (ρ + z₀) z₀
        nlinarith [norm_nonneg z₀, norm_nonneg (ρ + z₀), norm_nonneg ρ]
      have hA2 : (1 + ‖ρ‖) ^ 2 ≤ ((1 + ‖z₀‖) * (1 + ‖ρ + z₀‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA 2
      calc (zmult g ρ : ℝ) / (1 + ‖ρ + z₀‖) ^ 2
          = (1 + ‖z₀‖) ^ 2 * ((zmult g ρ : ℝ) / ((1 + ‖z₀‖) * (1 + ‖ρ + z₀‖)) ^ 2) := by
            field_simp
        _ ≤ (1 + ‖z₀‖) ^ 2 * ((zmult g ρ : ℝ) / (1 + ‖ρ‖) ^ 2) := by
            gcongr
  · intro w hw
    have hgw : g (w - z₀) ≠ 0 := by simpa [hg] using hw
    have h1 := hH (w - z₀) hgw
    rw [hlog, deriv_comp_add_const, sub_add_cancel] at h1
    rw [← (Equiv.addRight z₀).hasSum_iff]
    have h3 : ((fun ρ : ℂ ↦ (zmult f ρ : ℂ) / (w - ρ) ^ 2) ∘ ⇑(Equiv.addRight z₀)) =
        fun ρ : ℂ ↦ (zmult g ρ : ℂ) / (w - z₀ - ρ) ^ 2 := by
      funext ρ
      simp only [Function.comp_apply, Equiv.coe_addRight, hzm]
      congr 2
      ring
    rwa [h3]

open ComplexConjugate in
/-- **Reflection corollary** (optional; from TauCeti's RealPart file). If moreover f 0 ≠ 0, the zero
multiplicities and logDeriv f are symmetric under s ↦ 1 - conj s and all zeros have nonnegative real
part, then off the zeros Re (f'/f) (s) = Σ_ρ m_ρ Re (1 / (s - ρ)), with no constant term. -/
theorem re_logDeriv_hasSum_of_reflect {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε)))
    (hf0 : f 0 ≠ 0)
    (hdiv : ∀ s : ℂ, zmult f (1 - conj s) = zmult f s)
    (hlog : ∀ s : ℂ, logDeriv f (1 - conj s) = -conj (logDeriv f s))
    (hre : ∀ ρ : ℂ, f ρ = 0 → 0 ≤ ρ.re) {s : ℂ} (hs : f s ≠ 0) :
    HasSum (fun ρ : ℂ ↦ (zmult f ρ : ℝ) * (1 / (s - ρ)).re) (logDeriv f s).re := by
  have hO := orderLE_one_of_growth hgrowth
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  have hdi : ∀ ρ, MeromorphicOn.divisor f Set.univ ρ = (zmult f ρ : ℤ) := fun ρ ↦ by
    rw [← divisor_toNat_eq_zmult hf ρ]
    exact (Int.toNat_of_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa ρ)).symm
  have hdiv' : ∀ s, MeromorphicOn.divisor f Set.univ (1 - conj s) =
      MeromorphicOn.divisor f Set.univ s := fun s ↦ by rw [hdi, hdi, hdiv]
  have hzero : ∀ ρ, 0 < MeromorphicOn.divisor f Set.univ ρ → f ρ = 0 :=
    fun ρ hρ ↦ (hf.analyticAt ρ).apply_eq_zero_of_divisor_ne_zero hρ.ne'
  have hre' : ∀ ρ, 0 < MeromorphicOn.divisor f Set.univ ρ → |ρ.re| ≤ 1 := by
    intro ρ hρ
    have h1 := hre _ (hzero _ ((hdiv' ρ).symm ▸ hρ))
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at h1
    exact abs_le.mpr ⟨by linarith [hre ρ (hzero ρ hρ)], by linarith⟩
  have hsum := hO.summable_divisor_mul_re_one_div_sub hf (by norm_num) hre' s
  have hval := hO.re_logDeriv_eq_tsum_of_reflect hf hf0 hdiv' hlog
    (fun ρ hρ ↦ hre ρ (hzero ρ hρ)) hs
  have hS := hsum.hasSum
  rw [← hval] at hS
  simp only [divisor_toNat_eq_zmult hf] at hS
  refine (hasSum_subtype_iff_of_support_subset
    (f := fun ρ : ℂ ↦ (zmult f ρ : ℝ) * (1 / (s - ρ)).re) fun ρ hρ ↦ ?_).mp hS
  by_contra hns
  refine hρ ?_
  have : zmult f ρ = 0 := by
    rw [← divisor_toNat_eq_zmult hf, Function.notMem_support.mp hns]
    rfl
  simp [this]

end Chebotarev.HLD

#print axioms Chebotarev.HLD.re_logDeriv_hasSum_of_reflect
#print axioms Chebotarev.HLD.hadamard_lite_order_one
