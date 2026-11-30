/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# First-order partial fraction formula for a symmetric entire function

E entire, not identically zero, E (1 - s) = E s.  Taking as hypotheses the conclusions of the
Hadamard-lite theorem (hsum, hHL), we prove
2 * E'/E (z) = ∑_ρ m_ρ (1/(z-ρ) + 1/(z-(1-ρ))) off the zero set, and, if all zeros are on
Re = 1/2, ∑_ρ m_ρ / |σ-ρ|² = Re (E'/E (σ)) / (σ - 1/2) for real σ > 1/2.
-/

open Chebotarev Filter Topology Set

namespace Chebotarev.LDS

variable {E : ℂ → ℂ}

/-! ### Multiplicities -/

lemma analyticOrderAt_ne_top_of_entire (hE : Differentiable ℂ E) (hne : ∃ z, E z ≠ 0) (ρ : ℂ) :
    analyticOrderAt E ρ ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hne
  have hA : AnalyticOnNhd ℂ E univ := fun w _ => hE.analyticAt w
  have hz' : analyticOrderAt E z ≠ ⊤ := by
    rw [(hE.analyticAt z).analyticOrderAt_eq_zero.2 hz]; exact ENat.zero_ne_top
  exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z) (mem_univ ρ) hz'

lemma zmult_ne_zero_iff (hE : Differentiable ℂ E) (hne : ∃ z, E z ≠ 0) (ρ : ℂ) :
    zmult E ρ ≠ 0 ↔ E ρ = 0 := by
  have h1 := analyticOrderAt_ne_top_of_entire hE hne ρ
  constructor
  · intro h
    by_contra hE0
    have := (hE.analyticAt ρ).analyticOrderAt_eq_zero.2 hE0
    simp [zmult, this] at h
  · intro h hz
    have h2 : analyticOrderAt E ρ ≠ 0 := (hE.analyticAt ρ).analyticOrderAt_ne_zero.2 h
    rcases ENat.toNat_eq_zero.1 hz with h3 | h3
    · exact h2 h3
    · exact h1 h3

lemma zmult_symm (hsymm : ∀ s, E (1 - s) = E s) (ρ : ℂ) : zmult E (1 - ρ) = zmult E ρ := by
  unfold zmult
  have key : analyticOrderAt (E ∘ fun s : ℂ => 1 - s) ρ = analyticOrderAt E (1 - ρ) :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := E) (g := fun s : ℂ => 1 - s) (z₀ := ρ)
      (by fun_prop) (by simp)
  have h : (E ∘ fun s : ℂ => 1 - s) = E := funext hsymm
  rw [h] at key
  rw [key]

/-! ### Elementary bounds -/

lemma lower_bound {Z : Set ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hZ : ∀ w ∈ Z, 2 * r ≤ ‖w - z₀‖) :
    ∃ c > 0, ∀ y, ‖y - z₀‖ < r → ∀ w ∈ Z, c * (1 + ‖w‖) ≤ ‖y - w‖ := by
  set R := ‖z₀‖ + r with hRdef
  have hR : 0 < R := by positivity
  refine ⟨min (1 / 4) (r / (2 * R + 2)), lt_min (by norm_num) (by positivity), ?_⟩
  intro y hy w hw
  have h1 : r ≤ ‖y - w‖ := by
    have h0 := hZ w hw
    have : ‖w - z₀‖ ≤ ‖y - z₀‖ + ‖y - w‖ := by
      calc ‖w - z₀‖ = ‖(y - z₀) - (y - w)‖ := by congr 1; ring
        _ ≤ ‖y - z₀‖ + ‖y - w‖ := norm_sub_le _ _
    linarith
  have h2 : ‖w‖ - R ≤ ‖y - w‖ := by
    have a1 : ‖w‖ ≤ ‖y‖ + ‖y - w‖ := by
      calc ‖w‖ = ‖y - (y - w)‖ := by congr 1; ring
        _ ≤ ‖y‖ + ‖y - w‖ := norm_sub_le _ _
    have a2 : ‖y‖ ≤ ‖y - z₀‖ + ‖z₀‖ := by
      calc ‖y‖ = ‖(y - z₀) + z₀‖ := by congr 1; ring
        _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
    linarith
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  by_cases hc : 2 * R + 1 ≤ ‖w‖
  · calc min (1 / 4) (r / (2 * R + 2)) * (1 + ‖w‖) ≤ 1 / 4 * (1 + ‖w‖) := by
          gcongr; exact min_le_left _ _
      _ ≤ ‖y - w‖ := by linarith
  · rw [not_le] at hc
    calc min (1 / 4) (r / (2 * R + 2)) * (1 + ‖w‖) ≤ r / (2 * R + 2) * (1 + ‖w‖) := by
          gcongr; exact min_le_right _ _
      _ ≤ r / (2 * R + 2) * (2 * R + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = r := by field_simp
      _ ≤ ‖y - w‖ := h1

lemma exists_ball (hE : Differentiable ℂ E) {z₀ : ℂ} (hz₀ : E z₀ ≠ 0) :
    ∃ r > 0, ∃ c > 0, ∀ y, ‖y - z₀‖ < r → ∀ w, E w = 0 → c * (1 + ‖w‖) ≤ ‖y - w‖ := by
  have hopen : IsOpen {w : ℂ | E w ≠ 0} := isOpen_ne_fun hE.continuous continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z₀ hz₀
  have hZ : ∀ w ∈ {w : ℂ | E w = 0}, 2 * (ε / 2) ≤ ‖w - z₀‖ := by
    intro w hw
    by_contra hlt
    rw [not_le] at hlt
    have : w ∈ Metric.ball z₀ ε := by rw [Metric.mem_ball, dist_eq_norm]; linarith
    exact hball this hw
  obtain ⟨c, hc, h⟩ := lower_bound (half_pos hε) hZ
  exact ⟨ε / 2, half_pos hε, c, hc, fun y hy w hw => h y hy w hw⟩

lemma term_bounds {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (n : ℕ) {p q : ℂ}
    (hp : c * A ≤ ‖p‖) (hq : c * A / 2 ≤ ‖q‖) :
    ‖-((n : ℂ) / p ^ 2 + (n : ℂ) / q ^ 2)‖ ≤ 5 / c ^ 2 * ((n : ℝ) / A ^ 2) ∧
      ‖(n : ℂ) * (1 / p + 1 / q)‖ ≤ 2 * ‖p + q‖ / c ^ 2 * ((n : ℝ) / A ^ 2) := by
  have hcA : 0 < c * A := by positivity
  have hp0 : 0 < ‖p‖ := lt_of_lt_of_le hcA hp
  have hq0 : 0 < ‖q‖ := lt_of_lt_of_le (by positivity) hq
  have hpne : p ≠ 0 := norm_pos_iff.1 hp0
  have hqne : q ≠ 0 := norm_pos_iff.1 hq0
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · have e1 : ‖(n : ℂ) / p ^ 2‖ = (n : ℝ) / ‖p‖ ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
    have e2 : ‖(n : ℂ) / q ^ 2‖ = (n : ℝ) / ‖q‖ ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
    have b1 : (n : ℝ) / ‖p‖ ^ 2 ≤ (n : ℝ) / (c * A) ^ 2 := by gcongr
    have b2 : (n : ℝ) / ‖q‖ ^ 2 ≤ (n : ℝ) / (c * A / 2) ^ 2 := by gcongr
    calc ‖-((n : ℂ) / p ^ 2 + (n : ℂ) / q ^ 2)‖
        ≤ ‖(n : ℂ) / p ^ 2‖ + ‖(n : ℂ) / q ^ 2‖ := by rw [norm_neg]; exact norm_add_le _ _
      _ ≤ (n : ℝ) / (c * A) ^ 2 + (n : ℝ) / (c * A / 2) ^ 2 := by rw [e1, e2]; exact add_le_add b1 b2
      _ = 5 / c ^ 2 * ((n : ℝ) / A ^ 2) := by field_simp; ring
  · have e : (n : ℂ) * (1 / p + 1 / q) = (n : ℂ) * (p + q) / (p * q) := by
      field_simp; ring
    have e' : ‖(n : ℂ) * (p + q) / (p * q)‖ = (n : ℝ) * ‖p + q‖ / (‖p‖ * ‖q‖) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
    have b : (n : ℝ) * ‖p + q‖ / (‖p‖ * ‖q‖) ≤ (n : ℝ) * ‖p + q‖ / (c * A * (c * A / 2)) := by
      gcongr
    calc ‖(n : ℂ) * (1 / p + 1 / q)‖ = (n : ℝ) * ‖p + q‖ / (‖p‖ * ‖q‖) := by rw [e, e']
      _ ≤ (n : ℝ) * ‖p + q‖ / (c * A * (c * A / 2)) := b
      _ = 2 * ‖p + q‖ / c ^ 2 * ((n : ℝ) / A ^ 2) := by field_simp

lemma hasDerivAt_one_div_sub (a y : ℂ) (h : y - a ≠ 0) :
    HasDerivAt (fun x : ℂ => 1 / (x - a)) (-(1 / (y - a) ^ 2)) y := by
  have h1 : HasDerivAt (fun x : ℂ => (x - a)⁻¹) (-1 / (y - a) ^ 2) y :=
    ((hasDerivAt_id' y).sub_const a).inv h
  have e1 : (fun x : ℂ => 1 / (x - a)) = fun x : ℂ => (x - a)⁻¹ := by
    funext x; exact one_div _
  have e2 : -(1 / (y - a) ^ 2) = -1 / (y - a) ^ 2 := by ring
  rw [e1, e2]; exact h1

/-! ### The series and its termwise derivative -/

/-- The summand of the symmetrized first-order partial fraction series. -/
noncomputable def S (E : ℂ → ℂ) (ρ z : ℂ) : ℂ :=
  (zmult E ρ : ℂ) * (1 / (z - ρ) + 1 / (z - (1 - ρ)))

/-- The derivative of the summand. -/
noncomputable def S' (E : ℂ → ℂ) (ρ z : ℂ) : ℂ :=
  -((zmult E ρ : ℂ) / (z - ρ) ^ 2 + (zmult E ρ : ℂ) / (z - (1 - ρ)) ^ 2)

lemma local_hasDerivAt (hE : Differentiable ℂ E) (hne : ∃ z, E z ≠ 0)
    (hsymm : ∀ s, E (1 - s) = E s)
    (hsum : Summable (fun ρ : ℂ ↦ (zmult E ρ : ℝ) / (1 + ‖ρ‖) ^ 2))
    (hHL : ∀ z, E z ≠ 0 →
      HasSum (fun ρ : ℂ ↦ (zmult E ρ : ℂ) / (z - ρ) ^ 2) (-deriv (logDeriv E) z))
    {z₀ : ℂ} (hz₀ : E z₀ ≠ 0) :
    Summable (fun ρ => S E ρ z₀) ∧
      HasDerivAt (fun z => ∑' ρ, S E ρ z) (2 * deriv (logDeriv E) z₀) z₀ := by
  obtain ⟨r, hr, c, hc, hlow⟩ := exists_ball hE hz₀
  have hpq : ∀ y ∈ Metric.ball z₀ r, ∀ ρ, zmult E ρ ≠ 0 →
      c * (1 + ‖ρ‖) ≤ ‖y - ρ‖ ∧ c * (1 + ‖ρ‖) / 2 ≤ ‖y - (1 - ρ)‖ := by
    intro y hy ρ hm
    have hy' : ‖y - z₀‖ < r := by rw [Metric.mem_ball, dist_eq_norm] at hy; exact hy
    have hρ : E ρ = 0 := (zmult_ne_zero_iff hE hne ρ).1 hm
    have hρ' : E (1 - ρ) = 0 := by rw [hsymm]; exact hρ
    refine ⟨hlow y hy' ρ hρ, ?_⟩
    have h1 := hlow y hy' (1 - ρ) hρ'
    have h2 : ‖ρ‖ ≤ 1 + ‖1 - ρ‖ := by
      calc ‖ρ‖ = ‖1 - (1 - ρ)‖ := by congr 1; ring
        _ ≤ ‖(1 : ℂ)‖ + ‖1 - ρ‖ := norm_sub_le _ _
        _ = 1 + ‖1 - ρ‖ := by rw [norm_one]
    have h3 : 0 ≤ ‖1 - ρ‖ := norm_nonneg _
    have h4 : (1 + ‖ρ‖) / 2 ≤ 1 + ‖1 - ρ‖ := by linarith
    calc c * (1 + ‖ρ‖) / 2 = c * ((1 + ‖ρ‖) / 2) := by ring
      _ ≤ c * (1 + ‖1 - ρ‖) := by gcongr
      _ ≤ ‖y - (1 - ρ)‖ := h1
  have hg : ∀ ρ y, y ∈ Metric.ball z₀ r → HasDerivAt (S E ρ) (S' E ρ y) y := by
    intro ρ y hy
    by_cases hm : zmult E ρ = 0
    · have h0 : S E ρ = fun _ => 0 := by funext z; simp [S, hm]
      have h1 : S' E ρ y = 0 := by simp [S', hm]
      rw [h0, h1]; exact hasDerivAt_const y 0
    · obtain ⟨hp, hq⟩ := hpq y hy ρ hm
      have hA : 0 < c * (1 + ‖ρ‖) := by positivity
      have hp0 : y - ρ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hA hp)
      have hq0 : y - (1 - ρ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hq)
      have h3 : HasDerivAt (S E ρ)
          ((zmult E ρ : ℂ) * (-(1 / (y - ρ) ^ 2) + -(1 / (y - (1 - ρ)) ^ 2))) y :=
        ((hasDerivAt_one_div_sub ρ y hp0).add
          (hasDerivAt_one_div_sub (1 - ρ) y hq0)).const_mul (zmult E ρ : ℂ)
      have h4 : S' E ρ y =
          (zmult E ρ : ℂ) * (-(1 / (y - ρ) ^ 2) + -(1 / (y - (1 - ρ)) ^ 2)) := by
        simp only [S']; ring
      rw [h4]; exact h3
  have hg' : ∀ ρ y, y ∈ Metric.ball z₀ r →
      ‖S' E ρ y‖ ≤ 5 / c ^ 2 * ((zmult E ρ : ℝ) / (1 + ‖ρ‖) ^ 2) := by
    intro ρ y hy
    by_cases hm : zmult E ρ = 0
    · simp [S', hm]
    · obtain ⟨hp, hq⟩ := hpq y hy ρ hm
      exact (term_bounds hc (by positivity) (zmult E ρ) hp hq).1
  have hg0 : Summable (fun ρ => S E ρ z₀) := by
    refine Summable.of_norm_bounded (hsum.mul_left (2 * ‖2 * z₀ - 1‖ / c ^ 2)) ?_
    intro ρ
    by_cases hm : zmult E ρ = 0
    · simp [S, hm]
    · obtain ⟨hp, hq⟩ := hpq z₀ (Metric.mem_ball_self hr) ρ hm
      have h := (term_bounds hc (by positivity) (zmult E ρ) hp hq).2
      have e : (z₀ - ρ) + (z₀ - (1 - ρ)) = 2 * z₀ - 1 := by ring
      rw [e] at h
      exact h
  have hD : HasDerivAt (fun z => ∑' ρ, S E ρ z) (∑' ρ, S' E ρ z₀) z₀ :=
    hasDerivAt_tsum_of_isPreconnected (g := S E) (g' := S' E) (hsum.mul_left (5 / c ^ 2))
      Metric.isOpen_ball (convex_ball z₀ r).isPreconnected hg hg' (Metric.mem_ball_self hr) hg0
      (Metric.mem_ball_self hr)
  have H1 := hHL z₀ hz₀
  have H2 : HasSum (fun ρ : ℂ => (zmult E ρ : ℂ) / (z₀ - (1 - ρ)) ^ 2)
      (-deriv (logDeriv E) z₀) := by
    have h : (fun ρ : ℂ => (zmult E ρ : ℂ) / (z₀ - (1 - ρ)) ^ 2) =
        (fun ρ : ℂ => (zmult E ρ : ℂ) / (z₀ - ρ) ^ 2) ∘ (Equiv.subLeft (1 : ℂ)) := by
      funext ρ
      simp only [Function.comp_apply, Equiv.subLeft_apply, zmult_symm hsymm]
    rw [h]; exact (Equiv.hasSum_iff _).2 H1
  have H3 : HasSum (fun ρ => S' E ρ z₀)
      (-(-deriv (logDeriv E) z₀ + -deriv (logDeriv E) z₀)) := (H1.add H2).neg
  have H4 : ∑' ρ, S' E ρ z₀ = 2 * deriv (logDeriv E) z₀ := by
    rw [H3.tsum_eq]; ring
  rw [H4] at hD
  exact ⟨hg0, hD⟩

/-! ### Oddness under z ↦ 1 - z -/

lemma S_one_sub (ρ z : ℂ) : S E ρ (1 - z) = -S E ρ z := by
  have e1 : 1 - z - ρ = -(z - (1 - ρ)) := by ring
  have e2 : 1 - z - (1 - ρ) = -(z - ρ) := by ring
  simp only [S, e1, e2, one_div, inv_neg]; ring

lemma logDeriv_one_sub (hsymm : ∀ s, E (1 - s) = E s) (z : ℂ) :
    logDeriv E (1 - z) = -logDeriv E z := by
  have h : (fun s : ℂ => E (1 - s)) = E := funext hsymm
  have hd : deriv E z = -deriv E (1 - z) := by
    have := deriv_comp_const_sub E 1 z
    rw [h] at this
    exact this
  rw [logDeriv_apply, logDeriv_apply, hsymm, hd]; ring

/-! ### Main theorems -/

theorem logDeriv_symm {E : ℂ → ℂ} (hE : Differentiable ℂ E) (hne : ∃ z, E z ≠ 0)
    (hsymm : ∀ s, E (1 - s) = E s)
    (hsum : Summable (fun ρ : ℂ ↦ (zmult E ρ : ℝ) / (1 + ‖ρ‖) ^ 2))
    (hHL : ∀ z, E z ≠ 0 →
      HasSum (fun ρ : ℂ ↦ (zmult E ρ : ℂ) / (z - ρ) ^ 2) (-deriv (logDeriv E) z)) :
    ∀ z, E z ≠ 0 →
      HasSum (fun ρ : ℂ ↦ (zmult E ρ : ℂ) * (1 / (z - ρ) + 1 / (z - (1 - ρ))))
        (2 * logDeriv E z) := by
  have hUo : IsOpen {z : ℂ | E z ≠ 0} := isOpen_ne_fun hE.continuous continuous_const
  have hUc : IsPreconnected {z : ℂ | E z ≠ 0} := by
    have hcount : ({z : ℂ | E z = 0}).Countable := by
      refine hsum.countable_support.mono ?_
      intro ρ hρ
      have hm : zmult E ρ ≠ 0 := (zmult_ne_zero_iff hE hne ρ).2 hρ
      have hm' : (0 : ℝ) < zmult E ρ := by exact_mod_cast Nat.pos_of_ne_zero hm
      have : (0 : ℝ) < (zmult E ρ : ℝ) / (1 + ‖ρ‖) ^ 2 := by positivity
      exact this.ne'
    have hconn : IsConnected ({z : ℂ | E z = 0}ᶜ) :=
      Set.Countable.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hcount
    exact hconn.isPreconnected
  have hloc := fun z (hz : E z ≠ 0) => local_hasDerivAt hE hne hsymm hsum hHL hz
  set D : ℂ → ℂ := fun z => 2 * logDeriv E z - ∑' ρ, S E ρ z with hDdef
  have hderiv : ∀ z, E z ≠ 0 → HasDerivAt D 0 z := by
    intro z hz
    have hl : DifferentiableAt ℂ (logDeriv E) z :=
      ((hE.analyticAt z).deriv.differentiableAt).div (hE z) hz
    have h1 := (hl.hasDerivAt.const_mul (2 : ℂ)).sub (hloc z hz).2
    have e : 2 * deriv (logDeriv E) z - 2 * deriv (logDeriv E) z = 0 := sub_self _
    rw [e] at h1
    exact h1
  have hconst : ∀ x y, E x ≠ 0 → E y ≠ 0 → D x = D y := fun x y hx hy =>
    hUo.is_const_of_deriv_eq_zero hUc
      (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hderiv z hz).deriv) hx hy
  have hodd : ∀ z, D (1 - z) = -D z := by
    intro z
    simp only [hDdef, logDeriv_one_sub hsymm, S_one_sub, tsum_neg]; ring
  intro z hz
  have hz' : E (1 - z) ≠ 0 := by rw [hsymm]; exact hz
  have h2 : D z + D z = 0 := by
    have := hconst (1 - z) z hz' hz
    rw [hodd] at this
    linear_combination -this
  have h0 : D z = 0 := by linear_combination (1 / 2 : ℂ) * h2
  have hF : ∑' ρ, S E ρ z = 2 * logDeriv E z := by
    have : 2 * logDeriv E z - ∑' ρ, S E ρ z = 0 := h0
    linear_combination -this
  have := (hloc z hz).1.hasSum
  rw [hF] at this
  exact this

theorem re_logDeriv_critical {E : ℂ → ℂ} (hE : Differentiable ℂ E) (hne : ∃ z, E z ≠ 0)
    (hsymm : ∀ s, E (1 - s) = E s)
    (hsum : Summable (fun ρ : ℂ ↦ (zmult E ρ : ℝ) / (1 + ‖ρ‖) ^ 2))
    (hHL : ∀ z, E z ≠ 0 →
      HasSum (fun ρ : ℂ ↦ (zmult E ρ : ℂ) / (z - ρ) ^ 2) (-deriv (logDeriv E) z))
    (hcrit : ∀ ρ, E ρ = 0 → ρ.re = 1 / 2) {σ : ℝ} (hσ : 1 / 2 < σ) :
    HasSum (fun ρ : ℂ ↦ (zmult E ρ : ℝ) / ‖(σ : ℂ) - ρ‖ ^ 2)
      ((logDeriv E σ).re / (σ - 1 / 2)) := by
  have hσE : E σ ≠ 0 := by
    intro h
    have := hcrit σ h
    rw [Complex.ofReal_re] at this
    linarith
  have H := logDeriv_symm hE hne hsymm hsum hHL σ hσE
  have hterm : ∀ ρ : ℂ,
      ((zmult E ρ : ℂ) * (1 / ((σ : ℂ) - ρ) + 1 / ((σ : ℂ) - (1 - ρ)))).re =
        2 * (σ - 1 / 2) * ((zmult E ρ : ℝ) / ‖(σ : ℂ) - ρ‖ ^ 2) := by
    intro ρ
    by_cases hm : zmult E ρ = 0
    · simp [hm]
    · have hρ := hcrit ρ ((zmult_ne_zero_iff hE hne ρ).1 hm)
      have h1 : (σ : ℂ) - (1 - ρ) = (starRingEnd ℂ) ((σ : ℂ) - ρ) := by
        apply Complex.ext
        · have : (σ - (1 - ρ.re) : ℝ) = σ - ρ.re := by rw [hρ]; ring
          simpa using this
        · simp
      have hwre : ((σ : ℂ) - ρ).re = σ - 1 / 2 := by simp [hρ]
      have h2 : 1 / ((σ : ℂ) - ρ) + 1 / (starRingEnd ℂ) ((σ : ℂ) - ρ) =
          ((2 * (σ - 1 / 2) / ‖(σ : ℂ) - ρ‖ ^ 2 : ℝ) : ℂ) := by
        have e : 1 / ((σ : ℂ) - ρ) + 1 / (starRingEnd ℂ) ((σ : ℂ) - ρ) =
            ((σ : ℂ) - ρ)⁻¹ + (starRingEnd ℂ) (((σ : ℂ) - ρ)⁻¹) := by
          rw [map_inv₀, one_div, one_div]
        rw [e, Complex.add_conj, Complex.inv_re, Complex.normSq_eq_norm_sq, hwre]
        push_cast; ring
      have h3 : (zmult E ρ : ℂ) = ((zmult E ρ : ℝ) : ℂ) := (Complex.ofReal_natCast _).symm
      rw [h1, h2, h3, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have H' : HasSum (fun ρ : ℂ => 2 * (σ - 1 / 2) * ((zmult E ρ : ℝ) / ‖(σ : ℂ) - ρ‖ ^ 2))
      (2 * logDeriv E σ).re := by
    have h0 := Complex.hasSum_re H
    simp only [hterm] at h0
    exact h0
  have hpos : (0 : ℝ) < 2 * (σ - 1 / 2) := by linarith
  have hne' : σ - 1 / 2 ≠ 0 := by intro h; linarith
  have H3 := H'.mul_left ((2 * (σ - 1 / 2))⁻¹)
  have ef : (fun ρ : ℂ ↦ (zmult E ρ : ℝ) / ‖(σ : ℂ) - ρ‖ ^ 2) =
      fun ρ : ℂ => (2 * (σ - 1 / 2))⁻¹ *
        (2 * (σ - 1 / 2) * ((zmult E ρ : ℝ) / ‖(σ : ℂ) - ρ‖ ^ 2)) := by
    funext ρ
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have ev : (logDeriv E σ).re / (σ - 1 / 2) =
      (2 * (σ - 1 / 2))⁻¹ * (2 * logDeriv E σ).re := by
    have : (2 * logDeriv E (σ : ℂ)).re = 2 * (logDeriv E σ).re := by simp
    rw [this]; field_simp
  rw [ef, ev]
  exact H3

end Chebotarev.LDS

#print axioms Chebotarev.LDS.logDeriv_symm
#print axioms Chebotarev.LDS.re_logDeriv_critical
