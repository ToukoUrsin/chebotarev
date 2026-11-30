/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.GrowthOrderOne

/-!
# Entire functions of order at most one: closure lemmas (Stage 2)

Ord1 f means: for every ε > 0 there is C with ‖f z‖ ≤ C exp (‖z‖ ^ (1 + ε)) for all z.
The class is closed under sums, products, scalar multiples, finite sums and products, powers,
affine substitutions z ↦ c z + a and divided differences (for entire functions), and contains
constants, z, exp (c z), 1/Γ, 1/Γ_ℝ and 1/Γ_ℂ.
-/

namespace Chebotarev.S2.GrowthA

/-- Growth of order at most one. -/
def Ord1 (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))

/-- (k R + m)^a ≤ R^b + B on R ≥ 0 when 0 < a < b. -/
lemma absorb (a b k m : ℝ) (ha : 0 < a) (hab : a < b) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    ∃ B : ℝ, ∀ R : ℝ, 0 ≤ R → (k * R + m) ^ a ≤ R ^ b + B := by
  have hd : 0 < b - a := sub_pos.mpr hab
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (k + m) ^ a := ⟨_, rfl⟩
  have hkm : 0 ≤ k + m := add_nonneg hk hm
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.rpow_nonneg hkm _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 1 (c ^ (1 / (b - a))) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ le_max_left _ _
  have hT2 : c ^ (1 / (b - a)) ≤ T := hT ▸ le_max_right _ _
  have hT0 : 0 ≤ T := by linarith
  have hB0 : 0 ≤ (k * T + m) ^ a :=
    Real.rpow_nonneg (add_nonneg (mul_nonneg hk hT0) hm) _
  refine ⟨(k * T + m) ^ a, fun R hR => ?_⟩
  rcases le_total R T with h | h
  · have h1 : (k * R + m) ^ a ≤ (k * T + m) ^ a :=
      Real.rpow_le_rpow (add_nonneg (mul_nonneg hk hR) hm)
        (by nlinarith [mul_le_mul_of_nonneg_left h hk]) ha.le
    have h2 : 0 ≤ R ^ b := Real.rpow_nonneg hR _
    linarith
  · have hR1 : 1 ≤ R := hT1.trans h
    have hR0 : 0 < R := by linarith
    have h1 : k * R + m ≤ (k + m) * R := by nlinarith
    have h2 : (k * R + m) ^ a ≤ c * R ^ a := by
      rw [hc, ← Real.mul_rpow hkm hR0.le]
      exact Real.rpow_le_rpow (add_nonneg (mul_nonneg hk hR) hm) h1 ha.le
    have h3 : c ≤ R ^ (b - a) := by
      calc c = (c ^ (1 / (b - a))) ^ (b - a) := by
            rw [← Real.rpow_mul hc0, one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
        _ ≤ R ^ (b - a) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hc0 _) (hT2.trans h) hd.le
    have h4 : R ^ b = R ^ (b - a) * R ^ a := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    have h5 : 0 ≤ R ^ a := Real.rpow_nonneg hR _
    have h6 := mul_le_mul_of_nonneg_right h3 h5
    linarith

lemma const_nonneg {f : ℂ → ℂ} {C ε : ℝ}
    (h : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε))) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg (f 0)).trans (h 0)) (Real.exp_pos _)

lemma one_le_E (z : ℂ) (ε : ℝ) : 1 ≤ Real.exp (‖z‖ ^ (1 + ε)) :=
  Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) _)

/-- Master criterion: a bound by C exp ((k ‖z‖ + m)^(1+ε)) for every ε suffices. -/
lemma Ord1.of_le {f : ℂ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C k m : ℝ, 0 ≤ k ∧ 0 ≤ m ∧
      ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((k * ‖z‖ + m) ^ (1 + ε))) : Ord1 f := by
  intro ε hε
  obtain ⟨C, k, m, hk, hm, hf⟩ := h (ε / 2) (by positivity)
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (f 0)).trans (hf 0)) (Real.exp_pos _)
  obtain ⟨B, hB⟩ := absorb (1 + ε / 2) (1 + ε) k m (by positivity) (by linarith) hk hm
  refine ⟨C * Real.exp B, fun z => (hf z).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add, add_comm B]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hB _ (norm_nonneg z))) hC

lemma Ord1.const (c : ℂ) : Ord1 (fun _ => c) := fun ε _ =>
  ⟨‖c‖, fun z => le_mul_of_one_le_right (norm_nonneg c) (one_le_E z ε)⟩

lemma Ord1.add {f g : ℂ → ℂ} (hf : Ord1 f) (hg : Ord1 g) : Ord1 (fun z => f z + g z) := by
  intro ε hε
  obtain ⟨C1, h1⟩ := hf ε hε
  obtain ⟨C2, h2⟩ := hg ε hε
  refine ⟨C1 + C2, fun z => ?_⟩
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C1 * Real.exp (‖z‖ ^ (1 + ε)) + C2 * Real.exp (‖z‖ ^ (1 + ε)) :=
        add_le_add (h1 z) (h2 z)
    _ = _ := by ring

lemma Ord1.const_mul {f : ℂ → ℂ} (c : ℂ) (hf : Ord1 f) : Ord1 (fun z => c * f z) := by
  intro ε hε
  obtain ⟨C, h⟩ := hf ε hε
  refine ⟨‖c‖ * C, fun z => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg c)

lemma Ord1.neg {f : ℂ → ℂ} (hf : Ord1 f) : Ord1 (fun z => -f z) := by
  intro ε hε
  obtain ⟨C, h⟩ := hf ε hε
  exact ⟨C, fun z => by rw [norm_neg]; exact h z⟩

lemma Ord1.sub {f g : ℂ → ℂ} (hf : Ord1 f) (hg : Ord1 g) : Ord1 (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Ord1.mul {f g : ℂ → ℂ} (hf : Ord1 f) (hg : Ord1 g) : Ord1 (fun z => f z * g z) := by
  intro ε hε
  obtain ⟨C1, h1⟩ := hf (ε / 2) (by positivity)
  obtain ⟨C2, h2⟩ := hg (ε / 2) (by positivity)
  have hC1 := const_nonneg h1
  have hC2 := const_nonneg h2
  obtain ⟨B, hB⟩ := GO.absorb_pow ε 2 hε (by norm_num)
  refine ⟨C1 * C2 * Real.exp B, fun z => ?_⟩
  rw [norm_mul]
  calc ‖f z‖ * ‖g z‖
      ≤ (C1 * Real.exp (‖z‖ ^ (1 + ε / 2))) * (C2 * Real.exp (‖z‖ ^ (1 + ε / 2))) :=
        mul_le_mul (h1 z) (h2 z) (norm_nonneg _) ((norm_nonneg _).trans (h1 z))
    _ = C1 * C2 * Real.exp (2 * ‖z‖ ^ (1 + ε / 2)) := by
        rw [two_mul, Real.exp_add]; ring
    _ ≤ C1 * C2 * Real.exp (B + ‖z‖ ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hB _ (norm_nonneg z)))
          (mul_nonneg hC1 hC2)
    _ = _ := by rw [Real.exp_add]; ring

lemma Ord1.mul_const {f : ℂ → ℂ} (hf : Ord1 f) (c : ℂ) : Ord1 (fun z => f z * c) :=
  hf.mul (Ord1.const c)

lemma Ord1.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ s, Ord1 (f i)) :
    Ord1 (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ord1.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Ord1.prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ s, Ord1 (f i)) :
    Ord1 (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ord1.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Ord1.pow {f : ℂ → ℂ} (hf : Ord1 f) (n : ℕ) : Ord1 (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using Ord1.const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

/-- Affine substitution z ↦ c z + a. -/
lemma Ord1.comp_affine {f : ℂ → ℂ} (hf : Ord1 f) (c a : ℂ) :
    Ord1 (fun z => f (c * z + a)) := by
  apply Ord1.of_le
  intro ε hε
  obtain ⟨C, h⟩ := hf ε hε
  have hC := const_nonneg h
  refine ⟨C, ‖c‖, ‖a‖, norm_nonneg _, norm_nonneg _, fun z => (h _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
  calc ‖c * z + a‖ ≤ ‖c * z‖ + ‖a‖ := norm_add_le _ _
    _ = ‖c‖ * ‖z‖ + ‖a‖ := by rw [norm_mul]

/-- Shift z ↦ z + a. -/
lemma Ord1.comp_add {f : ℂ → ℂ} (hf : Ord1 f) (a : ℂ) : Ord1 (fun z => f (z + a)) := by
  simpa only [one_mul] using hf.comp_affine 1 a

lemma Ord1.exp_mul (c : ℂ) : Ord1 (fun z => Complex.exp (c * z)) := by
  apply Ord1.of_le
  intro ε hε
  refine ⟨1, ‖c‖, 1, norm_nonneg _, zero_le_one, fun z => ?_⟩
  rw [Complex.norm_exp, one_mul]
  apply Real.exp_le_exp.mpr
  have h1 : (c * z).re ≤ ‖c‖ * ‖z‖ := (Complex.re_le_norm _).trans (norm_mul c z).le
  have h2 : (1 : ℝ) ≤ ‖c‖ * ‖z‖ + 1 :=
    le_add_of_nonneg_left (mul_nonneg (norm_nonneg c) (norm_nonneg z))
  have h3 : ‖c‖ * ‖z‖ + 1 ≤ (‖c‖ * ‖z‖ + 1) ^ (1 + ε) :=
    Real.self_le_rpow_of_one_le h2 (by linarith)
  linarith

/-- a^z for a real base a > 0. -/
lemma Ord1.const_cpow (a : ℝ) (ha : 0 < a) : Ord1 (fun z => (a : ℂ) ^ z) := by
  have h : (fun z : ℂ => (a : ℂ) ^ z) = fun z : ℂ => Complex.exp (Complex.log (a : ℂ) * z) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
  rw [h]
  exact Ord1.exp_mul _

lemma Ord1.id : Ord1 (fun z => z) := by
  apply Ord1.of_le
  intro ε hε
  refine ⟨1, 1, 1, zero_le_one, zero_le_one, fun z => ?_⟩
  rw [one_mul, one_mul]
  have h2 : (1 : ℝ) ≤ ‖z‖ + 1 := by linarith [norm_nonneg z]
  have h3 := Real.self_le_rpow_of_one_le h2 (show (1 : ℝ) ≤ 1 + ε by linarith)
  have h4 := Real.add_one_le_exp ((‖z‖ + 1) ^ (1 + ε))
  linarith

lemma ord1_inv_Gamma : Ord1 (fun s => (Complex.Gamma s)⁻¹) := GO.inv_Gamma_order_one

lemma ord1_inv_Gammaℝ : Ord1 (fun s => (Complex.Gammaℝ s)⁻¹) := by
  have h : (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) = fun s : ℂ =>
      Complex.exp ((Complex.log (Real.pi : ℂ) / 2) * s) *
        (Complex.Gamma ((1 / 2 : ℂ) * s + 0))⁻¹ := by
    funext s
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have e1 : -(Complex.log (Real.pi : ℂ) * (-s / 2)) = Complex.log (Real.pi : ℂ) / 2 * s := by
      ring
    have e2 : (1 / 2 : ℂ) * s + 0 = s / 2 := by ring
    rw [Complex.Gammaℝ_def, mul_inv, Complex.cpow_def_of_ne_zero hpi, ← Complex.exp_neg, e1, e2]
  rw [h]
  exact (Ord1.exp_mul _).mul (ord1_inv_Gamma.comp_affine _ _)

lemma ord1_inv_Gammaℂ : Ord1 (fun s => (Complex.Gammaℂ s)⁻¹) := by
  have h : (fun s : ℂ => (Complex.Gammaℂ s)⁻¹) = fun s : ℂ =>
      (2⁻¹ : ℂ) * (Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * s) *
        (Complex.Gamma s)⁻¹) := by
    funext s
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have e1 : -(Complex.log (2 * (Real.pi : ℂ)) * -s) =
        Complex.log (2 * (Real.pi : ℂ)) * s := by ring
    rw [Complex.Gammaℂ_def, mul_inv, mul_inv, Complex.cpow_def_of_ne_zero hpi,
      ← Complex.exp_neg, e1, mul_assoc]
  rw [h]
  exact ((Ord1.exp_mul _).mul ord1_inv_Gamma).const_mul _

/-- Divided differences of an entire function of order ≤ 1 have order ≤ 1 (maximum modulus on
the unit disc around a). -/
lemma Ord1.dividedDifference {h : ℂ → ℂ} (hh : Ord1 h) (hd : Differentiable ℂ h) (a : ℂ) :
    Ord1 (_root_.dslope h a) := by
  obtain ⟨C0, hC0⟩ := hh 1 one_pos
  have hC00 := const_nonneg hC0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C0 * Real.exp ((‖a‖ + 1) ^ (1 + (1 : ℝ))) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg hC00 (Real.exp_pos _).le
  have hdd : Differentiable ℂ (_root_.dslope h a) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (s := Set.univ) (c := a) (f := h)
      (by simp)).mpr hd.differentiableOn
  have hfar : ∀ z : ℂ, 1 ≤ ‖z - a‖ → ‖_root_.dslope h a z‖ ≤ ‖h z‖ + ‖h a‖ := by
    intro z hz
    have hne : z ≠ a := by
      rintro rfl
      rw [sub_self, norm_zero] at hz
      linarith
    rw [dslope_of_ne _ hne, slope_def_field, norm_div]
    calc ‖h z - h a‖ / ‖z - a‖ ≤ ‖h z - h a‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) one_pos hz
      _ = ‖h z - h a‖ := div_one _
      _ ≤ _ := norm_sub_le _ _
  have hball : ∀ z : ℂ, ‖z - a‖ ≤ 1 → ‖h z‖ ≤ M := by
    intro z hz
    rw [hM]
    refine (hC0 z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC00)
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
    calc ‖z‖ = ‖a + (z - a)‖ := by congr 1; ring
      _ ≤ ‖a‖ + ‖z - a‖ := norm_add_le _ _
      _ ≤ ‖a‖ + 1 := by linarith
  have hnear : ∀ z : ℂ, ‖z - a‖ ≤ 1 → ‖_root_.dslope h a z‖ ≤ M + ‖h a‖ := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball a 1)
      Metric.isBounded_ball hdd.diffContOnCl ?_ ?_
    · intro w hw
      rw [frontier_ball a one_ne_zero, mem_sphere_iff_norm] at hw
      have h1 := hfar w hw.ge
      have h2 := hball w hw.le
      linarith
    · rw [closure_ball a one_ne_zero, mem_closedBall_iff_norm]
      exact hz
  have hall : ∀ z : ℂ, ‖_root_.dslope h a z‖ ≤ ‖h z‖ + (M + ‖h a‖) := by
    intro z
    rcases le_total 1 ‖z - a‖ with hz | hz
    · have := hfar z hz
      linarith
    · have := hnear z hz
      linarith [norm_nonneg (h z)]
  intro ε hε
  obtain ⟨C, hC⟩ := hh ε hε
  refine ⟨C + (M + ‖h a‖), fun z => (hall z).trans ?_⟩
  have h1 := one_le_E z ε
  have h2 : 0 ≤ M + ‖h a‖ := add_nonneg hM0 (norm_nonneg _)
  have h3 := le_mul_of_one_le_right h2 h1
  have h4 := hC z
  rw [add_mul]
  linarith

end Chebotarev.S2.GrowthA

#print axioms Chebotarev.S2.GrowthA.Ord1.dividedDifference
#print axioms Chebotarev.S2.GrowthA.ord1_inv_Gammaℝ
#print axioms Chebotarev.S2.GrowthA.ord1_inv_Gammaℂ
