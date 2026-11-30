/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs
import Chebotarev.Stage2.Defs
import Chebotarev.TheoremA
import Chebotarev.SmallLemmas
import Chebotarev.DedekindLogA
import Chebotarev.BadPrimesB
import Chebotarev.HadamardLiteD
import Chebotarev.PsiTheta
import Chebotarev.Stage2.EngineS
import Chebotarev.Stage2.CharDirichlet
import Chebotarev.Stage2.ArtinValue
import Chebotarev.Stage2.BadPrimesRelS
import Chebotarev.Stage2.Frobenius

/-!
# Stage 2, abelian case, core assembly (part 1)

Chebotarev.S2.AbA.hasSmallFrobPrime_of_family: the Stage 2 engine
(Chebotarev.S2.EngineS.exists_sel_le_of_factors) instantiated with the characters of an abelian
extension L/E, where the character family (values on ideals of E), the entire functions f ρ and
the zero data of their product F are still abstract hypotheses.  Nothing here uses class field
theory beyond the definition of primeArtinValue; the final file AbelianA.lean supplies the
hypotheses from upstream's conductorRayRealization.
-/

open scoped NumberField
open Chebotarev NumberField IsDedekindDomain DedekindZetaZeroFree.AbelianQuotient

namespace Chebotarev.S2.AbA

open Classical in
/-- **Core of the abelian case.**  Let L/E be abelian, c ρ (ρ a character of Gal(L/E)) completely
multiplicative bounded functions on the ideals of E whose values at primes are the Artin values,
f ρ entire of order at most one with f 1 = (s-1) ζ_E and f ρ = L(s, c ρ) for ρ ≠ 1 on Re s > 1,
and F = ∏ ρ, f ρ with the zero data of F as in Chebotarev.ZD.zeroData.  Then every σ in Gal(L/E)
is the Frobenius of a small prime. -/
theorem hasSmallFrobPrime_of_family (E L : Type) [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] [IsAbelianGalois E L] [Fintype (ComplexDual (L ≃ₐ[E] L))]
    (hdeg : 1 < Module.finrank ℚ L) (σ : L ≃ₐ[E] L)
    (c : ComplexDual (L ≃ₐ[E] L) → Ideal (𝓞 E) → ℂ)
    (hmul : ∀ ρ I J, c ρ (I * J) = c ρ I * c ρ J) (htop : ∀ ρ, c ρ ⊤ = 1)
    (hbot : ∀ ρ, c ρ ⊥ = 0) (hb : ∀ ρ I, ‖c ρ I‖ ≤ 1)
    (hprime : ∀ (ρ : ComplexDual (L ≃ₐ[E] L)) (p : HeightOneSpectrum (𝓞 E))
      (W : HeightOneSpectrum (𝓞 L)), W.asIdeal.LiesOver p.asIdeal →
      c ρ p.asIdeal = primeArtinValue ρ W)
    (f : ComplexDual (L ≃ₐ[E] L) → ℂ → ℂ)
    (hfd : ∀ ρ, Differentiable ℂ (f ρ))
    (hfg : ∀ ρ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f ρ z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε)))
    (hζ : ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : Ideal (𝓞 E) ↦ c 1 I * (Ideal.absNorm I : ℂ) ^ (-s)) (dedekindZeta E s))
    (hf1 : ∀ s : ℂ, 1 < s.re → f 1 s = (s - 1) * dedekindZeta E s)
    (hfρ : ∀ ρ, ρ ≠ 1 → ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : Ideal (𝓞 E) ↦ c ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f ρ s))
    (F : ℂ → ℂ) (hF : ∀ z, F z = ∏ ρ, f ρ z)
    (hZ : ∃ M : ℂ → ℝ, (∀ ρ, (zmult F ρ : ℝ) ≤ M ρ) ∧
      (∀ ρ, M ρ ≠ 0 → ρ.re = 1 / 2 ∨ ∃ k : ℕ, ρ = -(k : ℂ)) ∧
      (∀ k : ℕ, M (-(k : ℂ)) ≤ (InfinitePlace.nrComplexPlaces L : ℝ)
          + (if Even k then (InfinitePlace.nrRealPlaces L : ℝ) else 0)) ∧
      Summable (fun ρ : ℂ ↦ if ρ.re = 1 / 2 then M ρ / ‖ρ + 1‖ ^ 2 else 0) ∧
      ∑' ρ : ℂ, (if ρ.re = 1 / 2 then M ρ / ‖ρ + 1‖ ^ 2 else 0)
        ≤ 1 + Real.log |(discr L : ℝ)| / 3
          - ((Real.log Real.pi + 1 / 2) / 3 * (InfinitePlace.nrRealPlaces L : ℝ)
            + 2 * (Real.log (2 * Real.pi) - 1 / 2) / 3 * (InfinitePlace.nrComplexPlaces L : ℝ))) :
    HasSmallFrobPrime E L σ
      ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2) := by
  obtain ⟨M, hFM, hzeros, htriv, hcritsum, hcrit⟩ := hZ
  -- the Dirichlet series of the second logarithmic derivatives
  have hlog2 : ∀ (ρ : ComplexDual (L ≃ₐ[E] L)) (s : ℂ), s.re = 2 → f ρ s ≠ 0 ∧
      deriv (logDeriv (f ρ)) s = ∑' i : PP E, c ρ i.1.asIdeal ^ (i.2 + 1) *
        ((((i.2 : ℝ) + 1) * ppLog i ^ 2 : ℝ) : ℂ) * (ppNorm i : ℂ) ^ (-s)
        - (if ρ = 1 then 1 / (s - 1) ^ 2 else 0) := by
    intro ρ s hs
    have hs1 : 1 < s.re := by rw [hs]; norm_num
    by_cases hρ : ρ = 1
    · subst hρ
      obtain ⟨h1, -, h3⟩ := CD.deriv_logDeriv_of_multiplicative_poleRemoved E (c 1) (hmul 1)
        (htop 1) (hbot 1) (hb 1) (dedekindZeta E) hζ (f 1) hf1 hs1
      refine ⟨h1, ?_⟩
      rw [h3, ite_eq_left rfl]
      ring
    · obtain ⟨h1, -, h3⟩ := CD.deriv_logDeriv_of_multiplicative E (c ρ) (hmul ρ)
        (htop ρ) (hbot ρ) (hb ρ) (f ρ) (hfρ ρ hρ) hs1
      refine ⟨h1, ?_⟩
      rw [h3, ite_eq_right hρ, sub_zero]
  -- Hadamard expansions of the factors
  have HL : ∀ ρ : ComplexDual (L ≃ₐ[E] L),
      Summable (fun z : ℂ ↦ (zmult (f ρ) z : ℝ) / (1 + ‖z‖) ^ 2) ∧
        ∀ z, f ρ z ≠ 0 → HasSum (fun w : ℂ ↦ (zmult (f ρ) w : ℂ) / (z - w) ^ 2)
          (-deriv (logDeriv (f ρ)) z) := fun ρ ↦
    HLD.hadamard_lite_order_one (hfd ρ) ⟨2, (hlog2 ρ 2 (by simp)).1⟩ (hfg ρ)
  -- orthogonality at clean primes whose Frobenius is not σ
  have horth : ∀ i : PP E, (i.2 = 0 ∧ IsCleanPrime L i.1.asIdeal) →
      ¬ (∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver i.1.asIdeal ∧ IsArithFrobAt (𝓞 E) σ Q) →
      ∑ ρ : ComplexDual (L ≃ₐ[E] L),
        (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * c ρ i.1.asIdeal ^ (i.2 + 1) = 0 := by
    rintro ⟨v, k⟩ ⟨hk, hclean⟩ hsel
    simp only at hk
    subst hk
    have := v.isPrime
    obtain ⟨⟨Q, hQ, hQo⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    let W : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, hQne⟩
    have hWo : W.asIdeal.LiesOver v.asIdeal := hQo
    have hram : W.asIdeal.ramificationIdx (𝓞 E) = 1 :=
      (Frob.ramificationIdx_eq_one_of_int E L (hclean.2.2.2 Q hQ hQo)).1
    have hsum := AV.sum_conj_mul_primeArtinValue E L σ W hram
    have hnot : ¬ IsArithFrobAt (𝓞 E) σ W.asIdeal := fun h ↦ hsel ⟨Q, hQ, hQo, h⟩
    rw [ite_eq_right hnot] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [zero_add, pow_one]
    rw [hprime ρ v W hWo]
  have hcard : (Fintype.card (ComplexDual (L ≃ₐ[E] L)) : ℝ) = (Module.finrank E L : ℝ) := by
    rw [AV.card_dual (G := L ≃ₐ[E] L), IsGalois.card_aut_eq_finrank]
  have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  have hnr : (Module.finrank ℚ L : ℝ)
      = (InfinitePlace.nrRealPlaces L : ℝ) + 2 * (InfinitePlace.nrComplexPlaces L : ℝ) := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank L
    exact_mod_cast h.symm
  have key : ∃ i : PP E, (i.2 = 0 ∧ IsCleanPrime L i.1.asIdeal) ∧
      (∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver i.1.asIdeal ∧ IsArithFrobAt (𝓞 E) σ Q) ∧
      ppNorm i ≤ (4 * Real.log |(discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2 := by
    refine EngineS.exists_sel_le_of_factors (X := ComplexDual (L ≃ₐ[E] L)) (ι := PP E) f F
      (fun ρ ↦ (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ)) 1
      (fun i ↦ ppNorm i) (fun i ↦ ppLog i) (fun i ↦ ((i.2 : ℝ) + 1) * ppLog i ^ 2)
      (fun ρ i ↦ c ρ i.1.asIdeal ^ (i.2 + 1)) M
      (fun i ↦ ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver i.1.asIdeal ∧ IsArithFrobAt (𝓞 E) σ Q)
      (fun i ↦ i.2 = 0 ∧ IsCleanPrime L i.1.asIdeal)
      |(discr L : ℝ)| (Module.finrank ℚ L : ℝ)
      (InfinitePlace.nrRealPlaces L : ℝ) (InfinitePlace.nrComplexPlaces L : ℝ)
      (SL.three_le_abs_discr L hdeg)
      (by exact_mod_cast (show 2 ≤ Module.finrank ℚ L from hdeg))
      (SL.finrank_le_two_mul_log_discr L hdeg)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hnr hfd hF
      (fun ρ ↦ by rw [RCLike.norm_conj, AV.norm_char_apply])
      (by simp)
      HL (fun i ↦ one_le_ppNorm i) (fun i ↦ ppLog_nonneg i)
      (fun i ↦ by rw [log_ppNorm]; ring)
      (fun x ↦ BPB.finite_ppNorm_le E x)
      (fun ρ i ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb ρ _))
      (DLA.summable_pp E 2 (by norm_num)).1
      ?hlog horth hFM hzeros htriv hcritsum hcrit ?hbad
    case hlog =>
      intro ρ s hs
      obtain ⟨h1, h2⟩ := hlog2 ρ s hs
      refine ⟨h1, h2.trans ?_⟩
      congr 1
      split_ifs <;> rfl
    case hbad =>
      intro x hx
      have h1 := BPRS.bad_prime_powers_bound_rel_psi E L hx
      have h2 := PSI2.psi_sub_theta_le x (by linarith)
      have h3 : (Module.finrank ℚ L : ℝ) * (Chebyshev.psi x - Chebyshev.theta x)
          ≤ 2 * (Module.finrank ℚ L : ℝ) * Real.sqrt x := by nlinarith
      rw [hcard]
      refine le_trans (le_of_eq ?_) (h1.trans (by linarith))
      congr 1
      exact tsum_congr fun i ↦ by split_ifs <;> rfl
  obtain ⟨⟨v, k⟩, ⟨hk, hclean⟩, ⟨Q, hQ, hQo, hfrob⟩, hle⟩ := key
  simp only at hk
  subst hk
  have hu : Q.under (𝓞 E) = v.asIdeal := hQo.over.symm
  refine ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q, hclean.2.2.2 Q hQ hQo, ?_,
    hfrob, ?_⟩
  · rw [hu]; exact hclean.2.2.1
  · rw [hu]
    simpa [ppNorm] using hle

end Chebotarev.S2.AbA

#print axioms Chebotarev.S2.AbA.hasSmallFrobPrime_of_family
