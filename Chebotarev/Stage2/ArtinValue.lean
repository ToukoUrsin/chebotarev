/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import DedekindZetaZeroFree.LFunctions.Hecke.PrimeArtinValues

/-!
# Artin values of ray class characters at unramified primes, and the orthogonality sum

Stage 2 (namespace `Chebotarev.S2.AV`).

For an abelian extension `L/E` of number fields, a character `ρ` of `Gal(L/E)` and a prime `W`
of `L`, upstream's `primeArtinValue ρ W` is `ρ(Frob_W)` if the inertia group of `W` lies in
`ker ρ`, and `0` otherwise.  We prove:

* `norm_primeArtinValue_le`: `‖primeArtinValue ρ W‖ ≤ 1`;
* `primeArtinValue_of_unramified`: at an unramified `W` it equals `ρ τ` for any arithmetic
  Frobenius `τ` at `W`;
* `sum_conj_mul_primeArtinValue`: the orthogonality sum
  `Σ_ρ conj(ρ σ) · primeArtinValue ρ W = [σ is a Frobenius at W] · [L:E]` at an unramified `W`.
-/

open scoped NumberField
open DedekindZetaZeroFree.AbelianQuotient

namespace Chebotarev.S2.AV

/-! ### Characters of a finite abelian group -/

section Group

variable {G : Type*} [Group G] [Finite G]

/-- Values of a character of a finite group have absolute value one. -/
lemma norm_char_apply (ρ : G →* ℂˣ) (g : G) : ‖((ρ g : ℂˣ) : ℂ)‖ = 1 := by
  have h : (ρ g) ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have h2 : ((ρ g : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Nat.card_pos.ne'

/-- Sum of all characters at a group element (any `Fintype` structure on the dual). -/
lemma sum_char_apply [IsMulCommutative G] [Fintype (G →* ℂˣ)] [DecidableEq G] (g : G) :
    ∑ ρ : G →* ℂˣ, ((ρ g : ℂˣ) : ℂ) = if g = 1 then (Nat.card G : ℂ) else 0 := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := fun a b => mul_comm' a b }
  split_ifs with hg
  · subst hg
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  · obtain ⟨ρ₀, hρ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
    have key : ((ρ₀ g : ℂˣ) : ℂ) * ∑ ρ : G →* ℂˣ, ((ρ g : ℂˣ) : ℂ)
        = ∑ ρ : G →* ℂˣ, ((ρ g : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ρ₀) _ _ (fun ρ => by simp)
    have h1 : ((ρ₀ g : ℂˣ) : ℂ) ≠ 1 := fun h => hρ₀ (Units.ext h)
    have h0 : (((ρ₀ g : ℂˣ) : ℂ) - 1) * ∑ ρ : G →* ℂˣ, ((ρ g : ℂˣ) : ℂ) = 0 := by
      rw [sub_mul, key]; ring
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) h1
    · exact h

/-- Orthogonality of characters of a finite abelian group (any `Fintype` structure on the dual). -/
lemma sum_conj_mul [IsMulCommutative G] [Fintype (G →* ℂˣ)] [DecidableEq G] (σ τ : G) :
    ∑ ρ : G →* ℂˣ, (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * ((ρ τ : ℂˣ) : ℂ)
      = if τ = σ then (Nat.card G : ℂ) else 0 := by
  have h : ∀ ρ : G →* ℂˣ, (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * ((ρ τ : ℂˣ) : ℂ)
      = ((ρ (σ⁻¹ * τ) : ℂˣ) : ℂ) := by
    intro ρ
    rw [← Complex.inv_eq_conj (norm_char_apply ρ σ), map_mul, map_inv, Units.val_mul,
      Units.val_inv_eq_inv_val]
  rw [Finset.sum_congr rfl (fun ρ _ => h ρ), sum_char_apply]
  have hiff : σ⁻¹ * τ = 1 ↔ τ = σ := by rw [inv_mul_eq_one, eq_comm]
  by_cases hτ : τ = σ
  · rw [if_pos hτ, if_pos (hiff.mpr hτ)]
  · rw [if_neg hτ, if_neg (fun h => hτ (hiff.mp h))]

end Group

/-! ### Artin values -/

section Artin

variable (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
  [IsAbelianGalois E L]

/-- At a prime of `L` unramified over `E` the inertia group is trivial. -/
lemma inertia_eq_bot (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hW : W.asIdeal.ramificationIdx (𝓞 E) = 1) :
    Ideal.inertia (L ≃ₐ[E] L) W.asIdeal = ⊥ := by
  have h := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[E] L)
    (W.asIdeal.under (𝓞 E)) W.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (W.asIdeal.under (𝓞 E)) W.asIdeal (L ≃ₐ[E] L),
    hW] at h
  exact Subgroup.eq_bot_of_card_eq _ h

/-- The chosen Frobenius of upstream is an arithmetic Frobenius. -/
lemma isArithFrobAt_arithmeticFrobeniusAt (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    IsArithFrobAt (𝓞 E) (ClassFieldTheory.arithmeticFrobeniusAt (K := E) W) W.asIdeal :=
  IsArithFrobAt.arithFrobAt (𝓞 E) (L ≃ₐ[E] L) W.asIdeal

/-- At an unramified prime the arithmetic Frobenius is unique. -/
lemma isArithFrobAt_iff_eq (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hW : W.asIdeal.ramificationIdx (𝓞 E) = 1) (τ : L ≃ₐ[E] L) :
    IsArithFrobAt (𝓞 E) τ W.asIdeal ↔ ClassFieldTheory.arithmeticFrobeniusAt (K := E) W = τ := by
  constructor
  · intro hτ
    have h := (isArithFrobAt_arithmeticFrobeniusAt E L W).mul_inv_mem_inertia hτ
    rw [inertia_eq_bot E L W hW, Subgroup.mem_bot] at h
    exact mul_inv_eq_one.mp h
  · rintro rfl
    exact isArithFrobAt_arithmeticFrobeniusAt E L W

theorem norm_primeArtinValue_le (ρ : ComplexDual (L ≃ₐ[E] L))
    (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) : ‖primeArtinValue ρ W‖ ≤ 1 := by
  unfold primeArtinValue
  split_ifs
  · exact (norm_char_apply ρ _).le
  · simp

theorem primeArtinValue_of_unramified (ρ : ComplexDual (L ≃ₐ[E] L))
    (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hW : W.asIdeal.ramificationIdx (𝓞 E) = 1) (τ : L ≃ₐ[E] L)
    (hτ : IsArithFrobAt (𝓞 E) τ W.asIdeal) :
    primeArtinValue ρ W = ((ρ τ : ℂˣ) : ℂ) := by
  have hI : Ideal.inertia (L ≃ₐ[E] L) W.asIdeal ≤ ρ.ker := by
    rw [inertia_eq_bot E L W hW]; exact bot_le
  unfold primeArtinValue
  rw [if_pos hI, (isArithFrobAt_iff_eq E L W hW τ).mp hτ]

theorem sum_conj_mul_primeArtinValue [Fintype (ComplexDual (L ≃ₐ[E] L))] (σ : L ≃ₐ[E] L)
    (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hW : W.asIdeal.ramificationIdx (𝓞 E) = 1) [Decidable (IsArithFrobAt (𝓞 E) σ W.asIdeal)] :
    ∑ ρ : ComplexDual (L ≃ₐ[E] L), (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * primeArtinValue ρ W
      = if IsArithFrobAt (𝓞 E) σ W.asIdeal then (Module.finrank E L : ℂ) else 0 := by
  have h : ∀ ρ : ComplexDual (L ≃ₐ[E] L),
      (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * primeArtinValue ρ W
        = (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) *
          ((ρ (ClassFieldTheory.arithmeticFrobeniusAt (K := E) W) : ℂˣ) : ℂ) := by
    intro ρ
    rw [primeArtinValue_of_unramified E L ρ W hW _ (isArithFrobAt_arithmeticFrobeniusAt E L W)]
  classical
  rw [Finset.sum_congr rfl (fun ρ _ => h ρ), sum_conj_mul, IsGalois.card_aut_eq_finrank]
  by_cases hσ : IsArithFrobAt (𝓞 E) σ W.asIdeal
  · rw [if_pos hσ, if_pos ((isArithFrobAt_iff_eq E L W hW σ).mp hσ)]
  · rw [if_neg hσ, if_neg (fun h => hσ ((isArithFrobAt_iff_eq E L W hW σ).mpr h))]

end Artin

/-- The dual of a finite abelian group has as many elements as the group
(any `Fintype` structure on the dual). -/
lemma card_dual {G : Type*} [Group G] [Finite G] [IsMulCommutative G] [Fintype (G →* ℂˣ)] :
    Fintype.card (G →* ℂˣ) = Nat.card G := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := fun a b => mul_comm' a b }
  rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

section ArtinPow

variable (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
  [IsAbelianGalois E L]

/-- Orthogonality sum for powers of the Artin values at an unramified prime: with `τ` an
arithmetic Frobenius at `W`, `Σ_ρ conj(ρ σ) · (primeArtinValue ρ W)^k = [τ^k = σ] · [L:E]`. -/
theorem sum_conj_mul_primeArtinValue_pow [Fintype (ComplexDual (L ≃ₐ[E] L))] (σ : L ≃ₐ[E] L)
    (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hW : W.asIdeal.ramificationIdx (𝓞 E) = 1) (τ : L ≃ₐ[E] L)
    (hτ : IsArithFrobAt (𝓞 E) τ W.asIdeal) (k : ℕ) [Decidable (τ ^ k = σ)] :
    ∑ ρ : ComplexDual (L ≃ₐ[E] L), (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * primeArtinValue ρ W ^ k
      = if τ ^ k = σ then (Module.finrank E L : ℂ) else 0 := by
  have h : ∀ ρ : ComplexDual (L ≃ₐ[E] L),
      (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * primeArtinValue ρ W ^ k
        = (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * ((ρ (τ ^ k) : ℂˣ) : ℂ) := by
    intro ρ
    rw [primeArtinValue_of_unramified E L ρ W hW τ hτ, map_pow, Units.val_pow_eq_pow_val]
  classical
  rw [Finset.sum_congr rfl (fun ρ _ => h ρ), sum_conj_mul, IsGalois.card_aut_eq_finrank]
  by_cases hσ : τ ^ k = σ
  · simp only [if_pos hσ]
  · simp only [if_neg hσ]

/-- Trivial bound for the character-weighted sum of powers of Artin values at ANY prime
(ramified or not): its absolute value is at most `[L:E]`. -/
theorem norm_sum_conj_mul_primeArtinValue_pow_le [Fintype (ComplexDual (L ≃ₐ[E] L))]
    (σ : L ≃ₐ[E] L) (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (k : ℕ) :
    ‖∑ ρ : ComplexDual (L ≃ₐ[E] L), (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * primeArtinValue ρ W ^ k‖
      ≤ (Module.finrank E L : ℝ) := by
  have hterm : ∀ ρ : ComplexDual (L ≃ₐ[E] L),
      ‖(starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * primeArtinValue ρ W ^ k‖ ≤ 1 := by
    intro ρ
    rw [norm_mul, norm_pow, RCLike.norm_conj, norm_char_apply ρ σ, one_mul]
    exact pow_le_one₀ (norm_nonneg _) (norm_primeArtinValue_le E L ρ W)
  calc ‖∑ ρ : ComplexDual (L ≃ₐ[E] L),
          (starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * primeArtinValue ρ W ^ k‖
      ≤ ∑ ρ : ComplexDual (L ≃ₐ[E] L),
          ‖(starRingEnd ℂ) ((ρ σ : ℂˣ) : ℂ) * primeArtinValue ρ W ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _ρ : ComplexDual (L ≃ₐ[E] L), (1 : ℝ) := Finset.sum_le_sum (fun ρ _ => hterm ρ)
    _ = (Module.finrank E L : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        card_dual (G := L ≃ₐ[E] L), IsGalois.card_aut_eq_finrank]

end ArtinPow

end Chebotarev.S2.AV

#print axioms Chebotarev.S2.AV.norm_primeArtinValue_le
#print axioms Chebotarev.S2.AV.primeArtinValue_of_unramified
#print axioms Chebotarev.S2.AV.sum_conj_mul_primeArtinValue_pow
#print axioms Chebotarev.S2.AV.norm_sum_conj_mul_primeArtinValue_pow_le
#print axioms Chebotarev.S2.AV.sum_conj_mul_primeArtinValue
