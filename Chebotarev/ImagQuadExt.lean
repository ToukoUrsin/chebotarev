/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Chebotarev.Defs

/-!
# The totally complex quadratic extension `L(i)` of a totally real number field `L`

`Chebotarev.IQE.ImagExt L = L[X]/(X² + 1)`, with its field / number field instances, the element
`Chebotarev.IQE.I L` (a square root of `-1`), the conjugation `Chebotarev.IQE.conj L` and the facts:
degree `2` over `L`, totally complex, and conjugation is "central" (it induces complex conjugation
under every complex embedding).
-/

open NumberField Polynomial

namespace Chebotarev.IQE

/-- If `z² = -1` in `ℂ` then `conj z = -z`. -/
theorem conj_eq_neg_of_sq_eq_neg_one {z : ℂ} (h : z ^ 2 = -1) : (starRingEnd ℂ) z = -z := by
  have h0 : (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rw [sub_eq_zero.mp h1, Complex.conj_I]
  · rw [eq_neg_of_add_eq_zero_left h1, map_neg, Complex.conj_I]

/-- A square root of `-1` in `ℂ` is not fixed by complex conjugation. -/
theorem conj_ne_self_of_sq_eq_neg_one {z : ℂ} (h : z ^ 2 = -1) : (starRingEnd ℂ) z ≠ z := by
  intro hz
  have h1 := conj_eq_neg_of_sq_eq_neg_one h
  have h2 : z = 0 := by
    have : z = -z := hz.symm.trans h1
    linear_combination (1 / 2 : ℂ) * this
  rw [h2] at h
  norm_num at h

section

variable (L : Type) [Field L] [NumberField L] [IsTotallyReal L]

omit [NumberField L] in
/-- In a totally real number field, every complex embedding takes values fixed by conjugation. -/
theorem conj_embedding (φ : L →+* ℂ) (a : L) : (starRingEnd ℂ) (φ a) = φ a :=
  RingHom.congr_fun
    (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal φ)) a

/-- `-1` is not a square in a totally real number field. -/
theorem sq_ne_neg_one (a : L) : a ^ 2 ≠ -1 := by
  intro h
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h2 : (φ a) ^ 2 = -1 := by rw [← map_pow, h, map_neg, map_one]
  exact conj_ne_self_of_sq_eq_neg_one h2 (conj_embedding L φ a)

/-- The polynomial `X² + 1` over `L`. -/
noncomputable abbrev poly : L[X] := X ^ 2 + 1

omit [NumberField L] [IsTotallyReal L] in
theorem poly_eq : poly L = X ^ 2 + C 1 := by simp [poly]

omit [NumberField L] [IsTotallyReal L] in
theorem poly_monic : (poly L).Monic := by
  rw [poly_eq]; exact monic_X_pow_add_C _ two_ne_zero

omit [NumberField L] [IsTotallyReal L] in
theorem poly_natDegree : (poly L).natDegree = 2 := by
  rw [poly_eq]; exact natDegree_X_pow_add_C

/-- `X² + 1` is irreducible over a totally real number field. -/
theorem poly_irreducible : Irreducible (poly L) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [poly_natDegree]; decide
  · intro a ha
    have h : a ^ 2 + 1 = 0 := by simpa [poly, IsRoot.def] using ha
    exact sq_ne_neg_one L a (eq_neg_of_add_eq_zero_left h)

instance instFactIrreduciblePoly : Fact (Irreducible (poly L)) := ⟨poly_irreducible L⟩

/-- The field `L(i) = L[X]/(X² + 1)`. -/
abbrev ImagExt : Type := AdjoinRoot (poly L)

noncomputable instance instFieldImagExt : Field (ImagExt L) := AdjoinRoot.instField

instance instModuleFiniteImagExt : Module.Finite L (ImagExt L) :=
  (poly_monic L).finite_adjoinRoot

instance instNumberFieldImagExt : NumberField (ImagExt L) :=
  NumberField.of_module_finite L (ImagExt L)

/-- The square root of `-1` in `L(i)`. -/
noncomputable def I : ImagExt L := AdjoinRoot.root (poly L)

theorem I_sq_add_one : I L ^ 2 + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (poly L)
  simpa [poly, I, eval₂_add, eval₂_pow] using h

theorem I_sq : I L ^ 2 = -1 := eq_neg_of_add_eq_zero_left (I_sq_add_one L)

theorem finrank_imagExt : Module.finrank L (ImagExt L) = 2 := by
  rw [(AdjoinRoot.powerBasis' (poly_monic L)).finrank, AdjoinRoot.powerBasis'_dim,
    poly_natDegree]

theorem algebraMap_ne_I (a : L) : algebraMap L (ImagExt L) a ≠ I L := by
  intro h
  have h1 : algebraMap L (ImagExt L) (a ^ 2) = algebraMap L (ImagExt L) (-1) := by
    rw [map_pow, h, I_sq, map_neg, map_one]
  exact sq_ne_neg_one L a ((algebraMap L (ImagExt L)).injective h1)

/-- Every complex embedding of `L(i)` sends `i` to a square root of `-1`. -/
theorem embedding_I_sq (φ : ImagExt L →+* ℂ) : φ (I L) ^ 2 = -1 := by
  rw [← map_pow, I_sq, map_neg, map_one]

instance instIsTotallyComplexImagExt : IsTotallyComplex (ImagExt L) where
  isComplex v := by
    refine InfinitePlace.not_isReal_iff_isComplex.mp fun hv => ?_
    have h1 : ComplexEmbedding.IsReal v.embedding := InfinitePlace.isReal_iff.mp hv
    have h2 : (starRingEnd ℂ) (v.embedding (I L)) = v.embedding (I L) :=
      RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp h1) (I L)
    exact conj_ne_self_of_sq_eq_neg_one (embedding_I_sq L v.embedding) h2

/-- The conjugation `a + b i ↦ a - b i` of `L(i)`, as an `L`-algebra endomorphism. -/
noncomputable def conj : ImagExt L →ₐ[L] ImagExt L :=
  AdjoinRoot.liftAlgHom (poly L) (Algebra.ofId L (ImagExt L)) (-I L) (by
    have h := I_sq_add_one L
    simpa [poly, eval₂_add, eval₂_pow] using h)

@[simp] theorem conj_I : conj L (I L) = -I L := by
  simp [conj, I]

@[simp] theorem conj_algebraMap (a : L) :
    conj L (algebraMap L (ImagExt L) a) = algebraMap L (ImagExt L) a :=
  (conj L).commutes a

/-- `conj` is an involution. -/
theorem conj_conj (x : ImagExt L) : conj L (conj L x) = x := by
  have h : (conj L).comp (conj L) = AlgHom.id L (ImagExt L) := by
    refine AdjoinRoot.algHom_ext ?_
    change conj L (conj L (I L)) = I L
    rw [conj_I, map_neg, conj_I, neg_neg]
  exact AlgHom.congr_fun h x

/-- `conj` as an `L`-algebra automorphism. -/
noncomputable def conjEquiv : ImagExt L ≃ₐ[L] ImagExt L :=
  AlgEquiv.ofAlgHom (conj L) (conj L)
    (AlgHom.ext fun x => conj_conj L x) (AlgHom.ext fun x => conj_conj L x)

@[simp] theorem conjEquiv_apply (x : ImagExt L) : conjEquiv L x = conj L x := rfl

/-- Under every complex embedding of `L(i)`, `conj` becomes complex conjugation:
it is a "central" complex conjugation. -/
theorem embedding_conj (φ : ImagExt L →+* ℂ) (x : ImagExt L) :
    φ (conj L x) = star (φ x) := by
  have h : φ.comp (conj L : ImagExt L →+* ImagExt L) = (starRingEnd ℂ).comp φ := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext a
      have h1 : conj L (AdjoinRoot.of (poly L) a) = AdjoinRoot.of (poly L) a :=
        conj_algebraMap L a
      have h2 := conj_embedding L (φ.comp (AdjoinRoot.of (poly L))) a
      simp only [RingHom.comp_apply, RingHom.coe_coe] at h2 ⊢
      rw [h1, h2]
    · have h1 : conj L (AdjoinRoot.root (poly L)) = -I L := conj_I L
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [h1, map_neg]
      exact (conj_eq_neg_of_sq_eq_neg_one (embedding_I_sq L φ)).symm
  exact RingHom.congr_fun h x

/-- Every `x : L(i)` is `a + b·i` with `a, b ∈ L`. -/
theorem exists_eq_add_mul_I (x : ImagExt L) :
    ∃ a b : L, x = algebraMap L (ImagExt L) a + algebraMap L (ImagExt L) b * I L := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have hne : poly L ≠ 1 := by
    intro h
    have h2 := poly_natDegree L
    rw [h] at h2
    simp at h2
  have hdeg : (f %ₘ poly L).natDegree ≤ 1 := by
    have h := natDegree_modByMonic_lt f (poly_monic L) hne
    rw [poly_natDegree] at h
    omega
  obtain ⟨b, a, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  refine ⟨a, b, ?_⟩
  have h1 : AdjoinRoot.mk (poly L) f = AdjoinRoot.mk (poly L) (f %ₘ poly L) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨f /ₘ poly L, by
      rw [sub_eq_iff_eq_add']; exact (modByMonic_add_div f (poly L)).symm⟩
  rw [h1, hab]
  simp [I, AdjoinRoot.algebraMap_eq, add_comm]

/-- `conj (a + b·i) = a - b·i`. -/
theorem conj_add_mul_I (a b : L) :
    conj L (algebraMap L (ImagExt L) a + algebraMap L (ImagExt L) b * I L) =
      algebraMap L (ImagExt L) a - algebraMap L (ImagExt L) b * I L := by
  rw [map_add, map_mul, conj_algebraMap, conj_algebraMap, conj_I]
  ring

end

open NumberField in
/-- **The extension `L(i)` of a totally real number field**: it is a totally complex number
field of degree `2` over `L`, with a central complex conjugation. -/
theorem exists_totallyComplex_quadratic_ext (L : Type) [Field L] [NumberField L]
    [IsTotallyReal L] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (i : K),
      i ^ 2 = -1 ∧ Module.finrank L K = 2 ∧ (∀ a : L, algebraMap L K a ≠ i) ∧ IsTotallyComplex K ∧
      (∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) :=
  ⟨ImagExt L, instFieldImagExt L, instNumberFieldImagExt L, inferInstance, I L,
    I_sq L, finrank_imagExt L, algebraMap_ne_I L, instIsTotallyComplexImagExt L,
    fun x => ⟨conj L x, fun φ => embedding_conj L φ x⟩⟩

end Chebotarev.IQE

#print axioms Chebotarev.IQE.exists_totallyComplex_quadratic_ext
