# Effective Chebotarev with the Bach–Sorenson constants (Lean 4)

A Lean 4 proof of the explicit bound of Bach and Sorenson for the least prime with a given Frobenius
class (Math. Comp. 65 (1996), Theorem 5.1; the explicit form of the GRH bound of Lagarias–Odlyzko
1977). No `sorry`. Status of each result, as of 30 Nov 2026:

| Result | Lean | Depends on |
|---|---|---|
| GRH for ζ_L implies the bound, any Galois L/K, L ≠ ℚ | `bach_sorenson_of_GRH` | Lean's three standard axioms only |
| The bound for L totally real or CM, no GRH hypothesis | `bach_sorenson`, `bach_sorenson_frobeniusClass` and corollaries | two statements taken as axioms from AxiomMath/erh-totally-real, which proves them from three published theorems that it assumes (see "What is assumed") |

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

## Main theorem: Bach–Sorenson Theorem 5.1

Let L/K be a Galois extension of number fields, L ≠ ℚ, n = [L:ℚ], d_L the discriminant of L, and
assume GRH for ζ_L. For every σ ∈ Gal(L/K) there is a prime 𝔭 of K of residue degree one over ℚ whose
Frobenius is σ, with

    N𝔭 ≤ (4 log |d_L| + 2.5 n + 5)².

```lean
-- Chebotarev/Main2.lean
theorem Chebotarev.bach_sorenson_of_GRH (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hdeg : 1 < Module.finrank ℚ L)
    (hGRH : ∀ ρ : ℂ, 1 / 2 < ρ.re → poleRemovedZeta L ρ ≠ 0) (σ : L ≃ₐ[K] L) :
    HasSmallFrobPrime K L σ
      ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2)

-- Chebotarev/Stage2/Defs.lean
def HasSmallFrobPrime (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (σ : L ≃ₐ[K] L) (B : ℝ) : Prop :=
  ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P ≠ ⊥ ∧ P.ramificationIdx ℤ = 1 ∧
    (P.under (𝓞 K)).inertiaDeg ℤ = 1 ∧ IsArithFrobAt (𝓞 K) σ P ∧
    ((Ideal.absNorm (P.under (𝓞 K)) : ℕ) : ℝ) ≤ B
```

`#print axioms Chebotarev.bach_sorenson_of_GRH` gives `propext`, `Classical.choice`, `Quot.sound` and nothing
else: this theorem does not use the axioms of Chebotarev/Upstream.lean.

`poleRemovedZeta L` is the entire function equal to (s − 1)·ζ_L(s) for Re s > 1
(`Chebotarev.poleRemovedZeta_spec` proves this for every number field, with the standard axioms only),
so `hGRH` is exactly GRH for ζ_L. Compared with the paper:

| | Bach–Sorenson, Theorem 5.1 | `bach_sorenson_of_GRH` |
|---|---|---|
| Fields | E/K Galois, E ≠ ℚ | L/K Galois, 1 < [L:ℚ] |
| Assumption | ERH | no zero of (s − 1)ζ_L(s) with Re s > 1/2; RH for ζ_ℚ (used in the paper's Lemma 4.12) is not needed |
| Conclusion | 𝔭 of residue degree 1 with Artin symbol σ | a prime P of L with Frobenius σ over K, 𝔭 = P ∩ K of residue degree 1 over ℚ, and P unramified over ℚ |
| Bound | N𝔭 ≤ (4 log Δ + 2.5 n + 5)² | the same |

The conclusion in terms of 𝔭 and the Frobenius conjugacy class is
`S2.Sanity.hasSmallFrobPrime_iff_frobeniusClass` (standard axioms only).

## Totally real and CM fields

For L totally real or CM the GRH hypothesis is supplied by the two axioms of Chebotarev/Upstream.lean,
and L = ℚ is included:

```lean
-- Chebotarev/Main2.lean
theorem Chebotarev.bach_sorenson (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hL : IsTotallyReal L ∨ IsCMField L) (σ : L ≃ₐ[K] L) :
    HasSmallFrobPrime K L σ
      ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2)

theorem Chebotarev.bach_sorenson_frobeniusClass (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hL : IsTotallyReal L ∨ IsCMField L)
    (σ : L ≃ₐ[K] L) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1 ∧
      (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔭 → Q.ramificationIdx (𝓞 K) = 1) ∧
      {τ : L ≃ₐ[K] L | ∃ Q ∈ 𝔭.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) τ Q} = {τ | IsConj σ τ} ∧
      (Ideal.absNorm 𝔭).Prime ∧
      ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ≤
        ((4 * Real.log |(NumberField.discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2)

-- Chebotarev/Main3.lean (σ = 1, K = ℚ: the least prime that splits completely)
theorem Chebotarev.exists_small_prime_splitsCompletely_bs (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hdeg : 1 < Module.finrank ℚ L) (hL : IsTotallyReal L ∨ IsCMField L) :
    ∃ p : ℕ, p.Prime ∧ SplitsCompletely p L ∧
      (p : ℝ) ≤ (4 * Real.log |(discr L : ℝ)| + 2.5 * (Module.finrank ℚ L : ℝ) + 5) ^ 2

-- Chebotarev/Defs.lean
def SplitsCompletely (p : ℕ) (L : Type*) [Field L] [NumberField L] : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P → P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1
```

Also in Main3.lean: `exists_small_degreeOne_prime_bs` (a prime of L, unramified and of degree one over ℚ,
of norm at most the bound; L need not be Galois) and `exists_small_prime_splitsCompletelyRel_bs` (a prime
of K of degree one over ℚ that splits completely in L).

## What is assumed

`#print axioms` of `bach_sorenson`, `bach_sorenson_frobeniusClass` and of the theorems of Main3.lean,
Main.lean and Relative.lean gives exactly

    propext, Classical.choice, Quot.sound,
    LiteratureERH.cm_poleRemovedZeta, LiteratureERH.centralConj_poleRemovedZeta

The two `LiteratureERH` axioms are declared in Chebotarev/Upstream.lean, the only file with axioms.
They say that (s − 1)·ζ_K(s) has no zero with Re s > 1/2 when K is a CM field
(`cm_poleRemovedZeta`), resp. a number field in which every x has a y with φ(y) = conj φ(x) for all
embeddings φ : K → ℂ (`centralConj_poleRemovedZeta`; this covers totally real fields).

Their statements are those of the theorems of the same names in `main.lean` of
[AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real) at commit c578e9b1
(published 29 Nov 2026), unchanged. **Upstream does not prove them outright.** It proves them in Lean
from three published theorems that it declares as axioms in its `external.lean`:

- `External.averagedColmez`: Yuan–Zhang, Ann. of Math. 187 (2018), Theorem 1.1 (the averaged Colmez
  conjecture);
- `External.dasguptaKakde`: Dasgupta–Kakde, Ann. of Math. 197 (2023), Theorem 1.3;
- `External.dkswDyadicUnits`: Dasgupta–Kakde–Silliman–Wang, arXiv:2310.16399v1, Theorem 1.1.

None of that is checked in this repository: erh-totally-real was not rebuilt here, its derivation
of the two statements is not part of this build, and its three axioms were not compared with the
papers by anyone working on this repository. So `bach_sorenson` and its corollaries are exactly as
strong as that upstream work and the three theorems it cites. The result that does not depend on
any of it is `bach_sorenson_of_GRH`.

Where the axioms enter (`poleRemovedZeta_ne_zero_of_real_or_CM`, Main3.lean): for L CM,
`cm_poleRemovedZeta` is applied to L itself; for L totally real, `centralConj_poleRemovedZeta` is
applied to L with y = x. Only the earlier theorems of Main.lean and Relative.lean pass to L(i), and only for L totally real.

What Upstream.lean contains besides the two axioms: the definitions the statements mention
(`New.normRayClassChar`, `New.IsEntireRayHeckeL`, `New.entireRayHeckeL`) and the lemmas needed to state
them, copied from the beginning of upstream's `lean/Lib/Analytic/HeckeHalfPlane.lean`, with the imports
replaced, the module-system modifiers `public` and `@[expose]` removed and the later lemmas left out.
These are definitions and proved lemmas, not axioms. The header of the file lists the changes.

Versions. This project uses the same pins as erh-totally-real: Lean 4.36.0, Mathlib fc4f59e5,
DedekindZetaZeroFree 15f9d0d3. erh-totally-real builds on the Lean proof of GRH for Dirichlet
L-functions by Levent Alpöge and its readable edition
([lsernau/grh-lean](https://github.com/lsernau/grh-lean)). grh-lean itself is on Lean 4.35.0 and
Mathlib 56a00585, a different toolchain; it is not a dependency of this project and nothing here
was built against it.

Libraries that are imported and compiled, not assumed: Mathlib; DedekindZetaZeroFree (theta functions
and functional equations of ζ_K and of ray class L-functions; class field theory: Artin reciprocity in
the form `conductorRayRealization`, and ζ_L = ∏ L(s, χ) for abelian L/E); TauCeti (Hadamard
factorization for entire functions of order ≤ 1). None of them declares an axiom.

All theorems and both axioms are stated for `K L : Type` (universe 0), as upstream.

## Other results

- Main.lean, Relative.lean: an earlier, weaker bound, kept as proved. For L/ℚ Galois, totally real
  or CM, of degree > 1, some rational prime p ≤ 2 300 000 · (log |d_L|)² splits completely in L
  (`exists_small_prime_splitsCompletely`; also `exists_small_degreeOne_prime`,
  `exists_small_prime_splitsCompletelyRel`, `exists_small_prime_frobenius_eq_one`). The constant
  2 300 000 is this project's own, not from a paper; the Bach–Sorenson bound above supersedes it.
- Checks on the definitions, all with the standard axioms only: `DSC.splitsCompletely_iff_ncard`
  (p splits completely iff there are exactly [L:ℚ] primes above p), `RS.splitsCompletelyRel_iff_ncard`,
  `RS.splitsCompletelyRel_iff_isArithFrobAt`, `S2.Sanity.hasSmallFrobPrime_iff_frobeniusClass`
  (textbook form), `S2.Sanity.hasSmallFrobPrime_one_iff_degreeOne` (σ = 1 means a degree-one unramified
  prime of L), `S2.Frob.hasSmallFrobPrime_conj_iff` (depends only on the conjugacy class),
  `S2.Frob.isArithFrobAt_unique`, `S2.Sanity.hasSmallFrobPrime_mono`,
  `S2.Sanity.bach_sorenson_of_finrank_eq_one` (the case L = ℚ, prime 2).

## Proof

Bach–Sorenson's method. (1) Deuring's reduction: for σ ∈ Gal(L/K) pass to the cyclic extension
L/E, E the fixed field of σ (Stage2/Frobenius.lean). (2) Class field theory writes ζ_L as a product
of ray class L-functions of E; each factor is entire of order ≤ 1 (Stage2/GrowthA.lean) and has a
Hadamard expansion. (3) The explicit formula for the kernel of Bach–Sorenson applied to the
combination Σ_χ χ̄(σ) (log L(s, χ))'' picks out the prime powers with Frobenius σ
(Stage2/EngineS.lean, ExplicitFormulaBSA.lean). (4) Zeros: all zeros of the factors are zeros of
ζ_L, on Re s = 1/2 by GRH; their number is bounded through the functional equation of ζ_L (any
signature: CompletedGen.lean, ZeroData.lean). (5) Ramified primes and prime powers are bounded
elementarily (Stage2/BadPrimesRelS.lean, PsiTheta.lean). (6) The final inequality with the constants
4, 2.5, 5 (Stage2/FinalInequality2S.lean).

Sources: J. Lagarias, A. Odlyzko, Effective versions of the Chebotarev density theorem (1977);
J. Lagarias, H. Montgomery, A. Odlyzko, Invent. Math. 54 (1979); E. Bach, J. Sorenson, Explicit bounds
for primes in residue classes, Math. Comp. 65 (1996), Theorems 3.1 and 5.1.

## Files

Chebotarev/Upstream.lean (the two axioms and the upstream definitions), Defs.lean and Stage2/Defs.lean
(definitions), Main2.lean (main theorems), Main3.lean (σ = 1), Main.lean and Relative.lean (the earlier
bound), ZetaSanity.lean (`poleRemovedZeta_spec`); 45 further files of lemmas. All 53 files are in the
import closure of Chebotarev.lean, so `lake build` checks every one of them.

## Verification

Toolchain: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, DedekindZetaZeroFree
15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4, TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0 (pinned
through DedekindZetaZeroFree), all fixed in lake-manifest.json.

    lake exe cache get && lake build

The first command downloads Mathlib's compiled files; DedekindZetaZeroFree, TauCeti and this project
compile from source. Last clean build, 30 Nov 2026: an empty machine with 16 cores, a fresh
toolchain, fresh clones of all dependencies and a copy of exactly these Lean and Lake files. Result:
`Build completed successfully (20689 jobs).` after 33 minutes of `lake build` (35 minutes with the
downloads), no error and no "declaration uses 'sorry'" warning. The build directory `.lake` takes
about 12 GB.

Warnings in that build: for each file of this project, Lake's note that it imports all of Mathlib
("consider adding `module`"); 22 linter warnings in this project's files (unused variable names,
deprecated lemma names, `Try this` suggestions); linter warnings from the dependencies. None affects
correctness.

Axioms of the headline theorems: save

```lean
import Chebotarev

#print axioms Chebotarev.bach_sorenson_of_GRH
#print axioms Chebotarev.poleRemovedZeta_spec
#print axioms Chebotarev.bach_sorenson
#print axioms Chebotarev.bach_sorenson_frobeniusClass
#print axioms Chebotarev.exists_small_degreeOne_prime_bs
#print axioms Chebotarev.exists_small_prime_splitsCompletely_bs
#print axioms Chebotarev.exists_small_prime_splitsCompletelyRel_bs
```

as `Axioms.lean` in the repository root and run `lake env lean Axioms.lean`. Output of that run:

```
'Chebotarev.bach_sorenson_of_GRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chebotarev.poleRemovedZeta_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chebotarev.bach_sorenson' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 LiteratureERH.cm_poleRemovedZeta,
 Quot.sound]
'Chebotarev.bach_sorenson_frobeniusClass' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 LiteratureERH.cm_poleRemovedZeta,
 Quot.sound]
'Chebotarev.exists_small_degreeOne_prime_bs' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 LiteratureERH.cm_poleRemovedZeta,
 Quot.sound]
'Chebotarev.exists_small_prime_splitsCompletely_bs' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 LiteratureERH.cm_poleRemovedZeta,
 Quot.sound]
'Chebotarev.exists_small_prime_splitsCompletelyRel_bs' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 LiteratureERH.cm_poleRemovedZeta,
 Quot.sound]
```

Main.lean, Main2.lean, Main3.lean, Relative.lean and ZetaSanity.lean end with `#print axioms` commands
for their theorems, so `lake build` prints these lists too. No proof uses `sorry`, `admit` or
`native_decide`, and the only `axiom` declarations are the two in Upstream.lean.

## Related work

As of 30 Nov 2026 we know of no other formalization, in any proof assistant, of Bach–Sorenson
Theorem 5.1, or of any explicit bound for the least prime with a given Frobenius class in a general
Galois extension of number fields (effective Chebotarev). The one case formalized elsewhere is primes
in arithmetic progressions, that is cyclotomic fields over ℚ (senamakel, below). Searched on that day:
GitHub (repositories and code), google-deepmind/formal-conjectures, the public Lean Zulip archive and
arXiv. To that extent `bach_sorenson_of_GRH`, its form for totally real and CM fields and the
corollaries for split and degree-one primes are first. What exists elsewhere:

- [TauCeti](https://github.com/TauCetiProject/TauCeti) has the Chebotarev density theorem
  (asymptotic, `TauCeti/NumberTheory/Chebotarev/`), with no explicit bound, and a roadmap
  (`ExplicitNumberFields`) that names the effective Chebotarev theorem as a goal.
  CBirkbeck/chebotarev-density also has the density theorem.
- senamakel/conjectures-lean (folder `conjectures/bach-sorenson-grh`) proves the other bound of the
  same paper of Bach and Sorenson (their Theorem 5.3): for a coprime to q there is a prime
  p ≡ a (mod q) with p < 2(q log q)², under GRH for Dirichlet L-functions. That is a different
  theorem (cyclotomic fields over ℚ only). By their READMEs, the same repository has ERH for abelian
  number fields (`abelian-erh`) and Hooley's theorem on Artin's primitive root conjecture under RH for
  Kummer fields (`artin-grh`); neither states a least-prime bound for a Frobenius class.
- AxiomMath/erh-totally-real proves GRH for ζ_K, K totally real or CM, from the three theorems above;
  it states no consequence for Chebotarev.

## Licence

Apache License 2.0, see LICENSE. Chebotarev/Upstream.lean contains material from
AxiomMath/erh-totally-real, and a few proof lines in Chebotarev/CompletedGen.lean,
Chebotarev/CompletedB.lean and Chebotarev/Stage2/GrowthA.lean follow erh-totally-real and
AxiomMath/DedekindZetaZeroFree (both Apache 2.0); see NOTICE and the headers of those files.
