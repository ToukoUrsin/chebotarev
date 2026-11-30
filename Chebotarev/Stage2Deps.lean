/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.ConductorRealization
import DedekindZetaZeroFree.LFunctions.Dedekind.GaloisCharacterFactorization
import DedekindZetaZeroFree.LFunctions.Dedekind.AbelianRayCharacterFactorization
import DedekindZetaZeroFree.LFunctions.Hecke.RayCharacterEntireContinuation
import DedekindZetaZeroFree.LFunctions.Hecke.CompletedRayZetaRegularization
import DedekindZetaZeroFree.LFunctions.Hecke.Growth.FunctionalEquationRemainder
import DedekindZetaZeroFree.LFunctions.Hecke.Growth.NormalizedCompletionOrderOne
import DedekindZetaZeroFree.Theta.RayClasses.ZeroModeTail
import DedekindZetaZeroFree.LFunctions.Dedekind.WeightedIdealEulerProducts
import DedekindZetaZeroFree.LFunctions.Hecke.PrimeArtinValues
import DedekindZetaZeroFree.LFunctions.Hecke.PartialRayZetaRegularization
import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterDescent
import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterUnitarityAndOrthogonality

/-!
# Import hub for the upstream (DedekindZetaZeroFree) modules used by Stage 2
Importing this file makes the ray-class / Artin-factorization API of the dependency available.
-/
