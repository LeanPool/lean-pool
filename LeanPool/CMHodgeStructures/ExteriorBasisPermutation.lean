/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.CMHodgeStructures.ExteriorTypedBasis

/-!
# Permuting exterior-basis lines

A permutation of a degree-one basis sends each exterior-basis vector to a
nonzero multiple of the vector indexed by the image subset. The proof uses
determinant coordinates and injectivity of the induced exterior map. It
does not assume that reordering wedge factors leaves a vector unchanged.

Copied from openai/math, commit 0364b3e (Apache-2.0),
`lean/OAI/AlgebraicGeometry/ComplexMultiplication/ExteriorBasisPermutation.lean`.
Modified for Lean Pool: see `LeanPool.CMHodgeStructures`.
-/

@[expose] public section

namespace LeanPool.CMHodgeStructures

noncomputable section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder ι]
variable (n : ℕ) (b : Module.Basis ι K V) (π : Equiv.Perm ι)

/-- A permutation acts on finite subsets of a fixed cardinality. -/
def exteriorIndexPermutation : Equiv.Perm (Set.powersetCard ι n) where
  toFun := Set.powersetCard.map n π.toEmbedding
  invFun := Set.powersetCard.map n π.symm.toEmbedding
  left_inv s := by
    apply SetLike.coe_injective
    simp [Set.powersetCard.coe_map, Set.image_image]
  right_inv s := by
    apply SetLike.coe_injective
    simp [Set.powersetCard.coe_map, Set.image_image]

/-- Wedge a basis subset after applying a permutation to its indices. -/
def permutedExteriorVector (s : Set.powersetCard ι n) : ⋀[K]^n V :=
  exteriorPower.ιMulti K n (fun i => b (π (Set.powersetCard.ofFinEmbEquiv.symm s i)))

theorem permutedExteriorVector_eq_map (s : Set.powersetCard ι n) :
    permutedExteriorVector n b π s =
      exteriorPower.map n (b.equiv b π).toLinearMap (b.exteriorPower n s) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti K n)
  funext i
  simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]

/-- Permuting independent wedge factors cannot annihilate their exterior product. -/
theorem permutedExteriorVector_ne_zero (s : Set.powersetCard ι n) :
    permutedExteriorVector n b π s ≠ 0 := by
  rw [permutedExteriorVector_eq_map]
  exact (map_ne_zero_iff _ (exteriorPower.map_injective_field (b.equiv b π).injective)).mpr
    ((b.exteriorPower n).ne_zero s)

private theorem exteriorIndexPermutation_eq_ofFinEmb (s : Set.powersetCard ι n) :
    exteriorIndexPermutation n π s = Set.powersetCard.ofFinEmb n ι
      ((Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding.trans π.toEmbedding) := by
  apply Subtype.ext
  change s.val.map π.toEmbedding = _
  rw [Set.powersetCard.val_ofFinEmb, ← Finset.map_map]
  congr 1
  simpa only [Set.powersetCard.ofFinEmbEquiv_apply, Set.powersetCard.val_ofFinEmb] using
    congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s).symm

/-- A permuted wedge has zero coordinates away from the permuted subset. -/
theorem permutedExteriorVector_coordinate_zero (s t : Set.powersetCard ι n)
    (hne : t ≠ exteriorIndexPermutation n π s) :
    (b.exteriorPower n).repr (permutedExteriorVector n b π s) t = 0 := by
  rw [exteriorIndexPermutation_eq_ofFinEmb] at hne
  exact exteriorTuple_coordinate_zero n b
    ((Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding.trans π.toEmbedding) t hne

/-- The only remaining exterior coordinate is the multiplier of the image basis vector. -/
theorem permutedExteriorVector_eq_smul (s : Set.powersetCard ι n) :
    permutedExteriorVector n b π s =
      (b.exteriorPower n).repr (permutedExteriorVector n b π s)
        (exteriorIndexPermutation n π s) • b.exteriorPower n (exteriorIndexPermutation n π s) := by
  rw [exteriorIndexPermutation_eq_ofFinEmb]
  exact exteriorTuple_eq_smul n b
    ((Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding.trans π.toEmbedding)

/-- Reordering only contributes a nonzero scalar on each exterior-basis line. -/
theorem permutedExteriorVector_coordinate_ne_zero (s : Set.powersetCard ι n) :
    (b.exteriorPower n).repr (permutedExteriorVector n b π s)
      (exteriorIndexPermutation n π s) ≠ 0 := by
  intro hz
  apply permutedExteriorVector_ne_zero n b π s
  rw [permutedExteriorVector_eq_smul n b π s, hz, zero_smul]

end

end LeanPool.CMHodgeStructures
