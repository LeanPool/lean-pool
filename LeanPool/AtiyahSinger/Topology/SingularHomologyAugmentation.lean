/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SingularHomology
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# Naturality of the original degree-zero augmentation

Public module ID: M2142.

The ordinary augmentation sums the coefficients of a finite zero-cycle.
A continuous map sends each point generator to its image with that same
coefficient, so it preserves augmentation. This comparison uses mathlib's
specified augmentation and the original singular homology functor.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

/-- Every continuous map preserves the augmentation of the original ordinary zero-homology. -/
theorem singularHomologyMap_augmentation (R : Type) [CommRing R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    singularHomologyMap R f 0 ≫ (TopCat.of Y).singularHomology₀ε (singularCoefficient R) =
      (TopCat.of X).singularHomology₀ε (singularCoefficient R) := by
  let C := singularChains R X
  let D := singularChains R Y
  let F : C ⟶ D := (singularChainsFunctor R).map (TopCat.ofHom f)
  let SX := TopCat.toSSet.obj (TopCat.of X)
  let SY := TopCat.toSSet.obj (TopCat.of Y)
  let augmentationX : C.homology 0 ⟶ singularCoefficient R :=
    SX.homology₀ε (singularCoefficient R)
  let augmentationY : D.homology 0 ⟶ singularCoefficient R :=
    SY.homology₀ε (singularCoefficient R)
  let e := @asIso (ModuleCat R) inferInstance _ _ (C.iCycles 0) (ChainComplex.isIso_iCycles₀ C)
  -- Every zero-chain is a cycle; their original quotient map is surjective on homology.
  apply (cancel_epi (C.homologyπ 0)).mp
  apply (cancel_epi (e.inv)).mp
  apply Sigma.hom_ext
  intro σ
  let ι : singularCoefficient R ⟶ C.X 0 := SX.ιChainComplex σ
  have hz : ι ≫ C.d 0 0 = 0 := by
    rw [HomologicalComplex.shape]
    · exact Limits.comp_zero
    · simp
  have hlift : ι ≫ e.inv = C.liftCycles ι 0 ChainComplex.next_nat_zero hz := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    change _ = _ ≫ C.iCycles 0
    simp
  change ι ≫ e.inv ≫ C.homologyπ 0 ≫ HomologicalComplex.homologyMap F 0 ≫
    augmentationY = ι ≫ e.inv ≫ C.homologyπ 0 ≫ augmentationX
  rw [← Category.assoc ι e.inv, hlift, ← Category.assoc ι e.inv, hlift]
  -- The homology map carries this very point generator to its image point generator.
  erw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc, SSet.ι_chainComplexMap_f]
  exact (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε SY
    (singularCoefficient R) ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋0⦌) σ)).trans
    (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε SX (singularCoefficient R) σ).symm

end AtiyahSinger
