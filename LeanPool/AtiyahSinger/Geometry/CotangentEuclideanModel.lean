/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentSupport
public import LeanPool.AtiyahSinger.Geometry.ManifoldModelChange

/-!
# Euclidean coordinates on the cotangent total space

The model identifies the product of the base and its real dual with a single
Euclidean space. The chart comparison and its inverse fix each covector.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- Coordinates for the product of the base model and its real dual. -/
abbrev cotangentEuclideanModelEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × CotangentModel n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + n)) :=
  ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv).trans
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := n)).symm

/-- Use Euclidean coordinates on the original cotangent total space. -/
abbrev cotangentEuclideanChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + n))) (CotangentTotalSpace (n := n) (M := M)) := by
  let X := EuclideanSpace ℝ (Fin n)
  let Y := CotangentTotalSpace (n := n) (M := M)
  let : ChartedSpace (X × CotangentModel n) Y :=
    inferInstanceAs (ChartedSpace (ModelProd X (CotangentModel n)) Y)
  exact linearModelChartedSpace (cotangentEuclideanModelEquiv n) Y

/-- The Euclidean coordinates carry the smooth manifold structure of the original charts. -/
theorem cotangentEuclidean_isManifold :
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) ∞
      (CotangentTotalSpace (n := n) (M := M)) := by
  let X := EuclideanSpace ℝ (Fin n)
  let Y := CotangentTotalSpace (n := n) (M := M)
  have hY : IsManifold (𝓘(ℝ, X).prod 𝓘(ℝ, CotangentModel n)) ∞ Y := inferInstance
  let : ChartedSpace (X × CotangentModel n) Y :=
    inferInstanceAs (ChartedSpace (ModelProd X (CotangentModel n)) Y)
  let : IsManifold 𝓘(ℝ, X × CotangentModel n) ∞ Y := by
    rw [modelWithCornersSelf_prod]
    exact hY
  exact isManifold_linearModelChartedSpace (cotangentEuclideanModelEquiv n) Y

/-- The coordinate change in either direction fixes every original covector. -/
theorem contMDiff_id_cotangentEuclidean :
    let Y := CotangentTotalSpace (n := n) (M := M)
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)
    let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n)))
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    ContMDiff I J ∞ (id : Y → Y) ∧ ContMDiff J I ∞ (id : Y → Y) := by
  let X := EuclideanSpace ℝ (Fin n)
  let Y := CotangentTotalSpace (n := n) (M := M)
  have hY : IsManifold (𝓘(ℝ, X).prod 𝓘(ℝ, CotangentModel n)) ∞ Y := inferInstance
  let : ChartedSpace (X × CotangentModel n) Y :=
    inferInstanceAs (ChartedSpace (ModelProd X (CotangentModel n)) Y)
  let : IsManifold 𝓘(ℝ, X × CotangentModel n) ∞ Y := by
    rw [modelWithCornersSelf_prod]
    exact hY
  let d := linearModelDiffeomorph (cotangentEuclideanModelEquiv n) Y
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  constructor
  · rw [← modelWithCornersSelf_prod]
    exact d.contMDiff_toFun
  · rw [← modelWithCornersSelf_prod]
    exact d.contMDiff_invFun

/-- The original projection is smooth in the Euclidean coordinates. -/
theorem contMDiff_cotangentProjection_euclidean :
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (cotangentProjection (n := n) (M := M)) := by
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  exact (contMDiff_proj (CotangentFiber (n := n) (M := M))).comp
      (contMDiff_id_cotangentEuclidean (n := n) (M := M)).2

end AtiyahSinger
