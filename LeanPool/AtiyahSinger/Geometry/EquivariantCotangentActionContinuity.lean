/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentEuclideanModel
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentAction

/-!
# Continuity of the native cotangent action
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped Manifold ContDiff

variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G] [IsManifold IG ∞ G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

/-- The original inverse-differential action on the cotangent total space is continuous. -/
theorem continuousSMul_smoothCotangent :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  exact ContMDiffSMul.continuousSMul (I := IG)
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞

/-- The same cotangent action is jointly smooth in the Euclidean product model. -/
theorem contMDiffSMul_cotangentEuclidean :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) ∞ G
      (CotangentTotalSpace (n := n) (M := M)) := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let := cotangentEuclidean_isManifold (n := n) (M := M)
  let CT := CotangentTotalSpace (n := n) (M := M)
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)
  obtain ⟨forward, reverse⟩ := contMDiff_id_cotangentEuclidean (n := n) (M := M)
  have action : ContMDiff (IG.prod I) I ∞ (fun z : G × CT ↦ z.1 • z.2) := contMDiff_smul
  exact ⟨forward.comp (action.comp (contMDiff_fst.prodMk (reverse.comp contMDiff_snd)))⟩

end AtiyahSinger
