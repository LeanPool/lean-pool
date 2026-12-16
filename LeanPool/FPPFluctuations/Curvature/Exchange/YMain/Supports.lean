/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.RowGeometry
public import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.Aligned
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Disjoint supports and annulus locality for the eight channel constructions. -/

public section

open Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem yMain_aligned_injective (a : Vertex 1) (g : Bool) :
    Function.Injective (fun x : Edge 1 => yMainAligned a g (WeightKind.primary, x)) := by
  intro x y he
  cases g
  · exact congrArg (fun c : Bool × RCoord => c.2.2) he
  · exact (edgeShift a).injective (congrArg (fun c : Bool × RCoord => c.2.2) he)

/-- Distinct rows have disjoint layer bands, including at the cuts where two intervals meet. -/
theorem yMain_row_bands_disjoint {L : ℕ} (hL : 0 < L) (s d : ℕ) (o : Site) :
    Pairwise fun i j : Fin 4 =>
      Disjoint (layerBand L (rowCut L (2 * s * L) o i)
        (rowCut L (2 * s * L) o i + rowLayers L (2 * s * L) i))
      (layerBand L (rowCut L (2 * s * L) o j)
        (rowCut L (2 * s * L) o j + rowLayers L (2 * s * L) j)) := by
  intro i j hij
  refine disjoint_left.mpr fun x hi hj => ?_
  let r : ℝ := 2 * s * L
  let u := (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ)
  obtain ⟨hl, hh⟩ := yMain_midpoint_in_row hL s d o i hi
  obtain ⟨hl', hh'⟩ := yMain_midpoint_in_row hL s d o j hj
  change rowStart i * r < u at hl
  change u < (rowStart i + rowLength i) * r at hh
  change rowStart j * r < u at hl'
  change u < (rowStart j + rowLength j) * r at hh'
  have hr : 0 ≤ r := by positivity
  fin_cases i <;> fin_cases j <;> first | exact hij rfl |
    (norm_num [rowStart, rowLength] at hl hh hl' hh'; linarith only [hl, hh, hl', hh', hr])

/-- In the pair sample, changes on the eight row and sample combinations have disjoint supports. -/
theorem yMain_channel_supports_disjoint {L : ℕ} (hL : 0 < L) (s d : ℕ) (o : Site) (a : Vertex 1)
    (μ : PtNorm 1) (t Dc : ℝ) :
    Pairwise fun i j : Fin 4 × Bool => Disjoint
      ((fun x => yMainAligned a i.2 (WeightKind.primary, x)) ''
        channelRegion μ t (2 * s * L) L (rowCut L (2 * s * L) o i.1)
          (rowLayers L (2 * s * L) i.1) (rowBase t L d (2 * s * L) o i.1) Dc)
      ((fun x => yMainAligned a j.2 (WeightKind.primary, x)) ''
        channelRegion μ t (2 * s * L) L (rowCut L (2 * s * L) o j.1)
          (rowLayers L (2 * s * L) j.1) (rowBase t L d (2 * s * L) o j.1) Dc) := by
  intro ⟨i, g⟩ ⟨j, f⟩ hij
  refine disjoint_left.mpr ?_
  rintro c ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hfg : f = g := congrArg Prod.fst he
  subst f
  have hxy := yMain_aligned_injective a g he
  subst y
  exact disjoint_left.mp (yMain_row_bands_disjoint hL s d o
    (fun h => hij (Prod.ext h rfl))) hx.1 hy.1

/-- An eligible edge on any row reads a coordinate of the designated pair annulus. -/
theorem yMain_aligned_row_annulus {L : ℕ} (hL : 0 < L) (s d : ℕ) (o : Site) (a : Vertex 1)
    (i : Fin 4) (g : Bool) {x : Edge 1}
    (hx : x ∈ layerBand L (rowCut L (2 * s * L) o i)
      (rowCut L (2 * s * L) o i + rowLayers L (2 * s * L) i)) :
    yMainAligned a g (WeightKind.primary, x) ∈ pairRegion
      {c | (1 : ℝ) / 2 * (2 * s * L) ≤ |(edgeMidpoint c.2).1 - ((siteVertex L d o).1 : ℝ)| ∧
        |(edgeMidpoint c.2).1 - ((siteVertex L d o).1 : ℝ)| ≤ 2 * (2 * s * L)} a :=
  (yMain_aligned_mem_pairRegion _ a g _).mpr (yMain_row_annulus hL s d o i hx)

/-- All eight relocated channel regions lie inside the full change region of the pair. -/
theorem yMain_aligned_channel_change {L : ℕ} (hL : 0 < L) (s d : ℕ) (o : Site) (a : Vertex 1)
    (μ : PtNorm 1) (t Dc D : ℝ) (i : Fin 4) (g : Bool)
    (hW : 1 ≤ scaleW μ (2 * s * L) t) (hD : Dc + 3 ≤ D)
    {x : Edge 1} (hx : x ∈ channelRegion μ t (2 * s * L) L (rowCut L (2 * s * L) o i)
      (rowLayers L (2 * s * L) i) (rowBase t L d (2 * s * L) o i) Dc) :
    yMainAligned a g (WeightKind.primary, x) ∈ pairRegion
      (changeRegion t (2 * s * L) (scaleW μ (2 * s * L) t) D (siteVertex L d o)) a :=
  (yMain_aligned_mem_pairRegion _ a g _).mpr
    (yMain_channel_subset_change μ t Dc D L s d o i hL hW hD hx)

end FPPCurvature
