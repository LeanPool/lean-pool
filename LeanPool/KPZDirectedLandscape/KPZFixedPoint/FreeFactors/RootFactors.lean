/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.ConjugatingWeights
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.DiscreteHit
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.ContourGeometry
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryKernel
import Mathlib.MeasureTheory.Function.Floor

/-! Free and successful-hit factors on the tagged observation space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The discrete free Airy factor at the packed observation label. -/
noncomputable def packedFreeFactor {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) (z : ℝ) (v : Fin m × ℝ) : ℝ :=
  let n := packedLabel h ε r (ξ v.1) (b v.1)
  if hn : 0 < n then
    scaledDiscreteAiry false ε r ⟨n, hn⟩ (packedStart h ε z)
      (packedCell h ε (ξ v.1) (b v.1) v.2) / packedConjugatingWeight ξ v
  else 0

/-- The discrete hitting factor after accounting for the steps already used at the hit. -/
noncomputable def packedHittingFactor {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) (p : HitPoint) (u : Fin m × ℝ) : ℝ :=
  let d := ⌊p.2.1 / ε.val⌋.toNat
  let rem := packedLabel h ε r (ξ u.1) (b u.1) - d
  if hr : 0 < rem then
    packedConjugatingWeight ξ u *
      scaledDiscreteAiry true ε r ⟨rem, hr⟩
        (packedStart h ε p.2.2 - 2 * (d : ℤ)) (packedCell h ε (ξ u.1) (b u.1) u.2)
  else 0

/-- The continuum free Airy factor divided by the packed conjugating weight. -/
noncomputable def continuumFreeFactor {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) (z : ℝ) (v : Fin m × ℝ) : ℝ :=
  airyKernel r (ξ v.1 + h.time 0) z v.2 / packedConjugatingWeight ξ v

/-- The continuum Airy factor from the hit location, multiplied by the row conjugating weight. -/
noncomputable def continuumHittingFactor {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) (p : HitPoint) (u : Fin m × ℝ) : ℝ :=
  packedConjugatingWeight ξ u *
    airyKernel r (-(ξ u.1 + h.time 0) - p.2.1) p.2.2 u.2

private theorem packedFactors_cell_measurable {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (x b : ℝ) : Measurable (packedCell h ε x b) := by
  unfold packedCell
  exact measurable_const.sub
    (Int.measurable_floor.comp ((measurable_id.sub_const b).div_const _))

theorem packedFreeFactor_measurable {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) (z : ℝ) :
    Measurable (packedFreeFactor h ε r ξ b z) := by
  apply measurable_from_prod_countable_right
  intro i
  simp only [packedFreeFactor]
  split
  · rename_i hn
    have hm := measurable_of_countable
      (scaledDiscreteAiry false ε r ⟨packedLabel h ε r (ξ i) (b i), hn⟩ (packedStart h ε z))
    exact (hm.comp (packedFactors_cell_measurable h ε (ξ i) (b i))).div
      ((packedConjugatingWeight_measurable ξ).comp measurable_prodMk_left)
  · exact measurable_const

theorem packedHittingFactor_measurable {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) (p : HitPoint) :
    Measurable (packedHittingFactor h ε r ξ b p) := by
  apply measurable_from_prod_countable_right
  intro i
  simp only [packedHittingFactor]
  split
  · rename_i hr
    have hm := measurable_of_countable
      (scaledDiscreteAiry true ε r
        ⟨packedLabel h ε r (ξ i) (b i) - ⌊p.2.1 / ε.val⌋.toNat, hr⟩
        (packedStart h ε p.2.2 - 2 * (⌊p.2.1 / ε.val⌋.toNat : ℤ)))
    exact ((packedConjugatingWeight_measurable ξ).comp measurable_prodMk_left).mul
      (hm.comp (packedFactors_cell_measurable h ε (ξ i) (b i)))
  · exact measurable_const

end KPZDirectedLandscape.KPZFixedPoint
