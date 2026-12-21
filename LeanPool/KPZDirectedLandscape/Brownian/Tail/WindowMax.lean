/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.DenseEmbedding

/-! The maximum of the centered absolute increment is attained on each compact
time window and is a measurable function of the path. -/

public section

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

/-- The greatest centered absolute increment on a compact forward window. -/
@[expose] noncomputable def windowAbsMax (s m : ℝ) (T : ℝ≥0) (f : C(ℝ, ℝ)) : ℝ :=
  sSup ((fun t : ℝ => |f (s + t) - f s - m * t|) '' Icc 0 (T : ℝ))

private theorem continuous_windowAbsIncrement (s m : ℝ) (f : C(ℝ, ℝ)) :
    Continuous (fun t : ℝ => |f (s + t) - f s - m * t|) :=
  (((f.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).sub
    (continuous_const.mul continuous_id)).abs

theorem isGreatest_windowAbsMax (s m : ℝ) (T : ℝ≥0) (f : C(ℝ, ℝ)) :
    IsGreatest ((fun t : ℝ => |f (s + t) - f s - m * t|) '' Icc 0 (T : ℝ))
      (windowAbsMax s m T f) :=
  (isCompact_Icc.image (continuous_windowAbsIncrement s m f)).isGreatest_sSup
    ((nonempty_Icc.mpr T.coe_nonneg).image _)

theorem measurable_windowAbsMax (s m : ℝ) (T : ℝ≥0) :
    Measurable (windowAbsMax s m T) := by
  let I := Icc (0 : ℝ) (T : ℝ)
  let : Nonempty I := ⟨⟨0, le_rfl, T.coe_nonneg⟩⟩
  let e := denseSeq I
  have he : DenseRange e := denseRange_denseSeq I
  let g (f : C(ℝ, ℝ)) (t : I) := |f (s + t.val) - f s - m * t.val|
  have hsup (f : C(ℝ, ℝ)) : windowAbsMax s m T f = ⨆ n, g f (e n) := by
    have hg : Continuous (g f) :=
      (continuous_windowAbsIncrement s m f).comp continuous_subtype_val
    have hmax := isGreatest_windowAbsMax s m T f
    have hbound (n : ℕ) : g f (e n) ≤ windowAbsMax s m T f :=
      hmax.2 ⟨(e n).val, (e n).property, rfl⟩
    have hb : BddAbove (range (fun n => g f (e n))) := ⟨_, by
      rintro _ ⟨n, rfl⟩
      exact hbound n⟩
    refine le_antisymm ?_ (ciSup_le hbound)
    obtain ⟨t, ht, hval⟩ := hmax.1
    rw [← hval]
    exact he.induction_on (p := fun x => g f x ≤ ⨆ n, g f (e n)) ⟨t, ht⟩
      (isClosed_le hg continuous_const) (fun n => le_ciSup hb n)
  rw [show windowAbsMax s m T = (fun f => ⨆ n, g f (e n)) from funext hsup]
  refine Measurable.iSup fun n => ?_
  exact continuous_abs.measurable.comp
    (((ContinuousMap.measurable_eval (s + (e n).val)).sub
      (ContinuousMap.measurable_eval s)).sub measurable_const)

end KPZDirectedLandscape.Brownian
