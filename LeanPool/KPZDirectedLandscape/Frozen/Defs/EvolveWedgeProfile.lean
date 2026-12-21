/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Order.Lattice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldRow
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.Field
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FiniteWedge

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape

/-- The continuous spatial profile of the finite-wedge action
(landscape.tex lines 149–154, 177–179 and 668–672). -/
noncomputable def evolveWedgeProfile (h : FiniteWedge) (s t : ℝ) (hst : s < t) (K : Field) :
    C(ℝ, ℝ) :=
  ⟨evolveWedge K h s t hst, by
    have hcont : Continuous (fun p : Field × ℝ => evolveWedge p.1 h s t hst p.2) := by
      unfold evolveWedge
      refine Continuous.finset_sup'_apply _ fun x _ => continuous_const.add ?_
      have hrow : Continuous (fieldRow s t hst x) := ContinuousMap.continuous_precomp _
      exact (hrow.comp continuous_fst).eval continuous_snd
    exact hcont.comp (continuous_const.prodMk continuous_id)⟩

end KPZDirectedLandscape

end
