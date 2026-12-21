/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.PNat.Basic
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.Field
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldAt
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FiniteWedge

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape

/-- The forward action on finite wedge data, obtained by taking a genuine nonempty
finite maximum (landscape.tex lines 177–179, 225–229, and 668–672). -/
noncomputable def evolveWedge (K : Field) (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    (y : ℝ) : ℝ :=
  h.sites.attach.sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
    (fun x => h.height x + fieldAt K s t hst x y)

end KPZDirectedLandscape

end
