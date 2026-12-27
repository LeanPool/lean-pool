/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulD
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.JordanCurve.Interval

/-! # The Schoenflies theorem, from Tau Ceti (release v4.36.0) -/

public section

open Set Metric

namespace MLC

/-- The Schoenflies theorem in the form used here; proved in Tau Ceti. -/
theorem schoenflies : Annul.Schoenflies := fun _ h1 h2 h3 =>
  let ⟨e, h, _⟩ := (TauCeti.isJordanCurve_image_Icc one_pos h1 h2 h3).exists_homeomorph_image_sphere
  ⟨e, h⟩

end MLC
