/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface

/-! # Airy sheet of scale -/

@[expose] public section

namespace PathLaws.DL.Draft

/-- Rescale a unit Airy sheet to the scale whose corresponding time length is `s ^ 3`. -/
noncomputable def airySheetOfScale (s : ℝ) (hs : 0 < s) (S : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  continuumLandscapeScaleSheet (s ^ 3) (pow_pos hs 3) S

end PathLaws.DL.Draft

end
