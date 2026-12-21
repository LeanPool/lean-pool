/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Unit direction -/

@[expose] public section



namespace GaussianAnalysis

/-- Normalize a nonzero direction to unit norm. -/
noncomputable def unitDirection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : {g :
  H // g ≠ 0}) : H :=
  NormedSpace.normalize g.val

end GaussianAnalysis

end
