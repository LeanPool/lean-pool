/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.OrientedInterval

/-! # Oriented interval mem lp -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis

theorem orientedInterval_memLp (y : ℝ) :
    MemLp (orientedInterval y) 2 volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.orientedInterval_memLp_provider y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
