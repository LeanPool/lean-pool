/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.TwoLoop.A1Four
public import LeanPool.QEDMagneticMoment.Provider.TwoLoop.A1FourBoundsFine

/-! # `a1Four_bounds_fine` in the two-loop model -/

@[expose] public section

namespace QED.TwoLoop

/-- (U₂′) **`A₁⁽⁴⁾` to sixteen significant digits** (decision D-54.4; a sharpening of (U₂)): the
constant (U₁) lies strictly between `-0.32847896557919380` and `-0.32847896557919376`, consistent
with the published value `-0.328 478 965 579 193 78 …` (Passera arXiv v2, eq. (9)) and with
a 40-digit evaluation `-0.328 478 965 579 193 784 5 …`. -/
theorem a1Four_bounds_fine :
    -0.32847896557919380 < a1Four ∧ a1Four < -0.32847896557919376 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.TwoLoop.a1Four_bounds_fine
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.TwoLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
