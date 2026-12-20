/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Lepton.A2Four
public import LeanPool.QEDMagneticMoment.Frozen.Lepton.A2FourPas
public import LeanPool.QEDMagneticMoment.Provider.Lepton.A2FourPasEqA2Four

/-! # `a2FourPas_eq_a2Four` in heavy-lepton contributions -/

@[expose] public section

namespace QED.Lepton

/-- The two candidate forms agree on `(0, 1)` (an elementary identity; obligation of the
transcription audit if `a2Four` is chosen). -/
theorem a2FourPas_eq_a2Four {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : a2FourPas y = a2Four y :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.Lepton.a2FourPas_eq_a2Four
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.Lepton

end
-- FROZEN_ANCHOR_SUFFIX_END
