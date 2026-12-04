/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23DiscriminantReduction

/-! # Candidate 23 compact shear reduction

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

alias candidate23CompactShearRadius := candidate23DiscriminantRadius

alias candidate23CompactShearQuaternaryCode := candidate23DiscriminantQuaternaryCode

alias universal_of_candidate23_compact_shear_target_cover :=
  universal_of_candidate23_discriminant_target_cover

end Freely290
