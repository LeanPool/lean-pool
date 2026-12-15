/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module


public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4aProfileLookup
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4aProfile.Part23

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert YuHalf.Cert.Check2Eval

/-- Checked profile enclosures for exact Region 4a boxes. -/
def region4aProfiles : Region4aTable :=
  region4aFragment510

theorem region4aProfiles_checked : region4aProfiles.Checked :=
  region4aFragment510_checked

end YuHalf.Cert.Data
