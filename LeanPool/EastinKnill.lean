/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.Logical
public import LeanPool.EastinKnill.Blocks

-- Modified by Lean Pool contributors for this port.

/-!
# The Eastin–Knill theorem for transversal quantum gates

Source: arxiv:0811.4262, doi:10.1103/PhysRevLett.102.110502, url:https://github.com/zblore/eastin-knill-lean/tree/bbdd876e794a6137ae2fdcc35cf4d88a15dd346a
Authors: Zayn Blore
Status: verified
Main declarations: `EastinKnill.isLogical_iff`, `EastinKnill.finitely_many_logical_gates`,
  `EastinKnill.eastin_knill`, `EastinKnill.eastin_knill_transversal`
Tags: quantum-information, quantum-error-correction, unitary-groups
MSC: 81P73, 81P68
-/
