/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.C19Core.Foundation

/-!
Compatibility entry point for the historical lattice-Dirac import path.

The shared native field definitions (`LeanDirac.C3`, `chi0`, `State`,
`Velocity`, and `Bond`) have one owner: `LeanPool.C19Core.Foundation`.
Keeping this module as a public re-export preserves the accepted
`LeanPool.LatticeDiracDerivation.Core.Foundation` API without creating a
second set of declarations that cannot coexist with the C19Core import tree.
-/
