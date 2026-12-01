/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Calculus
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The toolkit

The toolkit states its facts as sum-of-squares proofs `SoS.Derives A k q Z g` over indeterminates
(`SumOfSquares/Proof.lean`), which are used by substitution (`SoS.Derives.apply`,
`SumOfSquares/Calculus.lean`) and give exact and approximate soundness
(`SumOfSquares/Soundness.lean`). This file only gathers the imports the toolkit files share.
-/
