/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Q

/-!
Further cached-instance shortcuts for Euler space. Open
`scoped OAI.NumberTheory.BSD.RADCOM.Energy.Euler.Cache` to activate if you have many
algebraic manipulations with Euler forms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy.Euler.Cache

variable {B : Blocks} {v : Dims B}

/-- Cached `Zero` instance on Euler forms. -/
abbrev fastZero : Zero (Euler v) := inferInstance
/-- Cached `Add` instance on Euler forms. -/
abbrev fastAdd : Add (Euler v) := inferInstance
/-- Cached `Sub` instance on Euler forms. -/
abbrev fastSub : Sub (Euler v) := inferInstance
/-- Cached `Neg` instance on Euler forms. -/
abbrev fastNeg : Neg (Euler v) := inferInstance
/-- Cached real scalar multiplication instance on Euler forms. -/
abbrev fastSMul : SMul ℝ (Euler v) := inferInstance
/-- Cached `AddMonoid` instance on Euler forms. -/
abbrev fastAddMonoid : AddMonoid (Euler v) := inferInstance
/-- Cached `AddGroup` instance on Euler forms. -/
abbrev fastAddGroup : AddGroup (Euler v) := inferInstance
/-- Cached `AddCommGroup` instance on Euler forms. -/
abbrev fastAddCommGroup : AddCommGroup (Euler v) := inferInstance
/-- Cached pseudometric space instance on Euler forms. -/
abbrev fastPseudoMetricSpace : PseudoMetricSpace (Euler v) := inferInstance
/-- Cached uniform space instance on Euler forms. -/
abbrev fastUniformSpace : UniformSpace (Euler v) := inferInstance
/-- Cached pseudo extended metric space instance on Euler forms. -/
abbrev fastPseudoEMetricSpace : PseudoEMetricSpace (Euler v) := inferInstance
/-- Cached `AddZeroClass` instance on Euler forms. -/
abbrev fastAddZeroClass : AddZeroClass (Euler v) := inferInstance

attribute [scoped instance 1100]
  fastZero fastAdd fastSub fastNeg fastSMul fastAddMonoid
  fastAddGroup fastAddCommGroup fastPseudoMetricSpace
  fastUniformSpace fastPseudoEMetricSpace fastAddZeroClass

end OAI.NumberTheory.BSD.RADCOM.Energy.Euler.Cache
