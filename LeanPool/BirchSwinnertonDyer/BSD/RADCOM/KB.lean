/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Sky

/-! # The base number field `KB` -/

/-- The standard algebraic closure of ℚ for this project. With a chosen complex embedding
`algebraMap KB ℂ`; please don't add a global topology instance. -/
public abbrev OAI.NumberTheory.BSD.RADCOM.KB := OAI.NumberTheory.RankCircuits.XL.North.QB
