/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Lean.Meta.Simp

/-! # Simplification lemmas for HX -/

public section

/-- More aggressive HX element simp rules, in particular membership
lemmas introducing existential quantifiers. -/
register_simp_attr hx_mem
