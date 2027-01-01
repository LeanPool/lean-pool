/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Init

/-! # Simplification attributes -/

public section

/-- Rules for computing slot list size/total, slots and similar
(bookkeeping, not prices). -/
register_simp_attr slot_simp
