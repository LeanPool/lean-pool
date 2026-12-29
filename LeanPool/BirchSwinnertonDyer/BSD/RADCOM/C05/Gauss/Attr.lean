/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Init

public section

/-- Linearity of averages: move sums, linear maps, constant factors,
etc. through averages, and simplify averages of constants
(for probability measures). -/
register_simp_attr avg_pull
