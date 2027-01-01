/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Kalai's bound in dimension five: ambient space

Fixes the ambient space `ℝ⁵` of the main theorem.
-/

@[expose] public section

namespace KalaiD5

/-- The ambient space `ℝ⁵` of the main theorem. -/
abbrev E5 : Type := EuclideanSpace ℝ (Fin 5)

end KalaiD5
