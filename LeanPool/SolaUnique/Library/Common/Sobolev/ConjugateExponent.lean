/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Function.Holder

/-!
# Hölder conjugate exponents
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology

/-- The conjugate exponent `1 + (P - 1)⁻¹` of any `P` is at least `1`. -/
theorem one_le_conjExponent (P : ENNReal) : 1 ≤ P.conjExponent := by
  rw [ENNReal.conjExponent]
  exact le_self_add

end

end PLaplace

end
