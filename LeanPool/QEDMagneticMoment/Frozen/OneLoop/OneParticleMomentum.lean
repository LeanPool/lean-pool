/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # `oneParticleMomentum` in the one-loop model -/

@[expose] public section

namespace QED.OneLoop

/-- (W₀) The on-shell four-momentum `(ω, vec(k))` of a one-electron state with spatial momentum
`vec(k)`,
`ω = √(m² + |vec(k)|²)` (3.11). -/
noncomputable def oneParticleMomentum (m : ℝ) (k : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons (Real.sqrt (m ^ 2 + ∑ j, k j ^ 2)) k

end QED.OneLoop

end
