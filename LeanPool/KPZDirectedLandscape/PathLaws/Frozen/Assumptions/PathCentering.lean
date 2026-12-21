/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.CompactOpen

/-! # Path centering -/

@[expose] public section

namespace PathLaws

/-- Subtract the affine interpolation of the endpoints from a path on `[s, t]`. -/
noncomputable def centeredPath :
    ∀ {s t : ℝ}, (h : s < t) →
      C(↥(Set.Icc s t), ℝ) → C(↥(Set.Icc s t), ℝ) :=
  fun {s t} h X =>
    ⟨fun u => X u - ((t - u.val) / (t - s) * X ⟨s, le_rfl, h.le⟩ +
      (u.val - s) / (t - s) * X ⟨t, h.le, le_rfl⟩), by fun_prop⟩

end PathLaws

end
