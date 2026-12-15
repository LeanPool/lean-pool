/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2

/-! The local switch band and the two half-line constraints of power.tex, lines 433–443. -/

public section

namespace FPPLattice

open CurvatureVariance

/-- The band behind the switch on the counterclockwise side of `v`. -/
@[expose] def PowPatchBand (z : Vertex 1) (v : Pt 1) (S ε : ℝ) (x : Vertex 1) : Prop :=
  let vperp := pt2 (-(v.snd 0)) v.fst
  let ξ := inner ℝ (point x - point z) v
  let η := inner ℝ (point x - point z) vperp
  (-2 * S - 3 ≤ ξ ∧ ξ ≤ -S + 3 ∧ ε * S / 2 ≤ η ∧ η ≤ 2 * ε * S)

/-- The two portions of a walk near the switch stay close to the corresponding half-lines. -/
@[expose] def PowHalfLineNear {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (s : ℕ) (z : Vertex 1) (e : Pt 1) (S ε : ℝ) : Prop :=
  (∀ j : ℕ, j ≤ s → ‖point (γ.getVert j) - point z‖ ≤ 5 * S →
    ∃ a : ℝ, 0 ≤ a ∧ ‖point (γ.getVert j) - (point z - a • e)‖ ≤ ε ^ 2 * S) ∧
  (∀ j : ℕ, s ≤ j → j ≤ γ.length → ‖point (γ.getVert j) - point z‖ ≤ 5 * S →
    ∃ a : ℝ, 0 ≤ a ∧ ‖point (γ.getVert j) - (point z + a • e)‖ ≤ ε ^ 2 * S)

end FPPLattice
