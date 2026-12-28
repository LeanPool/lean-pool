/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
meta import Mathlib.Tactic.Linarith

/-! # The conclusion of Proposition 3.7 of [Jas26b], given the linearizing map `E`

Joins Lemma 3.6 (area) and Lemma 3.4 (circle map). `E` is the map `w ↦ ψ(Φ(w))` of the paper,
built from
the linearizing coordinates at the repelling point and at the direction of a ray; it is
constructed in `MLC/Linearize.lean`. The theorem says that the multiplier is within `exp(C m
(1+L)/p) - 1` of SOME `p`-th
root of unity; the paper identifies it as `e(a/p)` by following the rays, see
`MLC/MultBound.lean`. -/

public section

open Set Complex
open scoped Real

namespace MLC.Cyl

end MLC.Cyl

namespace MLC.Harnack

/-- Chain rule: along an orbit on the unit circle, `log |(Aⁿ)'| ≤ n (12π+1)(1+L)`. -/
theorem log_deriv_iterate_le {A : ℂ → ℂ} {c : ℝ} (hA : ∀ w : ℂ, ‖w‖ = 1 → DifferentiableAt ℂ A w)
    (hA1 : ∀ w : ℂ, ‖w‖ = 1 → ‖A w‖ = 1) (h0 : ∀ w : ℂ, ‖w‖ = 1 → 0 < ‖deriv A w‖)
    (hc : ∀ w : ℂ, ‖w‖ = 1 → Real.log ‖deriv A w‖ ≤ c) (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖A^[n] w‖ = 1 ∧ ∃ d : ℂ, HasDerivAt A^[n] d w ∧ 0 < ‖d‖ ∧ Real.log ‖d‖ ≤ n * c := by
  induction n with
  | zero => exact ⟨hw, 1, hasDerivAt_id w, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨h1, d, hd, hd0, hdl⟩ := ih
    rw [Function.iterate_succ']
    refine ⟨hA1 _ h1, _, (hA _ h1).hasDerivAt.comp w hd, ?_, ?_⟩
    · rw [norm_mul]; exact mul_pos (h0 _ h1) hd0
    · rw [norm_mul, Real.log_mul (h0 _ h1).ne' hd0.ne']
      push_cast; linarith [hc _ h1]

end MLC.Harnack
