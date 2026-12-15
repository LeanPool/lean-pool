/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Range

/-!
# Telescoping boundary scales in a finite composition

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280.
DAG node: `G11_ScaledComposition`.

The statement is algebraic. It applies to actual transition maps without continuity or
positivity assumptions, provided all relevant scales are nonzero. The physical initial
coordinate is the initial scale times the normalized initial coordinate. Thus equal
initial and final scales give an actual conjugacy after one circuit.
-/

@[expose] public section

namespace Hilbert16

/-- Normalizing each segment agrees with normalizing the physical composite at its
final boundary. Source: §2.4, rescaling in the proof of the host theorem.
Proof: at the initial boundary cancel its nonzero scale. For the induction step, cancel
the incoming scale against the preceding normalized value, apply the same physical map,
and divide by the next scale. Extending `List.range` implements precisely this recurrence.
-/
theorem scaled_composition (f : ℕ → ℝ → ℝ) (scale : ℕ → ℝ) (S : ℕ)
    (hscale : ∀ k ≤ S, scale k ≠ 0) (x : ℝ) :
    (List.range S).foldl (fun y k ↦ f k (scale k * y) / scale (k + 1)) x =
      (List.range S).foldl (fun y k ↦ f k y) (scale 0 * x) / scale S := by
  induction S with
  | zero => simp [hscale 0 le_rfl]
  | succ S ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (fun k hk ↦ hscale k (Nat.le_trans hk (Nat.le_succ S)))]
    rw [mul_div_cancel₀ _ (hscale S (Nat.le_succ S))]

/-- Closing the boundary scale gives conjugacy of the entire finite circuit.
Source: §2.4, the equality of initial and final physical coordinates.
Proof: use `scaled_composition`, replace the final scale by the initial scale, and
cancel it. This assertion does not impose a self-map condition on any interval. -/
theorem scaled_composition_closed (f : ℕ → ℝ → ℝ) (scale : ℕ → ℝ) (S : ℕ)
    (hscale : ∀ k ≤ S, scale k ≠ 0) (hclosed : scale S = scale 0) (x : ℝ) :
    (List.range S).foldl (fun y k ↦ f k y) (scale 0 * x) =
      scale 0 *
        (List.range S).foldl (fun y k ↦ f k (scale k * y) / scale (k + 1)) x := by
  rw [scaled_composition f scale S hscale x, hclosed]
  rw [mul_div_cancel₀ _ (hscale 0 (Nat.zero_le S))]

end Hilbert16
