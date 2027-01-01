/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Evaluation

/-! # Nonvacuous controls for the periodic path interpretation -/

@[expose] public section

open Matrix
open scoped Matrix.Norms.Operator

namespace C19FeynmanKac

noncomputable section

/-- Each declared potential on the finite lattice admits a positive rate
that dominates the native leaving rate plus the potential at every site. -/
theorem exists_uniformization_rate (L : ℕ) [NeZero L] (V : Site L → ℝ) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ x, 24 / 19 + V x ≤ rate := by
  classical
  refine ⟨24 / 19 + 1 + ∑ x, |V x|, ?_, fun x => ?_⟩
  · have h : 0 ≤ ∑ x, |V x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h : |V x| ≤ ∑ y, |V y| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (V y)) (Finset.mem_univ x)
    linarith [le_abs_self (V x)]

/-- A unit nonzero potential gives a genuine loss of one third of the
trial probability on the period-five lattice at trial rate three. -/
theorem nonzero_killing_control (x : Site 5) :
    (∀ y, 0 ≤ transition 5 (fun _ => 1) 3 x y) ∧
      (∑ y, transition 5 (fun _ => 1) 3 x y) = 2 / 3 := by
  refine ⟨fun y => transition_nonneg 5 _ (by norm_num) (fun _ => by norm_num) x y, ?_⟩
  rw [transition_row_sum 5 _ x]
  norm_num

/-- For period one the eighteen directed jumps all land at the same site.
The native free generator vanishes because every field value equals itself. -/
theorem period_one_free_generator_zero (f : Site 1 → ℝ) (x : Site 1) :
    (generator 1 (fun _ => 0) *ᵥ f) x = 0 := by
  rw [generator_apply]
  have he : ∀ d, LeanDirac.periodicC19Neighbor 1 x d = x :=
    fun _ => Subsingleton.elim _ _
  simp [he]

end
end C19FeynmanKac
