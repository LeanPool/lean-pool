/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.HasJumpTimes

/-! # Finite melon jump rank -/

@[expose] public section

namespace PathLaws.DL
open Set

/-- The two jump bounds in DOV `E:jump` identify each finite cut time. The
paragraph before `E:pi-tt` uses this cut to invert the finite path ranks. -/
theorem path_cut_iff_jump_time {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) (t : jumpSimplex k xy) (hπ : HasJumpTimes π t)
    (j : Fin k) (s : Icc xy.val.1 xy.val.2) :
    π.val s ≤ rowLevel ℓ j.succ ↔ t.val j ≤ s.val := by
  constructor
  · -- The pre-jump row bound excludes being at or below the post-jump row.
    intro h
    by_contra hts
    have hbefore := (hπ j s).1 (lt_of_not_ge hts)
    dsimp [rowLevel] at hbefore h
    omega
  · -- At or after the jump, `E:jump` bounds the path by the lower row.
    exact (hπ j s).2

/-- For the bottom-row indexing in DOV `S:parabola`, reversing the jump index
gives the threshold for row `r`, whose level is `r.val + 1`. -/
theorem bottomRow_path_cut_iff_jump_time {k : ℕ} {xy : TimeInterval}
    (π : Path k (k + 1) xy) (t : jumpSimplex k xy) (hπ : HasJumpTimes π t)
    (r : Fin k) (s : Icc xy.val.1 xy.val.2) :
    π.val s ≤ (r.val : ℤ) + 1 ↔ t.val r.rev ≤ s.val := by
  -- Reversing the finite index turns the row level into `r.val + 1`.
  have h := path_cut_iff_jump_time π t hπ r.rev s
  simpa [rowLevel] using h

/-- A strictly increasing clock preserves the finite path cut, including the
affine clock in DOV `S:parabola` and cuts at coincident or endpoint jumps. -/
theorem path_cut_iff_jump_time_affine {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) (t : jumpSimplex k xy) (hπ : HasJumpTimes π t)
    (j : Fin k) (s : Icc xy.val.1 xy.val.2) (e : ℝ → ℝ) (he : StrictMono e) :
    π.val s ≤ rowLevel ℓ j.succ ↔ e (t.val j) ≤ e s.val := by
  -- Apply strict monotonicity to the jump-time comparison.
  rw [path_cut_iff_jump_time π t hπ j s]
  simp only [he.le_iff_le]

end PathLaws.DL

end
