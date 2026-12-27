/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Basic
import Mathlib.Algebra.Order.Field.Rat

/-! # Critical angle interface: regimes and scaling

At index ratio at most one transmission is always
feasible sharp; zero width is sharp; joint scaling
of scale and width leaves every readout invariant,
and reciprocal ratio-sine scaling leaves the
transmitted sine invariant.

Candidate model only. Claims only what Lean proves.
No added numbers: declared inputs only.
Greg D. Partin's C19 foundation is credited
distinctly; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout.
-/

namespace LeanPool.CriticalAngleInterface

public section

theorem critSine_zero_width {r H : Rat} (hr : 0 < r)
    (hH : 0 < H) : critSine r H 0 = sharpCrit r := by
  simp only [critSine, sharpCrit]
  have h1 : r ≠ 0 := by grind
  have h2 : H ≠ 0 := by grind
  grind

theorem ratio_regimes {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : s ≤ 1) :
    (r ≤ 1 → transSine r H sigma s ≤ 1)
      ∧ (r = 1 → sharpCrit r = 1)
      ∧ transSine r H 0 s = sharpSine r s
      ∧ critSine r H 0 = sharpCrit r
      ∧ margin r H sigma 0 = 1
      ∧ (1 < r → sharpCrit r < 1)
      ∧ (r ≤ 1 → elimWidth H r ≤ 0) := by
  refine ⟨?_, ?_, transSine_zero_width hH,
    critSine_zero_width hr hH, ?_, ?_,
    fun h => elimWidth_nonpos hH h⟩
  · intro hr1
    have hcrit : (1:Rat) ≤ critSine r H sigma := by
      have h := critSine_ge_sharp hr hH hs
      simp only [sharpCrit] at h
      have h2 : (1:Rat) ≤ 1 / r := by
        rw [le_div_iff₀ hr]
        grind
      grind
    exact (feasible_iff hr hH hs).mpr (by grind)
  · intro h
    rw [h]
    simp only [sharpCrit]
    grind
  · simp only [margin, transSine_zero_sine]
    grind
  · intro h
    simp only [sharpCrit]
    rw [Rat.div_lt_iff hr]
    grind

theorem scaling_regimes {r H sigma s lam : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 < sigma)
    (hl : 0 < lam) :
    soft (lam * H) (lam * sigma) = soft H sigma
      ∧ transSine r (lam * H) (lam * sigma) s
          = transSine r H sigma s
      ∧ critSine r (lam * H) (lam * sigma)
          = critSine r H sigma
      ∧ transSine (r / lam) H sigma (lam * s)
          = transSine r H sigma s
      ∧ elimWidth (lam * H) r = lam * elimWidth H r
      ∧ sharpSine r s = r * s := by
  have hl' : lam ≠ 0 := by grind
  have hH' : H ≠ 0 := by grind
  have hr' : r ≠ 0 := by grind
  have hsum : H + sigma ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [soft]
    grind
  · rw [transSine_eq, transSine_eq]
    grind
  · simp only [critSine]
    grind
  · rw [transSine_eq, transSine_eq]
    grind
  · simp only [elimWidth]
    grind

end

end LeanPool.CriticalAngleInterface
