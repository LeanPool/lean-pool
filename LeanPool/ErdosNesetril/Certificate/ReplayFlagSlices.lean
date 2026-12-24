/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices

/-! Check a bounded flag array in slices using its certified size. -/

@[expose] public section

namespace EN.Certificate

theorem forallFin_of_slices_cast {size length : ℕ} (count : size = length) {P : Fin size → Prop}
    (h : ∀ part : Fin ((length + 15) / 16), ∀ i : Fin (indexSliceWidth length part),
      P ((indexFromSlice part i).cast count.symm)) : ∀ i, P i := by
  have checked := forallFin_of_slices (P := fun i => P (i.cast count.symm)) h
  intro i
  simpa only [Fin.cast_cast, Fin.cast_eq_self] using checked (i.cast count)

end EN.Certificate
