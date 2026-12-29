/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Process.TreeInput
public import LeanPool.PlanarHalvingLines.Prop37.Averages

/-! # The connection between process segments and tree cells -/

@[expose] public section

noncomputable section


namespace Halving
namespace TreeInput

open Finset Process SlopeTree Segments

variable {M : TreeModel} {σ : SegPar}

open Classical in
theorem link_A (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) :
    HorizInfo.Link π M.flagTree M.θ Prod.fst Prod.snd := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact
    { μ_eq := fun g => rfl
      key_eq := fun i g => M.key_floor i g
      sc_eq := fun c => rfl
      wc_eq := fun c => rfl
      dep_le := fun l g => by
        change (cellA M σ l (M.F.flagSlope g.val)).1 ≤ (cellA M σ (l + 1) (M.F.flagSlope g.val)).1
        rw [cellA_flag, cellA_flag]
        exact dpt_mono l g }

end TreeInput
end Halving
