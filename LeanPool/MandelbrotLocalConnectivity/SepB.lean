/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SepA
public import LeanPool.MandelbrotLocalConnectivity.YzM

/-! # `RootOff` for the base of the puzzle: the hypothesis `hR` of `Yoc.base_of` -/

public section

open Set

namespace MLC.Yoc
open MLC.Fib MLC.MilS MLC.Btt MLC.WakeD MLC.ParamFacts MLC.StarRot MLC.DynR

/-- **A continuum of parameters of `Mrep` in the base does not contain its root.** -/
theorem rootOff {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {n : ℕ} {t t' : ℝ} {r : ℂ}
    (B : Base Θ W α) (R : Root Θ W α n t t' r) : RootOff W r :=
  fun K hKM hK hKc hKW hrep hne =>
  by
  have hr : r ∉ W := fun h => connectedComponentIn_subset _ _ (R.wp h) (Or.inr rfl)
  exact
    Sep.root_off R.po B.opn B.conn hr
      (fun c hc => ⟨(B.fix c hc.1).1, (lands_M itf.boe itf.eq hc.2).1 (R.lan c hc.1).1⟩) hKM
      hK hKc hKW (fun c hc => (hrep hc).2.1) hne

end MLC.Yoc
