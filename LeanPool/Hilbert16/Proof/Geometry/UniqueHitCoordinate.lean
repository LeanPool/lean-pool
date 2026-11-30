/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap

/-! # Unique Hit Coordinate -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov.ConnectionData
open Hilbert16Target (Plane)
variable {I : Type*} [Fintype I]

/-- If a hit exists at zero, the total selector is zero, including its fallback case.
Source: the totalization convention of D_G06_SeparatrixGap. -/
theorem uniqueHitCoordinate_zero {hit : ℝ → Prop} (hzero : hit 0) :
    uniqueHitCoordinate hit = 0 := by
  classical
  unfold uniqueHitCoordinate
  split_ifs with h
  · exact h.unique h.exists.choose_spec hzero
  · rfl

/-- A unique actual hit is selected by the total coordinate.
Source: D_G06_SeparatrixGap. -/
theorem uniqueHitCoordinate_eq {hit : ℝ → Prop} {s : ℝ}
    (hs : hit s) (hunique : ∀ r, hit r → r = s) : uniqueHitCoordinate hit = s := by
  classical
  have h : ∃! r, hit r := ⟨s, hs, hunique⟩
  simp only [uniqueHitCoordinate, dite_eq_left h]
  exact hunique _ h.exists.choose_spec

end Hilbert16.Melnikov.ConnectionData
