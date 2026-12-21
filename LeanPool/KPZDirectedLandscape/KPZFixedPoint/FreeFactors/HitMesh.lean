/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.DiscreteHit
import Mathlib.Tactic.Ring

/-! Exact recovery on the time and height lattice of successful hits. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem packedFactors_hit_time_floor (ε : TASEP.Positive) (d : ℕ) :
    ⌊(ε.val * (d : ℝ)) / ε.val⌋.toNat = d := by
  rw [mul_div_cancel_left₀ _ ε.property.ne', ← Int.cast_natCast, Int.floor_intCast,
    Int.toNat_natCast]

theorem packedFactors_hit_start_floor {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (y : ℤ) (d : ℕ) :
    packedStart h ε
      (Real.sqrt ε.val * ((packedAnchor h ε - y - 2 * (d : ℤ) : ℤ) : ℝ))
        - 2 * (d : ℤ) = y := by
  rw [packedStart, mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos ε.property).ne',
    Int.floor_intCast]
  ring

/-- A successful hit recovers its time index and its microscopic walk position exactly. -/
theorem packedFactors_recover_first_hit {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (z : ℝ) (w : Fin (TASEP.packedSites h ε).card → ℕ)
    (S β : ℝ) (hhit : packedFirstHit h ε z w = some (S, β)) :
    ∃ d : Fin (TASEP.packedSites h ε).card,
      S = ε.val * (d.val : ℝ) ∧
      ⌊S / ε.val⌋.toNat = d.val ∧
      packedStart h ε β - 2 * (d.val : ℤ) =
        discreteWalkPosition w (packedStart h ε z) d.val := by
  classical
  unfold packedFirstHit at hhit
  dsimp only at hhit
  obtain ⟨d, _, he⟩ := Option.map_eq_some_iff.mp hhit
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨d, rfl, packedFactors_hit_time_floor ε d.val, packedFactors_hit_start_floor h ε _ d.val⟩

end KPZDirectedLandscape.KPZFixedPoint
