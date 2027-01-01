/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Frame

/-! # The divergence form of the source survives differentiation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [Fintype ι] {X : ι → VF E} {T : VF E}
  {f g : 𝓓_{K}(E, ℝ)} {h : ι → 𝓓_{K}(E, ℝ)}

theorem second_comm (X Z : VF E) (f g : D) :
    diff Z (diff X (diff X f)) - diff X (diff X (diff Z f)) + diff Z (diff X g) =
      (diff (bracket (bracket Z X) X) f + diff (bracket Z X) g) +
      diff X (diff (bracket Z X) f + diff (bracket Z X) f + diff Z g) := by
  simp only [comm,map_add,map_sub]
  abel

theorem Equation.derive (a : Equation T X f g h) (Z : VF E) :
    Equation T X (diff Z f)
      (diff Z g + diff (bracket T Z) f +
        ∑ i, (diff (bracket (bracket Z (X i)) (X i)) f + diff (bracket Z (X i)) (h i)))
      (fun i => diff (bracket Z (X i)) f + diff (bracket Z (X i)) f + diff Z (h i)) := by
  have b := congrArg (diff Z) (sub_eq_iff_eq_add.mp a)
  rw [map_add,map_add,map_sum,map_sum] at b
  have c := congrArg (fun F : ι → D => ∑ i, F i)
    (funext fun i => second_comm (X i) Z f (h i))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib] at c
  unfold Equation
  rw [add_assoc (diff Z g + _),← c,comm T Z,b]
  abel

end
end LiYau.Subelliptic
