/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxFigureDef
public import LeanPool.DegreeFibreSwitches.BoxHole

/-! # The saturated alternative to the two printed states -/

@[expose] public section
namespace DegreeBox.Figure

open HoleProof

/-- Filling the triangle on labels 1, 3 and 5 prevents a first switch
between the two alternating matchings of the displayed hexagon. -/
theorem blocked : ¬ Reach (Fits box) (saturated ++ first) (saturated ++ second) := by
  have triangle : Full box [0,2,4] saturated := by
    have counts : ∀ i j : Fin 6, saturated.count (i,j) =
        if i.val < j.val ∧ i ∈ [0,2,4] ∧ j ∈ [0,2,4] then box (i,j) else 0 := by
      decide
    exact fun e => counts e.1 e.2
  have support : ∀ s ∈ ([0,2,4] : List (Fin 6)), ∀ t ∈ [1,3,5],
      0 < box (edge s t) → edge s t ∈ walk 0 [1,2,3,4,5] 0 := by
    decide
  let w : List (Fin 6) := [1,2,3,4,5]
  have simple : (0 :: w).Nodup := by decide
  have long : 6 ≤ w.length + 1 := by decide
  have cross : Crossing [0,2,4] [1,3,5] (walk 0 w 0) :=
    cycle_crossing 0 w (by decide)
  have order := alt_perm (walk 0 w 0)
  have sub : first ⊆ walk 0 w 0 :=
    fun _ he => order.mem_iff.mp (List.mem_append_right _ he)
  have dis : Apart first second :=
    apart_symm (separate (order.nodup_iff.mpr (walk_cycle_nodup simple long)))
  have stop : ∀ X Y, (saturated ++ first).Perm X → Fits box Y → Switch X Y → False := by
    intro X Y start fit sw
    obtain ⟨_, _, _, _, four, ab, bd, de, ea⟩ :=
      square_of_switch triangle cross sub support start fit sw
    exact walk_no_square simple long four ab bd de ea
  intro path
  exact different saturated (show (1,2) ∈ first from List.mem_cons_self ..)
    dis (trapped stop path (List.Perm.refl _))

end DegreeBox.Figure
end
