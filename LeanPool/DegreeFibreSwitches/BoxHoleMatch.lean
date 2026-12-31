/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxHoleStep
public import LeanPool.DegreeFibreSwitches.BoxFacts
public import LeanPool.DegreeFibreSwitches.BoxDegrees

/-! # Two alternating realizations with the same saturated background -/

@[expose] public section
namespace DegreeBox.HoleProof

variable {n : Nat} {c : Caps n} {z : Fin n} {w : List (Fin n)}

private theorem first_edge (a b : Fin n) (u : List (Fin n)) :
    ∃ e, e ∈ evens (walk a u b) := by
  cases u with
  | nil => exact ⟨edge a b, by simp [walk]⟩
  | cons x xs => exact ⟨edge a x, by simp [walk]⟩

/-- A path between the two realizations forces a square made of walked edges. -/
theorem witnesses (h : Hole c z w) (nd : (walk z w z).Nodup) :
    ∃ U : Graph n, Fits c (U ++ evens (walk z w z)) ∧ Fits c (U ++ odds (walk z w z)) ∧
      (Reach (Fits c) (U ++ evens (walk z w z)) (U ++ odds (walk z w z)) →
        ∃ a b d e, [a,b,d,e].Nodup ∧ edge a b ∈ walk z w z ∧ edge b d ∈ walk z w z ∧
          edge d e ∈ walk z w z ∧ edge e a ∈ walk z w z) := by
  obtain ⟨simple, _, odd, fit, support⟩ := h
  let W := walk z w z
  obtain ⟨U, full⟩ := full_exists c (evens (z :: w))
  have turn := alt_perm W
  have allowed : Fits c (evens W ++ odds W) := (fits_perm turn).mpr fit
  have left : evens W ⊆ W := fun _ he => turn.mem_iff.mp (List.mem_append_left _ he)
  have right : odds W ⊆ W := fun _ he => turn.mem_iff.mp (List.mem_append_right _ he)
  have cross := cycle_crossing z w odd
  have shores := separate ((alt_perm (z :: w)).nodup_iff.mpr simple)
  have apart := full.apart shores cross
  refine ⟨U, full.fits (fits_left allowed) (fun e hu he => apart e hu (left he)),
    full.fits (fits_right allowed) (fun e hu he => apart e hu (right he)), ?_⟩
  intro path
  apply Classical.byContradiction
  intro none
  obtain ⟨e, he⟩ := first_edge z z w
  apply different U he (separate (turn.nodup_iff.mpr nd))
  have stop : ∀ X Y, (U ++ evens W).Perm X → Fits c Y → Switch X Y → False :=
    fun _ _ start fy move => none (square_of_switch full cross left support start fy move)
  exact trapped stop path (List.Perm.refl _)

end DegreeBox.HoleProof
end
