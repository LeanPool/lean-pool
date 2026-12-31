/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoSufficient
public import LeanPool.DegreeFibreSwitches.IsoSplit
public import LeanPool.DegreeFibreSwitches.BoxLift
public import LeanPool.DegreeFibreSwitches.BoxWidths
public import LeanPool.DegreeFibreSwitches.BoxHole

/-! # Universal connectivity and distance preservation with finite widths -/

@[expose] public section
namespace DegreeBox
variable {n : Nat} {L : Graph n} {c d : Caps n}

theorem Connected.no_failure (h : Connected (InBox L c)) (hL : Clean L) (k : Nat) :
    ¬ Broken (Fits c) k := by
  intro bad
  obtain ⟨X, Y, x, y, same, apart, _⟩ := (broken_lift hL c k).mpr bad
  exact apart (h X Y x y same)

theorem Connected.tests (h : Connected (InBox L c)) (hL : Clean L) : Criteria c := by
  constructor
  · intro a w hole
    exact h.no_failure hL _ (broken_of_hole hole (Nat.le_refl _))
  · intro a u v pair
    exact h.no_failure hL _ (split_broken pair)

/-- Both structural tests can be made on the support and the list of pairs
    having at least two available copies. -/
theorem change_widths (eq : ∀ e, min (c e) 2 = min (d e) 2) (h : Criteria c) :
    Criteria d := by
  have free : ¬ ∃ k, Obstruction d k := by
    rintro ⟨k, obs⟩
    apply h.free
    refine ⟨k, obstruction_mono ?_ ?_ obs⟩
    · intro e _
      have same := eq e
      omega
    · intro e _
      exact Nat.le_of_eq (eq e).symm
  have cl : Clean ([] : Graph n) := by simp [Clean]
  exact (from_free cl free).connected.tests cl

/-- For finite upper bounds, universal connectivity, preservation of unrestricted
    distance with the alternating-trail formula, and the structural tests agree.
    Capping every width at two preserves these tests. -/
theorem finite_isometry {n : Nat} (L : Graph n) (c : Caps n) (hL : Clean L) :
    (Connected (InBox L c) ↔ Isometric (InBox L c)) ∧
    (Isometric (InBox L c) ↔ Criteria c) ∧
    (Criteria c ↔ Criteria (fun e => min (c e) 2)) := by
  have eq (e : Edge n) : min (c e) 2 = min (min (c e) 2) 2 := by omega
  exact ⟨⟨fun h => from_free hL (h.tests hL).free, Isometric.connected⟩,
    ⟨fun h => h.connected.tests hL, fun h => from_free hL h.free⟩,
    ⟨change_widths eq, change_widths (fun e => (eq e).symm)⟩⟩

end DegreeBox
