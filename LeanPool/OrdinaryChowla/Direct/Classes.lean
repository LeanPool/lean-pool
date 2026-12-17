/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Roster
public import LeanPool.OrdinaryChowla.Direct.Observable
public import LeanPool.OrdinaryChowla.Progressions.Geometry.RationalModelCoordinates

/-! # Finite coding of the grid models at fixed complexity

The code records the lattice scale, all bracket coefficients and all
the filtration layers. Labels are finite because every entry has bounded
rational height. The representatives are actual admissible models.
-/

@[expose] public section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Grid

variable {s d : ℕ} {q : ℝ}

/-- Equality of the grid and the rational coordinates specifying the model. -/
def Same (D E : Grid s d q) : Prop :=
  D.base.model.grid = E.base.model.grid ∧
    D.base.model.rationalModelCoordinates = E.base.model.rationalModelCoordinates

theorem exists_representatives (s d : ℕ) (hq : 0 ≤ q) :
    ∃ S : Finset (Grid s d q), ∀ D, ∃ E ∈ S, Same D E := by
  let T : Set (RationalModelCoordinateIndex s d → ℚ) :=
    {c | ∀ z, rationalLogHeight (c z) ≤ q}
  obtain ⟨hfin, _⟩ := finite_card_bounded_height_arrays T ⌈Real.exp q⌉₊
    (fun _ hc z => rationalHeightLE_ceil_exp (hc z))
  let : Fintype T := hfin.fintype
  let code (D : Grid s d q) : Fin (⌈Real.exp q⌉₊ + 1) × T :=
    (⟨D.base.model.grid, Nat.lt_succ_of_le
      (Nat.cast_le.mp (D.budget.2.1.trans (Nat.le_ceil _)))⟩,
      ⟨D.base.model.rationalModelCoordinates,
        D.base.model.rationalModelCoordinates_height hq D.budget⟩)
  obtain ⟨S, _, hS⟩ := finite_representatives code
  refine ⟨S, fun D => ?_⟩
  obtain ⟨E, hE, he⟩ := hS D
  exact ⟨E, hE, congrArg Fin.val (congrArg Prod.fst he.symm),
    congrArg Subtype.val (congrArg Prod.snd he.symm)⟩

end Grid

/-- The dimension is itself bounded by the budget, so the lists in all
dimensions combine to give a single finite list. -/
theorem exists_grid_roster (s : ℕ) {q r : ℝ} (hq : 0 ≤ q) (hr : q ≤ r) :
    ∃ B : Roster s r, ∀ d (D : Grid s d q),
      ∃ E : Grid s d q, Grid.Same D E ∧
        ∀ a : E.base.Observable r, B.Realizes (fun n => a.val.eval (fun _ => n)) := by
  choose S hS using fun d => Grid.exists_representatives s d hq
  let I := Σ d : Fin (⌈q⌉₊ + 1), ↥(S d.val)
  let B : Roster s r := {
    I := I
    dim := fun i => i.1.val
    space := fun i => i.2.val.base
    bound := fun i => i.2.val.budget.mono i.2.val.base.model hr
    grid := fun i => i.2.val.lattice }
  refine ⟨B, fun d D => ?_⟩
  obtain ⟨E, hE, he⟩ := hS d D
  have hd : d ≤ ⌈q⌉₊ := Nat.cast_le.mp (D.budget.1.trans (Nat.le_ceil _))
  let i : I := ⟨⟨d, Nat.lt_succ_of_le hd⟩, ⟨E, hE⟩⟩
  exact ⟨E, he, fun a => ⟨i, a, a.val.orbit, rfl⟩⟩

end Chowla.Direct
