/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Euler
public import LeanPool.WhiteheadAsphericity.IdentitySystem.AnalysisImports

/-! The numerical part of the boundary argument, including variables whose
own row has no disks. All counts use natural numbers without subtraction. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams

/-- Combine the cycle formula with the two upper bounds for the factors.
Here d counts darts, q counts faces, and f is the fixed-space dimension. -/
theorem phase_sum_le {d q f : ℕ} {s : ℝ} (h : d + 4 ≤ 2 * f + 2 * q)
    (hu : ((d : ℝ) - q) / 2 + s ≤ (d : ℝ) / 4 + ((d : ℝ) - f) / 2) :
    s ≤ (q : ℝ) - 1 := by
  have hr : (d : ℝ) + 4 ≤ 2 * f + 2 * q := by exact_mod_cast h
  linarith

namespace ClosedDiagram
variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype V]

/-- The index of a copy is shared by the two orientations of a row. -/
abbrev Copies (i : Fin m) := Fin (diskCount C.atlas.row C.atlas.orient i 1)

/-- Incidence constraints are needed only on the active rows. -/
abbrev Active := {i : Fin m // 0 < diskCount C.atlas.row C.atlas.orient i 1}

theorem nonempty_copies (i : C.Active) : Nonempty (C.Copies i) :=
  Fin.pos_iff_nonempty.mp i.property

theorem active_sum :
    ∑ i : C.Active, Fintype.card (C.Copies i) =
      ∑ i, diskCount C.atlas.row C.atlas.orient i 1 := by
  let k := fun i => diskCount C.atlas.row C.atlas.orient i 1
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < k i) k
  have hz : (∑ i : {j // ¬0 < k j}, k i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_not_pos i.property
  rw [hz, add_zero] at hs
  simpa only [Copies, Fintype.card_fin] using hs

variable [Fintype D] [Nonempty D]

/-- Exact threshold for the fixed-space dimension supplied by doubling. -/
theorem boundary_count (hc : C.ribbon.Connected) (hp : C.ribbon.Planar)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
    {f : ℕ} (hf : 2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) ≤ f) :
    Fintype.card D + 4 ≤ 2 * f + 2 * Nat.card (Quotient (orbit C.ribbon.face)) := by
  have he := C.euler_balance hc hp hw
  have hd := C.band_count
  rw [Nat.card_eq_fintype_card (α := D)] at hd
  omega

/-- The conclusion still uses all darts, including those whose variable
does not index an active row. -/
theorem boundary_count_active (hc : C.ribbon.Connected) (hp : C.ribbon.Planar)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
    {f : ℕ} (hf : 2 * (∑ i : C.Active, Fintype.card (C.Copies i)) ≤ f) :
    Fintype.card D + 4 ≤ 2 * f + 2 * Nat.card (Quotient (orbit C.ribbon.face)) := by
  rw [C.active_sum] at hf
  exact C.boundary_count hc hp hw hf

end ClosedDiagram
end IdentitySystem.Diagrams
