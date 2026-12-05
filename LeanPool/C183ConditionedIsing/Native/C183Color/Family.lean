/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Color.Partition

/-! No artificial multiplicity in the mixed-periodic partition:
the true short-pocket family and the long-only background recover the
entire original spin. The exact finite color polynomial is reindexed
to those physical families, not to an independent gas. -/

@[expose] public section

namespace C183Color
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The finite family of canonical short pockets of a spin configuration. -/
def shortFamily (s : Mark L) {R : ℕ} (r : R ≤ L) : Finset (Grid L) :=
  univ.image (shortGrid s r)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem short_grid_cuts (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) :
    cutBonds (pocketSpin s r c)=wallBonds s c.val :=
  short_pocket_true_cuts s c.val (c.property.trans_le r)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem short_grid_injective (s : Mark L) {R : ℕ} (r : R ≤ L) :
    Function.Injective (shortGrid s r) := by
  intro c d e
  have fe : pocketSpin s r c=pocketSpin s r d := by
    unfold pocketSpin
    rw [e]
  have cb := congrArg cutBonds fe
  rw [short_grid_cuts s r c,short_grid_cuts s r d] at cb
  obtain ⟨k,kc⟩ := wall_nonempty s c.val
  have kd : k∈wallBonds s d.val := cb ▸ kc
  obtain ⟨n,ec⟩ := (mem_wall _ _ _).mp kc
  obtain ⟨m,ed⟩ := (mem_wall _ _ _).mp kd
  exact Subtype.ext (ec.symm.trans ed)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem short_fill_by_distinct_pockets (s : Mark L) {R : ℕ} (r : R ≤ L) :
    shortFilling s r=∑ u∈shortFamily s r,u := by
  have a := Fintype.sum_subtype_add_sum_subtype
    (fun c : Wall s=>(wallBonds s c).card<R) (fillIfShort s r)
  have z : (∑ c : {c : Wall s // ¬(wallBonds s c).card<R},fillIfShort s r c.val)=0 := by
    apply sum_eq_zero
    intro c _
    simp [fillIfShort,c.property]
  rw [z,add_zero] at a
  change (∑ c : Short s R,fillIfShort s r c.val)=shortFilling s r at a
  have q (c : Short s R) : fillIfShort s r c.val=shortGrid s r c := by
    simp [fillIfShort,shortGrid,c.property]
  simp_rw [q] at a
  unfold shortFamily
  rw [sum_image (short_grid_injective s r).injOn]
  exact a.symm

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- Reconstructs spins by adding the pocket grids to the binary background and decoding. -/
def restorePhysical (B : Mark L) (F : Finset (Grid L)) : Mark L :=
  fun x y=>decode ((bits B+∑ u∈F,u) x y)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem restore_physical_family (s : Mark L) {R : ℕ} (r : R ≤ L) :
    restorePhysical (longBackground s r) (shortFamily s r)=s := by
  unfold restorePhysical
  rw [←short_fill_by_distinct_pockets s r,long_background_recover]
  funext x y
  apply bval_inj
  exact bval_decode _

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The short-pocket families realized by configurations with the given long background. -/
def allowedPhysicalFamilies (B : Mark L) {R : ℕ} (r : R ≤ L) : Finset (Finset (Grid L)) :=
  (univ.filter (fun s : Mark L=>longBackground s r=B)).image (fun s=>shortFamily s r)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem only_actual_families (B : Mark L) {R : ℕ} (r : R ≤ L) (F : Finset (Grid L)) :
    F∈allowedPhysicalFamilies B r ↔ ∃ s,longBackground s r=B ∧ shortFamily s r=F := by
  simp [allowedPhysicalFamilies]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem fixed_background_family_injective (B : Mark L) {R : ℕ} (r : R ≤ L) :
    Set.InjOn (fun s : Mark L=>shortFamily s r) {s | longBackground s r=B} := by
  intro s hs u hu e
  have a := restore_physical_family s r
  have b := restore_physical_family u r
  change longBackground s r=B at hs
  change longBackground u r=B at hu
  change shortFamily s r=shortFamily u r at e
  rw [hs,e] at a
  rw [hu] at b
  exact a.symm.trans b

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The color polynomial evaluated on the spin configuration restored from the family. -/
def familyColor (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L) (F : Finset (Grid L)) : ℝ :=
  colorPoly β J t a (restorePhysical B F) B r

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem finite_mixed_pressure_on_true_families (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) :
    nativeMixedShortΞ β J t a B r=∑ F∈allowedPhysicalFamilies B r,familyColor β J t a B r F := by
  unfold nativeMixedShortΞ allowedPhysicalFamilies familyColor
  rw [←sum_filter]
  have inj : Set.InjOn (fun s : Mark L=>shortFamily s r)
      (↑(univ.filter (fun s : Mark L=>longBackground s r=B)) : Set (Mark L)) :=
    (fixed_background_family_injective B r).mono (fun s h=>(mem_filter.mp h).2)
  rw [sum_image inj]
  apply sum_congr rfl
  intro s hs
  have e : longBackground s r=B := (mem_filter.mp hs).2
  have rest := restore_physical_family s r
  rw [e] at rest
  rw [rest]

end
end C183Color
