/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoPathParts
public import LeanPool.DegreeFibreSwitches.IsoCancel
public import LeanPool.DegreeFibreSwitches.IsoParts

/-! # A lower bound from the balanced groups left after cancellation -/

@[expose] public section
namespace DegreeBox.Lower

open DegreeBox.Parts

variable {n : Nat}

/-- Once opposite colours have disjoint supports globally, each surviving
    group is a nonempty balanced block of the residual copies. -/
private theorem part_blocks (D : List (Part n)) (ap : Apart (rs D) (bs D)) :
    Pieces Block D.length (rs D) (bs D) := by
  induction D with
  | nil => exact ⟨rfl, rfl⟩
  | cons d D ih =>
    change Apart (d.red ++ rs D) (d.blue ++ bs D) at ap
    have head : Apart d.red d.blue := fun e r b =>
      ap e (List.mem_append_left _ r) (List.mem_append_left _ b)
    have tail : Apart (rs D) (bs D) := fun e r b =>
      ap e (List.mem_append_right _ r) (List.mem_append_right _ b)
    have ne : d.red ≠ [] := by
      intro h
      have pos := d.pos
      simp [h] at pos
    exact ⟨d.red, d.blue, rs D, bs D, List.Perm.refl _, List.Perm.refl _,
      ⟨⟨d.rc, d.bc, head, d.same⟩, ne⟩, ih tail⟩

/-- Refine the surviving blocks to alternating trails. The maximum number
    of trails bounds the number of blocks and hence the cancellation budget. -/
theorem path_lower {P : Graph n → Prop} {X Y : Graph n} {m p : Nat}
    (h : Path P X Y m) (hp : IsP X Y p) : full X Y / 2 ≤ m + p := by
  obtain ⟨D, net, len, red⟩ := seq_parts h
  obtain ⟨Q, eq, ap, budget⟩ := normalize (m := m) D net (by omega)
  unfold Net at eq
  have res : Residue X Y (rs Q) (bs Q) :=
    residue_iff.mpr ⟨ap, List.perm_append_comm.trans (eq.trans List.perm_append_comm)⟩
  obtain ⟨j, trails, le⟩ := refine_blocks (part_blocks Q ap)
  have bound := hp.2 j ⟨rs Q, bs Q, res, trails⟩
  have size := (hp.size res).2.1
  omega

end DegreeBox.Lower
