/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Inventory

/-!
# Coordinates in complete
-/

@[expose] public section
noncomputable section
open C185Mix C185Grade C185Square C185Multi
namespace C185Complete
variable {N q : ℕ}

/-- The site at offset `k` along a regular antidiagonal block. -/
def point (hq : 21 ≤ q) (b : Chart N q) (k : Fin ((q - 1) + 1)) : Site N :=
  (⟨base b+k.val,by
    have i := b.1.isLt; have s := k.isLt
    have g := Nat.mul_le_mul_right q (show b.1.val+2≤R N q by omega)
    rw [Nat.add_mul] at g
    have r : R N q*q≤N-40 := Nat.div_mul_le_self ..
    unfold base;omega⟩,⟨b.2.val+q-k.val,by have t := b.2.isLt;omega⟩)
theorem point_id (hq : 21 ≤ q) (b : Chart N q) (k : Fin ((q - 1) + 1)) :
    blockID (Cuts N q hq) (point hq b k)=chartID hq b := by
  apply (chart_spec ..).mpr; have t := k.isLt; dsimp only [point]; omega
theorem vertex_chart (hq : 21 ≤ q) (b : Chart N q) :
    Function.Bijective (fun k => (⟨point hq b k,
      point_id hq b k⟩ : Vert (Cuts N q hq) (chartID hq b))) := by
  constructor
  · intro k t eq; have h := congrArg (fun v : Vert _ _ => v.val.1.val) eq
    exact Fin.ext (Nat.add_left_cancel h)
  · intro v; have h := (chart_spec hq b _).mp v.property
    let k : Fin ((q-1)+1) := ⟨v.val.1.val-base b,by omega⟩
    refine ⟨k,Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;> dsimp [point,k] <;> omega

/-- The edge joining consecutive sites `k` and `k + 1` in a regular block. -/
def sampleEdge (hq : 21 ≤ q) (b : Chart N q) (k : Fin (q - 1)) : Edge N :=
  (⟨base b+k.val,by have t := (point hq b k.succ).1.isLt;
                     change base b+(k.val+1)<N+1 at t;omega⟩,
   ⟨b.2.val+q-(k.val+1),by have t := b.2.isLt;omega⟩)
theorem edge_ends (hq : 21 ≤ q) (b : Chart N q) (k : Fin (q - 1)) :
    vLeft (sampleEdge hq b k)=point hq b k.castSucc ∧ vRight (sampleEdge hq b k)=point hq b
      k.succ := by
  have h := k.isLt
  constructor <;> apply Prod.ext <;> apply Fin.ext <;> dsimp [point,sampleEdge,vRight,
    vLeft] <;> omega

/-- The chart edge at offset `k`, certified to have both endpoints in the block. -/
def indexedEdge (hq : 21 ≤ q) (b : Chart N q) (k : Fin (q - 1)) :
    EdgesIn (Cuts N q hq) (chartID hq b) :=
  ⟨sampleEdge hq b k,by rw [(edge_ends hq b k).1];apply point_id,
    by rw [(edge_ends hq b k).2];apply point_id⟩
theorem edge_chart (hq : 21 ≤ q) (b : Chart N q) : Function.Bijective (indexedEdge hq b) := by
  constructor
  · intro k t eq
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun e : EdgesIn _ _ => e.val.1.val) eq))
  · intro e
    have L := (chart_spec hq b _).mp e.property.1
    have U := (chart_spec hq b _).mp e.property.2
    change base b ≤ e.val.1.val ∧ _ ∧ e.val.1.val+(e.val.2.val+1)=_ at L
    change _ ∧ e.val.1.val+1 < base b+q ∧ _ at U
    let k : Fin (q-1) := ⟨e.val.1.val-base b,by omega⟩
    refine ⟨k,Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;>
      dsimp [indexedEdge,sampleEdge,k] <;> omega

theorem regular_dimensions {hq : 21 ≤ q} {j : BlockID N} (H : Regular (Cuts N q hq) j) :
    Nat.card (Vert (Cuts N q hq) j)=q ∧ Nat.card (EdgesIn (Cuts N q hq) j)=q-1 := by
  obtain ⟨b,rfl⟩ := regular_is_chart hq H
  have f := Nat.card_congr (Equiv.ofBijective _ (vertex_chart hq b))
  have g := Nat.card_congr (Equiv.ofBijective _ (edge_chart hq b))
  rw [Nat.card_fin] at f g; exact ⟨f.symm.trans (by omega),g.symm⟩
end C185Complete
