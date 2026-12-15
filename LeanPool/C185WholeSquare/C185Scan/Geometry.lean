/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Collar.Translates

/-! Exact square geometry of every eligible overlapping translate. The
periodic retained boxes use the native B70 disjoint height geometry. -/

@[expose] public section

noncomputable section
open C185Square C185Collar Finset
namespace C185Scan

/-- A retained-block anchor and the offset of a length-`L` window in that block. -/
abbrev Offset (N m L : ℕ) := Anchor N m × Fin (m+1-L)

/-- Send a retained block and an internal offset to the window's global start. -/
def startMap (N m L : ℕ) (H : L ≤ m) (p : Offset N m L) : Start N L :=
  (⟨p.1.1.val*(m+1)+p.2.val, by
    have h := Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt p.1.1.isLt)
    have hh := Nat.div_mul_le_self (N+1) (m+1)
    have hd := p.2.isLt
    simp only [strips,Nat.succ_mul] at h
    omega⟩,
   ⟨p.1.2.val+(m-p.2.val-L), by
     have hy := p.1.2.isLt
     simp only [starts] at hy
     have hd := p.2.isLt
     omega⟩)

theorem startMap_injective (N m L : ℕ) (H : L ≤ m) :
    Function.Injective (startMap N m L H) := by
  rintro ⟨⟨u,v⟩,d⟩ ⟨⟨u',v'⟩,d'⟩ h
  have hx := congrArg (fun a : Start N L => a.1.val) h
  have hy := congrArg (fun a : Start N L => a.2.val) h
  change u.val*(m+1)+d.val = u'.val*(m+1)+d'.val at hx
  have hd := congrArg (fun n => n % (m+1)) hx
  have dlt : d.val < m+1 := lt_of_lt_of_le d.isLt (Nat.sub_le ..)
  have dlt' : d'.val < m+1 := lt_of_lt_of_le d'.isLt (Nat.sub_le ..)
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt dlt, Nat.mod_eq_of_lt dlt'] at hd
  have eqd : d = d' := Fin.ext hd
  subst d'
  have equ : u = u' := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _)
    (Nat.add_right_cancel hx))
  subst u'
  change v.val+(m-d.val-L) = v'.val+(m-d.val-L) at hy
  cases (show v = v' from Fin.ext (Nat.add_right_cancel hy))
  rfl

/-- The injective map from block offsets to global starts of length-`L` windows. -/
def embedStart (N m L : ℕ) (H : L ≤ m) : Offset N m L ↪ Start N L :=
  ⟨startMap N m L H,startMap_injective N m L H⟩

/-- The global starts whose windows lie inside retained blocks. -/
def good (N m L : ℕ) (H : L ≤ m) : Finset (Start N L) :=
  Finset.univ.map (embedStart N m L H)

/-- The global starts whose windows do not lie inside retained blocks. -/
def bad (N m L : ℕ) (H : L ≤ m) : Finset (Start N L) :=
  Finset.univ \ good N m L H

/-- The block-edge index corresponding to edge `j` at window offset `d`. -/
def offsetEdge {m L : ℕ} (H : L ≤ m) (d : Fin (m + 1 - L)) (j : Fin L) : Fin m :=
  ⟨d.val+j.val,by have := d.isLt; have := j.isLt; omega⟩

/-- Reading a window on the globally observed field is exactly reading its
subword in the retained independent block at the explicit position. -/
theorem good_read_is_subword (N m L : ℕ) (H : L ≤ m)
    (w : Edge N → Fin 3) (p : Offset N m L) (j : Fin L) :
    C185Collar.read N L w (embedStart N m L H p) j =
      readField N m w ((anchor N m).symm p.1) (offsetEdge H p.2 j) := by
  simp only [C185Collar.read,readField]
  apply congrArg w
  apply Prod.ext <;> apply Fin.ext
  · simp [C185Collar.edge,embedStart,startMap,edgeAt,vertex,offsetEdge,Nat.add_assoc]
  · change p.1.2.val + (m-p.2.val-L) + (L-(j.val+1)) =
      ((anchor N m) ((anchor N m).symm p.1)).2.val + (m-(p.2.val+j.val+1))
    rw [Equiv.apply_symm_apply]
    have := p.2.isLt
    have := j.isLt
    omega

theorem good_card (N m L : ℕ) (H : L ≤ m) :
    (good N m L H).card = strips N m * starts N m * (m+1-L) := by
  simp [good,Offset,Anchor,Fintype.card_prod,Nat.mul_assoc]

theorem bad_add_good (N m L : ℕ) (H : L ≤ m) :
    (bad N m L H).card + (good N m L H).card = (N+1-L)^2 := by
  rw [bad, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
    C185Collar.starts_card]

theorem bad_count (N m L : ℕ) (H : L ≤ m) :
    (bad N m L H).card = (N+1-L)^2 - strips N m * starts N m * (m+1-L) := by
  have hh := bad_add_good N m L H
  rw [good_card] at hh
  omega

end C185Scan
