/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic

/-! Aligned antidiagonals on the square, with no fictitious independent blocks. -/

@[expose] public section
namespace C185Square

/-- Site in the square with `N + 1` coordinate values on each axis. -/
abbrev Site (N : ℕ) := Fin (N+1) × Fin (N+1)

/-- Number of complete strips of horizontal width `m + 1` sites. -/
def strips (N m : ℕ) := (N+1)/(m+1)

/-- Number of vertical offsets for an `m`-edge block within one strip. -/
def starts (N m : ℕ) := N+1-m

/-- Number of packed antidiagonal blocks over all strips and vertical offsets. -/
def blocks (N m : ℕ) := strips N m * starts N m

/-- The strip and vertical offset specifying a packed antidiagonal block. -/
abbrev Anchor (N m : ℕ) := Fin (strips N m) × Fin (starts N m)

/-- Translate a serial packed-block index into its strip and vertical offset. -/
def anchor (N m : ℕ) : Fin (blocks N m) ≃ Anchor N m := finProdFinEquiv.symm

/-- The site at offset `k` inside the antidiagonal block indexed by `b`. -/
def vertex (N m : ℕ) (b : Anchor N m) (k : Fin (m + 1)) : Site N :=
  (⟨b.1.val*(m+1)+k.val, by
    have h := Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt b.1.isLt)
    have hh := Nat.div_mul_le_self (N+1) (m+1)
    simp only [strips, Nat.succ_mul] at h
    have := k.isLt
    omega⟩,
   ⟨b.2.val+(m-k.val), by have h := b.2.isLt; simp only [starts] at h; omega⟩)

theorem vertex_adjacent (N m : ℕ) (b : Anchor N m) (j : Fin m) :
    ((vertex N m b j.succ).1.val = (vertex N m b j.castSucc).1.val+1) ∧
    ((vertex N m b j.succ).2.val+1 = (vertex N m b j.castSucc).2.val) := by
  simp only [vertex,Fin.val_succ,Fin.val_castSucc]
  have := j.isLt
  omega

theorem vertex_injective (N m : ℕ) :
    Function.Injective (fun a : Anchor N m × Fin (m+1) => vertex N m a.1 a.2) := by
  rintro ⟨⟨u,v⟩,k⟩ ⟨⟨u',v'⟩,k'⟩ h
  have hx := congrArg (fun z : Site N => z.1.val) h
  have hy := congrArg (fun z : Site N => z.2.val) h
  change u.val*(m+1)+k.val = u'.val*(m+1)+k'.val at hx
  have hk := congrArg (fun n => n % (m+1)) hx
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt k'.isLt] at hk
  have ek : k = k' := Fin.ext hk
  subst k'
  have hu : u = u' :=
    Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_right_cancel hx))
  subst u'
  change v.val+(m-k.val) = v'.val+(m-k.val) at hy
  cases (show v = v' from Fin.ext (Nat.add_right_cancel hy))
  rfl

/-- Physical site for a pair of serial packed-block index and within-block offset. -/
def siteAt (N m : ℕ) (p : Fin (blocks N m) × Fin (m + 1)) := vertex N m (anchor N m p.1) p.2

theorem siteAt_injective (N m : ℕ) : Function.Injective (siteAt N m) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have he := vertex_injective N m (a₁ := (anchor N m b,i)) (a₂ := (anchor N m c,j)) h
  exact Prod.ext ((anchor N m).injective (congrArg Prod.fst he))
    (congrArg (fun p : Anchor N m × Fin (m + 1) => p.2) he)

end C185Square
