/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Width

/-! # Two kinds of axes and their wall domains -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Axes are divided into two kinds: `false` and `true`. -/
structure Kinds where
  /-- The function assigning to each axis its kind, `false` or `true`. -/
  kind : ℕ → Bool

namespace Kinds

instance : FunLike Kinds ℕ Bool where
  coe := kind
  coe_injective := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl

@[ext]
theorem ext {k l : Kinds} (h : ∀ i, k i = l i) : k = l :=
  DFunLike.ext _ _ h

variable (k : Kinds)

/-- Axes of kind `c` within `s`. -/
def part (c : Bool) (s : Finset ℕ) : Finset ℕ := s.filter (fun i => k i = c)

/-- All axes in `s` have kind `c`. -/
def Mono (c : Bool) (s : Finset ℕ) : Prop := ∀ ⦃i⦄, i ∈ s → k i = c

/-- Widths block diagonal by kind; no support condition. -/
abbrev Width (rw : Bool) (A : HMat ℕ) : Prop :=
  A.Graded (fun _ => WallDom.field rw) k

/-- Rays rational nonzero and of a single kind. -/
def Ray (v : QRow ℕ) : Prop :=
  v ≠ 0 ∧ ∃ c, v.Graded (fun _ => qRat) (fun _ => c) k

/-- Marker grades: rational symmetric and on `true` axes only. -/
structure Mark (H : HMat ℕ) : Prop where
  entries : H.EntriesIn qRat
  kind ⦃i j⦄ : H i j ≠ 0 → k j = true

/-- A width `A` supported on `s` that satisfies the width condition of the kinds `k`. -/
structure Valid (s : Finset ℕ) (rw : Bool) (A : HMat ℕ) : Prop where
  «on» : A.On s
  width : k.Width rw A

/-- A row `v` supported on the columns `s` that is a ray for the kinds `k`. -/
structure RayOn (s : Finset ℕ) (v : QRow ℕ) : Prop where
  cols : v.Cols s
  ray : k.Ray v

/-- A mark `H` supported on `s` that is admissible for the kinds `k`. -/
structure Allows (s : Finset ℕ) (H : HMat ℕ) : Prop where
  «on» : H.On s
  mark : k.Mark H

/-- The two-kind wall domain on `s`. -/
def dom (s : Finset ℕ) (rw : Bool) : WallDom where
  Valid := k.Valid s rw
  Ray := k.RayOn s
  Scalar := WallDom.scalar rw

end Kinds

/-- A sequence of pairs of axes, and padding axes. See `Pairs.Valid`. -/
structure Pairs where
  /-- The axis indexed by a kind and a position in the sequence of pairs. -/
  axis : Bool → ℕ → ℕ
  /-- The finite set of padding axes. -/
  pad : Finset ℕ

namespace Pairs

variable (p : Pairs)

/-- The set of the first `n` axes of side `c` of the pairing `p`. -/
def axisSet (c : Bool) (n : ℕ) : Finset ℕ := (Finset.range n).image (p.axis c)

/-- The union of the first `n` axes on both sides. -/
def axes (n : ℕ) : Finset ℕ := p.axisSet false n ∪ p.axisSet true n

/-- Unreserved axes in pool. -/
def work (pool : Set ℕ) : Set ℕ :=
  {i ∈ pool | i ∉ p.pad ∧ ∀ c n, i ≠ p.axis c n}

/-- All axes and padding in the pool. Distinct axes of correct kinds;
padding false-kind and disjoint. Infinite supply of unreserved axes. -/
structure Valid (k : Kinds) (pool : Set ℕ) : Prop where
  axis_mem (c n) : p.axis c n ∈ pool
  axis_injective (c) : Function.Injective (p.axis c)
  kind_axis (c n) : k (p.axis c n) = c
  pad_sub : ↑p.pad ⊆ pool
  pad_kind : k.Mono false p.pad
  axis_notMem_pad (c n) : p.axis c n ∉ p.pad
  infinite (c : Bool) : {i ∈ p.work pool | k i = c}.Infinite

/-- Coordinate projection onto a prefix of the axis sequence of one kind. -/
def proj (c : Bool) (n : ℕ) : QMat (Fin n) ℕ :=
  QMat.select (fun i => p.axis c i.val)

/-- Pairing matrix, false rows and true columns. -/
def pairing (n : ℕ) : QMat ℕ ℕ := (p.proj false n).adj * p.proj true n

/-- Symmetric form from pairing (sum with transpose). -/
def form (n : ℕ) : HMat ℕ :=
  ⟨p.pairing n + (p.pairing n).adj, by simp [add_comm]⟩

theorem mat_form (n : ℕ) :
    (p.form n).mat = p.pairing n + (p.pairing n).adj := rfl

end Pairs

end OAI.NumberTheory.BSD.RADCOM.C05
