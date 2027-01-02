/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Ops
import LeanPool.EllipticCurveModularity.Support.Algebra.Order.MultiplicationBounds

/-! # Edges of products and compositions of stock tables -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

variable {d : ℕ} {S : Stock d} {G : S.Table} {u v : S.Scalar}
variable {z x i : S.slot} {y : S.Y}

namespace Stock

open scoped Classical in
private theorem exists_edge {I : Type} (a b : I → ℤ)
    (h : ∑ᶠ i, a i * b i ≠ 0) : ∃ i, a i ≠ 0 ∧ b i ≠ 0 := by
  by_contra k
  have : ∀ i, a i * b i = 0 := fun i =>
    by_contra fun hi => k ⟨i, mul_ne_zero_iff.mp hi⟩
  exact h (by simp [this])

open scoped Classical in
theorem edge_mul (h : S.mul u v z x ≠ 0) :
    ∃ i, u z i ≠ 0 ∧ v i x ≠ 0 := exists_edge (u z) (v · x) h

open scoped Classical in
theorem edge_post (h : S.post u G z x y ≠ 0) :
    ∃ i, u z i ≠ 0 ∧ G i x y ≠ 0 := exists_edge (u z) (G · x y) h

open scoped Classical in
theorem edge_pre (h : S.pre G u z x y ≠ 0) :
    ∃ i, G z i y ≠ 0 ∧ u i x ≠ 0 := exists_edge (G z · y) (u · x) h
end Stock

namespace Scalar

variable (a : Scalar S u)
include a

open scoped Classical in
theorem place (h : u z x ≠ 0) : S.place z = S.place x :=
  congrArg S.cell (a.color h)

open scoped Classical in
theorem row_zero (h : u z i ≠ 0) (ne : x ≠ i) : u z x = 0 :=
  not_ne_iff.mp fun k => ne (a.row k h)

open scoped Classical in
theorem col_zero (h : u i x ≠ 0) (ne : z ≠ i) : u z x = 0 :=
  not_ne_iff.mp fun k => ne (a.col k h)

open scoped Classical in
theorem mul_left (h : u z i ≠ 0) : S.mul u v z x = u z i * v i x :=
  finsum_eq_single (fun j => u z j * v j x) i fun _ ne => by rw [a.row_zero h ne, zero_mul]

open scoped Classical in
theorem mul_right (h : u i x ≠ 0) : S.mul v u z x = v z i * u i x :=
  finsum_eq_single (fun j => v z j * u j x) i fun _ ne => by rw [a.col_zero h ne, mul_zero]

open scoped Classical in
theorem post_apply (h : u z i ≠ 0) : S.post u G z x y = u z i * G i x y :=
  finsum_eq_single (fun j => u z j * G j x y) i fun _ ne => by rw [a.row_zero h ne, zero_mul]

open scoped Classical in
theorem pre_apply (h : u i x ≠ 0) : S.pre G u z x y = G z i y * u i x :=
  finsum_eq_single (fun j => G z j y * u j x) i fun _ ne => by rw [a.col_zero h ne, mul_zero]

open scoped Classical in
theorem mul (b : Scalar S v) : Scalar S (S.mul u v) where
  trit z x := by
    by_cases h : S.mul u v z x = 0
    · simp [h]
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    rw [a.mul_left ai, abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (a.trit ..) (abs_nonneg _)
        (b.trit ..)
  row h k := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    obtain ⟨j, aj, bj⟩ := Stock.edge_mul k
    obtain rfl := a.row ai aj
    exact b.row bi bj
  col h k := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    obtain ⟨j, aj, bj⟩ := Stock.edge_mul k
    obtain rfl := b.col bi bj
    exact a.col ai aj
  color h := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    exact (a.color ai).trans (b.color bi)

open scoped Classical in
theorem neg : Scalar S (-u) where
  trit z x := by simpa using a.trit z x
  row h k := a.row (by simpa using h) (by simpa using k)
  col h k := a.col (by simpa using h) (by simpa using k)
  color h := a.color (by simpa using h)

omit a
open scoped Classical in
theorem zero : Scalar S 0 := by constructor <;> simp

open scoped Classical in
theorem identity : Scalar S S.identity where
  trit z x := by by_cases h : z=x <;> simp [Stock.identity,h]
  row h k := by simp only [Stock.identity, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Decidable.not_not] at h k k; exact h.symm.trans k
  col h k := by simp [Stock.identity] at h k; exact h.trans k.symm
  color h := by simp only [Stock.identity, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Decidable.not_not] at h; rw [h]

end Scalar

namespace Gate

open scoped Classical in
theorem zero : Gate S 0 := by constructor <;> simp

open scoped Classical in
theorem neg (g : Gate S G) : Gate S (-G) where
  trit z x y := by simpa using g.trit z x y
  tags h := g.tags (by simpa using h)

open scoped Classical in
theorem post (g : Gate S G) (a : Scalar S u) : Gate S (S.post u G) where
  trit z x y := by
    by_cases h : S.post u G z x y = 0
    · simp [h]
    obtain ⟨i, ai, gi⟩ := Stock.edge_post h
    rw [a.post_apply ai, abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (a.trit ..) (abs_nonneg _)
        (g.trit ..)
  tags h := by
    obtain ⟨i, ai, gi⟩ := Stock.edge_post h
    rw [a.place ai]
    exact g.tags gi

open scoped Classical in
theorem pre (g : Gate S G) (a : Scalar S u) : Gate S (S.pre G u) where
  trit z x y := by
    by_cases h : S.pre G u z x y = 0
    · simp [h]
    obtain ⟨i, gi, ai⟩ := Stock.edge_pre h
    rw [a.pre_apply ai, abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (g.trit ..) (abs_nonneg _)
        (a.trit ..)
  tags h := by
    obtain ⟨i, gi, ai⟩ := Stock.edge_pre h
    rw [← a.place ai]
    exact g.tags gi

end Gate
end OAI.NumberTheory.EllipticRank.Housing
