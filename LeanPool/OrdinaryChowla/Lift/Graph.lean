/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.GCongr

/-! # Labelled edges and fresh choices of prime pairs -/

@[expose] public section

namespace Chowla.Lift

open Finset

/-- Finite set of ordered label pairs on each directed edge. -/
abbrev Edges (α : Type*) := α → α → Finset (ℕ × ℕ)
/-- A vertex with the two products of labels accumulated along a walk. -/
abbrev State (α : Type*) := α × ℕ × ℕ

variable {α : Type*} [DecidableEq α]

/-- The labelled triples adjacent to x, keeping only endpoints in V. -/
def row (E : Edges α) (V : Finset α) (x : α) : Finset (State α) :=
  V.biUnion (fun y => (E x y).image (fun t => (y, t)))

variable {E : Edges α} {V : Finset α} {x y : α} {p q : ℕ}

@[simp] theorem mem_row : (y, p, q) ∈ row E V x ↔ y ∈ V ∧ (p, q) ∈ E x y := by
  simp [row]

theorem row_card (E : Edges α) (V : Finset α) (x : α) :
    (row E V x).card = ∑ y ∈ V, (E x y).card := by
  rw [row, card_biUnion]
  · exact sum_congr rfl fun _ _ => card_image_of_injective _ (Prod.mk_right_injective _)
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro z hi hj
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    obtain ⟨v, _, he⟩ := mem_image.mp hj
    exact hij (congrArg Prod.fst he.symm)

/-- Both projections from an edge of fixed label are injective. -/
structure Labelling (E : Edges α) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime
  labels : ∀ {x y p q}, (p, q) ∈ E x y → p ∈ P ∧ q ∈ P
  target : ∀ {x y z p q}, (p, q) ∈ E x y → (p, q) ∈ E x z → y = z
  source : ∀ {x y z p q}, (p, q) ∈ E x y → (p, q) ∈ E z y → x = z

variable {P : Finset ℕ}

omit [DecidableEq α] in
theorem Labelling.of_location {X : α → ℝ} {Q : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : 0 < Q) (hband : ∀ p ∈ P, Q ≤ p)
    (hsep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|)
    (hl : ∀ {x y p q}, (p, q) ∈ E x y → p ∈ P ∧ q ∈ P)
    (he : ∀ {x y p q}, (p, q) ∈ E x y → |p * X x - q * X y| ≤ Q / 10) :
    Labelling E P := by
  refine ⟨hP, hl, ?_, ?_⟩
  · intro x y z p q hxy hxz
    by_contra hyz
    have hle : Q ≤ |q * X y - q * X z| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (hband _ (hl hxy).2).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (hsep y z hyz))
    have h1 := he hxy
    rw [abs_sub_comm] at h1
    linarith [abs_sub_le (q * X y) (p * X x) (q * X z), he hxz]
  · intro x y z p q hxy hzy
    by_contra hxz
    have hle : Q ≤ |p * X x - p * X z| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (hband _ (hl hxy).1).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (hsep x z hxz))
    have h2 := he hzy
    rw [abs_sub_comm] at h2
    linarith [abs_sub_le (p * X x) (q * X y) (p * X z), he hxy]

theorem Labelling.row_inj (h : Labelling E P) (V : Finset α) (x : α) :
    Set.InjOn Prod.snd (↑(row E V x) : Set (State α)) := by
  rintro ⟨y, p, q⟩ ha ⟨z, p', q'⟩ hb he
  change (p, q) = (p', q') at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [h.target (mem_row.mp ha).2 (mem_row.mp hb).2]

theorem Labelling.row_le (h : Labelling E P) (V : Finset α) (x : α) :
    (row E V x).card ≤ P.card ^ 2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn Prod.snd _ (h.row_inj V x)
  rintro ⟨y, p, q⟩ hy
  exact mem_product.mpr (h.labels (mem_row.mp hy).2)

/-- A single coordinate can be excluded at a cost of at most one row label per
value of the other coordinate. -/
theorem Labelling.delete_cost (h : Labelling E P) (V : Finset α) (x : α)
    (A B : Finset ℕ) (diag : Bool)
    (s : Finset (State α)) (hsub : s ⊆ row E V x)
    (hbad : ∀ z ∈ s, z.2.1 ∈ A ∨ z.2.2 ∈ B ∨ (diag = true ∧ z.2.1 = z.2.2)) :
    s.card ≤ (A.card + B.card + diag.toNat) * P.card := by
  let D := if diag then P.image (fun p => (p, p)) else ∅
  have hD : D.card ≤ diag.toNat * P.card := by
    cases diag <;> simp [D, card_image_le]
  have hle : s.card ≤ ((A ×ˢ P) ∪ (P ×ˢ B) ∪ D).card := by
    apply card_le_card_of_injOn Prod.snd _ ((h.row_inj V x).mono hsub)
    rintro ⟨y, p, q⟩ hy
    obtain ⟨hp, hq⟩ := h.labels (mem_row.mp (hsub hy)).2
    rcases hbad _ hy with ha | hb | ⟨hd, he⟩
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨ha, hq⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hp, hb⟩))
    · change p = q at he
      subst q
      apply mem_union_right
      simp [D, hd, hp]
  apply hle.trans
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) hD).trans ?_)
  rw [card_product, card_product]
  exact le_of_eq (by ring)

end Chowla.Lift
