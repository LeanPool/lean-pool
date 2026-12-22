/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153FiniteWords

public import LeanPool.ThreeFourStateParity.FourState.C153FastTriples
/-! # Exact indexing of the iid reset word into triples and its tail -/

@[expose] public section

open scoped BigOperators

namespace C153.FastSmoothing

/-- Number of complete triples in the (n+1)-bit reset word. -/
abbrev blocks (n : ℕ) : ℕ := (n + 1) / 3

/-- Number of retained trailing bits outside the complete triples. -/
abbrev tailSize (n : ℕ) : ℕ := n + 1 - 3 * blocks n

/-- A reindexing of every site in the word, including the tail. -/
def siteEquiv (n : ℕ) : (Fin (blocks n) × Fin 3 ⊕ Fin (tailSize n)) ≃ Fin (n + 1) :=
  ((finProdFinEquiv : Fin (blocks n) × Fin 3 ≃ Fin (blocks n * 3)).sumCongr
    (Equiv.refl _)).trans ((finSumFinEquiv : Fin (blocks n * 3) ⊕ Fin (tailSize n) ≃
      Fin (blocks n * 3 + tailSize n)).trans (finCongr (by unfold tailSize blocks; omega)))

@[simp] theorem siteEquiv_triple (n : ℕ) (i : Fin (blocks n)) (j : Fin 3) :
    (siteEquiv n (Sum.inl (i, j))).val = j.val + 3 * i.val := rfl

@[simp] theorem siteEquiv_tail (n : ℕ) (j : Fin (tailSize n)) :
    (siteEquiv n (Sum.inr j)).val = blocks n * 3 + j.val := rfl

/-- The triple endpoints, all middle bits, and the tail. -/
abbrev BlockWord (n : ℕ) :=
  (Fin (blocks n) → Bool × Bool) × (Fin (tailSize n) → Bool) × (Fin (blocks n) → Bool)

/-- Bits of a complete triple, listed in their natural order. -/
def tripleBit (e : Bool × Bool) (c : Bool) (j : Fin 3) : Bool :=
  if j = 0 then e.1 else if j = 1 then c else e.2

@[simp] theorem tripleBit_zero (e : Bool × Bool) (c : Bool) : tripleBit e c 0 = e.1 := rfl

@[simp] theorem tripleBit_one (e : Bool × Bool) (c : Bool) : tripleBit e c 1 = c := rfl

@[simp] theorem tripleBit_two (e : Bool × Bool) (c : Bool) : tripleBit e c 2 = e.2 := rfl

/-- Put the block bits into the uncompressed physical reset word. -/
def packWord (n : ℕ) (b : BlockWord n) : Fin (n + 1) → Bool := fun j ↦
  match (siteEquiv n).symm j with
  | Sum.inl (i, k) => tripleBit (b.1 i) (b.2.2 i) k
  | Sum.inr k => b.2.1 k

@[simp] theorem packWord_triple (n : ℕ) (b : BlockWord n)
    (i : Fin (blocks n)) (k : Fin 3) :
    packWord n b (siteEquiv n (Sum.inl (i, k))) = tripleBit (b.1 i) (b.2.2 i) k := by
  simp [packWord]

@[simp] theorem packWord_tail (n : ℕ) (b : BlockWord n) (k : Fin (tailSize n)) :
    packWord n b (siteEquiv n (Sum.inr k)) = b.2.1 k := by
  simp [packWord]

/-- Repacking is a bijection; no bit is omitted or duplicated. -/
def packWordEquiv (n : ℕ) : BlockWord n ≃ (Fin (n + 1) → Bool) where
  toFun := packWord n
  invFun w :=
    (fun i ↦ (w (siteEquiv n (Sum.inl (i, 0))), w (siteEquiv n (Sum.inl (i, 2)))),
      fun k ↦ w (siteEquiv n (Sum.inr k)), fun i ↦ w (siteEquiv n (Sum.inl (i, 1))))
  left_inv := by
    intro b
    rcases b with ⟨e, t, c⟩
    exact Prod.ext (funext (fun i ↦ by simp)) (Prod.ext (funext (fun i ↦ by simp))
      (funext (fun i ↦ by simp)))
  right_inv := by
    intro w
    funext j
    obtain ⟨x, rfl⟩ := (siteEquiv n).surjective j
    rcases x with ⟨i, k⟩ | k
    · fin_cases k <;> simp
    · simp

/-- Extending the native word beyond the last bit is harmless for the path. -/
def extendWord (n : ℕ) (w : Fin (n + 1) → Bool) (j : ℕ) : Bool :=
  if h : j < n + 1 then w ⟨j, h⟩ else false

@[simp] theorem extendWord_val (n : ℕ) (w : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    extendWord n w j.val = w j := by
  simp [extendWord, j.isLt]

@[simp] theorem extendWord_triple (n : ℕ) (b : BlockWord n)
    (i : Fin (blocks n)) (j : Fin 3) :
    extendWord n (packWord n b) (j.val + 3 * i.val) =
      tripleBit (b.1 i) (b.2.2 i) j := by
  rw [← siteEquiv_triple n i j, extendWord_val, packWord_triple]

/-- Product weight of the endpoint pairs alone. -/
def endpointWeight {ι : Type*} [Fintype ι] (p : ℝ) (e : ι → Bool × Bool) : ℝ :=
  ∏ i, bitWeight p (e i).1 * bitWeight p (e i).2

theorem packWord_weight (n : ℕ) (p : ℝ) (b : BlockWord n) :
    independentWeight p (packWord n b) =
      endpointWeight p b.1 * independentWeight p b.2.1 * independentWeight p b.2.2 := by
  change (∏ j, bitWeight p (packWord n b j)) = _
  rw [← (siteEquiv n).prod_comp (fun j ↦ bitWeight p (packWord n b j))]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [packWord_tail, packWord_triple, Fin.prod_univ_three, tripleBit_zero,
    tripleBit_one, tripleBit_two, endpointWeight, independentWeight]
  have hx : (∏ x, bitWeight p (b.1 x).1 * bitWeight p (b.2.2 x) * bitWeight p (b.1 x).2) =
      (∏ x, bitWeight p (b.1 x).1 * bitWeight p (b.1 x).2) *
        (∏ x, bitWeight p (b.2.2 x)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ mul_right_comm _ _ _
  rw [hx, mul_right_comm]

/-- Occupancy of a free center depends on the two endpoints, not the middle bit. -/
def freeBit {ι : Type*} (e : ι → Bool × Bool) (i : ι) : Bool :=
  !(e i).1 && !(e i).2

theorem eligible_packed_iff (n : ℕ) (b : BlockWord n) (i : Fin (blocks n)) :
    eligible (extendWord n (packWord n b)) i.val ↔ freeBit b.1 i = true := by
  unfold eligible freeBit
  have h0 := extendWord_triple n b i 0
  have h2 := extendWord_triple n b i 2
  change extendWord n (packWord n b) (0 + 3 * i.val) = (b.1 i).1 at h0
  change extendWord n (packWord n b) (2 + 3 * i.val) = (b.1 i).2 at h2
  rw [Nat.zero_add] at h0
  rw [Nat.add_comm] at h2
  rw [h0, h2]
  cases (b.1 i).1 <;> cases (b.1 i).2 <;> decide

end C153.FastSmoothing
