/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200InnerWidths

/-! # Metered integer center search, including every incumbent and challenger -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L j : ℕ} {A : Type*}

/-- Gather both directed rival cells from every old center, accumulating the
score and number of stored integer accesses in the same traversal. -/
def markedBump (n : G L → ℕ) (c : Fin j → G L) (x : G L) : ℕ × ℕ :=
  ∑ i : Fin j, (n (x - c i) + n (c i - x), 2)

/-- Costs are charged even for repeated addresses and zero displacements. -/
theorem markedBump_spec (n : G L → ℕ) (c : Fin j → G L) (x : G L) :
    markedBump n c x = (bumpNum n c x, 2 * j) := by
  apply Prod.ext <;> simp [markedBump, bumpNum, Prod.fst_sum, Prod.snd_sum, mul_comm]

/-- Cached incumbent, one call to the marked integer score per challenger,
an integer cost counter and first-choice preference at equal scores. -/
def markedMin (f : A → ℕ × ℕ) : A → ℕ → ℕ → List A → A × ℕ
  | a, _, cost, [] => (a, cost)
  | a, score, cost, b :: xs =>
    let v := f b
    if score ≤ v.1 then markedMin f a score (cost + v.2) xs
    else markedMin f b v.1 (cost + v.2) xs

/-- Marking the integer scores changes neither the chosen center nor any tie. -/
theorem markedMin_spec (f : A → ℕ × ℕ) (g : A → ℕ) (B : ℕ) (h : ∀ a, f a = (g a, B))
    (xs : List A) (a : A) (v cost : ℕ) :
    markedMin f a v cost xs = (natMin g a v xs, cost + xs.length * B) := by
  induction xs generalizing a v cost with
  | nil => simp [natMin, markedMin]
  | cons x xs ih =>
    simp only [natMin, markedMin, h, List.length_cons]
    split <;> simp [ih, Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Eager integer pre-book with no recomputation of previously stored centers. -/
def markedBook (L : ℕ) (n : G L → ℕ) : (j : ℕ) → Vector (G L) j × ℕ
  | 0 => (Vector.ofFn Fin.elim0, 0)
  | j + 1 =>
    let old := markedBook L n j
    let f := markedBump n (fun i : Fin j => old.1[i])
    let first := f 0
    let best := markedMin f 0 first.1 first.2 (residues L)
    (old.1.push best.1, old.2 + best.2)

/-- Reproduces the certified pre-book and the exact stored rival-cell lookup count. -/
theorem markedBook_spec (n : G L → ℕ) (j : ℕ) :
    markedBook L n j = (intBook L n j, bookOps (2 ^ L) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold markedBook intBook; rw [ih]
    simp only
    let c := fun i : Fin j => (intBook L n j)[i]
    change (_, _ + _) = (_, _)
    rw [markedBump_spec _ _ 0, markedMin_spec _ _ _ (markedBump_spec n c)]
    simp [c, bookOps, residues, Nat.add_mul, Nat.add_comm]

end C200.Coding.InnerScan
