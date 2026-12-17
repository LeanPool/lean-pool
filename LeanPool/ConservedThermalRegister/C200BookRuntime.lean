/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200IntegerRuntime

/-! # The actual greedy expurgation pre-book: cached array and measured comparisons -/

@[expose] public section

namespace C200.Coding
open U3 Finset

/-- Count W table lookups at the same point as each actual directed-pair evaluation. -/
def bumpMeasured {G : Type*} [AddCommGroup G] {j : ℕ} (W : G → ℚ) (c : Fin j → G) (g : G) :
    ℚ × ℕ :=
  ∑ i : Fin j, ((W (g - c i) + W (c i - g)), 2)

/-- Each score is the original two-direction bump and uses two W entries per
previous center, even in the zero-displacement case. -/
theorem bump_measured_eq {G : Type*} [AddCommGroup G] {j : ℕ} (W : G → ℚ) (c : Fin j → G)
    (g : G) : bumpMeasured W c g = (bump W c g, 2 * j) :=
  by
  apply Prod.ext
  · simp [bumpMeasured, bump, Prod.fst_sum]
  · simp [bumpMeasured, Prod.snd_sum, Nat.mul_comm]

/-- Incumbent score is cached; each challenger is evaluated just once. -/
def measuredScan {A : Type*} (f : A → ℚ × ℕ) : A → ℚ → ℕ → List A → A × ℕ
  | best, _, cost, [] => (best, cost)
  | best, score, cost, x :: xs =>
    let v := f x
    if score ≤ v.1 then measuredScan f best score (cost + v.2) xs
    else measuredScan f x v.1 (cost + v.2) xs

/-- Same tie policy and center as the strict-scanned original, with an exact
lookup counter when every score costs B table accesses. -/
theorem measured_scan_exact {A : Type*} (f : A → ℚ × ℕ) (w : A → ℚ) (B : ℕ)
    (eq : ∀ x, f x = (w x, B)) (l : List A) (i : A) (cost : ℕ) :
    measuredScan f i (w i) cost l = (scanMin w i l, cost + l.length * B) := by
  induction l generalizing i cost with
  | nil => simp [measuredScan, scanMin]
  | cons x xs ih =>
    simp only [measuredScan, scanMin, eq, List.length_cons]
    split <;> simp [ih, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Accumulated exact lookup count for repeated cached center scans. -/
def bookOps (states : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => bookOps states j + (states + 1) * (2 * j)

/-- Polynomial closed form for the measured lookup count, with no subtraction
or asymptotic convention needed even for an empty or singleton book. -/
theorem book_ops_exact (N : ℕ) : ∀ j, bookOps N (j + 1) = (N + 1) * j * (j + 1) := by
  intro j
  induction j with
  | zero => simp [bookOps]
  | succ j ih => rw [bookOps, ih]; ring

/-- The working pre-book is a materialized vector; the old vector is referenced
by each challenger score, not regenerated. Only one new entry is appended. -/
def measuredBook (L : ℕ) (W : G L → ℚ) : (j : ℕ) → Vector (G L) j × ℕ
  | 0 => (Vector.ofFn Fin.elim0, 0)
  | j + 1 =>
    let old := measuredBook L W j
    let f := bumpMeasured W (fun i : Fin j => old.1[i])
    let start := f 0
    let step := measuredScan f 0 start.1 start.2 (residues L)
    (old.1.push step.1, old.2 + step.2)

/-- Actual computed dense pre-book is entrywise v13's scannedBook, with an
exact lookup count. Expurgating these entries therefore uses the very same
word-risk theorem, not an existence-only replacement construction. -/
theorem measured_book_exact (L : ℕ) (W : G L → ℚ) (j : ℕ) :
    (∀ i : Fin j, (measuredBook L W j).1[i] = scannedBook L W j i) ∧
      (measuredBook L W j).2 = bookOps (2 ^ L) j :=
  by
  induction j with
  | zero => exact ⟨fun i => Fin.elim0 i, rfl⟩
  | succ j ih =>
    let old := (measuredBook L W j).1
    let f := bumpMeasured W (fun i : Fin j => old[i])
    have c : (fun i : Fin j => old[i]) = scannedBook L W j := funext ih.1
    have h (x : G L) : f x = (bump W (scannedBook L W j) x, 2 * j) := by
      dsimp only [f]
      rw [bump_measured_eq, c]
    have run :=
      measured_scan_exact f (bump W (scannedBook L W j)) (2 * j) h (residues L) 0 (2 * j)
    let next := scanMin (bump W (scannedBook L W j)) 0 (residues L)
    have eq : measuredBook L W (j + 1) = (old.push next, bookOps (2 ^ L) (j + 1)) :=
      by
      change
        (old.push (measuredScan f 0 (f 0).1 (f 0).2 _).1,
            _ + (measuredScan f 0 (f 0).1 (f 0).2 _).2) =
          _
      rw [h 0, run, ih.2]
      simp [next, residues, bookOps, Nat.add_mul, Nat.add_comm, Nat.add_assoc]
    rw [eq]
    refine ⟨?_, rfl⟩
    intro i; refine Fin.lastCases ?_ (fun x => ?_) i
    · simp [scannedBook, next]
    · simpa [scannedBook, x.isLt] using ih.1 x

end C200.Coding
