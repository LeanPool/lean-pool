/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NativeInner

/-! # Integer-only greedy choices and retained symbols -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L j m : ℕ}

/-- Score numerator for appending a candidate to an ordered book. -/
def bumpNum (N : G L → ℕ) (c : Fin j → G L) (x : G L) : ℕ :=
  ∑ i, (N (x - c i) + N (c i - x))

/-- All bump numerators have the same denominator as the displacement table. -/
theorem bumpNum_eq (N : G L → ℕ) (c : Fin j → G L) (D : ℕ) (x : G L) :
    (bumpNum N c x : ℚ) / D = bump (fun z => (N z : ℚ) / D) c x := by
  simp [bumpNum, bump, Nat.cast_sum, Finset.sum_div, add_div]

/-- Tail-recursive argmin of integer scores, retaining the first tie and
caching the incumbent value. This uses just one new score per candidate. -/
def natMin {A : Type*} (f : A → ℕ) : A → ℕ → List A → A
  | a, _, [] => a
  | a, score, b :: l =>
    let v := f b
    if score ≤ v then natMin f a score l else natMin f b v l

/-- No change of the tie rule upon removing common rational denominators. -/
theorem natMin_eq {A : Type*} (f : A → ℕ) (D : ℕ) (pos : 0 < D) (x : A) (l : List A) :
    natMin f x (f x) l = scanMin (fun b => (f b : ℚ) / D) x l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l
    ih =>
    simp only [natMin, scanMin,
      div_le_div_iff_of_pos_right (Nat.cast_pos.mpr pos : 0 < (D : ℚ)), Nat.cast_le]
    split <;> apply ih

/-- One new center per linear scan. The previous book is a materialized
vector and every table access is to an integer numerator. -/
def intBook (L : ℕ) (N : G L → ℕ) : (j : ℕ) → Vector (G L) j
  | 0 => Vector.ofFn Fin.elim0
  | j + 1 =>
    let old := intBook L N j
    let f := bumpNum N (fun i : Fin j => old[i])
    old.push (natMin f 0 (f 0) (residues L))

/-- Every computed address agrees with the semantic pre-book, including repeated addresses. -/
theorem intBook_eq (N : G L → ℕ) (D : ℕ) (pos : 0 < D) (j : ℕ) :
    ∀ i : Fin j, (intBook L N j)[i] = scannedBook L (fun z => (N z : ℚ) / D) j i := by
  induction j with
  | zero => intro i; exact Fin.elim0 i
  | succ j ih =>
    let old := intBook L N j
    let c := fun i : Fin j => old[i]
    let W := fun z => (N z : ℚ) / D
    have eq : c = scannedBook L W j := funext ih
    let f := bumpNum N c
    have nxt :
      natMin f 0 (f 0) (residues L) = scanMin (bump W (scannedBook L W j)) 0 (residues L) :=
      by rw [natMin_eq _ D pos]; congr 1; funext x; exact eq ▸ bumpNum_eq N c D x
    intro i; refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [intBook, scannedBook, old, c, f, W] using nxt
    · simpa [intBook, scannedBook, i.isLt] using ih i

/-- Numerator of one expelled-or-retained word's directed rival risk. -/
def wordNum (N : G L → ℕ) (c : Fin j → G L) (i : Fin j) : ℕ :=
  ∑ z : Fin j, if i = z then 0 else N (c z - c i)

/-- No ratio or quotient is needed to compute a row of the expurgation filter. -/
theorem wordNum_eq (N : G L → ℕ) (D : ℕ) (c : Fin j → G L) (i : Fin j) :
    (wordNum N c i : ℚ) / D = wordRisk (fun z => (N z : ℚ) / D) c i :=
  by
  unfold wordNum wordRisk; rw [Nat.cast_sum, Finset.sum_div]; apply sum_congr rfl; intro z _
  split <;> simp

/-- Integer threshold for inclusion in the final code. Multiplication is exact;
the denominator of every rival probability cancels. -/
def intRetained (N : G L → ℕ) (c : Fin (2 * m) → G L) : Finset (Fin (2 * m)) :=
  univ.filter fun i => (2 ^ L) * wordNum N c i ≤ 2 * (2 * m - 1) * (∑ z, N z)

/-- Agreement with the manuscript's original expurgation threshold, including
the outer factor of two and equality at the threshold. -/
theorem intRetained_eq (N : G L → ℕ) (D : ℕ) (pos : 0 < D) (mpos : 0 < m)
    (c : Fin (2 * m) → G L) :
    let W := fun z => (N z : ℚ) / D
    intRetained N c = retained W c ((2 * (m : ℚ) - 1) * (∑ z, W z) / Fintype.card (G L)) :=
  by
  intro W
  ext i
  simp only [intRetained, retained, mem_filter, mem_univ, true_and]
  rw [← wordNum_eq N D, show Fintype.card (G L) = 2 ^ L from ZMod.card (2 ^ L)]
  dsimp only [W]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have de : 0 < (D : ℚ) := Nat.cast_pos.mpr pos
  have ne : 0 < ((2 ^ L : ℕ) : ℚ) := by positivity
  have one : 1 ≤ 2 * m := by omega
  rw [← Nat.cast_le (α := ℚ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub one]
  push_cast
  field_simp

end C200.Coding.InnerScan
