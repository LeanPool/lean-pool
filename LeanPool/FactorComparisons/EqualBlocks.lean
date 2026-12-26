/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.CycleTable

/-!
# Comparing the two tables at a common depth

A leading column followed by zero columns addresses aligned blocks. Each block has a constant
output, leaving one comparison for each entry.
-/

@[expose] public section

namespace FactorBound.Many
variable {n c : ℕ} {I : Type} {p : I → ℕ}

/-- A column giving both table starts and the number of entries. -/
def headCol (hn : 0 < n) (j : Fin c) : Col (base n c) :=
  (fun b => if b then ⟨blockStart n j, start_lt hn j⟩ else ⟨1, by have := large c hn; omega⟩,
   ⟨n, by unfold base; omega⟩)

/-- A suffix of simultaneous zero digits on all three tracks. -/
def zeros (hn : 0 < n) (c : ℕ) (r : ℕ) : List (Col (base n c)) :=
  let z : Fin (base n c) := ⟨0, by have := large c hn; omega⟩
  List.replicate r (fun _ => z, z)

/-- The scaled query for the two tables after a suffix of the given length. -/
def patternAt (n : ℕ) (j : Fin c) (r : ℕ) : Query :=
  ⟨fun b => (if b then blockStart n j else 1) * base n c ^ r, n * base n c ^ r⟩

variable (hn : 0 < n)

lemma aligned (j : Fin c) (r : ℕ) :
    (headCol hn j :: zeros hn c r).foldl extend initial = patternAt n j r := by
  induction r with
  | zero =>
    simp only [zeros, List.replicate_zero, List.foldl_cons, List.foldl_nil, headCol, initial,
      extend, patternAt, pow_zero, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
    congr 1
    funext b
    cases b <;> rfl
  | succ r ih =>
    simp only [zeros, List.foldl_cons] at ih ⊢
    rw [List.replicate_succ', List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, extend, patternAt, Nat.add_zero,
      Nat.mul_assoc, pow_succ]

variable (L : Fin n → Cyclic p) (R : Fin c → Fin n → Cyclic p)

lemma same (j : Fin c) (r : ℕ) (i : Fin n) (u : ℕ) (hu : u < base n c ^ r) :
    (seq hn L R ((patternAt n j r).pos false + (i.val * base n c ^ r + u)) =
     seq hn L R ((patternAt n j r).pos true + (i.val * base n c ^ r + u))) ↔
      red (L i) r = red (R j i) r := by
  have h := block hn L R ⟨1 + i.val, first_lt c i⟩
    (by rw [source_first]; exact Option.some_ne_none _) r u hu
  have e := block hn L R ⟨blockStart n j + i.val, last_lt j i⟩
    (by rw [source_last]; exact Option.some_ne_none _) r u hu
  rw [source_first] at h
  rw [source_last] at e
  change (seq hn L R (1 * base n c ^ r + (i.val * base n c ^ r + u)) =
    seq hn L R (blockStart n j * base n c ^ r + (i.val * base n c ^ r + u))) ↔ _
  rw [← Nat.add_assoc, ← Nat.add_mul, ← Nat.add_assoc, ← Nat.add_mul]
  rw [h, e]
  rfl

theorem compare (j : Fin c) (r : ℕ) :
    equalAt (seq hn L R) ((headCol hn j :: zeros hn c r).foldl extend initial) ↔
    ∀ i : Fin n, red (L i) r = red (R j i) r := by
  have pos : 0 < base n c ^ r := Nat.pow_pos (by have := large c hn; omega)
  rw [aligned]
  constructor
  · intro h i
    exact (same hn L R j r i 0 pos).mp
      (h _ (by simpa only [patternAt, Nat.add_zero] using Nat.mul_lt_mul_of_pos_right i.isLt pos))
  · intro h x hx
    let i : Fin n := ⟨x / base n c ^ r, (Nat.div_lt_iff_lt_mul pos).mpr hx⟩
    have e := (same hn L R j r i _ (Nat.mod_lt x pos)).mpr (h i)
    dsimp only [i] at e
    rw [Nat.div_add_mod'] at e
    exact e

end FactorBound.Many
