/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TrianglePairFibers

/-! # Triangle Parity Grid -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Build all successor rows from a bottom row using the native three-term recurrence. -/
def decodeTriangleRow (bottom : ℕ → Bit) : ℕ → ℕ → Bit
  | 0, i => bottom i
  | j + 1, i =>
    decodeTriangleRow bottom j i + decodeTriangleRow bottom j (i + 1) +
      decodeTriangleRow bottom j (i + 2)

theorem decode_two_rows (bottom : ℕ → Bit) (j i : ℕ) :
    decodeTriangleRow bottom (j + 2) i =
      decodeTriangleRow bottom j i + decodeTriangleRow bottom j (i + 2) +
        decodeTriangleRow bottom j (i + 4) :=
  by
  simp only [decodeTriangleRow, Nat.add_assoc]
  ring_nf
  simp [show (2 : Bit) = 0 by decide, show (3 : Bit) = 1 by decide]

theorem decode_prefix (w v : ℕ → Bit) (N j i : ℕ) (h : i + 2 * j ≤ N)
    (he : ∀ k ≤ N, w k = v k) : decodeTriangleRow w j i = decodeTriangleRow v j i := by
  induction j generalizing i with
  | zero => exact he i (by omega)
  | succ j ih =>
    simp only [decodeTriangleRow]
    rw [ih i (by omega), ih (i + 1) (by omega), ih (i + 2) (by omega)]

/-- Horizontal low bit of a parity child. -/
def parityI (c : Fin 4) :=
  c.val % 2

/-- Vertical low bit of a parity child. -/
def parityJ (c : Fin 4) :=
  c.val / 2

theorem parityI_le (c : Fin 4) : parityI c ≤ 1 := by unfold parityI; omega
theorem parityJ_le (c : Fin 4) : parityJ c ≤ 1 := by unfold parityJ; have := c.isLt; omega

theorem parity_bits_inj (c d : Fin 4) (hi : parityI c = parityI d)
    (hj : parityJ c = parityJ d) : c = d :=
  by
  apply Fin.ext
  unfold parityI at hi
  unfold parityJ at hj
  omega

/-- Interleave a parent’s finite even and odd bottom coefficients. -/
def parentBottom {M : ℕ} (P : Parent M) (i : ℕ) : Bit :=
  if i % 2 = 0 then finitelySupported P.1 (i / 2) else finitelySupported P.2 (i / 2)

theorem parentBottom_even {M : ℕ} (P : Parent M) (i : ℕ) :
    parentBottom P (2 * i) = finitelySupported P.1 i :=
  by
  unfold parentBottom
  rw [show 2 * i % 2 = 0 by omega, ite_eq_left rfl, show 2 * i / 2 = i by omega]

theorem parentBottom_odd {M : ℕ} (P : Parent M) (i : ℕ) :
    parentBottom P (2 * i + 1) = finitelySupported P.2 i :=
  by
  unfold parentBottom
  rw [show (2 * i + 1) % 2 = 1 by omega, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
    show (2 * i + 1) / 2 = i by omega]

theorem childBit_as_parent {M : ℕ} (P : Parent M) (c : Fin 4) (i : ℕ) :
    childBit (finitelySupported P.1) (finitelySupported P.2) c i =
      decodeTriangleRow (parentBottom P) (parityJ c) (2 * i + parityI c) :=
  by
  fin_cases c <;> norm_num [childBit, parityI, parityJ, decodeTriangleRow]
  · rw [parentBottom_even]
  · rw [parentBottom_odd]
  · rw [parentBottom_even, parentBottom_odd, show 2 * i + 2 = 2 * (i + 1) by omega,
      parentBottom_even]
    ring
  · rw [parentBottom_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
      show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega, parentBottom_even, parentBottom_odd]
    ring

/-- Decoding the child row uses the same labels as taking the corresponding parity subgrid
of the native parent triangle. -/
theorem parity_decode_untruncated {M : ℕ} (P : Parent M) (c : Fin 4) (j i : ℕ) :
    decodeTriangleRow (fun k => childBit (finitelySupported P.1) (finitelySupported P.2) c k)
        j i =
      decodeTriangleRow (parentBottom P) (2 * j + parityJ c) (2 * i + parityI c) :=
  by
  induction j generalizing i with
  | zero => simpa [decodeTriangleRow] using childBit_as_parent P c i
  | succ j ih =>
    simp only [decodeTriangleRow]
    rw [ih i, ih (i + 1), ih (i + 2)]
    rw [show 2 * (j + 1) + parityJ c = 2 * j + parityJ c + 2 by omega, decode_two_rows]
    rw [show 2 * (i + 1) + parityI c = 2 * i + parityI c + 2 by omega,
      show 2 * (i + 2) + parityI c = 2 * i + parityI c + 4 by omega]

theorem parity_decode {M : ℕ} (P : Parent M) (c : Fin 4) (j i : ℕ) (h : i + 2 * j ≤ M) :
    decodeTriangleRow (finitelySupported (childRead P c)) j i =
      decodeTriangleRow (parentBottom P) (2 * j + parityJ c) (2 * i + parityI c) :=
  by
  rw [← parity_decode_untruncated]
  apply decode_prefix _ _ M _ _ h
  intro k hk
  unfold finitelySupported
  rw [dite_eq_left (by omega : k < M + 1)]
  rfl

/-- Actual set of column positions of the open triangular word. -/
def triangleGrid (N : ℕ) : Finset (ℕ × ℕ) :=
  (range (N + 1) ×ˢ range (N / 2 + 1)).filter fun p => p.1 + 2 * p.2 ≤ N

theorem mem_triangleGrid (N : ℕ) (p : ℕ × ℕ) : p ∈ triangleGrid N ↔ p.1 + 2 * p.2 ≤ N :=
  by
  simp only [triangleGrid, mem_filter, mem_product, mem_range]
  omega

/--
A parity subtriangle sits in its parent by doubling both coordinates and adding its low bits.
-/
def parityInsert (c : Fin 4) (p : ℕ × ℕ) : ℕ × ℕ :=
  (2 * p.1 + parityI c, 2 * p.2 + parityJ c)

theorem parityInsert_mem (M : ℕ) (c : Fin 4) (p : ℕ × ℕ) (h : p ∈ triangleGrid M) :
    parityInsert c p ∈ triangleGrid (2 * M + 3) :=
  by
  rw [mem_triangleGrid] at *
  have h₁ := parityI_le c
  have h₂ := parityJ_le c
  unfold parityInsert
  dsimp
  omega

theorem parityInsert_inj :
    Function.Injective (fun p : Fin 4 × (ℕ × ℕ) => parityInsert p.1 p.2) :=
  by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [parityInsert] at h₁ h₂
  have p₁ := parityI_le p.1
  have q₁ := parityI_le q.1
  have p₂ := parityJ_le p.1
  have q₂ := parityJ_le q.1
  exact
    Prod.ext (parity_bits_inj p.1 q.1 (by omega) (by omega)) (Prod.ext (by omega) (by omega))

theorem triangleWeight_eq_grid (N : ℕ) (w : ℕ → ℕ → Bit) :
    triangleWeight N w = ∑ p ∈ triangleGrid N, (if w p.2 p.1 ≠ 0 then (1 : ℕ) else 0) :=
  by
  unfold triangleGrid
  rw [sum_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [← sum_filter]
  have hset : (range (N + 1)).filter (fun i : ℕ => i + 2 * j ≤ N) = range (rowWidth N j) :=
    by
    ext i
    simp only [mem_filter, mem_range, rowWidth]
    omega
  rw [hset]
  unfold rowWeight
  rw [← sum_filter]
  simp

/-- The four disjoint parity subtriangles account for no more than the original parent weight.
-/
theorem parity_children_weight_le {M : ℕ} (P : Parent M) :
    ∑ c : Fin 4, triangleWeight M (decodeTriangleRow (finitelySupported (childRead P c))) ≤
      triangleWeight (2 * M + 3) (decodeTriangleRow (parentBottom P)) :=
  by
  classical
  simp only [triangleWeight_eq_grid]
  let f (p : Fin 4 × (ℕ × ℕ)) := parityInsert p.1 p.2
  let S := (univ : Finset (Fin 4)) ×ˢ triangleGrid M
  let q (p : ℕ × ℕ) := if decodeTriangleRow (parentBottom P) p.2 p.1 ≠ 0 then (1 : ℕ) else 0
  have hS : S.image f ⊆ triangleGrid (2 * M + 3) :=
    by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    exact parityInsert_mem M u.1 u.2 (mem_product.mp hu).2
  have he :
    (∑ c : Fin 4,
        ∑ p ∈ triangleGrid M,
          if decodeTriangleRow (finitelySupported (childRead P c)) p.2 p.1 ≠ 0 then (1 : ℕ)
          else 0) =
      ∑ p ∈ S.image f, q p :=
    by
    rw [sum_image (fun _ _ _ _ e => parityInsert_inj e), sum_product]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro p hp
    exact
      if_congr (by rw [parity_decode P c p.2 p.1 ((mem_triangleGrid M p).1 hp)]; rfl) rfl rfl
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

end
end U1.OpenFace
