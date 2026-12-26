/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.RootComplementSigns

/-! # Ordered root pairs and permutation signs -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {E R : Type*}
/-- A pair of distinct roots has cardinality two. -/
theorem rootPair_card {V : Type*} [DecidableEq V]
    (g i : V) (hi : i ≠ g) : ({g, i} : Finset V).card = 2 := by
  simp [Ne.symm hi]

/-- The first ordered root of a distinct pair is its minimum. -/
theorem rootPair_orderEmb_zero {V : Type*} [LinearOrder V]
    (g i : V) (hi : i ≠ g) :
    ({g, i} : Finset V).orderEmbOfFin (rootPair_card g i hi) 0 = min g i := by
  let r := ({g, i} : Finset V).orderEmbOfFin (rootPair_card g i hi)
  have h0 : r 0 = g ∨ r 0 = i := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (Finset.orderEmbOfFin_mem ({g, i} : Finset V) (rootPair_card g i hi) (0 : Fin 2))
  have h1 : r 1 = g ∨ r 1 = i := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (Finset.orderEmbOfFin_mem ({g, i} : Finset V) (rootPair_card g i hi) (1 : Fin 2))
  have hlt : r 0 < r 1 := r.strictMono (by decide)
  change r 0 = min g i
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rw [h0, h1] at hlt
  · exact (lt_irrefl _ hlt).elim
  · rw [h0, min_eq_left hlt.le]
  · rw [h0, min_eq_right hlt.le]
  · exact (lt_irrefl _ hlt).elim

/-- The second ordered root of a distinct pair is its maximum. -/
theorem rootPair_orderEmb_one {V : Type*} [LinearOrder V]
    (g i : V) (hi : i ≠ g) :
    ({g, i} : Finset V).orderEmbOfFin (rootPair_card g i hi) 1 = max g i := by
  let r := ({g, i} : Finset V).orderEmbOfFin (rootPair_card g i hi)
  have h0 : r 0 = g ∨ r 0 = i := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (Finset.orderEmbOfFin_mem ({g, i} : Finset V) (rootPair_card g i hi) (0 : Fin 2))
  have h1 : r 1 = g ∨ r 1 = i := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (Finset.orderEmbOfFin_mem ({g, i} : Finset V) (rootPair_card g i hi) (1 : Fin 2))
  have hlt : r 0 < r 1 := r.strictMono (by decide)
  change r 1 = max g i
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rw [h0, h1] at hlt
  · exact (lt_irrefl _ hlt).elim
  · rw [h1, max_eq_right hlt.le]
  · rw [h1, max_eq_left hlt.le]
  · exact (lt_irrefl _ hlt).elim

/-- A permutation of two elements fixing zero is the identity. -/
theorem finTwoPerm_eq_one_of_zero (p : Equiv.Perm (Fin 2))
    (h : p 0 = 0) : p = 1 := by
  have hn : p 1 ≠ 0 := by
    intro he
    have hh : p 1 = p 0 := he.trans h.symm
    exact (by decide : (1 : Fin 2) ≠ 0) (p.injective hh)
  have h1 : p 1 = 1 := by omega
  apply Equiv.ext
  intro i
  fin_cases i
  · exact h
  · exact h1

/-- A permutation of two elements sending zero to one is the transposition. -/
theorem finTwoPerm_eq_swap_of_zero (p : Equiv.Perm (Fin 2))
    (h : p 0 = 1) : p = Equiv.swap 0 1 := by
  have hn : p 1 ≠ 1 := by
    intro he
    have hh : p 1 = p 0 := he.trans h.symm
    exact (by decide : (1 : Fin 2) ≠ 0) (p.injective hh)
  have h1 : p 1 = 0 := by omega
  apply Equiv.ext
  intro i
  fin_cases i
  · simpa using h
  · simpa using h1

/-- The sign of a permutation of two elements is determined by the image of zero. -/
theorem finTwoPerm_sign (p : Equiv.Perm (Fin 2)) :
    (Equiv.Perm.sign p : ℤ) = if p 0 = 0 then 1 else -1 := by
  by_cases h : p 0 = 0
  · rw [ite_eq_left h, finTwoPerm_eq_one_of_zero p h]
    simp
  · have h1 : p 0 = 1 := by omega
    rw [ite_eq_right h, finTwoPerm_eq_swap_of_zero p h1,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp

/-- The rank of the common root in an ordered pair. -/
theorem rootPair_orderEmb_common {V : Type*} [LinearOrder V]
    (g i : V) (hi : i ≠ g) :
    ({g, i} : Finset V).orderEmbOfFin (rootPair_card g i hi)
      (if g < i then 0 else 1) = g := by
  by_cases h : g < i
  · rw [ite_eq_left h, rootPair_orderEmb_zero g i hi, min_eq_left h.le]
  · rw [ite_eq_right h, rootPair_orderEmb_one g i hi, max_eq_left (le_of_not_gt h)]

/-- A permutation of two elements has positive sign exactly when it fixes a given element. -/
theorem finTwoPerm_sign_of_apply (p : Equiv.Perm (Fin 2))
    (a b : Fin 2) (h : p a = b) :
    (Equiv.Perm.sign p : ℤ) = if a = b then 1 else -1 := by
  fin_cases a <;> fin_cases b
  · change p 0 = 0 at h
    change (Equiv.Perm.sign p : ℤ) = if (0 : Fin 2) = 0 then 1 else -1
    rw [finTwoPerm_sign, ite_eq_left h, ite_eq_left rfl]
  · change p 0 = 1 at h
    change (Equiv.Perm.sign p : ℤ) = if (0 : Fin 2) = 1 then 1 else -1
    have hn : p 0 ≠ 0 := by omega
    rw [finTwoPerm_sign, ite_eq_right hn, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  · change p 1 = 0 at h
    change (Equiv.Perm.sign p : ℤ) = if (1 : Fin 2) = 0 then 1 else -1
    have hn : p 0 ≠ 0 := by
      intro he
      exact (by decide : (0 : Fin 2) ≠ 1) (p.injective (he.trans h.symm))
    rw [finTwoPerm_sign, ite_eq_right hn, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  · change p 1 = 1 at h
    change (Equiv.Perm.sign p : ℤ) = if (1 : Fin 2) = 1 then 1 else -1
    have hn : p 0 ≠ 1 := by
      intro he
      exact (by decide : (0 : Fin 2) ≠ 1) (p.injective (he.trans h.symm))
    have hz : p 0 = 0 := by omega
    rw [finTwoPerm_sign, ite_eq_left hz, ite_eq_left rfl]

/-- The deleted-position sign for two root pairs with a common root. -/
theorem deletedPositionSign_pair {n : ℕ}
    (g i j : Fin n) (hi : i ≠ g) (hj : j ≠ g) :
    deletedPositionSign {g, i} {g, j} = (-1 : ℤ) ^ (i.val + j.val) := by
  unfold deletedPositionSign
  rw [Finset.sum_insert (by simpa using Ne.symm hi),
    Finset.sum_insert (by simpa using Ne.symm hj)]
  simp only [Finset.sum_singleton]
  have he : g.val + i.val + (g.val + j.val) =
      (g.val + g.val) + (i.val + j.val) := by omega
  rw [he, pow_add, ← two_mul g.val, pow_mul]
  norm_num

/-- The parity correction caused by removing one common index. -/
theorem rootPair_sign_compensation (a b : ℕ) (u v : Bool) :
    (-1 : ℤ) ^ ((a + (if u then 1 else 0)) + (b + (if v then 1 else 0))) *
      (if u = v then 1 else -1) = (-1 : ℤ) ^ (a + b) := by
  cases u <;> cases v <;> simp <;> ring

/-- The numerical index shift caused by deleting a vertex. -/
theorem succAbove_val_eq_add_indicator {n : ℕ}
    (g : Fin (n + 1)) (a : Fin n) :
    (g.succAbove a).val = a.val + (if g < g.succAbove a then 1 else 0) := by
  by_cases h : g ≤ a.castSucc
  · have hh := (Fin.lt_succAbove_iff_le_castSucc g a).mpr h
    rw [ite_eq_left hh, Fin.succAbove_of_le_castSucc g a h]
    rfl
  · have hh : ¬ g < g.succAbove a := fun he => h ((Fin.lt_succAbove_iff_le_castSucc g a).mp he)
    rw [ite_eq_right hh, Fin.succAbove_of_castSucc_lt g a (lt_of_not_ge h)]
    simp

end Theorie.Reseaux
