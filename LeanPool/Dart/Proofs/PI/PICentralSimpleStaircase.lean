/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PIMultilinearization
public import Mathlib.Data.Matrix.Basis

/-! # `Mₙ(K)` satisfies no multilinear identity of degree `< 2n`

The classical *staircase* argument (the easy half of the Amitsur–Levitzki theorem): substitute
for `x₀, x₁, x₂, x₃, …` the matrix units `E₀₀, E₀₁, E₁₁, E₁₂, …` (variable `i` ↦ `E_{⌊i/2⌋,
    ⌊(i+1)/2⌋}`). The product of these
units in the order `x₀x₁⋯x_{d-1}` is `E_{0,⌊d/2⌋} ≠ 0`, while in any other order it is `0`.
Hence a multilinear polynomial whose coefficient at `x₀x₁⋯x_{d-1}` is `1` does not vanish on
`Mₙ(K)` when `d < 2n` (`evalPI_stair_ne_zero`), i.e. a multilinear identity of `Mₙ(K)` has
degree `≥ 2n` (`two_mul_le_of_matrix`). This is the sharp half of Kaplansky's bound.

The combinatorics is isolated in `stairWalk`: reading a list of indices left to right, the product
of the corresponding matrix units, multiplied on the left by `E_{a,s}`, is `E_{a,t}` if the
"walk" from state `s` survives with final state `t`, and `0` if it dies.
-/

@[expose] public section

namespace DartLean

namespace P51

open MonoidAlgebra



namespace Staircase

/-- The staircase walk: in state `s`, index `i` is accepted iff `⌊i/2⌋ = s`, moving to
state `⌊(i+1)/2⌋`. -/
def stairWalk : ℕ → List ℕ → Option ℕ
  | s, [] => some s
  | s, i :: l => if i / 2 = s then stairWalk ((i + 1) / 2) l else none

theorem stairWalk_cons (s i : ℕ) (l : List ℕ) :
    stairWalk s (i :: l) = if i / 2 = s then stairWalk ((i + 1) / 2) l else none := rfl

/-- States never decrease along a surviving walk. -/
theorem le_of_stairWalk_isSome : ∀ (l : List ℕ) (s : ℕ), (stairWalk s l).isSome →
    ∀ j ∈ l, s ≤ j / 2
  | [], _, _, j, hj => absurd hj List.not_mem_nil
  | i :: l, s, h, j, hj => by
    rw [stairWalk_cons] at h
    split_ifs at h with hi
    · rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · have := le_of_stairWalk_isSome l _ h j hj
        omega
    · simp at h

theorem stairWalk_range' : ∀ (k m : ℕ), stairWalk (m / 2) (List.range' m k) = some ((m + k) / 2)
  | 0, m => by simp [stairWalk]
  | k + 1, m => by
    rw [List.range'_succ, stairWalk_cons, ite_eq_left rfl, stairWalk_range' k (m + 1)]
    congr 2
    omega

/-- **The only surviving order is the standard one.** -/
theorem eq_range'_of_stairWalk_isSome (d : ℕ) : ∀ (l : List ℕ) (m : ℕ), l.Nodup →
    (∀ i ∈ l, m ≤ i ∧ i < d) → (∀ i, m ≤ i → i < d → i ∈ l) → (stairWalk (m / 2) l).isSome →
    l = List.range' m (d - m)
  | [], m, _, _, hall, _ => by
    have : d - m = 0 := by
      by_contra h
      exact List.not_mem_nil (hall m le_rfl (by omega))
    rw [this, List.range'_zero]
  | i :: l, m, hnd, hrange, hall, hw => by
    rw [stairWalk_cons] at hw
    split_ifs at hw with hi
    · have hmi := (hrange i List.mem_cons_self).1
      have hid := (hrange i List.mem_cons_self).2
      have him : i = m := by
        by_contra hne
        have hi1 : i = m + 1 := by omega
        have hm : m ∈ l := by
          rcases List.mem_cons.mp (hall m le_rfl (by omega)) with h | h
          · omega
          · exact h
        have := le_of_stairWalk_isSome l _ hw m hm
        omega
      subst him
      have hnd' := List.nodup_cons.mp hnd
      have ih := eq_range'_of_stairWalk_isSome d l (i + 1) hnd'.2
        (fun j hj => by
          have := hrange j (List.mem_cons_of_mem _ hj)
          refine ⟨?_, this.2⟩
          rcases Nat.lt_or_eq_of_le this.1 with h | h
          · exact h
          · exact absurd (h ▸ hj) hnd'.1)
        (fun j hj1 hj2 => by
          rcases List.mem_cons.mp (hall j (by omega) hj2) with h | h
          · omega
          · exact h) hw
      rw [ih, show d - i = (d - (i + 1)) + 1 by omega, List.range'_succ]
    · simp at hw

end Staircase

open Staircase

variable {K : Type*} [Ring K] {n : ℕ}

/-- The matrix unit `E_{a,b}` of `Mₙ(K)`, indexed by naturals (`0` out of range). -/
noncomputable def stairUnit (n : ℕ) (a b : ℕ) : Matrix (Fin n) (Fin n) K :=
  if h : a < n ∧ b < n then Matrix.single ⟨a, h.1⟩ ⟨b, h.2⟩ 1 else 0

theorem stairUnit_mul_stairUnit {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (stairUnit n a b : Matrix (Fin n) (Fin n) K) * stairUnit n b c = stairUnit n a c := by
  simp [stairUnit, ha, hb, hc]

theorem stairUnit_mul_stairUnit_of_ne {a b b' c : ℕ} (ha : a < n) (hb : b < n)
    (hbb : b' ≠ b) :
    (stairUnit n a b : Matrix (Fin n) (Fin n) K) * stairUnit n b' c = 0 := by
  unfold stairUnit
  by_cases h : b' < n ∧ c < n
  · rw [dite_eq_left ⟨ha, hb⟩, dite_eq_left h, Matrix.single_mul_single_of_ne]
    exact fun e => hbb (congrArg Fin.val e).symm
  · rw [dite_eq_right h, mul_zero]

/-- The walk computes products of staircase units. -/
theorem stairUnit_mul_prod : ∀ (l : List ℕ) (a s : ℕ), a < n → s < n →
    (∀ i ∈ l, (i + 1) / 2 < n) →
    (stairUnit n a s : Matrix (Fin n) (Fin n) K) *
      (l.map fun i => stairUnit n (i / 2) ((i + 1) / 2)).prod =
      (stairWalk s l).elim 0 (stairUnit n a)
  | [], a, s, _, _, _ => by simp [stairWalk]
  | i :: l, a, s, ha, hs, hl => by
    have hi := hl i List.mem_cons_self
    have hl' : ∀ j ∈ l, (j + 1) / 2 < n := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, List.prod_cons, ← mul_assoc, stairWalk_cons]
    split_ifs with hrow
    · rw [← hrow, stairUnit_mul_stairUnit ha (by omega) hi]
      exact stairUnit_mul_prod l a _ ha hi hl'
    · rw [stairUnit_mul_stairUnit_of_ne ha hs hrow, zero_mul]
      rfl

theorem stairUnit_ne_zero [Nontrivial K] {a b : ℕ} (ha : a < n) (hb : b < n) :
    (stairUnit n a b : Matrix (Fin n) (Fin n) K) ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩
  simp [stairUnit, ha, hb] at this

/-- **Staircase non-vanishing.** A multilinear polynomial of degree `d < 2n` with coefficient `1`
at `x₀x₁⋯x_{d-1}` does not vanish at the staircase substitution in `Mₙ(K)`. -/
theorem evalPI_stair_ne_zero [Nontrivial K] {d : ℕ} (hdn : d < 2 * n) {f : FreeIntAlgebra d}
    (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1) :
    evalPI (fun k : Fin d => (stairUnit n (k / 2) ((k + 1) / 2) : Matrix (Fin n) (Fin n) K)) f
      ≠ 0 := by
  classical
  have hn : 0 < n := by omega
  set r : Fin d → Matrix (Fin n) (Fin n) K := fun k => stairUnit n (k / 2) ((k + 1) / 2)
  -- each word evaluates (after left multiplication by `E₀₀`) through the walk
  have hword : ∀ w : FreeMonoid (Fin d),
      stairUnit n 0 0 * FreeMonoid.lift r w =
        (stairWalk 0 ((FreeMonoid.toList w).map Fin.val)).elim 0 (stairUnit n 0) := by
    intro w
    rw [FreeMonoid.lift_apply]
    have : (FreeMonoid.toList w).map r =
        ((FreeMonoid.toList w).map Fin.val).map fun i => stairUnit n (i / 2) ((i + 1) / 2) := by
      rw [List.map_map]; rfl
    rw [this]
    exact stairUnit_mul_prod _ 0 0 hn hn fun i hi => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
      have := k.isLt
      omega
  -- the walk survives only on the standard word
  have hstd : ∀ w ∈ f.coeff.support,
      (stairWalk 0 ((FreeMonoid.toList w).map Fin.val)).isSome → w = stdWord d := by
    intro w hw hs
    obtain ⟨hnd, hall⟩ := hf w hw
    have := eq_range'_of_stairWalk_isSome d ((FreeMonoid.toList w).map Fin.val) 0
      (hnd.map Fin.val_injective)
      (fun i hi => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
        exact ⟨Nat.zero_le _, k.isLt⟩)
      (fun i _ hid => List.mem_map.mpr ⟨⟨i, hid⟩, hall _, rfl⟩) hs
    apply FreeMonoid.ext
    rw [toList_stdWord]
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [this, Nat.sub_zero, List.map_coe_finRange_eq_range, List.range_eq_range']
  have hsupp : stdWord d ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff, h1]; exact one_ne_zero
  have hwalk : stairWalk 0 ((FreeMonoid.toList (stdWord d)).map Fin.val) = some (d / 2) := by
    rw [toList_stdWord, List.map_coe_finRange_eq_range, List.range_eq_range']
    simpa using stairWalk_range' d 0
  intro h0
  have key : stairUnit n 0 0 * evalPI r f = stairUnit n 0 (d / 2) := by
    rw [evalPI_apply, Finsupp.mul_sum, Finsupp.sum, Finset.sum_eq_single (stdWord d)]
    · rw [mul_smul_comm, hword, hwalk, h1, one_smul]; rfl
    · intro w hw hne
      rw [mul_smul_comm, hword]
      cases hs : stairWalk 0 ((FreeMonoid.toList w).map Fin.val) with
      | none => simp
      | some t => exact absurd (hstd w hw (by simp [hs])) hne
    · exact fun h => absurd hsupp h
  rw [h0, mul_zero] at key
  exact stairUnit_ne_zero hn (by omega) key.symm

/-- **A multilinear identity of `Mₙ(K)` has degree at least `2n`.** -/
theorem two_mul_le_of_matrix [Nontrivial K] {d : ℕ} {f : FreeIntAlgebra d}
    (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1)
    (hid : ∀ r : Fin d → Matrix (Fin n) (Fin n) K, evalPI r f = 0) : 2 * n ≤ d := by
  by_contra h
  exact evalPI_stair_ne_zero (K := K) (by omega) hf h1 (hid _)

end P51

end DartLean
