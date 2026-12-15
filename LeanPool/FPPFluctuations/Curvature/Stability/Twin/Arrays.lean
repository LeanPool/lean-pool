/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Lemmas
import Mathlib.Order.WellFounded

/-! Balanced cuts and counting integer height arrays (pl:2957–2960). -/

public section

namespace FPPCurvature

open Finset
open scoped BigOperators

/-- Cut offsets with the longer slabs first. -/
@[expose] def twinCutOffset (n m j : ℕ) : ℕ :=
  j * (n / m) + min j (n % m)

theorem twinCutOffset_zero (n m : ℕ) : twinCutOffset n m 0 = 0 := by
  simp [twinCutOffset]

theorem twinCutOffset_end (n : ℕ) {m : ℕ} (hm : 0 < m) : twinCutOffset n m m = n := by
  rw [twinCutOffset, min_eq_right (Nat.mod_lt n hm).le, Nat.div_add_mod]

theorem twinCutOffset_step (n m j : ℕ) :
    twinCutOffset n m (j + 1) = twinCutOffset n m j + n / m + if j < n % m then 1 else 0 := by
  unfold twinCutOffset
  rw [Nat.add_mul]
  split <;> omega

/-- Integer arrays with a specified finite set of possible initial heights and bounded variation. -/
@[expose] def TwinHeightArray (m K : ℕ) (starts : Finset ℤ) :=
  {u : Fin (m + 1) → ℤ // u 0 ∈ starts ∧
    ∑ i : Fin m, (u i.succ - u i.castSucc).natAbs ≤ K}

private def twinPrefix (m : ℕ) (u : Fin m → ℕ) (j : ℕ) : ℕ :=
  j + ∑ i : Fin m with i.val < j, u i

private theorem twinPrefix_step {m : ℕ} (u : Fin m → ℕ) (i : Fin m) :
    twinPrefix m u (i.val + 1) = twinPrefix m u i + (u i + 1) := by
  unfold twinPrefix
  have heq : (univ.filter fun k : Fin m => k.val < i.val + 1) =
      insert i (univ.filter fun k : Fin m => k.val < i.val) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hk
      by_cases h : k = i
      · exact Or.inl h
      · right
        have hne : k.val ≠ i.val := fun hki => h (Fin.ext hki)
        omega
    · rintro (rfl | hk)
      · omega
      · omega
  rw [heq, sum_insert (by simp)]
  omega

private theorem twinPrefix_strictMono {m : ℕ} (u : Fin m → ℕ) :
    StrictMono (fun i : Fin (m + 1) => twinPrefix m u i) := by
  intro i j hij
  have hsub : (univ.filter fun k : Fin m => k.val < i.val) ⊆
      univ.filter fun k : Fin m => k.val < j.val := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact hk.trans (Fin.lt_def.mp hij)
  unfold twinPrefix
  have hle := sum_le_sum_of_subset hsub (f := u)
  exact Nat.add_lt_add_of_lt_of_le (Fin.lt_def.mp hij) hle

private def twinPrefixEmbedding {m K : ℕ} (u : Fin m → ℕ) (hu : ∑ i, u i ≤ K)
    (j : Fin (m + 1)) : Fin (K + m + 1) :=
  ⟨twinPrefix m u j, by
    have hle : (∑ i : Fin m with i.val < j.val, u i) ≤ K :=
      (sum_le_sum_of_subset (filter_subset _ _) : _ ≤ ∑ i, u i).trans hu
    unfold twinPrefix
    have hj := j.isLt
    omega⟩

private def twinArrayCode {m K : ℕ} {starts : Finset ℤ} (u : TwinHeightArray m K starts) :
    (↑starts : Type) × (Fin m → Bool) × Finset (Fin (K + m + 1)) :=
  (⟨u.val 0, u.property.1⟩,
    fun i => decide (0 ≤ u.val i.succ - u.val i.castSucc),
    univ.image (twinPrefixEmbedding (fun i => (u.val i.succ - u.val i.castSucc).natAbs)
      u.property.2))

private theorem twinArrayCode_injective {m K : ℕ} {starts : Finset ℤ} :
    Function.Injective (twinArrayCode (m := m) (K := K) (starts := starts)) := by
  intro u v huv
  let d (w : TwinHeightArray m K starts) (i : Fin m) := w.val i.succ - w.val i.castSucc
  let e (w : TwinHeightArray m K starts) := twinPrefixEmbedding (fun i => (d w i).natAbs)
    w.property.2
  have hmono (w : TwinHeightArray m K starts) : StrictMono (e w) :=
    twinPrefix_strictMono _
  have hs : u.val 0 = v.val 0 :=
    congrArg (fun z => z.1.val) huv
  have hsign (i : Fin m) : 0 ≤ d u i ↔ 0 ≤ d v i := by
    have hh := congrArg (fun z => z.2.1 i) huv
    change decide (0 ≤ d u i) = decide (0 ≤ d v i) at hh
    exact decide_eq_decide.mp hh
  have hrange : Set.range (e u) = Set.range (e v) := by
    have hi : univ.image (e u) = univ.image (e v) := congrArg (fun z => z.2.2) huv
    simpa only [coe_image, coe_univ, Set.image_univ] using
      congrArg (fun s : Finset (Fin (K + m + 1)) => (s : Set (Fin (K + m + 1)))) hi
  have he := (hmono u).range_inj_of_wellFoundedLT (hmono v) |>.mp hrange
  have habs (i : Fin m) : (d u i).natAbs = (d v i).natAbs := by
    have h₁ := congrArg Fin.val (congrFun he i.succ)
    have h₂ := congrArg Fin.val (congrFun he i.castSucc)
    change twinPrefix m (fun j => (d u j).natAbs) (i.val + 1) =
      twinPrefix m (fun j => (d v j).natAbs) (i.val + 1) at h₁
    change twinPrefix m (fun j => (d u j).natAbs) i =
      twinPrefix m (fun j => (d v j).natAbs) i at h₂
    rw [twinPrefix_step _ i, twinPrefix_step _ i, h₂] at h₁
    omega
  have hd (i : Fin m) : d u i = d v i := by
    by_cases hz : 0 ≤ d u i
    · exact (Int.natAbs_inj_of_nonneg_of_nonneg hz ((hsign i).1 hz)).1 (habs i)
    · exact (Int.natAbs_inj_of_nonpos_of_nonpos (le_of_not_ge hz)
        (le_of_not_ge fun h => hz ((hsign i).2 h))).1 (habs i)
  apply Subtype.ext
  funext i
  induction i using Fin.induction with
  | zero => exact hs
  | succ i ih =>
    have hh := hd i
    dsimp only [d] at hh
    omega

instance (m K : ℕ) (starts : Finset ℤ) : Finite (TwinHeightArray m K starts) :=
  Finite.of_injective _ twinArrayCode_injective

/-- The arrays can be counted by the starting height, one sign per increment, and the set of
cumulative absolute increments with one unit of separation per step. -/
theorem twinHeightArray_card_le (m K : ℕ) (starts : Finset ℤ) :
    Nat.card (TwinHeightArray m K starts) ≤ starts.card * 2 ^ m * 2 ^ (K + m + 1) := by
  refine (Nat.card_le_card_of_injective _ twinArrayCode_injective).trans_eq ?_
  simp [Nat.card_eq_fintype_card, Fintype.card_finset, mul_assoc]

end FPPCurvature
