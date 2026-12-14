/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Fin.Basic

/-!
# Helper lemmas for `thin_rectangle_chains`

Elementary facts about floor indices of an approximately ordered list. A floor index can fall by at
most one between an earlier and a later site (`floor_div_sub_one_le`). Hence, on one parity class of
the pair of indices, a list in approximate order is coordinatewise nondecreasing
(`chain_of_approx_pairwise`), and after removing repetitions it is a chain of distinct indices.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ThinRectangleChainsAux

/-- A real coordinate that decreases by at most `H ≤ L` drops its floor index (at scale `L`) by at
most one. -/
theorem floor_div_sub_one_le {x y H L : ℝ} (hL : 0 < L) (hHL : H ≤ L) (h : -H ≤ y - x) :
    ⌊x / L⌋ - 1 ≤ ⌊y / L⌋ := by
  rw [Int.le_floor]
  have h1 : (⌊x / L⌋ : ℝ) ≤ x / L := Int.floor_le _
  have h2 : H / L ≤ 1 := (div_le_one hL).2 hHL
  have h3 : x / L - H / L ≤ y / L := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  push_cast
  linarith

/-- A real coordinate at least `-H`, with `H ≤ L`, has floor index at least `-1` at scale `L`. -/
theorem neg_one_le_floor_div {x H L : ℝ} (hL : 0 < L) (hHL : H ≤ L) (h : -H ≤ x) :
    -1 ≤ ⌊x / L⌋ := by
  rw [Int.le_floor, le_div_iff₀ hL]
  push_cast
  linarith

/-- A real coordinate at most `B + H`, with `H ≤ L` and `m ≤ L`, has floor index at most
`B / m + 1` at scale `L`. -/
theorem floor_div_le {x H L B m : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hHL : H ≤ L) (hB : 0 ≤ B)
    (hx : x ≤ B + H) : (⌊x / L⌋ : ℝ) ≤ B / m + 1 := by
  have hL : 0 < L := hm.trans_le hmL
  have h1 : (⌊x / L⌋ : ℝ) ≤ x / L := Int.floor_le _
  have h2 : x / L ≤ (B + H) / L := div_le_div_of_nonneg_right hx hL.le
  have h3 : B / L ≤ B / m := div_le_div_of_nonneg_left hB hm hmL
  have h4 : H / L ≤ 1 := (div_le_one hL).2 hHL
  rw [add_div] at h2
  linarith

/-- The parity class of an index pair, as an element of `Fin 4`. -/
def cls (idx : ℤ × ℤ) : Fin 4 :=
  ⟨(idx.1 % 2).toNat + 2 * (idx.2 % 2).toNat, by omega⟩

theorem cls_eq_iff {a b : ℤ × ℤ} (h : cls a = cls b) : a.1 % 2 = b.1 % 2 ∧ a.2 % 2 = b.2 % 2 := by
  have h' := congrArg Fin.val h
  simp only [cls] at h'
  omega

/-- The relation of two sites visited in this order: no index coordinate falls by more than one. -/
def Approx (u v : ℤ × ℤ) : Prop := u.1 - 1 ≤ v.1 ∧ u.2 - 1 ≤ v.2

/-- One parity class of an approximately ordered list of indices, with repetitions removed, is a
chain of distinct indices that is weakly increasing in both coordinates. -/
theorem chain_of_approx_pairwise {L : List (ℤ × ℤ)} (hL : L.Pairwise Approx) (q : Fin 4) :
    ((L.filter (fun idx => decide (cls idx = q))).dedup).Nodup ∧
      ((L.filter (fun idx => decide (cls idx = q))).dedup).Pairwise
        (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) := by
  refine ⟨List.nodup_dedup _, ?_⟩
  have h1 : (L.filter (fun idx => decide (cls idx = q))).Pairwise Approx :=
    hL.sublist (List.filter_sublist)
  have h2 : (L.filter (fun idx => decide (cls idx = q))).Pairwise
      (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) := by
    refine h1.imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    have hpar := cls_eq_iff (ha.2.trans hb.2.symm)
    obtain ⟨h₁, h₂⟩ := hab
    omega
  exact h2.sublist (List.dedup_sublist _)

end AhlbergHoffman.Strict.Improvement.ThinRectangleChainsAux
