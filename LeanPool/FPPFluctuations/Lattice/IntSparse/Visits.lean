/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntSparseCount
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort

/-! Extracting ordered visits from a path without increasing its variation. -/

public section

namespace FPPLattice

open scoped BigOperators

private def sparsePrefix (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, ((g (j + 1) - g j).natAbs : ℤ)

private theorem sparse_prefix_displacement (g : ℕ → ℤ) {i j : ℕ} (hij : i ≤ j) :
    ((g j - g i).natAbs : ℤ) ≤ sparsePrefix g j - sparsePrefix g i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + (n + 1) = i + n + 1 by omega, sparsePrefix, Finset.sum_range_succ]
    have h := Int.natAbs_add_le (g (i + n + 1) - g (i + n)) (g (i + n) - g i)
    rw [sub_add_sub_cancel] at h
    have h' : ((g (i + n + 1) - g i).natAbs : ℤ) ≤
        ((g (i + n + 1) - g (i + n)).natAbs : ℤ) + ((g (i + n) - g i).natAbs : ℤ) := by
      exact_mod_cast h
    change _ ≤ sparsePrefix g (i + n) + _ - _
    omega

private theorem sparse_variation_comp_le {k l : ℕ} (a : Fin (k + 1) → ℤ)
    (f : Fin (l + 1) → Fin (k + 1)) (hf : Monotone f) :
    intVariation (a ∘ f) ≤ intVariation a := by
  let g (j : ℕ) := a ⟨min j k, by omega⟩
  let u (j : ℕ) := (f ⟨min j l, by omega⟩).val
  have hg (j : Fin (k + 1)) : g j.val = a j := by
    have hj : j.val ≤ k := by omega
    simp [g, min_eq_left hj]
  have hu (j : Fin (l + 1)) : u j.val = (f j).val := by
    have hj : j.val ≤ l := by omega
    simp [u, min_eq_left hj]
  have hstep (j : Fin l) :
      (((a ∘ f) j.succ - (a ∘ f) j.castSucc).natAbs : ℤ) ≤
        sparsePrefix g (u (j.val + 1)) - sparsePrefix g (u j.val) := by
    change _ ≤ sparsePrefix g (u j.succ.val) - sparsePrefix g (u j.castSucc.val)
    rw [hu, hu, Function.comp_apply, Function.comp_apply, ← hg (f j.succ), ← hg (f j.castSucc)]
    exact sparse_prefix_displacement g (hf (Fin.castSucc_le_succ j))
  have htel : (∑ j : Fin l, (sparsePrefix g (u (j.val + 1)) - sparsePrefix g (u j.val))) =
      sparsePrefix g (u l) - sparsePrefix g (u 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ sparsePrefix g (u (j + 1)) - sparsePrefix g (u j))]
    exact Finset.sum_range_sub (fun j ↦ sparsePrefix g (u j)) l
  have hbound : sparsePrefix g (u l) - sparsePrefix g (u 0) ≤ sparsePrefix g k := by
    have h0 : 0 ≤ sparsePrefix g (u 0) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hl : u l ≤ k := by
      have hh := (f ⟨min l l, by omega⟩).isLt
      change u l < k + 1 at hh
      omega
    have hm : sparsePrefix g (u l) ≤ sparsePrefix g k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl)
        (fun _ _ _ ↦ Int.natCast_nonneg _)
    omega
  have hfull : sparsePrefix g k = (intVariation a : ℤ) := by
    rw [intVariation, Nat.cast_sum, sparsePrefix,
      ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((g (j + 1) - g j).natAbs : ℤ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((g j.succ.val - g j.castSucc.val).natAbs : ℤ) = _
    rw [hg, hg]
  have h := ((Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq htel).trans (hbound.trans_eq hfull)
  rw [← Nat.cast_sum, ← intVariation] at h
  exact_mod_cast h

/-- An increasing list of layer indices inherits the variation budget of the original path. -/
theorem int_sparse_visits_mem {k l D : ℕ} (a : Fin (k + 1) → ℤ)
    (ha : a 0 = 0) (hD : intVariation a ≤ D) (t : Fin l ↪o Fin k) :
    ((t : Fin l → Fin k), fun j ↦ a (t j).castSucc) ∈ intVisitLists k l D := by
  let f : Fin (l + 1) → Fin (k + 1) := Fin.cons 0 (fun j ↦ (t j).castSucc)
  have hf : Monotone f := by
    intro i j hij
    revert hij
    refine Fin.cases (fun _ ↦ Fin.zero_le _) (fun i' ↦ ?_) i
    refine Fin.cases (fun h ↦ False.elim (Nat.not_lt_zero i'.val
      (Nat.lt_of_succ_le h))) (fun j' h ↦ ?_) j
    exact t.monotone (Fin.succ_le_succ_iff.mp h)
  exact ⟨t.strictMono, a ∘ f, ha, fun _ ↦ rfl, (sparse_variation_comp_le a f hf).trans hD⟩

/-- Enough exceedances along a path yield an admissible list of the prescribed length. -/
theorem int_sparse_exists_visits {k l D : ℕ} (a : Fin (k + 1) → ℤ)
    (ha : a 0 = 0) (hD : intVariation a ≤ D) (p : Fin k → Prop) [DecidablePred p]
    (hp : l ≤ (Finset.univ.filter p).card) :
    ∃ v : intVisitLists k l D, (∀ j, p (v.val.1 j)) ∧
      (∀ j, v.val.2 j = a (v.val.1 j).castSucc) := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hp
  let t := s.orderEmbOfFin hcard
  refine ⟨⟨_, int_sparse_visits_mem a ha hD t⟩, fun j ↦ ?_, fun _ ↦ rfl⟩
  exact (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem hcard j))).2

end FPPLattice
