/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourBridgeMeasuredProduct
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Ring.List

/-! # The actual bright Wick injection has exactly the 24 coordinate assignments -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace C173.Call47

/-- Enumerate assignment lists by the same successive native chooseOne
steps used in the measured four-probe Gaussian contraction. -/
def nativeProfileDateAssignments : ℕ → List (Fin 4) → List (List (Fin 4))
  | 0, _ => [[]]
  | n + 1, l => (Call17.chooseOne l).flatMap (fun p ↦ (nativeProfileDateAssignments n
    p.2).map (p.1::·))

private theorem date_sum_flatMap {A B : Type} (l : List A) (g : A → List B) (f : B → ℝ) :
    ((l.flatMap g).map f).sum = (l.map (fun a ↦ ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, ih]

private theorem cross_assignment_weight (C : Fin 4 → Fin 4 → ℝ) (u v : List (Fin 4)) :
    nativeProfileFourCrossInjection C u v =
      ((nativeProfileDateAssignments u.length v).map (fun w ↦ (List.zipWith C u w).prod)).sum := by
  induction u generalizing v with
  | nil => simp [nativeProfileFourCrossInjection, nativeProfileDateAssignments]
  | cons i u ih =>
    simp only [nativeProfileFourCrossInjection, nativeProfileDateAssignments, List.length_cons,
      date_sum_flatMap, List.map_map, Function.comp_def, List.zipWith_cons_cons, List.prod_cons, ih]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [List.sum_map_mul_left]

/-- These are exactly 24 native assignments. The computation is by the
proof kernel on the actual chooseOne list, with no native_decide. -/
theorem nativeProfile_four_dates_assignment_length :
    (nativeProfileDateAssignments 4 (List.finRange 4)).length = 24 := by decide +kernel

/-- Every native indexed date assignment is a true coordinate
reordering, not an injection with missing or repeated indices. -/
theorem nativeProfile_four_dates_assignment_permutation (w : List (Fin 4))
    (hw : w ∈ nativeProfileDateAssignments 4 (List.finRange 4)) :
    w.Perm (List.finRange 4) := by
  have hh : (nativeProfileDateAssignments 4 (List.finRange 4)).all
      (fun a ↦ decide (a.Perm (List.finRange 4))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh _ hw)

/-- The actual covariance assignment sum under a repeated-date-safe
Gaussian probe pairing is the weighted finite list of true four date
coordinate permutations. -/
theorem nativeProfile_four_cross_eq_assignment_weight (C : Fin 4 → Fin 4 → ℝ) :
    nativeProfileFourCrossInjection C (List.finRange 4) (List.finRange 4) =
      ((nativeProfileDateAssignments 4 (List.finRange 4)).map
        (fun w ↦ (List.zipWith C (List.finRange 4) w).prod)).sum := by
  rw [cross_assignment_weight, List.length_finRange]

/-- A concrete four-date reordering supplies a genuine coordinate
permutation, discovered from the exact original list slots. -/
theorem nativeProfile_four_date_list_realizes_equiv (w : List (Fin 4))
    (hw : w ∈ nativeProfileDateAssignments 4 (List.finRange 4)) :
    ∃ σ : Equiv.Perm (Fin 4), w = List.ofFn σ := by
  have hp : w.Perm (List.finRange 4) := nativeProfile_four_dates_assignment_permutation w hw
  have hl : w.length = 4 := hp.length_eq.trans List.length_finRange
  have hBij : Function.Bijective w.get := List.get_bijective_iff.mpr (fun i ↦ by
    rw [hp.count_eq]
    exact List.count_eq_one_of_mem (List.nodup_finRange 4) (List.mem_finRange i))
  let σ : Equiv.Perm (Fin 4) := (finCongr hl.symm).trans (Equiv.ofBijective w.get hBij)
  refine ⟨σ, ?_⟩
  apply List.ext_get (by simpa only [List.length_ofFn] using hl)
  intro i hi h₁
  rw [List.get_ofFn]
  rfl

end C173.Call47
