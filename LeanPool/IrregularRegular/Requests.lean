/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Lattice
import Mathlib.Tactic

/-! Turning the integer decomposition into a finite list of signed requests. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace IrregularRegular

/-- The degrees after ignoring the edge, and whether the edge is to be deleted. -/
structure Request where
  /-- The first requested endpoint degree with the edge excluded. -/
  a : ℕ
  /-- The second requested endpoint degree with the edge excluded. -/
  b : ℕ
  /-- Whether to delete the edge. A false value requests insertion. -/
  delete : Bool
  deriving DecidableEq

/-- The histogram contribution of the requested edge. -/
def Request.effect (r : Request) (i : ℕ) : ℤ :=
  if r.delete then -edgeMove r.a r.b i else edgeMove r.a r.b i

/-- Expand an integer coefficient into repeated unit requests. -/
def repeatMove (a b : ℕ) (k : ℤ) : List Request :=
  List.replicate k.natAbs ⟨a, b, decide (k < 0)⟩

private theorem repeat_effect (a b : ℕ) (k : ℤ) (i : ℕ) :
    ((repeatMove a b k).map (fun r => r.effect i)).sum = k * edgeMove a b i := by
  simp only [repeatMove, List.map_replicate, List.sum_replicate, Request.effect, decide_eq_true_eq,
    nsmul_eq_mul]
  by_cases h : k < 0
  · rw [ite_eq_left h, Int.natCast_natAbs, abs_of_nonpos h.le]
    ring
  · rw [ite_eq_right h, Int.natAbs_of_nonneg (le_of_not_gt h)]

private theorem effect_sum_concat (l : List (List Request)) (i : ℕ) :
    (l.flatten.map (fun r => r.effect i)).sum = (l.map (fun rs => (rs.map (fun r => r.effect
      i)).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Function.comp_def]

/-- The integer discrepancy can be realized as a list of permitted signed
requests whose length is controlled by the refined coordinate norm. -/
theorem list_of_discrepancy (d : ℕ) (hd : 2 ≤ d) (z : ℕ → ℤ)
    (hz : ∑ i ∈ range (d + 1), z i = 0)
    (hEven : Even (∑ i ∈ range (d + 1), (i : ℤ) * z i)) :
    ∃ R : List Request, (∀ r ∈ R, AllowedType d r.a r.b) ∧
      (∀ i, (R.map (fun r => r.effect i)).sum = truncateVec d z i) ∧
      (R.length : ℤ) ≤ 3 * ((∑ j ∈ range (d - 1), |suffix d (prefixCoord z) (j + 1)|) +
          (d : ℤ) * |∑ i ∈ range (d + 1), (i : ℤ) * z i|) := by
  obtain ⟨m, k, w, hm, he, hc⟩ := antiDiagonal_discrepancy d hd z hz hEven
  let A (j : ℕ) := repeatMove (d - 2 - j) (j + 1) (w j) ++ repeatMove (d - 2 - j) j (- w j)
  let L := (range (d - 1)).toList
  let R := repeatMove m m k ++ (L.map A).flatten
  refine ⟨R, ?_, ?_, ?_⟩
  · intro r hr
    simp only [R, List.mem_append, List.mem_flatten, List.mem_map] at hr
    rcases hr with hr | ⟨l, ⟨j, hj, rfl⟩, hr⟩
    · have h := (List.mem_replicate.mp hr).2
      subst r
      exact hm
    · have hj' := mem_range.mp (Finset.mem_toList.mp hj)
      obtain ⟨ha, hb⟩ := allowed_adjacent hj'
      rcases List.mem_append.mp hr with hr | hr
      · have h := (List.mem_replicate.mp hr).2
        subst r
        exact ha
      · have h := (List.mem_replicate.mp hr).2
        subst r
        exact hb
  · intro i
    have h := congrFun he i
    simp only [Pi.add_apply] at h
    rw [Finset.sum_apply] at h
    simp only [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul] at h
    unfold R
    rw [List.map_append, List.sum_append, repeat_effect, effect_sum_concat, List.map_map]
    have hh (j : ℕ) : ((A j).map (fun r => r.effect i)).sum =
        w j * edgeMove (d - 2 - j) (j + 1) i - w j * edgeMove (d - 2 - j) j i := by
      simp only [A, List.map_append, List.sum_append, repeat_effect, neg_mul, sub_eq_add_neg]
    have hL (f : ℕ → ℤ) : (L.map f).sum = ∑ j ∈ range (d - 1), f j := by
      exact Finset.sum_map_toList _ _
    rw [hL]
    simp only [Function.comp_apply, hh]
    exact h.symm
  · have hL (f : ℕ → ℕ) : (L.map f).sum = ∑ j ∈ range (d - 1), f j := by
      exact Finset.sum_map_toList _ _
    have hh (j : ℕ) : (A j).length = 2 * (w j).natAbs := by
      simp [A, repeatMove, two_mul]
    have hR : R.length = k.natAbs + ∑ j ∈ range (d - 1), 2 * (w j).natAbs := by
      simp only [R, List.length_append, List.length_flatten, List.map_map,
        repeatMove, List.length_replicate]
      rw [hL]
      simp only [Function.comp_apply, hh]
    rw [hR]
    push_cast
    rw [← mul_sum]
    simpa only [Int.natCast_natAbs] using hc

end IrregularRegular
