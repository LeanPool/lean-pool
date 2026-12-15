/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.BigOperators.Intervals

/-! Splitting walks at successive first hits of interior faces. -/

public section

namespace FPPLattice

open CurvatureVariance SimpleGraph
open CurvatureVariance.Infra.FPP
open scoped NNReal BigOperators

private theorem intCut_firstHit_getVert {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    (a : ℤ) (hx : x.1 ≤ a) (hy : a ≤ y.1) :
    let i := γ.support.findIdx (fun z => z.1 == a)
    i ≤ γ.length ∧ ∃ u : ℤ, γ.getVert i = vtx a u := by
  dsimp only
  obtain ⟨u, hu⟩ := regFirstHit_exists γ hx hy
  rw [regFirstHit, List.find?_eq_getElem?_findIdx] at hu
  have hi := List.getElem?_eq_some_iff.mp hu
  obtain ⟨hi, hu⟩ := hi
  rw [Walk.length_support] at hi
  exact ⟨by omega, u, (γ.getVert_eq_support_getElem (by omega)).trans hu⟩

private theorem intCut_sum_middle (ω : Config 1) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) (f : ℕ → ℕ) {k : ℕ}
    (hf : ∀ i < k, f i ≤ f (i + 1)) :
    (∑ i ∈ Finset.range k, walkCost ω ((γ.drop (f i)).take (f (i + 1) - f i))) +
        walkCost ω (γ.take (f 0)) = walkCost ω (γ.take (f k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih (fun i hi => hf i (by omega))]
    have h := hf k (Nat.lt_succ_self k)
    conv_rhs => rw [show f (k + 1) = f k + (f (k + 1) - f k) by omega]
    rw [γ.take_add_eq, CurvatureVariance.Infra.Geodesics.walkCost_copy, walkCost_append]

/-- Every walk to the final face splits at the interior first visits, preserving its total cost. -/
theorem intCut_exists_walks (ω : Config 1) {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (z : ℤ) (γ : (latticeGraph 1).Walk 0 (vtx (k * N : ℕ) z)) :
    ∃ W : IntCutWalks N k, W.height 0 = 0 ∧ W.height (Fin.last k) = z ∧
      (∑ j : Fin k, walkCost ω (W.piece j)) = walkCost ω γ ∧
      ∀ j : Fin (k + 1), vtx ((j.val : ℤ) * N) (W.height j) ∈ γ.support := by
  classical
  let a (i : ℕ) : ℤ := (i : ℤ) * N
  let idx (i : ℕ) := γ.support.findIdx (fun p => p.1 == a i)
  let f (i : ℕ) := if i = 0 then 0 else if i = k then γ.length else idx i
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have ha (i : ℕ) (hi : i ≤ k) : 0 ≤ a i ∧ a i ≤ (k : ℤ) * N :=
    ⟨mul_nonneg (Int.natCast_nonneg _) hN'.le, by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hN'.le⟩
  have hh (i : ℕ) (hi : i ≤ k) : idx i ≤ γ.length ∧ ∃ u, γ.getVert (idx i) = vtx (a i) u :=
    intCut_firstHit_getVert γ (a i) (ha i hi).1 (by simpa only [vtx, Nat.cast_mul] using (ha i
      hi).2)
  have hf0 : f 0 = 0 := ite_eq_left rfl
  have hfk : f k = γ.length := by simp only [f, hk.ne', ite_false, ite_true]
  have hf (i : ℕ) (hi : i < k) : f i ≤ f (i + 1) := by
    by_cases hz : i = 0
    · simp [hz, hf0]
    by_cases hlast : i + 1 = k
    · rw [hlast, hfk]
      simpa only [f, hz, hi.ne, ite_false] using (hh i hi.le).1
    have hij : a i < a (i + 1) := mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hN'
    have hlt : idx i < idx (i + 1) :=
      reg_firstHit_index_lt γ (ha i hi.le).1 hij
        (by simpa only [vtx, Nat.cast_mul] using (ha (i + 1) hi).2)
    simpa only [f, hz, hi.ne, Nat.succ_ne_zero, hlast, ite_false] using hlt.le
  let height (j : Fin (k + 1)) := (γ.getVert (f j.val)).2 0
  have hver (j : Fin (k + 1)) : γ.getVert (f j.val) = vtx (a j.val) (height j) := by
    by_cases hz : j.val = 0
    · simp only [height, hz, hf0, Walk.getVert_zero, a, Nat.cast_zero, zero_mul]
      rfl
    by_cases he : j.val = k
    · simp only [height, he, hfk, Walk.getVert_length, a, Nat.cast_mul]
      rfl
    obtain ⟨u, hu⟩ := (hh j.val (Nat.le_of_lt_succ j.isLt)).2
    have heq : γ.getVert (f j.val) = vtx (a j.val) u := by
      simpa only [f, hz, he, ite_false] using hu
    change γ.getVert (f j.val) = vtx (a j.val) ((γ.getVert (f j.val)).2 0)
    rw [heq]
    rfl
  have hp (j : Fin k) : f j.val + (f (j.val + 1) - f j.val) = f (j.val + 1) :=
    Nat.add_sub_of_le (hf j.val j.isLt)
  let W : IntCutWalks N k :=
    ⟨height, fun j =>
      ((γ.drop (f j.val)).take (f (j.val + 1) - f j.val)).copy
        (hver j.castSucc) (by
          rw [Walk.drop_getVert, hp j]
          change γ.getVert (f j.succ.val) = _
          rw [hver]
          congr 1
          simp only [a, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul])⟩
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · simp [W, height, hf0]
  · simp only [W, height, Fin.val_last, hfk, Walk.getVert_length]
    rfl
  · simp only [W, CurvatureVariance.Infra.Geodesics.walkCost_copy]
    have hz : walkCost ω (γ.take (f 0)) = 0 := by
      rw [hf0, Walk.take_zero, CurvatureVariance.Infra.Geodesics.walkCost_copy]
      rfl
    have he : walkCost ω (γ.take (f k)) = walkCost ω γ := by
      rw [hfk, Walk.take_of_length_le le_rfl, CurvatureVariance.Infra.Geodesics.walkCost_copy]
    have hs := intCut_sum_middle ω γ f hf
    rw [hz, add_zero, he] at hs
    exact (Fin.sum_univ_eq_sum_range (fun i => walkCost ω
      ((γ.drop (f i)).take (f (i + 1) - f i))) k).trans hs
  · intro j
    change vtx (a j.val) (height j) ∈ γ.support
    rw [← hver j]
    exact γ.getVert_mem_support _
end FPPLattice
