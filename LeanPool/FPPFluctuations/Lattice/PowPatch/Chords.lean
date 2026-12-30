/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.PowDirect.Subpaths
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Local chord excess along the two near-minimizing routes. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- Three ordered route vertices in a common test ball have bounded triangle excess. -/
theorem powPatch_triangle_of_regularFrom (μ : PtNorm 1) (A a d : ℝ)
    (hA : 0 < A) (ha : 0 < a) (hd : 0 < d) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {n K : ℕ} {z : Vertex 1} {l R : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {i y : ℤ} {q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)} {u v w : ℕ},
      InStrip 0 n z → PowRegularFrom μ n z K A a l ω → M ≤ R → l ≤ R → 10 * d * R ≤ n →
      PowNearTerminal n ω f i y q 3 → u ≤ v → v ≤ w →
      ‖point (q.getVert u) - point z‖ ≤ R → ‖point (q.getVert v) - point z‖ ≤ R →
      ‖point (q.getVert w) - point z‖ ≤ R →
      μ.val (point (q.getVert v) - point (q.getVert u)) +
        μ.val (point (q.getVert w) - point (q.getVert v)) -
        μ.val (point (q.getVert w) - point (q.getVert u)) ≤ 3 * (A * d * R) + 3 := by
  obtain ⟨M, hM, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  refine ⟨M, hM, ?_⟩
  intro n K z l R ω f i y q u v w hz hreg hMR hl hwidth hnear huv hvw hu hv hw
  have hs : InStrip 0 n (vtx 0 i) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hin (j : ℕ) := contact_support_inStrip q hnear.1 hs (Walk.getVert_mem_support q j)
  have huv' := (abs_le.mp (hlocal hz hreg hMR hl hu hv).1).1
  have hvw' := (abs_le.mp (hlocal hz hreg hMR hl hv hw).1).1
  have huw' := (abs_le.mp ((hlocal hz hreg hMR hl hu hw).2.1 (hin u) (hin w) hwidth)).2
  refine pow_direct_triangle_of_passageTime_bounds_at_indices μ q hnear u v w huv hvw ?_ ?_ ?_
  · linarith only [huv']
  · linarith only [hvw']
  · linarith only [huw']

private theorem powPatch_exists_suffix_cut {u v : Vertex 1} (q : (latticeGraph 1).Walk u v)
    {i j : ℕ} (hij : i ≤ j) :
    ∃ p : (latticeGraph 1).Walk (q.getVert i) (q.getVert j), p.append (q.drop j) = q.drop i := by
  have he : (q.drop i).getVert (j - i) = q.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  refine ⟨((q.drop i).take (j - i)).copy rfl he, ?_⟩
  have hdrop : ((q.drop i).drop (j - i)).copy he rfl = q.drop j := by
    apply Walk.ext_getVert
    intro k
    rw [Walk.getVert_copy, Walk.drop_getVert, Walk.drop_getVert, ← Nat.add_assoc,
      Nat.add_sub_of_le hij, Walk.drop_getVert]
  rw [← hdrop, Walk.append_copy_copy, Walk.append_take_drop_eq, Walk.copy_rfl_rfl]

/-- Subtracting a dominated linear support from the two parts of a suffix bounds the support
excess of its first chord. Both passage errors come from free lower comparisons. -/
theorem powPatch_support_gap_of_suffix {μ : PtNorm 1} {z : Vertex 1}
    {A d R E : ℝ} {ω : Config 1} {u v : Vertex 1}
    (hlocal : ∀ {x y : Vertex 1}, ‖point x - point z‖ ≤ R → ‖point y - point z‖ ≤ R →
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ A * d * R)
    (p : (latticeGraph 1).Walk u v) {i j : ℕ} (hij : i ≤ j)
    (hu : ‖point (p.getVert i) - point z‖ ≤ R)
    (hv : ‖point (p.getVert j) - point z‖ ≤ R) (hw : ‖point v - point z‖ ≤ R)
    (L : Pt 1 →L[ℝ] ℝ) (hL : ∀ w, L w ≤ μ.val w)
    (hcost : (walkCost ω (p.drop i) : ℝ) - L (point v - point (p.getVert i)) ≤ E) :
    μ.val (point (p.getVert j) - point (p.getVert i)) - L (point (p.getVert j) - point
        (p.getVert i))
    ≤
      E + 2 * (A * d * R) := by
  obtain ⟨mid, hmid⟩ := powPatch_exists_suffix_cut p hij
  have hsum : (walkCost ω (p.drop i) : ℝ) = (walkCost ω mid : ℝ) + (walkCost ω (p.drop j) : ℝ) := by
    rw [← hmid, walkCost_append, NNReal.coe_add]
  have hmid' : (passageTime ω (p.getVert i) (p.getVert j) : ℝ) ≤ walkCost ω mid :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω mid)
  have htail' : (passageTime ω (p.getVert j) v : ℝ) ≤ walkCost ω (p.drop j) :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (p.drop j))
  have hl := (abs_le.mp (hlocal hu hv)).1
  have hr := (abs_le.mp (hlocal hv hw)).1
  have hs : L (point v - point (p.getVert i)) = L (point (p.getVert j) - point (p.getVert i)) +
      L (point v - point (p.getVert j)) := by rw [← map_add]; congr 1; abel
  have htail := hL (point v - point (p.getVert j))
  linarith only [hsum, hs, hcost, htail, hl, hr, hmid', htail']

end FPPLattice
