/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Portion
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry

/-! Indexed cut portions with exact bounds at canonical transitions. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At each end of the portion, either use the exact column bound of a canonical transition
or allow the extra layer at an arbitrary visit. -/
theorem center_indexed_layers {L : ℕ} (hL : 1 ≤ L) {a b i j : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π)
    {m n : ℕ} (hmn : m ≤ n) (hm : (π.getVert m).1 = i * L) (hn : (π.getVert n).1 = j * L)
    (leftPad rightPad : Bool)
    (hleft : leftPad = false → ∀ u, m ≤ u → u ≤ n → i * (L : ℤ) ≤ (π.getVert u).1)
    (hright : rightPad = false → ∀ u, m ≤ u → u ≤ n → (π.getVert u).1 ≤ j * (L : ℤ)) :
    IsLayeredWalk L (if leftPad then i - 1 else i) (if rightPad then j + 1 else j)
      ((π.drop m).take (n - m)) := by
  let p := (π.drop m).take (n - m)
  have hp := center_portion_layered_padded hL π hπ hmn hm hn
  by_cases hn' : p.Nil
  · have hnil {a b : ℤ} {x y : Vertex 1} {q : (latticeGraph 1).Walk x y}
        (hq : q.Nil) : IsLayeredWalk L a b q := by
      cases hq
      simp [IsLayeredWalk]
    exact hnil hn'
  refine center_layered_of_columns (by omega) p hp ?_
  intro u hu
  have huv : u ≤ n - m := hu.trans (by
    dsimp only [p]
    exact (Walk.take_length _ _).trans_le (min_le_left _ _))
  have he : p.getVert u = π.getVert (m + u) := by
    rw [Walk.take_getVert, min_eq_right huv, Walk.drop_getVert]
  constructor
  · cases h : leftPad
    · simpa only [h, Bool.false_eq_true, ite_false, he] using hleft h (m + u) (by omega) (by omega)
    · simpa only [h, ite_true] using
        (compact_walk_columns hL p hp hn' _ (p.getVert_mem_support u)).1
  · cases h : rightPad
    · simpa only [h, Bool.false_eq_true, ite_false, he] using hright h (m + u) (by omega) (by omega)
    · simpa only [h, ite_true] using
        (compact_walk_columns hL p hp hn' _ (p.getVert_mem_support u)).2

/-- Take the indexed portion as a walk with explicitly named cut endpoints. -/
theorem center_indexed_walk {L : ℕ} {a b i j y w : ℤ} {x z : Vertex 1}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (π : (latticeGraph 1).Walk x z)
    {m n : ℕ} (hmn : m ≤ n) (hm : π.getVert m = cutSite L i y)
    (hn : π.getVert n = cutSite L j w)
    (hp : IsLayeredWalk L a b ((π.drop m).take (n - m))) :
    ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w),
      IsLayeredWalk L a b p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p =
        segmentReduced μ t ω π m n := by
  have he : (π.drop m).getVert (n - m) = cutSite L j w := by
    rwa [Walk.drop_getVert, Nat.add_sub_of_le hmn]
  refine ⟨((π.drop m).take (n - m)).copy hm he, ?_, ?_⟩
  · simpa only [IsLayeredWalk, Walk.darts_copy] using hp
  · rw [compact_segmentReduced_eq μ t ω π hmn]
    generalize (π.drop m).take (n - m) = p
    have hc {v v' w w' : Vertex 1} (q : (latticeGraph 1).Walk v w)
        (hh : v = v') (hh' : w = w') :
        reducedCost μ t (deriv (slopeCost μ) t) ω (q.copy hh hh') =
          reducedCost μ t (deriv (slopeCost μ) t) ω q := by subst v' w'; rfl
    exact hc p hm he

/-- The two indexed reduced costs add to the reduced cost of their union. -/
theorem center_indexed_split (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    segmentReduced μ t ω π i j + segmentReduced μ t ω π j k =
      segmentReduced μ t ω π i k := by
  have hsum : k - i = (j - i) + (k - j) := by omega
  rw [compact_segmentReduced_eq μ t ω π hij, compact_segmentReduced_eq μ t ω π hjk,
    compact_segmentReduced_eq μ t ω π (hij.trans hjk), hsum, Walk.take_add_eq]
  have hc {v v' w w' : Vertex 1} (q : (latticeGraph 1).Walk v w)
      (hh : v = v') (hh' : w = w') :
      reducedCost μ t (deriv (slopeCost μ) t) ω (q.copy hh hh') =
        reducedCost μ t (deriv (slopeCost μ) t) ω q := by subst v' w'; rfl
  rw [hc, reducedCost_append]
  congr 1
  simp only [reducedCost, Walk.drop_getVert, Nat.add_sub_of_le hij,
    Nat.add_sub_of_le hjk,
    show i + (j - i + (k - j)) = k by omega]
  simp only [walkCost, Walk.darts_take, Walk.darts_drop, List.drop_drop, Nat.add_sub_of_le hij]

end FPPCurvature
