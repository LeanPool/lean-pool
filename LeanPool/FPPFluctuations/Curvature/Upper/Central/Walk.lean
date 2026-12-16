/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import Mathlib.Analysis.Convex.Function
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

/-! Convex averaging over the pieces of a free walk between equally spaced columns. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice Set SimpleGraph

private theorem upper_central_exists_column {σ : ℤ} (hσ : |σ| ≤ 1) {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) {a : ℤ} (hu : corColumn σ u ≤ a) (hv : a ≤ corColumn σ v) :
    ∃ q ∈ γ.support, corColumn σ q = a := by
  induction γ with
  | nil => exact ⟨_, by simp, le_antisymm hu hv⟩
  | @cons u w v huw p ih =>
    by_cases h : corColumn σ u = a
    · exact ⟨u, by simp, h⟩
    · have hstep : |corColumn σ (u - w)| ≤ 1 := by
        have hr := le_max_left (corColumn σ (u - w)).natAbs ((u - w).2 0).natAbs
        rw [← corRadius, corRadius_eq_one_of_adj hσ huw.symm] at hr
        have hi : ((corColumn σ (u - w)).natAbs : ℤ) ≤ 1 := by exact_mod_cast hr
        simpa only [Int.natCast_natAbs] using hi
      rw [corColumn_sub] at hstep
      have hw : corColumn σ w ≤ a := by
        have := (abs_le.mp hstep).1
        omega
      obtain ⟨q, hq, hqa⟩ := ih hw hv
      exact ⟨q, by simp [hq], hqa⟩

private theorem upper_central_reduced_split (μ : PtNorm 1) (t p Q : ℝ) (ω : Config 1)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) {q : Vertex 1} (hq : q ∈ γ.support) :
    ((walkCost ω γ : ℝ) - upperForm μ t p (point (v - u))) / Q =
      ((walkCost ω (γ.takeUntil q hq) : ℝ) - upperForm μ t p (point (q - u))) / Q +
      ((walkCost ω (γ.dropUntil q hq) : ℝ) - upperForm μ t p (point (v - q))) / Q := by
  have hc : walkCost ω (γ.takeUntil q hq) + walkCost ω (γ.dropUntil q hq) = walkCost ω γ := by
    rw [← walkCost_append, Walk.take_spec]
  rw [← hc, NNReal.coe_add, ← add_div]
  simp only [upper_local_form_sub]
  congr 1
  ring

private theorem upper_central_convex_combine {H : ℝ → ℝ} (hH : ConvexOn ℝ univ H)
    (k : ℕ) (hk : 0 < k) (x y : ℝ) :
    ((k : ℝ) + 1) * H ((x + y) / ((k : ℝ) + 1)) ≤ (k : ℝ) * H (x / k) + H y := by
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let a := (k : ℝ) / ((k : ℝ) + 1)
  let b := 1 / ((k : ℝ) + 1)
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_self (by positivity)]
  have h := hH.2 (mem_univ (x / (k : ℝ))) (mem_univ y)
    (show 0 ≤ a by positivity) (show 0 ≤ b by positivity) hab
  simp only [smul_eq_mul] at h
  have harg : a * (x / k) + b * y = (x + y) / ((k : ℝ) + 1) := by
    dsimp [a, b]
    field_simp
  rw [harg] at h
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℝ) + 1 by positivity)
  have ha : ((k : ℝ) + 1) * a = k := by dsimp [a]; field_simp
  have hb : ((k : ℝ) + 1) * b = 1 := by dsimp [b]; field_simp
  rwa [mul_add, ← mul_assoc, ← mul_assoc, ha, hb, one_mul] at hmul

/-- Average a convex lower bound on each piece, using cuts on successive columns.
The predicate B can impose both a box and a transverse window on the walk. -/
theorem upper_central_walk_average (μ : PtNorm 1) (σ : ℤ) (hσ : |σ| ≤ 1) (t p Q : ℝ) (ω : Config 1)
    (N : ℕ) (H : ℝ → ℝ) (hH : ConvexOn ℝ univ H) (Y : Vertex 1 → ℝ)
    (E : ℝ) (B : Vertex 1 → Prop) (k : ℕ) (hk : 0 < k)
    (hpiece : ∀ l < k, ∀ {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v),
      corColumn σ u = (l * N : ℕ) → corColumn σ v = ((l + 1) * N : ℕ) → (∀ q ∈ γ.support, B q) →
      H (Y v - Y u) - E ≤ ((walkCost ω γ : ℝ) - upperForm μ t p (point (v - u))) / Q)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) (hu : corColumn σ u = 0)
    (hv : corColumn σ v = (k * N : ℕ)) (hγ : ∀ q ∈ γ.support, B q) :
    (k : ℝ) * (H ((Y v - Y u) / k) - E) ≤ ((walkCost ω γ : ℝ) - upperForm μ t p (point (v - u))) / Q
    := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      simpa using hpiece 0 (by omega) γ (by simpa using hu) hv hγ
    have hpos : 0 < k := Nat.pos_of_ne_zero h0
    have hle : (k * N : ℕ) ≤ (k + 1) * N := Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨q, hq, hqcol⟩ := upper_central_exists_column hσ γ (a := (k * N : ℕ))
      (by rw [hu]; positivity) (by rw [hv]; exact_mod_cast hle)
    have hl := ih hpos (fun l hl => hpiece l (hl.trans (Nat.lt_succ_self _)))
      (γ.takeUntil q hq) hqcol (fun z hz => hγ z (γ.support_takeUntil_subset_support hq hz))
    have hr := hpiece k (Nat.lt_succ_self _) (γ.dropUntil q hq) hqcol hv
      (fun z hz => hγ z (γ.support_dropUntil_subset_support hq hz))
    have hav := upper_central_convex_combine hH k hpos (Y q - Y u) (Y v - Y q)
    rw [show Y q - Y u + (Y v - Y q) = Y v - Y u by ring] at hav
    rw [upper_central_reduced_split μ t p Q ω γ hq, Nat.cast_succ]
    nlinarith only [hl, hr, hav]

end FPPCurvature
