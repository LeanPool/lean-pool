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
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import Mathlib.Analysis.Convex.Function
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

/-! Convex averaging over the pieces of a free walk between equally spaced columns. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Set SimpleGraph

private theorem sc_central_exists_column {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    {a : ℤ} (hu : u.1 ≤ a) (hv : a ≤ v.1) :
    ∃ q ∈ γ.support, q.1 = a := by
  induction γ with
  | nil => exact ⟨_, by simp, le_antisymm hu hv⟩
  | @cons u w v huw p ih =>
    by_cases h : u.1 = a
    · exact ⟨u, by simp, h⟩
    · have ha := (latticeGraph_adj_iff u w).mp huw
      have hw : w.1 ≤ a := by
        have h₁ := neg_abs_le (u.1 - w.1)
        have h₂ := abs_nonneg (vtxY u - vtxY w)
        omega
      obtain ⟨q, hq, hqa⟩ := ih hw hv
      exact ⟨q, by simp [hq], hqa⟩

private theorem sc_central_reduced_split (c : ScStripFrame) (μ : PtNorm 1) (ω : Config 1)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) {q : Vertex 1} (hq : q ∈ γ.support) :
    c.reduced μ u v (walkCost ω γ : ℝ) =
      c.reduced μ u q (walkCost ω (γ.takeUntil q hq) : ℝ) +
      c.reduced μ q v (walkCost ω (γ.dropUntil q hq) : ℝ) := by
  have hc : walkCost ω (γ.takeUntil q hq) + walkCost ω (γ.dropUntil q hq) = walkCost ω γ := by
    rw [← walkCost_append, Walk.take_spec]
  rw [← hc, NNReal.coe_add]
  simp only [ScStripFrame.reduced, scCell_linear_sub]
  rw [← add_div]
  congr 1
  ring

private theorem sc_central_convex_combine {H : ℝ → ℝ} (hH : ConvexOn ℝ univ H)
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
theorem sc_central_walk_average (c : ScStripFrame) (μ : PtNorm 1) (ω : Config 1)
    (N : ℕ) (H : ℝ → ℝ) (hH : ConvexOn ℝ univ H) (Y : Vertex 1 → ℝ)
    (E : ℝ) (B : Vertex 1 → Prop) (k : ℕ) (hk : 0 < k)
    (hpiece : ∀ l < k, ∀ {u v : Vertex 1} (p : (latticeGraph 1).Walk u v),
      u.1 = (l * N : ℕ) → v.1 = ((l + 1) * N : ℕ) → (∀ q ∈ p.support, B q) →
      H (Y v - Y u) - E ≤ c.reduced μ u v (walkCost ω p : ℝ))
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) (hu : u.1 = 0)
    (hv : v.1 = (k * N : ℕ)) (hγ : ∀ q ∈ γ.support, B q) :
    (k : ℝ) * (H ((Y v - Y u) / k) - E) ≤ c.reduced μ u v (walkCost ω γ : ℝ) := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      simpa using hpiece 0 (by omega) γ (by simpa using hu) hv hγ
    have hpos : 0 < k := Nat.pos_of_ne_zero h0
    have hle : (k * N : ℕ) ≤ (k + 1) * N := Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨q, hq, hqcol⟩ := sc_central_exists_column γ (a := (k * N : ℕ))
      (by rw [hu]; positivity) (by rw [hv]; exact_mod_cast hle)
    have hl := ih hpos (fun l hl => hpiece l (hl.trans (Nat.lt_succ_self _)))
      (γ.takeUntil q hq) hqcol (fun z hz => hγ z (γ.support_takeUntil_subset_support hq hz))
    have hr := hpiece k (Nat.lt_succ_self _) (γ.dropUntil q hq) hqcol hv
      (fun z hz => hγ z (γ.support_dropUntil_subset_support hq hz))
    have hav := sc_central_convex_combine hH k hpos (Y q - Y u) (Y v - Y q)
    rw [show Y q - Y u + (Y v - Y q) = Y v - Y u by ring] at hav
    rw [sc_central_reduced_split c μ ω γ hq, Nat.cast_succ]
    nlinarith only [hl, hr, hav]

end FPPLattice
