/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
import Mathlib.Tactic.Linarith

/-! Midpoint regions for the two-sample exchange and their nesting (pl:4628–4641, fig:nested). -/

@[expose] public section

open Set

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The transverse coordinate `P(v − o) = (v₂ − o₂) − t (v₁ − o₁)` of a real point `v` relative to
the site `o` (pl:2245, pl:4630). -/
def relHeight (t : ℝ) (o : Vertex 1) (v : ℝ × ℝ) : ℝ :=
  (v.2 - (o.2 0 : ℝ)) - t * (v.1 - (o.1 : ℝ))

/-- The scaled box `{|u| ≤ a, |y| ≤ D}` about the site `o` at radius `r` and transverse scale `W`
(pl:4630–4640): coordinates (of every kind) whose edge midpoint `v` has `|v₁ − o₁| ≤ a r` and
`|P(v − o)| ≤ D W`. `𝒞_r = scaledBox t r W_r 1 D o`, `ℋ_r = scaledBox t r W_r h D o`. -/
def scaledBox (t r W a D : ℝ) (o : Vertex 1) : Set RCoord :=
  {c | |(edgeMidpoint c.2).1 - (o.1 : ℝ)| ≤ a * r ∧ |relHeight t o (edgeMidpoint c.2)| ≤ D * W}

/-- The primary coordinates of the time slab `{u₁ ≤ u ≤ u₂, |y| < D'}` about `o` (pl:4694, pl:4700).
-/
def primarySlab (t r W u₁ u₂ D' : ℝ) (o : Vertex 1) : Set RCoord :=
  {c | c.1 = .primary ∧ u₁ * r ≤ (edgeMidpoint c.2).1 - (o.1 : ℝ) ∧
    (edgeMidpoint c.2).1 - (o.1 : ℝ) ≤ u₂ * r ∧ |relHeight t o (edgeMidpoint c.2)| < D' * W}

/-- The region of the change `T_r` (y:four, pl:4694; pl:4700 "changes only primary weights in
`|y| < D − 1`"): the four intervals `[−2,−1], [−1,−1/2], [1/2,1], [1,2]`. -/
noncomputable def changeRegion (t r W D : ℝ) (o : Vertex 1) : Set RCoord :=
  primarySlab t r W (-2) (-1) (D - 1) o ∪ primarySlab t r W (-1) (-1 / 2) (D - 1) o ∪
    primarySlab t r W (1 / 2) 1 (D - 1) o ∪ primarySlab t r W 1 2 (D - 1) o

/-- The windows `𝒲_± = {u = ±h, |y| ≤ b}` (pl:4639), as sites on the cut `o₁ + s·hr`, `s = ±1`
(dyadic times are cuts, pl:4641). -/
def windowSites (t r W h b : ℝ) (o : Vertex 1) (s : ℤ) : Set (Vertex 1) :=
  {v | (v.1 : ℝ) - (o.1 : ℝ) = s * (h * r) ∧
    |relHeight t o ((v.1 : ℝ), (v.2 0 : ℝ))| ≤ b * W}

private theorem changeRegion_midpoint_bounds {t r W D : ℝ} {o : Vertex 1} {c : RCoord}
    (hc : c ∈ changeRegion t r W D o) :
    let u := (edgeMidpoint c.2).1 - (o.1 : ℝ)
    |u| ≤ 2 * r ∧ r / 2 ≤ |u| ∧ |relHeight t o (edgeMidpoint c.2)| < (D - 1) * W := by
  dsimp only
  simp only [changeRegion, mem_union, primarySlab, mem_ofPred_eq] at hc
  rcases hc with ((hc | hc) | hc) | hc
  all_goals
    obtain ⟨_, hlo, hhi, hy⟩ := hc
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, hy⟩
    rw [le_abs]
    first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

/-- Geometry of the nested regions (Figure fig:nested, pl:4993, pl:5065). -/
theorem scaledBox_subset_scaledBox {t r r' W W' a a' D D' : ℝ} {o : Vertex 1}
    (hr : a * r ≤ a' * r') (hW : D * W ≤ D' * W') :
    scaledBox t r W a D o ⊆ scaledBox t r' W' a' D' o := by
  intro c hc
  exact ⟨hc.1.trans hr, hc.2.trans hW⟩

theorem changeRegion_subset_scaledBox {t r s W W' h D : ℝ} {o : Vertex 1} (hD : 1 ≤ D)
    (hr : 2 * r ≤ h * s) (hW : W ≤ W') (hW0 : 0 ≤ W) :
    changeRegion t r W D o ⊆ scaledBox t s W' h D o := by
  intro c hc
  obtain ⟨hu, _, hy⟩ := changeRegion_midpoint_bounds hc
  refine ⟨hu.trans hr, hy.le.trans ?_⟩
  calc
    (D - 1) * W ≤ D * W := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hW0
    _ ≤ D * W' := mul_le_mul_of_nonneg_left hW (zero_le_one.trans hD)

theorem disjoint_changeRegion_scaledBox {t r W h D : ℝ} {o : Vertex 1} (hh : h < 1 / 2)
    (hr : 0 < r) : Disjoint (changeRegion t r W D o) (scaledBox t r W h D o) := by
  refine Set.disjoint_left.mpr fun c hc hb => ?_
  have hmid := (changeRegion_midpoint_bounds hc).2.1
  have hcut : h * r < r / 2 := by
    calc
      h * r < (1 / 2) * r := mul_lt_mul_of_pos_right hh hr
      _ = r / 2 := by ring
  exact (not_lt_of_ge (hmid.trans hb.1)) hcut

end FPPCurvature
