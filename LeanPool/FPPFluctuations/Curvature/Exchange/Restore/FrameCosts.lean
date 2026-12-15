/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameEndpoints
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameGaps
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Unchanged
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith

/-! The two row joins and the unpriced option core are tested in the pasted field. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem restore_frame_mid_kernelCost {L : ℕ} {a : ℤ}
    (μ : PtNorm 1) (t : ℝ) (ω other : Config 1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a (a + 1) p) :
    kernelCost μ t (fun x => if layerOf L x = a then ω x else other x) p = kernelCost μ t ω p := by
  unfold kernelCost walkCost
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  obtain ⟨_, h₁, h₂⟩ := hp.1 x hx
  exact ite_eq_left (by omega)

/-- The box-free portions of a decomposed option agree in cost with their versions in the
pasted field. A short lower bound for that field gives the required floor on the row joins. -/
theorem restore_frame_pasted_costs
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem}
    {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) (hL : 1 ≤ k ^ 19) (hh : h ≤ 1) {s : ℤ}
    (hs : h * r = (s : ℝ) * (k ^ 19 : ℕ)) (n : ℕ) (hn : 0 < n)
    (hr : (r : ℝ) = 2 * n * (k ^ 19 : ℕ)) (κ : OptionKind)
    (W : OptionWalk (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m
      (pairSite o ō e).1 κ)
    (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (K B A : ℝ) (hK : 1 ≤ K) (hB : K + 1 ≤ B) (hB' : 2 ≤ B)
    (hεv : 0 ≤ εv) (hεv' : 2 * εv ≤ 1) (hεK : εv + (2 * K) * (2 * εv) ≤ 1) :
    let L := k ^ 19
    let d := respShift μ k t
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
    let X := siteVertex L d o
    let a := siteShift L d o ō
    let C := scaledBox t r (scaleW μ r t) 1 D X
    let H := scaledBox t r (scaleW μ r t) h D X
    let changed := assignment C a e f (completion H a z' ζ)
    let old := assignment C a e f z
    let modified := κ.field L t d oe.1 (primaryField changed) (auxField changed)
    let field : Config 1 := fun x => if layerOf L x = oe.1 then modified x
      else if (oe.1 : ℤ) - s ≤ layerOf L x ∧ layerOf L x < oe.1 + s
        then primaryField changed x else primaryField old x
    let U := scaledU (siteVertex L d oe) r
    let Y := scaledY μ t (siteVertex L d oe) r
    let E := A * (2 * εv + L / r) ^ (1 / 20 : ℝ) * scaleR μ r t
    IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField changed) W l
      a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
    |witY μ t L d pe oe r (πw e) (clsOf l) (scaledCut L r oe (-2))| ≤ K →
    |witY μ t L d pf of r (πw f) (clsOf l) (scaledCut L r of (-1 / 2))| ≤ K →
    |witY μ t L d pf of r (πw f) .A (scaledCut L r of (1 / 2))| ≤ K →
    |witY μ t L d pe oe r (πw e) .A (scaledCut L r oe 2)| ≤ K →
    (∀ a b : ℤ, ∀ x y : Vertex 1, ∀ p : (latticeGraph 1).Walk x y, IsLayeredWalk L a b p →
      |U x| ≤ B ∧ |Y x| ≤ B → |U y| ≤ B ∧ |Y y| ≤ B →
      |U y - U x| ≤ 2 * εv → -E ≤ reducedCost μ t (deriv (slopeCost μ) t) field p) →
    -(2 * E) ≤ segmentReduced μ t (primaryField changed) W.pre b₀ a₁ +
      segmentReduced μ t (primaryField changed) W.post b₂ a₃ ∧
    kernelCost μ t (primaryField changed) (W.pre.drop b₁) = kernelCost μ t field (W.pre.drop b₁) ∧
    kernelCost μ t modified W.mid = kernelCost μ t field W.mid ∧
    kernelCost μ t (primaryField changed) (W.post.take a₂) = kernelCost μ t field (W.post.take a₂)
    := by
  intro L d oe of pe pf X a C H changed old modified field U Y E hrows hy₁ hy₂ hy₃ hy₄ hshort
  have hbox (i : Fin 4) : edgesWithin L (box i) ⊆
      layerBand L (rowCut L r oe i) (rowCut L r oe i + rowLayers L r i) :=
    fun x hx => (hF.2.2.2.2.2.2.1 i x hx).1
  obtain ⟨hgl, hnl, hgr, hnr, hcl, hncl, hcr, hncr⟩ :=
    restore_frame_box_free hL hn hr μ t S Hs εv box _ _ _ _ _ _ _ _
      (primaryField changed) W l hbox hrows
  obtain ⟨hl₀, hl₁, hr₂, hr₃, _, _, _, _, hy₀, hy₁', hy₂', hy₃'⟩ :=
    restore_frame_endpoint_control hL hn hr μ t S Hs εv box _ _ _ _ _ _ _ _
      (primaryField changed) W l hrows K hK hy₁ hy₂ hy₃ hy₄
  have hpaste {x y : Vertex 1} {a b : ℤ}
      (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p)
      (hinterval : b ≤ oe.1 ∨ (oe.1 : ℤ) + 1 ≤ a)
      (hno : ∀ i, ¬ VisitsBox L (box i) p) :
      kernelCost μ t (primaryField changed) p = kernelCost μ t field p :=
    restore_ordinary_cost_eq_paste hF hL hh hs κ p hno fun x hx => by
      obtain ⟨hj, hlo, hhi⟩ := hp.1 x hx
      refine ⟨hj, ?_⟩
      change layerOf L ⟨x.edge, x.edge_mem⟩ ≠ (oe.1 : ℤ)
      rcases hinterval with h | h <;> omega
  have hy₀' : |Y (W.pre.getVert b₀)| ≤ B := by
    have hside : |sideHeight (clsOf l)| = 1 := by cases clsOf l <;> simp [sideHeight]
    linarith only [(show |Y (W.pre.getVert b₀)| ≤
        |Y (W.pre.getVert b₀) - sideHeight (clsOf l)| + 1 from by
          simpa only [sub_zero, hside] using abs_sub_le (Y (W.pre.getVert b₀)) (sideHeight (clsOf
          l)) 0),
      hy₀, hεK, mul_nonneg (by linarith only [hK] : 0 ≤ 2 * K) hεv, hK, hB]
  have hy₁'' : |Y (W.pre.getVert a₁)| ≤ B := by
    have hside : |sideHeight (clsOf l)| = 1 := by cases clsOf l <;> simp [sideHeight]
    have h := abs_sub_le (Y (W.pre.getVert a₁)) (sideHeight (clsOf l)) 0
    simp only [sub_zero, hside] at h
    linarith only [h, hy₁', hεK, hK, hB]
  have hlcost := hshort _ _ _ _ _ hgl
    ⟨abs_le.mpr ⟨by linarith only [hl₀.1, hεv', hB'], by linarith only [hl₀.2, hB']⟩, hy₀'⟩
    (by simpa only [Walk.drop_getVert, Nat.add_sub_of_le hrows.1] using
      (show |U (W.pre.getVert a₁)| ≤ B ∧ |Y (W.pre.getVert a₁)| ≤ B from
        ⟨abs_le.mpr ⟨by linarith only [hl₁.1, hB'], by linarith only [hl₁.2, hεv', hB']⟩, hy₁''⟩))
    (by rw [Walk.drop_getVert, Nat.add_sub_of_le hrows.1]
        exact abs_le.mpr ⟨by linarith only [hl₀.2, hl₁.1, hεv],
          by linarith only [hl₀.1, hl₁.2]⟩)
  have hrcost := hshort _ _ _ _ _ hgr
    ⟨abs_le.mpr ⟨by linarith only [hr₂.1, hεv', hB'], by linarith only [hr₂.2, hB']⟩,
      hy₂'.trans (hεK.trans (by linarith only [hB']))⟩
    (by simpa only [Walk.drop_getVert, Nat.add_sub_of_le hrows.2.1] using
      (show |U (W.post.getVert a₃)| ≤ B ∧ |Y (W.post.getVert a₃)| ≤ B from
        ⟨abs_le.mpr ⟨by linarith only [hr₃.1, hB'], by linarith only [hr₃.2, hεv', hB']⟩,
          by linarith only [hy₃', hεK, hB', mul_nonneg (by linarith only [hK] : 0 ≤ 2 * K) hεv]⟩))
    (by rw [Walk.drop_getVert, Nat.add_sub_of_le hrows.2.1]
        exact abs_le.mpr ⟨by linarith only [hr₂.2, hr₃.1, hεv],
          by linarith only [hr₂.1, hr₃.2]⟩)
  change IsLayeredWalk L ((oe.1 : ℤ) - 4 * n) ((oe.1 : ℤ) - n) _ at hgl
  change IsLayeredWalk L ((oe.1 : ℤ) + n) ((oe.1 : ℤ) + 4 * n) _ at hgr
  have hlEq := hpaste _ hgl (Or.inl (by omega)) hnl
  have hrEq := hpaste _ hgr (Or.inr (by omega)) hnr
  rw [← sep_kernelCost_eq_reducedCost μ t field _ htangent, ← hlEq,
    sep_kernelCost_eq_reducedCost μ t (primaryField changed) _ htangent,
    ← compact_segmentReduced_eq μ t (primaryField changed) W.pre hrows.1] at hlcost
  rw [← sep_kernelCost_eq_reducedCost μ t field _ htangent, ← hrEq,
    sep_kernelCost_eq_reducedCost μ t (primaryField changed) _ htangent,
    ← compact_segmentReduced_eq μ t (primaryField changed) W.post hrows.2.1] at hrcost
  exact ⟨by linarith only [hlcost, hrcost], hpaste _ hcl (Or.inl le_rfl) hncl,
    (restore_frame_mid_kernelCost μ t modified _ W.mid W.mid_layered).symm,
    hpaste _ hcr (Or.inr le_rfl) hncr⟩

end FPPCurvature
