/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.RowTransfer
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.ChannelData

/-! Assemble the row prescriptions and confinement into the deterministic exchange frame. -/

public section

open Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Transport the four prescribed crossings together from aligned coordinates to an assignment's
physical coordinates. -/
theorem yMain_rows_at_site (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (hL : 0 < L)
    (o ō : Site) (S : Fin 4 → ℝ) (Hs εv : ℝ) (box : Fin 4 → Set (Vertex 1))
    (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ) (e : Bool) (ω : Config 1)
    (hp : RowsPrescribed μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄
      (fun x => ω (yMainAligned (siteShift L d o ō) e (WeightKind.primary, x)).2.2)) :
    RowsPrescribed μ t r L d (pairSite o ō e) S Hs εv
      (fun i => yMainSiteBox (siteShift L d o ō) e (box i)) y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω := by
  apply (yMain_rows_iff μ t r L d (pairSite o ō e) S Hs εv _ y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω).mpr
  intro i
  exact yMain_prescribes_at_site μ t r (rowLength i) (S i) Hs εv L d hL o ō i e _ _
    (box i) ω ((yMain_rows_iff μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ _).mp hp i)

/-- The aligned row prescriptions imply the full frame, including support of the changes read by
the completed assignment. -/
theorem yMain_frame_of_aligned_rows (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h Dc : ℝ) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (r : ℕ) (o ō : Site) (B : Fin 4 → Bool → Set (Vertex 1))
    (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
    (z z' ζ : PairSample) (e f : Bool) (hk : 0 < k) (s : ℕ) (hr : r = 2 * s * k ^ 19)
    (hW : 1 ≤ scaleW μ r t) (hD : Dc + 3 ≤ D)
    (hB : ∀ i g, edgesWithin (k ^ 19) (B i g) ⊆ channelRegion μ t r (k ^ 19) (rowCut (k ^ 19) r o i)
      (rowLayers (k ^ 19) r i) (rowBase t (k ^ 19) (respShift μ k t) r o i) Dc)
    (hin : MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z)
    (hw : ∀ g, IsApproachWitness μ t (k ^ 19) (respShift μ k t)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g) (pairSite o ō g)
      (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
      (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) (sampleOf g z) (πw g))
    (hdec : ∀ c, z' c ≤ z c)
    (hchange : ∀ g x, (∀ i, x ∉ edgesWithin (k ^ 19) (B i g)) →
      z' (yMainAligned (siteShift (k ^ 19) (respShift μ k t) o ō) g (WeightKind.primary, x)) =
        z (yMainAligned (siteShift (k ^ 19) (respShift μ k t) o ō) g (WeightKind.primary, x)))
    (hout : ∀ c, c ∉ pairRegion
        (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) → z' c = z c) :
    let L := k ^ 19
    let d := respShift μ k t
    let a := siteShift L d o ō
    let o₀ := siteVertex L d o
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let y := completion (scaledBox t r (scaleW μ r t) h D o₀) a z' ζ
    let W := assignment (scaledBox t r (scaleW μ r t) 1 D o₀) a e f y
    let box (i : Fin 4) := B i (if yMainInner i then f else e)
    AdmissibleCompletion μ t k h₀ pr c₁ uStar ε Cε lam Z D h r o ō y →
    RowsPrescribed μ t r L d o S Hs εv box
      (fun J => witY μ t L d pe oe r (πw e) J (scaledCut L r oe (-2)))
      (fun J => witX μ t L pe oe (sampleOf e z) (πw e) J (scaledCut L r oe (-2)))
      (fun J => witY μ t L d pf of r (πw f) J (scaledCut L r of (-1 / 2)))
      (fun J => witX μ t L pf of (sampleOf f z) (πw f) J (scaledCut L r of (-1 / 2)))
      (witY μ t L d pf of r (πw f) .A (scaledCut L r of (1 / 2)))
      (witZ μ t L pf of (sampleOf f z) (πw f) .A (scaledCut L r of (1 / 2)))
      (witY μ t L d pe oe r (πw e) .A (scaledCut L r oe 2))
      (witZ μ t L pe oe (sampleOf e z) (πw e) .A (scaledCut L r oe 2))
      (fun x => primaryField W (yMainAligned a e (WeightKind.primary, x)).2.2) →
    MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      (fun i => yMainSiteBox a e (box i)) r o ō πw z z' ζ e f := by
  intro L d a o₀ pe pf oe of y W box hcomp hp
  have hL : 0 < L := pow_pos hk _
  have hr' : (r : ℝ) = 2 * (s : ℝ) * L := by
    change (r : ℝ) = 2 * (s : ℝ) * (k ^ 19 : ℕ)
    exact_mod_cast hr
  have hsupp (i : Fin 4) (g : Bool) :
      edgesWithin L (B i g) ⊆ channelRegion μ t (2 * s * L) L (rowCut L (2 * s * L) o i)
        (rowLayers L (2 * s * L) i) (rowBase t L d (2 * s * L) o i) Dc := by
    rw [← hr']
    exact hB i g
  have hW' : 1 ≤ scaleW μ (2 * s * L) t := hr' ▸ hW
  have hside (i : Fin 4) (g : Bool) (x : Edge 1) (hx : x ∈ edgesWithin L (B i g)) :
      ((WeightKind.primary, x) ∈ scaledBox t r (scaleW μ r t) 1 D o₀ ↔ yMainInner i = true) := by
    rw [hr']
    exact yMain_channel_mem_swap hL s d o μ t Dc D i hW' hD (hsupp i g hx)
  refine ⟨hin, hw, hout, hdec, hcomp, ?_, ?_, ?_⟩
  · exact yMain_rows_at_site μ t r L d hL o ō S Hs εv box _ _ _ _ _ _ _ _ e
      (primaryField W) hp
  · intro i x hx
    change x ∈ layerBand L (rowCut L r oe i) (rowCut L r oe i + rowLayers L r i) ∧
      |relHeight t (siteVertex L d oe) (edgeMidpoint x)| < (D - 1) * scaleW μ r t
    rw [hr']
    exact yMain_box_at_site μ t Dc D L s d hL o ō i e (box i) hW' hD
      (hsupp i (if yMainInner i then f else e)) x hx
  · intro x hx
    exact yMain_assignment_confined L d hL o ō _ _ B e f z z' ζ hside hchange x hx

end FPPCurvature
