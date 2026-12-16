/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.TrimmedOption

/-! The five retained walks and the data used to carry them across the annulus. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- The witness, correction, and hole cuts used in the assembly. -/
structure RestoreColumns where
  /-- Cut at scaled position `-1/2`, where the left trim begins. -/
  leftTrim : ℤ
  /-- Cut at scaled position `-7/16` used for the left correction. -/
  leftCorrection : ℤ
  /-- Left face of the hole in the original option coordinates. -/
  nearFace : ℤ
  /-- Right face of the hole in the original option coordinates. -/
  farFace : ℤ
  /-- Cut at scaled position `1/8` used for the right adjustment. -/
  rightAdjust : ℤ
  /-- Cut at scaled position `7/16` used for the right correction. -/
  rightCorrection : ℤ
  /-- Cut at scaled position `1/2`, where the right trim ends. -/
  rightTrim : ℤ

/-- The cuts in the option's coordinates, with the two hole faces at integer offset `σ`. -/
@[expose] noncomputable def restoreColumns (L : ℕ) (r : ℝ) (o : Site) (σ : ℤ) :
    RestoreColumns where
  leftTrim := scaledCut L r o (-1 / 2)
  leftCorrection := scaledCut L r o (-7 / 16)
  nearFace := (o.1 : ℤ) - σ
  farFace := (o.1 : ℤ) + σ
  rightAdjust := scaledCut L r o (1 / 8)
  rightCorrection := scaledCut L r o (7 / 16)
  rightTrim := scaledCut L r o (1 / 2)

/-- The five walks retained from the option outside the hole. Their endpoint heights index
the walks so adjacent pieces share a vertex by construction. -/
structure RestoreRetainedPieces (L : ℕ) (a b n p u v z : ℤ) where
  /-- Height at the initial cut `a`. -/
  ya : ℤ
  /-- Height at the join of the first and left pieces. -/
  yb : ℤ
  /-- Height reached at the near face `n`. -/
  yn : ℤ
  /-- Height where the adjustment begins at cut `p`. -/
  yp : ℤ
  /-- Height at the join of the adjustment and right pieces. -/
  yu : ℤ
  /-- Height at the join of the right and last pieces. -/
  yv : ℤ
  /-- Height at the final cut `z`. -/
  yz : ℤ
  /-- Retained walk from the first trim cut to the left correction cut. -/
  first : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb)
  /-- Retained walk that reaches the near face of the hole. -/
  left : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L n yn)
  /-- Walk from the far-side cut to the beginning of the right piece. -/
  adjust : (latticeGraph 1).Walk (cutSite L p yp) (cutSite L u yu)
  /-- Retained walk between the adjustment and the final correction. -/
  right : (latticeGraph 1).Walk (cutSite L u yu) (cutSite L v yv)
  /-- Retained walk ending at the final trim cut. -/
  last : (latticeGraph 1).Walk (cutSite L v yv) (cutSite L z yz)
  first_layered : IsLayeredWalk L a b first
  left_layered : IsLayeredWalk L b n left
  adjust_layered : IsLayeredWalk L p u adjust
  right_layered : IsLayeredWalk L u v right
  last_layered : IsLayeredWalk L v z last

/-- Read the retained walks and their estimates from the trim at the witness and hole cuts. -/
theorem restore_extract_retained_pieces {L d m : ℕ} (hL : 1 ≤ L) {o : Site}
    {r h : ℝ} (hr : 0 < r) (hh : h < 1 / 16) {s s₁₆ : ℕ} (hs : 0 < s)
    (hrs : r = 2 * s * L) (hr₁₆ : r = 16 * s₁₆ * L)
    {σ : ℤ} (hσ : 1 ≤ σ) (hσr : h * r = (σ : ℝ) * L)
    (μ : PtNorm 1) (t : ℝ) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (ω : Config 1) {κ : OptionKind} (W : OptionWalk L d m o.1 κ) (l : Fin 2)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hbox : ∀ i, edgesWithin L (box i) ⊆
      layerBand L (rowCut L r o i) (rowCut L r o i + rowLayers L r i))
    (hrows : IsRowDecomposition μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (K : ℝ) (hK : 1 ≤ K) (hy₁ : |y₁ (clsOf l)| ≤ K) (hy₂ : |y₂ (clsOf l)| ≤ K)
    (hy₃ : |y₃| ≤ K) (hy₄ : |y₄| ≤ K)
    (τ : Config 1) (htangent : ∀ x, kernelPrice μ t x = tangentLine μ t (deriv (slopeCost μ) t) x)
    {A A' B B' C₂ T : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hQ : 0 ≤ scaleR μ r t)
    (hW : 0 < scaleW μ r t) (hB : 2 ≤ B) (hC₂B : C₂ ≤ B) (hBB' : B ≤ B')
    (hT : T + 2 * A ≤ B') (hₕ : 0 ≤ h) (he : 0 ≤ εv) (hv₁ : 2 * h + εv ≤ 1)
    (hLh : (L : ℝ) / r ≤ h) :
    let O := siteVertex L d o
    let U := scaledU O r
    let Y := scaledY μ t O r
    let cuts := restoreColumns L r o σ
    let Q := scaleR μ r t
    let δ := h + εv + (L : ℝ) / r
    let gap := 2 * h + εv
    let power := (2 : ℝ) ^ (1 / 20 : ℝ) * δ ^ (1 / 20 : ℝ)
    let core := kernelCost μ t τ (W.pre.drop b₁) + kernelCost μ t τ W.mid +
      kernelCost μ t τ (W.post.take a₂)
    (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length → |Y (W.pre.getVert m)| ≤ C₂) →
    (∀ x ∈ W.mid.support, |Y x| ≤ C₂) → (∀ m : ℕ, m ≤ a₂ → |Y (W.post.getVert m)| ≤ C₂) →
    core ≤ T * Q →
    (∀ (i j : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i j q →
      (|U x| ≤ B ∧ |Y x| ≤ B) → (|U y| ≤ B ∧ |Y y| ≤ B) →
      -(A * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) τ q ∧
      (∀ w : ℝ, w ≤ 1 → |U y - U x| ≤ w →
      -(A * (w + (L : ℝ) / r) ^ (1 / 20 : ℝ) * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) τ q)) →
    (∀ (i j : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i j q →
      (|U x| ≤ B' ∧ |Y x| ≤ B') → (|U y| ≤ B' ∧ |Y y| ≤ B') →
      reducedCost μ t (deriv (slopeCost μ) t) τ q ≤ B' * Q →
      ∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |U (q.getVert j) - U (q.getVert i)| ≤ gap →
        |Y (q.getVert j) - Y (q.getVert i)| ≤ A' * (gap + (L : ℝ) / r) ^ (1 / 20 : ℝ)) →
    cuts.leftTrim ≤ cuts.leftCorrection ∧ cuts.leftCorrection ≤ cuts.nearFace ∧ cuts.nearFace ≤ o.1
    ∧ (o.1 : ℤ) + 1 ≤ cuts.farFace ∧ cuts.farFace ≤ cuts.rightAdjust ∧ cuts.rightAdjust ≤
    cuts.rightCorrection ∧ cuts.rightCorrection ≤ cuts.rightTrim ∧
    ∃ pieces : RestoreRetainedPieces L cuts.leftTrim cuts.leftCorrection cuts.nearFace cuts.farFace
    cuts.rightAdjust cuts.rightCorrection cuts.rightTrim,
    (∀ i, ¬ VisitsBox L (box i) pieces.first ∧ ¬ VisitsBox L (box i) pieces.left ∧ ¬ VisitsBox L
    (box i) pieces.adjust ∧
      ¬ VisitsBox L (box i) pieces.right ∧ ¬ VisitsBox L (box i) pieces.last) ∧
    (∀ x, x ∈ pieces.first.support ∨ x ∈ pieces.left.support ∨ x ∈ pieces.adjust.support ∨
      x ∈ pieces.right.support ∨ x ∈ pieces.last.support → |Y x| ≤ C₂) ∧
    (∀ x, cuts.leftCorrection ≤ layerOf L x → layerOf L x < cuts.nearFace →
      (x ∈ walkEdgeSet W.pre ↔ x ∈ walkEdgeSet pieces.left)) ∧
    (∀ x, cuts.rightAdjust ≤ layerOf L x → layerOf L x < cuts.rightCorrection →
      (x ∈ walkEdgeSet W.post ↔ x ∈ walkEdgeSet pieces.right)) ∧
    walkCutHeight L cuts.nearFace W.pre = pieces.yn ∧ walkCutHeight L cuts.farFace W.post =
    pieces.yp ∧
    |Y (cutSite L cuts.leftTrim pieces.ya) - y₂ (clsOf l)| ≤ A' * power + (εv + (2 * K) * (2 * εv))
    ∧
    |Y (cutSite L cuts.rightTrim pieces.yz) - y₃| ≤ A' * power + (εv + (2 * K) * (2 * εv)) ∧
    |Y (cutSite L cuts.farFace pieces.yp) - Y (cutSite L cuts.nearFace pieces.yn)| ≤ 3 * (A' *
    power) + 2 * (d / scaleW μ r t) ∧
    kernelCost μ t τ pieces.first + kernelCost μ t τ pieces.left + kernelCost μ t τ pieces.adjust +
      kernelCost μ t τ pieces.right + kernelCost μ t τ pieces.last ≤ core + 5 * (A * power * Q) :=
      by
  intro O U Y cuts Q δ gap power core hyL hyM hyR hcore hshort hmotion
  obtain ⟨hab, hbn, hni, hip, hpu, huv, hvz, ya, yb, yn, yp, yu, yv, yz,
    first, left, adjust, right, last, hf, hl, ha, hr', hz, hno, hstay, hbandL, hbandR,
    hcutL, hcutR, htrimL, htrimR, hhole, hcost⟩ :=
    restore_trimmed_option_core hL hr hh hs hrs hr₁₆ hσ hσr μ t S Hs εv box
      y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω W l hbox hrows K hK hy₁ hy₂ hy₃ hy₄
      τ htangent hA hA' hQ hW hB hC₂B hBB' hT hₕ he hv₁ hLh
      hyL hyM hyR hcore hshort hmotion
  exact ⟨hab, hbn, hni, hip, hpu, huv, hvz,
    ⟨ya, yb, yn, yp, yu, yv, yz, first, left, adjust, right, last, hf, hl, ha, hr', hz⟩,
    hno, hstay, hbandL, hbandR, hcutL, hcutR, htrimL, htrimR, hhole, hcost⟩

end FPPCurvature
