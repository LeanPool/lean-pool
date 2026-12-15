/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RetainedPieces
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.KeyAssembly
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.SpliceCost
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transfer

/-! Assemble the retained walks and the four replacements in the original sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Attach the witness ends and sum the trim and replacement allowances. -/
theorem restore_assemble_retained_comparison {L d m : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r h : ℝ) (hr : 0 ≤ r) (hh : h < 1 / 16)
    (pr : LayerProblem) (J : Cls) (o o' : Site) (ω : RSample) (π : Cls → FullWalk L pr.m)
    {κ : OptionKind} (W : OptionWalk L d m o.1 κ) {s : ℕ} (hs : 0 < s) (hso : s ≤ o.1)
    (hsr : h * r = (s : ℝ) * L) :
    let cuts := restoreColumns L r o s
    let k : ℤ := (o'.1 : ℤ) - o.1
    let w : ℤ := (o'.2 - o.2) * d
    let U := scaledU (siteVertex L d o') r
    let Y := scaledY μ t (siteVertex L d o) r
    let Y' := scaledY μ t (siteVertex L d o') r
    0 ≤ cuts.leftTrim + k → cuts.leftTrim ≤ cuts.leftCorrection → cuts.leftCorrection ≤
      cuts.nearFace → cuts.farFace ≤ cuts.rightAdjust → cuts.rightAdjust ≤ cuts.rightCorrection →
      cuts.rightCorrection ≤ cuts.rightTrim → cuts.rightTrim + k ≤ pr.m →
    (π J).y₀ ∈ pr.grp J →
    levelMin μ t L pr J (primaryField ω) ≠ ⊥ →
    levelMin μ t L pr J (primaryField ω) ≠ ⊤ →
    ∀ (pieces : RestoreRetainedPieces L cuts.leftTrim cuts.leftCorrection cuts.nearFace
      cuts.farFace cuts.rightAdjust cuts.rightCorrection cuts.rightTrim) (ys : ℤ),
    ∀ (first : (latticeGraph 1).Walk (cutSite L (cuts.leftTrim + k) (walkCutHeight L (cuts.leftTrim
      + k) (π J).walk))
        (cutSite L (cuts.leftCorrection + k) (pieces.yb + w)))
      (crossing : (latticeGraph 1).Walk (cutSite L (cuts.nearFace + k) (pieces.yn + w)) (cutSite L
        (cuts.farFace + k) ys))
      (adjust : (latticeGraph 1).Walk (cutSite L (cuts.farFace + k) ys) (cutSite L
        (cuts.rightAdjust + k) (pieces.yu + w)))
      (last : (latticeGraph 1).Walk (cutSite L (cuts.rightCorrection + k) (pieces.yv + w))
        (cutSite L (cuts.rightTrim + k) (walkCutHeight L (cuts.rightTrim + k) (π .A).walk))),
    IsLayeredWalk L (cuts.leftTrim + k) (cuts.leftCorrection + k) first → IsLayeredWalk L
      (cuts.nearFace + k) (cuts.farFace + k) crossing →
    IsLayeredWalk L (cuts.farFace + k) (cuts.rightAdjust + k) adjust → IsLayeredWalk L
      (cuts.rightCorrection + k) (cuts.rightTrim + k) last →
    (∀ x, cuts.leftCorrection ≤ layerOf L x → layerOf L x < cuts.nearFace →
      (x ∈ walkEdgeSet W.pre ↔ x ∈ walkEdgeSet pieces.left)) →
    (∀ x, cuts.rightAdjust ≤ layerOf L x → layerOf L x < cuts.rightCorrection →
      (x ∈ walkEdgeSet W.post ↔ x ∈ walkEdgeSet pieces.right)) →
    walkCutHeight L cuts.nearFace W.pre = pieces.yn → walkCutHeight L cuts.farFace W.post =
      pieces.yp →
    ∀ (D Me V oldCore gain penalty errOuter trimErr trimBudget repairErr err E₁ E₂ E C₂ A : ℝ)
      (field : Config 1),
    (∀ x ∈ (π J).walk.support, |U x| ≤ 8 → |Y' x| ≤ D) →
    (∀ x ∈ (π .A).walk.support, |U x| ≤ 8 → |Y' x| ≤ D) →
    (∀ x, x ∈ first.support ∨ x ∈ crossing.support ∨ x ∈ adjust.support ∨ x ∈ last.support →
      |Y' x| ≤ A) →
    (∀ x, x ∈ pieces.left.support ∨ x ∈ pieces.right.support → |Y x| ≤ C₂) →
    A ≤ D → C₂ ≤ D →
    |Y' (cutPoint L o'.1 crossing) - Y' (cutSite L (cuts.nearFace + k) (pieces.yn + w))| ≤ E₁ →
    |Y (cutSite L cuts.farFace pieces.yp) - Y (cutSite L cuts.nearFace pieces.yn)| ≤ E₂ → 0 ≤ E₂ →
      E₁ + E₂ ≤ E →
    kernelCost μ t field pieces.first + kernelCost μ t field pieces.left +
      kernelCost μ t field pieces.adjust + kernelCost μ t field pieces.right +
      kernelCost μ t field pieces.last ≤ oldCore + trimErr →
    trimErr ≤ trimBudget →
    kernelCost μ t (primaryField ω) (restoreShiftWalk k w pieces.left) = kernelCost μ t field
      pieces.left →
    kernelCost μ t (primaryField ω) (restoreShiftWalk k w pieces.right) = kernelCost μ t field
      pieces.right →
    kernelCost μ t (primaryField ω) first + kernelCost μ t (primaryField ω) crossing +
      kernelCost μ t (primaryField ω) adjust + kernelCost μ t (primaryField ω) last ≤
        kernelCost μ t field pieces.first + kernelCost μ t field pieces.adjust +
          kernelCost μ t field pieces.last + repairErr →
    Me + penalty - (gain + errOuter) + witX μ t L pr o' ω π J (cuts.leftTrim + k) +
      witZ μ t L pr o' ω π .A (cuts.rightTrim + k) + oldCore ≤ V →
    errOuter + (trimBudget + repairErr) ≤ err →
    ∃ R : FullWalk L pr.m,
      (∀ x : Edge 1, InBands L r o x →
        (x ∈ walkEdgeSet W.pre ∨ x ∈ walkEdgeSet W.post ↔
          edgeShift (siteShift L d o o') x ∈ walkEdgeSet R.walk)) ∧
      (∀ x ∈ R.walk.support, |U x| ≤ 8 → |Y' x| ≤ D) ∧
      walkCutHeight L ((o'.1 : ℤ) - ⌊h * r / L⌋₊) R.walk =
        W.cutHeight (o.1 - ⌊h * r / L⌋₊) + w ∧
      (∀ σ : ℤ, σ = 1 ∨ σ = -1 →
        |Y' (cutPoint L o'.1 R.walk) -
          Y (cutSite L ((o.1 : ℤ) + σ * ⌊h * r / L⌋₊)
            (W.cutHeight ((o.1 : ℤ) + σ * ⌊h * r / L⌋₊).toNat))| ≤ E) ∧
      fullValue μ t L pr J (primaryField ω) R + (Me : EReal) + ((penalty - err : ℝ) : EReal) ≤
        levelMin μ t L pr J (primaryField ω) + (V : EReal) + (gain : EReal) := by
  intro cuts k w U Y Y' ha hab hbn hpu huv hvz hz hstart hbot htop
    pieces ys first crossing adjust last hf hc ha' hz' hbandL hbandR hheightL hheightR
    D Me V oldCore gain penalty errOuter trimErr trimBudget repairErr err E₁ E₂ E C₂ A field
    hJ hA hnew hkeep hAD hC₂D hm hgap hE₂ hEs htrim hallow hleft hright hrepair hV herr
  have hleftD := restore_shiftWalk_height μ t r o o' pieces.left C₂ (fun x hx => hkeep x (Or.inl
    hx))
  have hrightD := restore_shiftWalk_height μ t r o o' pieces.right C₂ (fun x hx => hkeep x (Or.inr
    hx))
  refine restore_assemble_key_comparison hL μ t r h hr hh pr J o o' ω π W hs hso hsr
    ha hab hbn hpu huv hvz hz hstart hbot htop pieces.left pieces.right first crossing adjust last
    pieces.left_layered pieces.right_layered hf hc ha' hz' hbandL hbandR hheightL hheightR
    D Me V oldCore gain penalty errOuter (trimBudget + repairErr) err E₁ E₂ E hJ hA
    (fun x hx => ?_) hm hgap hE₂ hEs
    (restore_splice_cost_budget htrim hallow hleft hright hrepair) hV herr
  rcases hx with hx | hx | hx | hx | hx | hx
  · exact (hnew x (Or.inl hx)).trans hAD
  · exact (hleftD x hx).trans hC₂D
  · exact (hnew x (Or.inr (Or.inl hx))).trans hAD
  · exact (hnew x (Or.inr (Or.inr (Or.inl hx)))).trans hAD
  · exact (hrightD x hx).trans hC₂D
  · exact (hnew x (Or.inr (Or.inr (Or.inr hx)))).trans hAD

end FPPCurvature
