/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Comparison
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Splice
import Mathlib.Tactic.Linarith

/-! A restored connector preserves the retained edges and both central observables when attached
to the original witnesses. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Assemble the translated band pieces, the short crossing and the three corrections, then use
the original witnesses to make an ordinary full walk and compare its priced value. -/
theorem restore_assemble_full_walk {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls) (o : Site)
    (ω : RSample) (π : Cls → FullWalk L pr.m) {a b n c p d u v : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) (hnc : n ≤ c) (hcp : c ≤ p)
    (hpd : p ≤ d) (hdu : d ≤ u) (huv : u ≤ v) (hv : v ≤ pr.m)
    (hstart : (π J).y₀ ∈ pr.grp J)
    (hbot : levelMin μ t L pr J (primaryField ω) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    {yb yn yp yd yu : ℤ}
    (first : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a (π J).walk)) (cutSite L b yb))
    (left : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L n yn))
    (crossing : (latticeGraph 1).Walk (cutSite L n yn) (cutSite L p yp))
    (adjust : (latticeGraph 1).Walk (cutSite L p yp) (cutSite L d yd))
    (right : (latticeGraph 1).Walk (cutSite L d yd) (cutSite L u yu))
    (last : (latticeGraph 1).Walk (cutSite L u yu) (cutSite L v (walkCutHeight L v (π .A).walk)))
    (hfirst : IsLayeredWalk L a b first) (hleft : IsLayeredWalk L b n left)
    (hcrossing : IsLayeredWalk L n p crossing) (hadjust : IsLayeredWalk L p d adjust)
    (hright : IsLayeredWalk L d u right) (hlast : IsLayeredWalk L u v last)
    (U Y : Vertex 1 → ℝ) (D : ℝ)
    (hJ : ∀ x ∈ (π J).walk.support, |U x| ≤ 8 → |Y x| ≤ D)
    (hA : ∀ x ∈ (π .A).walk.support, |U x| ≤ 8 → |Y x| ≤ D)
    (hheight : ∀ x, x ∈ first.support ∨ x ∈ left.support ∨ x ∈ crossing.support ∨
      x ∈ adjust.support ∨ x ∈ right.support ∨ x ∈ last.support → |Y x| ≤ D)
    (Me V oldCore gain penalty errOuter errCore : ℝ)
    (hcost : kernelCost μ t (primaryField ω) first + kernelCost μ t (primaryField ω) left +
      kernelCost μ t (primaryField ω) crossing + kernelCost μ t (primaryField ω) adjust +
      kernelCost μ t (primaryField ω) right + kernelCost μ t (primaryField ω) last ≤ oldCore +
      errCore)
    (hV : Me + penalty - (gain + errOuter) + witX μ t L pr o ω π J a +
      witZ μ t L pr o ω π .A v + oldCore ≤ V) :
    ∃ R : FullWalk L pr.m,
      (∀ x, b ≤ layerOf L x → layerOf L x < n →
        (x ∈ walkEdgeSet R.walk ↔ x ∈ walkEdgeSet left)) ∧
      (∀ x, d ≤ layerOf L x → layerOf L x < u →
        (x ∈ walkEdgeSet R.walk ↔ x ∈ walkEdgeSet right)) ∧
      (∀ x ∈ R.walk.support, |U x| ≤ 8 → |Y x| ≤ D) ∧
      walkCutHeight L n R.walk = yn ∧
      cutPoint L c R.walk = cutPoint L c crossing ∧
      fullValue μ t L pr J (primaryField ω) R + (Me : EReal) +
        ((penalty - (errOuter + errCore) : ℝ) : EReal) ≤
          levelMin μ t L pr J (primaryField ω) + (V : EReal) + (gain : EReal) := by
  obtain ⟨q, hq, hs, hbl, hbr, hc, hn, hqcost⟩ :=
    restore_connector_splice hL μ t (primaryField ω) hab hbn (hnc.trans hcp) hpd hdu huv
      first left crossing adjust right last hfirst hleft hcrossing hadjust hright hlast
  obtain ⟨R, he, hR, hRn, hRc, hRV⟩ :=
    restore_comparison_of_core hL μ t pr J o ω π ha (hab.trans hbn) hnc
      (hcp.trans (hpd.trans (hdu.trans huv))) hv hstart hbot htop q hq U Y D hJ hA
      (fun x hx => hheight x (hs x hx)) Me V oldCore gain penalty errOuter errCore
      (hqcost ▸ hcost) hV
  refine ⟨R, ?_, ?_, hR, hRn.trans hn, hRc.trans (hc c hnc hcp), hRV⟩
  · intro x hb hn'
    exact (he x (hab.trans hb) (hn'.trans_le (hnc.trans (hcp.trans (hpd.trans (hdu.trans
    huv)))))).trans
      (hbl x hb hn')
  · intro x hd hu
    exact (he x ((hab.trans (hbn.trans (hnc.trans (hcp.trans hpd)))).trans hd) (hu.trans_le
    huv)).trans
      (hbr x hd hu)

end FPPCurvature
