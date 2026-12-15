/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Assembly
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Cuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.HoleObservables
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Observables

/-! Final walk, band and central data, and priced comparison from the local connector bounds. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Assemble the comparison and translate the band and center data into the restore statement. -/
theorem restore_assemble_key_comparison {L d m : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r h : ℝ) (hr : 0 ≤ r) (hh : h < 1 / 16)
    (pr : LayerProblem) (J : Cls) (o o' : Site) (ω : RSample) (π : Cls → FullWalk L pr.m)
    {κ : OptionKind} (W : OptionWalk L d m o.1 κ) {s : ℕ} (hs : 0 < s) (hso : s ≤ o.1)
    (hsr : h * r = (s : ℝ) * L) :
    let a := scaledCut L r o (-1 / 2)
    let b := scaledCut L r o (-7 / 16)
    let n := (o.1 : ℤ) - s
    let p := (o.1 : ℤ) + s
    let u := scaledCut L r o (1 / 8)
    let v := scaledCut L r o (7 / 16)
    let z := scaledCut L r o (1 / 2)
    let k : ℤ := (o'.1 : ℤ) - o.1
    let w : ℤ := (o'.2 - o.2) * d
    let U := scaledU (siteVertex L d o') r
    let Y := scaledY μ t (siteVertex L d o) r
    let Y' := scaledY μ t (siteVertex L d o') r
    0 ≤ a + k → a ≤ b → b ≤ n → p ≤ u → u ≤ v → v ≤ z → z + k ≤ pr.m →
    (π J).y₀ ∈ pr.grp J →
    levelMin μ t L pr J (primaryField ω) ≠ ⊥ →
    levelMin μ t L pr J (primaryField ω) ≠ ⊤ →
    ∀ {yb yn yp ys yu yv : ℤ},
    ∀ (left : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L n yn))
      (right : (latticeGraph 1).Walk (cutSite L u yu) (cutSite L v yv))
      (first : (latticeGraph 1).Walk (cutSite L (a + k) (walkCutHeight L (a + k) (π J).walk))
        (cutSite L (b + k) (yb + w)))
      (crossing : (latticeGraph 1).Walk (cutSite L (n + k) (yn + w)) (cutSite L (p + k) ys))
      (adjust : (latticeGraph 1).Walk (cutSite L (p + k) ys) (cutSite L (u + k) (yu + w)))
      (last : (latticeGraph 1).Walk (cutSite L (v + k) (yv + w))
        (cutSite L (z + k) (walkCutHeight L (z + k) (π .A).walk))),
    IsLayeredWalk L b n left → IsLayeredWalk L u v right →
    IsLayeredWalk L (a + k) (b + k) first → IsLayeredWalk L (n + k) (p + k) crossing →
    IsLayeredWalk L (p + k) (u + k) adjust → IsLayeredWalk L (v + k) (z + k) last →
    (∀ x, b ≤ layerOf L x → layerOf L x < n →
      (x ∈ walkEdgeSet W.pre ↔ x ∈ walkEdgeSet left)) →
    (∀ x, u ≤ layerOf L x → layerOf L x < v →
      (x ∈ walkEdgeSet W.post ↔ x ∈ walkEdgeSet right)) →
    walkCutHeight L n W.pre = yn → walkCutHeight L p W.post = yp →
    ∀ (D Me V oldCore gain penalty errOuter errCore err E₁ E₂ E : ℝ),
    (∀ x ∈ (π J).walk.support, |U x| ≤ 8 → |Y' x| ≤ D) →
    (∀ x ∈ (π .A).walk.support, |U x| ≤ 8 → |Y' x| ≤ D) →
    (∀ x, x ∈ first.support ∨ x ∈ (restoreShiftWalk k w left).support ∨
      x ∈ crossing.support ∨ x ∈ adjust.support ∨ x ∈ (restoreShiftWalk k w right).support ∨
      x ∈ last.support → |Y' x| ≤ D) →
    |Y' (cutPoint L o'.1 crossing) - Y' (cutSite L (n + k) (yn + w))| ≤ E₁ →
    |Y (cutSite L p yp) - Y (cutSite L n yn)| ≤ E₂ → 0 ≤ E₂ → E₁ + E₂ ≤ E →
    kernelCost μ t (primaryField ω) first + kernelCost μ t (primaryField ω) (restoreShiftWalk k w
      left) +
      kernelCost μ t (primaryField ω) crossing + kernelCost μ t (primaryField ω) adjust +
      kernelCost μ t (primaryField ω) (restoreShiftWalk k w right) + kernelCost μ t (primaryField
        ω) last ≤
        oldCore + errCore →
    Me + penalty - (gain + errOuter) + witX μ t L pr o' ω π J (a + k) +
      witZ μ t L pr o' ω π .A (z + k) + oldCore ≤ V →
    errOuter + errCore ≤ err →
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
  intro a b n p u v z k w U Y Y' ha hab hbn hpu huv hvz hz hstart hbot htop
    yb yn yp ys yu yv left right first crossing adjust last hl hr' hf hc ha' hz'
    hbandL hbandR hheightL hheightR D Me V oldCore gain penalty errOuter errCore err E₁ E₂ E
    hJ hA hheight hm hgap hE₂ hEs hcost hV herr
  have hn : n + k = (o'.1 : ℤ) - s := by dsimp [n, k]; omega
  have hp : p + k = (o'.1 : ℤ) + s := by dsimp [p, k]; omega
  have hnc : n + k ≤ (o'.1 : ℤ) := by rw [hn]; omega
  have hcp : (o'.1 : ℤ) ≤ p + k := by rw [hp]; omega
  obtain ⟨R, hbl, hbr, hD, hRn, hRc, hval⟩ :=
    restore_assemble_full_walk hL μ t pr J o' ω π ha (add_le_add_left hab _) (add_le_add_left hbn _)
      hnc hcp (add_le_add_left hpu _) (add_le_add_left huv _) (add_le_add_left hvz _) hz hstart
        hbot htop
      first (restoreShiftWalk k w left) crossing adjust (restoreShiftWalk k w right) last
      hf ((restore_shiftWalk_layered hL k w left).mpr hl) hc ha'
      ((restore_shiftWalk_layered hL k w right).mpr hr') hz' U Y' D hJ hA hheight
      Me V oldCore gain penalty errOuter errCore hcost hV
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hno : scaledCut L r o (-h) = n := (restore_hole_floor_cuts hL₀ o hsr).2.1
  have hp' : (o.1 : ℤ) + 1 ≤ u :=
    (show (o.1 : ℤ) + 1 ≤ p by dsimp [p]; omega).trans hpu
  have hle : n ≤ o.1 := by dsimp [n]; omega
  have hbands := restore_band_membership_of_shift hL r h hr hh o o' W R hno
    left right hle hp' hbandL hbandR hbl hbr
  have hob := restore_hole_observables μ t r h o o' W R hL₀ hs hso hsr hheightL hheightR
    (hn ▸ hRn) hE₂ hEs (by rw [hRc]; exact hn ▸ hm) hgap
  exact ⟨R, hbands, hD, hob.1, hob.2, (add_le_add_right
    (EReal.coe_le_coe_iff.mpr (sub_le_sub_left herr _)) _).trans hval⟩

end FPPCurvature
