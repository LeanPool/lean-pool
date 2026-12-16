/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CoreEstimates
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CoreSupport
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Compactness estimates on the three ordinary pieces of the original option core. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Apply the small-budget lower estimate to each ordinary core piece, then use the larger
compactness budget to control motion on all three. The option's displacements are accounted
for separately at the two joins. -/
theorem restore_old_core_controls {L d m : ℕ} (μ : PtNorm 1) (t r h εv : ℝ)
    (o : Site) (ω : Config 1) {κ : OptionKind} (W : OptionWalk L d m o.1 κ)
    (b₁ a₂ : ℕ) {i j : ℤ} (hpre : IsLayeredWalk L i o.1 (W.pre.drop b₁))
    (hpost : IsLayeredWalk L ((o.1 : ℤ) + 1) j (W.post.take a₂))
    (hb₁ : b₁ ≤ W.pre.length) (hLr : 0 ≤ (L : ℝ) / r) (hLh : (L : ℝ) / r ≤ h)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (he : 0 ≤ εv) (he₁ : εv ≤ 1)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hQ : 0 ≤ scaleR μ r t)
    {C₂ B B' A A' T : ℝ} (hB : 2 ≤ B) (hC₂B : C₂ ≤ B) (hBB' : B ≤ B') (hT : T + 2 * A ≤ B')
    (hA' : 0 ≤ A') :
    let O := siteVertex L d o
    let U := scaledU O r
    let Y := scaledY μ t O r
    let Q := scaleR μ r t
    let δ := h + εv + (L : ℝ) / r
    let v := 2 * h + εv
    let E := A' * ((2 : ℝ) ^ (1 / 20 : ℝ) * δ ^ (1 / 20 : ℝ))
    (-1 / 2 - εv ≤ U (W.pre.getVert b₁) ∧ U (W.pre.getVert b₁) ≤ -1 / 2) →
    (1 / 2 ≤ U (W.post.getVert a₂) ∧ U (W.post.getVert a₂) ≤ 1 / 2 + εv) →
    (∀ n : ℕ, b₁ ≤ n → n ≤ W.pre.length → |Y (W.pre.getVert n)| ≤ C₂) →
    (∀ x ∈ W.mid.support, |Y x| ≤ C₂) →
    (∀ n : ℕ, n ≤ a₂ → |Y (W.post.getVert n)| ≤ C₂) →
    kernelCost μ t ω (W.pre.drop b₁) + kernelCost μ t ω W.mid +
      kernelCost μ t ω (W.post.take a₂) ≤ T * Q →
    (∀ (a b : ℤ) (x y : Vertex 1) (p : (latticeGraph 1).Walk x y), IsLayeredWalk L a b p →
      (|U x| ≤ B ∧ |Y x| ≤ B) → (|U y| ≤ B ∧ |Y y| ≤ B) →
      -(A * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p) →
    (∀ (a b : ℤ) (x y : Vertex 1) (p : (latticeGraph 1).Walk x y), IsLayeredWalk L a b p →
      (|U x| ≤ B' ∧ |Y x| ≤ B') → (|U y| ≤ B' ∧ |Y y| ≤ B') →
      reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ B' * Q →
      ∀ i j : ℕ, i ≤ p.length → j ≤ p.length →
        |U (p.getVert j) - U (p.getVert i)| ≤ v →
        |Y (p.getVert j) - Y (p.getVert i)| ≤ A' * (v + (L : ℝ) / r) ^ (1 / 20 : ℝ)) →
    (∀ x ∈ (W.pre.drop b₁).support, ∀ y ∈ (W.pre.drop b₁).support, |U y - U x| ≤ v →
      |Y y - Y x| ≤ E) ∧
    (∀ x ∈ W.mid.support, ∀ y ∈ W.mid.support, |U y - U x| ≤ v → |Y y - Y x| ≤ E) ∧
    (∀ x ∈ (W.post.take a₂).support, ∀ y ∈ (W.post.take a₂).support, |U y - U x| ≤ v →
      |Y y - Y x| ≤ E) := by
  intro O U Y Q δ v E htimeL htimeR hyL hyM hyR hbudget hshort hmotion
  have hleft := restore_drop_support_height W.pre b₁ hb₁ Y C₂ hyL
  have hright := restore_take_support_height W.post a₂ Y C₂ hyR
  have hcenter (w : ℤ) : U (cutSite L o.1 w) = 0 := by
    change scaledU (siteVertex L d o) r (cutSite L o.1 w) = _
    rw [sep_scaledU_cutSite, sub_self, Int.cast_zero, zero_mul, zero_div]
  have hnext (w : ℤ) : U (cutSite L ((o.1 : ℤ) + 1) w) = (L : ℝ) / r := by
    change scaledU (siteVertex L d o) r (cutSite L ((o.1 : ℤ) + 1) w) = _
    rw [sep_scaledU_cutSite, show (o.1 : ℤ) + 1 - o.1 = 1 by omega, Int.cast_one, one_mul]
  have ht0 : |U (W.pre.getVert b₁)| ≤ B :=
    abs_le.mpr ⟨by linarith only [htimeL.1, he₁, hB], by linarith only [htimeL.2, hB]⟩
  have ht1 (w : ℤ) : |U (cutSite L o.1 w)| ≤ B := by rw [hcenter, abs_zero]; linarith only [hB]
  have ht2 (w : ℤ) : |U (cutSite L ((o.1 : ℤ) + 1) w)| ≤ B := by
    rw [hnext, abs_of_nonneg hLr]
    linarith only [hLh, hh₁, hB]
  have ht3 : |U (W.post.getVert a₂)| ≤ B :=
    abs_le.mpr ⟨by linarith only [htimeR.1, hB], by linarith only [htimeR.2, he₁, hB]⟩
  have h₀ : |U (W.pre.getVert b₁)| ≤ B ∧ |Y (W.pre.getVert b₁)| ≤ B := ⟨ht0, (hleft _
  (Walk.start_mem_support _)).trans hC₂B⟩
  have h₁ : |U (cutSite L o.1 W.y₁)| ≤ B ∧ |Y (cutSite L o.1 W.y₁)| ≤ B := ⟨ht1 W.y₁, (hleft _
  (Walk.end_mem_support _)).trans hC₂B⟩
  have h₂ : |U (cutSite L o.1 (W.y₁ - boolShift d κ.dispCut))| ≤ B ∧ |Y (cutSite L o.1 (W.y₁ -
  boolShift d κ.dispCut))| ≤ B := ⟨ht1 (W.y₁ - boolShift d κ.dispCut), (hyM _
  (Walk.start_mem_support _)).trans hC₂B⟩
  have h₃ : |U (cutSite L ((o.1 : ℤ) + 1) W.y₂)| ≤ B ∧ |Y (cutSite L ((o.1 : ℤ) + 1) W.y₂)| ≤ B :=
  ⟨ht2 W.y₂, (hyM _ (Walk.end_mem_support _)).trans hC₂B⟩
  have h₄ : |U (cutSite L ((o.1 : ℤ) + 1) (W.y₂ - boolShift d κ.dispNext))| ≤ B ∧ |Y (cutSite L
  ((o.1 : ℤ) + 1) (W.y₂ - boolShift d κ.dispNext))| ≤ B := ⟨ht2 (W.y₂ - boolShift d κ.dispNext),
  (hright _ (Walk.start_mem_support _)).trans hC₂B⟩
  have h₅ : |U (W.post.getVert a₂)| ≤ B ∧ |Y (W.post.getVert a₂)| ≤ B := ⟨ht3, (hright _
  (Walk.end_mem_support _)).trans hC₂B⟩
  obtain ⟨hp, hm, hq⟩ := restore_old_core_budgets μ t r B A T O ω htangent
    _ _ _ hpre W.mid_layered hpost h₀ h₁ h₂ h₃ h₄ h₅ hshort hbudget
  have hb (x : Vertex 1) (hx : |U x| ≤ B ∧ |Y x| ≤ B) : |U x| ≤ B' ∧ |Y x| ≤ B' :=
    ⟨hx.1.trans hBB', hx.2.trans hBB'⟩
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith only [hh, he, hLr]
  have hv : 0 ≤ v + (L : ℝ) / r := by dsimp [v]; linarith only [hh, he, hLr]
  have hvδ : v + (L : ℝ) / r ≤ 2 * δ := by dsimp [δ, v]; linarith only [he, hLr]
  have hTB := mul_le_mul_of_nonneg_right hT hQ
  exact ⟨fun x hx y hy ht => restore_short_motion_of_piece U Y _ hx hy hA' hδ hv hvδ ht
      (hmotion _ _ _ _ _ hpre (hb _ h₀) (hb _ h₁) (hp.trans hTB)),
    fun x hx y hy ht => restore_short_motion_of_piece U Y _ hx hy hA' hδ hv hvδ ht
      (hmotion _ _ _ _ _ W.mid_layered (hb _ h₂) (hb _ h₃) (hm.trans hTB)),
    fun x hx y hy ht => restore_short_motion_of_piece U Y _ hx hy hA' hδ hv hvδ ht
      (hmotion _ _ _ _ _ hpost (hb _ h₄) (hb _ h₅) (hq.trans hTB))⟩

end FPPCurvature
