/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.OriginalWindow
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks

/-! Compact endpoint estimates applied to both sides of a prescribed site (pl:4878–4882). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Two compact endpoint comparisons give a through-site competitor at the sum of their
continuity errors and the two approximation tolerances. -/
theorem splice_original_window_competitor {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t r B K : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (o : Vertex 1) (W : FullWalk L pr.m)
    {a c b : ℤ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ pr.m)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hy₀ : W.y₀ ∈ pr.grp J) (y : ℤ) {δ v : ℝ} (hδ : 0 < δ)
    (hv : v ≤ 1) (hQa : 1 / B ≤ ((c - a : ℤ) : ℝ) * L / r)
    (hQb : 1 / B ≤ ((b - c : ℤ) : ℝ) * L / r)
    (hnear : |scaledY μ t o r (cutSite L c y) -
      scaledY μ t o r (cutSite L c (walkCutHeight L c W.walk))| ≤ v) :
    let inside := fun x => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
    inside (cutSite L a (walkCutHeight L a W.walk)) →
    inside (cutSite L c (walkCutHeight L c W.walk)) →
    inside (cutSite L b (walkCutHeight L b W.walk)) →
    inside (cutSite L c y) →
    (∀ i j w z : ℤ, inside (cutSite L i w) → inside (cutSite L j z) →
      1 / B ≤ ((j - i : ℤ) : ℝ) * L / r →
      (∃ S : ℝ, cutReduced μ t L ω i j w z = (S : EReal) ∧ |S| ≤ K * scaleR μ r t) ∧
      ∀ w' z' : ℤ, inside (cutSite L i w') → inside (cutSite L j z') →
        ∀ v : ℝ, v ≤ 1 →
          |scaledY μ t o r (cutSite L i w') - scaledY μ t o r (cutSite L i w)| ≤ v →
          |scaledY μ t o r (cutSite L j z') - scaledY μ t o r (cutSite L j z)| ≤ v →
          ∀ S S' : ℝ, cutReduced μ t L ω i j w z = (S : EReal) →
            cutReduced μ t L ω i j w' z' = (S' : EReal) →
            |S' - S| ≤ K * (v + (L : ℝ) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) →
    ∃ V : FullWalk L pr.m, walkCutHeight L c V.walk = y ∧
      fullValue μ t L pr J ω V ≤ fullValue μ t L pr J ω W +
        ((2 * (K * (v + (L : ℝ) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) + 2 * δ : ℝ) : EReal) := by
  dsimp only
  intro hiA hiC hiB hiY hcompact
  let A := walkCutHeight L a W.walk
  let C := walkCutHeight L c W.walk
  let E := walkCutHeight L b W.walk
  let err := K * (v + (L : ℝ) / r) ^ (1 / 20 : ℝ) * scaleR μ r t
  obtain ⟨⟨SA, hSA, _⟩, hLA⟩ := hcompact a c A C hiA hiC hQa
  obtain ⟨⟨SB, hSB, _⟩, hLB⟩ := hcompact c b C E hiC hiB hQb
  obtain ⟨⟨TA, hTA, _⟩, _⟩ := hcompact a c A y hiA hiY hQa
  obtain ⟨⟨TB, hTB, _⟩, _⟩ := hcompact c b y E hiY hiB hQb
  have hnon := (abs_nonneg _).trans hnear
  have hz (u : ℝ) : |u - u| ≤ v := by simpa only [sub_self, abs_zero] using hnon
  have hA := (le_abs_self _).trans (hLA A y hiA hiY v hv (hz _) hnear SA TA hSA hTA)
  have hB := (le_abs_self _).trans (hLB y E hiY hiB v hv hnear (hz _) SB TB hSB hTB)
  exact splice_competitor_through_cut hL μ t pr J ω W ha hac hcb hb htangent hy₀ y hδ
    hSA hSB hTA hTB ((add_le_add hA hB).trans_eq (show err + err = 2 * err by ring))

end FPPCurvature
