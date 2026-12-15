/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Connectors
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Rates

/-! Continuity of the cut minimum at the three fixed-length corrections. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Move the endpoints of a long piece. The new walk satisfies an absolute cost budget for
compactness and an error bound of order `δ ^ (1 / 400)` relative to the old piece. -/
theorem restore_correct_with_rate {L : ℕ} (μ : PtNorm 1) (t r : ℝ) (O : Vertex 1)
    (ω : Config 1) {a b y w y' w' : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hp : IsLayeredWalk L a b p) (hQ : 0 < scaleR μ r t)
    {A K δ v : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hLr : 0 ≤ (L : ℝ) / r) (hLδ : (L : ℝ) / r ≤ δ)
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) (hvδ : v ≤ K * δ ^ (1 / 20 : ℝ))
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    let Q := scaleR μ r t
    let Y := scaledY μ t O r
    let E := δ ^ (1 / 400 : ℝ)
    |Y (cutSite L a y') - Y (cutSite L a y)| ≤ v →
    |Y (cutSite L b w') - Y (cutSite L b w)| ≤ v →
    (∃ S : ℝ, cutReduced μ t L ω a b y w = (S : EReal)) →
    (∃ S' : ℝ, cutReduced μ t L ω a b y' w' = (S' : EReal) ∧ |S'| ≤ A * Q) →
    (∀ S S' : ℝ, cutReduced μ t L ω a b y w = (S : EReal) →
      cutReduced μ t L ω a b y' w' = (S' : EReal) →
      v ≤ 1 → |Y (cutSite L a y') - Y (cutSite L a y)| ≤ v →
      |Y (cutSite L b w') - Y (cutSite L b w)| ≤ v → |S' - S| ≤ A * (v + L / r) ^ (1 / 20 : ℝ) * Q)
      →
    ∃ q : (latticeGraph 1).Walk (cutSite L a y') (cutSite L b w'),
      IsLayeredWalk L a b q ∧
      kernelCost μ t ω q ≤ kernelCost μ t ω p + (A * (K + 1) ^ (1 / 20 : ℝ) + 1) * E * Q ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ (A + 1) * Q := by
  intro Q Y E hy hw ⟨S, hS⟩ ⟨S', hS', hS'B⟩ hcont
  have hE : 0 < E := Real.rpow_pos_of_pos hδ _
  have hE₁ : E ≤ 1 := Real.rpow_le_one hδ.le hδ₁ (by norm_num)
  have he := restore_endpoint_error_rate hδ.le hδ₁ hv hLr hLδ hK hvδ
  obtain ⟨q, hq, hc, hB⟩ := restore_correct_cut_endpoints μ t ω p hp
    (mul_pos hE hQ) hS hS' ((le_abs_self S').trans hS'B) (hcont S S' hS hS' hv₁ hy hw) htangent
  refine ⟨q, hq, hc.trans (add_le_add_right ?_ _), hB.trans ?_⟩
  · calc
      _ ≤ A * ((K + 1) ^ (1 / 20 : ℝ) * E) * Q + E * Q :=
        add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hA) hQ.le) _
      _ = _ := by ring
  · rw [add_mul, one_mul]
    exact add_le_add_right (mul_le_of_le_one_left hQ.le hE₁) _

end FPPCurvature
