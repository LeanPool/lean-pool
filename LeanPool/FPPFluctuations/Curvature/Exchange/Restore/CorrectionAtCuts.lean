/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Correction
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutGeometry

/-! Compactness and continuity at the three fixed-length correction intervals. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Apply the cut-minimum and continuity tests to the endpoints of one correction, with the
required length expressed as a difference of scaled times. -/
theorem restore_connector_correction {L : ℕ} (μ : PtNorm 1) (t r : ℝ) (O : Vertex 1)
    (ω : Config 1) {a b y w y' w' : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hp : IsLayeredWalk L a b p) (hQ : 0 < scaleR μ r t)
    {A B K δ v : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hLr : 0 ≤ (L : ℝ) / r) (hLδ : (L : ℝ) / r ≤ δ)
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) (hvδ : v ≤ K * δ ^ (1 / 20 : ℝ))
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    let Q := scaleR μ r t
    let U := scaledU O r
    let Y := scaledY μ t O r
    let InSq := fun x : Vertex 1 => |U x| ≤ B ∧ |Y x| ≤ B
    1 / B ≤ U (cutSite L b w) - U (cutSite L a y) →
    InSq (cutSite L a y) → InSq (cutSite L b w) → InSq (cutSite L a y') → InSq (cutSite L b w') →
    |Y (cutSite L a y') - Y (cutSite L a y)| ≤ v → |Y (cutSite L b w') - Y (cutSite L b w)| ≤ v →
    (∀ i j x z : ℤ, InSq (cutSite L i x) → InSq (cutSite L j z) →
      1 / B ≤ ((j - i : ℤ) : ℝ) * L / r →
      (∃ S : ℝ, cutReduced μ t L ω i j x z = (S : EReal) ∧ |S| ≤ A * Q) ∧
      (∀ x' z' : ℤ, InSq (cutSite L i x') → InSq (cutSite L j z') →
        ∀ s : ℝ, s ≤ 1 →
        |Y (cutSite L i x') - Y (cutSite L i x)| ≤ s →
        |Y (cutSite L j z') - Y (cutSite L j z)| ≤ s →
        ∀ S S' : ℝ, cutReduced μ t L ω i j x z = (S : EReal) →
          cutReduced μ t L ω i j x' z' = (S' : EReal) →
          |S' - S| ≤ A * (s + L / r) ^ (1 / 20 : ℝ) * Q)) →
    ∃ q : (latticeGraph 1).Walk (cutSite L a y') (cutSite L b w'),
      IsLayeredWalk L a b q ∧
      kernelCost μ t ω q ≤ kernelCost μ t ω p +
        (A * (K + 1) ^ (1 / 20 : ℝ) + 1) * δ ^ (1 / 400 : ℝ) * Q ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ (A + 1) * Q := by
  intro Q U Y InSq htime hy hw hy' hw' hyleft hyright hcut
  have ht : 1 / B ≤ ((b - a : ℤ) : ℝ) * L / r := (restore_cut_gap L r O a b y w) ▸ htime
  obtain ⟨⟨S, hS, _⟩, hcont⟩ := hcut a b y w hy hw ht
  exact restore_correct_with_rate μ t r O ω p hp hQ hA hK hδ hδ₁ hLr hLδ hv hv₁ hvδ htangent
    hyleft hyright ⟨S, hS⟩ (hcut a b y' w' hy' hw' ht).1
    (fun s s' hs hs' hv hy hw => hcont y' w' hy' hw' v hv hy hw s s' hs hs')

end FPPCurvature
