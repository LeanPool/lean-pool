/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierSmoothGate
public import LeanPool.BeurlingHelson.FourierNearUnitExpansion

/-! # Robust full-square estimates from mesh error -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierRobustSquare
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierReverseGates FourierSmoothGate
    WeakVarianceCore WeakMeasureCore
open scoped BigOperators
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
variable {τ : Type*} [Fintype τ]

theorem reverse_floor_goodness_error (θ : ℝ → ℂ) (x : ℝ) (U w z : ℝ → ℝ)
    (p : τ → ℝ) (s : τ → ℝ) (δ r q e₁ e₂ V e₃ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p s y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : mweak ν p (fun t => χ (s t)) V)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hg₁ : ‖pairTest ν θ x (fun xy => diffProxy U xy *
      (pairProd (floorPow w δ r) xy - diffProxy (floorPow w (δ * δ) r) xy) *
      pairProd (floorPow z δ q) xy)‖ ≤ e₁)
    (hg₂ : ‖pairTest ν θ x (fun xy => diffProxy U xy * diffProxy (floorPow w (δ * δ) r) xy *
      (pairProd (floorPow z δ q) xy - diffProxy (floorPow z (δ * δ) q) xy))‖ ≤ e₂)
    (hcmp : ‖pairTest ν θ x (fun xy => U (difference xy) *
      floorPow w (δ * δ) r (difference xy) * floorPow z (δ * δ) q (difference xy)) - 1‖ ≤ e₃) :
    |‖maskedFourier ν θ (fun y => (U y*floorPow w δ r y*floorPow z δ q y:ℝ)) x‖^2-1|≤e₁+e₂+V+e₃ :=
  reverse_floor_goodness_of_comparison ν θ x U w z p s δ r q e₁ e₂ V e₃ hθm hθ hUm hwm hzm
    hU hw hz hUmean hp hp1 hweak hδ hδ1 hr hq hg₁ hg₂ hcmp

theorem smoothFullSquare_from_mesh_error (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ)
    (p : τ → ℝ) (shift : τ → ℝ) (δ M r s : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p shift y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hweak : mweak ν p (fun t => χ (shift t)) (1 / 1000))
    (hd : 0 < δ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hseam : 2 * M * δ ≤ 1 / 50)
    (hcmp : ‖pairTest ν θ t (fun xy => U (difference xy) *
      smoothPow w δ (min r 1) (difference xy) *
        smoothPow z δ (min s 1) (difference xy)) - 1‖ ≤ 1 / 1000)
    (hTest1 : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U w z δ (meshPoint _ i) (meshPoint _ j) false)‖ ≤ 1 / 100)
    (hTest2 : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U z w δ (meshPoint _ i) (meshPoint _ j) true)‖ ≤ 1 / 100) :
    9/10 < ‖maskedFourier ν θ (fun x=>(U x*smoothPath w δ r x*smoothPath z δ s x:ℝ)) t‖ :=
  smoothFullSquare_from_mesh_of_comparison ν θ t U w z p shift δ M r s
    hM hν hθm hθ hUm hwm hzm hU hw hz hUmean hp hp1 hweak hd hr0 hr2 hs0 hs2 hseam
    hcmp hTest1 hTest2

end FourierRobustSquare

end
end FourierBank
