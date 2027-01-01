/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SpeedPI

/-! # Quantitative passage between Li–Yau and the transferable elliptic estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
variable {S : Set ℝ}

namespace Kernel
variable (K : h.Kernel p)


/-- The initial bound combining volume growth and the square-root gradient coefficient. -/
def initialCost (A δ : ℝ) :=
  max 1 (max (vg A δ (thetaA A) 2 (2 * √A)) (√(2*A)))

theorem initial_one : 1 ≤ initialCost A δ := le_max_left _ _

/-- A common input cost for volume, Poincaré, and weak gradient bounds in the speed
comparison. -/
def inputCost (A δ : ℝ) :=
  let c := initialCost A δ
  have j : 1 ≤ c := initial_one
  max c (max (wbePIConstant c c) (2*√(reverseCost j (zero_le_one.trans j))))

theorem input_one : 1 ≤ inputCost A δ := initial_one.trans (le_max_left _ _)

theorem speed_of_LY (hA : 0 < A) (hδ : 0 < δ) (hr : 0 < R)
    (L : h.HasLY d p A (A / R ^ 2) δ) : speedCondition h d m K R (inputCost A δ) := by
  let c := initialCost A δ
  have j : 1 ≤ c := initial_one
  have b := zero_le_one.trans j
  obtain ⟨u,v⟩ := K.LY_to_doubling_wbe h d m hA hδ hr L
  have Dbl : VolumeBound μ R c := VolumeBound.mono u
    ((le_max_left _ _).trans (le_max_right _ _))
  have W : h.HasWBE d p R c := v.mono h d ((le_max_right _ _).trans (le_max_right _ _))
  have g : wbePIConstant c c ≤ inputCost A δ := (le_max_left _ _).trans (le_max_right _ _)
  have f : 2*√(reverseCost j b) ≤ inputCost A δ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Dbl.mono (show c ≤ inputCost A δ from le_max_left _ _),?_,?_⟩
  · intro o r a l V op i y p e k
    exact (K.wbe_PI h d m j Dbl b W hr o r a l V op i y p e k).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right g
        (sq_nonneg _))) zero_le)
  exact ((K.wbe_cheng_yau h d m j Dbl b W hr).mono h d f).bound h d

/-- The combined doubling and elliptic cost for the output heat space. -/
def outputCost (hc : 1 ≤ c) := max c (ellipticCost hc (zero_le_one.trans hc))

theorem output_one (hc : 1 ≤ c) : 1 ≤ outputCost hc := hc.trans (le_max_left _ _)

/-- The inverse-time coefficient of the output Li–Yau inequality. -/
def outputA (hc : 1 ≤ c) := 4 * reverseCost (output_one hc) (zero_le_one.trans (output_one hc))
/-- The time derivative coefficient of the output Li–Yau inequality. -/
def outputDelta (hc : 1 ≤ c) := reverseDelta (output_one hc) (zero_le_one.trans (output_one hc))

theorem output_pos (hc : 1 ≤ c) : 0 < outputA hc :=
  mul_pos (by norm_num) (reverseCost_pos _ _)

theorem output_ge (hc : 1 ≤ c) : 1 ≤ outputDelta hc := le_max_left _ _

theorem LY_of_speed (hr : 0 < R) (hc : 1 ≤ c) (l : speedCondition h d m K R c) :
    h.HasLY d p (outputA hc) (outputA hc/R^2) (outputDelta hc) := by
  have Dbl : VolumeBound μ R c := l.1
  have W := K.elliptic_to_wbe h d m hc Dbl (zero_le_one.trans hc)
    (K.speed_poincare h d m l) l.2.2 hr
  exact K.wbe_to_LY h d m (output_one hc) (Dbl.mono (le_max_left _ _))
    (zero_le_one.trans (output_one hc)) (W.mono h d (le_max_right _ _)) hr

end Kernel
end
end LiYau.FormData.IsDirichlet
