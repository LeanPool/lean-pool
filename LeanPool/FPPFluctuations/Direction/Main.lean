/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Direction.Defs
public import LeanPool.FPPFluctuations.Shape.Free
public import LeanPool.FPPFluctuations.Shape.Strip
import LeanPool.FPPFluctuations.Direction.Strip
import LeanPool.FPPFluctuations.Direction.Free


/-! # Lemma `direction`: assembly of the conditional cone bounds with Lemma `shape` -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set Metric
open FPPFluctuations.Strip
open scoped ENNReal

namespace FPPFluctuations.Direction

universe u

/-- **Lemma `direction` (1)** (l.197–200): strip routes within `R₀^{1/2}` of `F(a)` satisfy the cone
`(x − z)·e₁ ≥ |x − z|/2` at distance `≥ R₀` from `z = (0,a)`, outside probability `C e^{−c₀R₀^σ}`,
uniformly in `n ≥ 1` and `a`. -/
theorem measure_stripRoute_not_cone (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C c₀ σ R₁ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ R₀ : ℝ, R₁ ≤ R₀ → ∀ n : ℝ, 1 ≤ n → ∀ a : ℝ,
      X.P {ω | ∃ γ : RectifiableCurve (Pt 1), IsStripRoute M (X.ρ ω) n a (Real.sqrt R₀) γ ∧
          ∃ t ∈ Icc (0 : ℝ) 1, R₀ ≤ dist (γ.toFun t) (pt 0 a) ∧
            Pt.lon (γ.toFun t) < dist (γ.toFun t) (pt 0 a) / 2} ≤
        ENNReal.ofReal (C * Real.exp (-(c₀ * R₀ ^ σ))) :=
  measure_stripRoute_not_cone_of_shape m M X hnorm hm hX (Shape.measure_shape_strip m M X hnorm hm
  hX)

/-- **Lemma `direction` (2)** (l.201): free routes from `0` to `n e₁` within one of optimal satisfy
the
cone at both ends. -/
theorem measure_freeRoute_not_cone (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C c₀ σ R₁ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ R₀ : ℝ, R₁ ≤ R₀ → ∀ n : ℝ, 1 ≤ n →
      X.P {ω | ∃ γ : RectifiableCurve (Pt 1), IsFreeRoute (X.ρ ω) 0 (n • e₁) 1 γ ∧
          ∃ t ∈ Icc (0 : ℝ) 1,
            (R₀ ≤ dist (γ.toFun t) 0 ∧ Pt.lon (γ.toFun t) < dist (γ.toFun t) 0 / 2) ∨
            (R₀ ≤ dist (γ.toFun t) (n • e₁) ∧
              n - Pt.lon (γ.toFun t) < dist (γ.toFun t) (n • e₁) / 2)} ≤
        ENNReal.ofReal (C * Real.exp (-(c₀ * R₀ ^ σ))) :=
  measure_freeRoute_not_cone_of_shape m M X hnorm hm hX (Shape.measure_shape_free m M X hnorm hm hX)

end FPPFluctuations.Direction
