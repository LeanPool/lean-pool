/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Geometry

/-! # Strip routes and free routes (growth.tex l.397, l.401) -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip
open scoped ENNReal


namespace FPPFluctuations.Direction

/-- A strip route within `tol` of `F(a)` (l.397): a curve in `S_n` from `(0,a)` to the terminal line
whose cost for the strip density is at most `F(a) + tol`. -/
def IsStripRoute (M : ℝ) (σ : Pt 1 → ℝ) (n a tol : ℝ) (γ : RectifiableCurve (Pt 1)) : Prop :=
  γ.toFun 0 = pt 0 a ∧ γ.toFun 1 ∈ terminal n ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∈ strip n) ∧
    γ.cost (fun x => ENNReal.ofReal ((e1Slab (m := 1) 0 n).density M σ x)) ≤
      ENNReal.ofReal (flat M σ n a + tol)

/-- A free route from `v` to `w` within `tol` of `T(v,w)` (l.401). For `tol = 1` this is AB's
`IsOneOptimal σ univ v w`. -/
def IsFreeRoute (σ : Pt 1 → ℝ) (v w : Pt 1) (tol : ℝ) (γ : RectifiableCurve (Pt 1)) : Prop :=
  γ.toFun 0 = v ∧ γ.toFun 1 = w ∧
    γ.cost (fun x => ENNReal.ofReal (σ x)) ≤ ENNReal.ofReal (passageTime σ v w + tol)

end FPPFluctuations.Direction
