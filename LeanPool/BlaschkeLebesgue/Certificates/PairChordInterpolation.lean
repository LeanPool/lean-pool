/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.PairChordPath
public import LeanPool.BlaschkeLebesgue.Certificates.ParameterChord

/-! Certified interpolation of the smooth density in either parameter direction. -/

@[expose] public noncomputable section

open Set

namespace BlaschkeLebesgue.Certificates.PairChord

open FixedPoint ProjectiveExpressions ParameterChord

/-- The smooth square density in total-and-fraction parameter coordinates. -/
def smooth (A T s t : ℝ) : ℝ := Completion.unitSquareSmoothDensity (A*(1-T)) (A*T) s t

theorem directed_chord {p : ℕ} {dir : Bool} {A T U V : Interval} {par : Params Jet} {v : Values Jet}
    {fixed l r ms mt θ : ℝ} (hlr : l ≤ r) (hθ : θ ∈ Icc 0 1)
    (hp : pathParams p (inputA p dir A) (inputB p dir T) = some par)
    (hv : valuesJet p par (Jet.const p U) (Jet.const p V) = some v)
    (hA : ∀ z ∈ Icc l r, A.Contains p (axisA dir fixed z))
    (hT : ∀ z ∈ Icc l r, T.Contains p (axisB dir fixed z))
    (hu : U.Contains p ms) (hw : V.Contains p mt) :
    let f := fun z ↦ smooth (axisA dir fixed z) (axisB dir fixed z) ms mt
    blend θ (f l) (f r) - value p (max 0 v.V.dd.hi)*(r-l)^2/8 ≤ f (blend θ l r) := by
  let P := fun z ↦ realPath (realInputA dir (axisA dir fixed z)) (realInputB dir (axisB dir fixed
      z))
  let J := fun z ↦ (valuesRealJet (P z) (SecondOrder.Jet.const ms) (SecondOrder.Jet.const mt)).V
  have hPv (z : ℝ) : (P z).map SecondOrder.Jet.v = realParams
      (axisA dir fixed z * (1 - axisB dir fixed z)) (axisA dir fixed z * axisB dir fixed z) := by
    cases dir <;> exact realPath_v _ _
  have derivs (z : ℝ) (hz : z ∈ Icc l r) := valuesJet_density_derivatives (P := P) (x := z)
    (S := fun _ ↦ SecondOrder.Jet.const ms) (T := fun _ ↦ SecondOrder.Jet.const mt)
    hv (pathParams_sound hp (inputA_contains (hA z hz)) (inputB_contains (hT z hz)))
    (Jet.contains_const hu) (Jet.contains_const hw)
    (pathParams_valid hp (inputA_contains (hA z hz)) (inputB_contains (hT z hz))
      (realInputA_validAt dir fixed z) (realInputB_validAt dir fixed z))
    (SecondOrder.Jet.validAt_const ms z) (SecondOrder.Jet.validAt_const mt z) hPv
  exact ParameterChord.lower (d := fun z ↦ (J z).d) (dd := fun z ↦ (J z).dd)
    hlr hθ (value_nonneg (le_max_left _ _)) (fun z hz ↦ (derivs z hz).1)
    (fun z hz ↦ (derivs z hz).2.1)
    (fun z hz ↦ (derivs z hz).2.2.2.2.trans (value_mono p (le_max_right _ _)))

end BlaschkeLebesgue.Certificates.PairChord
