/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import LeanPool.C187.C187KatoLift
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Pair displacement Fubini -/

@[expose] public section

open MeasureTheory

namespace C187.PassB

noncomputable section

/-- Shift two physical planar slots to their relative displacement and second position. -/
theorem integral_pair_displacement (w F G : KatoPlane → ℝ)
    (h : Integrable (fun r : KatoPlane × KatoPlane => w (r.1-r.2) * (F r.1 * G r.2))) :
    (∫ r : KatoPlane × KatoPlane, w (r.1-r.2) * (F r.1 * G r.2)) =
      ∫ p, w p * ∫ y, F (p+y) * G y := by
  let E : (KatoPlane × KatoPlane) ≃ᵐ (KatoPlane × KatoPlane) :=
    { toEquiv :=
        { toFun := fun r => (r.1+r.2,r.2)
          invFun := fun r => (r.1-r.2,r.2)
          left_inv := fun r => by simp
          right_inv := fun r => by simp }
      measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
  have hE : MeasurePreserving E := measurePreserving_add_prod volume volume
  let P (r : KatoPlane × KatoPlane) := w (r.1-r.2) * (F r.1 * G r.2)
  let Q (r : KatoPlane × KatoPlane) := w r.1 * (F (r.1+r.2) * G r.2)
  have he (r : KatoPlane × KatoPlane) : P (E r) = Q r := by
    unfold P Q
    change w (r.1 + r.2 - r.2) * (F (r.1 + r.2) * G r.2) = _
    rw [add_sub_cancel_right]
  have hQ : Integrable Q :=
    (hE.integrable_comp_of_integrable h).congr (ae_of_all _ he)
  change (∫ r, P r) = _
  rw [← hE.integral_comp' P]
  simp_rw [he]
  change (∫ r, Q r ∂((volume : Measure KatoPlane).prod volume)) = _
  rw [integral_prod Q hQ]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  exact integral_const_mul (w p) (fun y : KatoPlane => F (p+y) * G y)

end

end C187.PassB
