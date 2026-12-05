/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusOrientationLaws
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusPushforward
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Orientation.Integral
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusBasic
import LeanPool.ExoticFourSphere.Yamabe.Fredholm.LinearSign
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FiniteProducts
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.ChartCalculus

/-!
Computing oriented form integrals on tori using period-normalized volume.
-/

namespace ExoticFourSphere

public section

open Set MeasureTheory
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

lemma uniqueDiffOnLeaves_periodBox {ι : Type*} [Fintype ι] (a : ι → ℝ) : UniqueDiffOnLeaves
    (periodBox a) := by
  rw [periodBox_eq]
  exact UniqueDiffOnLeaves.pi (fun i => uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Ioc _ _))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem torusOrientation_integralForm (n : ℕ) (ω : Form (UnitAddTorus (Fin n)) V n) :
    (torusOrientation n).integralForm univ ω = ∫ x, ω x (fun i => Pi.single i 1) := by
  let s : Set (Fin n → ℝ) := periodBox 0
  have hs : UniqueDiffOnLeaves s := uniqueDiffOnLeaves_periodBox _
  have hm : MeasurableSet s := measurableSet_periodBox _
  have hd (x) (hx : x ∈ s) : diffWithin torusQuotient s x = .id ℝ _ := by
    rw [diffWithin_eq_diff hx hs smooth_torusQuotient.smoothAt, diff_torusQuotient]
  have hp : (Orientation.const (LinearOrientation.standard n)).PreservesOrientationOn
    (torusOrientation n) torusQuotient s := by
    intro x hx
    rw [hd x hx]
    exact LinearOrientation.pos_id _
  have hx : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [← image_torusQuotient 0, hp.integralForm_image hx hx hs hm smooth_torusQuotient.smoothOn
    (injOn_torusQuotient _),
    Orientation.integralForm_standard hm, ← integral_torusQuotient 0]
  refine setIntegral_congr_fun hm (fun x hx => ?_)
  rw [pullFormWithin, hd x hx]
  rfl

end Yamabe.Manifolds

end

end ExoticFourSphere
