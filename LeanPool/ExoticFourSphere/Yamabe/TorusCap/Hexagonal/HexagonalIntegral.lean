/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusIntegral
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.ThreeTorus
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Basic
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Alternating.TopDegree

/-! Computing oriented form integrals in the unit-determinant hexagonal frame. -/

namespace ExoticFourSphere

public section
namespace Yamabe.TorusCap

open Set MeasureTheory Manifolds
open scoped Yamabe.NormedInstances

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Hexagonal.alt_three (α : Alternating (Fin 3 → ℝ) V 3) :
    α Hexagonal.e = α (fun i => Pi.single i 1) := by
  let A := Hexagonal.hex.toContinuousLinearMap
  have hd : A.det = 1 := Hexagonal.det_hex
  have hv : A ∘ Hexagonal.e = fun i => Pi.single i 1 := funext Hexagonal.hex_e
  have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [← hv, Alternating.apply_end hrank, hd, one_smul]

theorem orientTor3_intF (ω : Form Tor3 V 3) :
    threeTorusOrientation.integralForm univ ω = ∫ x, ω x Hexagonal.e := by
  change (torusOrientation 3).integralForm univ ω = _
  rw [torusOrientation_integralForm 3 ω]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (Hexagonal.alt_three (show Alternating (Fin 3 → ℝ) V 3 from ω x)).symm

end Yamabe.TorusCap

end

end ExoticFourSphere
