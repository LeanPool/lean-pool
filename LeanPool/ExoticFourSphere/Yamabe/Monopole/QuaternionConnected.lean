/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.QuaternionBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Path connectedness and measurability instances
-/

namespace ExoticFourSphere

@[expose] public noncomputable section
namespace Yamabe.Monopole
open Metric
open scoped Quaternion

instance : PathConnectedSpace Sp1 :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by rw [Quaternion.finrank_eq_four]; decide))
    (0 : ℍ) zero_le_one)

instance instMeasurableSpaceQuaternionReal : MeasurableSpace ℍ := borel ℍ
instance : BorelSpace ℍ := ⟨rfl⟩

instance : MeasurableSpace Sp1 := inferInstanceAs (MeasurableSpace (sphere (0:ℍ) 1))
instance : BorelSpace Sp1 := inferInstanceAs (BorelSpace (sphere (0:ℍ) 1))

instance instMeasurableSpaceCircle : MeasurableSpace Circle :=
  inferInstanceAs (MeasurableSpace (sphere (0 : ℂ) 1))
instance : BorelSpace Circle := inferInstanceAs (BorelSpace (sphere (0:ℂ) 1))

instance : MeasurableSpace ImaginaryQuaternion :=
    inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 3)))
instance : BorelSpace ImaginaryQuaternion := inferInstanceAs (BorelSpace (EuclideanSpace ℝ (Fin 3)))

end Yamabe.Monopole

end

end ExoticFourSphere
