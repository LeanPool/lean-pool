/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.PackedLimit.ProbabilityRange
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitCouple.CoreDifference

/-!
The one-sided probability limit for finite-particle truncations of packed TASEP and the
range of its Fredholm determinant. Proposition 3.6 and equation (3.22) in the
Acta Mathematica edition of Matetski–Quastel–Remenik give the one-sided formula.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

theorem packed_one_sided_limit {k m : ℕ} (h : PackedWedge k) (t : Positive)
    (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ) :
    letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
    Tendsto (fun ε => packedCdf h ε t ξ a) KPZFixedPoint.positiveAtZero
      (𝓝 (Fredholm.detOneSub ⟨KPZFixedPoint.oneSidedPackedKernel h 0 t ξ,
        KPZFixedPoint.isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩)) :=
  packed_one_sided_limit_of_inputs KPZFixedPoint.packedHit_core_coupling h t ξ a hξ

theorem one_sided_fredholm_mem_Icc {k m : ℕ} (h : PackedWedge k) (t : Positive)
    (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ) :
    letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
    Fredholm.detOneSub ⟨KPZFixedPoint.oneSidedPackedKernel h 0 t ξ,
      KPZFixedPoint.isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩ ∈ Set.Icc (0 : ℝ) 1 :=
  one_sided_fredholm_mem_Icc_of_inputs KPZFixedPoint.packedHit_core_coupling h t ξ a hξ

end KPZDirectedLandscape.TASEP
