/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.Admissibility

/-!
# Identification with the certified Fredholm series

The frozen minor, tuple measure, and signed term agree with those of the generic
Fredholm series. Each literal term carries the integrability certificate from
admissibility on the tagged upper half-lines.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem mqrCdf_eq_detOneSub {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    mqrCdf h r ξ hξ b =
      Fredholm.detOneSub ⟨mqrExtendedKernel h r ξ hξ, isAdmissible_mqrExtendedKernel h r ξ hξ b⟩
        := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  have hmqr (k : ℕ) : Integrable (fredholmMinor (mqrExtendedKernel h r ξ hξ))
      (fredholmMinorMeasure b k) :=
    (isAdmissible_mqrExtendedKernel h r ξ hξ b).integrable_minor k
  let K : Fredholm.Kernel ℝ (fredholmMeasure b) :=
    ⟨mqrExtendedKernel h r ξ hξ, isAdmissible_mqrExtendedKernel h r ξ hξ b⟩
  change mqrCdf h r ξ hξ b = ∑' k, Fredholm.term K k
  calc
    mqrCdf h r ξ hξ b = ∑' k, fredholmTerm b (mqrExtendedKernel h r ξ hξ) k (hmqr k) :=
      mqrCdf_eq_tsum_fredholmTerm h r ξ hξ b hmqr
    _ = _ := tsum_congr fun _ => rfl

end KPZDirectedLandscape.KPZFixedPoint
