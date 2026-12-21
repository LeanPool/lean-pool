/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Transpose
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
import LeanPool.KPZDirectedLandscape.TASEP.Discrete.Gap

/-!
# Packed CDF as a Fredholm series on Lebesgue cells

Transport the discrete gap certificate to the tagged real half-lines.
The equality of signed coefficients identifies the two series, while
the equality of absolute integrals transports the summability certificate.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem packed_embedded_minor_transport {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ)
    (labels : Fin m ↪ Fin (TASEP.packedSites h ε).card) (j : ℕ) :
    let a := fun i => ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ)
    let K := fun (u v : Fin m × ℤ) =>
      TASEP.hittingKernel (packedMicroTime ε r) (TASEP.configOfSites (TASEP.packedSites h ε))
        (labels u.1, u.2) (labels v.1, v.2)
    Integrable (Fredholm.minor K) (Fredholm.tupleMeasure (TASEP.gapMeasure a) j) →
      Integrable (Fredholm.minor (packedEmbeddedKernel h ε r ξ b labels))
        (fredholmMinorMeasure b j) ∧
      (∫ z, Fredholm.minor (packedEmbeddedKernel h ε r ξ b labels) z
          ∂fredholmMinorMeasure b j) =
        (∫ z, Fredholm.minor K z ∂Fredholm.tupleMeasure (TASEP.gapMeasure a) j) ∧
      (∫ z, ‖Fredholm.minor (packedEmbeddedKernel h ε r ξ b labels) z‖
          ∂fredholmMinorMeasure b j) =
        ∫ z, ‖Fredholm.minor K z‖ ∂Fredholm.tupleMeasure (TASEP.gapMeasure a) j := by
  intro a K hK
  have heq : Fredholm.minor (packedEmbeddedKernel h ε r ξ b labels) =
      fun z => (Real.sqrt ε.val)⁻¹ ^ j * Fredholm.minor K (packedCellTuple h ε ξ b z) :=
    funext (packed_embedded_minor_eq_scaled h ε r ξ b labels)
  obtain ⟨hi, hs⟩ := integral_packedCellTuple_scaled h ε ξ b j (Fredholm.minor K) hK
  have hnonneg : 0 ≤ (Real.sqrt ε.val)⁻¹ ^ j := by positivity
  have ha := (integral_packedCellTuple_scaled h ε ξ b j
    (fun z => ‖Fredholm.minor K z‖) hK.norm).2
  rw [heq]
  exact ⟨hi, hs, by simpa only [norm_mul, Real.norm_of_nonneg hnonneg] using ha⟩

theorem packed_embedded_minor_integral {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ)
    (labels : Fin m ↪ Fin (TASEP.packedSites h ε).card) (j : ℕ) :
    let a := fun i => ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ)
    let K := fun (u v : Fin m × ℤ) =>
      TASEP.hittingKernel (packedMicroTime ε r) (TASEP.configOfSites (TASEP.packedSites h ε))
        (labels u.1, u.2) (labels v.1, v.2)
    Integrable (Fredholm.minor (packedEmbeddedKernel h ε r ξ b labels))
        (fredholmMinorMeasure b j) ∧
      (∫ z, Fredholm.minor (packedEmbeddedKernel h ε r ξ b labels) z
          ∂fredholmMinorMeasure b j) =
        ∫ z, Fredholm.minor K z ∂Fredholm.tupleMeasure (TASEP.gapMeasure a) j := by
  intro a K
  obtain ⟨hK, _⟩ := TASEP.mqr_discrete_gap (packedMicroTime ε r)
    (TASEP.configOfSites (TASEP.packedSites h ε)) labels a
  obtain ⟨hi, hs, _⟩ := packed_embedded_minor_transport h ε r ξ b labels j (hK.integrable_minor j)
  exact ⟨hi, hs⟩

theorem packedCdf_eq_embedded_det {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ)
    (labels : Fin m ↪ Fin (TASEP.packedSites h ε).card)
    (hl : ∀ i, ((labels i).val : ℤ) + 1 = TASEP.observationLabel h ε r (ξ i) (b i)) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    ∃ hD : Fredholm.IsAdmissible (fredholmMeasure b) (packedEmbeddedKernel h ε r ξ b labels),
      TASEP.packedCdf h ε r ξ b =
        Fredholm.detOneSub ⟨packedEmbeddedKernel h ε r ξ b labels, hD⟩ := by
  let _ : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  let a := fun i => ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ)
  obtain ⟨hK, hgap⟩ := TASEP.mqr_discrete_gap (packedMicroTime ε r)
    (TASEP.configOfSites (TASEP.packedSites h ε)) labels a
  have htransport (j : ℕ) :=
    packed_embedded_minor_transport h ε r ξ b labels j (hK.integrable_minor j)
  have hD : Fredholm.IsAdmissible (fredholmMeasure b) (packedEmbeddedKernel h ε r ξ b labels) := by
    refine ⟨fun j => (htransport j).1, hK.summable_abs_integrals.congr fun j => ?_⟩
    exact congrArg (fun x : ℝ => x / (j.factorial : ℝ)) (htransport j).2.2.symm
  refine ⟨hD, (packedCdf_eq_gap_probability h ε r ξ b labels hl).trans (hgap.trans ?_)⟩
  unfold Fredholm.detOneSub
  refine tsum_congr fun j => ?_
  unfold Fredholm.term
  exact congrArg (fun x : ℝ => (-1 : ℝ) ^ j / (j.factorial : ℝ) * x)
    (htransport j).2.1.symm

end KPZDirectedLandscape.KPZFixedPoint
