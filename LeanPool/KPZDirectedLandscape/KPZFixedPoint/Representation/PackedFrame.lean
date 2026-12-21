/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.WedgeCoordinates
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.Certification
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
public import LeanPool.KPZDirectedLandscape.TASEP.Height.Defs2
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.Translation
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.LiteralSeries

/-!
# Packed probability representation in the rightmost frame

The reflected packed wedge is the original wedge translated by its rightmost
site. Translating the observation vector by the same amount identifies the
one-sided limit from MQR, Acta Mathematica edition, equation (3.22), with the
finite-wedge CDF.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem tendsto_packedCdf_mqrCdf_of_inputs
    (h_packed_one_sided_limit :
      ∀ {k m : ℕ} (h : TASEP.PackedWedge k) (t : TASEP.Positive)
        (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ),
        letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
        Tendsto (fun ε => TASEP.packedCdf h ε t ξ a) positiveAtZero
          (𝓝 (Fredholm.detOneSub ⟨oneSidedPackedKernel h 0 t ξ,
            isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩)))
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    Tendsto (fun ε : TASEP.Positive =>
      TASEP.packedCdf (packedWedge h) ε r (fun i => ξ i - h.sites.max' h.nonempty) b)
      positiveAtZero (𝓝 (mqrCdf h r ξ hξ b)) := by
  let M := h.sites.max' h.nonempty
  let ξ' : Fin m → ℝ := fun i => ξ i - M
  have hξ' : StrictMono ξ' := fun _ _ hij => sub_lt_sub_right (hξ hij) M
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  have hkernel : oneSidedPackedKernel (packedWedge h) 0 r ξ' =
      mqrExtendedKernel (rescaleWedge ⟨1, zero_lt_one⟩ M 0 h) r ξ' hξ' := by
    rw [oneSidedPackedKernel_eq_mqr _ 0 ((packedWedge h).time_nonneg 0) r ξ' hξ',
      packedReflectionWedge_packedWedge]
  have hdet :
      Fredholm.detOneSub ⟨oneSidedPackedKernel (packedWedge h) 0 r ξ',
        isAdmissible_oneSidedPackedKernel (packedWedge h) r ξ' b hξ'.injective⟩ =
      mqrCdf h r ξ hξ b := by
    rw [mqrCdf_translate h r M ξ hξ b,
      mqrCdf_eq_detOneSub (rescaleWedge ⟨1, zero_lt_one⟩ M 0 h) r ξ' hξ' b]
    exact congrArg Fredholm.detOneSub (Subtype.ext hkernel)
  rw [← hdet]
  exact h_packed_one_sided_limit (packedWedge h) r ξ' b hξ'.injective

end KPZDirectedLandscape.KPZFixedPoint
