/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Representation.PackedFrame
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.Topology.Order.OrderClosed

/-! The finite-wedge CDF has probability range and is monotone in its thresholds. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

private theorem packedFrame_cdf_mem_Icc {k m : ℕ} (h : PackedWedge k)
    (ε r : Positive) (ξ b : Fin m → ℝ) :
    packedCdf h ε r ξ b ∈ Icc (0 : ℝ) 1 := by
  let μ := law (packedMicroTime ε r) (configOfSites (packedSites h ε))
  let : IsProbabilityMeasure μ := law_isProbabilityMeasure _ _
  change μ.real {y | ∀ i, packedHeight h ε r y (ξ i) ≤ b i} ∈ Icc (0 : ℝ) 1
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private theorem packedFrame_cdf_threshold_mono {k m : ℕ} (h : PackedWedge k)
    (ε r : Positive) (ξ : Fin m → ℝ) : Monotone (packedCdf h ε r ξ) := by
  intro b c hbc
  let μ := law (packedMicroTime ε r) (configOfSites (packedSites h ε))
  let : IsProbabilityMeasure μ := law_isProbabilityMeasure _ _
  change μ.real {y | ∀ i, packedHeight h ε r y (ξ i) ≤ b i} ≤
    μ.real {y | ∀ i, packedHeight h ε r y (ξ i) ≤ c i}
  exact measureReal_mono (fun _ hy i => (hy i).trans (hbc i))

theorem mqrCdf_mem_Icc_of_inputs
    (h_packed_one_sided_limit :
      ∀ {k m : ℕ} (h : TASEP.PackedWedge k) (t : TASEP.Positive)
        (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ),
        letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
        Tendsto (fun ε => TASEP.packedCdf h ε t ξ a) positiveAtZero
          (𝓝 (Fredholm.detOneSub ⟨oneSidedPackedKernel h 0 t ξ,
            isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩)))
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    mqrCdf h r ξ hξ b ∈ Icc 0 1 := by
  let : positiveAtZero.NeBot := by
    unfold positiveAtZero TASEP.Positive
    exact comap_coe_neBot_of_le_principal inf_le_right
  exact isClosed_Icc.mem_of_tendsto
    (tendsto_packedCdf_mqrCdf_of_inputs h_packed_one_sided_limit h r ξ hξ b)
    (Eventually.of_forall fun ε => packedFrame_cdf_mem_Icc (packedWedge h) ε r _ b)

theorem monotone_mqrCdf_thresholds_of_inputs
    (h_packed_one_sided_limit :
      ∀ {k m : ℕ} (h : TASEP.PackedWedge k) (t : TASEP.Positive)
        (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ),
        letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
        Tendsto (fun ε => TASEP.packedCdf h ε t ξ a) positiveAtZero
          (𝓝 (Fredholm.detOneSub ⟨oneSidedPackedKernel h 0 t ξ,
            isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩)))
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Monotone (mqrCdf h r ξ hξ) := by
  intro b c hbc
  let : positiveAtZero.NeBot := by
    unfold positiveAtZero TASEP.Positive
    exact comap_coe_neBot_of_le_principal inf_le_right
  exact le_of_tendsto_of_tendsto
    (tendsto_packedCdf_mqrCdf_of_inputs h_packed_one_sided_limit h r ξ hξ b)
    (tendsto_packedCdf_mqrCdf_of_inputs h_packed_one_sided_limit h r ξ hξ c)
    (Eventually.of_forall fun ε => packedFrame_cdf_threshold_mono (packedWedge h) ε r _ hbc)

end KPZDirectedLandscape.KPZFixedPoint
