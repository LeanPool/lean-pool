/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Representation.PackedFrame
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Marginal bounds from one packed particle law

At every mesh the event of meeting all thresholds is the intersection of the
one-point events under the very same law. Complementing gives the finite
union bound, which passes to the limit along with the one-point upper bound.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

private theorem packedFrame_cdf_le_coordinate {k m : ℕ} (h : PackedWedge k)
    (ε r : Positive) (ξ b : Fin m → ℝ) (i : Fin m) :
    packedCdf h ε r ξ b ≤ packedCdf h ε r (fun _ : Fin 1 => ξ i) (fun _ => b i) := by
  let μ := law (packedMicroTime ε r) (configOfSites (packedSites h ε))
  let : IsProbabilityMeasure μ := law_isProbabilityMeasure _ _
  change μ.real {y | ∀ j, packedHeight h ε r y (ξ j) ≤ b j} ≤
    μ.real {y | ∀ _j : Fin 1, packedHeight h ε r y (ξ i) ≤ b i}
  exact measureReal_mono (fun _ hy _ => hy i)

private theorem packedFrame_cdf_complement_le_sum {k m : ℕ} (h : PackedWedge k)
    (ε r : Positive) (ξ b : Fin m → ℝ) :
    1 - packedCdf h ε r ξ b ≤
      ∑ i, (1 - packedCdf h ε r (fun _ : Fin 1 => ξ i) (fun _ => b i)) := by
  classical
  let μ := law (packedMicroTime ε r) (configOfSites (packedSites h ε))
  let : IsProbabilityMeasure μ := law_isProbabilityMeasure _ _
  let A (i : Fin m) : Set (Config (packedSites h ε).card) :=
    {y | packedHeight h ε r y (ξ i) ≤ b i}
  let E : Set (Config (packedSites h ε).card) := {y | ∀ i, y ∈ A i}
  have hE : Eᶜ = ⋃ i, (A i)ᶜ := by
    ext y
    simp only [E, mem_compl_iff, mem_ofPred_eq, mem_iUnion, not_forall]
  have hOne (i : Fin m) :
      packedCdf h ε r (fun _ : Fin 1 => ξ i) (fun _ => b i) = μ.real (A i) := by
    change μ.real {y | ∀ _j : Fin 1, y ∈ A i} = μ.real (A i)
    congr 1
    ext y
    exact ⟨fun hy => hy 0, fun hy _ => hy⟩
  change 1 - μ.real E ≤ ∑ i, (1 - packedCdf h ε r (fun _ : Fin 1 => ξ i) (fun _ => b i))
  rw [← probReal_compl_eq_one_sub (MeasurableSet.of_discrete : MeasurableSet E), hE]
  simp_rw [hOne, ← probReal_compl_eq_one_sub (MeasurableSet.of_discrete : MeasurableSet (A _))]
  have hUnion : μ (⋃ i, (A i)ᶜ) ≤ ∑ i, μ (A i)ᶜ := by
    simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) fun i => (A i)ᶜ)
  have hFinite : (∑ i, μ (A i)ᶜ) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ (A i)ᶜ
  simpa only [measureReal_def, ENNReal.toReal_sum (fun i _ => measure_ne_top μ (A i)ᶜ)] using
    ENNReal.toReal_mono hFinite hUnion

private theorem packedFrame_finOne_strictMono (x : ℝ) :
    StrictMono (fun _ : Fin 1 => x) := fun _ _ hij =>
  (hij.ne (Subsingleton.elim _ _)).elim

theorem mqrCdf_le_onePoint_of_inputs
    (h_packed_one_sided_limit :
      ∀ {k m : ℕ} (h : TASEP.PackedWedge k) (t : TASEP.Positive)
        (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ),
        letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
        Tendsto (fun ε => TASEP.packedCdf h ε t ξ a) positiveAtZero
          (𝓝 (Fredholm.detOneSub ⟨oneSidedPackedKernel h 0 t ξ,
            isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩)))
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (i : Fin m) :
    mqrCdf h r ξ hξ b ≤ mqrCdfOne h r (ξ i) (b i) := by
  let : positiveAtZero.NeBot := by
    unfold positiveAtZero TASEP.Positive
    exact comap_coe_neBot_of_le_principal inf_le_right
  exact le_of_tendsto_of_tendsto
    (tendsto_packedCdf_mqrCdf_of_inputs h_packed_one_sided_limit h r ξ hξ b)
    (tendsto_packedCdf_mqrCdf_of_inputs h_packed_one_sided_limit h r
      (fun _ : Fin 1 => ξ i) (packedFrame_finOne_strictMono (ξ i)) (fun _ => b i))
    (Eventually.of_forall fun ε => packedFrame_cdf_le_coordinate (packedWedge h) ε r _ b i)

theorem one_sub_mqrCdf_le_sum_of_inputs
    (h_packed_one_sided_limit :
      ∀ {k m : ℕ} (h : TASEP.PackedWedge k) (t : TASEP.Positive)
        (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ),
        letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
        Tendsto (fun ε => TASEP.packedCdf h ε t ξ a) positiveAtZero
          (𝓝 (Fredholm.detOneSub ⟨oneSidedPackedKernel h 0 t ξ,
            isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩)))
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    1 - mqrCdf h r ξ hξ b ≤ ∑ i, (1 - mqrCdfOne h r (ξ i) (b i)) := by
  let : positiveAtZero.NeBot := by
    unfold positiveAtZero TASEP.Positive
    exact comap_coe_neBot_of_le_principal inf_le_right
  have hOne (i : Fin m) :
      Tendsto (fun ε : TASEP.Positive => 1 - packedCdf (packedWedge h) ε r
        (fun _ : Fin 1 => ξ i - h.sites.max' h.nonempty) (fun _ => b i))
        positiveAtZero (𝓝 (1 - mqrCdfOne h r (ξ i) (b i))) :=
    tendsto_const_nhds.sub
      (tendsto_packedCdf_mqrCdf_of_inputs h_packed_one_sided_limit h r
        (fun _ : Fin 1 => ξ i) (packedFrame_finOne_strictMono (ξ i)) (fun _ => b i))
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub
      (tendsto_packedCdf_mqrCdf_of_inputs h_packed_one_sided_limit h r ξ hξ b))
    (tendsto_finsetSum Finset.univ fun i _ => hOne i)
    (Eventually.of_forall fun ε => packedFrame_cdf_complement_le_sum (packedWedge h) ε r _ b)

end KPZDirectedLandscape.KPZFixedPoint
