/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

/- Measured trace and proper-mask readback on the physical probability law. -/
module
public import LeanPool.C182DirectionalRank.ProperPhaseReadback
public import LeanPool.C182DirectionalRank.C182FiniteTagTrace.PhysicalTrace
import all LeanPool.C182DirectionalRank.C182FiniteTagRank.DependentRate
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import Mathlib.Tactic

/-! Trace bounds expressed using masked hole probabilities on the physical law. -/

@[expose] public section
noncomputable section

open MeasureTheory ContinuousLinearMap C182TriadOp C182Infinite U22V
open C182Joint (Config)
open scoped InnerProductSpace CStarAlgebra ENNReal ComplexOrder

namespace C182FiniteTag

/-- One actual physical common-mask witness carries the frame trace lower bound.
The only private dependency is explicitly imported from DependentRate. -/
theorem actual_frame_measured_log_lower
    {d m k N : ℕ} (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R)
    (v : Fin N → H2 (probeMeasure S Ω)) (hv : Orthonormal ℂ v)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (ray : ∀ j, (⟪v j, actualNormalizedB u unit S Ω A bound hA R (v j)⟫_ℂ).re ≤ t) :
    ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
      (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
        commonMaskedHole P U =
          ∑' n, (-1 : ℝ)^n * modeCoefficient u U Ω A R n) ∧
      (N : ℝ)*(t-1-Real.log t) ≤ commonMaskedExcess P := by
  classical
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let B := actualNormalizedB u unit S Ω A bound hA R
  have hX : ‖X‖ < 1 :=
    actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab hR u unit
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKn : ‖K‖ < 1 := by
    change ‖X.adjoint.comp X‖ < 1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two, one_mul] using
      pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have hB : IsStrictlyPositive B :=
    (actualTagBlocks S Ω).normalizedGram_strict K hK hKn
  obtain ⟨J, e, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H2 (probeMeasure S Ω))
  obtain ⟨P, hP, hMasks, hTrace⟩ :=
    actual_common_masked_logDefect_trace hd u unit S Ω A
      meas bound sep hA ma ab R hR e
  refine ⟨P, hP, hMasks, ?_⟩
  exact actual_frame_cfc_log_trace e B hB.isSelfAdjoint
    (fun _ hs => hB.spectrum_pos hs) v hv ht ht1 ray _ (hTrace e)

/-- No new coefficient proof: feed the checked proper-subset coefficient
identity directly into the two physical common-mask series. -/
theorem actual_proper_unitPhase_mask_eq
    {d : ℕ} (z z' : ℂ) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d)) (R : ℝ)
    (P Q : Measure (Config (ProbePoint d (Finset.univ : Finset (Fin 3)))))
    (hP : ∀ U ⊆ (Finset.univ : Finset (Fin 3)),
      0 < commonMaskedHole P U ∧ commonMaskedHole P U =
        ∑' n, (-1 : ℝ) ^ n * modeCoefficient (unitPhaseTag z) U Ω A R n)
    (hQ : ∀ U ⊆ (Finset.univ : Finset (Fin 3)),
      0 < commonMaskedHole Q U ∧ commonMaskedHole Q U =
        ∑' n, (-1 : ℝ) ^ n * modeCoefficient (unitPhaseTag z') U Ω A R n)
    (U : Finset (Fin 3)) (hU : U ≠ Finset.univ) :
    commonMaskedHole P U = commonMaskedHole Q U := by
  rw [(hP U (Finset.subset_univ U)).2, (hQ U (Finset.subset_univ U)).2]
  apply tsum_congr
  intro n
  rw [modeCoefficient_unitPhase_proper U hU z z' hz hz' Ω A R n]

/-- Subset excess computed on the same full-triad probability measure. -/
def nativePhaseExcessOn {d : ℕ}
    (P : Measure (Config (ProbePoint d (Finset.univ : Finset (Fin 3)))))
    (U : Finset (Fin 3)) : ℝ :=
  Real.log ((∏ i ∈ U, commonMaskedHole P {i}) / commonMaskedHole P U)

/-- Manuscript J3; this definition does not assert that J3 is nonnegative. -/
def nativePhaseJ3 {d : ℕ}
    (P : Measure (Config (ProbePoint d (Finset.univ : Finset (Fin 3))))) : ℝ :=
  commonMaskedExcess P - nativePhaseExcessOn P {0, 1} -
    nativePhaseExcessOn P {1, 2} - nativePhaseExcessOn P {2, 0}

/-- The signed difference, with its orientation fixed.  In the endpoint use,
P is the pi-phase law and Q the zero-phase law. -/
theorem commonMasked_signed_triad_contrast
    {d : ℕ}
    (P Q : Measure (Config (ProbePoint d (Finset.univ : Finset (Fin 3)))))
    (hP : ∀ U : Finset (Fin 3), 0 < commonMaskedHole P U)
    (hQ : ∀ U : Finset (Fin 3), 0 < commonMaskedHole Q U)
    (same : ∀ U : Finset (Fin 3), U ≠ Finset.univ →
      commonMaskedHole P U = commonMaskedHole Q U) :
    nativePhaseJ3 P - nativePhaseJ3 Q =
      commonMaskedExcess P - commonMaskedExcess Q ∧
    commonMaskedExcess P - commonMaskedExcess Q =
      Real.log (commonMaskedHole Q Finset.univ / commonMaskedHole P Finset.univ) := by
  classical
  have sing (i : Fin 3) : commonMaskedHole P {i} = commonMaskedHole Q {i} :=
    same {i} (by fin_cases i <;> decide)
  have prods (U : Finset (Fin 3)) :
      (∏ i ∈ U, commonMaskedHole P {i}) = ∏ i ∈ U, commonMaskedHole Q {i} := by
    apply Finset.prod_congr rfl
    intro i _
    exact sing i
  have excess (U : Finset (Fin 3)) (hU : U ≠ Finset.univ) :
      nativePhaseExcessOn P U = nativePhaseExcessOn Q U := by
    simp only [nativePhaseExcessOn, prods U, same U hU]
  constructor
  · simp only [nativePhaseJ3, excess {0, 1} (by decide),
      excess {1, 2} (by decide), excess {2, 0} (by decide)]
    ring
  · have hp : (∏ i ∈ (Finset.univ : Finset (Fin 3)), commonMaskedHole Q {i}) ≠ 0 :=
      (Finset.prod_pos fun i _ => hQ {i}).ne'
    simp [commonMaskedExcess, prods, Real.log_div, hp,
      (hP Finset.univ).ne', (hQ Finset.univ).ne']

end C182FiniteTag
