/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.MidpointLiftedPaths
public import LeanPool.TwoHarmonicPrice.MidpointKernels

/-!
# Native likelihood in the original lifted path coordinates

The full-path likelihood and weighted visible increment are carried through
the checked midpoint Borel equivalence. The application uses equality of the
actual split laws with the two same-center products of leg kernels.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace C201.AppendixB

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The native signed half-log-likelihood survives an exact measurable
change of path coordinates, almost everywhere for the equal mixture. -/
theorem midpointRNLog_map_measurableEquiv (e : α ≃ᵐ β) (P Q : Measure α) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    (fun x =>
        midpointRNLog (P.map e) (Q.map e) (e x)) =ᵐ[ENNReal.ofReal (1 / 2 : ℝ) • (P + Q)]
      midpointRNLog P Q := by
  have h : (fun x => midpointRNLog (P.map e) (Q.map e) (e x)) =ᵐ[Q] midpointRNLog P Q := by
    filter_upwards [e.measurableEmbedding.rnDeriv_map P Q] with x hx
    rw [midpointRNLog, midpointRNLog, llr, llr, hx]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hPQ.ae_le h, h⟩) _

/-- A weighted real squared displacement is invariant under the native Borel
coordinate change when the two displacement readbacks agree. -/
theorem midpointWeightedMoment_map_measurableEquiv (e : α ≃ᵐ β) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (Z : α → ℝ) (Z' : β → ℝ)
    (hZ : ∀ x, Z' (e x) = Z x) :
    (∫ x,
        midpointWeight (midpointRNLog (P.map e) (Q.map e) x) *
          Z' x ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P.map e + Q.map e))) =
      ∫ x,
        midpointWeight (midpointRNLog P Q x) *
          Z x ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q)) := by
  rw [← Measure.map_add P Q e.measurable, ← Measure.map_smul _ e.measurable.aemeasurable,
    integral_map_equiv]
  apply integral_congr_ae
  filter_upwards [midpointRNLog_map_measurableEquiv e P Q hPQ] with x hx
  rw [hx, hZ]

variable {d : ℕ} (period : Fin d → ℝ)

/-- The full native midpoint bound in the original lifted path space once
the forward and reverse laws have been identified after the exact split. -/
theorem midpointDoubling_liftedPaths (vis : Fin d) (π : Measure (LiftedPathTorus period))
    [IsProbabilityMeasure π]
    (K L : Kernel (LiftedPathTorus period) (BasedRealPath (Fin d → ℝ))) [IsMarkovKernel K]
    [IsMarkovKernel L] (hKL : ∀ᵐ y ∂π, K y ≪ L y) (hLK : ∀ᵐ y ∂π, L y ≪ K y)
    (P Q : Measure (LiftedPathTorus period × BasedRealPath (Fin d → ℝ))) [IsFiniteMeasure P]
    [IsFiniteMeasure Q]
    (hP : P.map (midpointTorusLiftedPathMeasurableEquiv period) = π.compProd (L.prod K))
    (hQ : Q.map (midpointTorusLiftedPathMeasurableEquiv period) = π.compProd (K.prod L))
    (hZ₂ : Integrable (fun p => p.2.1 1 vis ^ 2) (π.compProd (midpointKernelAverage K L))) :
    (∫ p,
        midpointWeight (midpointRNLog P Q p) *
          p.2.1 1 vis ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) ≤
      2 *
          (∫ p,
            midpointWeight (midpointRNLog (π.compProd K) (π.compProd L) p) *
              p.2.1 1 vis ^ 2 ∂(π.compProd (midpointKernelAverage K L))) -
        2 *
          (∫ y,
            (∫ a,
                midpointWeight (midpointKernelLog K L (y, a)) *
                  a.1 1 vis ∂(midpointKernelAverage K L y)) ^
              2 ∂π) := by
  let e := midpointTorusLiftedPathMeasurableEquiv period
  let Z : LiftedPathTorus period × BasedRealPath (Fin d → ℝ) → ℝ := fun p => p.2.1 1 vis
  let Z' :
    LiftedPathTorus period × (BasedRealPath (Fin d → ℝ) × BasedRealPath (Fin d → ℝ)) → ℝ :=
    fun p => Z (p.1, p.2.2) - Z (p.1, p.2.1)
  change P.map e = π.compProd (L.prod K) at hP
  change Q.map e = π.compProd (K.prod L) at hQ
  have hsplit : π.compProd (L.prod K) ≪ π.compProd (K.prod L) := by
    apply Measure.AbsolutelyContinuous.compProd_right
    filter_upwards [hKL, hLK] with y hyK hyL
    simpa only [Kernel.prod_apply] using hyL.prod hyK
  have hPQ : P ≪ Q := by
    have hm := hsplit.map e.symm.measurable
    rw [← hP, ← hQ] at hm
    simpa only [MeasurableEquiv.map_symm_map] using hm
  have hZ : ∀ p, Z' (e p) = Z p := fun p =>
    (midpointTorusLiftedPath_visibleEndpoint period vis p).symm
  have hZm : Measurable Z :=
    ((continuous_apply vis).comp
        (continuous_basedRealPath_eval continuous_snd continuous_const)).measurable
  have htransport := midpointWeightedMoment_map_measurableEquiv e P Q hPQ Z Z' hZ
  rw [hP, hQ, ← midpointKernelAverage_compProd] at htransport
  change
    (∫ p,
        midpointWeight (midpointRNLog P Q p) *
          Z p ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) ≤
      _
  rw [← htransport]
  exact midpointDoubling_sharedCenter π K L hKL hLK Z hZm hZ₂

end C201.AppendixB
