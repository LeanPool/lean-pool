/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Instances.Matrix

/-! Finite Hilbert basis compressions of correlation kernels: Parseval at the
actual observation features, with the physics' complex-conjugation convention. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate InnerProductSpace
namespace C182Rank

section Parseval
variable {E ι Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficient of a feature along one vector of the Hilbert basis. -/
def frameCoefficient (b : HilbertBasis ι ℂ E) (e : Y → E) (j : ι) (y : Y) : ℂ :=
  ⟪b j, e y⟫_ℂ

/-- The feature inner product restricted to the basis coordinates in `J`. -/
def projectedObservation (b : HilbertBasis ι ℂ E) (e : Y → E)
    (J : Finset ι) (a c : Y) : ℂ :=
  ∑ j ∈ J, conj (frameCoefficient b e j a) * frameCoefficient b e j c

theorem projectedObservation_tendsto (b : HilbertBasis ι ℂ E) (e : Y → E) (a c : Y) :
    Tendsto (fun J : Finset ι => projectedObservation b e J a c) atTop
      (𝓝 ⟪e a, e c⟫_ℂ) := by
  simpa only [projectedObservation, frameCoefficient, inner_conj_symm, HasSum,
      SummationFilter.unconditional_filter] using
    (b.hasSum_inner_mul_inner (e a) (e c))

theorem projectedObservation_det_tendsto (b : HilbertBasis ι ℂ E) (e : Y → E)
    {n : ℕ} (v : Fin n → Y) :
    Tendsto
      (fun J : Finset ι => (Matrix.of fun i j => projectedObservation b e J (v i) (v j)).det)
      atTop (𝓝 (Matrix.of fun i j => ⟪e (v i), e (v j)⟫_ℂ).det) := by
  have h : Tendsto (fun J : Finset ι => (Matrix.of fun i j => projectedObservation b e J (v i) (v
      j)))
      atTop (𝓝 (Matrix.of fun i j => ⟪e (v i), e (v j)⟫_ℂ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => projectedObservation_tendsto b e (v
        i) (v j)
  exact continuous_id.matrix_det.continuousAt.tendsto.comp h

theorem projectedObservation_det_tendsto_of_cofinal (b : HilbertBasis ι ℂ E) (e : Y → E)
    (J : ℕ → Finset ι) (hJ : Tendsto J atTop atTop)
    {n : ℕ} (v : Fin n → Y) :
    Tendsto
      (fun l : ℕ => (Matrix.of fun i j => projectedObservation b e (J l) (v i) (v j)).det)
      atTop (𝓝 (Matrix.of fun i j => ⟪e (v i), e (v j)⟫_ℂ).det) :=
  (projectedObservation_det_tendsto b e v).comp hJ

end Parseval

section IntegralFeature
variable {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
variable (T : X → Y → ℂ)

/-- The L² feature given by conjugating the amplitude at observation point `y`. -/
def observationFeature (h : ∀ y, MemLp (fun p => conj (T p y)) 2 μ) (y : Y) :
    Lp ℂ 2 μ :=
  (h y).toLp _

theorem observationFeature_ae (h : ∀ y, MemLp (fun p => conj (T p y)) 2 μ) (y : Y) :
    ⇑(observationFeature μ T h y) =ᵐ[μ] fun p => conj (T p y) :=
  (h y).coeFn_toLp

theorem observationFeature_inner (h : ∀ y, MemLp (fun p => conj (T p y)) 2 μ) (a c : Y) :
    ⟪observationFeature μ T h a, observationFeature μ T h c⟫_ℂ =
      ∫ p, T p a * conj (T p c) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [observationFeature_ae μ T h a, observationFeature_ae μ T h c] with p ha hc
  rw [ha, hc, RCLike.inner_apply', Complex.conj_conj]

theorem observationFeature_frameCoefficient {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (h : ∀ y, MemLp (fun p => conj (T p y)) 2 μ) (j : ι) (y : Y) :
    frameCoefficient b (observationFeature μ T h) j y =
      conj (∫ p, T p y * b j p ∂μ) := by
  rw [frameCoefficient, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [observationFeature_ae μ T h y] with p hp
  rw [hp, RCLike.inner_apply', map_mul, mul_comm]

theorem observationFeature_memLp_of_bound [IsFiniteMeasure μ] [MeasurableSpace Y]
    (hm : Measurable (Function.uncurry T)) {C : ℝ} (hb : ∀ p y, ‖T p y‖ ≤ C) :
    ∀ y, MemLp (fun p => conj (T p y)) 2 μ := by
  intro y
  have hy : Measurable (fun p => T p y) :=
    hm.comp (measurable_id.prodMk measurable_const)
  exact MemLp.of_bound (Complex.continuous_conj.measurable.comp hy).aestronglyMeasurable
    C (Eventually.of_forall fun p => by simpa only [Complex.norm_conj] using hb p y)

end IntegralFeature

end C182Rank
