/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualSameHaarLawAccuracyDraft
public import LeanPool.CyclicCompressionKMS.C126TraceNormProducts

/-!
DRE2 corrected-risk transfer for the literal source-only IC/Haar law.
The trace norm remains the accepted singular-value sum. Its conjugation
invariance is proved from the actual positive Gram square root, rather than
assumed. The prepared seed nu and reference target sigma stay distinct.
No mean-bias bound is substituted for the integral orbit risk.
-/

@[expose] public section

noncomputable section
namespace C126ActualCorrectedRisk

open MeasureTheory
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualSameHaarLawAccuracyDraft C126ContinuousCyclicCorrelation
open C126TraceNormCore C126TraceNormProducts C126TraceNormContinuity
open C126SameLawAccuracyRealDraft
open scoped Matrix ComplexOrder MatrixOrder

attribute [local instance] Classical.propDecidable

section Norm
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Conjugation preserves products when the conjugating matrix is unitary.
Only its left-unitary identity is needed by the proof. -/
theorem conjugate_mul (W X Y : Matrix A A ℂ) (hW : Wᴴ * W = 1) :
    conjugate W X * conjugate W Y = conjugate W (X * Y) := by
  unfold conjugate
  calc
    (W * X * Wᴴ) * (W * Y * Wᴴ) = W * X * (Wᴴ * W) * Y * Wᴴ := by
      simp only [Matrix.mul_assoc]
    _ = W * (X * Y) * Wᴴ := by simp only [hW, Matrix.mul_one, Matrix.mul_assoc]

omit [DecidableEq A] in
theorem conjugate_conjTranspose (W X : Matrix A A ℂ) :
    (conjugate W X)ᴴ = conjugate W Xᴴ := by
  simp only [conjugate, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The actual Gram matrix, before applying any norm or functional calculus. -/
theorem conjugate_gram (W X : Matrix A A ℂ) (hW : Wᴴ * W = 1) :
    (conjugate W X)ᴴ * conjugate W X = conjugate W (Xᴴ * X) := by
  rw [conjugate_conjTranspose, conjugate_mul W Xᴴ X hW]

/-- Positive-root uniqueness gives the actual square-root transport. -/
theorem sqrt_conjugate (W X : Matrix A A ℂ) (hW : Wᴴ * W = 1)
    (hX : X.PosSemidef) :
    CFC.sqrt (conjugate W X) = conjugate W (CFC.sqrt X) := by
  apply CFC.sqrt_unique
  · rw [conjugate_mul W (CFC.sqrt X) (CFC.sqrt X) hW,
      CFC.sqrt_mul_sqrt_self X hX.nonneg]
  · have hSqrt := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
    exact (hSqrt.mul_mul_conjTranspose_same W).nonneg

/-- Actual sum-of-singular-values invariance at arbitrary complex matrices.
This is derived, not supplied as a unitary-invariant-norm hypothesis. -/
theorem traceNorm_conjugate (W X : Matrix A A ℂ) (hW : Wᴴ * W = 1) :
    traceNorm (conjugate W X) = traceNorm X := by
  rw [traceNorm_eq_trace_sqrt, conjugate_gram W X hW,
    sqrt_conjugate W (Xᴴ * X) hW (Matrix.posSemidef_conjTranspose_mul_self X),
    traceNorm_eq_trace_sqrt]
  unfold conjugate
  rw [Matrix.trace_mul_cycle, hW, Matrix.one_mul]

/-- The same unitary preserves the distance between two arbitrary matrices. -/
theorem distance_conjugate (W X Y : Matrix A A ℂ) (hW : Wᴴ * W = 1) :
    distance (conjugate W X) (conjugate W Y) = distance X Y := by
  unfold distance
  have heq : conjugate W X - conjugate W Y = conjugate W (X - Y) := by
    simp only [conjugate, Matrix.mul_sub, Matrix.sub_mul]
  erw [heq, traceNorm_conjugate W (X - Y) hW]
  rfl

omit [DecidableEq A] in
/-- Trace-distance triangle inequality at arbitrary complex matrices. -/
theorem distance_triangle (X Y Z : Mat A) :
    distance X Z ≤ distance X Y + distance Y Z := by
  have h := traceNorm_add_le (X - Y) (Y - Z)
  have heq : (X - Y) + (Y - Z) = X - Z := by abel
  rw [heq] at h
  unfold distance
  linarith

end Norm

section Family
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

/-- The discrete topology on the finite sample space for the corrected-risk estimate. -/
local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
/-- The measurable structure on the finite sample space for the corrected-risk estimate. -/
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleBorel d N

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The same actual family unitary carries the difference of the two seeds. -/
theorem familyTheta_seed_distance (N : ℕ) (ν σ : Mat T)
    (q : G × Sample d N) :
    distance (familyTheta U V ρ ν N q) (familyTheta U V ρ σ N q) =
      distance ν σ := by
  rcases q with ⟨g,z⟩
  rw [familyTheta_orbit, familyTheta_orbit]
  exact distance_conjugate (V.matrix (g * estimate U ρ N z))
    (Matrix.of ν) (Matrix.of σ) (V.unitary _).1

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Pointwise corrected loss keeps sigma as the reference target.
No physicalness hypothesis is required by this norm identity and triangle bound. -/
theorem family_corrected_loss_le (N : ℕ) (ν σ : Mat T)
    (q : G × Sample d N) :
    distance (familyTheta U V ρ ν N q) σ ≤
      distance (familyTheta U V ρ σ N q) σ + distance ν σ := by
  calc
    distance (familyTheta U V ρ ν N q) σ ≤
        distance (familyTheta U V ρ ν N q) (familyTheta U V ρ σ N q) +
          distance (familyTheta U V ρ σ N q) σ := distance_triangle _ _ _
    _ = distance (familyTheta U V ρ σ N q) σ + distance ν σ := by
      rw [familyTheta_seed_distance]
      exact add_comm _ _

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Cross-reference loss is continuous even when preparation and target differ. -/
theorem corrected_loss_continuous (N : ℕ) (ν σ : Mat T) :
    Continuous (fun q : G × Sample d N => distance (familyTheta U V ρ ν N q) σ) := by
  change Continuous (fun q : G × Sample d N => traceNorm
    (familyTheta U V ρ ν N q - σ) / 2)
  exact (continuous_traceNorm.comp
    ((familyTheta_continuous U V ρ ν N).sub continuous_const)).div_const 2

omit [T2Space G] in
/-- Integrability is derived from compact continuity under the actual law. -/
theorem corrected_loss_integrable (N : ℕ) (ν σ : Mat T) :
    Integrable (fun q => distance (familyTheta U V ρ ν N q) σ)
      (familyLaw U ρ hd hρ N) := by
  let := familyLaw_probability U ρ hd hρ N
  exact real_integrable_of_compact_continuous _ _
    (corrected_loss_continuous U V ρ N ν σ)

omit [T2Space G] in
/-- DRE2's genuine corrected-risk transfer for the SAME literal law and
unitary estimator family. In particular it applies to physical nu and sigma.
The reference is sigma; the prepared seed is nu. The law has total mass one,
so no dimension, output-count or extra factor-two loss appears. -/
theorem family_corrected_risk_le (N : ℕ) (ν σ : Mat T) :
    error (familyLaw U ρ hd hρ N) (familyTheta U V ρ ν N) σ ≤
      familyError U V ρ σ hd hρ N + traceNorm (ν - σ) / 2 := by
  let := familyLaw_probability U ρ hd hρ N
  rw [error_eq_integral_distance]
  unfold familyError
  rw [error_eq_integral_distance]
  have hmono := integral_mono
    (corrected_loss_integrable U V ρ hd hρ N ν σ)
    ((familyLoss_integrable U V ρ σ hd hρ N).add
      (integrable_const (distance ν σ)))
    (family_corrected_loss_le U V ρ N ν σ)
  simp only [Pi.add_apply] at hmono
  rw [integral_add (familyLoss_integrable U V ρ σ hd hρ N)
    (integrable_const (distance ν σ))] at hmono
  simpa [distance] using hmono

omit [T2Space G] in
/-- A correction-distance estimate transfers directly to the genuine risk.
The premise bounds only the physical correction size, never the desired risk. -/
theorem family_corrected_risk_le_of_distance_bound (N : ℕ) (ν σ : Mat T)
    (B : ℝ) (hB : traceNorm (ν - σ) / 2 ≤ B) :
    error (familyLaw U ρ hd hρ N) (familyTheta U V ρ ν N) σ ≤
      familyError U V ρ σ hd hρ N + B :=
  (family_corrected_risk_le U V ρ hd hρ N ν σ).trans (add_le_add le_rfl hB)

end Family
end C126ActualCorrectedRisk
