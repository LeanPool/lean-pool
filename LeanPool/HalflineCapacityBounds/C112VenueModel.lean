/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.HilbertParticleTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.FunProp

/-! Shared physical and spectral definitions for C112 v0.6 Theorem 1 and Proposition 1. -/

@[expose] public section

noncomputable section

namespace C112

open MeasureTheory Set Filter
open scoped ComplexConjugate

/-- The complex `L²` Hilbert space on the full real line. -/
abbrev FullLine := Lp ℂ 2 (volume : Measure ℝ)

theorem multiplier_memLp (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hbound : ∀ u, ‖m u‖ ≤ 1) (f : FullLine) :
    MemLp (fun u => m u * f u) 2 volume := by
  refine (Lp.memLp f).of_le_mul (c := 1) (hm.mul (Lp.aestronglyMeasurable f)) ?_
  exact Eventually.of_forall fun u => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound u) (norm_nonneg _)

/-- Multiplication by an explicitly bounded measurable function on full-line L². -/
def momentumMultiplier (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hbound : ∀ u, ‖m u‖ ≤ 1) : FullLine →L[ℂ] FullLine :=
  LinearMap.mkContinuous
    { toFun := fun f => (multiplier_memLp m hm hbound f).toLp (fun u => m u * f u)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(multiplier_memLp m hm hbound (f + g)).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((multiplier_memLp m hm hbound f).toLp (fun u => m u * f u))
            ((multiplier_memLp m hm hbound g).toLp (fun u => m u * g u)),
          (multiplier_memLp m hm hbound f).coeFn_toLp,
          (multiplier_memLp m hm hbound g).coeFn_toLp] with u hfg ha hadd hf hg
        rw [hfg, hadd]
        change m u * (f + g) u = _ + _
        change (f + g) u = f u + g u at ha
        rw [ha, hf, hg, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(multiplier_memLp m hm hbound (c • f)).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((multiplier_memLp m hm hbound f).toLp (fun u => m u * f u)),
          (multiplier_memLp m hm hbound f).coeFn_toLp] with u hcf hsc hs hf
        simp only [RingHom.id_apply]
        rw [hcf, hs]
        change m u * (c • f) u = c * _
        change (c • f) u = c * f u at hsc
        rw [hsc, hf, mul_left_comm] } 1 (by
    intro f
    rw [one_mul]
    change ‖(multiplier_memLp m hm hbound f).toLp (fun u => m u * f u)‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
    apply eLpNorm_mono_ae ((hm.mul (Lp.aestronglyMeasurable f)))
    apply Eventually.of_forall
    intro u
    change ‖m u * f u‖ ≤ ‖f u‖
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound u) (norm_nonneg (f u)))

/-- The sharp momentum or position cut is multiplication by a characteristic function. -/
def lineCut (s : Set ℝ) (hs : MeasurableSet s) : FullLine →L[ℂ] FullLine :=
  momentumMultiplier (s.indicator fun _ => (1 : ℂ))
    ((measurable_const.indicator hs).aestronglyMeasurable)
    (fun u => by by_cases hu : u ∈ s <;> simp [hu])

/-- The free evolution phase at signed midpoint time, with τ = ±1 at the endpoints. -/
def freePhase (τ : ℝ) (u : ℝ) : ℂ := Complex.exp ((-(τ * u ^ 2) : ℝ) * Complex.I)

theorem freePhase_norm (τ u : ℝ) : ‖freePhase τ u‖ = 1 := by
  have h (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  exact h _

/-- Actual Fourier-space free propagation at the signed midpoint time. -/
def freePropagation (τ : ℝ) : FullLine →L[ℂ] FullLine :=
  momentumMultiplier (freePhase τ) (by unfold freePhase; fun_prop) (fun u => (freePhase_norm τ
    u).le)

/-- Position wavefunction at signed midpoint time in the inverse-Fourier coordinate. -/
def positionAt (τ : ℝ) : FullLine →L[ℂ] FullLine :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap *
    freePropagation τ

/-- Heisenberg left-half-line projection at signed midpoint time. -/
def leftProjectionAt (τ : ℝ) : FullLine →L[ℂ] FullLine :=
  (positionAt τ).adjoint * lineCut (Iio (0 : ℝ)) measurableSet_Iio * positionAt τ

/-- Corrected physical observable, equation (3). -/
def correctedBackflow : FullLine →L[ℂ] FullLine :=
  leftProjectionAt 1 - leftProjectionAt (-1) - lineCut (Iio (0 : ℝ)) measurableSet_Iio

/-- The complex `L²` space for Lebesgue measure restricted to a region. -/
abbrev LineRegion (s : Set ℝ) := Lp ℂ 2 (volume.restrict s)

theorem extendRegion_memLp (s : Set ℝ) (hs : MeasurableSet s) (f : LineRegion s) :
    MemLp (s.indicator fun u => f u) 2 volume :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)

/-- Literal zero extension embeds any measurable momentum region isometrically. -/
def extendRegion (s : Set ℝ) (hs : MeasurableSet s) : LineRegion s →ₗᵢ[ℂ] FullLine where
  toFun f := (extendRegion_memLp s hs f).toLp (s.indicator fun u => f u)
  map_add' f g := by
    apply Lp.ext
    have hsum := (ae_restrict_iff' hs).mp (Lp.coeFn_add f g)
    filter_upwards [hsum, (extendRegion_memLp s hs (f + g)).coeFn_toLp,
      (extendRegion_memLp s hs f).coeFn_toLp, (extendRegion_memLp s hs g).coeFn_toLp,
      Lp.coeFn_add ((extendRegion_memLp s hs f).toLp (s.indicator fun u => f u))
        ((extendRegion_memLp s hs g).toLp (s.indicator fun u => g u))]
      with u hab hfg hf hg hout
    rw [hfg, hout]
    change s.indicator (fun u => (f + g) u) u = _ + _
    rw [hf, hg]
    by_cases hu : u ∈ s
    · simpa [hu] using hab hu
    · simp [hu]
  map_smul' c f := by
    apply Lp.ext
    have hsmul := (ae_restrict_iff' hs).mp (Lp.coeFn_smul c f)
    filter_upwards [hsmul, (extendRegion_memLp s hs (c • f)).coeFn_toLp,
      (extendRegion_memLp s hs f).coeFn_toLp,
      Lp.coeFn_smul c ((extendRegion_memLp s hs f).toLp (s.indicator fun u => f u))]
      with u hcf h₁ hf h₂
    simp only [RingHom.id_apply]
    rw [h₁, h₂]
    change s.indicator (fun u => (c • f) u) u = c * _
    rw [hf]
    by_cases hu : u ∈ s
    · simpa [hu] using hcf hu
    · simp [hu]
  norm_map' f := by
    change ‖(extendRegion_memLp s hs f).toLp (s.indicator fun u => f u)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

/-- The physical half-line Hilbert space is the one on actual Lebesgue u > 0. -/
abbrev PositiveMomentumL2 := LineRegion (Ioi (0 : ℝ))

/-- Isometric inclusion of the physical positive-momentum half-line. -/
def positiveMomentumInclusion : PositiveMomentumL2 →L[ℂ] FullLine :=
  (extendRegion _ measurableSet_Ioi).toContinuousLinearMap

/-- Ordinary backflow on the original half-line, using the physical endpoints. -/
def ordinaryBackflow : PositiveMomentumL2 →L[ℂ] PositiveMomentumL2 :=
  positiveMomentumInclusion.adjoint ∘L (leftProjectionAt 1 - leftProjectionAt (-1)) ∘L
    positiveMomentumInclusion

/-- Lebesgue measure restricted to the open interval from `a` to `b`. -/
abbrev BandMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)
/-- The complex `L²` space on the open band from `a` to `b`. -/
abbrev BandL2 (a b : ℝ) := Lp ℂ 2 (BandMeasure a b)
/-- The complex `L²` space on the normalized time interval. -/
abbrev BandTimeL2 := BandL2 (-1) 1

/-- Inclusion of a bounded region into the original half-line, as realized
by full-line zero extension followed by restriction to positive momentum. -/
def bandInclusion (a b : ℝ) : BandL2 a b →L[ℂ] PositiveMomentumL2 :=
  positiveMomentumInclusion.adjoint ∘L
    (extendRegion (Ioo a b) measurableSet_Ioo).toContinuousLinearMap

/-- The ordinary continuum observable compressed to the actual positive band. -/
def ordinaryBandCompression (a b : ℝ) : BandL2 a b →L[ℂ] BandL2 a b :=
  (bandInclusion a b).adjoint ∘L ordinaryBackflow ∘L bandInclusion a b

end C112

namespace C112.Hilbert

open InnerProductSpace ContinuousLinearMap Module Module.End
open scoped ComplexOrder ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Basis index set selected within the complete, closed μ eigenspace. -/
def densityEigenspaceBasisSet (G : H →L[ℂ] H) (μ : ℂ) :
    Set (eigenspace G.toLinearMap μ) :=
  Classical.choose (exists_hilbertBasis (𝕜 := ℂ) (E := eigenspace G.toLinearMap μ))

/-- Genuine local Hilbert basis, including the kernel at μ=0. -/
def densityEigenspaceBasis (G : H →L[ℂ] H) (μ : ℂ) :
    HilbertBasis (densityEigenspaceBasisSet G μ) ℂ (eigenspace G.toLinearMap μ) :=
  Classical.choose (Classical.choose_spec
    (exists_hilbertBasis (𝕜 := ℂ) (E := eigenspace G.toLinearMap μ)))

/-- Each eigenspace contributes one index for every vector in its local basis.
Thus repeated eigenvalues are retained with their Hilbert multiplicity. -/
def DensityEigenIndex (G : H →L[ℂ] H) := Σ μ : ℂ, densityEigenspaceBasisSet G μ

/-- The actual local basis eigenvector included in the ambient Hilbert space. -/
def densityEigenvector (G : H →L[ℂ] H) (i : DensityEigenIndex G) : H :=
  densityEigenspaceBasis G i.1 i.2

/-- Actual real occupation attached to each basis vector, with multiplicity. -/
def densityOccupation (G : H →L[ℂ] H) (i : DensityEigenIndex G) : ℝ := i.1.re

/-- The actual signed diagonal expectation of a bounded observable evaluated
on the images of an orthonormal basis under the square root of the density. -/
def signedObservableTrace (b : HilbertBasis ι ℂ H) (D G : H →L[ℂ] H) : ℝ :=
  ∑' i, (⟪CFC.sqrt G (b i), D (CFC.sqrt G (b i))⟫ : ℂ).re

/-- The density occupying exactly the selected orthonormal orbitals. -/
def filledDensity (v : κ → H) (s : Finset κ) : H →L[ℂ] H :=
  ∑ i ∈ s, rankOne ℂ (v i) (v i)

end C112.Hilbert

namespace C112

open InnerProductSpace ContinuousLinearMap Hilbert
open scoped ComplexOrder ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- The CFC positive part elaborated over the complex Hilbert interface.
This instantiates the same operation on concrete L² spaces. -/
def Hilbert.positiveOperatorPart (D : H →L[ℂ] H) : H →L[ℂ] H := D⁺

/-- The trace-class, spectral, and variational conclusions for one of
the actual continuum backflow operators. -/
structure ContinuumBackflowConclusion (b : HilbertBasis ι ℂ H) (D : H →L[ℂ] H) : Prop where
  positiveTrace_ne_top : positiveParticleTrace b D⁺ ≠ ∞
  positivePart_traceClass :
    let terms := fun i => rankOne ℂ (CFC.sqrt D⁺ (b i)) (CFC.sqrt D⁺ (b i))
    Summable (fun i => ‖terms i‖) ∧ HasSum terms D⁺
  infinitelyMany_positiveModes : {i : DensityEigenIndex D⁺ | 0 < densityOccupation D⁺ i}.Infinite
  positiveModes_eigen :
    Orthonormal ℂ (densityEigenvector D⁺) ∧
      ∀ i : DensityEigenIndex D⁺, 0 < densityOccupation D⁺ i →
        D (densityEigenvector D⁺ i) = (densityOccupation D⁺ i : ℂ) • densityEigenvector D⁺ i
  fixedParticle_filling :
    ∀ N : ℕ, ∃ s : Finset (DensityEigenIndex D⁺), s.card = N ∧
      (∀ i ∈ s, 0 < densityOccupation D⁺ i) ∧
      (∀ i ∈ s, ∀ j ∉ s, densityOccupation D⁺ j ≤ densityOccupation D⁺ i) ∧
      IsGreatest {value : ℝ | ∃ G : H →L[ℂ] H,
        G.IsPositive ∧ (1 - G).IsPositive ∧ positiveParticleTrace b G = (N : ℝ≥0∞) ∧
        signedObservableTrace b D G = value}
        (∑ i ∈ s, densityOccupation D⁺ i) ∧
      let G := filledDensity (densityEigenvector D⁺) s
      G.IsPositive ∧ (1 - G).IsPositive ∧ positiveParticleTrace b G = (N : ℝ≥0∞) ∧
        signedObservableTrace b D G = ∑ i ∈ s, densityOccupation D⁺ i
  fixedParticle_capacity :
    IsLUB {value : ℝ | ∃ N : ℕ, ∃ G : H →L[ℂ] H,
      G.IsPositive ∧ (1 - G).IsPositive ∧ positiveParticleTrace b G = (N : ℝ≥0∞) ∧
        signedObservableTrace b D G = value}
      (positiveParticleTrace b D⁺).toReal
  finiteMean_capacity :
    IsLUB {value : ℝ | ∃ G : H →L[ℂ] H,
      G.IsPositive ∧ (1 - G).IsPositive ∧ positiveParticleTrace b G ≠ ∞ ∧
        signedObservableTrace b D G = value}
      (positiveParticleTrace b D⁺).toReal
  finiteMean_strict :
    ∀ G : H →L[ℂ] H, G.IsPositive → (1 - G).IsPositive → positiveParticleTrace b G ≠ ∞ →
      signedObservableTrace b D G < (positiveParticleTrace b D⁺).toReal

end C112

end
end
