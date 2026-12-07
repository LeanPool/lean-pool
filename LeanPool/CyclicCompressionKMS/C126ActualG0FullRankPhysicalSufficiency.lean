/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualFullRankPhysicalSufficiency
public import LeanPool.CyclicCompressionKMS.C126ActualG0FiniteIndexCyclicBindingDraft

/-!
DRE1 disconnected-group full-rank sufficient achievability. The symmetry
condition is the literal full source stabilizer intersected with G0. Ordinary
ambient representations are restricted to G0; the catalyst representation is
then induced by the accepted finite-index construction. No arbitrary G0
representation is asserted to extend unchanged.

The preparation nu differs from the reference target sigma. Every ambient
object below is the SAME accepted actual finite-index object at nu. Exact
component embedding transports the trace distance to sigma tensor the ENTIRE
ambient catalyst, including the coset and cyclic flag registers, without an
index factor. The source density need not be faithful. This is a qualitative
sufficiency theorem, with no necessity, rate, resource, or MI claim.
-/

@[expose] public section

noncomputable section
namespace C126ActualG0FullRankPhysicalSufficiency

open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126CompactOrbitAccuracyDraft C126HaarOrbitDataDraft
open C126ActualFullStabilizerCyclicFamilyDraft
open C126FullStabilizerFiniteIndexInputDraft
open C126ActualG0FiniteIndexCyclicBindingDraft
open C126FiniteIndexEmbeddingTransportDraft
open C126ActualSeedMeanInvariantSpace
open C126ContinuousCyclicCorrelation C126ContinuousWholeCatalystSeparability
open scoped Matrix MatrixOrder ComplexOrder Topology Kronecker
attribute [local instance] Classical.propDecidable

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [LocallyConnectedSpace G] [Fintype T]
variable {d : ℕ}
local notation "K₀" => Subgroup.connectedComponentOfOne G

local instance identityComponentCompact : CompactSpace K₀ := by
  have hc : IsClosed (K₀ : Set G) := isClosed_connectedComponent
  exact isCompact_iff_compactSpace.mp hc.isCompact
/-- The Borel measurable structure on the identity component used by the full-rank construction. -/
local instance identityComponentMeasurable : MeasurableSpace K₀ := borel K₀
local instance identityComponentBorel : BorelSpace K₀ := ⟨rfl⟩
local instance identityComponentFiniteIndex : Subgroup.FiniteIndex K₀ :=
  C126NonnormalFiniteIndex.identityComponent_finiteIndex G
attribute [local instance] C126ActualG0FiniteIndexCyclicBindingDraft.identityCosetFintype

variable (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

local notation "U₀" => restrictedRep K₀ US hUS
local notation "V₀" => restrictedRep K₀ UT hUT

omit [T2Space G] in
/-- Reference sigma and preparation nu are separate. This is equality for the
literal ambient output and ENTIRE ambient catalyst, with no index factor. -/
theorem ambient_reference_distance (ν σ : Mat T) (m : ℕ) :
    distance (ambientOutput US hUS UT hUT ρ ν hd hρ m)
        (Matrix.of σ ⊗ₖ ambientTau US hUS UT hUT ρ ν hd hρ m) =
      distance (jointOutput U₀ V₀ ρ ν hd hρ m)
        (tensor σ (catalystState U₀ V₀ ρ ν hd hρ m)) := by
  rw [ambientOutput_eq_place]
  change distance
    (C126NonnormalFiniteIndex.place (C126NonnormalFiniteIndex.identityCoset K₀)
      (Matrix.of (jointOutput U₀ V₀ ρ ν hd hρ m)))
    (Matrix.of σ ⊗ₖ C126NonnormalFiniteIndex.embedState
      (C126NonnormalFiniteIndex.identityCoset K₀)
        (Matrix.of (catalystState U₀ V₀ ρ ν hd hρ m))) = _
  rw [C126NonnormalFiniteIndex.tensor_embedState, distance_place]
  rfl

omit [T2Space G] in
/-- Complete positivity of the same finite Kraus map on arbitrary positive
inputs and every finite reference system. -/
theorem ambientChannel_completely_positive (ν : Mat T) (m : ℕ)
    (W : Type) [Finite W]
    (Z : Rect (W × (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m))
      (W × (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)))
    (hZ : Z.PosSemidef) :
    (amplify (ambientChannel US hUS UT hUT ρ ν m) Z).PosSemidef :=
  amplify_applyKraus_posSemidef (ambientKraus US hUS UT hUT ρ ν m) Z hZ

omit [T2Space G] in
include hd in
/-- Trace preservation on all complex inputs of the same actual map. -/
theorem ambientChannel_trace (ν : Mat T) (hν : Density (Matrix.of ν)) (m : ℕ)
    (X : Rect (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
      (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)) :
    Matrix.trace (ambientChannel US hUS UT hUT ρ ν m X) = Matrix.trace X :=
  applyKraus_trace (ambientKraus US hUS UT hUT ρ ν m)
    (ambientKraus_complete US hUS UT hUT ρ ν hd hν m) X

omit [T2Space G] in
/-- DRE1 full-rank sufficient achievability for compact Hausdorff locally
connected G. The exact criterion is h in H_rho intersect G0 implies h fixes
sigma, including every residual component of that intersection. For every
delta>0, the actual corrected G0 seed and the same induced ambient physical
construction emit sigma EXACTLY, return the ENTIRE ambient catalyst EXACTLY,
and have finite separable output within delta of sigma tensor that catalyst.
All-input CPTP and ambient G-covariance are proved for that same channel. -/
theorem fullRank_exact_physical_achievability (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hσfull : (Matrix.of σ).PosDef)
    (hH : ∀ g : G, g ∈ K₀ →
      conjugate (US g : Matrix (Fin d) (Fin d) ℂ) (Matrix.of ρ) = Matrix.of ρ →
      conjugate (UT g : Matrix T T ℂ) (Matrix.of σ) = Matrix.of σ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (ν : Mat T),
      Density (Matrix.of ν) ∧ (Matrix.of ν).PosDef ∧ IsUnit (Matrix.of ν) ∧
      FullStabilizerInclusion U₀ V₀ ρ ν ∧
      familyMean U₀ V₀ ρ hd hρ (m + 1) ν = σ ∧
      Continuous (ambientCatalystHom US hUS UT hUT m) ∧
      Density (ambientTau US hUS UT hUT ρ ν hd hρ m) ∧
      Complete (ambientKraus US hUS UT hUT ρ ν m) ∧
      (∀ (W : Type) [Fintype W],
        ∀ (Z : Rect (W × (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m))
          (W × (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m))),
          Z.PosSemidef → (amplify (ambientChannel US hUS UT hUT ρ ν m) Z).PosSemidef) ∧
      (∀ X : Rect (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
          (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m),
        Matrix.trace (ambientChannel US hUS UT hUT ρ ν m X) = Matrix.trace X) ∧
      (∀ (g : G) (X : Rect (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
          (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)),
        ambientChannel US hUS UT hUT ρ ν m
          (((US g : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
            (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ)) * X *
            ((US g : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
              (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ))ᴴ) =
          ((UT g : Matrix T T ℂ) ⊗ₖ
            (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ)) *
            ambientChannel US hUS UT hUT ρ ν m X *
              ((UT g : Matrix T T ℂ) ⊗ₖ
                (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ))ᴴ) ∧
      (∀ X : Rect (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
          (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m),
        ambientChannel US hUS UT hUT ρ ν m X =
          applyKraus (ambientKraus US hUS UT hUT ρ ν m) X) ∧
      ambientChannel US hUS UT hUT ρ ν m
          (Matrix.of ρ ⊗ₖ ambientTau US hUS UT hUT ρ ν hd hρ m) =
        ambientOutput US hUS UT hUT ρ ν hd hρ m ∧
      Density (ambientOutput US hUS UT hUT ρ ν hd hρ m) ∧
      C126NonnormalFiniteIndex.leftMarginal
          (ambientOutput US hUS UT hUT ρ ν hd hρ m) =
        ambientTau US hUS UT hUT ρ ν hd hρ m ∧
      C126NonnormalFiniteIndex.rightMarginal
          (ambientOutput US hUS UT hUT ρ ν hd hρ m) = Matrix.of σ ∧
      Separable (ambientOutput US hUS UT hUT ρ ν hd hρ m) ∧
      distance (ambientOutput US hUS UT hUT ρ ν hd hρ m)
        (Matrix.of σ ⊗ₖ ambientTau US hUS UT hUT ρ ν hd hρ m) < δ := by
  have hfixed := actual_restricted_full_stabilizer US hUS UT hUT ρ σ hH
  obtain ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean,
    _hlocalTau, _hlocalKraus, _hlocalCP, _hlocalTrace, _hlocalCov,
    _hlocalMap, _hlocalOutput, _hlocalDensity, _hlocalReturn, hlocalEmit,
    _hlocalSep, hlocalDistance⟩ :=
    C126ActualFullRankPhysicalSufficiency.fullRank_exact_physical_achievability
      U₀ V₀ ρ hd hρ σ hσ hσfull hfixed δ hδ
  have hemit : C126NonnormalFiniteIndex.rightMarginal
      (ambientOutput US hUS UT hUT ρ ν hd hρ m) = Matrix.of σ := by
    rw [ambientOutput_eq_place, C126NonnormalFiniteIndex.rightMarginal_place]
    exact congrArg Matrix.of hlocalEmit
  refine ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean,
    ambientCatalystHom_continuous US hUS UT hUT m,
    ambientTau_density US hUS UT hUT ρ ν hd hρ hν m,
    ambientKraus_complete US hUS UT hUT ρ ν hd hν m,
    (fun W _ Z hZ => ambientChannel_completely_positive US hUS UT hUT ρ ν m W Z hZ),
    ambientChannel_trace US hUS UT hUT ρ hd ν hν m,
    ambientChannel_covariant US hUS UT hUT ρ ν hd hν m,
    (fun _ => rfl), rfl,
    ambientOutput_density US hUS UT hUT ρ ν hd hρ hν m,
    ambient_whole_return US hUS UT hUT ρ ν hd hρ hν m, hemit,
    ambientOutput_separable US hUS UT hUT ρ ν hd hρ hν m, ?_⟩
  rw [ambient_reference_distance]
  exact hlocalDistance

end C126ActualG0FullRankPhysicalSufficiency
