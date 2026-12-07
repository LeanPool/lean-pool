/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FiniteIndexEmbeddingTransportDraft
public import LeanPool.CyclicCompressionKMS.C126FullStabilizerFiniteIndexInputDraft

/-!
Finite-index binding for the actual identity-component cyclic representation.
No arbitrary subgroup representation is extended. The ambient representation
is the accepted induced representation of the actual restricted cyclic one.
-/

@[expose] public section

noncomputable section
namespace C126ActualG0FiniteIndexCyclicBindingDraft

open Filter C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126CompactOrbitAccuracyDraft C126HaarOrbitDataDraft
open C126ActualFullStabilizerCyclicFamilyDraft
open C126FullStabilizerFiniteIndexInputDraft
open C126FiniteIndexEmbeddingTransportDraft
open C126ContinuousCyclicCorrelation C126ContinuousWholeCatalystSeparability
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology Kronecker
attribute [local instance] Classical.propDecidable

/-- Reconcile proof-irrelevant equality decision procedures at an ordinary unitary-hom boundary. -/
def recastUnitaryHom {H A : Type} [Group H] [Fintype A]
    (dec₁ dec₂ : DecidableEq A)
    (U : H →* @Matrix.unitaryGroup A dec₁ inferInstance ℂ inferInstance inferInstance) :
    H →* @Matrix.unitaryGroup A dec₂ inferInstance ℂ inferInstance inferInstance := by
  have he : dec₁ = dec₂ := Subsingleton.elim _ _
  cases he
  exact U

theorem recastUnitaryHom_matrix {H A : Type} [Group H] [Fintype A]
    (dec₁ dec₂ : DecidableEq A)
    (U : H →* @Matrix.unitaryGroup A dec₁ inferInstance ℂ inferInstance inferInstance)
    (h : H) :
    (recastUnitaryHom dec₁ dec₂ U h : Matrix A A ℂ) = (U h : Matrix A A ℂ) := by
  have he : dec₁ = dec₂ := Subsingleton.elim _ _
  cases he
  rfl

theorem recastUnitaryHom_continuous {H A : Type} [Group H] [TopologicalSpace H] [Fintype A]
    (dec₁ dec₂ : DecidableEq A)
    (U : H →* @Matrix.unitaryGroup A dec₁ inferInstance ℂ inferInstance inferInstance)
    (hU : Continuous U) : Continuous (recastUnitaryHom dec₁ dec₂ U) := by
  have he : dec₁ = dec₂ := Subsingleton.elim _ _
  cases he
  exact hU

/-- Completeness is independent of the proof-irrelevant equality decision procedure. -/
theorem complete_recast {A B R : Type} [Fintype B] [Fintype R]
    (dec₁ dec₂ : DecidableEq A) (V : R → Rect B A)
    (hV : @Complete A B R _ _ dec₁ V) : @Complete A B R _ _ dec₂ V := by
  have he : dec₁ = dec₂ := Subsingleton.elim _ _
  cases he
  exact hV

section ActualIdentityComponent
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [LocallyConnectedSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ}

local notation "K₀" => Subgroup.connectedComponentOfOne G

/-- Compactness is derived from the ACTUAL closed connected component. -/
local instance identityComponentCompact : CompactSpace K₀ := by
  have hc : IsClosed (K₀ : Set G) := isClosed_connectedComponent
  exact isCompact_iff_compactSpace.mp hc.isCompact

/-- Canonical Borel structure, no extra ambient measurability assumption. -/
local instance identityComponentMeasurable : MeasurableSpace K₀ := borel K₀
local instance identityComponentBorel : BorelSpace K₀ := ⟨rfl⟩

local instance identityComponentFiniteIndex :
    Subgroup.FiniteIndex (Subgroup.connectedComponentOfOne G) :=
  C126NonnormalFiniteIndex.identityComponent_finiteIndex G
/-- The finite coset index provided by the finite-index identity component. -/
local instance identityCosetFintype : Fintype (G ⧸ K₀) :=
  (Subgroup.connectedComponentOfOne G).fintypeQuotientOfFiniteIndex

variable (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (σ : Mat T)

local notation "U₀" => restrictedRep K₀ US hUS
local notation "V₀" => restrictedRep K₀ UT hUT

omit [CompactSpace G] [T2Space G] [LocallyConnectedSpace G] in
/-- Includes EVERY residual component in G0; it is not (H_rho)0. -/
theorem actual_restricted_full_stabilizer
    (hH : ∀ g : G, g ∈ K₀ →
      conjugate (US g : Matrix (Fin d) (Fin d) ℂ) (Matrix.of ρ) = Matrix.of ρ →
      conjugate (UT g : Matrix T T ℂ) (Matrix.of σ) = Matrix.of σ) :
    FullStabilizerInclusion U₀ V₀ ρ σ :=
  (restricted_full_stabilizer_iff K₀ US hUS UT hUT ρ σ).2 hH

/-- The finite-index catalyst with an identity-component coset label and a cyclic catalyst index. -/
abbrev AmbientCatalyst (m : ℕ) :=
  C126NonnormalFiniteIndex.Cat (G ⧸ K₀) (Catalyst d T m)

/-- VD is the literal cyclic catalyst homomorphism over G0. -/
def ambientCatalystHom (m : ℕ) :
    G →* Matrix.unitaryGroup (AmbientCatalyst (G := G) (d := d) (T := T) m) ℂ :=
  recastUnitaryHom _ _ (C126NonnormalFiniteIndex.inducedRepresentation K₀
    (classicalUnitaryHom (localCatalystHom K₀ US hUS UT hUT m)))

omit [T2Space G] in
theorem ambientCatalystHom_matrix (m : ℕ) (g : G) :
    (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ) =
      C126NonnormalFiniteIndex.inducedMatrix K₀
        (classicalUnitaryHom (localCatalystHom K₀ US hUS UT hUT m)) g := by
  simp only [ambientCatalystHom, recastUnitaryHom_matrix,
    C126NonnormalFiniteIndex.inducedRepresentation]
  rfl

omit [T2Space G] in
theorem ambientCatalystHom_continuous (m : ℕ) :
    Continuous (ambientCatalystHom US hUS UT hUT m) :=
  recastUnitaryHom_continuous _ _ _
    (C126NonnormalFiniteIndex.continuous_inducedRepresentation K₀
      (C126NonnormalFiniteIndex.identityComponent_open G)
      (classicalUnitaryHom (localCatalystHom K₀ US hUS UT hUT m))
      (classicalUnitaryHom_continuous _ (localCatalystHom_continuous K₀ US hUS UT hUT m)))

/-- The Kraus family obtained by lifting the cyclic family to the ambient group. -/
def ambientKraus (m : ℕ) :
    ((G ⧸ K₀) × CyclicIndex d T m) →
      Rect (T × AmbientCatalyst (G := G) (d := d) (T := T) m)
        (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m) :=
  C126NonnormalFiniteIndex.globalKraus K₀ (classicalUnitaryHom US) (classicalUnitaryHom UT)
    (cyclicKraus U₀ V₀ ρ σ m)

/-- The ambient channel formed from the lifted cyclic Kraus family. -/
def ambientChannel (m : ℕ) :
    Matrix (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
      (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m) ℂ →ₗ[ℂ]
    Matrix (T × AmbientCatalyst (G := G) (d := d) (T := T) m)
      (T × AmbientCatalyst (G := G) (d := d) (T := T) m) ℂ :=
  C126NonnormalFiniteIndex.liftChannel K₀ (classicalUnitaryHom US) (classicalUnitaryHom UT)
    (cyclicKraus U₀ V₀ ρ σ m)

omit [T2Space G] in
theorem ambientKraus_complete (hd : 0 < d) (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Complete (ambientKraus US hUS UT hUT ρ σ m) := by
  exact complete_recast _ _ _
    (C126NonnormalFiniteIndex.globalKraus_complete K₀
      (classicalUnitaryHom US) (classicalUnitaryHom UT) (cyclicKraus U₀ V₀ ρ σ m)
      (complete_recast _ _ _ (cyclicKraus_complete U₀ V₀ ρ σ hd hσ m)))

omit [T2Space G] in
/-- Covariance of the SAME channel for ALL complex inputs. Local covariance
is discharged by the staged cyclic body, not added as a source premise. -/
theorem ambientChannel_covariant (hd : 0 < d) (hσ : Density (Matrix.of σ))
    (m : ℕ) (g : G)
    (X : Matrix (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
      (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m) ℂ) :
    ambientChannel US hUS UT hUT ρ σ m
      (((US g : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
          (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ)) * X *
        (((US g : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
          (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ)))ᴴ) =
    (((UT g : Matrix T T ℂ) ⊗ₖ
        (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ))) *
      ambientChannel US hUS UT hUT ρ σ m X *
        (((UT g : Matrix T T ℂ) ⊗ₖ
          (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ)))ᴴ := by
  simpa only [ambientChannel, C126NonnormalFiniteIndex.globalAction,
    ambientCatalystHom_matrix, classicalUnitaryHom_matrix] using
    C126NonnormalFiniteIndex.liftChannel_covariance K₀
      (classicalUnitaryHom US) (classicalUnitaryHom UT)
      (classicalUnitaryHom (localCatalystHom K₀ US hUS UT hUT m)) (cyclicKraus U₀ V₀ ρ σ m)
      (lift_ready_covariance K₀ US hUS UT hUT ρ σ hd hσ m) g X

variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))

/-- The identity-component catalyst state embedded at the identity coset. -/
def ambientTau (m : ℕ) :
    Matrix (AmbientCatalyst (G := G) (d := d) (T := T) m)
      (AmbientCatalyst (G := G) (d := d) (T := T) m) ℂ :=
  C126NonnormalFiniteIndex.embedState (C126NonnormalFiniteIndex.identityCoset K₀)
    (Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))

/-- The output of the ambient cyclic channel on the source tensored with the embedded catalyst. -/
def ambientOutput (m : ℕ) :
    Matrix (T × AmbientCatalyst (G := G) (d := d) (T := T) m)
      (T × AmbientCatalyst (G := G) (d := d) (T := T) m) ℂ :=
  ambientChannel US hUS UT hUT ρ σ m
    (Matrix.of ρ ⊗ₖ ambientTau US hUS UT hUT ρ σ hd hρ m)

omit [T2Space G] in
theorem ambientTau_density (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Density (ambientTau US hUS UT hUT ρ σ hd hρ m) :=
  C126NonnormalFiniteIndex.embedState_density (C126NonnormalFiniteIndex.identityCoset K₀)
    _ (catalystState_density U₀ V₀ ρ σ hd hρ hσ m)

omit [T2Space G] in
/-- Binds the SAME actual local cyclic output, not a newly postulated output. -/
theorem ambientOutput_eq_place (m : ℕ) :
    ambientOutput US hUS UT hUT ρ σ hd hρ m =
      C126NonnormalFiniteIndex.place (C126NonnormalFiniteIndex.identityCoset K₀)
        (Matrix.of (jointOutput U₀ V₀ ρ σ hd hρ m)) := by
  change C126NonnormalFiniteIndex.liftChannel K₀ (classicalUnitaryHom US) (classicalUnitaryHom UT)
    (cyclicKraus U₀ V₀ ρ σ m)
    (Matrix.of ρ ⊗ₖ C126NonnormalFiniteIndex.embedState
      (C126NonnormalFiniteIndex.identityCoset K₀)
        (Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))) = _
  rw [C126NonnormalFiniteIndex.actual_output]
  change C126NonnormalFiniteIndex.place (C126NonnormalFiniteIndex.identityCoset K₀)
    (cyclicChannel U₀ V₀ ρ σ m
      (Matrix.of ρ ⊗ₖ Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))) = _
  rw [cyclicChannel_on_product]

omit [T2Space G] in
theorem ambientOutput_density (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Density (ambientOutput US hUS UT hUT ρ σ hd hρ m) :=
  C126NonnormalFiniteIndex.output_density K₀ (classicalUnitaryHom US) (classicalUnitaryHom UT)
    (cyclicKraus U₀ V₀ ρ σ m)
    (complete_recast _ _ _ (cyclicKraus_complete U₀ V₀ ρ σ hd hσ m)) (Matrix.of ρ)
    (Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m)) hρ
    (catalystState_density U₀ V₀ ρ σ hd hρ hσ m)

omit [T2Space G] in
/-- ENTIRE enlarged catalyst matrix, including every old catalyst coherence. -/
theorem ambient_whole_return (hσ : Density (Matrix.of σ)) (m : ℕ) :
    C126NonnormalFiniteIndex.leftMarginal
      (ambientOutput US hUS UT hUT ρ σ hd hρ m) =
        ambientTau US hUS UT hUT ρ σ hd hρ m :=
  C126NonnormalFiniteIndex.whole_return K₀ (classicalUnitaryHom US) (classicalUnitaryHom UT)
    (cyclicKraus U₀ V₀ ρ σ m)
    (Matrix.of ρ) (Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))
    (lift_ready_whole_return K₀ US hUS UT hUT ρ σ hd hρ hσ m)

omit [T2Space G] in
theorem ambient_emitted_mean (hσ : Density (Matrix.of σ)) (m : ℕ) :
    C126NonnormalFiniteIndex.rightMarginal
      (ambientOutput US hUS UT hUT ρ σ hd hρ m) =
        Matrix.of (emittedMean U₀ V₀ ρ σ hd hρ m) := by
  change C126NonnormalFiniteIndex.rightMarginal
    (C126NonnormalFiniteIndex.liftChannel K₀ (classicalUnitaryHom US) (classicalUnitaryHom UT)
    (cyclicKraus U₀ V₀ ρ σ m)
      (Matrix.of ρ ⊗ₖ C126NonnormalFiniteIndex.embedState
        (C126NonnormalFiniteIndex.identityCoset K₀)
          (Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m)))) = _
  rw [C126NonnormalFiniteIndex.same_emitted_target]
  exact lift_ready_emitted_mean K₀ US hUS UT hUT ρ σ hd hρ hσ m

omit [T2Space G] in
/-- Local separability is discharged from the staged SAME law/Kraus body. -/
theorem ambientOutput_separable (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Separable (ambientOutput US hUS UT hUT ρ σ hd hρ m) := by
  rw [ambientOutput_eq_place]
  exact separable_place (C126NonnormalFiniteIndex.identityCoset K₀) _
    (actual_output_separable U₀ V₀ ρ σ hd hρ hσ m)

/-- The trace distance from the ambient joint output to the target tensored with the ambient
catalyst. -/
def ambientTargetError (m : ℕ) : ℝ :=
  distance (ambientOutput US hUS UT hUT ρ σ hd hρ m)
    (Matrix.of σ ⊗ₖ ambientTau US hUS UT hUT ρ σ hd hρ m)

/-- The trace distance from the ambient joint output to the product of its emitted marginal and the
ambient catalyst. -/
def ambientCorrelationError (m : ℕ) : ℝ :=
  distance (ambientOutput US hUS UT hUT ρ σ hd hρ m)
    (C126NonnormalFiniteIndex.rightMarginal
      (ambientOutput US hUS UT hUT ρ σ hd hρ m) ⊗ₖ
        ambientTau US hUS UT hUT ρ σ hd hρ m)

/-- The trace distance from the ambient emitted marginal to the desired target. -/
def ambientEmittedError (m : ℕ) : ℝ :=
  distance (C126NonnormalFiniteIndex.rightMarginal
    (ambientOutput US hUS UT hUT ρ σ hd hρ m)) σ

omit [T2Space G] in
theorem ambientTargetError_eq (m : ℕ) :
    ambientTargetError US hUS UT hUT ρ σ hd hρ m = targetError U₀ V₀ ρ σ hd hρ m := by
  unfold ambientTargetError targetError
  rw [ambientOutput_eq_place]
  change distance
    (C126NonnormalFiniteIndex.place (C126NonnormalFiniteIndex.identityCoset K₀)
      (Matrix.of (jointOutput U₀ V₀ ρ σ hd hρ m)))
    (Matrix.of σ ⊗ₖ C126NonnormalFiniteIndex.embedState
      (C126NonnormalFiniteIndex.identityCoset K₀)
        (Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))) = _
  rw [C126NonnormalFiniteIndex.tensor_embedState, distance_place]; rfl

omit [T2Space G] in
theorem ambientCorrelationError_eq (m : ℕ) :
    ambientCorrelationError US hUS UT hUT ρ σ hd hρ m =
      correlationError U₀ V₀ ρ σ hd hρ m := by
  unfold ambientCorrelationError correlationError
  simp only [ambientOutput_eq_place, C126NonnormalFiniteIndex.rightMarginal_place]
  change distance
    (C126NonnormalFiniteIndex.place (C126NonnormalFiniteIndex.identityCoset K₀)
      (Matrix.of (jointOutput U₀ V₀ ρ σ hd hρ m)))
    (C126NonnormalFiniteIndex.rightMarginal
      (Matrix.of (jointOutput U₀ V₀ ρ σ hd hρ m)) ⊗ₖ
        C126NonnormalFiniteIndex.embedState (C126NonnormalFiniteIndex.identityCoset K₀)
          (Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))) = _
  rw [C126NonnormalFiniteIndex.tensor_embedState, distance_place]; rfl

omit [T2Space G] in
theorem ambientEmittedError_eq (m : ℕ) :
    ambientEmittedError US hUS UT hUT ρ σ hd hρ m =
      emittedError U₀ V₀ ρ σ hd hρ m := by
  unfold ambientEmittedError emittedError
  rw [ambientOutput_eq_place, C126NonnormalFiniteIndex.rightMarginal_place]; rfl

omit [T2Space G] in
/-- SAME numerical constants e_(m+1), 2e_(m+1), e_(m+1), without dimension loss. -/
theorem ambient_errors_le (hσ : Density (Matrix.of σ)) (m : ℕ) :
    ambientTargetError US hUS UT hUT ρ σ hd hρ m ≤
        C126ActualSameHaarLawAccuracyDraft.familyError U₀ V₀ ρ σ hd hρ (m + 1) ∧
    ambientCorrelationError US hUS UT hUT ρ σ hd hρ m ≤
        2 * C126ActualSameHaarLawAccuracyDraft.familyError U₀ V₀ ρ σ hd hρ (m + 1) ∧
    ambientEmittedError US hUS UT hUT ρ σ hd hρ m ≤
        C126ActualSameHaarLawAccuracyDraft.familyError U₀ V₀ ρ σ hd hρ (m + 1) := by
  rw [ambientTargetError_eq, ambientCorrelationError_eq, ambientEmittedError_eq]
  exact ⟨targetError_le U₀ V₀ ρ σ hd hρ hσ m,
    correlationError_le U₀ V₀ ρ σ hd hρ hσ m,
    emittedError_le U₀ V₀ ρ σ hd hρ hσ m⟩

omit [T2Space G] in
/-- Actual scalar error convergence under the source's exact intersection
criterion. No desired norm/separability/protocol/convergence premise. -/
theorem ambient_errors_tendsto_zero (hσ : Density (Matrix.of σ))
    (hH : ∀ g : G, g ∈ K₀ →
      conjugate (US g : Matrix (Fin d) (Fin d) ℂ) (Matrix.of ρ) = Matrix.of ρ →
      conjugate (UT g : Matrix T T ℂ) (Matrix.of σ) = Matrix.of σ) :
    Tendsto (ambientTargetError US hUS UT hUT ρ σ hd hρ) atTop (𝓝 0) ∧
    Tendsto (ambientCorrelationError US hUS UT hUT ρ σ hd hρ) atTop (𝓝 0) ∧
    Tendsto (ambientEmittedError US hUS UT hUT ρ σ hd hρ) atTop (𝓝 0) := by
  have hLocal := actual_restricted_full_stabilizer US hUS UT hUT ρ σ hH
  have hT : ambientTargetError US hUS UT hUT ρ σ hd hρ =
      targetError U₀ V₀ ρ σ hd hρ := by
    funext m
    exact ambientTargetError_eq US hUS UT hUT ρ σ hd hρ m
  have hC : ambientCorrelationError US hUS UT hUT ρ σ hd hρ =
      correlationError U₀ V₀ ρ σ hd hρ := by
    funext m
    exact ambientCorrelationError_eq US hUS UT hUT ρ σ hd hρ m
  have hE : ambientEmittedError US hUS UT hUT ρ σ hd hρ =
      emittedError U₀ V₀ ρ σ hd hρ := by
    funext m
    exact ambientEmittedError_eq US hUS UT hUT ρ σ hd hρ m
  rw [hT, hC, hE]
  exact ⟨targetError_tendsto_zero U₀ V₀ ρ σ hd hρ hσ hLocal,
    correlationError_tendsto_zero U₀ V₀ ρ σ hd hρ hσ hLocal,
    emittedError_tendsto_zero U₀ V₀ ρ σ hd hρ hσ hLocal⟩

end ActualIdentityComponent
end C126ActualG0FiniteIndexCyclicBindingDraft

-- The rooted ordinary axiom prints below were checked in the focused passing run.

-- Ordinary exact-owner axiom audits.
