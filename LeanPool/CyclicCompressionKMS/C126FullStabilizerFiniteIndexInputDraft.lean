/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualFullStabilizerCyclicFamilyDraft
public import LeanPool.CyclicCompressionKMS.C126NonnormalFiniteIndexContinuity

/-!
# Subgroup inputs for the finite-index lift

The cyclic family supplies the actual subgroup representation and Kraus
inputs and their local covariance, whole return, and emission statements.
This module provides the subgroup inputs to the ambient channel lift.
-/

@[expose] public section

noncomputable section
namespace C126FullStabilizerFiniteIndexInputDraft

open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualFullStabilizerCyclicFamilyDraft
open scoped Matrix Kronecker
attribute [local instance] Classical.propDecidable

/-- Ordinary homomorphism transported only across proof-irrelevant equality
instances. Its underlying matrices are unchanged. -/
def classicalUnitaryHom {H A : Type} [Group H] [Fintype A] [dA : DecidableEq A]
    (U : H →* Matrix.unitaryGroup A ℂ) :
    H →* @Matrix.unitaryGroup A (fun a b => Classical.propDecidable (a = b))
      inferInstance ℂ inferInstance inferInstance := by
  have he : dA = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases he
  exact U

theorem classicalUnitaryHom_matrix {H A : Type} [Group H] [Fintype A]
    [dA : DecidableEq A] (U : H →* Matrix.unitaryGroup A ℂ) (h : H) :
    (classicalUnitaryHom U h : Matrix A A ℂ) = (U h : Matrix A A ℂ) := by
  have he : dA = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases he
  rfl

theorem classicalUnitaryHom_continuous {H A : Type} [Group H] [TopologicalSpace H]
    [Fintype A] [dA : DecidableEq A] (U : H →* Matrix.unitaryGroup A ℂ)
    (hU : Continuous U) : Continuous (classicalUnitaryHom U) := by
  have he : dA = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases he
  exact hU

section Restriction
variable {G A : Type} [Group G] [TopologicalSpace G]
  [Fintype A] [DecidableEq A]

/-- Actual restriction of an ambient ordinary continuous unitary homomorphism;
this is no assertion that an arbitrary subgroup representation extends. -/
def restrictedRep (K : Subgroup G) (U : G →* Matrix.unitaryGroup A ℂ)
    (hU : Continuous U) : Rep K A where
  matrix k := (U (k : G) : Matrix A A ℂ)
  one := by
    change (U (1 : G) : Matrix A A ℂ) = 1
    simp only [map_one, Matrix.UnitaryGroup.one_val]
  mul k l := by
    change (U ((k : G) * (l : G)) : Matrix A A ℂ) = _
    simp only [map_mul, Matrix.UnitaryGroup.mul_val]
  unitary k := (U (k : G)).property
  continuous := (continuous_subtypeVal.comp hU).comp continuous_subtypeVal

end Restriction

section Intersection
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (K : Subgroup G) [CompactSpace K]
  (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (σ : Mat T)

omit [IsTopologicalGroup G] [CompactSpace ↥K] in
/-- For K=G0 the left side is literally the full stabilizer of the restricted
source, hence H_rho intersect G0. It is never replaced by (H_rho)0. -/
theorem restricted_full_stabilizer_iff :
    FullStabilizerInclusion (restrictedRep K US hUS) (restrictedRep K UT hUT) ρ σ ↔
      ∀ g : G, g ∈ K →
        conjugate (US g : Matrix (Fin d) (Fin d) ℂ) (Matrix.of ρ) = Matrix.of ρ →
        conjugate (UT g : Matrix T T ℂ) (Matrix.of σ) = Matrix.of σ := by
  constructor
  · intro h g hg hr
    have hr' : orbit (restrictedRep K US hUS) ρ (⟨g, hg⟩ : K) = ρ := by
      apply Matrix.of.injective
      exact hr
    exact congrArg Matrix.of (h (⟨g, hg⟩ : K) hr')
  · intro h k hr
    apply Matrix.of.injective
    exact h (k : G) k.property (congrArg Matrix.of hr)

end Intersection

section LiftInputs
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (K : Subgroup G) [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [K.FiniteIndex]
  (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (σ : Mat T)

local notation "U₀" => restrictedRep K US hUS
local notation "V₀" => restrictedRep K UT hUT

/-- D_m in the accepted finite-index lift; same unequal-type cyclic catalyst. -/
abbrev LocalCatalyst (d : ℕ) (T : Type) (m : ℕ) := Catalyst d T m

/-- The actual ordinary unitary-valued subgroup catalyst homomorphism. -/
def localCatalystHom (m : ℕ) : K →* Matrix.unitaryGroup (LocalCatalyst d T m) ℂ :=
  unitaryHom (catalystRep U₀ V₀ m)

omit [IsTopologicalGroup G] [CompactSpace ↥K] [T2Space ↥K] [MeasurableSpace ↥K]
  [BorelSpace ↥K] [K.FiniteIndex] in
theorem localCatalystHom_continuous (m : ℕ) :
    Continuous (localCatalystHom K US hUS UT hUT m) :=
  unitaryHom_continuous (catalystRep U₀ V₀ m)

omit [T2Space ↥K] [K.FiniteIndex] in
theorem lift_ready_covariance (hd : 0 < d) (hσ : Density (Matrix.of σ)) (m : ℕ) :
    C126NonnormalFiniteIndex.SubgroupCovariant K
      (classicalUnitaryHom US) (classicalUnitaryHom UT)
      (classicalUnitaryHom (localCatalystHom K US hUS UT hUT m)) (cyclicKraus U₀ V₀ ρ σ m) := by
  intro k X
  simp only [classicalUnitaryHom_matrix]
  exact cyclicChannel_covariant U₀ V₀ ρ σ hd hσ m k X

omit [T2Space ↥K] [K.FiniteIndex] in
/-- Exact local matrix/marginal type consumed by the accepted whole_return.
It is derived here; hReturn is not an assumption of the cyclic construction. -/
theorem lift_ready_whole_return (hd : 0 < d) (hρ : Density (Matrix.of ρ))
    (hσ : Density (Matrix.of σ)) (m : ℕ) :
    C126NonnormalFiniteIndex.leftMarginal
      (krausLinear (cyclicKraus U₀ V₀ ρ σ m)
        (Matrix.of ρ ⊗ₖ Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))) =
      Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m) := by
  change C126NonnormalFiniteIndex.leftMarginal
    (cyclicChannel U₀ V₀ ρ σ m
      (Matrix.of ρ ⊗ₖ Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))) = _
  rw [cyclicChannel_on_product]
  exact congrArg Matrix.of (whole_catalyst_return U₀ V₀ ρ σ hd hρ hσ m)

omit [T2Space ↥K] [K.FiniteIndex] in
theorem lift_ready_emitted_mean (hd : 0 < d) (hρ : Density (Matrix.of ρ))
    (hσ : Density (Matrix.of σ)) (m : ℕ) :
    C126NonnormalFiniteIndex.rightMarginal
      (krausLinear (cyclicKraus U₀ V₀ ρ σ m)
        (Matrix.of ρ ⊗ₖ Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))) =
      Matrix.of (emittedMean U₀ V₀ ρ σ hd hρ m) := by
  change C126NonnormalFiniteIndex.rightMarginal
    (cyclicChannel U₀ V₀ ρ σ m
      (Matrix.of ρ ⊗ₖ Matrix.of (catalystState U₀ V₀ ρ σ hd hρ m))) = _
  rw [cyclicChannel_on_product]
  exact congrArg Matrix.of (emitted_mean U₀ V₀ ρ σ hd hρ hσ m)

end LiftInputs
end C126FullStabilizerFiniteIndexInputDraft

-- Ordinary exact-owner axiom audits.
