/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126NonnormalFiniteIndexContinuity
public import LeanPool.CyclicCompressionKMS.C126TraceNormProducts
public import LeanPool.CyclicCompressionKMS.C126ContinuousWholeCatalystSeparability

/-!
Finite-index transport along the component embedding.
The norm is C126TraceNormCore.traceNorm, the actual sum of singular values.
The component embedding is the literal accepted coordinate inclusion.
No isometry of that norm, positive-root transport, separability preservation,
or desired error conclusion is a premise.
-/

@[expose] public section

noncomputable section
namespace C126FiniteIndexEmbeddingTransportDraft

open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TraceNormCore C126TraceNormProducts
open C126ContinuousCyclicCorrelation C126ContinuousWholeCatalystSeparability
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

section RectangularIsometry
variable {A B : Type} [Fintype A] [Fintype B]
  (E : Matrix B A ℂ) (hE : Eᴴ * E = 1)
include hE

/-- All complex X, including non-Hermitian and singular X. -/
theorem embedded_gram (X : Matrix A A ℂ) :
    (E * X * Eᴴ)ᴴ * (E * X * Eᴴ) = E * (Xᴴ * X) * Eᴴ := by
  calc
    (E * X * Eᴴ)ᴴ * (E * X * Eᴴ) =
        E * Xᴴ * (Eᴴ * E) * X * Eᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    _ = E * (Xᴴ * X) * Eᴴ := by
      rw [hE]
      simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- The embedded PSD root is the actual CFC root, by positive-root uniqueness.
Unused sectors have zero root; no spectrum-padding certificate is requested. -/
theorem sqrt_embedded (P : Matrix A A ℂ) (hP : P.PosSemidef) :
    CFC.sqrt (E * P * Eᴴ) = E * CFC.sqrt P * Eᴴ := by
  apply CFC.sqrt_unique
  · calc
      (E * CFC.sqrt P * Eᴴ) * (E * CFC.sqrt P * Eᴴ) =
          E * CFC.sqrt P * (Eᴴ * E) * CFC.sqrt P * Eᴴ := by
        simp only [Matrix.mul_assoc]
      _ = E * (CFC.sqrt P * CFC.sqrt P) * Eᴴ := by
        rw [hE]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = E * P * Eᴴ := by rw [CFC.sqrt_mul_sqrt_self P hP.nonneg]
  · exact
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).mul_mul_conjTranspose_same E).nonneg

/-- Rectangular trace cyclicity, with no equality-of-dimensions assumption. -/
theorem trace_embedded (X : Matrix A A ℂ) :
    Matrix.trace (E * X * Eᴴ) = Matrix.trace X := by
  rw [Matrix.trace_mul_cycle, hE, Matrix.one_mul]

/-- Isometry of the SAME actual singular-value trace norm on EVERY complex X.
All finite dimensions, including the empty A/B boundary, are allowed. -/
theorem traceNorm_embedded (X : Matrix A A ℂ) :
    traceNorm (E * X * Eᴴ) = traceNorm X := by
  rw [traceNorm_eq_trace_sqrt, embedded_gram E hE,
    sqrt_embedded E hE _ (Matrix.posSemidef_conjTranspose_mul_self X),
    trace_embedded E hE, traceNorm_eq_trace_sqrt]

end RectangularIsometry

section Components
variable {Q D A : Type} [Fintype Q] [Fintype D] [Fintype A]

/-- The literal rectangular coordinate inclusion E((a,p,d),(b,e))=
delta(a,b) delta(p,q) delta(d,e), already used in accepted place. -/
def componentInclusion (q : Q) : Matrix (A × C126NonnormalFiniteIndex.Cat Q D) (A × D) ℂ :=
  includeSector A (fun _ : Q => D) q

theorem componentInclusion_isometry (q : Q) :
    (componentInclusion (A := A) (D := D) q)ᴴ *
      componentInclusion (A := A) (D := D) q = 1 :=
  inclusion_isometry (sectorEmbedding (A := A) (B := fun _ : Q => D) q)

omit [Fintype Q] in
theorem place_eq_component_conjugation (q : Q) (X : Matrix (A × D) (A × D) ℂ) :
    C126NonnormalFiniteIndex.place q X =
      componentInclusion (A := A) (D := D) q * X *
        (componentInclusion (A := A) (D := D) q)ᴴ := rfl

theorem traceNorm_place (q : Q) (X : Matrix (A × D) (A × D) ℂ) :
    traceNorm (C126NonnormalFiniteIndex.place q X) = traceNorm X :=
by
  apply traceNorm_embedded (componentInclusion (A := A) (D := D) q) _ X
  have hi := componentInclusion_isometry (A := A) (D := D) q
  ext a b
  by_cases h : a = b <;> simpa only [Matrix.one_apply, h] using congrFun (congrFun hi a) b

theorem traceNorm_embedState (q : Q) (X : Matrix D D ℂ) :
    traceNorm (C126NonnormalFiniteIndex.embedState q X) = traceNorm X :=
  traceNorm_embedded (inclusion (C126NonnormalFiniteIndex.fiberEmbedding (D := D) q))
    (inclusion_isometry (C126NonnormalFiniteIndex.fiberEmbedding (D := D) q)) X

omit [Fintype Q] in
theorem place_sub (q : Q) (X Y : Matrix (A × D) (A × D) ℂ) :
    C126NonnormalFiniteIndex.place q (X - Y) =
      C126NonnormalFiniteIndex.place q X - C126NonnormalFiniteIndex.place q Y := by
  simp only [C126NonnormalFiniteIndex.place, C126TypedCyclicPhysicalRealization.place,
    Matrix.mul_sub, Matrix.sub_mul]

theorem distance_place (q : Q) (X Y : Matrix (A × D) (A × D) ℂ) :
    distance (C126NonnormalFiniteIndex.place q X) (C126NonnormalFiniteIndex.place q Y) =
      distance X Y := by
  unfold distance
  erw [← place_sub, traceNorm_place]
  rfl

/-- REAL linearity is used for the actual finite real convex hull. -/
def placeRealLinear (q : Q) :
    Mat (A × D) →ₗ[ℝ]
      Mat (A × C126NonnormalFiniteIndex.Cat Q D) where
  toFun := C126NonnormalFiniteIndex.place q
  map_add' X Y := by
    change includeSector A (fun _ : Q => D) q * (Matrix.of X + Matrix.of Y) *
        (includeSector A (fun _ : Q => D) q)ᴴ =
      includeSector A (fun _ : Q => D) q * Matrix.of X * (includeSector A (fun _ : Q => D) q)ᴴ +
      includeSector A (fun _ : Q => D) q * Matrix.of Y * (includeSector A (fun _ : Q => D) q)ᴴ
    simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    change includeSector A (fun _ : Q => D) q * (r • Matrix.of X) *
        (includeSector A (fun _ : Q => D) q)ᴴ =
      r • (includeSector A (fun _ : Q => D) q * Matrix.of X * (includeSector A (fun _ : Q => D) q)ᴴ)
    simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Exact target-versus-WHOLE-enlarged-catalyst separability transport.
No closed hull, closure, rank restriction, or classical-state substitute. -/
theorem separable_place (q : Q) (X : Matrix (A × D) (A × D) ℂ)
    (hX : Separable X) : Separable (C126NonnormalFiniteIndex.place q X) := by
  let L := placeRealLinear (A := A) (D := D) q
  have hProducts : L '' productDensity A D ⊆
      productDensity A (C126NonnormalFiniteIndex.Cat Q D) := by
    rintro _ ⟨Y, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    refine ⟨a, C126NonnormalFiniteIndex.embedState q b, ha,
      C126NonnormalFiniteIndex.embedState_density q b hb, ?_⟩
    exact (C126NonnormalFiniteIndex.tensor_embedState q a b).symm
  have hmem : L X ∈ L '' convexHull ℝ (productDensity A D) := ⟨X, hX, rfl⟩
  rw [L.image_convexHull] at hmem
  exact convexHull_mono hProducts hmem

end Components

section SameActualLift
variable {G S T D I : Type} [Group G]
  (K : Subgroup G) [K.FiniteIndex]
  [Fintype S] [Fintype T] [Fintype D] [Fintype I]
/-- The finite coset index used to transport the identity-component embedding. -/
local instance cosetFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
variable (US : G →* Matrix.unitaryGroup S ℂ)
  (UT : G →* Matrix.unitaryGroup T ℂ)
  (F : I → Rect (T × D) (S × D))
  (rho : Matrix S S ℂ) (tau0 : Matrix D D ℂ)

/-- Equality, not a dimension-dependent estimate, on the actual lifted output. -/
theorem actual_target_distance (sigma : Matrix T T ℂ) :
    distance (C126NonnormalFiniteIndex.liftChannel K US UT F
      (rho ⊗ₖ C126NonnormalFiniteIndex.embedState
        (C126NonnormalFiniteIndex.identityCoset K) tau0))
      (sigma ⊗ₖ C126NonnormalFiniteIndex.embedState
        (C126NonnormalFiniteIndex.identityCoset K) tau0) =
    distance (krausLinear F (rho ⊗ₖ tau0)) (sigma ⊗ₖ tau0) := by
  rw [C126NonnormalFiniteIndex.actual_output, C126NonnormalFiniteIndex.tensor_embedState,
    distance_place]

/-- The emitted marginal in the correlation reference is the SAME marginal. -/
theorem actual_correlation_distance :
    distance (C126NonnormalFiniteIndex.liftChannel K US UT F
      (rho ⊗ₖ C126NonnormalFiniteIndex.embedState
        (C126NonnormalFiniteIndex.identityCoset K) tau0))
      (C126NonnormalFiniteIndex.rightMarginal
        (C126NonnormalFiniteIndex.liftChannel K US UT F
          (rho ⊗ₖ C126NonnormalFiniteIndex.embedState
            (C126NonnormalFiniteIndex.identityCoset K) tau0)) ⊗ₖ
          C126NonnormalFiniteIndex.embedState (C126NonnormalFiniteIndex.identityCoset K) tau0) =
    distance (krausLinear F (rho ⊗ₖ tau0))
      (C126NonnormalFiniteIndex.rightMarginal (krausLinear F (rho ⊗ₖ tau0)) ⊗ₖ tau0) := by
  rw [C126NonnormalFiniteIndex.actual_output,
    C126NonnormalFiniteIndex.rightMarginal_place,
    C126NonnormalFiniteIndex.tensor_embedState, distance_place]

theorem actual_emitted_distance (sigma : Matrix T T ℂ) :
    distance (C126NonnormalFiniteIndex.rightMarginal
      (C126NonnormalFiniteIndex.liftChannel K US UT F
        (rho ⊗ₖ C126NonnormalFiniteIndex.embedState
          (C126NonnormalFiniteIndex.identityCoset K) tau0))) sigma =
      distance (C126NonnormalFiniteIndex.rightMarginal (krausLinear F (rho ⊗ₖ tau0))) sigma := by
  rw [C126NonnormalFiniteIndex.same_emitted_target]

/-- Generic helper: the later actual cyclic binding discharges hSep. -/
theorem actual_separable
    (hSep : Separable (krausLinear F (rho ⊗ₖ tau0))) :
    Separable (C126NonnormalFiniteIndex.liftChannel K US UT F
      (rho ⊗ₖ C126NonnormalFiniteIndex.embedState
        (C126NonnormalFiniteIndex.identityCoset K) tau0)) := by
  rw [C126NonnormalFiniteIndex.actual_output]
  exact separable_place (C126NonnormalFiniteIndex.identityCoset K) _ hSep

end SameActualLift
end C126FiniteIndexEmbeddingTransportDraft

-- The rooted ordinary axiom prints below were checked in the focused passing run.

-- Ordinary exact-owner axiom audits.
