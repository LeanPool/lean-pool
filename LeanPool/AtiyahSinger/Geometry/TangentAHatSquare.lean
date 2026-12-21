/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.TangentCharacteristicClasses
public import LeanPool.AtiyahSinger.Topology.PontryaginAhat

/-!
# The tangent A-hat square

The finite degreewise convolution of the A-hat components of the original tangent
bundle is independent of its auxiliary Hermitian metric and equals the Todd
component of the genuine tensor complexification. The unoriented rational Todd
identity uses the extension in `PontryaginAhat` of SG III.11 and III.13.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle CategoryTheory ComplexBundle
open scoped Bundle Manifold ContDiff TensorProduct

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "T" => (TangentSpace 𝓘(ℝ, V) : M → Type)

-- Human-verified.
-- - The connection between the original symbol and the Dirac characteristic classes. The review
--   covers the documented definition or construction.
/-- The degree-2k component of the square of the original tangent bundle's A-hat class. -/
def tangentAHatSquareComponent
    (hV : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x)) (k : ℕ) :
    singularCohomology ℚ M (2 * k) := by
  letI := RealBundle.isFiniteRank_of_vectorBundle V T
  -- Use the original ordinary cup and only the canonical equality of total degrees.
  exact ∑ i : Fin (k + 1),
    (eqToIso (by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]) :
        singularCohomology ℚ M (2 * (i.val + (k - i.val))) ≅
          singularCohomology ℚ M (2 * k)).hom
      (singularCohomologyEvenCup ℚ M i.val (k - i.val)
        (RealBundle.aHatEvenComponent V T hV i.val)
        (RealBundle.aHatEvenComponent V T hV (k - i.val)))

-- Human-verified.
-- - The connection between the original symbol and the Dirac characteristic classes. The review
--   covers the theorem statement and its documented mathematical correspondence.
/-- Changing the auxiliary Hermitian metric does not change the original tangent A-hat square. -/
theorem tangentAHatSquareComponent_metric_independent
    (hV hV' : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x)) (k : ℕ) :
    tangentAHatSquareComponent (n := n) hV k =
      tangentAHatSquareComponent (n := n) hV' k := by
  /- Stage 1: retain the original native finite-rank certificate and
  expand the degree-k finite convolution defining both squares.
  Stage 2: in each summand, use the aHatEvenComponent equality in
  RealBundle.pontryagin_aHat_metric_independent for i and k-i, with
  the same tangent family and original complexification topology.
  The ordinary cup and canonical degree transport are unchanged,
  so equality of these summands gives equality of the finite sums. -/
  let := RealBundle.isFiniteRank_of_vectorBundle V T
  unfold tangentAHatSquareComponent
  apply Finset.sum_congr rfl
  intro i _
  rw [(RealBundle.pontryagin_aHat_metric_independent V T hV hV' i.val).2.2,
    (RealBundle.pontryagin_aHat_metric_independent V T hV hV' (k - i.val)).2.2]

/-- The square equals the existing Todd component of the genuine tensor complexification. -/
theorem tangentAHatSquareComponent_eq_todd
    (hV : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x)) (k : ℕ) :
    letI := RealBundle.isFiniteRank_of_vectorBundle V T
    letI := complexificationTopology V T
    letI := RealBundle.isFiniteRank_complexification V T
    tangentAHatSquareComponent (n := n) hV k =
      toddClassComponent (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x) hV k := by
  /- Stage 1: use the original native tangent finite-rank certificate
  and its actual tensor complexification certificate, with hV unchanged.
  Stage 2: apply RealBundle.todd_complexification_eq_aHat_sq to V, T,
  hV and k. Its finite convolution is exactly tangentAHatSquareComponent;
  reverse that equality. The existing rational argument permits an
  unoriented tangent bundle and does not introduce a splitting premise. -/
  let := RealBundle.isFiniteRank_of_vectorBundle V T
  exact (RealBundle.todd_complexification_eq_aHat_sq V T hV k).symm

end AtiyahSinger
