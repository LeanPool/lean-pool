/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Smooth tests and their zero-trace graph classes

Test pairs form a submodule. Integration acts linearly on the tests, and the
projection to the graph classes transfers the action to the zero-trace space.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

variable {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]

/-- `x = (φ, w)` is a smooth test `φ` compactly supported in `D` together with its graph class
`w ∈ W^{1,p}_0(D)`, written out as in `RepresentsOnTests`. -/
@[expose] def IsSmoothTestPair (x : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p) : Prop :=
  ContDiff ℝ ∞ x.1 ∧ HasCompactSupport x.1 ∧ tsupport x.1 ⊆ (D : Set (Fin n → ℝ)) ∧
    (x.2 : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] x.1 ∧
    (fun y => WithLp.ofLp ((x.2 : SobolevSpace D p).grad y))
      =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun y i => fderiv ℝ x.1 y (Pi.single i 1))

/-- The zero function and zero graph class form a smooth test pair. -/
theorem isSmoothTestPair_zero : IsSmoothTestPair D p 0 := by
  refine ⟨contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
  · have h : ((0 : zeroTraceSubspace D p) : SobolevSpace D p).value = 0 := rfl
    rw [Prod.snd_zero, h]
    exact Lp.coeFn_zero _ _ _
  · have h : ((0 : zeroTraceSubspace D p) : SobolevSpace D p).grad = 0 := rfl
    rw [Prod.snd_zero, h]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (D : Set (Fin n → ℝ)))] with x hx
    rw [hx]
    funext i
    simp

/-- Adding two smooth test pairs gives a smooth test pair. -/
theorem IsSmoothTestPair.add {a b : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p}
    (ha : IsSmoothTestPair D p a) (hb : IsSmoothTestPair D p b) : IsSmoothTestPair D p (a + b) := by
  obtain ⟨hφ, hφc, hφs, hφv, hφg⟩ := ha
  obtain ⟨hψ, hψc, hψs, hψv, hψg⟩ := hb
  have hφd : Differentiable ℝ a.1 := hφ.differentiable (by simp)
  have hψd : Differentiable ℝ b.1 := hψ.differentiable (by simp)
  refine ⟨hφ.add hψ, hφc.add hψc, (tsupport_add a.1 b.1).trans (Set.union_subset hφs hψs),
    ?_, ?_⟩
  · have h : ((a + b).2 : SobolevSpace D p).value =
        (a.2 : SobolevSpace D p).value + (b.2 : SobolevSpace D p).value := rfl
    rw [h]
    filter_upwards [Lp.coeFn_add (a.2 : SobolevSpace D p).value (b.2 : SobolevSpace D p).value,
      hφv, hψv] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  · have h : ((a + b).2 : SobolevSpace D p).grad =
        (a.2 : SobolevSpace D p).grad + (b.2 : SobolevSpace D p).grad := rfl
    rw [h]
    filter_upwards [Lp.coeFn_add (a.2 : SobolevSpace D p).grad (b.2 : SobolevSpace D p).grad,
      hφg, hψg] with x h1 h2 h3
    have hd : fderiv ℝ (a + b).1 x = fderiv ℝ a.1 x + fderiv ℝ b.1 x :=
      ((hφd x).hasFDerivAt.add (hψd x).hasFDerivAt).fderiv
    rw [h1, Pi.add_apply, WithLp.ofLp_add, h2, h3, hd]
    funext i
    simp

/-- A real scalar multiple of a smooth test pair is a smooth test pair. -/
theorem IsSmoothTestPair.smul (c : ℝ) {a : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p}
    (ha : IsSmoothTestPair D p a) : IsSmoothTestPair D p (c • a) := by
  obtain ⟨hφ, hφc, hφs, hφv, hφg⟩ := ha
  have hφd : Differentiable ℝ a.1 := hφ.differentiable (by simp)
  refine ⟨hφ.const_smul c, hφc.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) a.1).trans hφs, ?_, ?_⟩
  · have h : ((c • a).2 : SobolevSpace D p).value = c • (a.2 : SobolevSpace D p).value := rfl
    rw [h]
    filter_upwards [Lp.coeFn_smul c (a.2 : SobolevSpace D p).value, hφv] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
    rfl
  · have h : ((c • a).2 : SobolevSpace D p).grad = c • (a.2 : SobolevSpace D p).grad := rfl
    rw [h]
    filter_upwards [Lp.coeFn_smul c (a.2 : SobolevSpace D p).grad, hφg] with x h1 h2
    have hd : fderiv ℝ (c • a).1 x = c • fderiv ℝ a.1 x :=
      ((hφd x).hasFDerivAt.const_smul c).fderiv
    rw [h1, Pi.smul_apply, WithLp.ofLp_smul, h2, hd]
    funext i
    simp

/-- The submodule of pairs `(φ, w)` of a smooth test and its graph class. -/
@[expose] def smoothTestPairs : Submodule ℝ (((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p) where
  carrier := {x | IsSmoothTestPair D p x}
  zero_mem' := isSmoothTestPair_zero D p
  add_mem' := IsSmoothTestPair.add D p
  smul_mem' := IsSmoothTestPair.smul D p

/-- A pair belongs to the test submodule exactly when it is a smooth test pair. -/
theorem mem_smoothTestPairs {x : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p} :
    x ∈ smoothTestPairs D p ↔ IsSmoothTestPair D p x :=
  Iff.rfl

variable {D p}

/-- The function in a smooth test pair is integrable against every finite measure on `D`. -/
theorem integrable_smoothTestPair (σ : Measure D) [IsFiniteMeasure σ] (x : smoothTestPairs D p) :
    Integrable (fun y : D => (x : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p).1 y) σ := by
  obtain ⟨hφ, hφc, -, -, -⟩ := (mem_smoothTestPairs D p).1 x.property
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  refine Integrable.of_bound (C := M)
    (hφ.continuous.comp continuous_subtypeVal).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => hM y

variable (D p)

/-- Integration `(φ, w) ↦ ∫ φ dσ` on the test pairs. -/
@[expose] noncomputable def smoothTestPairIntegral (σ : Measure D) [IsFiniteMeasure σ] :
    smoothTestPairs D p →ₗ[ℝ] ℝ where
  toFun x := ∫ y, (x : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p).1 y ∂σ
  map_add' x y := by
    simp only [Submodule.coe_add, Prod.fst_add, Pi.add_apply]
    exact integral_add (integrable_smoothTestPair σ x) (integrable_smoothTestPair σ y)
  map_smul' c x := by
    simp only [SetLike.val_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

/-- The projection `(φ, w) ↦ w` on the test pairs. -/
@[expose] noncomputable def smoothTestPairProj : smoothTestPairs D p →ₗ[ℝ] zeroTraceSubspace D p :=
  (LinearMap.snd ℝ ((Fin n → ℝ) → ℝ) (zeroTraceSubspace D p)).comp (smoothTestPairs D p).subtype

/-- The integration map evaluates a test pair by integrating its function. -/
theorem smoothTestPairIntegral_apply (σ : Measure D) [IsFiniteMeasure σ] (x : smoothTestPairs D p) :
    smoothTestPairIntegral D p σ x = ∫ y, (x : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p).1 y ∂σ :=
  rfl

/-- The projection of a smooth test pair is its zero-trace graph class. -/
theorem smoothTestPairProj_apply (x : smoothTestPairs D p) :
    smoothTestPairProj D p x = (x : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p).2 :=
  rfl

/-- A functional representing `σ` on smooth tests agrees with integration on the test pairs. -/
theorem representsOnTests_apply_smoothTestPairProj (σ : Measure D) [IsFiniteMeasure σ]
    (L' : zeroTraceSubspace D p →L[ℝ] ℝ) (hL' : RepresentsOnTests D p σ L')
    (x : smoothTestPairs D p) : L' (smoothTestPairProj D p x) = smoothTestPairIntegral D p σ x := by
  obtain ⟨hφ, hφc, hφs, hφv, hφg⟩ := (mem_smoothTestPairs D p).1 x.property
  exact (congrArg L' (smoothTestPairProj_apply D p x)).trans <|
    (hL' _ _ hφ hφc hφs hφv hφg).trans (smoothTestPairIntegral_apply D p σ x).symm

end PLaplace
