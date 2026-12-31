/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.FullEventCocycles
public import LeanPool.LPPCommonDirection.Busemann.Process.Shifts
public import LeanPool.LPPCommonDirection.GeodesicGeometry
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Basic

import Mathlib.Tactic

/-!
# Cocycle laws at a fixed direction

Stationarity makes every lattice shift measure preserving. Fixing a direction and sign gives a
measurable recovering cocycle from the common process laws in Theorem A.1(e) of
arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology



namespace LPP.GeodesicGeometry

/-- The stationary process measure is preserved by each lattice shift, as
required in Theorem A.1(1) of arXiv:1908.09040v3. -/
theorem measurePreserving_processShift_of_stationary
    (μ : Measure ℝ)
    (_hμ : NotAPointMass μ)
    (_hneg : HasNegativePartMomentAbove μ 1)
    (_hpos : HasPositivePartMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample)
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample)
    (_hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (hStationary : ∀ z : Lattice, P.map (processShift z) = P)
    (_hBMeasurable : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        B q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (_hBackward : ∀ I : Set Lattice,
      IndepFun (directionalFutureVariables I B) (pastVariables I) P)
    (_hIntegrable : ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Integrable (B ξ right x y) P)
    (_hMean : ∀ (ξ : InteriorDirection) (right : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ right x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).val i)
    (_hEqualGradients : ∀ (ξ ζ : InteriorDirection) (right : Bool),
      oneSidedSupportTilt μ g hShape ξ right =
        oneSidedSupportTilt μ g hShape ζ right →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ right x y s = B ζ right x y s)
    (_hCMeasurable : MeasurableSet C) (_hCFull : P C = 1)
    (_hCInvariant : ∀ (z : Lattice) (s : ProcessSample), s ∈ C → processShift z s ∈ C)
    (_hCovariance : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right (x + z) (y + z) s = B ξ right x y (processShift z s))
    (_hCocycle : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right x y s + B ξ right y z s = B ξ right x z s)
    (_hRecovery : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
      recoversEnvironment (processEnvironment s) (fun x y => B ξ right x y s))
    (_hSignOrder : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (_hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (_hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1}) (𝓝 (B ξ false x y s)))
    (_hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1}) (𝓝 (B ξ true x y s))) :
    ∀ z : Lattice, MeasurePreserving (processShift z) P P := by
  intro z
  exact ⟨measurable_processShift z, hStationary z⟩

/-- For each fixed direction and sign, the full event gives a measurable
shift-covariant cocycle and almost-sure recovery. This is the fixed-field
extraction from Theorem A.1(e) of arXiv:1908.09040v3, supporting Theorem A.4. -/
theorem fixed_direction_cocycle_data
    (μ : Measure ℝ)
    (_hμ : NotAPointMass μ)
    (_hneg : HasNegativePartMomentAbove μ 1)
    (_hpos : HasPositivePartMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample)
    (_hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (_hStationary : ∀ z : Lattice, P.map (processShift z) = P)
    (hBMeasurable : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        B q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (_hBackward : ∀ I : Set Lattice,
      IndepFun (directionalFutureVariables I B) (pastVariables I) P)
    (_hIntegrable : ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Integrable (B ξ right x y) P)
    (_hMean : ∀ (ξ : InteriorDirection) (right : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ right x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).val i)
    (_hEqualGradients : ∀ (ξ ζ : InteriorDirection) (right : Bool),
      oneSidedSupportTilt μ g hShape ξ right =
        oneSidedSupportTilt μ g hShape ζ right →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ right x y s = B ζ right x y s)
    (hCMeasurable : MeasurableSet C) (hCFull : P C = 1)
    (_hCInvariant : ∀ (z : Lattice) (s : ProcessSample), s ∈ C → processShift z s ∈ C)
    (hCovariance : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right (x + z) (y + z) s = B ξ right x y (processShift z s))
    (hCocycle : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right x y s + B ξ right y z s = B ξ right x z s)
    (hRecovery : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
      recoversEnvironment (processEnvironment s) (fun x y => B ξ right x y s))
    (_hSignOrder : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (_hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (_hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1}) (𝓝 (B ξ false x y s)))
    (_hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1}) (𝓝 (B ξ true x y s))) :
    ∀ (ξ : InteriorDirection) (sign : Bool),
      Measurable
        (fun q : (Lattice × Lattice) × ProcessSample =>
          B ξ sign q.1.1 q.1.2 q.2) ∧
      isShiftCovariantCocycle P processShift (B ξ sign) ∧
      recoversWeightMapAE P processEnvironment (B ξ sign) ∧
      (∀ z : Lattice, ∀ᵐ s ∂P, ∀ x y : Lattice,
        B ξ sign x y (processShift z s) =
          B ξ sign (x + z) (y + z) s) := by
  intro ξ sign
  let F : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ :=
    fun _ x y s => B ξ sign x y s
  -- Fix the direction and sign in the joint measurability statement.
  have hMeas : Measurable
      (fun q : SupportTilt g × (Lattice × (Lattice × ProcessSample)) =>
        F q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have hEmbedding : Measurable
        (fun q : SupportTilt g × (Lattice × (Lattice × ProcessSample)) =>
          (ξ, (sign, (q.2.1, (q.2.2.1, q.2.2.2))))) := by
      fun_prop
    exact hBMeasurable.comp hEmbedding
  have hOnC : ∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y z : Lattice,
      F h (x + z) (y + z) s = F h x y (processShift z s) ∧
        F h x y s + F h y z s = F h x z s := by
    intro s hs h x y z
    exact ⟨hCovariance s hs ξ sign x y z, hCocycle s hs ξ sign x y z⟩
  have hRec : ∀ s ∈ C, ∀ h : SupportTilt g,
      recoversEnvironment (processEnvironment s) (fun x y => F h x y s) := by
    intro s hs h
    exact hRecovery s hs ξ sign
  -- Extract the fixed field's cocycle and recovery laws from the full event.
  have hFixed := cocycle_and_recovery_ae_of_full_event
    g P F C hCMeasurable hCFull hMeas hOnC hRec
  -- Specialize those laws at the support tilt belonging to this direction.
  have hFixedAt := hFixed (oneSidedSupportTilt μ g hShape ξ sign)
  have hFieldMeas : Measurable
      (fun q : (Lattice × Lattice) × ProcessSample =>
        B ξ sign q.1.1 q.1.2 q.2) := by
    have hEmbedding : Measurable
        (fun q : (Lattice × Lattice) × ProcessSample =>
          (ξ, (sign, (q.1.1, (q.1.2, q.2))))) := by
      fun_prop
    exact hBMeasurable.comp hEmbedding
  have hShiftCovariance : ∀ z : Lattice, ∀ᵐ s ∂P, ∀ x y : Lattice,
      B ξ sign x y (processShift z s) = B ξ sign (x + z) (y + z) s := by
    intro z
    -- Countability of lattice endpoints combines the pairwise almost-sure facts.
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro y
    filter_upwards [hFixedAt.1.2.1 x y z] with s hs
    exact hs.symm
  exact ⟨hFieldMeas, hFixedAt.1, hFixedAt.2, hShiftCovariance⟩

/-- A fixed field is measurable as a cocycle family by holding its support
tilt coordinate constant. This supports the fixed-direction measurability in
Theorem A.1(3) of arXiv:1908.09040v3. -/
theorem measurable_fixed_direction_cocycle
    (μ : Measure ℝ)
    (_hμ : NotAPointMass μ)
    (_hneg : HasNegativePartMomentAbove μ 1)
    (_hpos : HasPositivePartMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample)
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample)
    (_hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (_hStationary : ∀ z : Lattice, P.map (processShift z) = P)
    (hBMeasurable : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        B q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (_hBackward : ∀ I : Set Lattice,
      IndepFun (directionalFutureVariables I B) (pastVariables I) P)
    (_hIntegrable : ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Integrable (B ξ right x y) P)
    (_hMean : ∀ (ξ : InteriorDirection) (right : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ right x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).val i)
    (_hEqualGradients : ∀ (ξ ζ : InteriorDirection) (right : Bool),
      oneSidedSupportTilt μ g hShape ξ right =
        oneSidedSupportTilt μ g hShape ζ right →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ right x y s = B ζ right x y s)
    (_hCMeasurable : MeasurableSet C) (_hCFull : P C = 1)
    (_hCInvariant : ∀ (z : Lattice) (s : ProcessSample), s ∈ C → processShift z s ∈ C)
    (_hCovariance : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right (x + z) (y + z) s = B ξ right x y (processShift z s))
    (_hCocycle : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right x y s + B ξ right y z s = B ξ right x z s)
    (_hRecovery : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
      recoversEnvironment (processEnvironment s) (fun x y => B ξ right x y s))
    (_hSignOrder : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (_hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (_hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1}) (𝓝 (B ξ false x y s)))
    (_hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1}) (𝓝 (B ξ true x y s))) :
    ∀ (ξ : InteriorDirection) (sign : Bool),
      Measurable
        (fun q : SupportTilt g × (Lattice × (Lattice × ProcessSample)) =>
          B ξ sign q.2.1 q.2.2.1 q.2.2.2) := by
  intro ξ sign
  have hEmbedding : Measurable
      (fun q : SupportTilt g × (Lattice × (Lattice × ProcessSample)) =>
        (ξ, (sign, (q.2.1, (q.2.2.1, q.2.2.2))))) := by
    fun_prop
  exact hBMeasurable.comp hEmbedding

end LPP.GeodesicGeometry
