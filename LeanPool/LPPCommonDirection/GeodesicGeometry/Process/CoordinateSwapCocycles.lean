/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Process.FixedDirectionCocycles
public import LeanPool.LPPCommonDirection.Busemann.Process.ShiftTopology
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentSwap
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SignedCocyclePath
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Coalescence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Basic

import Mathlib.Tactic

/-!
# Exchanging coordinates of cocycles and paths

Coordinate exchange preserves the stationary recovering cocycle model and interchanges the two
signed path rules. It also preserves aligned-tail coalescence. These symmetry helpers support
the two signed cases of Theorem A.4 of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.GeodesicGeometry

/-- The coordinate-swapped fixed-field model on the original sample space and
under the original process law. This symmetry helper supports the two signed
cases of Theorem A.4 of arXiv:1908.09040v3. -/
theorem coordinateSwap_cocycle_model
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 1)
    (hpos : HasPositivePartMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample)
    (hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (hStationary : ∀ z : Lattice, P.map (processShift z) = P)
    (hBMeasurable : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        B q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hBackward : ∀ I : Set Lattice,
      IndepFun (directionalFutureVariables I B) (pastVariables I) P)
    (hIntegrable : ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Integrable (B ξ right x y) P)
    (hMean : ∀ (ξ : InteriorDirection) (right : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ right x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).val i)
    (hEqualGradients : ∀ (ξ ζ : InteriorDirection) (right : Bool),
      oneSidedSupportTilt μ g hShape ξ right =
        oneSidedSupportTilt μ g hShape ζ right →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ right x y s = B ζ right x y s)
    (hCMeasurable : MeasurableSet C) (hCFull : P C = 1)
    (hCInvariant : ∀ (z : Lattice) (s : ProcessSample), s ∈ C → processShift z s ∈ C)
    (hCovariance : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right (x + z) (y + z) s = B ξ right x y (processShift z s))
    (hCocycle : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right x y s + B ξ right y z s = B ξ right x z s)
    (hRecovery : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
      recoversEnvironment (processEnvironment s) (fun x y => B ξ right x y s))
    (hSignOrder : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1}) (𝓝 (B ξ false x y s)))
    (hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1}) (𝓝 (B ξ true x y s))) :
    let T' : Lattice → ProcessSample → ProcessSample :=
      fun z => processShift z.swap
    let weights' : ProcessSample → Environment :=
      fun s z => processEnvironment s z.swap
    let B' : InteriorDirection → Bool → Lattice → Lattice →
        ProcessSample → ℝ :=
      fun ξ sign x y s => B ξ sign x.swap y.swap s
    (∀ s, T' 0 s = s) ∧
    (∀ z w s, T' (z + w) s = T' z (T' w s)) ∧
    (∀ z, MeasurePreserving (T' z) P P) ∧
    Measurable weights' ∧
    P.map weights' = environmentLaw μ ∧
    (∀ z x s, weights' (T' z s) x = weights' s (z + x)) ∧
    (∀ (z : Lattice) (s : ProcessSample), s ∈ C → T' z s ∈ C) ∧
    (∀ (ξ : InteriorDirection) (sign : Bool),
      isShiftCovariantCocycle P T' (B' ξ sign) ∧
      recoversWeightMapAE P weights' (B' ξ sign) ∧
      ∀ x y : Lattice, Integrable (B' ξ sign x y) P) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Swap the spatial action while retaining stationarity under the given law.
  · intro s
    simpa using (processShift_zero s)
  · intro z w s
    simpa only [Prod.swap_add] using (processShift_add z.swap w.swap s)
  · intro z
    exact ⟨measurable_processShift z.swap, hStationary z.swap⟩
  · exact measurable_environmentSwap.comp measurable_fst
  -- Reindex only the environment marginal by its iid coordinate swap.
  · calc
      P.map (fun s z => processEnvironment s z.swap) =
          (P.map processEnvironment).map environmentSwap := by
        change P.map (environmentSwap ∘ processEnvironment) = _
        exact (Measure.map_map measurable_environmentSwap measurable_fst).symm
      _ = environmentLaw μ := by
        rw [hWeightLaw, environmentLaw_map_environmentSwap]
  · intro z x s
    rw [processEnvironment_processShift]
    simp [environmentTranslationEquiv_apply, Prod.swap_add]
  · intro z s hs
    exact hCInvariant z.swap s hs
  -- Transfer each fixed field's cocycle and recovery facts by swapping endpoints.
  · intro ξ sign
    have hFixed := fixed_direction_cocycle_data
      μ hμ hneg hpos g hShape P B C hWeightLaw hStationary hBMeasurable
      hBackward hIntegrable hMean hEqualGradients hCMeasurable hCFull
      hCInvariant hCovariance hCocycle hRecovery hSignOrder hDirectionOrder
      hLeftLimits hRightLimits ξ sign
    rcases hFixed with ⟨hMeas, hCocycleData, hRecoveryData, _⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · have hReindex : Measurable
            (fun q : (Lattice × Lattice) × ProcessSample =>
              ((q.1.1.swap, q.1.2.swap), q.2)) := by
          fun_prop
        exact hMeas.comp hReindex
      · intro x y z
        filter_upwards [hCocycleData.2.1 x.swap y.swap z.swap] with s hs
        simpa only [Prod.swap_add] using hs
      · filter_upwards [hCocycleData.2.2] with s hs
        intro x y z
        exact hs x.swap y.swap z.swap
    · filter_upwards [hRecoveryData] with s hs
      intro x
      simpa [recoversEnvironment, Prod.swap_add, min_comm] using hs x.swap
    · intro x y
      simpa using hIntegrable ξ sign x.swap y.swap

/-- Exchanging coordinates transports the signed path and exchanges its tie
rule. This is a symmetry of the signed rule (2.12) of arXiv:1908.09040v3. -/
theorem signedCocyclePath_coordinateSwap
    (F : Lattice → Lattice → ℝ)
    (tie : Bool) (x : Lattice) (n : ℕ) :
    signedCocyclePath
        (fun a b => F a.swap b.swap) (Bool.not tie) x.swap n =
      (signedCocyclePath F tie x n).swap := by
  cases tie <;> simp [signedCocyclePath]

/-- Exchanging the coordinates preserves aligned-tail coalescence, as used
for the coalescence conclusion of Theorem A.4(b) of arXiv:1908.09040v3. -/
theorem paths_coalesce_coordinateSwap
    (x y : Lattice) (π ρ : ℕ → Lattice) :
    pathsCoalesce x.swap y.swap
        (fun n => (π n).swap) (fun n => (ρ n).swap) ↔
      pathsCoalesce x y π ρ := by
  -- The level relation is symmetric in coordinates; swapping paths twice recovers equality.
  constructor
  · rintro ⟨m, n, hlevel, htail⟩
    refine ⟨m, n, ?_, ?_⟩
    · simpa only [Prod.swap, add_comm] using hlevel
    · intro k
      simpa using congrArg Prod.swap (htail k)
  · rintro ⟨m, n, hlevel, htail⟩
    refine ⟨m, n, ?_, ?_⟩
    · simpa only [Prod.swap, add_comm] using hlevel
    · intro k
      simpa using congrArg Prod.swap (htail k)

end LPP.GeodesicGeometry
