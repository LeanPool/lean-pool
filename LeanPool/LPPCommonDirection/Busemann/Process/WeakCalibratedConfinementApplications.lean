/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessEnvironment
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RecoveryAE
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Process.CalibratedConfinement
public import LeanPool.LPPCommonDirection.Busemann.Process.WeakCalibratedConfinement
public import LeanPool.LPPCommonDirection.Busemann.Process.WeakExtremeSupportLower
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.UniformShapeAllStarts
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
import Mathlib.Tactic

/-!
# Confinement from a lower cocycle estimate

We transfer the origin shape estimate to every lattice start and combine it with a lower cocycle
bound. At an extreme supporting tilt, this confines calibrated endpoints to the contact interval
for Theorem A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped NNReal Topology

namespace LPP.Busemann

/-- Calibrated endpoint directions approach the contact interval when the origin
shape estimate and a lower cocycle bound hold. Translation gives the estimate
from every start. This is the confinement step in Theorem A.4(a) of
arXiv:1908.09040v3. -/
theorem ae_calibrated_confinement_of_shape_and_lower_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (weights : Ω → Environment) (hWeightsMeas : Measurable weights)
    (hMarginal : P.map weights = environmentLaw μ)
    (C : Lattice → Lattice → Ω → ℝ)
    (hAdd : ∀ᵐ s ∂P, isAdditive (fun x y => C x y s))
    (hRec : recoversWeightMapAE P weights C)
    (g : Quadrant → ℝ)
    (hHom : ∀ (c : ℝ≥0) (z : Quadrant), g (c • z) = (c : ℝ) * g z)
    (hOrigin : ∀ᵐ ω ∂environmentLaw μ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z : ℕ × ℕ,
        N ≤ z.1 + z.2 →
        |lastPassage ω (0, 0) z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤
          ε * ((z.1 + z.2 : ℕ) : ℝ))
    (h : SupportTilt g)
    (hLower : ∀ᵐ s ∂P, ∀ x : Lattice, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        -h.val.1 * (z.1 : ℝ) + -h.val.2 * (z.2 : ℝ) -
          ε * ((z.1 + z.2 : ℕ) : ℝ) ≤
            C x (x + ((z.1 : ℤ), (z.2 : ℤ))) s)
    (left right : InteriorDirection)
    (hContinuous : ContinuousOn (fun t : ℝ =>
      g (Real.toNNReal t, Real.toNNReal (1 - t))) (Set.Icc 0 1))
    (hContact : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      (g (Real.toNNReal t, Real.toNNReal (1 - t)) +
        h.val.1 * t + h.val.2 * (1 - t) = 0 ↔
          (left.val.1 : ℝ) ≤ t ∧ t ≤ (right.val.1 : ℝ))) :
    ∀ᵐ s ∂P, ∀ x : Lattice, ∀ d : ℕ → ℕ × ℕ,
      (∀ n, (d n).1 + (d n).2 = n) →
      ∀ p : (n : ℕ) → LPPDifferentiability.Path x (d n),
        (∀ n, ∀ k : Fin ((d n).1 + (d n).2),
          C ((p n).vertex k.castSucc) ((p n).vertex k.succ) s =
            weights s ((p n).vertex k.castSucc)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          (left.val.1 : ℝ) - ε < ((d n).1 : ℝ) / (n : ℝ) ∧
          ((d n).1 : ℝ) / (n : ℝ) < (right.val.1 : ℝ) + ε := by
  classical
  -- Transfer the shape events through the weight map.
  have hWeightMP : MeasurePreserving weights P (environmentLaw μ) :=
    ⟨hWeightsMeas, hMarginal⟩
  have hShape := ae_uniform_passage_shape_all_starts_of_origin μ g hOrigin
  have hShapeP := hWeightMP.quasiMeasurePreserving.ae hShape
  have hNormalized := LPP.ae_normalized_passage_shape_all_starts_of_origin
    μ g hHom hOrigin
  have hNormalizedP := hWeightMP.quasiMeasurePreserving.ae hNormalized
  filter_upwards [hAdd, hRec, hLower, hShapeP, hNormalizedP]
    with s hAddS hRecS hLowerS hShapeS hNormalizedS
  intro x d hlen p hcal ε hε
  let Cω : Lattice → Lattice → ℝ := fun a b => C a b s
  have hCω : isAdditive Cω := by simpa [Cω] using hAddS
  have hRecω : recoversEnvironment (weights s) Cω := by
    simpa [Cω] using hRecS
  have hShapeAtX := hShapeS x
  have hPassage : Tendsto (fun n =>
      lastPassage (weights s) x (d n) / (n : ℝ) -
        g (Real.toNNReal (((d n).1 : ℝ) / (n : ℝ)),
          Real.toNNReal (1 - ((d n).1 : ℝ) / (n : ℝ)))) atTop (𝓝 0) :=
    hNormalizedS x d hlen
  have hEndpoint := calibrated_endpoints_centered_of_uniform_lower
    (weights s) Cω hCω hRecω g hHom h x (hLowerS x) hShapeAtX d hlen p hcal
  -- Apply calibration and passage convergence to confine the endpoints.
  exact calibrated_endpoints_confined_to_contact_interval
    (weights s) Cω hCω hRecω g h left right x d hlen p hcal
    hContinuous hContact hPassage hEndpoint ε hε

/-- Supports the confinement step in the proof of Theorem A.4(a) of
arXiv:1908.09040v3 by pinning the weak-moment lower estimate at an extreme
support tilt to confine endpoints to the given contact interval. -/
theorem ae_calibrated_endpoints_confined_of_extreme_support_lower
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hneg : LPPStatements.HasNegativePartMomentAbove μ 1)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : isShiftCovariantCocycle P processShift B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P processEnvironment B)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (η : InteriorDirection) (h : SupportTilt g)
    (hh : SupportsAt g η h.val)
    (hext : (∀ k : SupportTilt g, SupportsAt g η k.val → h.val.1 ≤ k.val.1) ∨
      (∀ k : SupportTilt g, SupportsAt g η k.val → k.val.1 ≤ h.val.1))
    (hMean : ∀ i : Fin 2,
      (∫ s, B 0 (finiteEdgeStep i) s ∂P) = -finiteTiltCoordinate h.val i)
    (left right : InteriorDirection)
    (hContinuous : ContinuousOn (fun t : ℝ =>
      g (Real.toNNReal t, Real.toNNReal (1 - t))) (Set.Icc 0 1))
    (hContact : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      (g (Real.toNNReal t, Real.toNNReal (1 - t)) +
        h.val.1 * t + h.val.2 * (1 - t) = 0 ↔
          (left.val.1 : ℝ) ≤ t ∧ t ≤ (right.val.1 : ℝ))) :
    ∀ᵐ s ∂P, ∀ x : Lattice, ∀ d : ℕ → ℕ × ℕ,
      (∀ n, (d n).1 + (d n).2 = n) →
      ∀ p : (n : ℕ) → LPPDifferentiability.Path x (d n),
        (∀ n, ∀ k : Fin ((d n).1 + (d n).2),
          B ((p n).vertex k.castSucc) ((p n).vertex k.succ) s =
            processEnvironment s ((p n).vertex k.castSucc)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          (left.val.1 : ℝ) - ε < ((d n).1 : ℝ) / (n : ℝ) ∧
          ((d n).1 : ℝ) / (n : ℝ) < (right.val.1 : ℝ) + ε := by
  -- Combine the shape event with the lower cocycle estimate.
  have hHom (c : ℝ≥0) (z : Quadrant) :
      g (c • z) = (c : ℝ) * g z := hShape.2.1 c z
  have hOrigin : ∀ᵐ ω ∂environmentLaw μ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z : ℕ × ℕ,
        N ≤ z.1 + z.2 →
        |lastPassage ω (0, 0) z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤
          ε * ((z.1 + z.2 : ℕ) : ℝ) := hShape.2.2.2
  have hLower := ae_uniform_recovering_cocycle_lower_at_extreme_support
    μ hneg P hMarginal hShift B hB hInt hRec g hShape η h hh hext hMean
  have hAdd : ∀ᵐ s ∂P, isAdditive (fun x y => B x y s) := hB.2.2
  exact ae_calibrated_confinement_of_shape_and_lower_bound
    μ P processEnvironment measurable_fst hMarginal B hAdd hRec g hHom hOrigin h hLower
    left right hContinuous hContact

end LPP.Busemann
