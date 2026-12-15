/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.LatticeCocycleTriangleShape
import LeanPool.LPPCommonDirection.Busemann.Process.ShiftTopology

public import LeanPool.LPPCommonDirection.Busemann.Process.NativeCocycleShellShape
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Analysis.PrefixMaximum
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Combinatorics.TriangleShellMaximum

/-! The native recovering-cocycle shape estimate on the origin triangle. -/
@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal BigOperators Topology
namespace LPP.Busemann

/-- An elementary extension of the native shell estimate gives sublinear
centered fluctuations over the closed origin triangle. The shell estimate is
JR1810.03580v3, Appendix B, Theorem B.3. -/
theorem ae_uniform_recovering_cocycle_triangle_shape
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : isShiftCovariantCocycle P processShift B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P processEnvironment B) :
    let mProc : MeasurableSpace ProcessSample := inferInstance
    let I : MeasurableSpace ProcessSample :=
      ⨅ z : Lattice, @MeasurableSpace.invariants ProcessSample mProc (processShift z)
    letI : MeasurableSpace ProcessSample := mProc
    let u : Fin 2 → ProcessSample → ℝ :=
      fun i => P[B 0 (finiteEdgeStep i) | I]
    let Δ : ℕ → Finset Lattice := fun n =>
      insert 0 (((Finset.Icc (0 : ℤ) (n : ℤ)).product
        (Finset.Icc (0 : ℤ) (n : ℤ))).filter
          (fun x => x.1 + x.2 ≤ (n : ℤ)))
    ∀ᵐ s ∂P, Tendsto (fun n : ℕ =>
      (Δ n).sup' (by dsimp [Δ]; exact Finset.insert_nonempty _ _)
        (fun x => |B 0 x s -
          (u 0 s * (x.1 : ℝ) + u 1 s * (x.2 : ℝ))|) / (n : ℝ))
      atTop (𝓝 0) := by
  exact ae_uniform_recovering_cocycle_triangle_shape_of_action μ hmoment P processShift
    processEnvironment measurable_fst hMarginal processShift_zero processShift_add hShift B hB hInt
    hRec

end LPP.Busemann
