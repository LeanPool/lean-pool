/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MinPathEntropyBoundAuxMain
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Entropy bound for a minimum of path sums

Source: Part V, Section 2. For a nonempty finite family `fam` of edge sets of at most `L` edges and
independent
weights supported in `[0, M]`, the minimum `F` of the path sums satisfies, for every real `l`,
`Ent(e^{lF}) ≤ (l²/2) e^{(lM)₊} L M² E e^{lF}`, where `Ent(e^{lF}) = l E[F e^{lF}] - E e^{lF} log E
e^{lF}`.
Proof: with `F_e^max` the minimum with the weight of `e` replaced by `M`, `Δ_e = F_e^max - F ∈ [0,
M]`, `Δ_e = 0` off a
minimizing path, so `∑_e Δ_e² ≤ L M²` (Part V, Section 2); tensorization (`entropy_tensorization`),
the bound
`Ent_e(Z) ≤ E_e[Z log(Z/c) - Z + c]` with `c = e^{l F_e^max}` (Part V, Section 2) and `e^u - u - 1 ≤
(u²/2) e^{u₊}`. The weights
are supported in `[0, M]` only almost surely, so the proof works with clipped weights (equal almost
surely).
Uses: `entropy_tensorization`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The entropy inequality for `e^{lF}`, `F` a minimum of path sums (Part V, Section 2). -/
theorem minPath_entropy_bound
    (E : Type) [Fintype E] (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (M : ℝ) (hM : 0 ≤ M) (L : ℕ) (hν : ∀ e, ∀ᵐ x ∂(ν e), x ∈ Set.Icc 0 M)
    (fam : Finset (Finset E)) (hfam : fam.Nonempty) (hL : ∀ γ ∈ fam, γ.card ≤ L)
    (Fv : (E → ℝ) → ℝ) (hFv : ∀ w, Fv w = fam.inf' hfam (fun γ => ∑ e ∈ γ, w e)) (l : ℝ) :
    l * (∫ w, Fv w * Real.exp (l * Fv w) ∂(Measure.pi ν)) -
        (∫ w, Real.exp (l * Fv w) ∂(Measure.pi ν)) *
          Real.log (∫ w, Real.exp (l * Fv w) ∂(Measure.pi ν)) ≤
      l ^ 2 / 2 * Real.exp (max (l * M) 0) * ((L : ℝ) * M ^ 2) *
        ∫ w, Real.exp (l * Fv w) ∂(Measure.pi ν) := by
  exact MinPathEntropy.entropy_bound_ae ν M hM L hν fam hfam hL Fv hFv l

end AhlbergHoffman.Strict.Improvement
