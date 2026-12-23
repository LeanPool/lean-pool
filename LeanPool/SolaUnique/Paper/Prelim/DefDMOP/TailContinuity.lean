/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import LeanPool.SolaUnique.Paper.Conditional.Prelim.DefDMOP.TailContinuity
public import LeanPool.SolaUnique.Library.Sobolev.HolderRepresentative.Morrey

/-!
# Continuous representatives of the tail partners (`def:DMOP#tail-continuity`)

The statement `def:DMOP#tail-continuity`, proved from
`PLaplace.Paper.def_DMOP.tail_continuity_of_inputs` and the library result
`PLaplace.exists_holder_rep`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `def:DMOP#tail-continuity`: on a bounded Lipschitz domain, a function in
`W^{1,r}(Ω) ∩ L^∞(Ω)`, `r > n`, has a representative continuous on `Ω̄`, integrable against every
finite measure on `Ω`. -/
theorem def_DMOP.tail_continuity {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (r : ℝ) (hr : (n : ℝ) < r) (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hw : MemSobolev Ω r (by linarith) w G)
    (hwb : MemLp w ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ f : (Fin n → ℝ) → ℝ, f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w ∧
      ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) ∧
      ∀ ν : FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
        Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => f x)
          (ν : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  exact def_DMOP.tail_continuity_of_inputs PLaplace.exists_holder_rep Ω hΩb hΩL p hp hpn r hr w G
    hw hwb

end PLaplace.Paper

end
