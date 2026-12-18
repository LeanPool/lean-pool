/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2SuccInactive
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2SuccActive

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:50-54
- step: The induction at a positive number of axes has two parts: preserving the joint diagrams of
  the entire boundary, and realizing successive extensions of a partial match inside the given
  target.
- excerpt: aec.tex 4676 "The induction at a positive number of axes has two parts: preserving the
  joint diagrams of the entire boundary, and realizing successive extensions of a partial match
  inside the given target. The first part supplies, among other things, the missing compatibility
  on actual intersections."
- note: REPAIR OF STUB DECOMPOSITION: positive-axis case of `infra_12_2_step` (Dec 15); the
  zero-axis case is `infra_12_2_step_zero`. Split (Dec 15) by whether the top label is active:
  `infra_12_2_succ_inactive` (aec.tex 4680) and `infra_12_2_succ_active` (aec.tex 4768–4788).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_step_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ)
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D (n + 1) L μ := by
  by_cases htop : Finset.univ ∈ L
  · exact infra_12_2_succ_active K D hD hD0 hls0 n ih hL htop
  · exact infra_12_2_succ_inactive K D hD hD0 hls0 n hL htop

end
end AEC
