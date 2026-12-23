/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import Mathlib.MeasureTheory.VectorMeasure.Basic

/-!
# The signed data of the problem (`datasol#signed-data`)

Definition `defdata`: "The data of the problem consist of a finite signed
Radon measure `λ` on `𝓜` and of a functional `ℒ ∈ V'` (the load); in the Dirichlet problem we also
prescribe a trace `g ∈ T_g`."

`𝓜 = P.carrier Ω` and `V = P.testSubmodule Ω p`. A `SignedMeasure` on the subtype
`↥𝓜` is real valued, hence finite; `𝓜` is `Ω` or `closure Ω` for a bounded `Ω`
(standing assumption), and every finite Borel measure on such a subset of `ℝⁿ` is Radon,
so no further hypothesis is needed. The trace is prescribed only in the Dirichlet problem:
its type `PrescribedTrace` is the trace space `T_g` for `P = .dirichlet` and the one-point type for
`P = .neumann`. The capacitary decomposition is a separate statement.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `datasol#signed-data`: the type of the prescribed trace, `T_g` in the
Dirichlet problem and nothing (`PUnit`) in the Neumann problem. -/
abbrev PrescribedTrace {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] : Type :=
  match P with
  | .dirichlet => TraceSpace Ω hΩb hΩL p
  | .neumann => PUnit

/-- `datasol#signed-data`: the signed data `(λ, ℒ, g)` of the problem `P`:
a finite signed (Radon) measure `λ` on `𝓜`, a load `ℒ ∈ V'`, and, in the Dirichlet problem, a
trace `g ∈ T_g`. -/
structure SignedData {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] where
  /-- The finite signed Radon measure `λ` on `𝓜`. -/
  measure : SignedMeasure ↥(P.carrier Ω)
  /-- The load `ℒ ∈ V'`. -/
  load : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ
  /-- The prescribed trace `g ∈ T_g` (Dirichlet problem only). -/
  trace : PrescribedTrace P Ω hΩb hΩL p

end PLaplace.Paper

end
