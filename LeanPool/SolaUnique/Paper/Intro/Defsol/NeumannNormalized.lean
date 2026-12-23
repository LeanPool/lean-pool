/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec

/-!
# Normalized Neumann solutions (`defsol#neumann-normalized`)

Definition `defsol`: "A Neumann solution is called normalized if
`∫_Ω u dx = 0`."

The predicate is the conjunction of the frozen `IsAbsoluteRenormalizedNeumannSolution` and the
normalization, in the form used by the frozen theorem `thm2`
(`absoluteRenormalized_neumann_wellPosed`). The integral is a genuine Lebesgue integral: by (R1)
with `s = 1` (admissible since `s* > 1` for `2 < p < n`) every absolute renormalized solution is
integrable on `Ω`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `defsol#neumann-normalized`: `u` is a normalized absolute renormalized
solution of the Neumann problem for `(a, μ, ℒ)`, i.e. a Neumann solution with `∫_Ω u dx = 0`. -/
def IsNormalizedAbsoluteRenormalizedNeumannSolution {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (u : (Fin n → ℝ) → ℝ) : Prop :=
  IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ∧
    ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0

/-- `defsol#neumann-normalized`: an absolute renormalized Neumann solution
is integrable on `Ω` (by (R1) with `s = 1`), so the normalization integral is a genuine one. -/
theorem defsol.neumann_normalized.integrable {n : ℕ}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μ : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ} {u : (Fin n → ℝ) → ℝ}
    (hu : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u) :
    Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨-, G, -, -, -, -, -, hR1, -⟩ := hu
  have hs : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) :=
    (show (1 : ℝ) < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  have h1 := (hR1 1 le_rfl hs).1
  rw [ENNReal.ofReal_one] at h1
  exact memLp_one_iff_integrable.1 h1

end PLaplace.Paper

end
