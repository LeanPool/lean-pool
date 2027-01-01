/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Provider.ExistsUniqueCapacitaryDecomposition

/-!
# Existence and uniqueness of the capacitary decomposition

In the paper: "The decomposition in (decdec) exists and is unique, see Lemma `cap-dec`".
Definition `defdata` speaks of "the" decomposition, so this well-definedness
theorem accompanies `IsCapacitaryDecomposition`. It is stated on the manuscript's carrier
`𝓜 = P.carrier Ω`, with the standing assumptions of Section 1.2 (bounded connected open `Ω` with
Lipschitz boundary, `2 < p < n`) as explicit hypotheses.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- Every finite signed measure on `𝓜` has exactly one capacitary decomposition. -/
theorem existsUnique_capacitaryDecomposition {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (μ : SignedMeasure ↥(P.carrier Ω)) :
    ∃! d : SignedMeasure ↥(P.carrier Ω) × FiniteMeasure ↥(P.carrier Ω) ×
        FiniteMeasure ↥(P.carrier Ω),
      IsCapacitaryDecomposition p P Ω hΩb μ d.1 d.2.1 d.2.2 :=
  by exact PLaplace.Provider.existsUnique_capacitaryDecomposition P Ω hΩb hΩc hΩL p hp hpn μ

end PLaplace

end
