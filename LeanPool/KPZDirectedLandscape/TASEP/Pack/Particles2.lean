/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Notation

/-!
# Labels of finite particle configurations

Labels enumerate each finite site set from right to left, including the
empty configuration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Label a finite site set in decreasing spatial order. -/
noncomputable def configOfSites (s : Finset ℤ) : Config s.card :=
  ⟨fun i => s.orderEmbOfFin rfl i.rev, (s.orderEmbOfFin rfl).strictMono.comp_strictAnti
    Fin.rev_strictAnti⟩

open Classical in
theorem range_configOfSites (s : Finset ℤ) : Set.range (configOfSites s).val = (s : Set ℤ) := by
  change Set.range (s.orderEmbOfFin rfl ∘ Fin.rev) = (s : Set ℤ)
  rw [Fin.rev_surjective.range_comp, Finset.range_orderEmbOfFin]

open Classical in
theorem configOfSites_mem (s : Finset ℤ) (i : Fin s.card) : (configOfSites s).val i ∈ s := by
  have hi := Set.mem_range_self (f := (configOfSites s).val) i
  rw [range_configOfSites] at hi
  exact hi

end KPZDirectedLandscape.TASEP
