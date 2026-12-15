/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.Zarankiewicz.Culik
public import LeanPool.Zarankiewicz.Design
public import LeanPool.Zarankiewicz.Fano
public import LeanPool.Zarankiewicz.Graph
public import LeanPool.Zarankiewicz.ProjectivePlane

/-!
# Roman's Zarankiewicz bound and extremal incidence designs

Source: url:https://github.com/bibek-nagpal/extremal-combinatorics-lean/tree/a7c639d9b083a58e3743c27479ecb1af078c3066
Authors: Bibek Nagpal
Status: verified
Main declarations: `Zarankiewicz.roman`, `Zarankiewicz.roman_eq_iff`,
  `SimpleGraph.zarankiewicz_roman`, `Zarankiewicz.isGreatest_culik`,
  `Configuration.ProjectivePlane.isGreatest_rectangleFree`,
  `IncidenceSystem.IsUniform.replication_eq_div`
Tags: extremal-combinatorics, bipartite-graphs, incidence-geometry, design-theory
MSC: 05D05, 05B05, 05B25
-/

/-! ## References

* Steven Roman, [A problem of Zarankiewicz](https://doi.org/10.1016/0097-3165(75)90007-2),
  Journal of Combinatorial Theory, Series A 18 (1975), 187–198. Theorem 1 gives the upper bound
  in the range `r ≤ k`. Lean clears the denominator and proves the resulting inequality
  for every natural `k`.
* Karel Čulík, [Teilweise Lösung](https://doi.org/10.4064/ap-3-1-165-168),
  Annales Polonici Mathematici 3 (1956), 165–168. On admissible sizes, complementing the
  entries and subtracting one from the forcing threshold gives the extremal maximum.
  Lean includes cases where the forbidden rectangle cannot fit.
* István Reiman, [Über ein Problem von K. Zarankiewicz](https://doi.org/10.1007/BF02020254),
  Acta Mathematica Academiae Scientiarum Hungaricae 9 (1958), 269–273. The square equality
  construction uses a projective plane over a finite field. Lean permits arbitrary finite
  projective planes, including non-Desarguesian ones.
* Noam Elkies, [Math 165 course notes](https://people.math.harvard.edu/~elkies/M165.24/notes.html),
  design parameters and the count of blocks containing a fixed subset. The arbitrary-strength
  identity specializes to the singleton replication formula for two-designs, also developed in
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/28888d633efccda84025ae07299d1c0e3a7b97da/TauCeti/Combinatorics/Design/Basic.lean#L156-L161).
-/
