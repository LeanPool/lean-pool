/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EquivalencePrincipleInterface.Attainment
public import LeanPool.EquivalencePrincipleInterface.Basic
public import LeanPool.EquivalencePrincipleInterface.Evolution
public import LeanPool.EquivalencePrincipleInterface.Falsification
public import LeanPool.EquivalencePrincipleInterface.Regimes

/-!
# EquivalencePrincipleInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Eötvös
readout relation and the specified dynamics.

Known relation: two bodies in the same field fall
with accelerations whose Eötvös parameter
`2 * (a1 - a2) / (a1 + a2)` is zero exactly when the
accelerations agree; free-fall universality tests
keep returning it consistent with zero for different
compositions (Eötvös, Pekár and Fekete 1922;
MICROSCOPE, Touboul et al. 2022, cited qualitatively
only, no measured value used). Candidate: gravity
hesitates across an interface of width `sigma`
against declared scale `H`, hesitance fraction
`sigma / (H + sigma)`, and each composition couples
with declared coupling `c` to fall at
`g * (1 + c * h)`. Exact universality holds exactly
at zero width or equal couplings; otherwise the
differential acceleration, Eötvös readout,
three-body closure, field and width scaling, and
semi-implicit pair-fall evolution are exact, with
closed forms, curvature, modified-energy invariant,
driven attainment, eventual exceedance, saturation
bounds, obstructions, and kill criteria proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
