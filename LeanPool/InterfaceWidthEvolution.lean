/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceWidthEvolution.Attainment
public import LeanPool.InterfaceWidthEvolution.Basic
public import LeanPool.InterfaceWidthEvolution.Evolution
public import LeanPool.InterfaceWidthEvolution.Falsification
public import LeanPool.InterfaceWidthEvolution.Regimes

/-!
# InterfaceWidthEvolution

Original Lean formalization by Joe Bolle with Kai, Apache-2.0.
Candidate model only. Claims only what Lean proves.

A finite-width interface layer with dimensionless width
`q = k * w` carries one internal amplitude, updated each
step by the width-weighted average of its previous value
and the incident amplitude; reflected and transmitted
outputs are the sharp matching coefficients times the new
internal amplitude. Iterating that specified step attains
peak reflection attenuated by `1 / (1 + q)`, a reflected
train whose amplitude sum is the full sharp amplitude and
whose energy is attenuated by `1 / (1 + 2 * q)`, an
unattenuated steady mode attained at a quantitative rate,
and an alternating mode attenuated by `1 / (1 + 2 * q)`.
Energy bookkeeping is exact, with stored layer energy and
a declared dissipation term. The sharp law is recovered
quantitatively as `q` tends to zero, reflection vanishes
quantitatively as `q` grows, and `q` is identified exactly
by the attained peak ratio while `k` and `w` separately
are not.

Reuse map: the sharp matching pair
(`BounceInterface.reflect`/`transmit`, `matching_unique`)
and the static attenuation filter (`BounceInterface.atten`,
`rEff`) are imported from BounceInterface and identified
with this project's coefficients by bridge theorems in
`Basic`; duplicated sign, range, flux-partition, and
filter lemmas delegate there. The headline is new proved
evolution attainment: iterating the layer step produces
the attenuated train, preserved sum, attenuated energy,
and steady/alternating modes that the static filter only
postulates. ColdFrontMeasured/ColdFrontEvolution share
the `1 / (1 + t)` shape and CoupledWaveReflection treats
sharp coupled evolution; both are referenced only, not
imported. No stack, cold-front box, or C19 sector claim. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY
4.0, distinct from this Apache-2.0 source. C19 foundation
is Greg D. Partin's construction, credited distinctly; not
a coauthor, no C19 result used. Physical realization of
the layer dynamics remains open.
-/
