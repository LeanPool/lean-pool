/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiSigmaDensity.Basic
public import LeanPool.DesiSigmaDensity.Coupled
public import LeanPool.DesiSigmaDensity.Evolution
public import LeanPool.DesiSigmaDensity.Falsification
public import LeanPool.DesiSigmaDensity.PhaseBeat
public import LeanPool.DesiSigmaDensity.WidthSector

/-!
# DesiSigmaDensity: specified evolution meshing DESI timing,
# candidate sigma width, and density sector

Original Lean formalization, provenance a mix: Joseph Bolle
directed, designed, and reviewed the model; Kai (AI assistant)
carried out the Lean formalization, audit, and LeanPool port.
Released under Apache-2.0 as in the file headers. Candidate
model only. Claims only what Lean proves.

The specified discrete evolution advances relative DESI phase by
the declared rate `380/8757` cycles per Gyr, relaxes interface
width a quarter of the way toward a density-dependent target
built from the declared candidate width `719/1000`, and relaxes
normalized density an eighth of the way toward critical density
`1`. Declared inputs, none derived here: DESI fit periods
`278/10` and `126/10` Gyr, amplitudes `381/10000` and
`477/10000`, span `571/100` Gyr; scaled sigma candidates
`4798/1000` and `1557/1000`; tangent ratio `12/361` and sector
shares. Sigma is a candidate only: the dynamics are proved for
every positive target alike, so they do not derive or select
sigma. Attainment is characterized exactly: factor bounds,
target bounds, and phase cycles are attained at stated corners
and step counts, while the width target and critical density
are never attained in finite time from any other start, and the
density sector never crosses in finite time. The width target
moves as the density relaxes, so the coupled trajectory is solved
exactly in `Coupled`: moving-target gap decaying by `(7/8)^n`,
coupled width closed form with `(3/4)^n` memory and density
forcing, every declared input pinned to one exact rational, and a
fixed falsifier that no refit can move. Changing any input is a
different model.

Licenses kept distinct: Joseph Bolle's main paper,
https://doi.org/10.5281/zenodo.24525538, is CC BY background
only, not the licensed Lean source. C19 lattice context is
Greg D. Partin's work under the MIT license, distinct from both
the CC BY paper and this Apache-2.0 Lean source; no C19 code or
result is copied or restated. DESI DR2 BAO measurements
(arXiv:2503.14738, arXiv:2503.14739) are the data behind the
stated timing inputs; no data are entered and this is not a
DESI Collaboration fit. Planck Collaboration 2018 results VI
(Astron. Astrophys. 641, A6 (2020), arXiv:1807.06209) supplied
the fixed baseline cosmology against which the stated timing
inputs were obtained upstream; no Planck value is entered here,
normalized critical density `1` is not a Planck value, and
changing that baseline is a refit, hence a different model.

Entry point: `LeanPool.DesiSigmaDensity`, which publicly
imports every implementation module, so all main declarations
are reachable from the entry.
-/
