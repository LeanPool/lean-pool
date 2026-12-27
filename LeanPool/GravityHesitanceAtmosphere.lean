/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravityHesitanceAtmosphere.Attainment
public import LeanPool.GravityHesitanceAtmosphere.Basic
public import LeanPool.GravityHesitanceAtmosphere.Evolution
public import LeanPool.GravityHesitanceAtmosphere.Falsification
public import LeanPool.GravityHesitanceAtmosphere.Regimes

/-!
# GravityHesitanceAtmosphere

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known relations
and the specified dynamics.

Gravity hesitates at the planet boundary across a
width `sigma`: the effective gravity fraction relaxes
to `H / (H + sigma)` for declared scale height `H`,
the atmosphere sees effective height `H + sigma` and
an equilibrium column scaled by `1 + sigma / H`, and
the mass surface gravity reports differs from the
outside mass by the hesitance fraction. Light bouncing
off the same boundary is BounceInterface sharp
reflection attenuated across the same width, and that
electromagnetic channel identifies `sigma`, as does
the mass difference. At fixed inputs the baseline scale height, Jeans parameter,
and squared escape speed cannot recover every `sigma`; that
obstruction is proved. Cross-channel mismatch is a
kill criterion, not a refit. Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. C19 foundation
is Greg D. Partin's construction, credited distinctly;
not a coauthor, no C19 result used. Physical
realization remains open.
-/
