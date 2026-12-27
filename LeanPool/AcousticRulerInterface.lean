/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AcousticRulerInterface.Attainment
public import LeanPool.AcousticRulerInterface.Basic
public import LeanPool.AcousticRulerInterface.Evolution
public import LeanPool.AcousticRulerInterface.Falsification
public import LeanPool.AcousticRulerInterface.Interval
public import LeanPool.AcousticRulerInterface.Regimes

/-!
# AcousticRulerInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known standard
ruler relation and the specified dynamics.

Known relation: the baryon acoustic peak is a
standard ruler; apparent angle is ruler over
distance, measured record cited qualitatively only
with no measured value used. Candidate: density is
the sector, sigma is the interface width, and the
ruler a survey reads is the sharp ruler plus sigma,
so the apparent angle exceeds sharp by sigma over
distance, two-distance ratios cancel the width
while products keep it, interval readouts force
sharp width bounds and disjoint intervals falsify,
an absolute readout identifies sigma while ratios
cannot, ignoring width underestimates distance by
exactly sigma over ruler plus sigma, width
relaxation and accumulated angle have exact closed
forms and attain every tolerance at stable gains,
and exact kill criteria are proved. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
C19 foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/
