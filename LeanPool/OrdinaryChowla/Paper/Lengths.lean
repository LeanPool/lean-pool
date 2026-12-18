/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Lengths.Selected
public import LeanPool.OrdinaryChowla.Paper.Lengths.Box.Upgrade
public import LeanPool.OrdinaryChowla.Direct.NativeDetector

/-! # Local uniformity at every growing length

`LocalUniformity.allLengths` turns the iterated Gowers limit into a
simultaneous estimate for every `K ≤ H ≤ X`. The corresponding sequence
limit is `AllLengths.tendsto`. The average is over `X ≤ n < 2*X`, and
the Gowers norm uses the integer cubes contained in the entire window.

`AllLengths.nilLengths` and `NilLengths.tendsto` give the interval-cut
version. At each start the supremum defining `nilPeak` permits a fresh
subinterval and any `Direct.NativeWord t q` with `t ≤ s`. This uses the
native rational filtered nilmanifold and its quotient metric.
The dimension, the rational log-heights of the structure constants and
the layer basis entries are at most `q`. The lattice grid parameter is
at most `exp q`. The test obeys `normBound ≤ 1` and
`log (2 + normBound + lipBound) ≤ q`. The orbit coefficients have no
size restriction. Both `s` and `q` are fixed before taking the limit.
The interval sum is divided by the ambient length `H`. The theorem
`NilLengths.selected` gives the estimate directly for prescribed choices
of intervals, degrees and words at every start.

The proof of the Gowers statement uses the explicit inequality
`Paper.Lengths.Box.dyadic_comparison`. Only the version for nilsequence
correlations uses the native cyclic detector.
-/

@[expose] public section

namespace Chowla

theorem AllLengths.nilLengths (ha : AllLengths) : NilLengths :=
  ha.nil_of_cycle Direct.exists_cyclic_native

theorem LocalUniformity.nilLengths (hu : LocalUniformity) : NilLengths :=
  hu.allLengths.nilLengths

end Chowla
