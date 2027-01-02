/-
Copyright (c) 2026 Christophe Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christophe Vuong
-/
module

public import LeanPool.CutNormSampling.SamplingLemma

/-!
# The first sampling lemma for the vertex cut norm of k-uniform kernels

Source: arxiv:math/0702004, doi:10.1016/j.aim.2008.07.008
Authors: Christophe Vuong
Status: verified
Main declarations: `HypergraphLimits.vertexCutNorm_le_integral_arrayCutNorm_add`,
  `HypergraphLimits.abs_integral_arrayCutNorm_sub_le`,
  `HypergraphLimits.measureReal_abs_arrayCutNorm_sub_ge_le`
Tags: hypergraph-limits, graphons, cut-norm, sampling, concentration-inequalities
MSC: 05C65, 60C05, 05C80
-/

/-!
## Overview

* `LeanPool.CutNormSampling.FaceCoordinates`: the coordinates of a `k`-uniform hypergraphon, one
  for each nonempty proper subset of the vertices of an edge, and the maps that preserve their
  measure.
* `LeanPool.CutNormSampling.VertexCutNorm`: the vertex cut norm of a kernel, with test functions of
  one vertex each.
* `LeanPool.CutNormSampling.RandomSubarray`: the sum of an array over a box, bounded by a mean over
  a few random positions.
* `LeanPool.CutNormSampling.SamplingLemma`: the sample of a kernel, the two bounds for its mean
  norm, and the concentration by McDiarmid's inequality, which Tau Ceti supplies.

Tau Ceti has the cut norm of graphons, and proves that the samples of a graphon converge to it in
cut distance, in probability. The statements here bound the norm of the sample of one kernel, with
an explicit rate and for every `k > 1`.

For `k ≥ 3` the test functions read one vertex each. This norm is weaker than the ones that control
the densities of all hypergraphs, and nothing is claimed here for those norms.
-/
