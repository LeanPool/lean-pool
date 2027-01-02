/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.HypergraphonCounting.LinearPatterns
public import LeanPool.HypergraphonCounting.WeakRegularity

/-!
# Counting lemmas and weak regularity for k-uniform hypergraphons

Source: arxiv:1302.1634, doi:10.1002/rsa.20537
Authors: C. Vuong
Status: verified
Main declarations: `HypergraphLimits.Hypergraphon.abs_homDensity_sub_le`,
  `HypergraphLimits.Hypergraphon.abs_homDensity_sub_le_symmCutNorm`,
  `HypergraphLimits.exists_counting_vertexCutNorm_iff`,
  `HypergraphLimits.Hypergraphon.exists_symmCutNorm_sub_step_le`
Tags: hypergraph-limits, hypergraphons, cut-norm, counting-lemma, regularity-lemma
MSC: 05C65, 05C80, 60C05
-/

/-!
## Overview

* `LeanPool.HypergraphonCounting.Hypergraphon`: `k`-uniform hypergraphons and their homomorphism
  densities.
* `LeanPool.HypergraphonCounting.CutNorm`: the `(k-1)`-cut norm and its counting lemma.
* `LeanPool.HypergraphonCounting.SymmetricCutNorm`: the norm with symmetric test functions. It is
  at most the previous one, which is at most `k ^ k` times it.
* `LeanPool.HypergraphonCounting.CliqueHypergraphon`: the cliques of a random graph.
* `LeanPool.HypergraphonCounting.VertexCutNorm`: this norm does not separate these cliques from
  independent edges.
* `LeanPool.HypergraphonCounting.LinearPatterns`: the patterns that the vertex cut norm counts, for
  every `k`. Section 3 of the source treats linear patterns and `K₄⁽³⁾` for finite 3-uniform
  hypergraphs.
* `LeanPool.HypergraphonCounting.WeakRegularity`: averages on a partition and the weak regularity
  lemma. Lemma 5.2 of the source assumes `k ≥ 2`; the case `k = 1` is an extension.

The coordinates and the vertex cut norm come from `LeanPool.CutNormSampling`. Tau Ceti has the
counting lemma and the Frieze--Kannan weak regularity lemma of graphons, which correspond
to `k = 2`. Here `k` is arbitrary, and for `k ≥ 3` a hypergraphon also reads the coordinates of
the larger proper subsets.
-/
