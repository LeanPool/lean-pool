/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Cubic
public import LeanPool.SharpSingularity.Janson.GraphCount
public import LeanPool.SharpSingularity.Section2.CosetGap
public import LeanPool.SharpSingularity.Section2.KernelBound
public import LeanPool.SharpSingularity.Witness

/-!
# The singularity probability of a random cubic graph

Source: url:https://delphi.science/r/palomar/PALOMAR-2026-12-08-000016
Authors: Yuhao Lei
Status: verified
Main declarations: `SharpSingularity.singular_prob_cubic`,
  `SharpSingularity.singular_twinFree_prob_cubic`, `SharpSingularity.tendsto_card_regularGraphs`
Tags: random regular graphs, configuration model, adjacency matrices
MSC: 05C80, 15B52, 60B20
-/

/-!
## Manuscript versions

The advertised limits follow Theorem 1.1 of Lei's *The singularity probability of a
random cubic graph*. Several imported intermediate results use the numbering of Lei's
earlier manuscript, *Sharp singularity probabilities for random cubic and quartic graphs*,
as documented in the [earlier upstream README][earlier].

The [pinned comparison with the cubic paper][comparison] maps the local-transfer result
to Lemma 5.2 and Corollary 5.3. It describes the coset gap as an elementary variant of
Lemma 7.1 with an explicit bound and records that the cubic stopping-set estimate proves
`o(1/n)` in place of the stronger rate in (4.5).

[earlier]: https://github.com/yuhaolei-ctrl/sharp-singularity-lean/blob/27b7feda1c139c04bb273f9d2c06d351464f478e/README.md
[comparison]: https://github.com/yuhaolei-ctrl/sharp-singularity-lean/blob/ce34517371cbde3c8ed9909e9590f1961c5f67eb/README.md#how-the-lean-proof-relates-to-the-paper
-/
