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
