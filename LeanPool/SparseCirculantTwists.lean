/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Checks
public import LeanPool.SparseCirculantTwists.Original
public import LeanPool.SparseCirculantTwists.GeneralQuotient
public import LeanPool.SparseCirculantTwists.Decimal
public import LeanPool.SparseCirculantTwists.Additive
public import LeanPool.SparseCirculantTwists.Base101
public import LeanPool.SparseCirculantTwists.Global
public import LeanPool.SparseCirculantTwists.SharpBinary
public import LeanPool.SparseCirculantTwists.SharpThreshold
public import LeanPool.SparseCirculantTwists.SharpPacking
public import LeanPool.SparseCirculantTwists.SharpTorsion
public import LeanPool.SparseCirculantTwists.GadgetTail
public import LeanPool.SparseCirculantTwists.Certificate1019
public import LeanPool.SparseCirculantTwists.SqrtProb
public import LeanPool.SparseCirculantTwists.SqrtEndpoint
public import LeanPool.SparseCirculantTwists.SqrtMixGrid
public import LeanPool.SparseCirculantTwists.SqrtMixBlocks
public import LeanPool.SparseCirculantTwists.SqrtMixDraw
public import LeanPool.SparseCirculantTwists.SqrtMixBound
public import LeanPool.SparseCirculantTwists.SqrtMix
public import LeanPool.SparseCirculantTwists.SqrtCountDefs
public import LeanPool.SparseCirculantTwists.SqrtCountSmall
public import LeanPool.SparseCirculantTwists.SqrtCount
public import LeanPool.SparseCirculantTwists.SqrtSum
public import LeanPool.SparseCirculantTwists.SqrtScale
public import LeanPool.SparseCirculantTwists.SqrtMin
public import LeanPool.SparseCirculantTwists.SqrtLoss
public import LeanPool.SparseCirculantTwists.SqrtGap
public import LeanPool.SparseCirculantTwists.SqrtUniform
public import LeanPool.SparseCirculantTwists.SharpPackingExample
public import LeanPool.SparseCirculantTwists.SharpPackingPhase
public import LeanPool.SparseCirculantTwists.SharpPackingStable
public import LeanPool.SparseCirculantTwists.CubeSlice
public import LeanPool.SparseCirculantTwists.CubeGrid
public import LeanPool.SparseCirculantTwists.CubeUnit
public import LeanPool.SparseCirculantTwists.CubeStrict
public import LeanPool.SparseCirculantTwists.CubeEndpoint
public import LeanPool.SparseCirculantTwists.CubeDouble
public import LeanPool.SparseCirculantTwists.CubeSpectral
public import LeanPool.SparseCirculantTwists.CubeEquality

/-!
# Stable twisted states on sparse circulant graphs

Source: url:https://github.com/tch-netizen/sparse-circulant-twisted-states/blob/146cfdda49ccb0a01e5c0152be528c9a16b137e7/README.md
Authors: Ting-Chun Huang
Status: verified
Main declarations: `Twist.exists_stable_of_degree`, `Twist.RootGap.min_no_stable_sqrt`,
  `Twist.Cert.exact_order`
Tags: kuramoto, circulant-graphs, spectral-graph-theory
MSC: 34D06, 05C50
-/

/-!
Upstream source and attribution: https://github.com/tch-netizen/sparse-circulant-twisted-states/tree/146cfdda49ccb0a01e5c0152be528c9a16b137e7
-/
