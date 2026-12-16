/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Assembly
public import LeanPool.IrregularRegular.BinomialConvolution
public import LeanPool.IrregularRegular.BinomialIntegral
public import LeanPool.IrregularRegular.BinomialLocal
public import LeanPool.IrregularRegular.BinomialMoments
public import LeanPool.IrregularRegular.BinomialVarianceLocal
public import LeanPool.IrregularRegular.BlockConvolution
public import LeanPool.IrregularRegular.BlockEvents
public import LeanPool.IrregularRegular.BoundedDifference
public import LeanPool.IrregularRegular.ConvolutionBoundary
public import LeanPool.IrregularRegular.Correction
public import LeanPool.IrregularRegular.DegreeLaw
public import LeanPool.IrregularRegular.Dependency
public import LeanPool.IrregularRegular.Discrepancy
public import LeanPool.IrregularRegular.DisjointMoves
public import LeanPool.IrregularRegular.EdgeAtom
public import LeanPool.IrregularRegular.EdgeFiber
public import LeanPool.IrregularRegular.EdgeMove
public import LeanPool.IrregularRegular.EdgeSelection
public import LeanPool.IrregularRegular.EndpointMeasure
public import LeanPool.IrregularRegular.ErrorBridge
public import LeanPool.IrregularRegular.Events
public import LeanPool.IrregularRegular.FixedLabel
public import LeanPool.IrregularRegular.Graph
public import LeanPool.IrregularRegular.Greedy
public import LeanPool.IrregularRegular.Growth
public import LeanPool.IrregularRegular.Hypergeometric
public import LeanPool.IrregularRegular.LabelMeasure
public import LeanPool.IrregularRegular.Lattice
public import LeanPool.IrregularRegular.MainTheorems
public import LeanPool.IrregularRegular.Parity
public import LeanPool.IrregularRegular.PatternMeasure
public import LeanPool.IrregularRegular.ProductVariance
public import LeanPool.IrregularRegular.RareBinomial
public import LeanPool.IrregularRegular.Rectangle
public import LeanPool.IrregularRegular.Reduction
public import LeanPool.IrregularRegular.RefinedNorm
public import LeanPool.IrregularRegular.Requests
public import LeanPool.IrregularRegular.ScaleBudget
public import LeanPool.IrregularRegular.SecondMoment
public import LeanPool.IrregularRegular.Supply
public import LeanPool.IrregularRegular.Tail
public import LeanPool.IrregularRegular.Threshold
public import LeanPool.IrregularRegular.ThresholdConvolution
public import LeanPool.IrregularRegular.ThresholdParameters
public import LeanPool.IrregularRegular.UnionBound

/-!
# Irregular subgraphs of regular graphs

Source: arxiv:2607.06465v1, url:https://arxiv.org/abs/2607.06465v1
Authors: Quanyu Tang
Status: verified
Main declarations: `IrregularRegular.exact_degree_histogram`,
  `IrregularRegular.degree_histogram_within_one`
Tags: regular graphs, degree sequences, random graphs, concentration
MSC: 05C07, 05D40, 05C35
-/
