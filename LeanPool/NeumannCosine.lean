/-
Copyright (c) 2026 Le Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Le Chen
-/

-- Adapted from NeumannCosine v0.1.0 for Lean Pool.
-- From the upstream NOTICE:
-- Provenance. This library was first developed for the Lean companion of
-- L. Chen, I. Ruau and W. Shen, "Chemotaxis models with signal-dependent
-- sensitivity and a logistic-type source, III: Bifurcation and spike-like
-- solutions", arXiv:2610.20976. Only the general mathematics is kept here.

module

public import LeanPool.NeumannCosine.Basic
public import LeanPool.NeumannCosine.Coefficients
public import LeanPool.NeumannCosine.Discrete.Eigenvalues
public import LeanPool.NeumannCosine.Discrete.Laplacian
public import LeanPool.NeumannCosine.Discrete.ModalMinimumLimit
public import LeanPool.NeumannCosine.Discrete.ModalMinimumTail
public import LeanPool.NeumannCosine.DivergenceFormProjection
public import LeanPool.NeumannCosine.KernelIntegrals
public import LeanPool.NeumannCosine.ProductIdentities
public import LeanPool.NeumannCosine.Series.Products
public import LeanPool.NeumannCosine.Series.TermwiseIntegral
public import LeanPool.NeumannCosine.Sobolev.H2Neumann
public import LeanPool.NeumannCosine.Sobolev.WeakDerivative

/-!
# Neumann cosine series and the discrete Neumann Laplacian

Source: doi:10.5281/zenodo.23488176, url:https://github.com/chenle02/neumann-cosine-lean/tree/5187281bb6acc011251d1ac0ebd051337affca1e
Authors: Le Chen
Status: verified
Main declarations: `NeumannCosine.Coefficients.hasSum_cosineCoeff`,
  `NeumannCosine.Sobolev.H2Neumann.H2.hasSum_cosineCoeff`,
  `NeumannCosine.Discrete.Laplacian.discreteCosineMode_exhaustion`,
  `NeumannCosine.Discrete.ModalMinimumLimit.discreteModalMin_tendsto`
Tags: Fourier-series, Sobolev-spaces, spectral-convergence
MSC: 42A16, 46E35, 65N25
-/
