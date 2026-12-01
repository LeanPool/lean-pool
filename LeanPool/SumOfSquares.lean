/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Finset
public import LeanPool.SumOfSquares.Nat
public import LeanPool.SumOfSquares.MvPolynomial
public import LeanPool.SumOfSquares.Polynomial
public import LeanPool.SumOfSquares.Chebyshev
public import LeanPool.SumOfSquares.SumsOfSquares
public import LeanPool.SumOfSquares.Norms
public import LeanPool.SumOfSquares.SumSq
public import LeanPool.SumOfSquares.Gram
public import LeanPool.SumOfSquares.System
public import LeanPool.SumOfSquares.Proof
public import LeanPool.SumOfSquares.Calculus
public import LeanPool.SumOfSquares.Preordering
public import LeanPool.SumOfSquares.CubeReduction
public import LeanPool.SumOfSquares.CauchyBinet
public import LeanPool.SumOfSquares.SubgaussianMGF
public import LeanPool.SumOfSquares.UniformDistribution
public import LeanPool.SumOfSquares.GaussianComparison
public import LeanPool.SumOfSquares.RealAlgebra.Ordering
public import LeanPool.SumOfSquares.RealAlgebra.RealClosed
public import LeanPool.SumOfSquares.RealAlgebra.Sturm
public import LeanPool.SumOfSquares.RealAlgebra.Embedding
public import LeanPool.SumOfSquares.RealAlgebra.Ultrapower
public import LeanPool.SumOfSquares.RealAlgebra.Cut
public import LeanPool.SumOfSquares.RealAlgebra.OneTranscendental
public import LeanPool.SumOfSquares.RealAlgebra.Transfer
public import LeanPool.SumOfSquares.RealAlgebra.QuadraticModule
public import LeanPool.SumOfSquares.RealAlgebra.Archimedean
public import LeanPool.SumOfSquares.RealAlgebra.FiniteVariety
public import LeanPool.SumOfSquares.DensityOfSums.Chains
public import LeanPool.SumOfSquares.DensityOfSums.Quantile
public import LeanPool.SumOfSquares.DensityOfSums
public import LeanPool.SumOfSquares.HyperbolicSecant
public import LeanPool.SumOfSquares.MeasurePi
public import LeanPool.SumOfSquares.LogConcave
public import LeanPool.SumOfSquares.LogConcave.Calculus
public import LeanPool.SumOfSquares.LogConcave.Basic
public import LeanPool.SumOfSquares.LogConcave.Construction
public import LeanPool.SumOfSquares.LogConcave.Consistency
public import LeanPool.SumOfSquares.LogConcave.Bochner
public import LeanPool.SumOfSquares.LogConcave.BrascampLieb
public import LeanPool.SumOfSquares.LogConcave.StronglyLogConcaveSteinPair
public import LeanPool.SumOfSquares.LogConcave.Marginal
public import LeanPool.SumOfSquares.LogConcave.Poincare
public import LeanPool.SumOfSquares.LogConcave.Tensorization
public import LeanPool.SumOfSquares.LogConcave.Envelope
public import LeanPool.SumOfSquares.LogConcave.DiscountedSteinPair
public import LeanPool.SumOfSquares.LogConcave.Smoothing
public import LeanPool.SumOfSquares.LogConcave.OneDimensional
public import LeanPool.SumOfSquares.LogConcave.Products
public import LeanPool.SumOfSquares.Moments
public import LeanPool.SumOfSquares.PseudoExpectation
public import LeanPool.SumOfSquares.Soundness
public import LeanPool.SumOfSquares.Facts
public import LeanPool.SumOfSquares.Covariance
public import LeanPool.SumOfSquares.Mixture
public import LeanPool.SumOfSquares.Expectation
public import LeanPool.SumOfSquares.PseudoBounds
public import LeanPool.SumOfSquares.Conditioning.Basic
public import LeanPool.SumOfSquares.Conditioning.GramLift
public import LeanPool.SumOfSquares.Conditioning.Tensor
public import LeanPool.SumOfSquares.Conditioning.Matching
public import LeanPool.SumOfSquares.Conditioning.Sylvester
public import LeanPool.SumOfSquares.Conditioning.Spectral
public import LeanPool.SumOfSquares.Conditioning
public import LeanPool.SumOfSquares.GaussianRounding
public import LeanPool.SumOfSquares.GoemansWilliamson
public import LeanPool.SumOfSquares.Krivine
public import LeanPool.SumOfSquares.Toolkit.Basic
public import LeanPool.SumOfSquares.Toolkit.Inequalities.PowerMean
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Jensen
public import LeanPool.SumOfSquares.Toolkit.Inequalities.CauchySchwarz
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Holder
public import LeanPool.SumOfSquares.Toolkit.Inequalities.AMGM
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Powers
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Cancellation
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Ball
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Newton
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Muirhead
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Lyapunov.Moves
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Lyapunov.Balancing
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Lyapunov
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Maclaurin
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Minkowski
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Determinant
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.SLemma
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.OneVariable
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Univariate
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.BinaryForm
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Binary
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Minimum
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Substitution
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.NormalForm
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Square
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.TwoZeros
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Definite
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.NonnegativeCoefficients
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Polya
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.NewtonPolytope
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Hilbert
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Cone
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Extension
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Gaussian
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Sphere
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Interior
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Positivstellensatz
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.RealNullstellensatz
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Putinar
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Schmudgen
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Parrilo
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Artin
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Boolean
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Cube
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Rounding
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Boolean
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Completeness
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Stirling
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Influence
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Hypercube.ReverseHypercontractivity.Factorization
public import LeanPool.SumOfSquares.Toolkit.Hypercube.ReverseHypercontractivity.Forms
public import LeanPool.SumOfSquares.Toolkit.Hypercube.ReverseHypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Quartic
public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Blocks
public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Cancel
public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Tail
public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN
public import LeanPool.SumOfSquares.Toolkit.Hypercube.SmallSetExpansion
public import LeanPool.SumOfSquares.Toolkit.Hypercube.KKL
public import LeanPool.SumOfSquares.Toolkit.Hypercube.LevelInequality
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Restriction
public import LeanPool.SumOfSquares.Toolkit.Hypercube.KindlerSafra.Weights
public import LeanPool.SumOfSquares.Toolkit.Hypercube.KindlerSafra
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Kernel
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.KernelBounds
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Bernstein
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Means
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Grid
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Taylor
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.OneBit
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Correlation
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Tensorization
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Smoothing
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.FourthMoment
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Parameters
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Elementary
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Assembly
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.OddPart
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest
public import LeanPool.SumOfSquares.Toolkit.Product.Space
public import LeanPool.SumOfSquares.Toolkit.Product.Young
public import LeanPool.SumOfSquares.Toolkit.Product.SignMoments
public import LeanPool.SumOfSquares.Toolkit.Product.Encoding
public import LeanPool.SumOfSquares.Toolkit.Product.Replacement
public import LeanPool.SumOfSquares.Toolkit.Product.Tensorization
public import LeanPool.SumOfSquares.Toolkit.Product.Leaf
public import LeanPool.SumOfSquares.Toolkit.Product.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Product.Noise
public import LeanPool.SumOfSquares.Toolkit.Product.Influence
public import LeanPool.SumOfSquares.Toolkit.Product.Contraction
public import LeanPool.SumOfSquares.Toolkit.Product.Globalness
public import LeanPool.SumOfSquares.Toolkit.Product.GlobalIdentity
public import LeanPool.SumOfSquares.Toolkit.Product.Global
public import LeanPool.SumOfSquares.Toolkit.Graphs.Independent
public import LeanPool.SumOfSquares.Toolkit.Graphs.SmallSetExpansion
public import LeanPool.SumOfSquares.Toolkit.Graphs.Theta
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Beta
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Exponential
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hermite
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Integral
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Borell
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Quadrant
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Borell.Derivatives
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Poincare
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Certificate.Contraction
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Certificate.Endpoints
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Certificate
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Gaussian.ReverseHypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Distributions.Basic
public import LeanPool.SumOfSquares.Toolkit.Distributions.Positive
public import LeanPool.SumOfSquares.Toolkit.Distributions.Integral
public import LeanPool.SumOfSquares.Toolkit.Distributions.Khintchine
public import LeanPool.SumOfSquares.Toolkit.Distributions.Poincare
public import LeanPool.SumOfSquares.Toolkit.Distributions.PolynomialMoments.Basic
public import LeanPool.SumOfSquares.Toolkit.Distributions.PolynomialMoments.Size
public import LeanPool.SumOfSquares.Toolkit.Distributions.PolynomialMoments.LpPoincare
public import LeanPool.SumOfSquares.Toolkit.Distributions.PolynomialMoments
public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentComparison
public import LeanPool.SumOfSquares.Toolkit.Distributions.Rosenthal
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Defs
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Basic
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Counting
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Local
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Size
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Tensor
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami
public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentInvariance.Basic
public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentInvariance.Step
public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentInvariance.Hybrid
public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentInvariance
public import LeanPool.SumOfSquares.Toolkit.Distributions.CubeGaussian
public import LeanPool.SumOfSquares.Toolkit.Distributions.Subgaussian.Tensor
public import LeanPool.SumOfSquares.Toolkit.Distributions.Subgaussian.Truncation
public import LeanPool.SumOfSquares.Toolkit.Distributions.Subgaussian.Convex
public import LeanPool.SumOfSquares.Toolkit.Distributions.Subgaussian
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Envelope
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Basic
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Expectation
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Path
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Derivative
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.CauchySchwarz
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Weight
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interface
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Derivatives
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Endpoint
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.ProductStein
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Galerkin
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.SubgaussianStein
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Products
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.StronglyLogConcave
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.LogConcave
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Soundness
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace.Basic
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace.Orthogonality
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace.Transfer
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.PoincareStein

/-!
# Degree- and size-bounded sum-of-squares proofs

Source: url:https://github.com/raresbuhai/sos-lean/blob/13b34721bc0969efa46f814a7f72c2f7605da988/docs/reference.pdf
Authors: Rares Buhai
Status: verified
Main declarations: `SoS.Derives.neg_le_apply`, `SoS.exists_ne_zero_isSumSq_mul_self_mul`,
  `SoS.Derives.putinar`
Tags: sum of squares, polynomial optimization, real algebra, pseudo-expectations
MSC: 14P10, 90C22, 12D15
-/

/-!
# The sum-of-squares method

Sum-of-squares proofs with their degrees and sizes, pseudo-expectations and pseudo-distributions,
exact and approximate soundness, and a toolkit of sum-of-squares proofs of classical inequalities.
The [upstream design guide](https://github.com/raresbuhai/sos-lean/blob/13b34721bc0969efa46f814a7f72c2f7605da988/SumOfSquares/README.md)
describes the proof calculus and maps the source files.
The [upstream solver](https://github.com/raresbuhai/sos-lean/tree/13b34721bc0969efa46f814a7f72c2f7605da988/solver)
is a separate package outside the Lean Pool import.
-/
