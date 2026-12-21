/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.CommutativeAlgebraToolkit.CartierDescent
public import LeanPool.CommutativeAlgebraToolkit.DerivationLeibnizProd
public import LeanPool.CommutativeAlgebraToolkit.DerivationLieMulLeft
public import LeanPool.CommutativeAlgebraToolkit.FinitePresentationPiRightHomBijective
public import LeanPool.CommutativeAlgebraToolkit.FlatAssociatedPrimes
public import LeanPool.CommutativeAlgebraToolkit.FlatProdPi
public import LeanPool.CommutativeAlgebraToolkit.FormallySmoothMapBaseChange
public import LeanPool.CommutativeAlgebraToolkit.FractionRingQuotient
public import LeanPool.CommutativeAlgebraToolkit.FrobeniusRangePow
public import LeanPool.CommutativeAlgebraToolkit.HasseDerivXPowMul
public import LeanPool.CommutativeAlgebraToolkit.InjectiveIffDivisible
public import LeanPool.CommutativeAlgebraToolkit.IsAdicCompleteOfIsNilpotent
public import LeanPool.CommutativeAlgebraToolkit.IsNoetherianRingIffFinitePresentation
public import LeanPool.CommutativeAlgebraToolkit.IsPerfectNormalClosure
public import LeanPool.CommutativeAlgebraToolkit.IsSimpleModuleTrace
public import LeanPool.CommutativeAlgebraToolkit.JacobsonFormula
public import LeanPool.CommutativeAlgebraToolkit.LocalSplitExact
public import LeanPool.CommutativeAlgebraToolkit.MonoidGroupCompletion
public import LeanPool.CommutativeAlgebraToolkit.NoetherianIsOpenOfStableUnderGeneralization
public import LeanPool.CommutativeAlgebraToolkit.PCurvature
public import LeanPool.CommutativeAlgebraToolkit.PolynomialIntegerValued
public import LeanPool.CommutativeAlgebraToolkit.PolynomialIsCoprimeX
public import LeanPool.CommutativeAlgebraToolkit.PrimaryComponentInjective
public import LeanPool.CommutativeAlgebraToolkit.ProjectiveSameRange
public import LeanPool.CommutativeAlgebraToolkit.RatSmulMemIndivisible
public import LeanPool.CommutativeAlgebraToolkit.ResultantProdXSubC
public import LeanPool.CommutativeAlgebraToolkit.SemilocalStableRange
public import LeanPool.CommutativeAlgebraToolkit.SubalgebraIsUnitOfIsIntegral
public import LeanPool.CommutativeAlgebraToolkit.TensorProductMemRangeRTensorBasis
public import LeanPool.CommutativeAlgebraToolkit.UnimodularPresentation
public import LeanPool.CommutativeAlgebraToolkit.VandermondeIrreducible

/-!
# Commutative algebra toolkit

Source: url:https://stacks.math.columbia.edu
Authors: Michel Hua
Status: verified
Main declarations: `Polynomial.intValuedBasis`, `Polynomial.exists_eq_sum_intCast_smul_choose`,
  `isNoetherianRing_iff_forall_finitePresentation`, `Module.injective_iff_smul_surjective`,
  `IsSimpleModule.nonempty_linearEquiv_of_trace_eq`,
  `Polynomial.forall_hasseDeriv_eq_zero_iff_exists_expand`,
  `Module.FinitePresentation.piRightHom_bijective`, `Submodule.IsAssociatedPrime.comap_eq_of_flat`,
  `MvPolynomial.irreducible_esymmAlgEquiv_symm_vandermonde_sq`,
  `MvPolynomial.irreducible_esymmAlgEquiv_symm_vandermonde`, `Unimodular.ker_sum_int`,
  `Unimodular.ker_sum_zmod`, `Unimodular.ker_sum_field`,
  `LinearMap.exists_comp_fst_comp_prodShearSwap_eq_of_range_eq`,
  `JacobsonFormula.add_pow_eq_add_sum_lieTerm`, `Derivation.powChar_add`,
  `IsLocalRing.exact_lTensor_of_exact_lTensor_residueField`,
  `IsLocalRing.exists_isCompl_of_exact_lTensor_residueField`, `HochschildFormula.mul_pow_char`,
  `Derivation.powChar_smul`, `Connection.pCurvature_apply_smul`, `Connection.pCurvature_smul`,
  `Connection.pCurvature_add`, `Connection.span_horizontal_eq_top_iff`,
  `Connection.pCurvature_eq_zero_iff_span_horizontal_eq_top`
Tags: commutative-algebra, integer-valued-polynomials, injective-modules, hasse-derivatives
MSC: 13C11, 13E05, 13F20, 13N15, 11C08, 13A50, 20F05, 13C10, 17B50, 12H05, 14F10, 13H99
-/
