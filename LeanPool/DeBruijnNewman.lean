/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/

module

public import LeanPool.DeBruijnNewman.DeBruijn
public import LeanPool.DeBruijnNewman.Growth
public import LeanPool.DeBruijnNewman.Zeros

/-!
# Riemann's xi function and the de Bruijn–Newman heat deformation

Source: doi:10.5281/zenodo.24901189, url:https://github.com/sebastiaoabreu/debruijn-newman-lean/tree/e3fef8a14be7eaaf42c9c0068633979184366f7a
Authors: Sebastião de Abreu Cavalcante
Status: verified
Main declarations: `DBN.H_zero_eq_riemannXi`, `DBN.riemannHypothesis_iff_onlyRealZeros_H_zero`,
  `DBN.riemannHypothesis_of_onlyRealZeros_H_pos`, `DBN.deBruijn_of_isRealRootedLimit`
Tags: riemann-zeta, entire-functions, theta-functions, de-bruijn-newman
MSC: 11M26, 30D15
-/
