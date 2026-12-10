/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/

module

public import LeanPool.DeBruijnNewman.MainTheorem

/-!
# The de Bruijn–Newman constant and the Riemann hypothesis

Source: doi:10.5281/zenodo.24961598, url:https://github.com/sebastiaoabreu/debruijn-newman-lean/tree/e97ba3a55a0a388096bd89af946261007d76d5da
Authors: Sebastião de Abreu Cavalcante
Status: verified
Main declarations: `DBN.H_zero_eq_riemannXi`, `DBN.riemannHypothesis_iff_onlyRealZeros_H_zero`,
  `DBN.isClosed_onlyRealZeros_H`, `DBN.deBruijn_of_isRealRootedLimit`, `DBN.riemannHypothesis_iff`,
  `DBN.newman_conjecture_infinite`, `DBN.onlyRealZeros_H_iff`, `DBN.deBruijnNewmanConstant_eq_zero`
Tags: riemann-zeta, entire-functions, theta-functions, de-bruijn-newman
MSC: 11M26, 30D15
-/
