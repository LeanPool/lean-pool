/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Statements
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.Convergence
import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.GapFormula
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelIdentity.Identity

/-!
# The finite-`N` Fredholm formula for reflected Brownian motions

Nica–Quastel–Remenik (arXiv:2002.02922) Theorems 5.1 and 2.1, with no hypothesis: the TASEP limit
of gap probabilities (`tasepGapTendstoRbm`), the uniform Fredholm limit
(`rbmGapBiorthogonal_of_tasepGapTendstoRbm`) and the kernel identity
(`rbmGapHitting_of_rbmGapBiorthogonal`).
-/

public section

universe u

namespace KPZIdentification.RBM

open TasepLimit

/-- **M2b.** The biorthogonal form (NQR Theorem 5.1). -/
theorem rbmGapBiorthogonal_holds : RbmGapBiorthogonal.{u} :=
  UniformBound.rbmGapBiorthogonal_of_tasepGapTendstoRbm TasepToRbm.tasepGapTendstoRbm

/-- **M2.** The hitting-kernel form (NQR Theorem 2.1). -/
theorem rbmGapHitting_holds : RbmGapHitting.{u} :=
  KernelIdentity.rbmGapHitting_of_rbmGapBiorthogonal rbmGapBiorthogonal_holds

end KPZIdentification.RBM

end
