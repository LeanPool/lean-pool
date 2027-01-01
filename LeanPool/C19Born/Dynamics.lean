/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.Core.InfiniteDynamics

/-! # The free C19 Cauchy problem -/

public section

namespace C19Born

export LeanEinstein.Stage1.InfiniteDynamics (Field Step adj area_pair lap areaLap gradP gradC
  gradient advance next next_step unique_step run free unique_run)

end C19Born
