/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Raw

/-!
# Hole tip `infra_12_5_remaining`

The testing bound of Lemma 12.5 on rationally tiled orders.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_remaining (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Lemma125Conclusion K E D :=
  infra_12_5_raw K E D

end
end AEC
