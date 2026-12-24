/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11ProductZero
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11ProductPos

/-!
Realize a finite product successively by free lifts along a chain of extensions. The empty
tuple is the empty product. A nonempty tuple is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_product (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T) :
    FiniteFreshProduct K S W Gd T hT := by
  intro μ hμ X Y sf hsf geo k labs hlabs b hpt hface hfr
  by_cases hk : k = 0
  · exact infra_11_11_product_zero K S W Gd T hT μ hμ X Y sf hsf geo k hk labs hlabs b
      hpt hface hfr
  · exact infra_11_11_product_pos K S W hpack Gd hD hls0 T hT hfree hlift μ hμ X Y sf hsf geo k hk
      labs hlabs b hpt hface hfr

end
end AEC
