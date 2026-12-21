/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.PairLangR83

/-!
# Lemma 8.3: chart relations (skeleton predicates and chart orders)

A purely relational language recording which elements are chart (skeleton) points of `X` and
of `Y`, and the chart orders between them.  Relations do not change term hulls, but they are
recorded in the hull types, so a homogeneous witness bundle carries the chart of each hull and
its order (needed to read `X_H = F(J_H)`, `Y_H ≅ F(Z_H)` and the order-saturation demand off
the colors).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Cardinal

namespace AEC
namespace Lab83

/-- Chart relations: unary `isChart_s` and binary `chartLt_s` for the three sorts `s : Fin 3`:
`0` the `X`-chart `J`, `1` the `Y`-chart `Z`, `2` the `L`-chart `J + W = Jp` (all skeleton points of
`E(Jp)`; its `W`-part is the sort-`2` points that are not sort-`0` points). -/
def chartLang : Language.{u, u} where
  Functions n := {_i : ULift.{u} ℕ // n = 1}
  Relations n := {_s : ULift.{u} (Fin 3) // n = 1} ⊕ {_s : ULift.{u} (Fin 3) // n = 2}

variable {K : AbstractElementaryClass.{u}} {E : OrderPresentation K}
  {J Z Jp : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Z] [Nonempty Z]
  [LinearOrder Jp] [Nonempty Jp]


end Lab83
namespace LS83

open Hull83

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)


end LS83

end AEC
