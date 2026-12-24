/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.MarkLang83
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83StripSat
public import LeanPool.AbstractElementaryCategoricity.Section8.LSNested83
public import LeanPool.AbstractElementaryCategoricity.Section8.LSRet83
public import Mathlib.Tactic.Linter.Style
public import LeanPool.AbstractElementaryCategoricity.Section8.HullBundle83
public import LeanPool.AbstractElementaryCategoricity.Section8.PairLang83
public import LeanPool.AbstractElementaryCategoricity.Section8.PairLangR83

/-!
# Lemma 8.3 for the Prop 5.6 scheme: mark values in the samples

The mark of a marked pair, indexed by `Fin Pr.n` through `realEq` and `Pr.arity`, and carried
into `L` by `F : Y → L`, lies in `Y = range F`; so `Y` is closed under the mark constants.
-/

@[expose] public section

universe u

open FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The mark of `M`, indexed by `Fin Pr.n`, as elements of `Y`. -/
def markY {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
    (M : MarkedPair K oneVertexShape P.scheme Pr) (k : Fin Pr.n) :
    ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier :=
  (M.b (M.realEq.symm ((Pr.arity M.hμ M.X).symm k))).2


end AEC
