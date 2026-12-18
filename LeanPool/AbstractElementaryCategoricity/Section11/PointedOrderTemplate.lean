/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.OrderPresentation
public import LeanPool.AbstractElementaryCategoricity.Section10.FixedDiagram
public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalData

/-!
# The pointed order template (Proposition 11.6)

aec.tex 4388: "The order template E gives a presentation in G_L as follows. Choose a fixed initial
order carrying the whole enumeration of M_0."; 4406 "set X_s = E(I_s), using the literal
embeddings supplied by Theorem 2.6 ... The initial order was chosen to contain the supports of the
fixed enumeration of M_0. Its unchanged term pattern carries the same pointed model in every
vertex"; 4428 "the fixed pointed template".

`PointedOrderTemplate D`: an order presentation `E` (Theorem 2.6, `OrderPresentation`) with a fixed
nonempty initial order `J₀` and a pointed strong copy of `M₀` (with its diagram `Δ`) in `E(J₀)`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- **The fixed pointed order template** (aec.tex 4388, 4406, 4428): the order template `E` of
Theorem 2.6 and a fixed initial order `J₀` whose presented model `E(J₀)` carries the whole
enumeration of `M₀` as a pointed strong copy. -/
structure PointedOrderTemplate {K : AbstractElementaryClass.{u}} (D : MinimalData K) where
  /-- The order presentation for the models of the pointed geometric system. -/
  E : OrderPresentation K
  /-- The common initial order carrying the pointed base. -/
  J₀ : Type u
  order : LinearOrder J₀
  nonempty : Nonempty J₀
  /-- The embedding of the minimal base into the presentation over the initial order. -/
  copy : Language.Embedding K.τ D.M0.carrier (@OrderPresentation.obj K E J₀ order nonempty).carrier
  copy_strong : K.Strong copy
  copy_delta : D.Delta _ copy
  /-- The initial order carries the whole enumeration of M₀ with the fixed diagram ∆ (aec.tex
  4388 "Choose a fixed initial order carrying the whole enumeration of M₀"; 4015 "The initial
  supporting positions of this placement will be held fixed in later order presentations").
  INTERPRETATION (Dec 15): the template is a placement whose large presentation has ∆. -/
  copy_diagram : ∀ _hK : CategoricalUnbounded K,
    D.HasDiagram (MinimalData.Placement.host ⟨E, J₀, order, nonempty, copy, copy_strong⟩)
      (MinimalData.Placement.place ⟨E, J₀, order, nonempty, copy, copy_strong⟩)

attribute [instance] PointedOrderTemplate.order PointedOrderTemplate.nonempty

/-- The placement of the enumeration of `M₀` underlying a pointed template. -/
def PointedOrderTemplate.toPlacement {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (T : PointedOrderTemplate D) : D.Placement :=
  ⟨T.E, T.J₀, T.order, T.nonempty, T.copy, T.copy_strong⟩

end
end AEC
