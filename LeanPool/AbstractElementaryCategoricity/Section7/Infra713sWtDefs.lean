/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the pre-chain: a tied witnessing chain without its freeness field
- excerpt: aec.tex 3062 "For the first assertion, maintain a common ambient containing the original
  list and the already constructed witnessing chain. ... At limits take the coherent unions."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart
  of `TiedListPreChain` (Lemma712Existence.lean). Definitions only.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace General

/-- A tied list witnessing chain without its freeness field (Definition 7.10 minus
`tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr`). -/
structure TiedListPreChain {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} (L : TupleList W hμ A) [LinearOrder L.δ] where
  /-- The scheme object assigned to a list stage or to the added terminal index. -/
  stage : WithTop L.δ → W.Object μ hμ
  /-- The compatible arrow from the base to each stage of the preliminary chain. -/
  into : ∀ j, SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ (stage j))
  into_arrow : ∀ j, W.permitted (X := A) (Y := stage j) (into j)
  /-- The transition arrow between ordered stages of the preliminary chain. -/
  step : ∀ {i j : WithTop L.δ}, i ≤ j →
    SystemArrow K S (W.asSystem hμ (stage i)) (W.asSystem hμ (stage j))
  step_arrow : ∀ {i j : WithTop L.δ} (h : i ≤ j), W.permitted (X := stage i) (Y := stage j) (step h)
  step_comp : ∀ {i j k : WithTop L.δ} (hij : i ≤ j) (hjk : j ≤ k) (v : S.Vertex),
    ((step hjk).onVertex v).comp ((step hij).onVertex v) = (step (hij.trans hjk)).onVertex v
  into_step : ∀ {i j : WithTop L.δ} (h : i ≤ j) (v : S.Vertex),
    ((step h).onVertex v).comp ((into i).onVertex v) = (into j).onVertex v
  first : ∀ i, (∀ k, i ≤ k) → ∀ v, Function.Bijective ((into i).onVertex v)
  continuous : ∀ j, (∀ i, ¬ i ⋖ j) → (∃ i, i < j) →
    ∀ v (x : ((W.asSystem hμ (stage j)).obj v).carrier),
      ∃ i, ∃ h : i < j, ∃ y, (step h.le).onVertex v y = x
  /-- The common object comparing the preliminary chain with the original list host. -/
  top : W.Object μ hμ
  /-- The arrow from the last preliminary stage to the common object. -/
  toTop : SystemArrow K S (W.asSystem hμ (stage ⊤)) (W.asSystem hμ top)
  toTop_arrow : W.permitted (X := stage ⊤) (Y := top) toTop
  /-- The arrow from the list host to the common object. -/
  listToTop : SystemArrow K S (W.asSystem hμ L.host) (W.asSystem hμ top)
  listToTop_arrow : W.permitted (X := L.host) (Y := top) listToTop
  comm_A : ∀ v, (toTop.onVertex v).comp ((into ⊤).onVertex v) =
    (listToTop.onVertex v).comp (L.incl.onVertex v)
  /-- The occurrences at the later stage representing the selected earlier row. -/
  mark : ∀ (i : L.δ) (j : WithTop L.δ), (i : WithTop L.δ) < j →
    L.indexAt i → Occurrence K S (W.asSystem hμ (stage j))
  mark_step : ∀ (i : L.δ) {j k : WithTop L.δ} (hj : (i : WithTop L.δ) < j) (hjk : j ≤ k)
    (a : L.indexAt i), (step hjk).mapOcc (mark i j hj a) = mark i k (lt_of_lt_of_le hj hjk) a
  mark_spec : ∀ (i : L.δ) (a : L.indexAt i),
    toTop.mapOcc (mark i ⊤ (WithTop.coe_lt_top i) a) = listToTop.mapOcc (L.val i a)

namespace TiedListPreChain

variable {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]

/-- All-dominated increments (Definition 7.10). -/
def AllDominatedIncrement (C : TiedListPreChain L) : Prop :=
  ∀ (i : L.δ) (j : WithTop L.δ) (h : (i : WithTop L.δ) ⋖ j),
    AllDominated (C.step h.le) (C.step_arrow h.le) (L.indexAt i) (C.mark i j h.lt)

/-- The freeness field of Definition 7.10 at `i`: `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}` (tied). -/
def FreeAt (C : TiedListPreChain L) (i : L.δ) : Prop :=
  IsTiedFree (C.into (i : WithTop L.δ))
    ((asTuple (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
        (C.mark i ⊤ (WithTop.coe_lt_top i))).restrict (C.into (i : WithTop L.δ)) (C.into_arrow _))
    (asTuple (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
      (C.mark i ⊤ (WithTop.coe_lt_top i)))
    (Equiv.refl _)

/-- A pre-chain whose marks are free is a tied witnessing chain. -/
def toChain (C : TiedListPreChain L) (hfree : ∀ i, C.FreeAt i) : TiedListWitnessingChain L where
  stage := C.stage
  into := C.into
  into_arrow := C.into_arrow
  step := C.step
  step_arrow := C.step_arrow
  step_comp := C.step_comp
  into_step := C.into_step
  first := C.first
  continuous := C.continuous
  top := C.top
  toTop := C.toTop
  toTop_arrow := C.toTop_arrow
  listToTop := C.listToTop
  listToTop_arrow := C.listToTop_arrow
  comm_A := C.comm_A
  mark := C.mark
  mark_step := C.mark_step
  mark_spec := C.mark_spec
  free := hfree

end TiedListPreChain
end General

end
end AEC
