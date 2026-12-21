/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWtDefs

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the Lemma 7.11 vocabulary on a pre-chain: selections of marks, products below a stage,
  freeness at a stage, the induction claim
- excerpt: aec.tex 3058 "Lemma 7.11. Suppose (M_i)_{i ≤ δ} is an all-dominated-increment chain over
  A for finite tuples (b_i)_{i < δ}. If a finite tuple x in an actual coupling has product over A
  with every finite selection of the accumulated b_i, then tp(x/M_δ) is free from A."
- note: piece of `infra_713s_wt_free`; general-scheme, pre-chain counterpart of
  `prodBelow`/`freeAt`/`Claim` (Lemma711Induction.lean) and `markTuple` (Lemma712Existence.lean).
  Definitions only. interpretation (Dec 8): the claim is stated on the pre-chain at stage `k`, the
  freeness of the marks below `k` being a hypothesis of the steps, in place of the single-model
  truncation `TupleList.below`/`truncate` (the induction at stage `k` only uses the stages `≤ k`).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace General
namespace TiedListPreChain

variable {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]

/-- The finite selection `(b_{ix s})_s` of marks, as a tuple over `A` hosted with a coupled
tuple `x` over `M_δ`. -/
def selectionOver (C : TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (n : ℕ)
    (ix : Fin n → L.δ) : TupleOver K S W hμ A where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp (C.into ⊤) x.incl
  incl_arrow := W.comp (C.into ⊤) x.incl (C.into_arrow ⊤) x.incl_arrow
  idx := Σ s : Fin n, L.indexAt (ix s)
  val := fun p => x.incl.mapOcc (C.mark (ix p.1) ⊤ (WithTop.coe_lt_top _) p.2)

/-- Joint of a coupled tuple `x` with a finite selection of marks, over `A`. -/
def jointWith (C : TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (n : ℕ)
    (ix : Fin n → L.δ) : TupleOver K S W hμ A where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp (C.into ⊤) x.incl
  incl_arrow := W.comp (C.into ⊤) x.incl (C.into_arrow ⊤) x.incl_arrow
  idx := x.idx ⊕ (Σ s : Fin n, L.indexAt (ix s))
  val := fun
    | Sum.inl k => x.val k
    | Sum.inr p => x.incl.mapOcc (C.mark (ix p.1) ⊤ (WithTop.coe_lt_top _) p.2)

/-- `x` has the tied product over `A` with every finite injective selection of marks below `k`. -/
def prodBelow (C : TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (k : WithTop L.δ) :
    Prop :=
  ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
    (∀ s, ((ix s : L.δ) : WithTop L.δ) < k) →
    IsProductTied (x.restrict (C.into ⊤) (C.into_arrow ⊤)) (C.selectionOver x n ix)
      (C.jointWith x n ix) (Equiv.refl _)

/-- `tp(x/M_k)` is free from `A` (tied). -/
def freeAt (C : TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (k : WithTop L.δ) :
    Prop :=
  IsTiedFree (C.into k)
    ((x.restrict (C.step (le_top : k ≤ ⊤)) (C.step_arrow _)).restrict (C.into k) (C.into_arrow k))
    (x.restrict (C.step (le_top : k ≤ ⊤)) (C.step_arrow _)) (Equiv.refl _)

/-- The induction claim of Lemma 7.11 at stage `k`. -/
def Claim (C : TiedListPreChain L) (k : WithTop L.δ) : Prop :=
  ∀ x : TupleOver K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x k → C.freeAt x k

theorem prodBelow_mono (C : TiedListPreChain L) {x : TupleOver K S W hμ (C.stage ⊤)}
    {i j : WithTop L.δ} (hij : i ≤ j) (h : C.prodBelow x j) : C.prodBelow x i :=
  fun n ix hinj hlt => h n ix hinj (fun s => (hlt s).trans_le hij)

/-- The mark `bᵢ`, read at the top stage. -/
def markTuple (C : TiedListPreChain L) (i : L.δ) : TupleOver K S W hμ (C.stage ⊤) :=
  asTuple (SystemArrow.refl _) (W.structural_iso _ _ _ (W.isStructIso_refl _))
    (C.mark i ⊤ (WithTop.coe_lt_top i))

end TiedListPreChain
end General

/-- Transport of tied freeness along equal tuples and equal arrows (any scheme). -/
theorem infra_713s_tiedFree_transport {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    {f f' : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {q q' : TupleOver K S W hμ Y} (hq : q = q') (hff : f = f')
    (hf : W.permitted (X := X) (Y := Y) f) (hf' : W.permitted (X := X) (Y := Y) f') :
    General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) →
      General.IsTiedFree f' (q'.restrict f' hf') q' (Equiv.refl _) := by
  subst hq; subst hff; exact id

/-- Restricting twice is restricting along the composite (any scheme). -/
theorem infra_713s_restrict_restrict {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {X Y Z : W.Object μ hμ} (q : TupleOver K S W hμ Z)
    (f : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Z))
    (hf : W.permitted (X := Y) (Y := Z) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hg : W.permitted (X := X) (Y := Y) g)
    (k : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hk : W.permitted (X := X) (Y := Z) k) (h : SystemArrow.comp g f = k) :
    (q.restrict f hf).restrict g hg = q.restrict k hk := by
  subst h; rfl

end
end AEC
