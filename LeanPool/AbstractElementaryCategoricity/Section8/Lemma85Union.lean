/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.ResultsSupport

/-!
# Underlying unions for Lemma 8.5

The working package constructs the two component unions and their common mark.
Turning this raw union into a marked pair still requires the prescribed marginal
and all-domination over the union base.
-/

@[expose] public section

namespace AEC

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

private theorem union_at (hW : HasChainUnions W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) {I : Type u} [LinearOrder I] [Nonempty I]
    (level : I → Cardinal.{u}) (eligible : ∀ i, level i ∈ W.eligible)
    (obj : ∀ i, W.Object (level i) (eligible i)) (hlevel : ∀ i, level i = μ)
    (step : ∀ i j, i ≤ j →
      SystemArrow K S (W.asSystem (eligible i) (obj i)) (W.asSystem (eligible j) (obj j)))
    (hstep : ∀ i j h, W.permitted (X := obj i) (Y := obj j) (step i j h))
    (hid : ∀ i, step i i le_rfl = SystemArrow.refl _)
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (step i j hij) (step j k hjk) = step i k (hij.trans hjk))
    (hsize : ∀ v, ∃ A : Set (Σ i, ((W.asSystem (eligible i) (obj i)).obj v).carrier),
      #A ≤ μ ∧ ∀ i (x : ((W.asSystem (eligible i) (obj i)).obj v).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (step i k hik).onVertex v x = (step p.1 k hpk).onVertex v p.2) :
    ∃ U : W.Object μ hμ,
      ∃ leg : ∀ i, SystemArrow K S (W.asSystem (eligible i) (obj i)) (W.asSystem hμ U),
        (∀ i, W.permitted (X := obj i) (Y := U) (leg i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (step i j h) (leg j) = leg i) ∧
        (∀ v (x : ((W.asSystem hμ U).obj v).carrier),
          ∃ i y, (leg i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
          (toZ : ∀ i, SystemArrow K S (W.asSystem (eligible i) (obj i)) (W.asSystem hν Z)),
          (∀ i, W.permitted (X := obj i) (Y := Z) (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (step i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ f : SystemArrow K S (W.asSystem hμ U) (W.asSystem hν Z),
            W.permitted (X := U) (Y := Z) f ∧
            ∀ i, SystemArrow.comp (leg i) f = toZ i := by
  have heq : level = fun _ => μ := funext hlevel
  subst level
  exact hW.union hμ I obj step hstep hid hcomp hsize

/-- The chain and total-size hypotheses of `Lemma85Conclusion`, without any
restriction on the cardinality of the index order. -/
structure MarkedChain85 (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (μ : Cardinal.{u}) (I : Type u) [LinearOrder I] where
  /-- The marked pair at a stage of the chain. -/
  pair : I → MarkedPair K S W P
  level : ∀ i, (pair i).μ = μ
  /-- The marked transition arrow between ordered stages of the chain. -/
  step : ∀ i j, i ≤ j → MarkedArrow K S W P (pair i) (pair j)
  id : ∀ i, (step i i le_rfl).onX = SystemArrow.refl _ ∧
    (step i i le_rfl).onY = SystemArrow.refl _
  comp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
    SystemArrow.comp (step i j hij).onX (step j k hjk).onX =
      (step i k (hij.trans hjk)).onX ∧
    SystemArrow.comp (step i j hij).onY (step j k hjk).onY =
      (step i k (hij.trans hjk)).onY
  sizeX : ∀ v, ∃ A : Set (Σ i, ((W.asSystem (pair i).hμ (pair i).X).obj v).carrier),
    #A ≤ μ ∧ ∀ i (x : ((W.asSystem (pair i).hμ (pair i).X).obj v).carrier),
      ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
        (step i k hik).onX.onVertex v x = (step p.1 k hpk).onX.onVertex v p.2
  sizeY : ∀ v, ∃ A : Set (Σ i, ((W.asSystem (pair i).hμ (pair i).Y).obj v).carrier),
    #A ≤ μ ∧ ∀ i (x : ((W.asSystem (pair i).hμ (pair i).Y).obj v).carrier),
      ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
        (step i k hik).onY.onVertex v x = (step p.1 k hpk).onY.onVertex v p.2

namespace MarkedChain85

variable {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
  (C : MarkedChain85 W P μ I)

/-- Choose a stage whose mark will index the mark on the union. -/
noncomputable def origin (_C : MarkedChain85 W P μ I) : I := Classical.choice inferInstance

include C in
theorem eligible : μ ∈ W.eligible := C.level C.origin ▸ (C.pair C.origin).hμ

/-- Common coordinates for the marks; coherence of the coordinate permutations
themselves is unnecessary, including when the mark has repeated entries. -/
noncomputable def markEquiv (i : I) : (C.pair i).bIdx ≃ (C.pair C.origin).bIdx :=
  (C.step i (max i C.origin) (le_max_left _ _)).markMap.trans
    (C.step C.origin (max i C.origin) (le_max_right _ _)).markMap.symm

/-- The component unions, retaining their mixed-level factorization clauses. -/
structure RawUnion where
  /-- The object obtained by taking the union of the base systems. -/
  X : W.Object μ C.eligible
  /-- The object obtained by taking the union of the upper systems. -/
  Y : W.Object μ C.eligible
  /-- The inclusion between the two unions induced by the stage inclusions. -/
  incl : SystemArrow K S (W.asSystem C.eligible X) (W.asSystem C.eligible Y)
  incl_arrow : W.permitted (X := X) (Y := Y) incl
  /-- The canonical map of each stage's base into the base union. -/
  legX : ∀ i, SystemArrow K S (W.asSystem (C.pair i).hμ (C.pair i).X)
    (W.asSystem C.eligible X)
  /-- The canonical map of each stage's upper object into the upper union. -/
  legY : ∀ i, SystemArrow K S (W.asSystem (C.pair i).hμ (C.pair i).Y)
    (W.asSystem C.eligible Y)
  legX_arrow : ∀ i, W.permitted (X := (C.pair i).X) (Y := X) (legX i)
  legY_arrow : ∀ i, W.permitted (X := (C.pair i).Y) (Y := Y) (legY i)
  compatX : ∀ i j (h : i ≤ j),
    SystemArrow.comp (C.step i j h).onX (legX j) = legX i
  compatY : ∀ i j (h : i ≤ j),
    SystemArrow.comp (C.step i j h).onY (legY j) = legY i
  square : ∀ i, SystemArrow.comp (C.pair i).incl (legY i) = SystemArrow.comp (legX i) incl
  coversX : ∀ v (x : ((W.asSystem C.eligible X).obj v).carrier),
    ∃ i y, (legX i).onVertex v y = x
  coversY : ∀ v (x : ((W.asSystem C.eligible Y).obj v).carrier),
    ∃ i y, (legY i).onVertex v y = x
  factorX : ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
    (toZ : ∀ i, SystemArrow K S (W.asSystem (C.pair i).hμ (C.pair i).X) (W.asSystem hν Z)),
    (∀ i, W.permitted (X := (C.pair i).X) (Y := Z) (toZ i)) →
    (∀ i j (h : i ≤ j), SystemArrow.comp (C.step i j h).onX (toZ j) = toZ i) →
    μ ≤ ν → ∃ f : SystemArrow K S (W.asSystem C.eligible X) (W.asSystem hν Z),
      W.permitted (X := X) (Y := Z) f ∧ ∀ i, SystemArrow.comp (legX i) f = toZ i
  factorY : ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
    (toZ : ∀ i, SystemArrow K S (W.asSystem (C.pair i).hμ (C.pair i).Y) (W.asSystem hν Z)),
    (∀ i, W.permitted (X := (C.pair i).Y) (Y := Z) (toZ i)) →
    (∀ i j (h : i ≤ j), SystemArrow.comp (C.step i j h).onY (toZ j) = toZ i) →
    μ ≤ ν → ∃ f : SystemArrow K S (W.asSystem C.eligible Y) (W.asSystem hν Z),
      W.permitted (X := Y) (Y := Z) f ∧ ∀ i, SystemArrow.comp (legY i) f = toZ i

theorem rawUnion_nonempty (hW : HasChainUnions W) : Nonempty C.RawUnion := by
  obtain ⟨X, lX, hlX, hcX, hcovX, hfacX⟩ := union_at hW C.eligible
    (fun i => (C.pair i).μ) (fun i => (C.pair i).hμ) (fun i => (C.pair i).X)
    C.level (fun i j h => (C.step i j h).onX)
    (fun i j h => (C.step i j h).onX_arrow)
    (fun i => (C.id i).1) (fun i j k h h' => (C.comp i j k h h').1) C.sizeX
  obtain ⟨Y, lY, hlY, hcY, hcovY, hfacY⟩ := union_at hW C.eligible
    (fun i => (C.pair i).μ) (fun i => (C.pair i).hμ) (fun i => (C.pair i).Y)
    C.level (fun i j h => (C.step i j h).onY)
    (fun i j h => (C.step i j h).onY_arrow)
    (fun i => (C.id i).2) (fun i j k h h' => (C.comp i j k h h').2) C.sizeY
  obtain ⟨f, hf, hs⟩ := hfacX C.eligible Y
    (fun i => SystemArrow.comp (C.pair i).incl (lY i))
    (fun i => W.comp _ _ (C.pair i).incl_arrow (hlY i))
    (fun i j h => by
      rw [← SystemArrow.comp_assoc, ← (C.step i j h).comm,
        SystemArrow.comp_assoc, hcY]) le_rfl
  exact ⟨⟨X, Y, f, hf, lX, lY, hlX, hlY, hcX, hcY, fun i => (hs i).symm,
    hcovX, hcovY, hfacX, hfacY⟩⟩

namespace RawUnion

variable {C} (U : C.RawUnion)

/-- Transport the origin's marked occurrences into the upper union. -/
noncomputable def mark : (C.pair C.origin).bIdx →
    Occurrence K S (W.asSystem C.eligible U.Y) :=
  (U.legY C.origin).mapOcc ∘ (C.pair C.origin).b

theorem preserves_mark (i : I) (j : (C.pair i).bIdx) :
    (U.legY i).mapOcc ((C.pair i).b j) = U.mark (C.markEquiv i j) := by
  let k := max i C.origin
  let f := C.step i k (le_max_left _ _)
  let g := C.step C.origin k (le_max_right _ _)
  have hf := f.preserves_mark j
  have hg := g.preserves_mark (g.markMap.symm (f.markMap j))
  rw [Equiv.apply_symm_apply] at hg
  change (U.legY i).mapOcc ((C.pair i).b j) =
    (U.legY C.origin).mapOcc ((C.pair C.origin).b (g.markMap.symm (f.markMap j)))
  rw [← U.compatY i k (le_max_left _ _), ← U.compatY C.origin k (le_max_right _ _)]
  exact congrArg (U.legY k).mapOcc (hf.trans hg.symm)

/-- Equip the raw union with a mark compatible with the stationary prescription. -/
noncomputable def toMarked (e : (C.pair C.origin).bIdx ≃ (P.assign C.eligible U.X).idx)
    (hr : SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
      (P.assign C.eligible U.X) e (Equiv.refl _))
    (hd : AllDominated U.incl U.incl_arrow _ U.mark) : MarkedPair K S W P where
  μ := μ
  hμ := C.eligible
  X := U.X
  Y := U.Y
  incl := U.incl
  incl_arrow := U.incl_arrow
  bIdx := (C.pair C.origin).bIdx
  b := U.mark
  realEq := e
  realizes := hr
  dominated := hd

/-- Promote a canonical leg of the union to a marked arrow. -/
noncomputable def toMarkedLeg
    (e : (C.pair C.origin).bIdx ≃ (P.assign C.eligible U.X).idx)
    (hr : SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
      (P.assign C.eligible U.X) e (Equiv.refl _))
    (hd : AllDominated U.incl U.incl_arrow _ U.mark) (i : I) :
    MarkedArrow K S W P (C.pair i) (U.toMarked e hr hd) where
  onX := U.legX i
  onY := U.legY i
  onX_arrow := U.legX_arrow i
  onY_arrow := U.legY_arrow i
  comm := U.square i
  markMap := C.markEquiv i
  preserves_mark := U.preserves_mark i

theorem toMarked_factor
    (e : (C.pair C.origin).bIdx ≃ (P.assign C.eligible U.X).idx)
    (hr : SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
      (P.assign C.eligible U.X) e (Equiv.refl _))
    (hd : AllDominated U.incl U.incl_arrow _ U.mark)
    (Z : MarkedPair K S W P) (hμZ : μ ≤ Z.μ)
    (toZ : ∀ i, MarkedArrow K S W P (C.pair i) Z)
    (hcompat : ∀ i j (h : i ≤ j),
      SystemArrow.comp (C.step i j h).onX (toZ j).onX = (toZ i).onX ∧
      SystemArrow.comp (C.step i j h).onY (toZ j).onY = (toZ i).onY) :
    ∃ f : MarkedArrow K S W P (U.toMarked e hr hd) Z, ∀ i,
      SystemArrow.comp (U.legX i) f.onX = (toZ i).onX ∧
      SystemArrow.comp (U.legY i) f.onY = (toZ i).onY := by
  obtain ⟨fX, hfX, hcX⟩ := U.factorX Z.hμ Z.X (fun i => (toZ i).onX)
    (fun i => (toZ i).onX_arrow) (fun i j h => (hcompat i j h).1) hμZ
  obtain ⟨fY, hfY, hcY⟩ := U.factorY Z.hμ Z.Y (fun i => (toZ i).onY)
    (fun i => (toZ i).onY_arrow) (fun i j h => (hcompat i j h).2) hμZ
  have hs : SystemArrow.comp U.incl fY = SystemArrow.comp fX Z.incl := by
    apply SystemArrow.ext
    intro v
    ext x
    obtain ⟨i, y, rfl⟩ := U.coversX v x
    have hi : SystemArrow.comp (U.legX i) (SystemArrow.comp U.incl fY) =
        SystemArrow.comp (U.legX i) (SystemArrow.comp fX Z.incl) := by
      rw [← SystemArrow.comp_assoc, ← U.square, SystemArrow.comp_assoc, hcY,
        (toZ i).comm, ← hcX i, SystemArrow.comp_assoc]
    exact DFunLike.congr_fun (congrArg (fun f => f.onVertex v) hi) y
  refine ⟨⟨fX, fY, hfX, hfY, hs, (toZ C.origin).markMap, ?_⟩,
    fun i => ⟨hcX i, hcY i⟩⟩
  intro j
  change (SystemArrow.comp (U.legY C.origin) fY).mapOcc ((C.pair C.origin).b j) = _
  rw [hcY]
  exact (toZ C.origin).preserves_mark j

end RawUnion

/-- The exact union conclusion for this chain. -/
def HasUnion : Prop :=
  ∃ U : MarkedPair K S W P, U.μ = μ ∧
    ∃ leg : ∀ i, MarkedArrow K S W P (C.pair i) U,
      (∀ i j (h : i ≤ j),
        SystemArrow.comp (C.step i j h).onX (leg j).onX = (leg i).onX ∧
        SystemArrow.comp (C.step i j h).onY (leg j).onY = (leg i).onY) ∧
      (∀ v (x : ((W.asSystem U.hμ U.X).obj v).carrier),
        ∃ i y, (leg i).onX.onVertex v y = x) ∧
      (∀ v (x : ((W.asSystem U.hμ U.Y).obj v).carrier),
        ∃ i y, (leg i).onY.onVertex v y = x) ∧
      ∀ Z : MarkedPair K S W P, Z.μ ∈ W.eligible → μ ≤ Z.μ →
        ∀ toZ : ∀ i, MarkedArrow K S W P (C.pair i) Z,
        (∀ i j (h : i ≤ j),
          SystemArrow.comp (C.step i j h).onX (toZ j).onX = (toZ i).onX ∧
          SystemArrow.comp (C.step i j h).onY (toZ j).onY = (toZ i).onY) →
        ∃ f : MarkedArrow K S W P U Z, ∀ i,
          SystemArrow.comp (leg i).onX f.onX = (toZ i).onX ∧
          SystemArrow.comp (leg i).onY f.onY = (toZ i).onY

theorem hasUnion_of_raw (U : C.RawUnion)
    (hr : ∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
      (P.assign C.eligible U.X) e (Equiv.refl _))
    (hd : AllDominated U.incl U.incl_arrow _ U.mark) : C.HasUnion := by
  obtain ⟨e, he⟩ := hr
  refine ⟨U.toMarked e he hd, rfl, U.toMarkedLeg e he hd,
    fun i j h => ⟨U.compatX i j h, U.compatY i j h⟩, U.coversX, U.coversY, ?_⟩
  intro Z _ hμZ toZ hcompat
  exact U.toMarked_factor e he hd Z hμZ toZ hcompat

end MarkedChain85


end AEC
