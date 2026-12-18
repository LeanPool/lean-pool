/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7OrbitBound
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Aligned
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7ProfileRecur
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Coherence
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Union

/-!
- result: Proposition 11.7, system profiles and their recurrence (Stage B6, first half)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:410-422
- excerpt: "Number these orbits and record the arrows between them, together with the partial
  map from support records to orbit names. This is again a bounded palette. If reversal fails
  unboundedly often, choose repeated profiles at eligible levels a < µ exactly as in
  Theorem 3.11, with a^θ ≤ µ and the required large cofinalities for the orders."

**Reading of the text.**
- *Orbit* (`SameSystemOrbitType`): at a categorical level the system is unique up to
  isomorphism, so an orbit of `θ`-tuples is an isomorphism class of (system, tuple). Inside one
  system this is `SamePointedSystemOrbit`.
- *Number these orbits* (`SystemNaming`, `SystemNaming.NumbersAt`): any function to a fixed name
  set which is injective on the orbits of a level. `recordNaming` is one such numbering, with
  name set `Set (TiledRecordCode T σ ι)`, at every sufficiently large categorical level
  (`recordNaming_numbersAt`); it is built from the record palette of `infra_11_7_orbit_bound`
  (`TiledRecordCode.exists_realizing`, `TiledRecordCode.same_orbit`), so the name set depends
  only on the arity, the finite shape and the template.
- *The arrows between them* (`NamedSystemArrow`): `p → r` when an arrow of `G_L` between objects
  of the level sends a tuple named `p` to a tuple named `r`.
- *The partial map from support records to orbit names* (`systemAssign`): for the presentations
  whose tiles and buffers are copies of `H(δ)` (`HPresentation`), a realized record goes to the
  name of its realizations. `systemAssign_of_realizes` proves that this does not depend on the
  presentation or on the realization, using only Proposition 11.6(2), Theorem 3.5 (through
  `TiledRecordCode.same_orbit`) and composition of arrows (Lemma 11.5).
- *Bounded palette* (`SystemProfile`, `infra_11_7_names_bound`): a fixed `Type u`, not
  mentioning the level; by `infra_11_7_orbit_bound` any numbering uses at most `B` names at a
  level, with `B` depending only on the arity, the finite shape and the template.
- *Repeated profiles* (`infra_11_7_profile_recurrence`, `infra_11_7_common_profile`): the
  pigeonhole of Theorem 3.11. It produces the profile ordinals `Deltas` and the large ordinal
  `β` in exactly the form consumed by `infra_11_7_aligned`.

**Hypotheses.** The recurrence uses only that the class `S` of levels is unbounded. No closure
property of `S`, and no recurrence or reversal hypothesis, is assumed; categoricity enters only
through `SystemNaming.NumbersAt`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))} {ι Name : Type u}

/-! ### Arrows of `G_L`: identity, composition, images of tuples -/

section Maps

variable {X Y Z : GeometricSystem K n L}
  {PX : X.IsPointed D} {PY : Y.IsPointed D} {PZ : Z.IsPointed D}

theorem PointedSystemMap.ext_onVertex {f g : PointedSystemMap PX PY}
    (h : ∀ t, f.onVertex t = g.onVertex t) : f = g := by
  rcases f with ⟨f1, _, _, _, _⟩
  rcases g with ⟨g1, _, _, _, _⟩
  have h' : f1 = g1 := funext h
  subst h'
  rfl

/-- The identity arrow. -/
def PointedSystemMap.refl (PX : X.IsPointed D) : PointedSystemMap PX PX where
  onVertex t := Language.Embedding.refl K.τ (X.vertex t).carrier
  onVertex_strong t := K.strong_refl _ (X.inK t)
  comm _ := by ext; rfl
  pointed _ := by ext; rfl
  extends_witness := ⟨X.piece, X.piece, PX.piece_witnessing, PX.piece_witnessing,
    fun _ _ => by rintro _ ⟨x, hx, rfl⟩; exact hx⟩

/-- Composition of arrows (Lemma 11.5, "Arrows compose"). -/
noncomputable def PointedSystemMap.compAt {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ) :
    PointedSystemMap PX PZ :=
  Classical.choose (hc X Y Z PX PY PZ hX f g)

theorem PointedSystemMap.compAt_onVertex {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ)
    (t : Finset (Fin n)) :
    (PointedSystemMap.compAt hc hX f g).onVertex t = (g.onVertex t).comp (f.onVertex t) :=
  Classical.choose_spec (hc X Y Z PX PY PZ hX f g) t

theorem PointedSystemMap.compAt_apply {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ)
    (t : Finset (Fin n)) (x : (X.vertex t).carrier) :
    (PointedSystemMap.compAt hc hX f g).onVertex t x = g.onVertex t (f.onVertex t x) := by
  rw [PointedSystemMap.compAt_onVertex]
  rfl

theorem PointedSystemMap.compAt_bijective {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) {f : PointedSystemMap PX PY} {g : PointedSystemMap PY PZ}
    (hf : ∀ t, Function.Bijective (f.onVertex t)) (hg : ∀ t, Function.Bijective (g.onVertex t))
    (t : Finset (Fin n)) :
    Function.Bijective ((PointedSystemMap.compAt hc hX f g).onVertex t) := by
  have h : ⇑((PointedSystemMap.compAt hc hX f g).onVertex t) =
      ⇑(g.onVertex t) ∘ ⇑(f.onVertex t) :=
    funext fun x => PointedSystemMap.compAt_apply hc hX f g t x
  rw [h]
  exact (hg t).comp (hf t)

/-- The image of a labeled tuple under an arrow. -/
def PointedSystemMap.mapTuple (f : PointedSystemMap PX PY)
    (xs : ι → Σ t, (X.vertex t).carrier) : ι → Σ t, (Y.vertex t).carrier :=
  fun j => ⟨(xs j).1, f.onVertex (xs j).1 (xs j).2⟩


theorem PointedSystemMap.mapTuple_of_apply {f : PointedSystemMap PX PY}
    {g : PointedSystemMap PY PZ} {h : PointedSystemMap PX PZ}
    (hh : ∀ t x, h.onVertex t x = g.onVertex t (f.onVertex t x))
    (xs : ι → Σ t, (X.vertex t).carrier) :
    h.mapTuple xs = g.mapTuple (f.mapTuple xs) :=
  funext fun j => congrArg (Sigma.mk (xs j).1) (hh (xs j).1 (xs j).2)

theorem PointedSystemMap.mapTuple_compAt {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ)
    (xs : ι → Σ t, (X.vertex t).carrier) :
    (PointedSystemMap.compAt hc hX f g).mapTuple xs = g.mapTuple (f.mapTuple xs) :=
  PointedSystemMap.mapTuple_of_apply (PointedSystemMap.compAt_apply hc hX f g) xs

theorem PointedSystemMap.mapTuple_inverse {f : PointedSystemMap PX PY}
    {g : PointedSystemMap PY PX} (hgf : ∀ t x, g.onVertex t (f.onVertex t x) = x)
    (xs : ι → Σ t, (X.vertex t).carrier) : g.mapTuple (f.mapTuple xs) = xs :=
  funext fun j => congrArg (Sigma.mk (xs j).1) (hgf (xs j).1 (xs j).2)

/-- A vertexwise bijective arrow has an inverse arrow, which is again vertexwise bijective. -/
theorem PointedSystemMap.exists_inverse_iso [CategoricalUnbounded K] (hD : D.ProductAxioms)
    (hls : ls K ≤ D.lam0) (large : X.LargeVertices D) (f : PointedSystemMap PX PY)
    (bij : ∀ t, Function.Bijective (f.onVertex t)) :
    ∃ g : PointedSystemMap PY PX, (∀ t, Function.Bijective (g.onVertex t)) ∧
      (∀ t x, g.onVertex t (f.onVertex t x) = x) ∧
      (∀ t y, f.onVertex t (g.onVertex t y) = y) := by
  obtain ⟨g, hgf, hfg⟩ := f.exists_inverse hD hls large bij
  exact ⟨g, fun t => Function.bijective_iff_has_inverse.mpr ⟨f.onVertex t, hfg t, hgf t⟩,
    hgf, hfg⟩

/-! ### Orbits at a categorical level -/

/-- The two labeled tuples have the same orbit type: an isomorphism of `G_L` carries one to
the other. At a categorical level these classes are the system orbits of the text. -/
def SameSystemOrbitType (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (xs : ι → Σ t, (X.vertex t).carrier) (ys : ι → Σ t, (Y.vertex t).carrier) : Prop :=
  ∃ f : PointedSystemMap PX PY, (∀ t, Function.Bijective (f.onVertex t)) ∧ f.mapTuple xs = ys

theorem SameSystemOrbitType.refl (PX : X.IsPointed D) (xs : ι → Σ t, (X.vertex t).carrier) :
    SameSystemOrbitType PX PX xs xs :=
  ⟨PointedSystemMap.refl PX, fun _ => Function.bijective_id, rfl⟩

theorem SameSystemOrbitType.symm [CategoricalUnbounded K] (hD : D.ProductAxioms)
    (hls : ls K ≤ D.lam0) (large : X.LargeVertices D)
    {xs : ι → Σ t, (X.vertex t).carrier} {ys : ι → Σ t, (Y.vertex t).carrier}
    (h : SameSystemOrbitType PX PY xs ys) : SameSystemOrbitType PY PX ys xs := by
  obtain ⟨f, bij, rfl⟩ := h
  obtain ⟨g, hg, hgf, -⟩ := f.exists_inverse_iso hD hls large bij
  exact ⟨g, hg, PointedSystemMap.mapTuple_inverse hgf xs⟩

theorem SameSystemOrbitType.trans {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) {xs : ι → Σ t, (X.vertex t).carrier}
    {ys : ι → Σ t, (Y.vertex t).carrier} {zs : ι → Σ t, (Z.vertex t).carrier}
    (h₁ : SameSystemOrbitType PX PY xs ys) (h₂ : SameSystemOrbitType PY PZ ys zs) :
    SameSystemOrbitType PX PZ xs zs := by
  obtain ⟨f, hf, rfl⟩ := h₁
  obtain ⟨g, hg, rfl⟩ := h₂
  exact ⟨PointedSystemMap.compAt hc hX f g, PointedSystemMap.compAt_bijective hc hX hf hg,
    PointedSystemMap.mapTuple_compAt hc hX f g xs⟩

theorem SamePointedSystemOrbit.toOrbitType {xs ys : ι → Σ t, (X.vertex t).carrier}
    (h : SamePointedSystemOrbit PX xs ys) : SameSystemOrbitType PX PX xs ys := by
  obtain ⟨f, g, hgf, hfg, hm⟩ := h
  exact ⟨f, fun t => Function.bijective_iff_has_inverse.mpr ⟨g.onVertex t, hgf t, hfg t⟩,
    funext hm⟩

end Maps

/-! ### Numberings of the orbits -/

/-- A name for every labeled `ι`-tuple of every pointed system (`text.md:118`, "Number these
orbits"). The requirement that it numbers the orbits of a level is `NumbersAt`. -/
structure SystemNaming (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n)))
    (ι Name : Type u) where
  /-- Assign an orbit name to a tuple in a pointed geometric system. -/
  name : ∀ {X : GeometricSystem K n L} (_PX : X.IsPointed D),
    (ι → Σ t, (X.vertex t).carrier) → Name

/-- `N` numbers the orbits of level `μ`: two tuples of objects of the level have the same name
exactly when an isomorphism of `G_L` carries one to the other. -/
def SystemNaming.NumbersAt (N : SystemNaming D n L ι Name) (μ : Cardinal.{u}) : Prop :=
  ∀ {X Y : GeometricSystem K n L} (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt μ → Y.UniformAt μ →
    ∀ (xs : ι → Σ t, (X.vertex t).carrier) (ys : ι → Σ t, (Y.vertex t).carrier),
      N.name PX xs = N.name PY ys ↔ SameSystemOrbitType PX PY xs ys

/-- The named arrow relation of a level (`text.md:118`, "record the arrows between them"):
some arrow of `G_L` between objects of the level sends a tuple named `p` to a tuple named `r`. -/
def NamedSystemArrow (N : SystemNaming D n L ι Name) (κ : Cardinal.{u}) (p r : Name) : Prop :=
  ∃ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt κ ∧ Y.UniformAt κ ∧
    ∃ (f : PointedSystemMap PX PY) (xs : ι → Σ t, (X.vertex t).carrier),
      N.name PX xs = p ∧ N.name PY (f.mapTuple xs) = r

theorem namedSystemArrow_of_map (N : SystemNaming D n L ι Name) {κ : Cardinal.{u}}
    {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (hX : X.UniformAt κ) (hY : Y.UniformAt κ) (f : PointedSystemMap PX PY)
    (xs : ι → Σ t, (X.vertex t).carrier) :
    NamedSystemArrow N κ (N.name PX xs) (N.name PY (f.mapTuple xs)) :=
  ⟨X, Y, PX, PY, hX, hY, f, xs, rfl, rfl⟩

/-! ### Presentations over one Hausdorff order -/

/-- A tiled presentation at level `κ` all of whose tiles and buffers are copies of `H(δ)`
(`text.md:116`, "In each tile and buffer use the order H(δ) from Theorem 3.5"). -/
structure HPresentation (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (κ : Cardinal.{u}) (δ : Ordinal.{u}) where
  /-- The tiled orders used to present the pointed system. -/
  d : TiledOrders T.J₀ σ
  /-- The identifications of buffer orders with the reference Hahn order. -/
  eb : ∀ i, HOrder δ ≃o d.buffer i
  /-- The identifications of tile orders with the reference Hahn order. -/
  et : ∀ i, HOrder δ ≃o d.tile i
  /-- The geometric system presented by the tiled Hahn orders. -/
  X : GeometricSystem K n L
  /-- The pointed structure on the presented geometric system. -/
  PX : X.IsPointed D
  uniform : X.UniformAt κ
  /-- The identification of the pointed system with its tiled presentation. -/
  pres : TiledPresentation T d PX

namespace HPresentation

variable {T : PointedOrderTemplate D} {σ : ActiveLabel L ↪ ℕ} {κ : Cardinal.{u}}
  {δ : Ordinal.{u}}

theorem isAt (R : HPresentation T σ κ δ) (hδ : Order.IsSuccLimit δ) (hcard : δ.card = κ) :
    R.d.IsAt κ :=
  ⟨fun i => by
      have h := TiledOrders.horderCopy_properties hδ (R.et i)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hcard⟩,
    fun i => by
      have h := TiledOrders.horderCopy_properties hδ (R.eb i)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hcard⟩⟩

theorem exists_of_presents (hpres : Prop116Presents T n L κ) (σ : ActiveLabel L ↪ ℕ)
    (hδ : Order.IsSuccLimit δ) (hcard : δ.card = κ) : Nonempty (HPresentation T σ κ δ) := by
  obtain ⟨I, linI, _, e, hI⟩ := horderSmallCopy hδ hcard
  let d : TiledOrders T.J₀ σ := ⟨fun _ => I, fun _ => I, fun _ => linI, fun _ => linI⟩
  have hprop := TiledOrders.horderCopy_properties hδ e
  have hd : d.IsAt κ := ⟨fun _ => ⟨hprop.1, hprop.2.1, hprop.2.2.1, hI⟩,
    fun _ => ⟨hprop.1, hprop.2.1, hprop.2.2.1, hI⟩⟩
  obtain ⟨X, PX, hX, _, ⟨pX⟩⟩ := hpres σ d hd
  exact ⟨⟨d, fun _ => e, fun _ => e, X, PX, hX, pX⟩⟩

/-- Realizations of one record in two presentations over the same `H(δ)`, `θ < cf(δ)`, have
the same orbit type (`text.md:116`: "equal records are carried to one another by order
automorphisms of the respective tiles and buffers. Their product fixes the initial data and
induces an automorphism of the whole system"). -/
theorem sameOrbitType_of_realizes {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ)
    (hδ : Order.IsSuccLimit δ) (hcard : δ.card = κ) (hcf : θ < Ordinal.cof δ)
    (harr : Prop116Arrows T n L κ κ) (hc : Lemma115Comp D n L κ)
    (R R' : HPresentation T σ κ δ) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ t, (R.X.vertex t).carrier) (xs' : ι → Σ t, (R'.X.vertex t).carrier)
    (hx : c.RealizesTuple R.pres xs) (hx' : c.RealizesTuple R'.pres xs') :
    SameSystemOrbitType R.PX R'.PX xs xs' := by
  have hd := R.isAt hδ hcard
  have hd' := R'.isAt hδ hcard
  let b : ∀ i, R.d.buffer i ≃o R'.d.buffer i := fun i => (R.eb i).symm.trans (R'.eb i)
  let t : ∀ i, R.d.tile i ≃o R'.d.tile i := fun i => (R.et i).symm.trans (R'.et i)
  obtain ⟨f, g, hgf, hfg, hf⟩ := R.pres.exists_inverse_arrows R'.pres harr harr hd hd' b t
  have he : (TiledOrders.Embedding.ofSlotIso b t).PreservesSmallOccupancy θ := by
    refine ⟨fun i ι' _ ys l h => ?_, fun i ι' _ ys l h => ?_⟩
    · have key := occupied_orderIso (b i) (ys '' l) (ys '' h)
      rw [Set.image_image, Set.image_image] at key
      exact key
    · have key := occupied_orderIso (t i) (ys '' l) (ys '' h)
      rw [Set.image_image, Set.image_image] at key
      exact key
  have hmap : c.RealizesTuple R'.pres (f.mapTuple xs) :=
    hx.map hθ R.pres R'.pres (TiledOrders.Embedding.ofSlotIso b t) he f hf hι c xs
  have horb : SamePointedSystemOrbit R'.PX (f.mapTuple xs) xs' :=
    c.same_orbit R'.pres harr hd' δ θ hδ hθ hcf hι R'.eb R'.et _ _ hmap hx'
  exact SameSystemOrbitType.trans hc R.uniform
    ⟨f, fun s => Function.bijective_iff_has_inverse.mpr ⟨g.onVertex s, hgf s, hfg s⟩, rfl⟩
    horb.toOrbitType

end HPresentation

/-! ### The record-to-name map and the profile -/

/-- The partial map `F_{κ,δ}` from support records to orbit names (`text.md:118`): a record
realized in a presentation over `H(δ)` at level `κ` is sent to the name of a realization. -/
noncomputable def systemAssign (N : SystemNaming D n L ι Name) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) (κ : Cardinal.{u}) (δ : Ordinal.{u})
    (c : TiledRecordCode T σ ι) : Option Name := by
  classical
  exact
    if h : ∃ (R : HPresentation T σ κ δ) (xs : ι → Σ t, (R.X.vertex t).carrier),
        c.RealizesTuple R.pres xs then
      some (N.name (Classical.choose h).PX (Classical.choose (Classical.choose_spec h)))
    else none

/-- `systemAssign` is the record-to-name map of every presentation over `H(δ)` and of every
realization: it does not depend on the choices in its definition. -/
theorem systemAssign_of_realizes (N : SystemNaming D n L ι Name) {T : PointedOrderTemplate D}
    {σ : ActiveLabel L ↪ ℕ} {κ θ : Cardinal.{u}} {δ : Ordinal.{u}} (hN : N.NumbersAt κ)
    (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ) (hδ : Order.IsSuccLimit δ) (hcard : δ.card = κ)
    (hcf : θ < Ordinal.cof δ) (harr : Prop116Arrows T n L κ κ) (hc : Lemma115Comp D n L κ)
    (R : HPresentation T σ κ δ) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ t, (R.X.vertex t).carrier) (hx : c.RealizesTuple R.pres xs) :
    systemAssign N T σ κ δ c = some (N.name R.PX xs) := by
  classical
  have h : ∃ (R : HPresentation T σ κ δ) (xs : ι → Σ t, (R.X.vertex t).carrier),
      c.RealizesTuple R.pres xs := ⟨R, xs, hx⟩
  unfold systemAssign
  rw [dite_eq_left h]
  exact congrArg some ((hN _ _ (Classical.choose h).uniform R.uniform _ _).mpr
    (HPresentation.sameOrbitType_of_realizes hθ hι hδ hcard hcf harr hc _ _ c _ _
      (Classical.choose_spec (Classical.choose_spec h)) hx))


/-- The palette of profiles (`text.md:118`, "This is again a bounded palette"): a named arrow
relation and a partial map from records to names. It is one type of the universe `u`, not
depending on the level or on the ordinal. -/
structure SystemProfile (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (ι Name : Type u) : Type u where
  /-- The comparison relation on orbit names encoded by the system profile. -/
  arrow : Name → Name → Prop
  /-- The partial assignment of orbit names to coded tiled records. -/
  assign : TiledRecordCode T σ ι → Option Name

/-- The profile of the presentations over `H(δ)` at level `κ`. -/
noncomputable def systemProfile (N : SystemNaming D n L ι Name) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) (κ : Cardinal.{u}) (δ : Ordinal.{u}) : SystemProfile T σ ι Name :=
  ⟨NamedSystemArrow N κ, systemAssign N T σ κ δ⟩

/-! ### A numbering by records of a reference presentation -/

/-- The reference presentation of level `κ`, over `H(κ + θ⁺)`, when one exists. -/
noncomputable def refPresentation (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (θ κ : Cardinal.{u}) : Option (HPresentation T σ κ (categoricityOrdinal κ θ)) := by
  classical
  exact
    if h : Nonempty (HPresentation T σ κ (categoricityOrdinal κ θ)) then
      some (Classical.choice h)
    else none

/-- The records realized, in the reference presentation, by the images of a tuple under all
isomorphisms onto it. -/
def recordNameAt {T : PointedOrderTemplate D} {σ : ActiveLabel L ↪ ℕ} {κ : Cardinal.{u}}
    {δ : Ordinal.{u}} (R : Option (HPresentation T σ κ δ)) {X : GeometricSystem K n L}
    (PX : X.IsPointed D) (xs : ι → Σ t, (X.vertex t).carrier) :
    Set (TiledRecordCode T σ ι) :=
  {c | ∃ R' ∈ R, ∃ f : PointedSystemMap PX R'.PX,
    (∀ t, Function.Bijective (f.onVertex t)) ∧ c.RealizesTuple R'.pres (f.mapTuple xs)}

theorem mem_recordNameAt_some {T : PointedOrderTemplate D} {σ : ActiveLabel L ↪ ℕ}
    {κ : Cardinal.{u}} {δ : Ordinal.{u}} {R : HPresentation T σ κ δ}
    {X : GeometricSystem K n L} {PX : X.IsPointed D} {xs : ι → Σ t, (X.vertex t).carrier}
    {c : TiledRecordCode T σ ι} :
    c ∈ recordNameAt (some R) PX xs ↔ ∃ f : PointedSystemMap PX R.PX,
      (∀ t, Function.Bijective (f.onVertex t)) ∧ c.RealizesTuple R.pres (f.mapTuple xs) := by
  constructor
  · rintro ⟨R', hR', h⟩
    obtain rfl : R = R' := Option.some.inj (Option.mem_def.mp hR')
    exact h
  · intro h
    exact ⟨R, rfl, h⟩

/-- **A numbering of the orbits** (`text.md:118`, "Number these orbits"). The name of a tuple
is the set of records which its isomorphic images realize in the reference presentation of
its level. The name set `Set (TiledRecordCode T σ ι)` depends only on the arity, the finite
shape and the template. -/
noncomputable def recordNaming (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (ι : Type u) (θ : Cardinal.{u}) :
    SystemNaming D n L ι (Set (TiledRecordCode T σ ι)) where
  name {X} PX xs := recordNameAt (refPresentation T σ θ X.level) PX xs

theorem recordNaming_name_eq (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (θ : Cardinal.{u}) {μ : Cardinal.{u}} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.level = μ) (xs : ι → Σ t, (X.vertex t).carrier) :
    (recordNaming T σ ι θ).name PX xs = recordNameAt (refPresentation T σ θ μ) PX xs := by
  subst hX
  rfl

/-- The Section 11 facts about a pointed template used by the reversal argument, above one
threshold: Proposition 11.6 (presentations and mixed arrows) and Lemma 11.5 (composition,
coherence, same-level unions). -/
structure TiledFacts (T : PointedOrderTemplate D) (n : ℕ) (L : Set (Finset (Fin n)))
    (b : Cardinal.{u}) : Prop where
  inf : ℵ₀ ≤ b
  lam : D.lam0 ≤ b
  presents : ∀ μ, b ≤ μ → Prop116Presents T n L μ
  arrows : ∀ μ ν, b ≤ μ → b ≤ ν → Prop116Arrows T n L μ ν
  comp : ∀ μ, b ≤ μ → Lemma115Comp D n L μ
  coherence : ∀ μ, b ≤ μ → Lemma115Coherence D n L μ
  union : ∀ μ, b ≤ μ → Lemma115Union D n L μ

theorem exists_tiledFacts (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ (T : PointedOrderTemplate D) (b : Cardinal.{u}), TiledFacts T n L b := by
  obtain ⟨T, b₀, hT, hmaps⟩ := proposition_11_6 K D hD hD0 hls hL
  obtain ⟨c₁, hc₁⟩ := infra_11_5_comp K D hD hls hL
  obtain ⟨c₂, hc₂⟩ := infra_11_5_coherence K D hD hls hL
  obtain ⟨c₃, hc₃⟩ := infra_11_5_union K D hD hls hL
  refine ⟨T, b₀ ⊔ c₁ ⊔ c₂ ⊔ c₃ ⊔ D.lam0 ⊔ ℵ₀, ⟨le_sup_right,
    le_sup_of_le_left le_sup_right, fun μ hμ => ?_, fun μ ν hμ hν => ?_, fun μ hμ => ?_,
    fun μ hμ => ?_, fun μ hμ => ?_⟩⟩
  · simp only [sup_le_iff] at hμ
    exact (hT μ hμ.1.1.1.1.1 hμ.2).1
  · simp only [sup_le_iff] at hμ hν
    exact hmaps μ ν hμ.1.1.1.1.1 hμ.2 hν.1.1.1.1.1 hν.2
  · simp only [sup_le_iff] at hμ
    exact hc₁ μ hμ.1.1.1.1.2
  · simp only [sup_le_iff] at hμ
    exact hc₂ μ hμ.1.1.1.2
  · simp only [sup_le_iff] at hμ
    exact hc₃ μ hμ.1.1.2

/-- `recordNaming` numbers the orbits of every sufficiently large categorical level. This is
the uniform orbit bound of `text.md:116` in the form of an injection of the orbits into one
set of names. -/
theorem recordNaming_numbersAt [CategoricalUnbounded K] (hD : D.ProductAxioms)
    (hls : ls K ≤ D.lam0) {T : PointedOrderTemplate D} {b : Cardinal.{u}}
    (hT : TiledFacts T n L b) (σ : ActiveLabel L ↪ ℕ) {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hι : #ι ≤ θ) {μ : Cardinal.{u}} (hb : b ≤ μ) (hθμ : Order.succ θ ≤ μ)
    (cat : GLCategoricalAt D n L μ) : (recordNaming T σ ι θ).NumbersAt μ := by
  classical
  have hinf : ℵ₀ ≤ μ := hT.inf.trans hb
  have hlam : D.lam0 ≤ μ := hT.lam.trans hb
  have hc := hT.comp μ hb
  have harr := hT.arrows μ μ hb hb
  have hδlim : Order.IsSuccLimit (categoricityOrdinal μ θ) := categoricityOrdinal_isSuccLimit hθ
  have hδcard : (categoricityOrdinal μ θ).card = μ := categoricityOrdinal_card hinf hθμ
  have hδcf : θ < Ordinal.cof (categoricityOrdinal μ θ) := by
    rw [categoricityOrdinal_cof hθ]
    exact Order.lt_succ θ
  have hne : Nonempty (HPresentation T σ μ (categoricityOrdinal μ θ)) :=
    HPresentation.exists_of_presents (hT.presents μ hb) σ hδlim hδcard
  obtain ⟨R, hR⟩ : ∃ R, refPresentation T σ θ μ = some R :=
    ⟨Classical.choice hne, by unfold refPresentation; rw [dite_eq_left hne]⟩
  have hd := R.isAt hδlim hδcard
  intro X Y PX PY hX hY xs ys
  rw [recordNaming_name_eq T σ θ PX hX.1, recordNaming_name_eq T σ θ PY hY.1, hR]
  constructor
  · intro hname
    obtain ⟨f, hf⟩ := cat X R.X PX R.PX hX R.uniform
    obtain ⟨c, hcx⟩ := TiledRecordCode.exists_realizing (σ := σ) R.pres (f.mapTuple xs)
    have hmem : c ∈ recordNameAt (some R) PY ys := by
      rw [← hname]
      exact mem_recordNameAt_some.mpr ⟨f, hf, hcx⟩
    obtain ⟨g, hg, hcy⟩ := mem_recordNameAt_some.mp hmem
    have horb : SamePointedSystemOrbit R.PX (f.mapTuple xs) (g.mapTuple ys) :=
      c.same_orbit R.pres harr hd _ θ hδlim hθ hδcf hι R.eb R.et _ _ hcx hcy
    have h1 : SameSystemOrbitType PX R.PX xs (g.mapTuple ys) :=
      SameSystemOrbitType.trans hc hX ⟨f, hf, rfl⟩ horb.toOrbitType
    have h2 : SameSystemOrbitType R.PX PY (g.mapTuple ys) ys :=
      SameSystemOrbitType.symm hD hls (hY.largeVertices hlam) ⟨g, hg, rfl⟩
    exact SameSystemOrbitType.trans hc hX h1 h2
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨k', hk', hk'k, -⟩ := k.exists_inverse_iso hD hls (hX.largeVertices hlam) hk
    ext c
    rw [mem_recordNameAt_some, mem_recordNameAt_some]
    constructor
    · rintro ⟨f, hf, hcx⟩
      refine ⟨PointedSystemMap.compAt hc hY k' f,
        PointedSystemMap.compAt_bijective hc hY hk' hf, ?_⟩
      rw [PointedSystemMap.mapTuple_compAt, PointedSystemMap.mapTuple_inverse hk'k]
      exact hcx
    · rintro ⟨g, hg, hcy⟩
      refine ⟨PointedSystemMap.compAt hc hX k g,
        PointedSystemMap.compAt_bijective hc hX hk hg, ?_⟩
      rw [PointedSystemMap.mapTuple_compAt]
      exact hcy

/-! ### The uniform bound on the names in use -/


/-! ### Repeated profiles -/

/-- **Repeated profiles, the pigeonhole** (`text.md:118`). For any naming and any unbounded
class `S` of levels there are levels `a < μ` in `S` with `a^θ ≤ μ`, an additively
indecomposable `β` of cardinality `μ` and cofinality above `a`, and a set `Deltas` of
additively indecomposable ordinals of cardinality `a` and cofinality above `θ`, cofinal in
`a⁺`, all with one common profile. `Deltas` and `β` have the form required by
`infra_11_7_aligned`. -/
theorem infra_11_7_profile_recurrence (N : SystemNaming D n L ι Name)
    (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) (θ m : Cardinal.{u})
    (S : Set Cardinal.{u}) (hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ) :
    ∃ a ∈ S, ∃ μ ∈ S, m < a ∧ a < μ ∧ a ^ θ ≤ μ ∧
      ∃ (β : Ordinal.{u}) (Deltas : Set Ordinal.{u}) (Φ : SystemProfile T σ ι Name),
        AdditivelyIndecomposable β ∧ β.card = μ ∧ a < Ordinal.cof β ∧
        (∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
          θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord) ∧
        (∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ) ∧
        (∀ δ ∈ Deltas, systemProfile N T σ a δ = Φ) ∧ systemProfile N T σ μ β = Φ := by
  obtain ⟨a, haS, μ, hμS, τa, τμ, Φ, hma, haμ, hpow, hθτ, haτ, hra, hrμ⟩ :=
    exists_common_recurring_profile (fun κ δ => systemProfile N T σ κ δ) θ m S hS
  have h0 : (0 : Ordinal.{u}) < (Order.succ μ).ord :=
    Cardinal.lt_ord.mpr (by
      rw [Ordinal.card_zero]
      exact lt_of_le_of_lt zero_le (Order.lt_succ μ))
  obtain ⟨β, -, -, hβind, hβcard, hβcof, hβΦ⟩ := hrμ 0 h0
  refine ⟨a, haS, μ, hμS, hma, haμ, hpow, β,
    {δ | δ < (Order.succ a).ord ∧ AdditivelyIndecomposable δ ∧ δ.card = a ∧
      Ordinal.cof δ = τa ∧ systemProfile N T σ a δ = Φ}, Φ, hβind, hβcard,
    by rw [hβcof]; exact haτ, ?_, ?_, ?_, hβΦ⟩
  · rintro δ ⟨hlt, hind, hcard, hcof, -⟩
    exact ⟨hind, hcard, by rw [hcof]; exact hθτ, hlt⟩
  · intro η hη
    obtain ⟨δ, hge, hlt, hind, hcard, hcof, hF⟩ := hra η hη
    exact ⟨δ, ⟨hlt, hind, hcard, hcof, hF⟩, hge⟩
  · rintro δ ⟨-, -, -, -, h⟩
    exact h

/-- **Repeated profiles** (`text.md:118`), in the form used by the alignment and the two-union
argument. If `N` numbers the orbits at the levels of an unbounded class `S`, there are levels
`a < μ` in `S` with `a^θ ≤ μ`, profile ordinals `Deltas` and `β` as in `infra_11_7_aligned`,
one named arrow relation at both levels, and one map `F` which sends every record realized in
a presentation over `H(δ)`, `δ ∈ Deltas`, at level `a`, and every record realized in a
presentation over `H(β)` at level `μ`, to the name of its realizations. -/
theorem infra_11_7_common_profile {T : PointedOrderTemplate D} {b : Cardinal.{u}}
    (hT : TiledFacts T n L b) (σ : ActiveLabel L ↪ ℕ) {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hι : #ι ≤ θ) (N : SystemNaming D n L ι Name) (S : Set Cardinal.{u})
    (hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ) (hN : ∀ κ ∈ S, b ≤ κ → N.NumbersAt κ)
    (m : Cardinal.{u}) :
    ∃ a ∈ S, ∃ μ ∈ S, m < a ∧ b ≤ a ∧ Order.succ θ ≤ a ∧ a < μ ∧ a ^ θ ≤ μ ∧
      ∃ (β : Ordinal.{u}) (Deltas : Set Ordinal.{u})
        (F : TiledRecordCode T σ ι → Option Name),
        AdditivelyIndecomposable β ∧ β.card = μ ∧ a < Ordinal.cof β ∧
        (∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
          θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord) ∧
        (∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ) ∧
        (∀ p r, NamedSystemArrow N a p r ↔ NamedSystemArrow N μ p r) ∧
        (∀ δ ∈ Deltas, ∀ (R : HPresentation T σ a δ) (c : TiledRecordCode T σ ι)
          (xs : ι → Σ t, (R.X.vertex t).carrier), c.RealizesTuple R.pres xs →
            F c = some (N.name R.PX xs)) ∧
        ∀ (R : HPresentation T σ μ β) (c : TiledRecordCode T σ ι)
          (xs : ι → Σ t, (R.X.vertex t).carrier), c.RealizesTuple R.pres xs →
            F c = some (N.name R.PX xs) := by
  obtain ⟨a, haS, μ, hμS, hma, haμ, hpow, β, Deltas, Φ, hβind, hβcard, hβcof, hspec,
      hcofinal, hΦa, hΦμ⟩ :=
    infra_11_7_profile_recurrence N T σ θ (max m (max b (Order.succ θ))) S hS
  have hba : b ≤ a := ((le_max_left _ _).trans (le_max_right m _)).trans hma.le
  have hθa : Order.succ θ ≤ a := ((le_max_right _ _).trans (le_max_right m _)).trans hma.le
  have hbμ : b ≤ μ := hba.trans haμ.le
  have hθlt : θ < a := (Order.lt_succ θ).trans_le hθa
  have hlim : ∀ δ : Ordinal.{u}, θ < Ordinal.cof δ → Order.IsSuccLimit δ := fun δ h =>
    Ordinal.one_lt_cof_iff.1 ((one_le_aleph0.trans hθ).trans_lt h)
  have h0 : (0 : Ordinal.{u}) < (Order.succ a).ord :=
    Cardinal.lt_ord.mpr (by
      rw [Ordinal.card_zero]
      exact lt_of_le_of_lt zero_le (Order.lt_succ a))
  obtain ⟨δ₀, hδ₀, -⟩ := hcofinal 0 h0
  refine ⟨a, haS, μ, hμS, (le_max_left _ _).trans_lt hma, hba, hθa, haμ, hpow, β, Deltas,
    Φ.assign, hβind, hβcard, hβcof, hspec, hcofinal, fun p r => ?_, ?_, ?_⟩
  · have h1 : NamedSystemArrow N a = Φ.arrow := congrArg SystemProfile.arrow (hΦa δ₀ hδ₀)
    have h2 : NamedSystemArrow N μ = Φ.arrow := congrArg SystemProfile.arrow hΦμ
    rw [h1, h2]
  · intro δ hδ R c xs hx
    obtain ⟨-, hcard, hcof, -⟩ := hspec δ hδ
    have h1 : systemAssign N T σ a δ = Φ.assign := congrArg SystemProfile.assign (hΦa δ hδ)
    rw [← h1]
    exact systemAssign_of_realizes N (hN a haS hba) hθ hι (hlim δ hcof) hcard hcof
      (hT.arrows a a hba hba) (hT.comp a hba) R c xs hx
  · intro R c xs hx
    have hcof : θ < Ordinal.cof β := hθlt.trans hβcof
    have h1 : systemAssign N T σ μ β = Φ.assign := congrArg SystemProfile.assign hΦμ
    rw [← h1]
    exact systemAssign_of_realizes N (hN μ hμS hbμ) hθ hι (hlim β hcof) hβcard hcof
      (hT.arrows μ μ hbμ hbμ) (hT.comp μ hbμ) R c xs hx

end
end AEC
