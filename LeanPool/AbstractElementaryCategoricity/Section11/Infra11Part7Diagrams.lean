/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.PackageClauses
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): the comparison of
  lists at one input level
- source: source/openai-tex/build/sections/05-working-schemes.tex:484-492
- excerpt: "For the first route, fix an arity bound σ. At a sufficiently large eligible cardinal
  κ, arrow comparison on lists of this arity is reflexive and transitive, and reversal makes it
  symmetric. A list in a larger object can be put into a level-κ subobject. Two choices of that
  subobject are included in a third by mixed downward closure and coherence. Their arrow classes
  therefore agree. This defines the level-κ comparison in all larger objects and shows that it
  is preserved under mixed arrows."

`RouteScheme K S` is the input of the first route: the objects and arrows of a finite-system
scheme (Definition 5.2(1), without unions), categoricity at its levels, mixed downward closure
(Definition 5.2(2)), arity-by-arity reversal and the orbit bound (Proposition 5.8(1)), and the
finite character of the arrow condition (`loc`), which is how "an isomorphism of systems is an
arrow" and the exhaustion criterion enter for a scheme with an additional arrow condition
(`AEC/Section5/text.md:126`). It carries no diagrams.

`RouteScheme.Cmp hκ X Y xs ys` is the level-`κ` comparison: `xs` lies in a level-`κ` subobject
`X' → X`, `ys` in a level-`κ` subobject `Y' → Y`, and an arrow `X' → Y'` carries the one list to
the other. The lemmas of this file are the sentences of the excerpt.

Lists are indexed by arbitrary types; the size that matters is the number of distinct entries
`#(Set.range xs)` (reversal for index types of size at most `σ` gives reversal for lists with
at most `σ` distinct entries).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The image of an occurrence under a system arrow. -/
abbrev SystemArrow.occImage {X Y : SystemObject K S} (f : SystemArrow K S X Y)
    (o : Occurrence K S X) : Occurrence K S Y :=
  ⟨o.1, f.onVertex o.1 o.2⟩

theorem SystemArrow.occImage_injective {X Y : SystemObject K S} (f : SystemArrow K S X Y) :
    Function.Injective f.occImage := by
  rintro ⟨v, x⟩ ⟨w, y⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  exact congrArg (Sigma.mk v) ((f.onVertex v).injective (eq_of_heq h))

theorem RouteScheme.mk_range_comp_inj {α β γ : Type u} {f : β → γ} (hf : Function.Injective f)
    (g : α → β) : #(Set.range (fun a => f (g a))) = #(Set.range g) := by
  have h : Set.range (fun a => f (g a)) = f '' Set.range g := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨g a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  rw [h, Cardinal.mk_image_eq hf]

/-- **The input of the first route of Proposition 5.8.** Objects and arrows of a finite-system
scheme at a class of input levels, with: the structural clauses (identity, composition,
coherence); categoricity (`cat`); mixed downward closure (`down`); reversal on lists of at most
`σ` entries at all sufficiently large levels (`rev`); a bound on the orbits at each arity,
independent of the level (`orb`); and the finite character of the arrow condition (`loc`). -/
structure RouteScheme (K : AbstractElementaryClass.{u}) (S : SystemShape.{u}) where
  /-- The eligible cardinals of the scheme carrying the route comparisons. -/
  eligible : Set Cardinal.{u}
  eligible_unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ eligible
  eligible_infinite : ∀ μ ∈ eligible, ℵ₀ ≤ μ
  vertex_nonempty : Nonempty S.Vertex
  /-- The type of scheme objects at an eligible cardinal. -/
  Object : ∀ μ : Cardinal.{u}, μ ∈ eligible → Type u
  nonempty : ∀ μ (h : μ ∈ eligible), Nonempty (Object μ h)
  /-- Interpret a route-scheme object as a system on the fixed shape. -/
  asSystem : ∀ {μ} (h : μ ∈ eligible), Object μ h → SystemObject K S
  vertex_card : ∀ {μ} (h : μ ∈ eligible) (X : Object μ h) (v : S.Vertex),
    Model.card ((asSystem h X).obj v) = μ
  /-- The specified arrows available for comparisons in the scheme. -/
  permitted : ∀ {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν),
    SystemArrow K S (asSystem hμ X) (asSystem hν Y) → Prop
  permitted_refl : ∀ {μ} {hμ : μ ∈ eligible} (X : Object μ hμ),
    permitted X X (SystemArrow.refl (asSystem hμ X))
  comp : ∀ {μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    {X : Object μ hμ} {Y : Object ν hν} {Z : Object ρ hρ}
    (f : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (g : SystemArrow K S (asSystem hν Y) (asSystem hρ Z)),
    permitted X Y f → permitted Y Z g → permitted X Z (SystemArrow.comp f g)
  coherent : ∀ {μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    {X : Object μ hμ} {Y : Object ν hν} {Z : Object ρ hρ}
    (xy : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (xz : SystemArrow K S (asSystem hμ X) (asSystem hρ Z))
    (yz : SystemArrow K S (asSystem hν Y) (asSystem hρ Z)),
    permitted X Z xz → permitted Y Z yz →
    (∀ v, (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v) →
    permitted X Y xy
  /-- Categoricity at the input levels: any two objects of a level are joined by an arrow. -/
  cat : ∀ {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ),
    ∃ f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y), permitted X Y f
  /-- Mixed downward closure (Definition 5.2(2)). -/
  down : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ eligible) (hν : ν ∈ eligible)
    (X : Object μ hμ) (ι : Type u) (occ : ι → Occurrence K S (asSystem hμ X)),
    ν ≤ μ → #ι ≤ ν →
    ∃ Y : Object ν hν, ∃ f : SystemArrow K S (asSystem hν Y) (asSystem hμ X),
      permitted Y X f ∧ ∀ i, ∃ y : Occurrence K S (asSystem hν Y),
        occ i = ⟨y.1, f.onVertex y.1 y.2⟩
  /-- Reversal (Proposition 5.8(1)): at all sufficiently large levels, an arrow between two
  objects of the level is undone on every list of at most `σ` occurrences by an arrow back. -/
  rev : ∀ σ : Cardinal.{u}, ∃ b : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ eligible),
    b ≤ μ → ∀ (X Y : Object μ hμ) (f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)),
      permitted X Y f →
      ∀ (ι : Type u) (xs : ι → Occurrence K S (asSystem hμ X)), #ι ≤ σ →
        ∃ g : SystemArrow K S (asSystem hμ Y) (asSystem hμ X), permitted Y X g ∧
          ∀ i, g.onVertex (xs i).1 (f.onVertex (xs i).1 (xs i).2) = (xs i).2
  /-- The orbit bound (Proposition 5.8(1)): at each arity, at all sufficiently large levels,
  a family of lists no one of which is carried to another by an arrow has at most `B`
  members; `B` does not depend on the level. -/
  orb : ∀ α : Type u, ∃ b B : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ eligible),
    b ≤ μ → ∀ {ι : Type u} (Z : ι → Object μ hμ)
      (zs : ∀ i, α → Occurrence K S (asSystem hμ (Z i))),
      (∀ i j, i ≠ j → ¬ ∃ f : SystemArrow K S (asSystem hμ (Z i)) (asSystem hμ (Z j)),
        permitted (Z i) (Z j) f ∧ ∀ a, zs j a = ⟨(zs i a).1, f.onVertex (zs i a).1 (zs i a).2⟩) →
      #ι ≤ B
  /-- Finite character of the arrow condition. A system embedding between two objects of a
  level which, on every finite set of occurrences, is implemented by arrows through subobjects
  (`X' → X`, `X' → Y'`, `Y' → Y`) is an arrow. For componentwise strongness alone this is
  automatic; for an additional arrow condition it is the separate obligation of
  Proposition 5.8. -/
  loc : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (F : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)),
    (∀ s : Finset (Occurrence K S (asSystem hμ X)),
      ∃ (κ : Cardinal.{u}) (hκ : κ ∈ eligible) (X' Y' : Object κ hκ)
        (i : SystemArrow K S (asSystem hκ X') (asSystem hμ X))
        (j : SystemArrow K S (asSystem hκ Y') (asSystem hμ Y))
        (h : SystemArrow K S (asSystem hκ X') (asSystem hκ Y')),
        permitted X' X i ∧ permitted Y' Y j ∧ permitted X' Y' h ∧
        ∀ o ∈ s, ∃ o' : Occurrence K S (asSystem hκ X'),
          i.occImage o' = o ∧ j.occImage (h.occImage o') = F.occImage o) →
    permitted X Y F

namespace RouteScheme

variable (A : RouteScheme K S)

/-- An object of level `μ` has at most `μ` occurrences. -/
theorem mk_occurrence_le {μ : Cardinal.{u}} (hμ : μ ∈ A.eligible) (X : A.Object μ hμ) :
    #(Occurrence K S (A.asSystem hμ X)) ≤ μ := by
  have hinf : ℵ₀ ≤ μ := A.eligible_infinite μ hμ
  have hV : ∀ v : S.Vertex, #((A.asSystem hμ X).obj v).carrier = μ :=
    fun v => A.vertex_card hμ X v
  have hfin : #S.Vertex ≤ ℵ₀ := (@Cardinal.lt_aleph0_of_finite _ S.vertexFinite).le
  change #(Σ v : S.Vertex, ((A.asSystem hμ X).obj v).carrier) ≤ μ
  rw [Cardinal.mk_sigma, show (fun v : S.Vertex =>
    #((A.asSystem hμ X).obj v).carrier) = fun _ => μ from funext hV, Cardinal.sum_const']
  exact Cardinal.mul_le_of_le hinf (hfin.trans hinf) le_rfl

/-- An arrow does not lower the level. -/
theorem level_le {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
    {X : A.Object μ hμ} {Y : A.Object ν hν}
    (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y)) : μ ≤ ν := by
  obtain ⟨v⟩ := A.vertex_nonempty
  rw [← A.vertex_card hμ X v, ← A.vertex_card hν Y v]
  exact Cardinal.mk_le_of_injective (f.onVertex v).injective

/-- The reversal threshold for lists of at most `σ` entries. -/
noncomputable def revBound (σ : Cardinal.{u}) : Cardinal.{u} := Classical.choose (A.rev σ)

/-- Reversal on a list with at most `σ` distinct entries, indexed by any type. -/
theorem reverse {σ μ : Cardinal.{u}} {hμ : μ ∈ A.eligible} (hb : A.revBound σ ≤ μ)
    {X Y : A.Object μ hμ} (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hμ Y))
    (hf : A.permitted X Y f) {α : Type u} (xs : α → Occurrence K S (A.asSystem hμ X))
    (hw : #(Set.range xs) ≤ σ) :
    ∃ g : SystemArrow K S (A.asSystem hμ Y) (A.asSystem hμ X), A.permitted Y X g ∧
      ∀ a, g.occImage (f.occImage (xs a)) = xs a := by
  obtain ⟨g, hg, hgf⟩ := Classical.choose_spec (A.rev σ) hμ hb X Y f hf (Set.range xs)
    (fun o => o.1) hw
  refine ⟨g, hg, fun a => ?_⟩
  have h := hgf ⟨xs a, a, rfl⟩
  exact congrArg (Sigma.mk (xs a).1) h

/-- **Coherence supplies comparisons**: a subobject whose image lies in the image of another
maps into it by an arrow commuting with the two inclusions. -/
theorem comparison {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
    {hρ : ρ ∈ A.eligible} {X : A.Object μ hμ} {Y : A.Object ν hν} {Z : A.Object ρ hρ}
    (xz : SystemArrow K S (A.asSystem hμ X) (A.asSystem hρ Z))
    (yz : SystemArrow K S (A.asSystem hν Y) (A.asSystem hρ Z))
    (hxz : A.permitted X Z xz) (hyz : A.permitted Y Z yz)
    (himg : ∀ v (x : ((A.asSystem hμ X).obj v).carrier),
      ∃ y, yz.onVertex v y = xz.onVertex v x) :
    ∃ xy : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y),
      A.permitted X Y xy ∧ SystemArrow.comp xy yz = xz := by
  let jv v := factorEmbedding (xz.onVertex v) (yz.onVertex v) (himg v)
  have hj v x : yz.onVertex v (jv v x) = xz.onVertex v x := factorEmbedding_apply _ _ _ _
  let xy : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y) :=
    { onVertex := jv
      onVertex_strong := fun v =>
        strong_factorEmbedding _ _ (xz.onVertex_strong v) (yz.onVertex_strong v) _
      comm := by
        intro a b hab
        ext x
        apply (yz.onVertex b).injective
        simpa only [FirstOrder.Language.Embedding.comp_apply, hj] using
          (DFunLike.congr_fun (xz.comm hab) x).trans
            ((congrArg ((A.asSystem hρ Z).edge hab) (hj a x).symm).trans
              (DFunLike.congr_fun (yz.comm hab) (jv a x)).symm) }
  have hc v : (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v :=
    factorEmbedding_comp _ _ _
  exact ⟨xy, A.coherent xy xz yz hxz hyz hc, SystemArrow.ext hc⟩

/-- **A common small section** (`AEC/Section5/text.md:128`: "Two choices of that subobject are
included in a third by mixed downward closure and coherence"). -/
theorem common_section {μ κ : Cardinal.{u}} (hμ : μ ∈ A.eligible) (hκ : κ ∈ A.eligible)
    (X : A.Object μ hμ) (Y₁ Y₂ : A.Object κ hκ)
    (f₁ : SystemArrow K S (A.asSystem hκ Y₁) (A.asSystem hμ X))
    (f₂ : SystemArrow K S (A.asSystem hκ Y₂) (A.asSystem hμ X))
    (hf₁ : A.permitted Y₁ X f₁) (hf₂ : A.permitted Y₂ X f₂)
    (ι : Type u) (occ : ι → Occurrence K S (A.asSystem hμ X)) (hκμ : κ ≤ μ) (hι : #ι ≤ κ) :
    ∃ (Y : A.Object κ hκ) (f : SystemArrow K S (A.asSystem hκ Y) (A.asSystem hμ X))
      (g₁ : SystemArrow K S (A.asSystem hκ Y₁) (A.asSystem hκ Y))
      (g₂ : SystemArrow K S (A.asSystem hκ Y₂) (A.asSystem hκ Y)),
      A.permitted Y X f ∧ A.permitted Y₁ Y g₁ ∧ A.permitted Y₂ Y g₂ ∧
      SystemArrow.comp g₁ f = f₁ ∧ SystemArrow.comp g₂ f = f₂ ∧
      ∀ i, ∃ y : Occurrence K S (A.asSystem hκ Y), occ i = f.occImage y := by
  have hinf : ℵ₀ ≤ κ := A.eligible_infinite κ hκ
  let Idx : Type u := (Occurrence K S (A.asSystem hκ Y₁) ⊕
    Occurrence K S (A.asSystem hκ Y₂)) ⊕ ι
  let occ' : Idx → Occurrence K S (A.asSystem hμ X) :=
    Sum.elim (Sum.elim (fun y => f₁.occImage y) (fun y => f₂.occImage y)) occ
  have hIdx : #Idx ≤ κ := by
    change #((Occurrence K S (A.asSystem hκ Y₁) ⊕
      Occurrence K S (A.asSystem hκ Y₂)) ⊕ ι) ≤ κ
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_le_of_le hinf (Cardinal.add_le_of_le hinf
      (A.mk_occurrence_le hκ Y₁) (A.mk_occurrence_le hκ Y₂)) hι
  obtain ⟨Y, f, hf, hcov⟩ := A.down hμ hκ X Idx occ' hκμ hIdx
  have himg₁ : ∀ v (x : ((A.asSystem hκ Y₁).obj v).carrier),
      ∃ y, f.onVertex v y = f₁.onVertex v x := by
    intro v x
    obtain ⟨⟨w, y⟩, he⟩ := hcov (Sum.inl (Sum.inl ⟨v, x⟩))
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  have himg₂ : ∀ v (x : ((A.asSystem hκ Y₂).obj v).carrier),
      ∃ y, f.onVertex v y = f₂.onVertex v x := by
    intro v x
    obtain ⟨⟨w, y⟩, he⟩ := hcov (Sum.inl (Sum.inr ⟨v, x⟩))
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  obtain ⟨g₁, hg₁, hc₁⟩ := A.comparison f₁ f hf₁ hf himg₁
  obtain ⟨g₂, hg₂, hc₂⟩ := A.comparison f₂ f hf₂ hf himg₂
  exact ⟨Y, f, g₁, g₂, hf, hg₁, hg₂, hc₁, hc₂, fun i => hcov (Sum.inr i)⟩

/-- An object embeds by an arrow into an object of any larger input level (categoricity at the
smaller level and a small section of an object of the larger level). -/
theorem exists_up {μ ν : Cardinal.{u}} (hμ : μ ∈ A.eligible) (hν : ν ∈ A.eligible)
    (hμν : μ ≤ ν) (X : A.Object μ hμ) :
    ∃ (Z : A.Object ν hν) (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Z)),
      A.permitted X Z f := by
  obtain ⟨Z⟩ := A.nonempty ν hν
  obtain ⟨Y, f, hf, -⟩ := A.down hν hμ Z PEmpty.{u + 1} (fun i => i.elim) hμν (by simp)
  obtain ⟨g, hg⟩ := A.cat X Y
  exact ⟨Z, SystemArrow.comp g f, A.comp g f hg hf⟩

/-- **The level-`κ` comparison** of a list in `X` with a list in `Y`: the first lies in a
level-`κ` subobject of `X`, the second in a level-`κ` subobject of `Y`, and an arrow between
the two subobjects carries the one to the other. -/
def Cmp {κ : Cardinal.{u}} (hκ : κ ∈ A.eligible) {α : Type u} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible} (X : A.Object μ hμ) (Y : A.Object ν hν)
    (xs : α → Occurrence K S (A.asSystem hμ X))
    (ys : α → Occurrence K S (A.asSystem hν Y)) : Prop :=
  ∃ (X' Y' : A.Object κ hκ)
    (i : SystemArrow K S (A.asSystem hκ X') (A.asSystem hμ X))
    (j : SystemArrow K S (A.asSystem hκ Y') (A.asSystem hν Y))
    (h : SystemArrow K S (A.asSystem hκ X') (A.asSystem hκ Y'))
    (xs' : α → Occurrence K S (A.asSystem hκ X')),
    A.permitted X' X i ∧ A.permitted Y' Y j ∧ A.permitted X' Y' h ∧
    (∀ a, xs a = i.occImage (xs' a)) ∧ ∀ a, ys a = j.occImage (h.occImage (xs' a))

variable {A}

section CmpLemmas

variable {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
  {hρ : ρ ∈ A.eligible} {X : A.Object μ hμ} {Y : A.Object ν hν} {Z : A.Object ρ hρ}
  {α : Type u}

/-- An arrow out of an object of level `μ` preserves the level-`μ` comparison. -/
theorem Cmp.of_arrow (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y))
    (hf : A.permitted X Y f) (xs : α → Occurrence K S (A.asSystem hμ X)) :
    A.Cmp hμ X Y xs (fun a => f.occImage (xs a)) :=
  ⟨X, X, SystemArrow.refl _, f, SystemArrow.refl _, xs, A.permitted_refl X, hf,
    A.permitted_refl X, fun _ => rfl, fun _ => rfl⟩

theorem Cmp.of_arrow' (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y))
    (hf : A.permitted X Y f) (xs : α → Occurrence K S (A.asSystem hμ X)) :
    A.Cmp hμ Y X (fun a => f.occImage (xs a)) xs :=
  ⟨X, X, f, SystemArrow.refl _, SystemArrow.refl _, xs, hf, A.permitted_refl X,
    A.permitted_refl X, fun _ => rfl, fun _ => rfl⟩

theorem Cmp.refl (xs : α → Occurrence K S (A.asSystem hμ X)) : A.Cmp hμ X X xs xs :=
  Cmp.of_arrow (SystemArrow.refl _) (A.permitted_refl X) xs

/-- Compared lists have the same vertices. -/
theorem Cmp.vertex_eq {κ : Cardinal.{u}} {hκ : κ ∈ A.eligible}
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (h : A.Cmp hκ X Y xs ys) (a : α) : (xs a).1 = (ys a).1 := by
  obtain ⟨X', Y', i, j, h, xs', -, -, -, hx, hy⟩ := h
  rw [hx a, hy a]

/-- Compared lists have the same equalities among their entries. -/
theorem Cmp.ker {κ : Cardinal.{u}} {hκ : κ ∈ A.eligible}
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (h : A.Cmp hκ X Y xs ys) (a b : α) : xs a = xs b ↔ ys a = ys b := by
  obtain ⟨X', Y', i, j, h, xs', -, -, -, hx, hy⟩ := h
  rw [hx a, hx b, hy a, hy b]
  constructor
  · intro e
    rw [i.occImage_injective e]
  · intro e
    rw [h.occImage_injective (j.occImage_injective e)]

theorem Cmp.mk_range_eq {κ : Cardinal.{u}} {hκ : κ ∈ A.eligible}
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (h : A.Cmp hκ X Y xs ys) : #(Set.range xs) = #(Set.range ys) := by
  obtain ⟨X', Y', i, j, h, xs', -, -, -, hx, hy⟩ := h
  obtain rfl : xs = fun a => i.occImage (xs' a) := funext hx
  obtain rfl : ys = fun a => j.occImage (h.occImage (xs' a)) := funext hy
  rw [mk_range_comp_inj i.occImage_injective xs',
    mk_range_comp_inj (f := fun o => j.occImage (h.occImage o))
      (fun _ _ e => h.occImage_injective (j.occImage_injective e)) xs']

/-- The comparison respects reindexing. -/
theorem Cmp.reindex {κ : Cardinal.{u}} {hκ : κ ∈ A.eligible}
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (h : A.Cmp hκ X Y xs ys) {β : Type u} (r : β → α) :
    A.Cmp hκ X Y (fun b => xs (r b)) (fun b => ys (r b)) := by
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := h
  exact ⟨X', Y', i, j, h, fun b => xs' (r b), hi, hj, hh, fun b => hx (r b), fun b => hy (r b)⟩

/-- Reversal makes the comparison symmetric. -/
theorem Cmp.symm {κ σ : Cardinal.{u}} {hκ : κ ∈ A.eligible} (hrev : A.revBound σ ≤ κ)
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (hw : #(Set.range xs) ≤ σ) (h : A.Cmp hκ X Y xs ys) : A.Cmp hκ Y X ys xs := by
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := h
  have hw' : #(Set.range xs') ≤ σ := by
    obtain rfl : xs = fun a => i.occImage (xs' a) := funext hx
    rwa [mk_range_comp_inj i.occImage_injective xs'] at hw
  obtain ⟨g, hg, hgh⟩ := A.reverse hrev h hh xs' hw'
  refine ⟨Y', X', j, i, g, fun a => h.occImage (xs' a), hj, hi, hg, hy, fun a => ?_⟩
  rw [hx a, hgh a]

/-- The comparison at a level refines the comparison at a smaller level
(`AEC/Section5/text.md:130`: "there is consequently a projection from the γ comparison classes
to the κ comparison classes"). -/
theorem Cmp.down {κ γ : Cardinal.{u}} {hκ : κ ∈ A.eligible} {hγ : γ ∈ A.eligible}
    (hκγ : κ ≤ γ) {xs : α → Occurrence K S (A.asSystem hμ X)}
    {ys : α → Occurrence K S (A.asSystem hν Y)} (hw : #(Set.range xs) ≤ κ)
    (h : A.Cmp hγ X Y xs ys) : A.Cmp hκ X Y xs ys := by
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := h
  have hw' : #(Set.range xs') ≤ κ := by
    obtain rfl : xs = fun a => i.occImage (xs' a) := funext hx
    rwa [mk_range_comp_inj i.occImage_injective xs'] at hw
  obtain ⟨X'', d, hd, hcov⟩ := A.down hγ hκ X' (Set.range xs') (fun o => o.1) hκγ hw'
  choose pre hpre using hcov
  refine ⟨X'', X'', SystemArrow.comp d i, SystemArrow.comp d (SystemArrow.comp h j),
    SystemArrow.refl _, fun a => pre ⟨xs' a, a, rfl⟩, A.comp d i hd hi,
    A.comp d _ hd (A.comp h j hh hj), A.permitted_refl _, fun a => ?_, fun a => ?_⟩
  · rw [hx a]
    exact congrArg i.occImage (hpre ⟨xs' a, a, rfl⟩)
  · rw [hy a]
    exact congrArg (fun o => j.occImage (h.occImage o)) (hpre ⟨xs' a, a, rfl⟩)

/-- The comparison is transitive: two sections of the middle object lie in a third, and
reversal carries the list back into the second section. -/
theorem Cmp.trans {κ σ : Cardinal.{u}} {hκ : κ ∈ A.eligible} (hrev : A.revBound σ ≤ κ)
    (hκν : κ ≤ ν) {xs : α → Occurrence K S (A.asSystem hμ X)}
    {ys : α → Occurrence K S (A.asSystem hν Y)} {zs : α → Occurrence K S (A.asSystem hρ Z)}
    (hw : #(Set.range ys) ≤ σ) (h₁ : A.Cmp hκ X Y xs ys) (h₂ : A.Cmp hκ Y Z ys zs) :
    A.Cmp hκ X Z xs zs := by
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := h₁
  obtain ⟨Y'', Z'', j', k, h', ys', hj', hk, hh', hy', hz⟩ := h₂
  have hw' : #(Set.range ys') ≤ σ := by
    obtain rfl : ys = fun a => j'.occImage (ys' a) := funext hy'
    rwa [mk_range_comp_inj j'.occImage_injective ys'] at hw
  obtain ⟨Y₃, f₃, g₁, g₂, hf₃, hg₁, hg₂, hc₁, hc₂, -⟩ :=
    A.common_section hν hκ Y Y' Y'' j j' hj hj' PEmpty.{u + 1} (fun i => i.elim) hκν (by simp)
  obtain ⟨r, hr, hrg⟩ := A.reverse hrev g₂ hg₂ ys' hw'
  have hmeet : ∀ a, g₁.occImage (h.occImage (xs' a)) = g₂.occImage (ys' a) := by
    intro a
    apply f₃.occImage_injective
    have e₁ : f₃.occImage (g₁.occImage (h.occImage (xs' a))) = j.occImage (h.occImage (xs' a)) :=
      congrArg (fun q : SystemArrow K S _ _ => q.occImage (h.occImage (xs' a))) hc₁
    have e₂ : f₃.occImage (g₂.occImage (ys' a)) = j'.occImage (ys' a) :=
      congrArg (fun q : SystemArrow K S _ _ => q.occImage (ys' a)) hc₂
    rw [e₁, e₂, ← hy a, ← hy' a]
  refine ⟨X', Z'', i, k, SystemArrow.comp h (SystemArrow.comp g₁ (SystemArrow.comp r h')),
    xs', hi, hk, A.comp h _ hh (A.comp g₁ _ hg₁ (A.comp r h' hr hh')), hx, fun a => ?_⟩
  rw [hz a]
  change k.occImage (h'.occImage (ys' a)) =
    k.occImage (h'.occImage (r.occImage (g₁.occImage (h.occImage (xs' a)))))
  rw [hmeet a, hrg a]

/-- Empty lists are compared at every level below the two objects. -/
theorem Cmp.of_isEmpty {κ : Cardinal.{u}} (hκ : κ ∈ A.eligible) [IsEmpty α] (hκμ : κ ≤ μ)
    (hκν : κ ≤ ν) (xs : α → Occurrence K S (A.asSystem hμ X))
    (ys : α → Occurrence K S (A.asSystem hν Y)) : A.Cmp hκ X Y xs ys := by
  obtain ⟨X', i, hi, -⟩ := A.down hμ hκ X PEmpty.{u + 1} (fun i => i.elim) hκμ (by simp)
  obtain ⟨Y', j, hj, -⟩ := A.down hν hκ Y PEmpty.{u + 1} (fun i => i.elim) hκν (by simp)
  obtain ⟨h, hh⟩ := A.cat X' Y'
  exact ⟨X', Y', i, j, h, fun a => isEmptyElim a, hi, hj, hh, fun a => isEmptyElim a,
    fun a => isEmptyElim a⟩

end CmpLemmas

end RouteScheme

end
end AEC
