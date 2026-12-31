/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7DiagramsIso

/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): the working scheme
  with the stabilized diagrams
- source: source/openai-tex/build/sections/05-working-schemes.tex:464-469
- excerpt: "In this case take stabilization bounds and require enough smaller levels below the
  receiving level for the bounded arities in use." ... "Their stabilized equality is canonical,
  and comparisons at different arities commute with restriction: raise the cardinal beyond the
  stabilization thresholds for both arities and restrict an arrow implementing the longer
  comparison. Atomic diagrams are preserved by arrows." (`AEC/Section11/text.md:128`:) "Choose
  receiving levels which remain eligible, are strictly closed under the resulting arity bounds,
  and have sufficiently large smaller input levels below them for every bounded request."

**Organisation.**
- `RouteScheme.Receiving`: a class `R` of receiving levels inside the input levels: countable
  cofinality, and below each `μ ∈ R` and above the threshold `Theta σ` of each `σ < μ` an input
  level (`mid`). It also fixes, for each object `X` of a receiving level `μ`, one arrow
  `X → lift X` into an object of an input level `up μ ≥ Theta μ`.
- `Receiving.DEq`: equality of diagrams. Two lists have equal diagrams when their images in
  the fixed lifts have equal stabilized diagrams. For lists with fewer than `μ` entries this is
  equality of the stabilized diagrams of the lists themselves (`DEq_iff_scmp`); the lift is only
  there to give a meaning to lists that are not bounded at the level of their object.
- `Receiving.scheme`: the working scheme (Definition 5.2 without the package clauses) on the
  receiving levels, with a given term template.

**Fidelity.** Definition 5.2(3) speaks of diagrams of bounded lists only ("For each index set
of bounded cardinality there is an equivalence relation ... on the corresponding lists in all
eligible objects large enough for that index set"). `WorkingScheme.DiagramEq` is a relation on
lists of every length, required to be an equivalence relation respecting reindexing and
restriction, and `IsSaturated` quantifies over witnesses in objects of every level, where the
witnessing list need not be bounded. The fixed lift `X → lift X` extends the stabilized
comparison to all lists so that these clauses hold; on bounded lists nothing is changed. This is
a definition on lists about which the text asserts nothing; no hypothesis is added.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace RouteScheme

/-- An input level above the threshold of `μ`. -/
noncomputable def upLevel (A : RouteScheme K S) (μ : Cardinal.{u}) : Cardinal.{u} :=
  Classical.choose (A.eligible_unbounded (A.Theta μ))

theorem upLevel_mem (A : RouteScheme K S) (μ : Cardinal.{u}) : A.upLevel μ ∈ A.eligible :=
  (Classical.choose_spec (A.eligible_unbounded (A.Theta μ))).2

theorem Theta_le_upLevel (A : RouteScheme K S) (μ : Cardinal.{u}) :
    A.Theta μ ≤ A.upLevel μ :=
  (Classical.choose_spec (A.eligible_unbounded (A.Theta μ))).1

/-- **Receiving levels** (`AEC/Section11/text.md:128`): levels of countable cofinality, with
input levels below them above every stabilization threshold, together with one fixed arrow from
every object of a receiving level into an object of a higher input level. -/
structure Receiving (A : RouteScheme K S) where
  /-- The eligible cardinals from which the receiving construction can begin. -/
  R : Set Cardinal.{u}
  sub : R ⊆ A.eligible
  unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ R
  cof : ∀ μ ∈ R, Ordinal.cof μ.ord = ℵ₀
  mid : ∀ μ ∈ R, ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ
  /-- The destination cardinal assigned to each starting level. -/
  up : Cardinal.{u} → Cardinal.{u}
  up_mem : ∀ μ ∈ R, up μ ∈ A.eligible
  Theta_up : ∀ μ ∈ R, A.Theta μ ≤ up μ
  /-- The receiving object at the destination cardinal for a given source object. -/
  lift : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ R), A.Object μ (sub hμ) → A.Object (up μ) (up_mem μ hμ)
  /-- The permitted arrow from the starting object into its receiving object. -/
  liftArrow : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ R) (X : A.Object μ (sub hμ)),
    SystemArrow K S (A.asSystem (sub hμ) X) (A.asSystem (up_mem μ hμ) (lift hμ X))
  liftArrow_permitted : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ R) (X : A.Object μ (sub hμ)),
    A.permitted X (lift hμ X) (liftArrow hμ X)

/-- Receiving levels with chosen lifts, from a class of levels with the closure properties. -/
noncomputable def Receiving.ofLevels (A : RouteScheme K S) (R : Set Cardinal.{u})
    (hsub : R ⊆ A.eligible) (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ R)
    (hcof : ∀ μ ∈ R, Ordinal.cof μ.ord = ℵ₀)
    (hmid : ∀ μ ∈ R, ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ) :
    Receiving A where
  R := R
  sub := hsub
  unbounded := hunb
  cof := hcof
  mid := hmid
  up := A.upLevel
  up_mem := fun μ _ => A.upLevel_mem μ
  Theta_up := fun μ _ => A.Theta_le_upLevel μ
  lift := fun {μ} hμ X => Classical.choose (A.exists_up (hsub hμ) (A.upLevel_mem μ)
    ((A.le_Theta μ).trans (A.Theta_le_upLevel μ)) X)
  liftArrow := fun {μ} hμ X => Classical.choose (Classical.choose_spec
    (A.exists_up (hsub hμ) (A.upLevel_mem μ) ((A.le_Theta μ).trans (A.Theta_le_upLevel μ)) X))
  liftArrow_permitted := fun {μ} hμ X => Classical.choose_spec (Classical.choose_spec
    (A.exists_up (hsub hμ) (A.upLevel_mem μ) ((A.le_Theta μ).trans (A.Theta_le_upLevel μ)) X))

namespace Receiving

variable {A : RouteScheme K S} (E : Receiving A)

theorem Theta_lt {μ σ : Cardinal.{u}} (hμ : μ ∈ E.R) (hσ : σ < μ) : A.Theta σ < μ := by
  obtain ⟨κ, -, h₁, h₂⟩ := E.mid μ hμ σ hσ
  exact h₁.trans_lt h₂

/-- **Equality of diagrams**: equal stabilized diagrams of the images in the fixed lifts. -/
def DEq {α : Type u} {μ ν : Cardinal.{u}} (hμ : μ ∈ E.R) (hν : ν ∈ E.R)
    (X : A.Object μ (E.sub hμ)) (Y : A.Object ν (E.sub hν))
    (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X))
    (ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)) : Prop :=
  A.SCmp (E.lift hμ X) (E.lift hν Y) (fun a => (E.liftArrow hμ X).occImage (xs a))
    (fun a => (E.liftArrow hν Y).occImage (ys a))

section DEqLemmas

variable {α : Type u} {μ ν ρ : Cardinal.{u}}

/-- A list with fewer than `μ` entries in an object of a receiving level `μ` has the stabilized
diagram of its image in the lift. -/
theorem tame (hμ : μ ∈ E.R) (X : A.Object μ (E.sub hμ))
    (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)) (hw : #(Set.range xs) < μ) :
    A.SCmp X (E.lift hμ X) xs (fun a => (E.liftArrow hμ X).occImage (xs a)) :=
  SCmp.of_arrow _ (E.liftArrow_permitted hμ X) xs (E.Theta_lt hμ hw).le

/-- On bounded lists, equality of diagrams is equality of stabilized diagrams. -/
theorem DEq_iff_scmp (hμ : μ ∈ E.R) (hν : ν ∈ E.R) {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)} {xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)}
    {ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)} (hx : #(Set.range xs) < μ)
    (hy : #(Set.range ys) < ν) : E.DEq hμ hν X Y xs ys ↔ A.SCmp X Y xs ys :=
  ⟨fun h => (E.tame hμ X xs hx).trans (SCmp.trans h (E.tame hν Y ys hy).symm),
    fun h => (E.tame hμ X xs hx).symm.trans (h.trans (E.tame hν Y ys hy))⟩

theorem DEq.refl (hμ : μ ∈ E.R) (X : A.Object μ (E.sub hμ))
    (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)) : E.DEq hμ hμ X X xs xs := by
  refine ⟨E.up μ, E.up_mem μ hμ, (A.Theta_mono ?_).trans (E.Theta_up μ hμ), le_rfl, le_rfl,
    Cmp.refl _⟩
  rw [mk_range_comp_inj (E.liftArrow hμ X).occImage_injective xs]
  exact (Cardinal.mk_set_le _).trans (A.mk_occurrence_le (E.sub hμ) X)

theorem DEq.symm {hμ : μ ∈ E.R} {hν : ν ∈ E.R} {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)} {xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)}
    {ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)} (h : E.DEq hμ hν X Y xs ys) :
    E.DEq hν hμ Y X ys xs :=
  SCmp.symm h

theorem DEq.trans {hμ : μ ∈ E.R} {hν : ν ∈ E.R} {hρ : ρ ∈ E.R} {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)} {Z : A.Object ρ (E.sub hρ)}
    {xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)}
    {ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)}
    {zs : α → Occurrence K S (A.asSystem (E.sub hρ) Z)} (h₁ : E.DEq hμ hν X Y xs ys)
    (h₂ : E.DEq hν hρ Y Z ys zs) : E.DEq hμ hρ X Z xs zs :=
  SCmp.trans h₁ h₂

theorem DEq.of_isEmpty [IsEmpty α] (hμ : μ ∈ E.R) (hν : ν ∈ E.R) (X : A.Object μ (E.sub hμ))
    (Y : A.Object ν (E.sub hν)) (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X))
    (ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)) : E.DEq hμ hν X Y xs ys := by
  have h0 : ∀ τ : Cardinal.{u},
      A.Theta #(Set.range (fun a => (E.liftArrow hμ X).occImage (xs a))) ≤ A.Theta τ := by
    intro τ
    refine A.Theta_mono ?_
    exact Cardinal.mk_range_le.trans ((Cardinal.mk_eq_zero α).le.trans zero_le)
  rcases le_total (E.up μ) (E.up ν) with h | h
  · exact ⟨E.up μ, E.up_mem μ hμ, (h0 μ).trans (E.Theta_up μ hμ), le_rfl, h,
      Cmp.of_isEmpty _ le_rfl h _ _⟩
  · exact ⟨E.up ν, E.up_mem ν hν, (h0 ν).trans (E.Theta_up ν hν), h, le_rfl,
      Cmp.of_isEmpty _ h le_rfl _ _⟩

/-- Arrows preserve the diagrams of lists bounded at both levels. -/
theorem DEq.of_arrow (hμ : μ ∈ E.R) (hν : ν ∈ E.R) {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)}
    (f : SystemArrow K S (A.asSystem (E.sub hμ) X) (A.asSystem (E.sub hν) Y))
    (hf : A.permitted X Y f) (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X))
    (hαμ : #α < μ) (hαν : #α < ν) : E.DEq hμ hν X Y xs (fun a => f.occImage (xs a)) :=
  (E.DEq_iff_scmp hμ hν (Cardinal.mk_range_le.trans_lt hαμ)
    (Cardinal.mk_range_le.trans_lt hαν)).mpr
    (SCmp.of_arrow f hf xs (E.Theta_lt hμ (Cardinal.mk_range_le.trans_lt hαμ)).le)

theorem DEq.reindex {hμ : μ ∈ E.R} {hν : ν ∈ E.R} {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)} {xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)}
    {ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)} (h : E.DEq hμ hν X Y xs ys)
    {β : Type u} (r : β → α) : E.DEq hμ hν X Y (fun b => xs (r b)) (fun b => ys (r b)) :=
  SCmp.reindex h r

/-- **Homogeneity** (Definition 5.2(3)): at a receiving level, two bounded lists have equal
diagrams exactly when an arrow that is bijective at every vertex carries one to the other. -/
theorem DEq_iff_iso (hμ : μ ∈ E.R) {X Y : A.Object μ (E.sub hμ)}
    (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X))
    (ys : α → Occurrence K S (A.asSystem (E.sub hμ) Y)) (hα : #α < μ) :
    E.DEq hμ hμ X Y xs ys ↔
      ∃ f : SystemArrow K S (A.asSystem (E.sub hμ) X) (A.asSystem (E.sub hμ) Y),
        (A.permitted X Y f ∧ ∀ v, Function.Bijective (f.onVertex v)) ∧
        ∀ a, ys a = f.occImage (xs a) := by
  have hx : #(Set.range xs) < μ := Cardinal.mk_range_le.trans_lt hα
  have hy : #(Set.range ys) < μ := Cardinal.mk_range_le.trans_lt hα
  refine ⟨fun h => ?_, ?_⟩
  · have hs : A.SCmp X Y xs ys := (E.DEq_iff_scmp hμ hμ hx hy).mp h
    let M₀ : Set (Occurrence K S (A.asSystem (E.sub hμ) X) ×
        Occurrence K S (A.asSystem (E.sub hμ) Y)) := Set.range (fun a => (xs a, ys a))
    have hM₀ : A.Match X Y M₀ := by
      refine ⟨Cardinal.mk_range_le.trans_lt hα, ?_⟩
      choose sec hsec using fun p : M₀ => p.property
      have c : A.SCmp X Y (fun p : M₀ => xs (sec p)) (fun p : M₀ => ys (sec p)) :=
        hs.reindex sec
      have e1 : (fun p : M₀ => xs (sec p)) = fun p : M₀ => p.val.1 :=
        funext fun p => congrArg Prod.fst (hsec p)
      have e2 : (fun p : M₀ => ys (sec p)) = fun p : M₀ => p.val.2 :=
        funext fun p => congrArg Prod.snd (hsec p)
      rw [e1, e2] at c
      exact c
    obtain ⟨F, hF, hbij, hmatch⟩ := exists_iso_of_match (E.cof μ hμ) (E.mid μ hμ) hM₀
    exact ⟨F, ⟨hF, hbij⟩, fun a => (hmatch (xs a, ys a) ⟨a, rfl⟩).symm⟩
  · rintro ⟨f, ⟨hf, -⟩, hfy⟩
    obtain rfl : ys = fun a => f.occImage (xs a) := funext hfy
    exact DEq.of_arrow E hμ hμ f hf xs hα hα

/-- **The number of diagrams at a fixed arity is bounded independently of the level**
(Definition 5.2(3)): the lists are moved by arrows to one input level above the orbit
threshold. -/
theorem count_bound (α : Type u) :
    ∃ B : Cardinal.{u}, ∀ {ι : Type u} (μ : ι → Cardinal.{u}) (hμ : ∀ i, μ i ∈ E.R)
      (X : ∀ i, A.Object (μ i) (E.sub (hμ i)))
      (xs : ∀ i, α → Occurrence K S (A.asSystem (E.sub (hμ i)) (X i))),
      (∀ i, #α < μ i) →
      (∀ i j, i ≠ j → ¬ E.DEq (hμ i) (hμ j) (X i) (X j) (xs i) (xs j)) → #ι ≤ B := by
  obtain ⟨b, B, hB⟩ := A.orb α
  refine ⟨B, fun {ι} μ hμ X xs hα hdist => ?_⟩
  obtain ⟨lam, hlam, hlamE⟩ := A.eligible_unbounded (b ⊔ A.Theta #α ⊔ ⨆ i, μ i)
  have hμlam : ∀ i, μ i ≤ lam := fun i =>
    (le_ciSup (f := μ) bddAbove_of_small i).trans (le_sup_right.trans hlam)
  have hΘlam : A.Theta #α ≤ lam := (le_sup_right.trans le_sup_left).trans hlam
  choose Z u hu using fun i => A.exists_up (E.sub (hμ i)) hlamE (hμlam i) (X i)
  refine hB hlamE ((le_sup_left.trans le_sup_left).trans hlam) Z
    (fun i a => (u i).occImage (xs i a)) ?_
  rintro i j hij ⟨f, hf, hfz⟩
  apply hdist i j hij
  have wi : ∀ i, #(Set.range (xs i)) < μ i := fun i => Cardinal.mk_range_le.trans_lt (hα i)
  rw [E.DEq_iff_scmp (hμ i) (hμ j) (wi i) (wi j)]
  have s1 : ∀ i, A.SCmp (X i) (Z i) (xs i) (fun a => (u i).occImage (xs i a)) := fun i =>
    SCmp.of_arrow (u i) (hu i) (xs i) (E.Theta_lt (hμ i) (wi i)).le
  have s2 : A.SCmp (Z i) (Z j) (fun a => (u i).occImage (xs i a))
      (fun a => f.occImage ((u i).occImage (xs i a))) :=
    SCmp.of_arrow f hf _ ((A.Theta_mono Cardinal.mk_range_le).trans hΘlam)
  have e : (fun a => f.occImage ((u i).occImage (xs i a))) = fun a => (u j).occImage (xs j a) :=
    funext fun a => (hfz a).symm
  rw [e] at s2
  exact (s1 i).trans (s2.trans (s1 j).symm)

end DEqLemmas

/-- **The working scheme of the first route** on the receiving levels: the objects and arrows
of the input scheme, structural isomorphisms the arrows that are bijective at every vertex, and
the stabilized diagrams. -/
noncomputable def scheme (F : TermTemplate K S) : WorkingScheme K S where
  eligible := E.R
  eligible_unbounded := E.unbounded
  eligible_infinite := fun μ hμ => A.eligible_infinite μ (E.sub hμ)
  Object := fun μ hμ => A.Object μ (E.sub hμ)
  asSystem := fun {μ} hμ X => A.asSystem (E.sub hμ) X
  vertex_card := fun {μ} hμ X v => A.vertex_card (E.sub hμ) X v
  template := F
  permitted := fun {μ ν} {hμ} {hν} X Y f => A.permitted X Y f
  IsStructIso := fun {μ} {hμ} X Y f => A.permitted X Y f ∧ ∀ v, Function.Bijective (f.onVertex v)
  isStructIso_bijective := fun {μ} {hμ} X Y f h => h.2
  isStructIso_refl := fun {μ} {hμ} X => ⟨A.permitted_refl X, fun _ => Function.bijective_id⟩
  structural_iso := fun {μ} {hμ} X Y f h => h.1
  comp := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} f g hf hg => A.comp f g hf hg
  coherent := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} xy xz yz hxz hyz h =>
    A.coherent xy xz yz hxz hyz h
  DiagramEq := fun {α μ ν} {hμ} {hν} X Y xs ys => E.DEq hμ hν X Y xs ys
  diagram_refl := fun {α μ} {hμ} X xs => DEq.refl E hμ X xs
  diagram_symm := fun {α μ ν} {hμ} {hν} X Y xs ys h => DEq.symm E h
  diagram_trans := fun {α μ ν ρ} {hμ} {hν} {hρ} X Y Z xs ys zs h₁ h₂ => DEq.trans E h₁ h₂
  diagram_empty := fun {μ ν} {hμ} {hν} X Y => DEq.of_isEmpty E hμ hν X Y _ _
  diagram_preserved := fun {α μ ν} {hμ} {hν} X Y f hf xs hαμ hαν =>
    DEq.of_arrow E hμ hν f hf xs hαμ hαν
  diagram_reindex := fun {α β μ ν} {hμ} {hν} X Y e xs ys =>
    ⟨fun h => DEq.reindex E h e.symm, fun h => by
      have h' := DEq.reindex E h e
      simpa only [Equiv.symm_apply_apply] using h'⟩
  diagram_restrict := fun {α β μ ν} {hμ} {hν} X Y xs ys xs' ys' h =>
    ⟨DEq.reindex E h Sum.inl, DEq.reindex E h Sum.inr⟩
  diagram_iso := fun {α μ} {hμ} X Y xs ys hα => E.DEq_iff_iso hμ xs ys hα
  diagram_count_bound := fun α => E.count_bound α

/-- Mixed downward closure of the scheme of the first route is that of its input. -/
theorem scheme_mixedDownward (F : TermTemplate K S) : HasMixedDownward (E.scheme F) where
  downward := fun {_μ _ν} hμ hν X ι occ hνμ hι => A.down (E.sub hμ) (E.sub hν) X ι occ hνμ hι

end Receiving

end RouteScheme

end
end AEC
