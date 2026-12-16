/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.ACF.QuantifierElimination

/-! # Symbolic descriptions over algebraically closed fields -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.ACF
open Effective

noncomputable section

/-! ## Logical rules -/

@[effect] lemma sd_imp : Can (ALL (w : World) (Γ : Scene w) (p q : Prop),
    sd Γ p ⟶ₑ sd Γ q ⟶ₑ sd Γ (p → q)) := by
  eff_intro w Γ p q _ _
  acf_via ¬(p ∧ ¬q)
  · acf_eff
  · simp

@[effect] lemma sd_iff : Can (ALL (w : World) (Γ : Scene w) (p q : Prop),
    sd Γ p ⟶ₑ sd Γ q ⟶ₑ sd Γ (p ↔ q)) := by
  eff_intro w Γ p q _ _
  rw [iff_iff_implies_and_implies]
  acf_eff

@[effect] lemma sd_or : Can (ALL (w : World) (Γ : Scene w) (p q : Prop),
    sd Γ p ⟶ₑ sd Γ q ⟶ₑ sd Γ (p ∨ q)) := by
  eff_intro w Γ p q _ _
  rw [or_iff_not_imp_left]
  acf_eff

@[effect] lemma sd_ne : Can (ALL (w : World) (Γ : Scene w) (X : Type) (x y : X),
    sd Γ (x = y) ⟶ₑ sd Γ (x ≠ y)) := by
  unfold Ne
  acf_eff

@[effect 1200] lemma sd_forall_list : Can (ALL (w : World) (Γ : Scene w)
    (α : Type) [ERep α] (p : α → Prop), (INPUT x, sd Γ (p x)) ⟶ₑ
    INPUT l : List α, sd Γ (∀ x ∈ l, p x)) := by
  eff_intro w Γ α _ p _
  eff_apply can_list_induction α (fun l => sd Γ (∀ x ∈ l, p x))
  · simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]; acf_eff
  eff_intro x l _
  rw [List.forall_mem_cons]
  acf_eff

@[effect 1200] lemma sd_exists_list : Can (ALL (w : World) (Γ : Scene w)
    (α : Type) [ERep α] (p : α → Prop), (INPUT x, sd Γ (p x)) ⟶ₑ
    INPUT l : List α, sd Γ (∃ x ∈ l, p x)) := by
  eff_intro w Γ α _ p _ l
  acf_via ¬(∀ x ∈ l, ¬p x)
  · acf_eff
  · simp

@[effect 300] lemma sd_forall_finite : Can (ALL (w : World) (Γ : Scene w)
    (α : Type) [ERep α] (p : α → Prop), listAll α ⟶ₑ
    (INPUT x, sd Γ (p x)) ⟶ₑ sd Γ (∀ x, p x)) := by
  eff_intro w Γ α _ p h _
  eff_obtain l hl := h
  acf_via ∀ x ∈ l, p x
  · acf_eff
  · simp [hl]

@[effect 300] lemma sd_exists_finite : Can (ALL (w : World) (Γ : Scene w)
    (α : Type) [ERep α] (p : α → Prop), listAll α ⟶ₑ
    (INPUT x, sd Γ (p x)) ⟶ₑ sd Γ (∃ x, p x)) := by
  eff_intro w Γ α _ p _ _
  acf_via ¬(∀ x, ¬p x)
  · acf_eff
  · simp

lemma sd_exists_mem : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (s : Set X) (p : X → Prop), presentSub (w := w) s ⟶ₑ
    arity Γ ⟶ₑ sym Γ p ⟶ₑ sd Γ (∃ x ∈ s, p x)) := by
  eff_intro w Γ X _ s p h _ _
  eff_obtain n (hn) := h
  eff_obtain f hf := hn eff_snd
  rw [← hf, Set.exists_range_iff]
  eff_apply Logic.sd_exists_tuple
  all_goals acf_eff

@[effect 100] lemma sd_exists : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop), present w X ⟶ₑ
    arity Γ ⟶ₑ sym Γ p ⟶ₑ sd Γ (∃ x, p x)) := by
  eff_intro w Γ X _ p h hΓ hp
  acf_via ∃ x ∈ Set.univ, p x
  · eff_apply sd_exists_mem
    · eff_apply h
    · eff_apply hΓ
    · eff_apply hp
  · simp

lemma sd_forall_mem : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (s : Set X) (p : X → Prop), presentSub (w := w) s ⟶ₑ
    arity Γ ⟶ₑ sym Γ p ⟶ₑ sd Γ (∀ x ∈ s, p x)) := by
  eff_intro w Γ X _ s p _ _ _
  acf_via ¬(∃ x ∈ s, ¬p x)
  · eff_apply Logic.sd_not
    eff_apply sd_exists_mem
    all_goals acf_eff
  · simp

@[effect 100] lemma sd_forall : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop), present w X ⟶ₑ
    arity Γ ⟶ₑ sym Γ p ⟶ₑ sd Γ (∀ x, p x)) := by
  eff_intro w Γ X _ p _ _ _
  acf_via ¬(∃ x, ¬p x)
  · acf_eff
  · simp

section

/-- Effective symbolic map across all scenes. -/
def mapper (w : World) {X Y : Type} [SRep w X] [SRep w Y] (f : X → Y) :=
  ALL (Γ : Scene w) (x : X), arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ (f x)

lemma present_params : Can (ALL (w : World) (X : Type) [SRep w X] (s : Set X)
    (α : Type) [ERep α] (f : (α → w.K) → X) (_ : Set.range f = s),
    finData α ⟶ₑ mapper w f ⟶ₑ presentSub (w := w) s) := by
  eff_intro w X _ s α _ f hs _ _
  eff_obtain n e := can_equiv_fin α
  · eff
  eff_use n
  eff_split
  · eff
  eff_use fun x => f (fun i => x (e.symm i))
  eff_split
  · acf_eff
  · rw [← hs]
    ext
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => x (e i), by simp⟩

lemma present_image : Can (ALL (w : World) (X Y : Type) [SRep w X] [SRep w Y]
    (s : Set X) (f : X → Y),
    presentSub (w := w) s ⟶ₑ mapper w f ⟶ₑ presentSub (w := w) (f '' s)) := by
  eff_intro w X Y _ _ s f h _
  eff_obtain n (hn) := h
  eff_obtain g hg := hn eff_snd
  rw [← hg]
  eff_use n
  eff_split
  · eff
  eff_use fun x => f (g x)
  eff_split
  · acf_eff
  · exact Set.range_comp ..

lemma present_surj : Can (ALL (w : World) (X Y : Type) [SRep w X] [SRep w Y]
    (f : X → Y) (_ : Function.Surjective f),
    present w X ⟶ₑ mapper w f ⟶ₑ present w Y) := by
  eff_intro w X Y _ _ f hf _ _
  unfold present
  rw [← Set.image_univ_of_surjective hf]
  eff_apply present_image
  all_goals acf_eff

@[effect 0] lemma sd_nat : Can (ALL (w : World) (Γ : Scene w), INPUT n : ℕ, sd Γ n) := by
  eff_intro w Γ n
  acf_rep
  eff

@[effect 0] lemma sd_int : Can (ALL (w : World) (Γ : Scene w), INPUT n : ℤ, sd Γ n) := by
  eff_intro w Γ n
  acf_rep
  eff

@[effect] lemma sd_unit : Can (ALL (w : World) (Γ : Scene w) (x : Unit), sd Γ x) := by
  eff_intro w Γ x
  acf_rep
  eff

@[effect] lemma sd_sub_mk : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop) (x : X) (h : p x),
    sd Γ x ⟶ₑ sd Γ (⟨x,h⟩ : Subtype p)) := by
  eff_intro w Γ X _ p x h _
  eff_change sd Γ x
  acf_eff

@[effect] lemma sd_sub_val : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop) (x : Subtype p),
    sd Γ x ⟶ₑ sd Γ x.val) := by
  eff_intro w Γ X _ p x _
  eff_change sd Γ x
  acf_eff

@[effect] lemma sd_pair : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X) (y : Y),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (x,y)) := by
  eff_intro w Γ X Y _ _ x y _ _
  acf_rep
  acf_eff

@[effect] lemma sd_fst : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X × Y), sd Γ x ⟶ₑ sd Γ x.1) := by
  eff_intro w Γ X Y _ _ x h
  acf_rep at h
  acf_eff

@[effect] lemma sd_snd : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X × Y), sd Γ x ⟶ₑ sd Γ x.2) := by
  eff_intro w Γ X Y _ _ x h
  acf_rep at h
  acf_eff

@[effect] lemma present_elem : Can (ALL w : World, present w w.K) := by
  eff_intro w
  eff_apply present_params w _ _ Unit (fun x => x ())
    (by rw [Set.range_eq_univ]; exact fun x => ⟨fun _ => x, rfl⟩)
  all_goals acf_eff

@[effect] lemma present_unit : Can (ALL w : World, present w Unit) := by
  eff_intro w
  eff_apply present_surj w w.K Unit (fun _ => ()) (fun _ => ⟨0, rfl⟩)
  all_goals acf_eff

@[effect] lemma presentSub_prod : Can (ALL (w : World) (X Y : Type)
    [SRep w X] [SRep w Y] (s : Set X) (t : Set Y),
    presentSub (w := w) s ⟶ₑ presentSub (w := w) t ⟶ₑ presentSub (w := w) (s ×ˢ t)) := by
  eff_intro w X Y _ _ s t h k
  eff_obtain n (hn) := h
  eff_obtain f hf := hn eff_snd
  eff_obtain m (hm) := k
  eff_obtain g hg := hm eff_snd
  eff_apply present_params w (X × Y) _ (Fin n ⊕ Fin m)
    (fun x => (f (fun i => x (.inl i)), g (fun j => x (.inr j))))
  · rw [← hf, ← hg]
    exact Set.ext fun _ => ⟨by rintro ⟨x, rfl⟩; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨Sum.elim x y, Prod.ext hx hy⟩⟩
  all_goals acf_eff

@[effect] lemma present_prod : Can (ALL (w : World) (X Y : Type)
    [SRep w X] [SRep w Y], present w X ⟶ₑ present w Y ⟶ₑ present w (X × Y)) := by
  eff_intro w X Y _ _ _ _
  unfold present
  rw [← Set.univ_prod_univ]
  acf_eff

@[effect] lemma presentSub_pi : Can (ALL (w : World) (I X : Type)
    [ERep I] [SRep w X] (s : Set X),
    finData I ⟶ₑ presentSub (w := w) s ⟶ₑ
    presentSub (w := w) {x : I → X | ∀ i, x i ∈ s}) := by
  eff_intro w I X _ _ s _ h
  eff_obtain n (hn) := h
  eff_obtain f hf := hn eff_snd
  eff_apply present_params w _ _ (I × Fin n) (fun x i => f (fun j => x (i, j)))
  · rw [← hf]; ext y
    constructor
    · rintro ⟨x, rfl⟩ i
      exact ⟨_, rfl⟩
    · intro hy
      choose x hx using hy
      exact ⟨Function.uncurry x, funext hx⟩
  all_goals acf_eff

@[effect] lemma present_pi : Can (ALL (w : World) (I X : Type)
    [ERep I] [SRep w X], finData I ⟶ₑ present w X ⟶ₑ present w (I → X)) := by
  eff_intro w I X _ _ _ _
  unfold present
  rw [show (Set.univ : Set (I → X)) = {x | ∀ i, x i ∈ Set.univ} by simp]
  acf_eff

end

@[effect] lemma equality_prop : Can (ALL w : World, equality w Prop) := by
  eff_intro w Γ p q _ _ _
  rw [eq_iff_iff]
  acf_eff

@[effect] lemma equality_unit : Can (ALL w : World, equality w Unit) := by
  eff_intro w Γ x y _ _ _
  acf_via True
  · acf_eff
  · simp

@[effect] lemma equality_nat : Can (ALL w : World, equality w ℕ) := by
  eff_intro w Γ x y _ h k
  acf_rep at h
  acf_rep at k
  acf_eff

@[effect] lemma equality_prod : Can (ALL (w : World) (X Y : Type)
    [SRep w X] [SRep w Y], equality w X ⟶ₑ equality w Y ⟶ₑ equality w (X × Y)) := by
  eff_intro w X Y _ _ _ _ Γ x y _ _ _
  rw [Prod.ext_iff]
  acf_eff

@[effect] lemma equality_pi : Can (ALL (w : World) (I X : Type)
    [ERep I] [SRep w X], listAll I ⟶ₑ equality w X ⟶ₑ equality w (I → X)) := by
  eff_intro w I X _ _ _ _ Γ x y _ _ _
  rw [funext_iff]
  acf_eff

@[effect 200] lemma sd_ite_static : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X], INPUT p : Prop, ALL [Decidable p] (x y : X),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (if p then x else y)) := by
  eff_intro w Γ X _ p _ x y _ _
  eff_cases h : p
  · eff
  · rw [ite_eq_left h]
    eff
  · rw [ite_eq_right h]
    eff

@[effect] lemma branch_prop : Can (ALL w : World, branch w Prop) := by
  eff_intro w Γ p _ x y _ _ _ _
  acf_via (p ∧ x) ∨ (¬p ∧ y)
  · acf_eff
  · by_cases h : p <;> simp [h]

@[effect] lemma branch_elem : Can (ALL w : World, branch w w.K) := by
  eff_intro w Γ p _ x y _ _ _ _
  eff_apply Logic.identify
  · eff
  eff_intro δ z _ _
  acf_via (p ∧ x = z) ∨ (¬p ∧ y = z)
  · acf_eff
  · by_cases h : p <;> simp [h]

@[effect] lemma branch_unit : Can (ALL w : World, branch w Unit) := by
  eff_intro w Γ p _ x y _ _ _ _
  acf_eff

@[effect] lemma branch_prod : Can (ALL (w : World) (X Y : Type)
    [SRep w X] [SRep w Y], branch w X ⟶ₑ branch w Y ⟶ₑ branch w (X × Y)) := by
  eff_intro w X Y _ _ _ _ Γ p _ x y _ _ _ _
  acf_via ((if p then x.1 else y.1), (if p then x.2 else y.2))
  · acf_eff
  · split <;> rfl

@[effect] lemma branch_pi : Can (ALL (w : World) (I X : Type)
    [ERep I] [SRep w X], branch w X ⟶ₑ branch w (I → X)) := by
  eff_intro w I X _ _ _ Γ p _ x y _ _ _ _
  acf_via fun i => if p then x i else y i
  · acf_eff
  · funext i; split <;> rfl

@[effect] lemma branch_set : Can (ALL (w : World) (X : Type)
    [SRep w X], branch w (Set X)) := by
  eff_intro w X _ Γ p _ s t _ _ _ _
  acf_via {x | if p then x ∈ s else x ∈ t}
  · acf_eff
  · ext; by_cases h : p <;> simp [h]

@[effect 1200] lemma sd_exists_lt : Can (ALL (w : World) (Γ : Scene w)
    (p : ℕ → Prop), (INPUT i, sd Γ (p i)) ⟶ₑ
    INPUT n, sd Γ (∃ i, i < n ∧ p i)) := by
  eff_intro w Γ p _ n
  acf_via ∃ i ∈ List.range n, p i
  · acf_eff
  · simp

@[effect 1200] lemma sd_exists_le : Can (ALL (w : World) (Γ : Scene w)
    (p : ℕ → Prop), (INPUT i, sd Γ (p i)) ⟶ₑ
    INPUT n, sd Γ (∃ i, i ≤ n ∧ p i)) := by
  eff_intro w Γ p _ n
  acf_via ∃ i ∈ List.range (n+1), p i
  · acf_eff
  · simp

@[effect 1200] lemma sd_forall_lt : Can (ALL (w : World) (Γ : Scene w)
    (p : ℕ → Prop), (INPUT i, sd Γ (p i)) ⟶ₑ
    INPUT n, sd Γ (∀ i, i < n → p i)) := by
  eff_intro w Γ p _ n
  acf_via ∀ i ∈ List.range n, p i
  · acf_eff
  · simp

@[effect 1200] lemma sd_forall_le : Can (ALL (w : World) (Γ : Scene w)
    (p : ℕ → Prop), (INPUT i, sd Γ (p i)) ⟶ₑ
    INPUT n, sd Γ (∀ i, i ≤ n → p i)) := by
  eff_intro w Γ p _ n
  acf_via ∀ i ∈ List.range (n+1), p i
  · acf_eff
  · simp

/-!
## Usage notes

* Most users need a `[ACF.Logic]` parameter to the whole lemma.
* Use `acf_eff` to automate. This extends `eff`; same caveats as in
  Eff.Tactic (closed terms, outer vs inner scope, etc.).
* Add `@[effect]` rules (not acf-specific attribute).
  For operations on represented objects, a rule concludes `sd Γ ...`,
  with static inputs as `INPUT` and symbolic ones as `ALL` plus
  arrows from `sd Γ ...`. Usually assume arity (`arity Γ`),
  and `finData` for finite index sets. Lean's `ℕ`, `ℤ` have static
  representations but automation distinguishes `sd` and `getE`:
  it knows `getE` suffices for `sd` but won't automatically go back.
* Don't give a rule stripping arity: arity is needed for quantifier
  steps, for example. Conversely, use `desc` or `describe` in top-level
  goals; those have no scene parameter.
* Tactics:
  * `acf_rep` or `acf_rep at h` unfolds symbolic representation.
    Necessary e.g. to construct a description of a new type.
  * `acf_via y` like `eff_via`: for `sd Γ x`, via producing y then
    proving y = x.
* `sym Γ f`: ask that the function operate symbolically in this
  scene and all larger ones. The task unfolds with a binder for a
  scene extension δ. E.g., this can be used for quantification,
  where one works in a bigger context under a binder. To use a
  hypothesis of this form in the *same* scene or after multiple
  push steps, see `sym_prefix`. For predicates it's typically
  easiest to offer hypotheses as `sd Γ` on a Set.
* `mapper w f`: similar, everywhere. There is no weakening
  bookkeeping.
* Search at `sd` tasks:
  * locals (direct)
  * weakening local rule conclusions along pushes
  * effect rules positive priority
  * lambda intro (syntactic lambda with representation `SRep.pi`)
  * application (if representation permits, e.g. functions, matrices)
  * unfold abbreviation / reduce / user-specified `unfoldVal`
  * effect rules priority 0 (e.g., `getE` of a proposition
    implies `sd`)
  * generic eff fallbacks
* Weakening: local rules whose *conclusion* can prove a description
  at a prefix of the current scene (syntactic pushes) may still be
  used. Assumptions of such rules also need to be established as is,
  e.g. if the rule needs arity in the smaller scene, make sure it's
  available. Prefer systematic rules that work at any scene.
* To compute symbolic equality, make a lemma for `equality`.
  To quantify a type, give a `present` lemma (e.g. using
  `present_surj`). To use if-then-else with symbolic condition, give
  a `branch` lemma. For each kind, examples in this file.
* `Logic.identify`: if a field element x has the graph of its equality
  with a fresh variable definable, it's itself symbolically given.
-/

end
end OAI.NumberTheory.Transcendence.ACF
