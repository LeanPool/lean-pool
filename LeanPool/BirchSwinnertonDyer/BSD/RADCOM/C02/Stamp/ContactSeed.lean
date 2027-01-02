/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Shorten
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Scored
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Width.Hub

/-!
# Contact bids

Admissibility when prescribing *no surcharge* on one fixed singleton
card per type, with ordinary support within the markers. Key: marking
an arbitrary product amounts only to multiplying by the banner.
In each branch indexed by σ permute columns of the identical factors
to undo the row permutation. This isomorphism would be invalid if there
were also ordinary sites other than the two markers.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

namespace Wreath

variable (L) (g : ∀ t, Card K D (one t))

omit [CharZero K]

open scoped Classical in
/-- The layout morphism from the join of one-tag layouts to `L`. -/
def squash : Hom (Layout.join (fun i => one (L.tag i))) L where
  e := ⟨Sigma.fst, fun i => ⟨i, ()⟩, fun _ => rfl, fun _ => rfl⟩
  tag_map _ := rfl

open scoped Classical in
/-- The product of the tag cards over the positions of `L`, renamed along `squash`. -/
@[instance_reducible] def all : Card K D L :=
  D.rename (squash L) (D.pi (fun i => g (L.tag i)))

open scoped Classical in
/-- The column type of the card `g t`. -/
abbrev X := fun t => (g t).X

open scoped Classical in
lemma all_T (r : D.Let L) (x : L.Letters (X g)) :
    (all L g).mat r x = ∏ i, (g (L.tag i)).mat (fun _ => r i) (x i) := rfl

open scoped Classical in
lemma relabel₂ {A B : τ → Type} {C : Sort*} (f : ∀ t, A t → B t → C)
    (σ : Hom L L) (x : L.Letters A) (y : L.Letters B) (i : L.idx) :
    f _ (σ.relabel A x i) (σ.relabel B y i) = f _ (x (σ.e.symm i)) (y (σ.e.symm i)) := by
  simp only [Hom.relabel_apply]
  have h {a b} (e : a = b) (x : A a) (y : B a) :
      f b (cast (congrArg A e) x) (cast (congrArg B e) y) = f a x y := by
    subst b; rfl
  exact h (σ.symm.tag_map i) ..

open scoped Classical in
lemma perm_s (σ : Hom L L) (x) :
    (all L g).s (σ.relabel (X g) x) = (all L g).s x :=
  Fintype.sum_equiv σ.e.symm _ _ fun i =>
    relabel₂ L (fun t x (_ : X g t) => (g t).s x) σ x x i

open scoped Classical in
lemma perm_T (σ : Hom L L) (r x) :
    (all L g).mat (σ.relabel D.alpha r) (σ.relabel (X g) x) = (all L g).mat r x := by
  rw [all_T, all_T]
  exact Fintype.prod_equiv σ.e.symm _ _ fun i =>
    relabel₂ L (fun t r x => (g t).mat (fun _ => r) x) σ r x i

open scoped Classical in
lemma perm_rel (σ : Hom L L) (p x y) :
    (all L g).view.rel p (σ.relabel (X g) x) (σ.relabel (X g) y) ↔
      (all L g).view.rel p x y := by
  change (∀ i, _) ↔ ∀ i, (g (L.tag i)).view.rel p (x i) (y i)
  refine (forall_congr' (fun i => iff_of_eq (relabel₂ L
    (fun t => (g t).view.rel p) σ x y i))).trans ?_
  symm; exact σ.e.symm.surjective.forall

open scoped Classical in
lemma both_rel {a} (h : ∀ t, (g t).In {D.spot a}) (σ ρ : Hom L L) (p x y)
    (h' : (two 0 (D.spot a) _).rel p σ ρ) :
    (all L g).view.rel p (σ.symm.relabel (X g) x) (ρ.symm.relabel (X g) y) ↔
      (all L g).view.rel p x y := by
  by_cases hp : p = 0 ∨ p = D.spot a
  · cases (two_rel ..).mp h' hp
    exact perm_rel ..
  have allxy u v : (all L g).view.rel p u v := by
    intro i; by_contra he
    apply hp
    simpa using (h _ (show p ∈ _ from ⟨_,_,he⟩))
  exact iff_of_true (allxy _ _) (allxy _ _)

open scoped Classical in
/-- The permutation of letter and layout-morphism pairs that relabels letters by the inverse
morphism. -/
def f : Equiv.Perm (L.Letters (X g) × Hom L L) where
  toFun z := (z.2.symm.relabel (X g) z.1, z.2)
  invFun z := (z.2.relabel (X g) z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp

end Wreath

namespace Wreath

variable (S L) (g : ∀ t, Card K D (one t)) {a : ℝ}

open scoped Classical in
/-- The plain scroll of the constant family given by the card `all L g`. -/
@[instance_reducible] def scroll : Scroll S D := Scroll.plain (caged_const (all L g))

open scoped Classical in
lemma pile : (scroll S L g).pile = ∏ i, (caged_const (u := S.u) (g (L.tag i))).pile :=
  (Caged.pile_rename (caged_const _) (squash L)).trans (Caged.pile_pi _)

open scoped Classical in
lemma tag (h : ∀ t, (g t).In {D.spot a}) :
    ((scroll S L g).mul (Scroll.banner S D a (Hom L L))).Rel
      ((scroll S L g).tag a) := by
  refine ⟨.right _, Eventually.of_forall fun i => ⟨f L g, ?_, ?_, ?_, fun _ => rfl⟩⟩
  · rintro p ⟨x,σ⟩ ⟨y,ρ⟩
    change (_ ∧ (((Scroll.banner S D a (Hom L L)).card i).view.rel p σ ρ)) ↔ _
    rw [Scroll.banner_view]
    exact and_congr_left fun p => (both_rel L g h _ _ _ _ _ p).symm
  · rintro ⟨x,σ⟩
    exact (add_zero _).trans (perm_s L g _ _).symm
  · refine (forall_pack _).mpr fun r _ ⟨x,σ⟩ => ?_
    change (all L g).mat r x * 1 = (all L g).mat ((σ.relabel D.alpha).symm r) _
    have e (τ : Hom L L) (r : D.Let L) :
        (τ.relabel D.alpha).symm r = τ.symm.relabel D.alpha r := by
      rw [← Hom.relabel_symm]
    exact ((mul_one _).trans (perm_T ..).symm).trans
      (congrArg (fun q => (all L g).mat q _) (e σ r).symm)

variable {S}

open scoped Classical in
lemma floor (E : Hand s D) (ha : 0 < a) (h : ∀ t, (g t).In {D.spot a}) :
    E.floor a (scroll S L g).pile = E.price (scroll S L g).pile := by
  unfold Hand.floor
  have ht := (tag S L g h).pile
  change _ = ((scroll S L g).pile.tag a) at ht
  rw [← ht, Scroll.pile_mul, E.price_mul, Scroll.price_banner E ha, add_assoc,
    ← WithBot.coe_add]
  rw [show (scroll S L g).pile.rent a = a * Real.log (Nat.card (Hom L L)) from rfl,
    add_neg_cancel, WithBot.coe_zero, add_zero]

open scoped Classical in
lemma admissible (E : Hand s D) (ha : 0 < a) (h : ∀ t, (g t).In {D.spot a})
    (b : τ → Bid s D)
    (hp : ∀ t, (b t).pile = (caged_const (g t)).pile)
    (hv : ∀ t, E.price (b t).pile ≤ ↑(b t).val) :
    E.Admissible a (Set.range b) := by
  refine Hand.admissible_fin _ fun {n} t => ?_
  let L : Layout τ := ⟨Fin n,t⟩
  have p : (∏ i, (b (t i)).pile) = (scroll S L g).pile := by
    simp_rw [hp]
    exact (pile S L g).symm
  unfold Hand.Safe
  rw [Bid.pile_prod,p,floor _ _ _ ha h, ← p, E.price_prod, Bid.val_prod, WithBot.coe_sum]
  exact Finset.sum_le_sum fun _ _ => hv _

end Wreath

end OAI.NumberTheory.BSD.RADCOM.Stamp
