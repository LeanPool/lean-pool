/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section4.PlacedTesting

/-!
# Uniform testing of placed comparisons for an abstract natural diagram relation

Proposition 6.3 of `aec.tex` (line 2606) ports Proposition 4.8 to a fixed natural layout of a
working scheme. The proof of Proposition 4.8 in `Section4/PlacedTesting.lean` uses only four
properties of the natural diagram relation on lists of terms: it is reflected and preserved by
order embeddings of the index orders ("independent of the extension used", Definition 4.4) and
it passes to sublists and reindexings. This file runs the same argument (frozen data, layouts,
Lemma 4.7) for any relation with these properties (`NatRel`), so that it applies to the
natural diagrams of a natural presentation of a working scheme (Section 6).

Parameter queries are lists of terms over the base order; no cardinal bound is imposed on
them here, the relation itself carries whatever bound it needs.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- **A natural diagram relation** on lists of terms over linear orders: the relation is
reflected and preserved by order embeddings of the index orders, and passes to sublists and
reindexings. -/
structure NatRel (lab : Type u) (arity : lab → ℕ) : Type (u + 1) where
  /-- Two lists of terms have the same natural diagram. -/
  R : ∀ {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u},
    (γ → SupportTerm lab arity I) → (γ → SupportTerm lab arity I') → Prop
  /-- The relation is reflected by order embeddings. -/
  of_along : ∀ {X X' I I' : Type u} [LinearOrder X] [LinearOrder X'] [LinearOrder I]
    [LinearOrder I'] {γ : Type u} (t : γ → SupportTerm lab arity X)
    (s : γ → SupportTerm lab arity X') (e : X ↪o I) (e' : X' ↪o I'),
    R (fun a => SupportTerm.along e (t a)) (fun a => SupportTerm.along e' (s a)) → R t s
  /-- The relation is preserved by order embeddings. -/
  along : ∀ {X X' I I' : Type u} [LinearOrder X] [LinearOrder X'] [LinearOrder I]
    [LinearOrder I'] {γ : Type u} (t : γ → SupportTerm lab arity X)
    (s : γ → SupportTerm lab arity X') (e : X ↪o I) (e' : X' ↪o I'),
    R t s → R (fun a => SupportTerm.along e (t a)) (fun a => SupportTerm.along e' (s a))
  /-- The relation passes to sublists and reindexings. -/
  reindex : ∀ {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ γ' : Type u}
    (t : γ → SupportTerm lab arity I) (s : γ → SupportTerm lab arity I') (ι : γ' → γ),
    R t s → R (fun c => t (ι c)) (fun c => s (ι c))

namespace NatRel

variable {lab : Type u} {arity : lab → ℕ} (N : NatRel lab arity)

/-! ## Agreement on a set of positions -/

section Agree

/-- **Agreement on `X`.** The placements `P`, `P'` over `I` have the same natural diagram with
every list of parameters supported in `X`. For `X = Set.univ` this says that `P` and `P'`
have the same placed comparison over the layout. -/
def AgreeOn {I : Type u} [LinearOrder I] {α : Type u}
    (P P' : Placement lab arity I α) (X : Set I) : Prop :=
  ∀ ⦃β : Type u⦄ (par : β → SupportTerm lab arity I), (∀ b, termSupport (par b) ⊆ X) →
    N.R (P.joint par) (P'.joint par)

/-- **Proposition 4.8 / 6.3, as a property of `g`.** Over every well-order `I`, two placements
of a tuple of length at most an infinite `σ` whose natural diagrams agree over every set of
at most `g σ` positions of `I` have the same placed comparison over all of `I`. -/
def PlacedTester (g : Cardinal.{u} → Cardinal.{u}) : Prop :=
  ∀ ⦃I : Type u⦄ [LinearOrder I] [Nonempty I] [WellFoundedLT I] ⦃α : Type u⦄
    (σ : Cardinal.{u}), aleph0 ≤ σ → #α ≤ σ → ∀ P P' : Placement lab arity I α,
      (∀ X : Set I, #X ≤ g σ → N.AgreeOn P P' X) → N.AgreeOn P P' Set.univ

variable {N}

theorem PlacedTester.mono {g g' : Cardinal.{u} → Cardinal.{u}} (h : N.PlacedTester g)
    (hgg' : ∀ σ, g σ ≤ g' σ) : N.PlacedTester g' :=
  fun _ _ _ _ _ σ hσinf hα P P' hsmall =>
    h σ hσinf hα P P' fun X hX => hsmall X (hX.trans (hgg' σ))

variable {I I₁ I₂ : Type u} [LinearOrder I] [LinearOrder I₁] [LinearOrder I₂] {α α' : Type u}

theorem AgreeOn.mono {P P' : Placement lab arity I α} {X Y : Set I}
    (h : N.AgreeOn P P' X) (hYX : Y ⊆ X) : N.AgreeOn P P' Y :=
  fun _ par hpar => h par fun b => (hpar b).trans hYX

/-- Agreement is preserved by extending the orders of the two placements. -/
theorem AgreeOn.along {P₁ P₁' P₂ P₂' : Placement lab arity I α} {X : Set I}
    (hag : N.AgreeOn P₁ P₁' X) (h : P₁.J ↪o P₂.J) (h' : P₁'.J ↪o P₂'.J)
    (hf : ∀ i, h (P₁.f i) = P₂.f i) (hf' : ∀ i, h' (P₁'.f i) = P₂'.f i)
    (hz : ∀ a, SupportTerm.along h (P₁.z a) = P₂.z a)
    (hz' : ∀ a, SupportTerm.along h' (P₁'.z a) = P₂'.z a) :
    N.AgreeOn P₂ P₂' X := by
  intro β par hpar
  have h1 := N.along _ _ h h' (hag par hpar)
  have e1 : (fun c => SupportTerm.along h (P₁.joint par c)) = P₂.joint par := by
    funext c
    rcases c with a | b
    · exact hz a
    · exact SupportTerm.ext_of_label_eq rfl fun k => hf ((par b).pos k)
  have e2 : (fun c => SupportTerm.along h' (P₁'.joint par c)) = P₂'.joint par := by
    funext c
    rcases c with a | b
    · exact hz' a
    · exact SupportTerm.ext_of_label_eq rfl fun k => hf' ((par b).pos k)
  rw [e1, e2] at h1
  exact h1

/-- **Natural diagrams respect embeddings of configurations.** -/
theorem AgreeOn.of_base_change {P₁ P₁' : Placement lab arity I₁ α}
    {P₂ P₂' : Placement lab arity I₂ α} (hI : I₁ ↪o I₂) (h : P₁.J ↪o P₂.J)
    (h' : P₁'.J ↪o P₂'.J)
    (hf : ∀ i, h (P₁.f i) = P₂.f (hI i)) (hf' : ∀ i, h' (P₁'.f i) = P₂'.f (hI i))
    (hz : ∀ a, SupportTerm.along h (P₁.z a) = P₂.z a)
    (hz' : ∀ a, SupportTerm.along h' (P₁'.z a) = P₂'.z a)
    {X : Set I₁} (hag : N.AgreeOn P₂ P₂' (hI '' X)) : N.AgreeOn P₁ P₁' X := by
  intro β par hpar
  have h2 := hag (fun b => SupportTerm.along hI (par b)) (by
    rintro b _ ⟨k, rfl⟩
    exact ⟨(par b).pos k, hpar b (Set.mem_range_self k), rfl⟩)
  have e1 : P₂.joint (fun b => SupportTerm.along hI (par b)) =
      fun c => SupportTerm.along h (P₁.joint par c) := by
    funext c
    rcases c with a | b
    · exact (hz a).symm
    · exact SupportTerm.ext_of_label_eq rfl fun k => (hf ((par b).pos k)).symm
  have e2 : P₂'.joint (fun b => SupportTerm.along hI (par b)) =
      fun c => SupportTerm.along h' (P₁'.joint par c) := by
    funext c
    rcases c with a | b
    · exact (hz' a).symm
    · exact SupportTerm.ext_of_label_eq rfl fun k => (hf' ((par b).pos k)).symm
  rw [e1, e2] at h2
  exact N.of_along _ _ h h' h2

/-- Agreement passes to sublists and reindexings of the placed tuples. -/
theorem AgreeOn.reindex {P P' : Placement lab arity I α}
    {X : Set I} (h : N.AgreeOn P P' X) (ε : α' → α) :
    N.AgreeOn (P.reindex ε) (P'.reindex ε) X := by
  intro β par hpar
  rw [Placement.reindex_joint, Placement.reindex_joint]
  exact N.reindex _ _ (Sum.map ε id) (h par hpar)

end Agree

/-! ## The witnesses of Lemma 4.7 and the testing bound -/

section Bound

variable {σ : Cardinal.{u}}

/-- The class of ordinal vectors of Proposition 4.8: the slot lengths of the configurations
with frozen data `F` in which the two placed comparisons are unequal. -/
def badVector (F : FrozenData lab arity σ) (v : LowerSet ↥F.T → Ordinal.{u}) : Prop :=
  ∃ W : Layout F v, ¬ N.AgreeOn W.plc W.plc' Set.univ

/-- **Lemma 4.7 on the unequal configurations.** -/
theorem exists_frozenBound (F : FrozenData lab arity σ) :
    ∃ κ : Cardinal.{u}, ∀ w, N.badVector F w →
      ∃ v, (∀ c, v c ≤ w c) ∧
        ∃ W : Layout F v, ¬ N.AgreeOn W.plc W.plc' Set.univ ∧ #W.I ≤ κ := by
  obtain ⟨ι, v, hv, hdom⟩ := type_u_witness_set (N.badVector F)
  choose W hW using hv
  refine ⟨⨆ i, #(W i).I, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := hdom w hw
  exact ⟨v i, hi, W i, hW i, le_ciSup (f := fun i => #(W i).I) Cardinal.bddAbove_of_small i⟩

/-- A bound on the base orders of the witnesses for the frozen data `F`. -/
noncomputable def frozenBound (F : FrozenData lab arity σ) : Cardinal.{u} :=
  Classical.choose (N.exists_frozenBound F)

theorem frozenBound_spec (F : FrozenData lab arity σ) (w : LowerSet ↥F.T → Ordinal.{u})
    (hw : N.badVector F w) :
    ∃ v, (∀ c, v c ≤ w c) ∧
      ∃ W : Layout F v, ¬ N.AgreeOn W.plc W.plc' Set.univ ∧ #W.I ≤ N.frozenBound F :=
  Classical.choose_spec (N.exists_frozenBound F) w hw

/-- The bound over the set of frozen data of tuples of length at most `σ`. -/
noncomputable def frozenBoundAt (σ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ F : FrozenData lab arity σ, N.frozenBound F

theorem frozenBound_le_frozenBoundAt (F : FrozenData lab arity σ) :
    N.frozenBound F ≤ N.frozenBoundAt σ :=
  le_ciSup (f := fun F : FrozenData lab arity σ => N.frozenBound F)
    Cardinal.bddAbove_of_small F

/-- **The testing bound `g(σ)`**, increased to an infinite nondecreasing function. -/
noncomputable def placedTestBound (σ : Cardinal.{u}) : Cardinal.{u} :=
  sSup (N.frozenBoundAt '' Set.Iic σ) ⊔ aleph0

theorem placedTestBound_mono {σ τ : Cardinal.{u}} (h : σ ≤ τ) :
    N.placedTestBound σ ≤ N.placedTestBound τ :=
  sup_le_sup_right (csSup_le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
    ⟨_, Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl)⟩
    (Set.image_mono (Set.Iic_subset_Iic.mpr h))) _

theorem aleph0_le_placedTestBound (σ : Cardinal.{u}) : aleph0 ≤ N.placedTestBound σ :=
  le_sup_right

theorem frozenBoundAt_le_placedTestBound (σ : Cardinal.{u}) :
    N.frozenBoundAt σ ≤ N.placedTestBound σ :=
  (le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
    (Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl))).trans le_sup_left

end Bound

/-! ## Uniform testing -/

section Testing

variable {N} {I : Type u} [LinearOrder I] [Nonempty I] {L : Type u} [LinearOrder L]
  {α : Type u} {σ : Cardinal.{u}} [WellFoundedLT I]

/-- **Uniform testing for fixed frozen data.** -/
theorem exists_small_disagreement_of_frozen (F : FrozenData lab arity σ) (e : I ↪o L)
    (ιT : ↥F.T ↪o L) (hbase : ∀ t, ιT t ∈ Set.range e ↔ t ∈ F.base)
    (hbad : ¬ N.AgreeOn ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.z a) } :
        Placement lab arity I ↥F.A)
      { J := L, f := e, z := fun a => SupportTerm.along ιT (F.z' a) } Set.univ) :
    ∃ X : Set I, #X ≤ N.frozenBound F ∧
      ¬ N.AgreeOn ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.z a) } :
          Placement lab arity I ↥F.A)
        { J := L, f := e, z := fun a => SupportTerm.along ιT (F.z' a) } X := by
  classical
  let L' : Set L := Set.range ιT ∪ Set.range e
  let incl : ↥L' ↪o L := OrderEmbedding.subtype (· ∈ L')
  let e' : I ↪o ↥L' :=
    OrderEmbedding.ofMapLEIff (fun i => (⟨e i, Or.inr ⟨i, rfl⟩⟩ : ↥L')) fun a b => e.le_iff_le
  let ιT' : ↥F.T ↪o ↥L' :=
    OrderEmbedding.ofMapLEIff (fun t => (⟨ιT t, Or.inl ⟨t, rfl⟩⟩ : ↥L')) fun a b => ιT.le_iff_le
  let W₀ : Layout F (fun c => Ordinal.type
      (α := {i : I // e' i ∉ Set.range ιT' ∧ OrderAmalgam.cut ιT' (e' i) = c}) (· < ·)) :=
    { I := I
      L := ↥L'
      e := e'
      ιT := ιT'
      cover := by
        rintro ⟨x, ⟨t, rfl⟩ | ⟨i, rfl⟩⟩
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      base_iff := by
        intro t
        rw [← hbase t]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, congrArg Subtype.val hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨i, Subtype.ext hi⟩
      comp := fun c => nonempty_orderIso_toType _ }
  have hW₀ : ¬ N.AgreeOn W₀.plc W₀.plc' Set.univ := by
    intro hag
    exact hbad (hag.along incl incl (fun i => rfl) (fun i => rfl) (fun a => rfl) (fun a => rfl))
  obtain ⟨v, hvw, W, hWbad, hWcard⟩ := N.frozenBound_spec F _ ⟨W₀, hW₀⟩
  obtain ⟨hI, hL, hcomm, hT⟩ := W.exists_embedding W₀ hvw
  refine ⟨Set.range hI, mk_range_le.trans hWcard, fun hag => hWbad ?_⟩
  refine AgreeOn.of_base_change hI (hL.trans incl) (hL.trans incl) ?_ ?_ ?_ ?_
    (X := Set.univ) (by rwa [Set.image_univ])
  · intro i
    change incl (hL (W.e i)) = e (hI i)
    rw [hcomm]
    rfl
  · intro i
    change incl (hL (W.e i)) = e (hI i)
    rw [hcomm]
    rfl
  · intro a
    refine SupportTerm.ext_of_label_eq rfl fun k => ?_
    change incl (hL (W.ιT ((F.z a).pos k))) = ιT ((F.z a).pos k)
    rw [hT]
    rfl
  · intro a
    refine SupportTerm.ext_of_label_eq rfl fun k => ?_
    change incl (hL (W.ιT ((F.z' a).pos k))) = ιT ((F.z' a).pos k)
    rw [hT]
    rfl

/-- **Uniform testing over a common order.** -/
theorem exists_small_disagreement (hσinf : aleph0 ≤ σ) (hα : #α ≤ σ)
    (e : I ↪o L) (z z' : α → SupportTerm lab arity L)
    (hbad : ¬ N.AgreeOn ({ J := L, f := e, z := z } : Placement lab arity I α)
      { J := L, f := e, z := z' } Set.univ) :
    ∃ X : Set I, #X ≤ N.frozenBoundAt σ ∧
      ¬ N.AgreeOn ({ J := L, f := e, z := z } : Placement lab arity I α)
        { J := L, f := e, z := z' } X := by
  obtain ⟨F, ιT, ε, hbase, hzF, hzF'⟩ := exists_frozenData hσinf hα e z z'
  have hQbad : ¬ N.AgreeOn ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.z a) } :
        Placement lab arity I ↥F.A)
      { J := L, f := e, z := fun a => SupportTerm.along ιT (F.z' a) } Set.univ := by
    intro hag
    have h := hag.reindex ε
    have e1 : (fun a => SupportTerm.along ιT (F.z (ε a))) = z := funext hzF
    have e2 : (fun a => SupportTerm.along ιT (F.z' (ε a))) = z' := funext hzF'
    simp only [Placement.reindex, e1, e2] at h
    exact hbad h
  obtain ⟨X, hXcard, hXbad⟩ := exists_small_disagreement_of_frozen F e ιT hbase hQbad
  refine ⟨X, hXcard.trans (N.frozenBound_le_frozenBoundAt F), fun hag => hXbad ?_⟩
  have h := hag.reindex ε.symm
  have e1 : (fun a => z (ε.symm a)) = fun a => SupportTerm.along ιT (F.z a) := by
    funext a
    rw [← hzF, Equiv.apply_symm_apply]
  have e2 : (fun a => z' (ε.symm a)) = fun a => SupportTerm.along ιT (F.z' a) := by
    funext a
    rw [← hzF', Equiv.apply_symm_apply]
  simp only [Placement.reindex, e1, e2] at h
  exact h

variable (N) in
/-- **Proposition 4.8 for an abstract natural diagram relation.** There is a nondecreasing
infinite cardinal function `g`, independent of the base order, which is a placed tester. -/
theorem exists_placedTester :
    ∃ g : Cardinal.{u} → Cardinal.{u},
      (∀ σ τ, σ ≤ τ → g σ ≤ g τ) ∧ (∀ σ, aleph0 ≤ g σ) ∧ N.PlacedTester g := by
  refine ⟨N.placedTestBound, fun σ τ h => N.placedTestBound_mono h,
    N.aleph0_le_placedTestBound, ?_⟩
  intro I _ _ _ α σ hσinf hα P P' hsmall
  by_contra hbad
  obtain ⟨L, linL, F, H, hFH⟩ := exists_linearOrder_amalgam P.f P'.f
  let leftPlacement : Placement lab arity I α :=
    { J := L, f := P.f.trans F, z := fun a => SupportTerm.along F (P.z a) }
  let rightPlacement : Placement lab arity I α :=
    { J := L, f := P.f.trans F, z := fun a => SupportTerm.along H (P'.z a) }
  have hQbad : ¬ N.AgreeOn leftPlacement rightPlacement Set.univ := by
    intro hag
    refine hbad (AgreeOn.of_base_change (OrderIso.refl I).toOrderEmbedding F H
      (fun i => rfl) (fun i => (hFH i).symm) (fun a => rfl) (fun a => rfl)
      (hag.mono (Set.subset_univ _)))
  obtain ⟨X, hXcard, hXbad⟩ := exists_small_disagreement hσinf hα (P.f.trans F) _ _ hQbad
  refine hXbad ((hsmall X (hXcard.trans (N.frozenBoundAt_le_placedTestBound σ))).along F H
    (fun i => rfl) (fun i => (hFH i).symm) (fun a => rfl) (fun a => rfl))

end Testing

end NatRel

end
end AEC
