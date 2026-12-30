/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPlacedTesting
public import LeanPool.AbstractElementaryCategoricity.Section4.DesignatedTesting

/-!
# Uniform testing on designated parts for an abstract natural diagram relation

`AEC/Section4/DesignatedTesting.lean` proves Proposition 6.3 for designated parts for the natural
diagrams of an order presentation. This file runs the same argument for any `NatRel`, the form
used by the natural diagrams of a natural presentation of a working scheme (Section 6), exactly
as `GeneralPlacedTesting.lean` does for Proposition 4.8. Designated terms are those whose label
and positions lie in one part of a finite family (`Designated`).
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

namespace NatRel

variable {lab : Type u} {arity : lab → ℕ} (N : NatRel lab arity)

section Agree

/-- **Agreement on a set `Y` of terms.** -/
def AgreeOnTerms {I : Type u} [LinearOrder I] {α : Type u}
    (P P' : Placement lab arity I α) (Y : Set (SupportTerm lab arity I)) : Prop :=
  ∀ ⦃β : Type u⦄ (par : β → SupportTerm lab arity I), (∀ b, par b ∈ Y) →
    N.R (P.joint par) (P'.joint par)

variable {N}
variable {I I₁ I₂ : Type u} [LinearOrder I] [LinearOrder I₁] [LinearOrder I₂] {α α' : Type u}


theorem AgreeOnTerms.along {P₁ P₁' P₂ P₂' : Placement lab arity I α}
    {Y : Set (SupportTerm lab arity I)} (hag : N.AgreeOnTerms P₁ P₁' Y)
    (h : P₁.J ↪o P₂.J) (h' : P₁'.J ↪o P₂'.J)
    (hf : ∀ i, h (P₁.f i) = P₂.f i) (hf' : ∀ i, h' (P₁'.f i) = P₂'.f i)
    (hz : ∀ a, SupportTerm.along h (P₁.z a) = P₂.z a)
    (hz' : ∀ a, SupportTerm.along h' (P₁'.z a) = P₂'.z a) :
    N.AgreeOnTerms P₂ P₂' Y := by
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

theorem AgreeOnTerms.of_base_change {P₁ P₁' : Placement lab arity I₁ α}
    {P₂ P₂' : Placement lab arity I₂ α} (hI : I₁ ↪o I₂) (h : P₁.J ↪o P₂.J)
    (h' : P₁'.J ↪o P₂'.J)
    (hf : ∀ i, h (P₁.f i) = P₂.f (hI i)) (hf' : ∀ i, h' (P₁'.f i) = P₂'.f (hI i))
    (hz : ∀ a, SupportTerm.along h (P₁.z a) = P₂.z a)
    (hz' : ∀ a, SupportTerm.along h' (P₁'.z a) = P₂'.z a)
    {Y₁ : Set (SupportTerm lab arity I₁)} {Y₂ : Set (SupportTerm lab arity I₂)}
    (hY : ∀ t ∈ Y₁, SupportTerm.along hI t ∈ Y₂) (hag : N.AgreeOnTerms P₂ P₂' Y₂) :
    N.AgreeOnTerms P₁ P₁' Y₁ := by
  intro β par hpar
  have h2 := hag (fun b => SupportTerm.along hI (par b)) fun b => hY _ (hpar b)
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

theorem AgreeOnTerms.reindex {P P' : Placement lab arity I α}
    {Y : Set (SupportTerm lab arity I)}
    (h : N.AgreeOnTerms P P' Y) (ε : α' → α) :
    N.AgreeOnTerms (P.reindex ε) (P'.reindex ε) Y := by
  intro β par hpar
  rw [Placement.reindex_joint, Placement.reindex_joint]
  exact N.reindex _ _ (Sum.map ε id) (h par hpar)

end Agree

section Bound

variable {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set lab × Set (Fin m)))

/-- A vector of cut ranks witnessing failure of the desired relative comparison over frozen data. -/
def cBadVector (F : CFrozen lab arity σ m) (v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}) : Prop :=
  ∃ W : CLayout F v, ¬ N.AgreeOnTerms W.plc W.plc' {t | Designated 𝒜 W.κ t}

theorem exists_cFrozenBound (F : CFrozen lab arity σ m) :
    ∃ κ : Cardinal.{u}, ∀ w, N.cBadVector 𝒜 F w →
      ∃ v, (∀ c, v c ≤ w c) ∧
        ∃ W : CLayout F v, ¬ N.AgreeOnTerms W.plc W.plc' {t | Designated 𝒜 W.κ t} ∧
          #W.I ≤ κ := by
  obtain ⟨ι, v, hv, hdom⟩ := type_u_witness_set (N.cBadVector 𝒜 F)
  choose W hW using hv
  refine ⟨⨆ i, #(W i).I, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := hdom w hw
  exact ⟨v i, hi, W i, hW i, le_ciSup (f := fun i => #(W i).I) Cardinal.bddAbove_of_small i⟩

/-- Bound the size of the configurations needed to compare a fixed frozen layout. -/
noncomputable def cFrozenBound (F : CFrozen lab arity σ m) : Cardinal.{u} :=
  Classical.choose (N.exists_cFrozenBound 𝒜 F)

theorem cFrozenBound_spec (F : CFrozen lab arity σ m)
    (w : LowerSet ↥F.F.T × Fin m → Ordinal.{u}) (hw : N.cBadVector 𝒜 F w) :
    ∃ v, (∀ c, v c ≤ w c) ∧
      ∃ W : CLayout F v, ¬ N.AgreeOnTerms W.plc W.plc' {t | Designated 𝒜 W.κ t} ∧
        #W.I ≤ N.cFrozenBound 𝒜 F :=
  Classical.choose_spec (N.exists_cFrozenBound 𝒜 F) w hw

/-- Choose a uniform comparison bound that depends only on the size of the frozen layout. -/
noncomputable def cFrozenBoundAt (σ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ F : CFrozen lab arity σ m, N.cFrozenBound 𝒜 F

theorem cFrozenBound_le_cFrozenBoundAt (F : CFrozen lab arity σ m) :
    N.cFrozenBound 𝒜 F ≤ N.cFrozenBoundAt 𝒜 σ :=
  le_ciSup (f := fun F : CFrozen lab arity σ m => N.cFrozenBound 𝒜 F)
    Cardinal.bddAbove_of_small F

end Bound

section Testing

variable {m : ℕ} (𝒜 : Set (Set lab × Set (Fin m)))
  {I : Type u} [LinearOrder I] [Nonempty I] {L : Type u} [LinearOrder L]
  {α : Type u} {σ : Cardinal.{u}}

variable [WellFoundedLT I]

theorem exists_small_disagreement_of_cfrozen (F : CFrozen lab arity σ m) (κ : I → Fin m)
    (hκ : Monotone κ) (e : I ↪o L) (ιT : ↥F.F.T ↪o L)
    (hbase : ∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base)
    (hcol : ∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩)
    (hbad : ¬ N.AgreeOnTerms ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
        Placement lab arity I ↥F.F.A)
      { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
      {t | Designated 𝒜 κ t}) :
    ∃ X : Set I, #X ≤ N.cFrozenBound 𝒜 F ∧
      ¬ N.AgreeOnTerms ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
          Placement lab arity I ↥F.F.A)
        { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
        {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
  classical
  let L' : Set L := Set.range ιT ∪ Set.range e
  let incl : ↥L' ↪o L := OrderEmbedding.subtype (· ∈ L')
  let e' : I ↪o ↥L' :=
    OrderEmbedding.ofMapLEIff (fun i => (⟨e i, Or.inr ⟨i, rfl⟩⟩ : ↥L')) fun a b => e.le_iff_le
  let ιT' : ↥F.F.T ↪o ↥L' :=
    OrderEmbedding.ofMapLEIff (fun t => (⟨ιT t, Or.inl ⟨t, rfl⟩⟩ : ↥L')) fun a b => ιT.le_iff_le
  let W₀ : CLayout F (fun c => Ordinal.type
      (α := {i : I // e' i ∉ Set.range ιT' ∧ OrderAmalgam.cut ιT' (e' i) = c.1 ∧ κ i = c.2})
      (· < ·)) :=
    { I := I
      L := ↥L'
      e := e'
      ιT := ιT'
      κ := κ
      κ_mono := hκ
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
      base_col := fun i t ht h => hcol i t ht (congrArg Subtype.val h)
      comp := fun c col => nonempty_orderIso_toType _ }
  have hW₀ : ¬ N.AgreeOnTerms W₀.plc W₀.plc' {t | Designated 𝒜 W₀.κ t} := by
    intro hag
    exact hbad (hag.along incl incl (fun i => rfl) (fun i => rfl) (fun a => rfl) (fun a => rfl))
  obtain ⟨v, hvw, W, hWbad, hWcard⟩ := N.cFrozenBound_spec 𝒜 F _ ⟨W₀, hW₀⟩
  obtain ⟨hI, hL, hcomm, hT, hκI⟩ := W.exists_embedding W₀ hvw
  refine ⟨Set.range hI, mk_range_le.trans hWcard, fun hag => hWbad ?_⟩
  refine AgreeOnTerms.of_base_change hI (hL.trans incl) (hL.trans incl) ?_ ?_ ?_ ?_
    (Y₂ := {t | Designated 𝒜 κ t ∧ termSupport t ⊆ Set.range hI}) ?_ hag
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
    change incl (hL (W.ιT ((F.F.z a).pos k))) = ιT ((F.F.z a).pos k)
    rw [hT]
    rfl
  · intro a
    refine SupportTerm.ext_of_label_eq rfl fun k => ?_
    change incl (hL (W.ιT ((F.F.z' a).pos k))) = ιT ((F.F.z' a).pos k)
    rw [hT]
    rfl
  · intro t ht
    refine ⟨Designated.along hI (fun i => hκI i) ht, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨t.pos k, rfl⟩

theorem exists_small_cdisagreement (hσinf : aleph0 ≤ σ) (hα : #α ≤ σ)
    (κ : I → Fin m) (hκ : Monotone κ) (e : I ↪o L) (z z' : α → SupportTerm lab arity L)
    (hbad : ¬ N.AgreeOnTerms ({ J := L, f := e, z := z } : Placement lab arity I α)
      { J := L, f := e, z := z' } {t | Designated 𝒜 κ t}) :
    ∃ X : Set I, #X ≤ N.cFrozenBoundAt 𝒜 σ ∧
      ¬ N.AgreeOnTerms ({ J := L, f := e, z := z } : Placement lab arity I α)
        { J := L, f := e, z := z' } {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
  obtain ⟨F₀, ιT, ε, hbase, hzF, hzF'⟩ := exists_frozenData hσinf hα e z z'
  let col : ↥F₀.base → Fin m := fun t => κ (Classical.choose ((hbase t.val).mpr t.property))
  let F : CFrozen lab arity σ m := ⟨F₀, col⟩
  have hcol : ∀ (i : I) (t : ↥F₀.T) (ht : t ∈ F₀.base), e i = ιT t → κ i = col ⟨t, ht⟩ := by
    intro i t ht h
    have h0 := Classical.choose_spec ((hbase t).mpr ht)
    exact congrArg κ (e.injective (h.trans h0.symm))
  have hQbad : ¬ N.AgreeOnTerms ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
        Placement lab arity I ↥F.F.A)
      { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
      {t | Designated 𝒜 κ t} := by
    intro hag
    have h := hag.reindex ε
    have e1 : (fun a => SupportTerm.along ιT (F.F.z (ε a))) = z := funext hzF
    have e2 : (fun a => SupportTerm.along ιT (F.F.z' (ε a))) = z' := funext hzF'
    simp only [Placement.reindex, e1, e2] at h
    exact hbad h
  obtain ⟨X, hXcard, hXbad⟩ :=
    N.exists_small_disagreement_of_cfrozen 𝒜 F κ hκ e ιT hbase hcol hQbad
  refine ⟨X, hXcard.trans (N.cFrozenBound_le_cFrozenBoundAt 𝒜 F), fun hag => hXbad ?_⟩
  have h := hag.reindex ε.symm
  have e1 : (fun a => z (ε.symm a)) = fun a => SupportTerm.along ιT (F.F.z a) := by
    funext a
    rw [← hzF, Equiv.apply_symm_apply]
  have e2 : (fun a => z' (ε.symm a)) = fun a => SupportTerm.along ιT (F.F.z' a) := by
    funext a
    rw [← hzF', Equiv.apply_symm_apply]
  simp only [Placement.reindex, e1, e2] at h
  exact h

end Testing

section Tester

variable {m : ℕ} (𝒜 : Set (Set lab × Set (Fin m)))

/-- The testing bound, increased to an infinite nondecreasing function that also bounds the
number of terms on a set of positions. -/
noncomputable def cTestBound (σ : Cardinal.{u}) : Cardinal.{u} :=
  max (max (sSup (N.cFrozenBoundAt 𝒜 '' Set.Iic σ)) #lab) aleph0

theorem cTestBound_mono {σ τ : Cardinal.{u}} (h : σ ≤ τ) :
    N.cTestBound 𝒜 σ ≤ N.cTestBound 𝒜 τ :=
  max_le_max (max_le_max (csSup_le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
    ⟨_, Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl)⟩
    (Set.image_mono (Set.Iic_subset_Iic.mpr h))) le_rfl) le_rfl

theorem aleph0_le_cTestBound (σ : Cardinal.{u}) : aleph0 ≤ N.cTestBound 𝒜 σ :=
  le_max_right _ _

theorem cFrozenBoundAt_le_cTestBound (σ : Cardinal.{u}) :
    N.cFrozenBoundAt 𝒜 σ ≤ N.cTestBound 𝒜 σ :=
  ((le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
    (Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl))).trans (le_max_left _ _)).trans
    (le_max_left _ _)

/-- **Uniform testing on designated parts, as a property of `g`.** -/
def DesignatedTester (g : Cardinal.{u} → Cardinal.{u}) : Prop :=
  ∀ ⦃I : Type u⦄ [LinearOrder I] [Nonempty I] [WellFoundedLT I] (κ : I → Fin m),
    Monotone κ → ∀ ⦃α : Type u⦄ (σ : Cardinal.{u}), aleph0 ≤ σ → #α ≤ σ →
      ∀ P P' : Placement lab arity I α,
        (∀ Y : Set (SupportTerm lab arity I), (∀ t ∈ Y, Designated 𝒜 κ t) → #Y ≤ g σ →
          N.AgreeOnTerms P P' Y) →
        N.AgreeOnTerms P P' {t | Designated 𝒜 κ t}

/-- **Proposition 6.3 for designated parts, for an abstract natural diagram relation.** -/
theorem exists_designatedTester :
    ∃ g : Cardinal.{u} → Cardinal.{u},
      (∀ σ τ, σ ≤ τ → g σ ≤ g τ) ∧ (∀ σ, aleph0 ≤ g σ) ∧ N.DesignatedTester 𝒜 g := by
  refine ⟨N.cTestBound 𝒜, fun σ τ h => N.cTestBound_mono 𝒜 h, N.aleph0_le_cTestBound 𝒜, ?_⟩
  intro I _ _ _ κ hκ α σ hσinf hα P P' hsmall
  by_contra hbad
  obtain ⟨L, linL, F, H, hFH⟩ := exists_linearOrder_amalgam P.f P'.f
  have hQbad : ¬ N.AgreeOnTerms
        ({ J := L, f := P.f.trans F, z := fun a => SupportTerm.along F (P.z a) } :
          Placement lab arity I α)
      { J := L, f := P.f.trans F, z := fun a => SupportTerm.along H (P'.z a) }
      {t | Designated 𝒜 κ t} := by
    intro hag
    refine hbad (AgreeOnTerms.of_base_change (OrderIso.refl I).toOrderEmbedding F H
      (fun i => rfl) (fun i => (hFH i).symm) (fun a => rfl) (fun a => rfl)
      (Y₂ := {t | Designated 𝒜 κ t}) (fun t ht => ht) hag)
  obtain ⟨X, hXcard, hXbad⟩ :=
    N.exists_small_cdisagreement 𝒜 hσinf hα κ hκ (P.f.trans F) _ _ hQbad
  have hY : #{t : SupportTerm lab arity I | Designated 𝒜 κ t ∧ termSupport t ⊆ X} ≤
      N.cTestBound 𝒜 σ := by
    let f : ↥{t : SupportTerm lab arity I | Designated 𝒜 κ t ∧ termSupport t ⊆ X} →
        {t : SupportTerm lab arity I // termSupport t ⊆ X} := fun t => ⟨t.val, t.property.2⟩
    have hf : Function.Injective f := fun a b h => by
      have h1 : (f a).val = (f b).val := congrArg (fun x => x.val) h
      exact Subtype.ext h1
    refine (Cardinal.mk_le_of_injective hf).trans ?_
    refine (mk_terms_le X).trans ?_
    refine max_le (max_le ?_ ?_) (N.aleph0_le_cTestBound 𝒜 σ)
    · exact hXcard.trans (N.cFrozenBoundAt_le_cTestBound 𝒜 σ)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  exact hXbad ((hsmall {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} (fun t ht => ht.1) hY).along F H
    (fun i => rfl) (fun i => (hFH i).symm) (fun a => rfl) (fun a => rfl))

end Tester

end NatRel

end
end AEC
