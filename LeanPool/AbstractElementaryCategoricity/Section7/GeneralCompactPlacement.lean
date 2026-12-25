/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPlacedTesting
public import LeanPool.AbstractElementaryCategoricity.Section4.BlockInterchange
public import LeanPool.AbstractElementaryCategoricity.Section6.PaddedPlacement

/-!
# Compact placement for an abstract natural diagram relation (Lemma 6.4, well-ordered case)

Lemma 6.4 of `aec.tex` (line 2630) is Proposition 4.9 for a scheme; its proof (3642: "the same
new-hit or new-separation argument as in Lemma 6.4") is the argument of
`Section4/CompactPlacement.lean`: support profiles over `S_X`, continuations with no new event, the
no-event comparison (Lemma 4.6 on the slots and the order pattern), local placements, and the
`σ⁺`-stage obstruction. That argument uses only the following properties of the natural diagram
relation, collected in `PlacementRel`: it is an equivalence across orders, compatible with order
embeddings and reindexing (`NatRel`), it depends only on the order pattern (`pattern`), and it is
unchanged by disjoint block transpositions (`block`, Lemma 4.6). The parameters are elements of a
type `A` with fixed term representations `rep` over the base `I` ("one fixed term representation for
each parameter", 2630); the prescriptions are joint term lists `q p`, each of which has a placement
(`hloc`: "each individual prescription has a placement").
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- **A natural diagram relation with the properties used by compact placement.** -/
structure PlacementRel (lab : Type u) (arity : lab → ℕ) extends NatRel lab arity where
  refl : ∀ {I : Type u} [LinearOrder I] {γ : Type u} (t : γ → SupportTerm lab arity I), R t t
  symm : ∀ {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm lab arity I) (s : γ → SupportTerm lab arity I'), R t s → R s t
  trans : ∀ {I I' I'' : Type u} [LinearOrder I] [LinearOrder I'] [LinearOrder I''] {γ : Type u}
    (t : γ → SupportTerm lab arity I) (s : γ → SupportTerm lab arity I')
    (r : γ → SupportTerm lab arity I''), R t s → R s r → R t r
  /-- Natural diagrams depend only on the labels and the order pattern of the positions. -/
  pattern : ∀ {I₁ I₂ : Type u} [LinearOrder I₁] [LinearOrder I₂] {γ : Type u}
    (t : γ → SupportTerm lab arity I₁) (t' : γ → SupportTerm lab arity I₂)
    (_hlab : ∀ c, (t c).label = (t' c).label)
    (_hpat : ∀ c d k l (hk : k < arity (t c).label) (hl : l < arity (t d).label)
      (hk' : k < arity (t' c).label) (hl' : l < arity (t' d).label),
      (t c).pos ⟨k, hk⟩ < (t d).pos ⟨l, hl⟩ ↔ (t' c).pos ⟨k, hk'⟩ < (t' d).pos ⟨l, hl'⟩),
    R t t'
  /-- **Lemma 4.6** (disjoint block transpositions, aec.tex 1818). -/
  block : ∀ {I : Type u} [LinearOrder I] {α β : Type u}
    (t : α → SupportTerm lab arity I) (s : β → SupportTerm lab arity I) (Rg : BlockRegions I)
    (ht : ∀ a k, (t a).pos k ∉ Rg.second) (hs : ∀ b k, (s b).pos k ∉ Rg.first),
    R (Sum.elim t s)
      (Sum.elim (fun a => Rg.interchange.move (t a) (Or.inl (ht a)))
        (fun b => Rg.interchange.move (s b) (Or.inr (hs b))))

namespace PlacementRel

variable {lab : Type u} {arity : lab → ℕ} (N : PlacementRel lab arity)

theorem of_along_eq {I₁ I₂ : Type u} [LinearOrder I₁] [LinearOrder I₂] {γ : Type u}
    (e : I₂ ↪o I₁) (t : γ → SupportTerm lab arity I₁) (t' : γ → SupportTerm lab arity I₂)
    (h : ∀ c, SupportTerm.along e (t' c) = t c) : N.R t t' := by
  refine N.of_along t t' (OrderIso.refl I₁).toOrderEmbedding e ?_
  have e1 : (fun c => SupportTerm.along (OrderIso.refl I₁).toOrderEmbedding (t c)) = t :=
    funext fun c => SupportTerm.along_refl _
  have e2 : (fun c => SupportTerm.along e (t' c)) = t := funext h
  rw [e1, e2]
  exact N.refl t

/-! ## The no-event comparison -/

section NoEvent

variable {I : Type u} [LinearOrder I] {α β : Type u}

/-- **Lemma 4.6 on the slots.** -/
theorem normalForm (P : Placement lab arity I α) {S S' : Set I}
    (hP : P.NoEvent S S') (par : β → SupportTerm lab arity I)
    (hpar : ∀ b, termSupport (par b) ⊆ S') :
    N.R (P.joint par) (P.normalForm hP par hpar) := by
  have step1 : N.R (P.joint par)
      (Sum.elim (fun a => (P.z a).restrict (P.joinSet S') (P.termSupport_z_subset S' a))
        (fun b => (SupportTerm.along P.f (par b)).restrict (P.joinSet S')
          (P.termSupport_par_subset hpar b))) :=
    N.of_along_eq (OrderEmbedding.subtype (· ∈ P.joinSet S')) _ _ (by rintro (a | b) <;> rfl)
  have step2 := N.block
    (fun a => (P.z a).restrict (P.joinSet S') (P.termSupport_z_subset S' a))
    (fun b => (SupportTerm.along P.f (par b)).restrict (P.joinSet S')
      (P.termSupport_par_subset hpar b))
    (P.regions S S' hP.2) (P.z_notMem_second hP) (P.par_notMem_first hP hpar)
  exact N.trans _ _ _ step1 step2

/-- **No-event comparison** (aec.tex 1854). -/
theorem noEvent (P P' : Placement lab arity I α) {S S' : Set I}
    (hSS' : S ⊆ S') (hprof : SameProfile S P P')
    (hP : P.NoEvent S S') (hP' : P'.NoEvent S S')
    (par : β → SupportTerm lab arity I) (hpar : ∀ b, termSupport (par b) ⊆ S') :
    N.R (P.joint par) (P'.joint par) := by
  have n1 := N.normalForm P hP par hpar
  have n2 := N.normalForm P' hP' par hpar
  have mid : N.R (P.normalForm hP par hpar) (P'.normalForm hP' par hpar) := by
    refine N.pattern _ _ ?_ ?_
    · rintro (a | b)
      · exact hprof.1 a
      · rfl
    · rintro (a | b) (a' | b') k l hk hl hk' hl'
      · exact (P.interchange_lt_iff hP.2 ⟨_, P.pos_mem_joinSet S' a ⟨k, hk⟩⟩
            ⟨_, P.pos_mem_joinSet S' a' ⟨l, hl⟩⟩).trans
          ((Placement.normLt_congr (hprof.slot_eq a k hk hk') (hprof.slot_eq a' l hl hl')
            (hprof.mem_old_iff hSS' hP.1 hP'.1 a k hk hk')
            (hprof.mem_old_iff hSS' hP.1 hP'.1 a' l hl hl')
            (fun _ => hprof.2.1 a a' k l hk hl hk' hl')).trans
          (P'.interchange_lt_iff hP'.2 ⟨_, P'.pos_mem_joinSet S' a ⟨k, hk'⟩⟩
            ⟨_, P'.pos_mem_joinSet S' a' ⟨l, hl'⟩⟩).symm)
      · have hi : (par b').pos ⟨l, hl⟩ ∈ S' := hpar b' (Set.mem_range_self _)
        exact (P.interchange_lt_iff hP.2 ⟨_, P.pos_mem_joinSet S' a ⟨k, hk⟩⟩
            ⟨_, P.old_mem_joinSet hi⟩).trans
          ((Placement.normLt_congr (hprof.slot_eq a k hk hk') (P.slot_old_eq P' S _)
            (hprof.mem_old_iff hSS' hP.1 hP'.1 a k hk hk')
            (iff_of_true ⟨_, hi, rfl⟩ ⟨_, hi, rfl⟩)
            (fun hiff => (hprof.lt_old_iff hP.1 a k hk hk' (hiff.mpr ⟨_, hi, rfl⟩) _).1)).trans
          (P'.interchange_lt_iff hP'.2 ⟨_, P'.pos_mem_joinSet S' a ⟨k, hk'⟩⟩
            ⟨_, P'.old_mem_joinSet hi⟩).symm)
      · have hi : (par b).pos ⟨k, hk⟩ ∈ S' := hpar b (Set.mem_range_self _)
        exact (P.interchange_lt_iff hP.2 ⟨_, P.old_mem_joinSet hi⟩
            ⟨_, P.pos_mem_joinSet S' a' ⟨l, hl⟩⟩).trans
          ((Placement.normLt_congr (P.slot_old_eq P' S _) (hprof.slot_eq a' l hl hl')
            (iff_of_true ⟨_, hi, rfl⟩ ⟨_, hi, rfl⟩)
            (hprof.mem_old_iff hSS' hP.1 hP'.1 a' l hl hl')
            (fun hiff => (hprof.lt_old_iff hP.1 a' l hl hl' (hiff.mp ⟨_, hi, rfl⟩) _).2)).trans
          (P'.interchange_lt_iff hP'.2 ⟨_, P'.old_mem_joinSet hi⟩
            ⟨_, P'.pos_mem_joinSet S' a' ⟨l, hl'⟩⟩).symm)
      · have hi : (par b).pos ⟨k, hk⟩ ∈ S' := hpar b (Set.mem_range_self _)
        have hi' : (par b').pos ⟨l, hl⟩ ∈ S' := hpar b' (Set.mem_range_self _)
        exact (P.interchange_lt_iff hP.2 ⟨_, P.old_mem_joinSet hi⟩
            ⟨_, P.old_mem_joinSet hi'⟩).trans
          ((Placement.normLt_congr (P.slot_old_eq P' S _) (P.slot_old_eq P' S _)
            (iff_of_true ⟨_, hi, rfl⟩ ⟨_, hi, rfl⟩) (iff_of_true ⟨_, hi', rfl⟩ ⟨_, hi', rfl⟩)
            (fun _ => by rw [P.f.lt_iff_lt, P'.f.lt_iff_lt])).trans
          (P'.interchange_lt_iff hP'.2 ⟨_, P'.old_mem_joinSet hi⟩
            ⟨_, P'.old_mem_joinSet hi'⟩).symm)
  exact N.trans _ _ _ (N.trans _ _ _ n1 mid) (N.symm _ _ n2)

end NoEvent

/-! ## Compact placement -/

section Compact

variable {I : Type u} [LinearOrder I] [Nonempty I] {A : Type u}
  (rep : A → SupportTerm lab arity I) {α : Type u}

/-- The supports `S_X ⊆ I` of a parameter set `X ⊆ A` (with one extra point). -/
noncomputable def paramSupport (X : Set A) : Set I :=
  {Classical.arbitrary I} ∪ tupleSupport (fun x : ↥X => rep x.val)

theorem termSupport_subset_paramSupport {X : Set A} {x : A} (hx : x ∈ X) :
    termSupport (rep x) ⊆ paramSupport rep X :=
  fun _ hi => Or.inr (termSupport_subset_tupleSupport (fun x : ↥X => rep x.val) ⟨x, hx⟩ hi)

theorem paramSupport_mono {X Y : Set A} (h : X ⊆ Y) : paramSupport rep X ⊆ paramSupport rep Y := by
  rintro i (hi | hi)
  · exact Or.inl hi
  · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hi
    exact termSupport_subset_paramSupport rep (h x.property) hx

theorem mk_paramSupport_le {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ) {X : Set A} (hX : #X ≤ χ) :
    #(paramSupport rep X) ≤ χ := by
  refine (mk_union_le _ _).trans (add_le_of_le hχ ?_ ?_)
  · rw [mk_singleton]; exact one_le_aleph0.trans hχ
  · exact (mk_tupleSupport_le hX _).trans (max_le hχ le_rfl)

/-- **Proposition 4.9 / Lemma 6.4 (Compact placement) for `N`**, over a well-ordered base. -/
theorem compact_placement [WellFoundedLT I] {L : Type u} [LinearOrder L]
    (σ χ : Cardinal.{u}) (hσinf : aleph0 ≤ σ) (hσ : #α ≤ σ) (hσχ : σ < χ)
    (hlab : #lab ≤ χ) (hpow : χ ^ σ = χ)
    (q : ∀ {β : Type u}, #β ≤ χ → (β → A) → α ⊕ β → SupportTerm lab arity L)
    (hcoh : ∀ {β β' : Type u} (hβ : #β ≤ χ) (hβ' : #β' ≤ χ) (p : β → A) (ι : β' → β),
      N.R (fun i => q hβ p (Sum.map id ι i)) (q hβ' (fun b => p (ι b))))
    (hloc : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → A),
      ∃ P : Placement lab arity I α, N.R (P.joint (fun b => rep (p b))) (q hβ p)) :
    ∃ P : Placement lab arity I α,
      ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → A), N.R (P.joint (fun b => rep (p b))) (q hβ p) := by
  classical
  have hχinf : aleph0 ≤ χ := hσinf.trans hσχ.le
  have hrestr : ∀ (P : Placement lab arity I α) {β β' : Type u} (hβ : #β ≤ χ)
      (hβ' : #β' ≤ χ) (p : β → A) (ι : β' → β),
      N.R (P.joint (fun b => rep (p b))) (q hβ p) →
      N.R (P.joint (fun b => rep (p (ι b)))) (q hβ' (fun b => p (ι b))) := by
    intro P β β' hβ hβ' p ι h
    have h1 := N.reindex _ _ (Sum.map id ι) h
    have heq : (fun c => P.joint (fun b => rep (p b)) (Sum.map id ι c)) =
        P.joint (fun b => rep (p (ι b))) := by
      funext c
      rcases c with a | b <;> rfl
    rw [heq] at h1
    exact N.trans _ _ _ h1 (hcoh hβ hβ' p ι)
  by_contra hno
  push Not at hno
  have hbad : ∀ P : Placement lab arity I α, ∃ Y : Set A, ∃ hY : #Y ≤ χ,
      ¬N.R (P.joint (fun b : ↥Y => rep b.val)) (q hY (Subtype.val : ↥Y → A)) := by
    intro P
    obtain ⟨β, hβ, p, hfail⟩ := hno P
    refine ⟨Set.range p, mk_range_le.trans hβ, fun hsol => hfail ?_⟩
    exact hrestr P (mk_range_le.trans hβ) hβ Subtype.val (Set.rangeFactorization p) hsol
  choose bad hbadcard hbadfail using hbad
  let G : Set A → Set A := fun X =>
    X ∪ ⋃ k : ProfileCode lab α (paramSupport rep X),
      if h : ∃ P : Placement lab arity I α,
          P.code (paramSupport rep X) = k ∧ P.NoEvent (paramSupport rep X) Set.univ
        then bad (Classical.choose h) else ∅
  have hGsub : ∀ X, X ⊆ G X := fun X => Set.subset_union_left
  have hGcard : ∀ X : Set A, #X ≤ χ → #(G X) ≤ χ := by
    intro X hX
    refine (mk_union_le _ _).trans (add_le_of_le hχinf hX ?_)
    refine (mk_iUnion_le _).trans ?_
    refine (mul_le_mul' (mk_profileCode_le hσinf hσ hlab hχinf hpow _
      (mk_paramSupport_le rep hχinf hX)) (ciSup_le' fun k => ?_)).trans (mul_eq_self hχinf).le
    split_ifs with h
    · exact hbadcard _
    · simp
  have hGspec : ∀ (P₀ : Placement lab arity I α) (X : Set A),
      ∃ P' : Placement lab arity I α, SameProfile (paramSupport rep X) P₀ P' ∧
        P'.NoEvent (paramSupport rep X) Set.univ ∧ bad P' ⊆ G X := by
    intro P₀ X
    obtain ⟨P₁, hprof, hne⟩ := exists_inert_continuation P₀ (paramSupport rep X)
    have hex : ∃ P : Placement lab arity I α,
        P.code (paramSupport rep X) = P₁.code (paramSupport rep X) ∧
          P.NoEvent (paramSupport rep X) Set.univ := ⟨P₁, rfl, hne⟩
    refine ⟨Classical.choose hex,
      hprof.trans (sameProfile_of_code_eq (Classical.choose_spec hex).1).symm,
      (Classical.choose_spec hex).2, fun y hy => ?_⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨P₁.code (paramSupport rep X), ?_⟩)
    rw [dite_eq_left hex]
    exact hy
  have hΘ : #(Below (Order.succ σ)) = Order.succ σ := mk_ord_toType _
  have hΘχ : #(Below (Order.succ σ)) ≤ χ := hΘ.le.trans (Order.succ_le_of_lt hσχ)
  let X : Below (Order.succ σ) → Set A := stageSet G
  have hXcard : ∀ i, #(X i) ≤ χ := mk_stageSet_le hχinf hΘχ G hGcard
  have hXs : #(⋃ i, G (X i)) ≤ χ :=
    (mk_iUnion_le _).trans ((mul_le_mul' hΘχ
      (ciSup_le' fun i => hGcard _ (hXcard i))).trans (mul_eq_self hχinf).le)
  obtain ⟨Ps, hPs⟩ := hloc hXs (Subtype.val : ↥(⋃ i, G (X i)) → A)
  have hevent : ∀ i, ¬Ps.NoEvent (paramSupport rep (X i)) (paramSupport rep (G (X i))) := by
    intro i hNE
    obtain ⟨P', hprof, hP'ne, hbadsub⟩ := hGspec Ps (X i)
    have hsubs : G (X i) ⊆ ⋃ i, G (X i) := Set.subset_iUnion (fun i => G (X i)) i
    have hGc : #(G (X i)) ≤ χ := hGcard _ (hXcard i)
    have h1 : N.R (Ps.joint (fun b : ↥(G (X i)) =>
      rep b.val)) (q hGc (Subtype.val : ↥(G (X i)) → A)) :=
      hrestr Ps hXs hGc Subtype.val (Set.inclusion hsubs) hPs
    have h2 : N.R (Ps.joint (fun x : ↥(G (X i)) => rep x.val))
        (P'.joint (fun x : ↥(G (X i)) => rep x.val)) :=
      N.noEvent Ps P' (paramSupport_mono rep (hGsub (X i))) hprof hNE
        (hP'ne.mono (Set.subset_univ _)) _ (fun x => termSupport_subset_paramSupport rep x.property)
    have h3 : N.R (P'.joint (fun b : ↥(G (X i)) =>
      rep b.val)) (q hGc (Subtype.val : ↥(G (X i)) → A)) :=
      N.trans _ _ _ (N.symm _ _ h2) h1
    exact hbadfail P' (hrestr P' hGc (hbadcard P') Subtype.val (Set.inclusion hbadsub) h3)
  choose ev hev using fun i => Ps.exists_event_of_not_noEvent (hevent i)
  have hlater : ∀ i j, i < j → ev i ≠ ev j := by
    intro i j hij heq
    have hj := hev j
    rw [← heq] at hj
    exact (hev i).not_later (paramSupport_mono rep (step_subset_stageSet G hij)) hj
  have hinj : Function.Injective ev := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlater i j hlt hij
    · exact hlater j i hlt hij.symm
  have hle : Order.succ σ ≤ σ :=
    hΘ.symm.le.trans ((mk_le_of_injective hinj).trans (mk_eventCode_le hσinf hσ))
  exact absurd hle (not_le.mpr (Order.lt_succ σ))

/-- **Lemma 6.4, padded clause, for `N`** (aec.tex 2630: "For a padded order that need not be
well-ordered, it suffices instead to have locally possible coherent prescriptions on every bounded
subset
and closure under the profile-count growth used in the proof. The conclusion then holds
simultaneously at
any one specified bounded test size."). No `WellFoundedLT I`: profiles are down-set codes
(`infra_69_pad_downset`, at most `2^{|S|+σ+κ}` of them, `infra_69_pad_count`), the stages grow
along the
`σ⁺` profile recursion from the test size `κ` (`infra_69_pad_stage_card`), and the prescriptions are
given up to the recursion's `σ⁺` value. The conclusion is at the test size `κ`. -/
theorem padded_compact_placement {L : Type u} [LinearOrder L]
    (σ b κ : Cardinal.{u}) (hσinf : aleph0 ≤ σ) (hσ : #α ≤ σ) (hb : aleph0 ≤ b)
    (hσκ : σ ≤ κ) (hbκ : b ≤ κ) (hlab : #lab ≤ κ)
    (q : ∀ {β : Type u}, #β ≤ infra69PadRecursion σ b κ (Order.succ σ).ord → (β → A) →
      α ⊕ β → SupportTerm lab arity L)
    (hcoh : ∀ {β β' : Type u} (hβ : #β ≤ infra69PadRecursion σ b κ (Order.succ σ).ord)
      (hβ' : #β' ≤ infra69PadRecursion σ b κ (Order.succ σ).ord) (p : β → A) (ι : β' → β),
      N.R (fun i => q hβ p (Sum.map id ι i)) (q hβ' (fun b => p (ι b))))
    (hloc : ∀ {β : Type u} (hβ : #β ≤ infra69PadRecursion σ b κ (Order.succ σ).ord) (p : β → A),
      ∃ P : Placement lab arity I α, N.R (P.joint (fun b => rep (p b))) (q hβ p)) :
    ∃ P : Placement lab arity I α,
      ∀ {β : Type u} (hβ : #β ≤ κ) (p : β → A),
        N.R (P.joint (fun b => rep (p b)))
          (q (hβ.trans (infra_69_pad_recursion_ge_start σ b κ _)) p) := by
  classical
  have hκγ : κ ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord) :=
    infra_69_pad_recursion_ge_start σ b κ _
  have hrestr : ∀ (P : Placement lab arity I α) {β β' : Type u}
    (hβ : #β ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord))
      (hβ' : #β' ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord)) (p : β → A) (ι : β' → β),
      N.R (P.joint (fun b => rep (p b))) (q hβ p) →
      N.R (P.joint (fun b => rep (p (ι b)))) (q hβ' (fun b => p (ι b))) := by
    intro P β β' hβ hβ' p ι h
    have h1 := N.reindex _ _ (Sum.map id ι) h
    have heq : (fun c => P.joint (fun b => rep (p b)) (Sum.map id ι c)) =
        P.joint (fun b => rep (p (ι b))) := by
      funext c
      rcases c with a | b <;> rfl
    rw [heq] at h1
    exact N.trans _ _ _ h1 (hcoh hβ hβ' p ι)
  by_contra hno
  push Not at hno
  have hbad : ∀ P : Placement lab arity I α, ∃ Y : Set A, ∃ hY : #Y ≤ κ,
      ¬N.R (P.joint (fun b : ↥Y => rep b.val)) (q (hY.trans hκγ) (Subtype.val : ↥Y → A)) := by
    intro P
    obtain ⟨β, hβ, p, hfail⟩ := hno P
    refine ⟨Set.range p, mk_range_le.trans hβ, fun hsol => hfail ?_⟩
    exact hrestr P ((mk_range_le.trans hβ).trans hκγ) (hβ.trans hκγ) Subtype.val
      (Set.rangeFactorization p) hsol
  choose bad hbadcard hbadfail using hbad
  let G : Set A → Set A := fun X =>
    X ∪ ⋃ k : infra69PadDownsetCode lab α (paramSupport rep X),
      if h : ∃ P : Placement lab arity I α,
          P.downSetCode (paramSupport rep X) = k ∧ P.NoEvent (paramSupport rep X) Set.univ
        then bad (Classical.choose h) else ∅
  have hGsub : ∀ X, X ⊆ G X := fun X => Set.subset_union_left
  have hGbound : ∀ (i : Below (Order.succ σ)) (X : Set A),
      #X ≤ infra69PadRecursion σ b κ (i : Ordinal) →
      #(G X) ≤ (2 : Cardinal.{u}) ^ infra69PadRecursion σ b κ (i : Ordinal) := by
    intro i X hX
    set δ : Cardinal.{u} := infra69PadRecursion σ b κ (i : Ordinal)
    have hδκ : κ ≤ δ := infra_69_pad_recursion_ge_start σ b κ _
    have hδσ : σ ≤ δ := hσκ.trans hδκ
    have hδinf : aleph0 ≤ δ := hσinf.trans hδσ
    have hS : #(paramSupport rep X) ≤ δ := mk_paramSupport_le rep hδinf hX
    have hcode : #(infra69PadDownsetCode lab α (paramSupport rep X)) ≤ (2 : Cardinal.{u}) ^ δ
      := by
      refine (infra_69_pad_count hσinf (hσinf.trans hσκ) hσ hlab (paramSupport rep X)).trans ?_
      exact power_le_power_left two_ne_zero (add_le_of_le hδinf (add_le_of_le hδinf hS hδσ) hδκ)
    have h2inf : aleph0 ≤ (2 : Cardinal.{u}) ^ δ :=
      le_of_lt ((cantor aleph0).trans_le (power_le_power_left two_ne_zero hδinf))
    refine (mk_union_le _ _).trans (add_le_of_le h2inf (hX.trans (le_of_lt (cantor δ))) ?_)
    have hself : (2 : Cardinal.{u}) ^ δ * δ = (2 : Cardinal.{u}) ^ δ :=
      mul_eq_left h2inf (le_of_lt (cantor δ)) (ne_of_gt (aleph0_pos.trans_le hδinf))
    refine (mk_iUnion_le _).trans ((mul_le_mul' hcode (ciSup_le' fun _ => ?_)).trans hself.le)
    split_ifs with h
    · exact (hbadcard _).trans hδκ
    · simp
  obtain ⟨hXcard, hUnion⟩ := infra_69_pad_stage_card hσinf hσκ hb hbκ G hGbound
  let X : Below (Order.succ σ) → Set A := stageSet G
  have hXs : #(⋃ i, G (X i)) ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord) := hUnion
  obtain ⟨Ps, hPs⟩ := hloc hXs (Subtype.val : ↥(⋃ i, G (X i)) → A)
  have hGspec : ∀ (P₀ : Placement lab arity I α) (X0 : Set A),
      ∃ P' : Placement lab arity I α, SameProfile (paramSupport rep X0) P₀ P' ∧
        P'.NoEvent (paramSupport rep X0) Set.univ ∧ bad P' ⊆ G X0 := by
    intro P₀ X0
    obtain ⟨P₁, hprof, hne⟩ := exists_inert_continuation P₀ (paramSupport rep X0)
    have hex : ∃ P : Placement lab arity I α,
        P.downSetCode (paramSupport rep X0) = P₁.downSetCode (paramSupport rep X0) ∧
          P.NoEvent (paramSupport rep X0) Set.univ := ⟨P₁, rfl, hne⟩
    refine ⟨Classical.choose hex,
      hprof.trans (infra_69_pad_downset (Classical.choose_spec hex).1).symm,
      (Classical.choose_spec hex).2, fun y hy => ?_⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨P₁.downSetCode (paramSupport rep X0), ?_⟩)
    rw [dite_eq_left hex]
    exact hy
  have hevent : ∀ i, ¬Ps.NoEvent (paramSupport rep (X i)) (paramSupport rep (G (X i))) := by
    intro i hNE
    obtain ⟨P', hprof, hP'ne, hbadsub⟩ := hGspec Ps (X i)
    have hsubs : G (X i) ⊆ ⋃ i, G (X i) := Set.subset_iUnion (fun i => G (X i)) i
    have hGc : #(G (X i)) ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord) := by
      have hlt : Order.succ (i : Ordinal) ≤ (Order.succ σ).ord :=
        ((Cardinal.isSuccLimit_ord (hσinf.trans (Order.le_succ σ))).succ_lt
          (Ordinal.ToType.toOrd i).property).le
      exact (hGbound i _ (hXcard i)).trans ((infra_69_pad_recursion_two_le σ b κ (i :
        Ordinal)).trans
        (infra_69_pad_recursion_mono σ b κ hlt))
    have h1 : N.R (Ps.joint (fun b : ↥(G (X i)) =>
      rep b.val)) (q hGc (Subtype.val : ↥(G (X i)) → A)) :=
      hrestr Ps hXs hGc Subtype.val (Set.inclusion hsubs) hPs
    have h2 : N.R (Ps.joint (fun x : ↥(G (X i)) => rep x.val))
        (P'.joint (fun x : ↥(G (X i)) => rep x.val)) :=
      N.noEvent Ps P' (paramSupport_mono rep (hGsub (X i))) hprof hNE
        (hP'ne.mono (Set.subset_univ _)) _ (fun x => termSupport_subset_paramSupport rep x.property)
    have h3 : N.R (P'.joint (fun b : ↥(G (X i)) =>
      rep b.val)) (q hGc (Subtype.val : ↥(G (X i)) → A)) :=
      N.trans _ _ _ (N.symm _ _ h2) h1
    exact hbadfail P' (hrestr P' hGc ((hbadcard P').trans hκγ) Subtype.val (Set.inclusion
      hbadsub) h3)
  choose ev hev using fun i => Ps.exists_event_of_not_noEvent (hevent i)
  have hlater : ∀ i j, i < j → ev i ≠ ev j := by
    intro i j hij heq
    have hj := hev j
    rw [← heq] at hj
    exact (hev i).not_later (paramSupport_mono rep (step_subset_stageSet G hij)) hj
  have hinj : Function.Injective ev := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlater i j hlt hij
    · exact hlater j i hlt hij.symm
  have hΘ : #(Below (Order.succ σ)) = Order.succ σ := mk_ord_toType _
  have hle : Order.succ σ ≤ σ :=
    hΘ.symm.le.trans ((mk_le_of_injective hinj).trans (mk_eventCode_le hσinf hσ))
  exact absurd hle (not_le.mpr (Order.lt_succ σ))

end Compact

end PlacementRel

end
end AEC
