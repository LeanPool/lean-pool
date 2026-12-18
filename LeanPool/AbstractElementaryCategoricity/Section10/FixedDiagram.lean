/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalData
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
# The fixed diagram ∆ of the enumeration of `M₀`

- result: Proposition 10.6 (Pointed working levels), the fixed diagram ∆
- source: source/openai-tex/build/sections/10-geometry.tex:259-264
- step: definition: a placement of the enumeration of M₀ in an order presentation, the fixed
  placement, and "the enumeration has diagram ∆".
- excerpt: aec.tex 4015 "Choose an enumeration mBar₀ of M₀ and place it as a strong model in a
  sufficiently large well-ordered presentation of K. Such a placement exists by the order
  construction and categoricity at λ₀. Fix the stabilized diagram ∆ of this entire enumeration. The
  initial supporting positions of this placement will be held fixed in later order presentations.";
  4017 "models with a distinguished strong copy of M₀ whose enumeration has diagram ∆ form a
  categorical working scheme"; 529 "We retain a distinguished strong copy of its base model M₀,
  with a fixed diagram for its enumeration, in the later models; these are the pointed models used
  below."; 5304 (Theorem 14.5) "the stabilized K-diagrams on its enumeration are preserved by
  strong maps into larger models".
- note: INTERPRETATION (Dec 15). A placement is an order presentation `E` with an initial order
  `J₀` and a strong copy of `M₀` in `E(J₀)`; it is placed in the large presentation `E(J₀ + λ)`,
  `λ` the well-order of the stable-diagram threshold `t(|M₀| + ℵ₀)` for lists of the size of the
  enumeration ("sufficiently large"). The fixed diagram ∆ is the stable diagram
  (`StableDiagram.SameD` of Proposition 4.2) of the enumeration in one fixed placement, chosen once
  by `Classical.choice` ("Fix the stabilized diagram ∆"). A model `M` with a copy `c` of `M₀` has
  diagram ∆ when the list `c` has, in `M`, the stable diagram of the fixed placement. Stable
  diagrams are only compared in models above the threshold, so a model with diagram ∆ has at least
  the threshold size; all pointed models of the paper are at sufficiently closed levels. This
  replaces, for geometric systems, the legacy copy invariant `MinimalData.Delta`, which Proposition
  10.2 constructs as `True` and which therefore did not express the fixed diagram.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The left summand of a lexicographic sum as an order embedding. -/
def fdLexInl (α β : Type u) [LinearOrder α] [LinearOrder β] : α ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inl a))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h)

/-- The right summand of a lexicographic sum as an order embedding. -/
def fdLexInr (α β : Type u) [LinearOrder α] [LinearOrder β] : β ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (fun b => toLex (Sum.inr b))
    (fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h)

/-- An order embedding of the right summand of a lexicographic sum, the identity on the left. -/
def fdLexMapRight {α β δ : Type u} [LinearOrder α] [LinearOrder β] [LinearOrder δ]
    (g : β ↪o δ) : α ⊕ₗ β ↪o α ⊕ₗ δ :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.map id g (ofLex x))) (by
    intro x y h
    cases x with
    | h x =>
    cases y with
    | h y =>
    cases x with
    | inl a =>
      cases y with
      | inl b => exact Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mp h)
      | inr b => exact Sum.Lex.inl_lt_inr _ _
    | inr a =>
      cases y with
      | inl b => exact absurd h Sum.Lex.not_inr_lt_inl
      | inr b => exact Sum.Lex.inr_lt_inr_iff.mpr (g.strictMono (Sum.Lex.inr_lt_inr_iff.mp h)))


instance fdLexSum_nonempty_left {α β : Type u} [Nonempty α] : Nonempty (α ⊕ₗ β) :=
  ⟨toLex (Sum.inl (Classical.arbitrary α))⟩

/-- **A placement of the enumeration of `M₀`** (aec.tex 4015): an order presentation `E`, an
initial order `J₀` and a strong copy of `M₀` in `E(J₀)`. -/
structure MinimalData.Placement {K : AbstractElementaryClass.{u}} (D : MinimalData K) where
  /-- The order presentation used to place the pointed base. -/
  E : OrderPresentation K
  /-- The index order in which the pointed base is placed. -/
  J₀ : Type u
  order : LinearOrder J₀
  nonempty : Nonempty J₀
  /-- The distinguished embedding of the minimal base into the presented model. -/
  copy : Language.Embedding K.τ D.M0.carrier (@OrderPresentation.obj K E J₀ order nonempty).carrier
  copy_strong : K.Strong copy

attribute [instance] MinimalData.Placement.order MinimalData.Placement.nonempty

/-- The stable-diagram threshold for lists of the size of the enumeration of `M₀`
("a sufficiently large well-ordered presentation", aec.tex 4015). -/
noncomputable def MinimalData.diagramBound {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] (D : MinimalData K) : Cardinal.{u} :=
  (singleModelDataOfCategorical K).D.t (max #D.M0.carrier ℵ₀)

namespace MinimalData.Placement

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}

/-- The large order `J₀ + λ` of the placement. -/
abbrev bigOrder [CategoricalUnbounded K] (Pl : D.Placement) : Type u :=
  Pl.J₀ ⊕ₗ lvlOrder D.diagramBound

/-- The large presentation `E(J₀ + λ)` in which the enumeration is placed. -/
noncomputable def host [CategoricalUnbounded K] (Pl : D.Placement) : Model K.τ :=
  Pl.E.obj Pl.bigOrder

/-- The placed enumeration of `M₀` in the large presentation. -/
noncomputable def place [CategoricalUnbounded K] (Pl : D.Placement) :
    Language.Embedding K.τ D.M0.carrier Pl.host.carrier :=
  (Pl.E.map (fdLexInl Pl.J₀ (lvlOrder D.diagramBound))).comp Pl.copy

/-- The large presentation of a placement is in `K`. -/
theorem host_mem [CategoricalUnbounded K] (Pl : D.Placement) : K.Mem Pl.host :=
  K.strong_mem_cod Pl.place (K.strong_trans _ _ Pl.copy_strong
    (Pl.E.map_strong (fdLexInl Pl.J₀ (lvlOrder D.diagramBound))))

/-- The large presentation of a placement is above the stable-diagram threshold. -/
theorem host_card [CategoricalUnbounded K] (Pl : D.Placement) :
    D.diagramBound ≤ Model.card Pl.host := by
  have h0 : ℵ₀ ≤ D.diagramBound := by
    have := (singleModelDataOfCategorical K).D.above (max #D.M0.carrier ℵ₀) (le_max_right _ _)
    exact (le_max_right _ _).trans (le_add_self.trans this.le)
  calc D.diagramBound = #(lvlOrder D.diagramBound) := (mk_lvlOrder h0).symm
    _ ≤ #Pl.bigOrder := mk_le_of_injective (fdLexInr Pl.J₀ (lvlOrder D.diagramBound)).injective
    _ ≤ Model.card Pl.host := Pl.E.card_lower

end MinimalData.Placement

/-- **The enumeration has diagram ∆** (aec.tex 4015, 4017): the list `c` of `M₀` in `M` has the
stable diagram of the enumeration in the fixed placement. -/
def MinimalData.HasDiagram {K : AbstractElementaryClass.{u}} (D : MinimalData K) (M : Model K.τ)
    (c : Language.Embedding K.τ D.M0.carrier M.carrier) : Prop :=
  ∀ _ : CategoricalUnbounded K, ∃ h : Nonempty D.Placement,
    (singleModelDataOfCategorical K).D.SameD (Classical.choice h).host M
      (Classical.choice h).place c

namespace MinimalData

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}

/-- A model whose enumeration has diagram ∆ is in `K`. -/
theorem HasDiagram.mem [CategoricalUnbounded K] {M : Model K.τ}
    {c : Language.Embedding K.τ D.M0.carrier M.carrier} (h : D.HasDiagram M c) : K.Mem M := by
  obtain ⟨_, _, hM, _, _, _⟩ := h inferInstance
  exact hM

/-- A model whose enumeration has diagram ∆ is above the stable-diagram threshold. -/
theorem HasDiagram.card [CategoricalUnbounded K] {M : Model K.τ}
    {c : Language.Embedding K.τ D.M0.carrier M.carrier} (h : D.HasDiagram M c) :
    D.diagramBound ≤ Model.card M := by
  obtain ⟨_, _, _, _, hMc, _⟩ := h inferInstance
  exact hMc

/-- Strong maps preserve the fixed diagram (aec.tex 5304 "the stabilized K-diagrams on its
enumeration are preserved by strong maps into larger models"). -/
theorem HasDiagram_strong (D : MinimalData K) (M N : Model K.τ)
    (c : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier) (_hM : K.Mem M) (hN : K.Mem N)
    (hg : K.Strong g) (h : D.HasDiagram M c) : D.HasDiagram N (g.comp c) := by
  intro hK
  obtain ⟨hne, hd⟩ := h hK
  refine ⟨hne, ?_⟩
  have hd' := hd
  obtain ⟨_, hM', _, hMc, _⟩ := hd'
  have hNc : (singleModelDataOfCategorical K).D.t (max #D.M0.carrier ℵ₀) ≤ Model.card N :=
    hMc.trans (Cardinal.mk_le_of_injective g.injective)
  exact hd.trans ⟨hM', hN, hMc, hNc, (singleModelDataOfCategorical K).D.of_strong _ hM' hN hMc
    hNc c (g.comp c) g (le_max_right _ _) hg (fun _ => rfl)⟩

/-- A strong map carrying one copy to another carries the fixed diagram. -/
theorem HasDiagram.of_strong_eq {M N : Model K.τ}
    {c : Language.Embedding K.τ D.M0.carrier M.carrier}
    {c' : Language.Embedding K.τ D.M0.carrier N.carrier}
    (h : D.HasDiagram M c) (g : Language.Embedding K.τ M.carrier N.carrier) (hM : K.Mem M)
    (hN : K.Mem N) (hg : K.Strong g) (hc : g.comp c = c') : D.HasDiagram N c' :=
  hc ▸ D.HasDiagram_strong M N c g hM hN hg h

/-- The fixed diagram restricts to a strong submodel above the threshold containing the copy. -/
theorem HasDiagram_reflect [CategoricalUnbounded K] (D : MinimalData K) (N M : Model K.τ)
    (c : Language.Embedding K.τ D.M0.carrier N.carrier)
    (i : Language.Embedding K.τ N.carrier M.carrier) (hN : K.Mem N) (hi : K.Strong i)
    (hNc : D.diagramBound ≤ Model.card N) (h : D.HasDiagram M (i.comp c)) :
    D.HasDiagram N c := by
  intro hK
  obtain ⟨hne, hd⟩ := h hK
  refine ⟨hne, ?_⟩
  have hd' := hd
  obtain ⟨_, hM, _, hMc, _⟩ := hd'
  have hs : (singleModelDataOfCategorical K).D.SameD N M c (i.comp c) :=
    ⟨hN, hM, hNc, hMc, (singleModelDataOfCategorical K).D.of_strong _ hN hM hNc hMc c
      (i.comp c) i (le_max_right _ _) hi (fun _ => rfl)⟩
  exact hd.trans hs.symm

/-- Two enumerations with the fixed diagram have the same stable diagram. -/
theorem HasDiagram.sameD [CategoricalUnbounded K] {M N : Model K.τ}
    {c : Language.Embedding K.τ D.M0.carrier M.carrier}
    {d : Language.Embedding K.τ D.M0.carrier N.carrier}
    (hM : D.HasDiagram M c) (hN : D.HasDiagram N d) :
    (singleModelDataOfCategorical K).D.SameD M N c d := by
  obtain ⟨h1, d1⟩ := hM inferInstance
  obtain ⟨h2, d2⟩ := hN inferInstance
  exact d1.symm.trans d2

/-- The fixed placement itself has the fixed diagram. -/
theorem Placement.fixed_hasDiagram [CategoricalUnbounded K] (h : Nonempty D.Placement) :
    D.HasDiagram (Classical.choice h).host (Classical.choice h).place := by
  intro hK
  exact ⟨h, (Classical.choice h).host_mem, (Classical.choice h).host_mem,
    (Classical.choice h).host_card, (Classical.choice h).host_card,
    (singleModelDataOfCategorical K).D.refl (le_max_left _ _) _ _ _⟩

/-- A presentation extending the placement after its initial order has the fixed diagram, once
the placement has it: the large presentation and `E(I)` embed into a common presentation over
`J₀` ("The initial supporting positions of this placement will be held fixed in later order
presentations", aec.tex 4015). -/
theorem Placement.hasDiagram_extend [CategoricalUnbounded K] (Pl : D.Placement)
    (hPl : D.HasDiagram Pl.host Pl.place) {I R : Type u} [LinearOrder I] [Nonempty I]
    [LinearOrder R] (ι : Pl.J₀ ↪o I) (φ : I ↪o Pl.J₀ ⊕ₗ R)
    (hφ : ∀ j, φ (ι j) = toLex (Sum.inl j))
    (hI : D.diagramBound ≤ Model.card (Pl.E.obj I)) :
    D.HasDiagram (Pl.E.obj I) ((Pl.E.map ι).comp Pl.copy) := by
  let Λ := lvlOrder D.diagramBound
  let f : Pl.bigOrder ↪o Pl.J₀ ⊕ₗ (Λ ⊕ₗ R) := fdLexMapRight (fdLexInl Λ R)
  let g : I ↪o Pl.J₀ ⊕ₗ (Λ ⊕ₗ R) := φ.trans (fdLexMapRight (fdLexInr Λ R))
  have hfg : (fdLexInl Pl.J₀ Λ).trans f = ι.trans g := by
    ext j
    simp only [RelEmbedding.coe_trans, Function.comp_apply, g, f, hφ]
    rfl
  have hA : K.Mem (Pl.E.obj (Pl.J₀ ⊕ₗ (Λ ⊕ₗ R))) := K.strong_mem_cod _ (Pl.E.map_strong f)
  have hIm : K.Mem (Pl.E.obj I) :=
    K.strong_mem_cod _ (K.strong_trans _ _ Pl.copy_strong (Pl.E.map_strong ι))
  have h1 := D.HasDiagram_strong _ _ _ (Pl.E.map f) hPl.mem hA (Pl.E.map_strong f) hPl
  have key : (Pl.E.map f).comp Pl.place = (Pl.E.map g).comp ((Pl.E.map ι).comp Pl.copy) := by
    ext a
    change Pl.E.map f (Pl.E.map (fdLexInl Pl.J₀ Λ) (Pl.copy a)) =
      Pl.E.map g (Pl.E.map ι (Pl.copy a))
    rw [← Language.Embedding.comp_apply (Pl.E.map f), ← Pl.E.map_comp,
      ← Language.Embedding.comp_apply (Pl.E.map g), ← Pl.E.map_comp, hfg]
  rw [key] at h1
  exact D.HasDiagram_reflect _ _ _ (Pl.E.map g) hIm (Pl.E.map_strong g) hI h1

end MinimalData

end
end AEC
