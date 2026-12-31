/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section4.PlacedTesting

/-!
# Uniform testing on designated parts (Proposition 6.3 for layouts with designated term parts)

Lemma 8.4's layout (8) "has two well-ordered horizontal segments with designated term parts.
Proposition 6.3 gives a bound depending on the candidate arity and the fixed template, not on
H, H' or V", and Lemma 12.5 is the same statement for rationally tiled layouts. This file
proves the well-ordered version (Proposition 4.8 for designated parts) for an order `I` whose
positions carry a monotone colour in `Fin m`, a *part* being a set of colours.

* `Designated 𝒜 κ t`: the label of `t` and all its positions lie in one part `(Λ, A) ∈ 𝒜`: a set
  of labels and a set of colours.
* `Placement.AgreeOnTerms`: the same natural diagram with every list of terms from a set.
* `CLayout`: Proposition 4.8's layouts with a frozen colouring of the base positions of `T`; the
  components of `I \ T` are cut by colour as well, so a configuration embedding preserves colours
  and hence designated terms (`CLayout.exists_embedding`).
* `exists_designatedTester`: the testing bound `g`; two placements of a tuple of length at most
  `σ` over a coloured well-order that agree on every set of at most `g σ` designated terms agree
  on all designated terms.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-! ## Designated terms and agreement on a set of terms -/

section Designated

variable {lab : Type u} {arity : lab → ℕ} {I : Type u} [LinearOrder I] {m : ℕ}

/-- A term is *designated* when its label lies in the labels and all its positions lie in the
colours of one part `(Λ, A) ∈ 𝒜`. (The labels carry the sort of a term, so a part may also single
out a vertex of a system.) -/
def Designated (𝒜 : Set (Set lab × Set (Fin m))) (κ : I → Fin m)
    (t : SupportTerm lab arity I) : Prop :=
  ∃ P ∈ 𝒜, t.label ∈ P.1 ∧ ∀ k, κ (t.pos k) ∈ P.2

theorem Designated.along {J : Type u} [LinearOrder J] {𝒜 : Set (Set lab × Set (Fin m))}
    {κ : I → Fin m} {κ' : J → Fin m} (h : I ↪o J) (hκ : ∀ i, κ' (h i) = κ i)
    {t : SupportTerm lab arity I} (ht : Designated 𝒜 κ t) :
    Designated 𝒜 κ' (SupportTerm.along h t) := by
  obtain ⟨P, hP, hl, hk⟩ := ht
  exact ⟨P, hP, hl, fun k => by simpa [SupportTerm.along, hκ] using hk k⟩

end Designated

section Agree

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K) (D : StableDiagram K)
variable {I I₁ I₂ : Type u} [LinearOrder I] [LinearOrder I₁] [LinearOrder I₂]
  [Nonempty I] [Nonempty I₁] [Nonempty I₂] {α : Type u}

/-- **Agreement on a set `Y` of terms.** The placements have the same natural diagram with every
list of parameters from `Y`. -/
def Placement.AgreeOnTerms (P P' : Placement E.lab E.arity I α)
    (Y : Set (SupportTerm E.lab E.arity I)) : Prop :=
  ∀ ⦃β : Type u⦄ (par : β → SupportTerm E.lab E.arity I) (τ : Cardinal.{u}) (_ : aleph0 ≤ τ)
    (hj : #(α ⊕ β) ≤ τ), (∀ b, par b ∈ Y) →
    SameNaturalDiagram K E D τ hj (P.joint par) (P'.joint par)

variable {E D}


omit [Nonempty I] in
/-- Agreement is preserved by extending the orders of the two placements. -/
theorem Placement.AgreeOnTerms.along {P₁ P₁' P₂ P₂' : Placement E.lab E.arity I α}
    {Y : Set (SupportTerm E.lab E.arity I)} (hag : P₁.AgreeOnTerms E D P₁' Y)
    (h : P₁.J ↪o P₂.J) (h' : P₁'.J ↪o P₂'.J)
    (hf : ∀ i, h (P₁.f i) = P₂.f i) (hf' : ∀ i, h' (P₁'.f i) = P₂'.f i)
    (hz : ∀ a, SupportTerm.along h (P₁.z a) = P₂.z a)
    (hz' : ∀ a, SupportTerm.along h' (P₁'.z a) = P₂'.z a) :
    P₂.AgreeOnTerms E D P₂' Y := by
  intro β par τ hτ hj hpar
  have h1 := (hag par τ hτ hj hpar).along hτ h h'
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

omit [Nonempty I₁] [Nonempty I₂] in
/-- **Natural diagrams respect embeddings of configurations.** If a configuration over `I₁`
embeds into one over `I₂`, preserving the base positions and the placed tuples, then agreement
on a set of terms of `I₂` containing the images of the terms of `Y` gives agreement on `Y`. -/
theorem Placement.AgreeOnTerms.of_base_change {P₁ P₁' : Placement E.lab E.arity I₁ α}
    {P₂ P₂' : Placement E.lab E.arity I₂ α} (hI : I₁ ↪o I₂) (h : P₁.J ↪o P₂.J)
    (h' : P₁'.J ↪o P₂'.J)
    (hf : ∀ i, h (P₁.f i) = P₂.f (hI i)) (hf' : ∀ i, h' (P₁'.f i) = P₂'.f (hI i))
    (hz : ∀ a, SupportTerm.along h (P₁.z a) = P₂.z a)
    (hz' : ∀ a, SupportTerm.along h' (P₁'.z a) = P₂'.z a)
    {Y₁ : Set (SupportTerm E.lab E.arity I₁)} {Y₂ : Set (SupportTerm E.lab E.arity I₂)}
    (hY : ∀ t ∈ Y₁, SupportTerm.along hI t ∈ Y₂) (hag : P₂.AgreeOnTerms E D P₂' Y₂) :
    P₁.AgreeOnTerms E D P₁' Y₁ := by
  intro β par τ hτ hj hpar
  have h2 := hag (fun b => SupportTerm.along hI (par b)) τ hτ hj fun b => hY _ (hpar b)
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
  exact sameNaturalDiagram_of_along h h' h2

end Agree

/-! ## Coloured frozen data and layouts -/

/-- **Coloured frozen data.** Frozen data of two placements together with the colour of every
base position of `T`. -/
structure CFrozen (lab : Type u) (arity : lab → ℕ) (σ : Cardinal.{u}) (m : ℕ) where
  /-- The fixed labeled data over which the new tuple is compared. -/
  F : FrozenData lab arity σ
  /-- The color assigned to each position of the fixed base. -/
  col : ↥F.base → Fin m

/-- **A coloured configuration with frozen data `F` and slot lengths `v`.** As `Layout`, but the
base order carries a monotone colouring `κ` extending the frozen colours of `T`, and the
component of `I \ T` in each strict cut `c` of `T` is cut again by colour: its part of colour
`col` is a well-order of length `v (c, col)`. -/
structure CLayout {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ}
    (F : CFrozen lab arity σ m) (v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}) where
  /-- The index order carrying the realized tuple. -/
  I : Type u
  /-- The ambient order into which the base and tuple indices are embedded. -/
  L : Type u
  [ordI : LinearOrder I]
  [ordL : LinearOrder L]
  [neI : Nonempty I]
  /-- The embedding of tuple indices into the ambient order. -/
  e : I ↪o L
  /-- The embedding of the frozen base into the same ambient order. -/
  ιT : ↥F.F.T ↪o L
  /-- The color of a tuple-index position. -/
  κ : I → Fin m
  κ_mono : Monotone κ
  cover : ∀ x : L, x ∈ Set.range ιT ∨ x ∈ Set.range e
  base_iff : ∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base
  base_col : ∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩
  comp : ∀ (c : LowerSet ↥F.F.T) (col : Fin m),
    Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
      (v (c, col)).ToType)

attribute [instance] CLayout.ordI CLayout.ordL CLayout.neI

namespace CLayout

variable {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ} {F : CFrozen lab arity σ m}

/-- The first placement of a coloured layout. -/
@[reducible] def plc {v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : CLayout F v) :
    Placement lab arity W.I ↥F.F.A where
  J := W.L
  f := W.e
  z := fun a => SupportTerm.along W.ιT (F.F.z a)

/-- The second placement of a coloured layout. -/
@[reducible] def plc' {v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : CLayout F v) :
    Placement lab arity W.I ↥F.F.A where
  J := W.L
  f := W.e
  z := fun a => SupportTerm.along W.ιT (F.F.z' a)

/-- **Coordinatewise domination gives a colour-preserving order embedding** of the smaller
configuration into the larger one, fixing `T` and preserving the base positions. -/
theorem exists_embedding {v w : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : CLayout F v)
    (W' : CLayout F w) (hvw : ∀ c, v c ≤ w c) :
    ∃ (hI : W.I ↪o W'.I) (hL : W.L ↪o W'.L),
      (∀ i, hL (W.e i) = W'.e (hI i)) ∧ (∀ t, hL (W.ιT t) = W'.ιT t) ∧
        ∀ i, W'.κ (hI i) = W.κ i := by
  classical
  -- the components embed slot by slot
  have hψ : ∀ c col, Nonempty
      ({i : W.I // W.e i ∉ Set.range W.ιT ∧ OrderAmalgam.cut W.ιT (W.e i) = c ∧ W.κ i = col} ↪o
        {i : W'.I // W'.e i ∉ Set.range W'.ιT ∧ OrderAmalgam.cut W'.ιT (W'.e i) = c ∧
          W'.κ i = col}) := by
    intro c col
    obtain ⟨a⟩ := W.comp c col
    obtain ⟨b⟩ := W'.comp c col
    have hle : Ordinal.type (α := (v (c, col)).ToType) (· < ·) ≤
        Ordinal.type (α := (w (c, col)).ToType) (· < ·) := by
      rw [Ordinal.type_toType, Ordinal.type_toType]
      exact hvw (c, col)
    obtain ⟨n⟩ := Ordinal.type_le_iff.mp hle
    exact ⟨(a.toOrderEmbedding.trans n.toOrderEmbedding).trans b.symm.toOrderEmbedding⟩
  let ψ := fun c col => Classical.choice (hψ c col)
  -- the map of the base orders
  have hIex : ∀ i : W.I, ∃ i' : W'.I,
      (∀ t, W.ιT t = W.e i → W'.e i' = W'.ιT t) ∧
      (∀ (h : W.e i ∉ Set.range W.ιT) (c : LowerSet ↥F.F.T) (col : Fin m)
        (hc : OrderAmalgam.cut W.ιT (W.e i) = c) (hcol : W.κ i = col),
        i' = (ψ c col ⟨i, h, hc, hcol⟩).val) ∧ W'.κ i' = W.κ i := by
    intro i
    by_cases h : W.e i ∈ Set.range W.ιT
    · obtain ⟨t, ht⟩ := h
      have hb : t ∈ F.F.base := (W.base_iff t).mp ⟨i, ht.symm⟩
      obtain ⟨i', hi'⟩ := (W'.base_iff t).mpr hb
      refine ⟨i', fun t' ht' => ?_, fun h' => absurd ⟨t, ht⟩ h', ?_⟩
      · rw [hi', W.ιT.injective (ht'.trans ht.symm)]
      · rw [W'.base_col i' t hb hi', W.base_col i t hb ht.symm]
    · refine ⟨(ψ _ _ ⟨i, h, rfl, rfl⟩).val, fun t ht => absurd ⟨t, ht⟩ h,
        fun h' c col hc hcol => ?_, (ψ _ _ ⟨i, h, rfl, rfl⟩).property.2.2⟩
      subst hc
      subst hcol
      rfl
  choose hI hI_T hI_N hI_κ using hIex
  have hI_N' : ∀ i, W.e i ∉ Set.range W.ιT → W'.e (hI i) ∉ Set.range W'.ιT ∧
      OrderAmalgam.cut W'.ιT (W'.e (hI i)) = OrderAmalgam.cut W.ιT (W.e i) := by
    intro i h
    rw [hI_N i h _ _ rfl rfl]
    exact ⟨(ψ _ _ ⟨i, h, rfl, rfl⟩).property.1, (ψ _ _ ⟨i, h, rfl, rfl⟩).property.2.1⟩
  -- the map of the joint orders
  have hLex : ∀ x : W.L, ∃ y : W'.L,
      (∀ t, W.ιT t = x → y = W'.ιT t) ∧ (∀ i, W.e i = x → y = W'.e (hI i)) := by
    intro x
    by_cases hx : x ∈ Set.range W.ιT
    · obtain ⟨t, rfl⟩ := hx
      refine ⟨W'.ιT t, fun t' ht' => by rw [W.ιT.injective ht'], fun i hi => ?_⟩
      exact (hI_T i t hi.symm).symm
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      refine ⟨W'.e (hI i), fun t ht => absurd ⟨t, ht⟩ hx, fun i' hi' => ?_⟩
      rw [W.e.injective hi']
  choose hL hL_T hL_e using hLex
  have hLmono : StrictMono hL := by
    intro x y hxy
    by_cases hx : x ∈ Set.range W.ιT <;> by_cases hy : y ∈ Set.range W.ιT
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      rw [hL_T _ s rfl, hL_T _ t rfl]
      exact W'.ιT.lt_iff_lt.mpr (W.ιT.lt_iff_lt.mp hxy)
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := (W.cover y).resolve_left hy
      rw [hL_T _ s rfl, hL_e _ j rfl]
      have hs : s ∈ OrderAmalgam.cut W.ιT (W.e j) := OrderAmalgam.mem_cut.mpr hxy
      rw [← (hI_N' j hy).2] at hs
      exact OrderAmalgam.mem_cut.mp hs
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      obtain ⟨t, rfl⟩ := hy
      rw [hL_e _ i rfl, hL_T _ t rfl]
      have ht : t ∉ OrderAmalgam.cut W.ιT (W.e i) :=
        fun h => lt_asymm (OrderAmalgam.mem_cut.mp h) hxy
      rw [← (hI_N' i hx).2] at ht
      have hle : W'.e (hI i) ≤ W'.ιT t :=
        not_lt.mp fun h => ht (OrderAmalgam.mem_cut.mpr h)
      exact lt_of_le_of_ne hle fun heq => (hI_N' i hx).1 ⟨t, heq.symm⟩
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      obtain ⟨j, rfl⟩ := (W.cover y).resolve_left hy
      rw [hL_e _ i rfl, hL_e _ j rfl]
      have hij : i < j := W.e.lt_iff_lt.mp hxy
      by_cases hc : OrderAmalgam.cut W.ιT (W.e i) = OrderAmalgam.cut W.ιT (W.e j)
      · by_cases hcol : W.κ i = W.κ j
        · rw [hI_N i hx _ _ rfl rfl, hI_N j hy _ _ hc.symm hcol.symm]
          refine W'.e.lt_iff_lt.mpr ?_
          exact (ψ (OrderAmalgam.cut W.ιT (W.e i)) (W.κ i)).lt_iff_lt.mpr
            (show (⟨i, hx, rfl, rfl⟩ : {x : W.I // W.e x ∉ Set.range W.ιT ∧
              OrderAmalgam.cut W.ιT (W.e x) = OrderAmalgam.cut W.ιT (W.e i) ∧
              W.κ x = W.κ i}) < ⟨j, hy, hc.symm, hcol.symm⟩ from hij)
        · have hκlt : W.κ i < W.κ j := lt_of_le_of_ne (W.κ_mono hij.le) hcol
          refine W'.e.lt_iff_lt.mpr ?_
          by_contra hge
          have hle := W'.κ_mono (not_lt.mp hge)
          rw [hI_κ, hI_κ] at hle
          exact absurd hκlt (not_lt.mpr hle)
      · have hle : OrderAmalgam.cut W.ιT (W.e i) ≤ OrderAmalgam.cut W.ιT (W.e j) :=
          OrderAmalgam.cut_mono W.ιT hxy.le
        have hex : ∃ t, t ∈ OrderAmalgam.cut W.ιT (W.e j) ∧
            t ∉ OrderAmalgam.cut W.ιT (W.e i) := by
          by_contra hne
          push Not at hne
          exact hc (le_antisymm hle fun t ht => hne t ht)
        obtain ⟨t, htj, hti⟩ := hex
        rw [← (hI_N' i hx).2] at hti
        rw [← (hI_N' j hy).2] at htj
        exact lt_of_le_of_lt (not_lt.mp fun h => hti (OrderAmalgam.mem_cut.mpr h))
          (OrderAmalgam.mem_cut.mp htj)
  have hcomm : ∀ i, hL (W.e i) = W'.e (hI i) := fun i => hL_e _ i rfl
  have hImono : StrictMono hI := by
    intro i j hij
    refine W'.e.lt_iff_lt.mp ?_
    rw [← hcomm, ← hcomm]
    exact hLmono (W.e.lt_iff_lt.mpr hij)
  exact ⟨OrderEmbedding.ofStrictMono hI hImono, OrderEmbedding.ofStrictMono hL hLmono,
    fun i => hcomm i, fun t => hL_T _ t rfl, fun i => hI_κ i⟩

end CLayout

/-! ## The witnesses of Lemma 4.7 and the testing bound -/

section Bound

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K) (D : StableDiagram K)
  {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))


/-- The number of terms with support in a set `X` of positions. -/
theorem mk_terms_le {lab : Type u} {arity : lab → ℕ} {I : Type u} [LinearOrder I] (X : Set I) :
    #{t : SupportTerm lab arity I // termSupport t ⊆ X} ≤ max (max #X #lab) aleph0 := by
  classical
  let f : {t : SupportTerm lab arity I // termSupport t ⊆ X} →
      Σ l : lab, (Fin (arity l) → ↥X) := fun t =>
    ⟨t.val.label, fun k => ⟨t.val.pos k, t.property (Set.mem_range_self k)⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨l₁, p₁, m₁⟩, ht⟩ ⟨⟨l₂, p₂, m₂⟩, hs⟩ h
    have hl : l₁ = l₂ := congrArg Sigma.fst h
    subst hl
    have h3 := eq_of_heq (Sigma.mk.inj h).2
    have hp : p₁ = p₂ := funext fun k => congrArg Subtype.val (congr_fun h3 k)
    subst hp
    rfl
  have hc : ∀ l : lab, #(Fin (arity l) → ↥X) ≤ max #X aleph0 := fun l => by
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id', Cardinal.mk_fin, Cardinal.lift_natCast]
    exact power_nat_le_max.trans (by simp)
  calc #{t : SupportTerm lab arity I // termSupport t ⊆ X}
      ≤ #(Σ l : lab, (Fin (arity l) → ↥X)) := Cardinal.mk_le_of_injective hf
    _ = Cardinal.sum fun l : lab => #(Fin (arity l) → ↥X) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum fun _ : lab => max #X aleph0 := Cardinal.sum_le_sum _ _ hc
    _ = #lab * max #X aleph0 := Cardinal.sum_const' _ _
    _ ≤ max (max #X #lab) aleph0 := by
        refine (mul_le_max _ _).trans ?_
        exact max_le (max_le (le_max_of_le_left (le_max_right _ _))
          (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))) (le_max_right _ _)

end Bound

/-! ## Uniform testing on designated parts -/

section Testing

variable {K : AbstractElementaryClass.{u}} {E : OrderPresentation K} {D : StableDiagram K}
  {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))
  {I : Type u} [LinearOrder I] [Nonempty I] {L : Type u} [LinearOrder L]
  {α α' : Type u} {σ : Cardinal.{u}}

omit [Nonempty I] in
/-- Agreement passes to reindexings of the placed tuples. -/
theorem Placement.AgreeOnTerms.reindex [CategoricalUnbounded K]
    {P P' : Placement E.lab E.arity I α} {Y : Set (SupportTerm E.lab E.arity I)}
    (h : P.AgreeOnTerms E D P' Y) (ε : α' → α) :
    (P.reindex ε).AgreeOnTerms E D (P'.reindex ε) Y := by
  intro β par τ hτ hj hpar
  have h1 := h par (τ ⊔ #(α ⊕ β)) (hτ.trans le_sup_left) le_sup_right hpar
  have h2 := h1.relevel (hτ.trans le_sup_left) hτ hj (Sum.map ε id)
  rw [Placement.reindex_joint, Placement.reindex_joint]
  exact h2

variable [WellFoundedLT I]


end Testing

end
end AEC
