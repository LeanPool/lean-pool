/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Embed
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Witness

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:314-317
- step: for a fixed frozen record, an unequal comparison in any valid configuration differs on
  designated parameter terms supported on a set of positions of bounded cardinality.
- excerpt: aec.tex 4746 "Coordinatewise domination between the two valid configurations gives the
  embedding just constructed, so the query witnessing inequality in the smaller configuration still
  witnesses inequality after that embedding."; 4748 "An unequal comparison in any valid
  configuration therefore differs on a designated parameter query of at most that bounded
  cardinality, retaining c as fixed data."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses
  `infra_12_5_embed`, `infra_12_5_witness`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_small {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)
    (D : StableDiagram K) {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))
    (F : CFrozen E.lab E.arity σ m) :
    ∃ b : Cardinal.{u}, ∀ {I L : Type u} [LinearOrder I] [Nonempty I] [LinearOrder L] (κ : I →
      Fin m),
      Monotone κ → ∀ (e : I ↪o L) (ιT : ↥F.F.T ↪o L),
      (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) →
      (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) →
      (∀ (c : LowerSet ↥F.F.T) (col : Fin m), ∃ o : Ordinal.{u},
        Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
          (o.ToType ×ₗ ULift.{u} ℚ))) →
      ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
          Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
        { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) } {t | Designated 𝒜 κ t} →
      ∃ X : Set I, #X ≤ b ∧
        ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
            Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
          { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
          {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
  classical
  obtain ⟨b, hb⟩ := infra_12_5_witness E D 𝒜 F
  refine ⟨b, ?_⟩
  intro I L _ _ _ κ hκ e ιT hbase hcol hcomp hbad
  -- restrict the joint order to the union of `T` and of the base
  let L' : Set L := Set.range ιT ∪ Set.range e
  let incl : ↥L' ↪o L := OrderEmbedding.subtype (· ∈ L')
  let e' : I ↪o ↥L' :=
    OrderEmbedding.ofMapLEIff (fun i => (⟨e i, Or.inr ⟨i, rfl⟩⟩ : ↥L')) fun a b => e.le_iff_le
  let ιT' : ↥F.F.T ↪o ↥L' :=
    OrderEmbedding.ofMapLEIff (fun t => (⟨ιT t, Or.inl ⟨t, rfl⟩⟩ : ↥L')) fun a b => ιT.le_iff_le
  have hiff : ∀ (c : LowerSet ↥F.F.T) (col : Fin m) (i : I),
      (e' i ∉ Set.range ιT' ∧ OrderAmalgam.cut ιT' (e' i) = c ∧ κ i = col) ↔
        (e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col) := by
    intro c col i
    have h1 : e' i ∈ Set.range ιT' ↔ e i ∈ Set.range ιT :=
      ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
    have h2 : OrderAmalgam.cut ιT' (e' i) = OrderAmalgam.cut ιT (e i) := by
      ext t
      exact Iff.rfl
    rw [h1, h2]
  let W₀ : RLayout F (fun c => Classical.choose (hcomp c.1 c.2)) :=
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
      comp := fun c col => by
        obtain ⟨φ⟩ := Classical.choose_spec (hcomp c col)
        exact ⟨({ toEquiv := Equiv.subtypeEquivRight (hiff c col), map_rel_iff' := Iff.rfl } :
          {i : I // e' i ∉ Set.range ιT' ∧ OrderAmalgam.cut ιT' (e' i) = c ∧ κ i = col} ≃o
            {i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col}).trans φ⟩ }
  have hW₀ : ¬ W₀.plc.AgreeOnTerms E D W₀.plc' {t | Designated 𝒜 W₀.κ t} := by
    intro hag
    exact hbad (hag.along incl incl (fun i => rfl) (fun i => rfl) (fun a => rfl) (fun a => rfl))
  obtain ⟨v, hvw, W, hWbad, hWcard⟩ := hb _ ⟨W₀, hW₀⟩
  obtain ⟨hI, hL, hcomm, hT, hκI⟩ := infra_12_5_embed W W₀ hvw
  refine ⟨Set.range hI, mk_range_le.trans hWcard, fun hag => hWbad ?_⟩
  refine Placement.AgreeOnTerms.of_base_change hI (hL.trans incl) (hL.trans incl) ?_ ?_ ?_ ?_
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

end
end AEC
