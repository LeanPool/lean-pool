/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.StrictTree
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeRoot
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeExtend
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeSucc
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeLimit
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeUnion

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:136
- step: (t3) the recursion: a stage of strict height succ ε exists, by Zorn's lemma on stages of
  strict heights in [1, succ ε] ordered by agreement (chains: unions; a maximal stage of height ℓ ≤
  ε would extend by a successor or limit top level).
- excerpt: aec.tex 4706 "Suppose the objects at level i have been constructed."; 4716 "Thus the
  invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages
  `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2
  limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top
  level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn
  `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ε as a BranchTree
  `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal


theorem infra_12_3_tree_zorn (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    (hplus : ∀ {C : GeometricSystem K m L} {PC : C.IsPointed D}
      {f' : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
      ∀ (ch : BranchChildren D SD Q μ β PC f'), PlusBoundaryExt ch)
    (hlim : ChainUnionAt D m L μ) (tailEpsilon : Ordinal.{u})
      (htailEpsilon : tailEpsilon.card < μ) :
    Nonempty (StrictTree K D SD L Q μ (Order.succ tailEpsilon) β X PX f) := by
  classical
  have trans : ∀ {a b c : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f},
      StrictTree.Agrees a b → StrictTree.Agrees b c → StrictTree.Agrees a c := by
    rintro ⟨la, a⟩ ⟨lb, b⟩ ⟨lc, c⟩ ⟨h1, e1⟩ ⟨h2, e2⟩
    refine ⟨h1.trans h2, ?_⟩
    simp only at h1 h2 e1 e2 ⊢
    rw [← StrictTree.restrict_restrict h1 h2 c, e2, e1]
  obtain ⟨T1⟩ := infra_12_3_tree_root K D SD PX hX f (β := β) (Q := Q)
  have bound : ∀ c : Set {a : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f //
      1 ≤ a.1 ∧ a.1 ≤ Order.succ tailEpsilon},
      IsChain (fun x y => StrictTree.Agrees x.val y.val) c →
      ∃ ub : {a : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f //
        1 ≤ a.1 ∧ a.1 ≤ Order.succ tailEpsilon}, ∀ a ∈ c, StrictTree.Agrees a.val ub.val := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨⟨1, T1⟩, le_rfl, by simp⟩,
        fun a ha => ha.elim⟩
    have hS : IsChain StrictTree.Agrees (Subtype.val '' c) :=
      IsChain.image_of_map_rel _ _ Subtype.val (fun _ _ h => h) hc
    obtain ⟨v, hv⟩ := infra_12_3_tree_union (Subtype.val '' c) hS (hne.image _)
      (Order.succ tailEpsilon)
      (by rintro _ ⟨a, -, rfl⟩; exact a.property.2)
    obtain ⟨a0, ha0⟩ := hne
    refine ⟨⟨⟨min v.1 (Order.succ tailEpsilon), v.2.restrict (min_le_left _ _)⟩,
      le_min ((a0.property.1).trans (hv a0.val ⟨a0, ha0, rfl⟩).1)
        (a0.property.1.trans a0.property.2),
        min_le_right _ _⟩, ?_⟩
    intro a ha
    obtain ⟨h0, e⟩ := hv a.val ⟨a, ha, rfl⟩
    exact ⟨le_min h0 a.property.2, e⟩
  obtain ⟨⟨⟨ℓ, T⟩, h1, h2⟩, hm⟩ := exists_maximal_of_chains_bounded bound (fun h h' => trans h h')
  simp only at h1 h2 hm
  have hpos : 0 < ℓ := lt_of_lt_of_le zero_lt_one h1
  by_cases hle : ℓ ≤ tailEpsilon
  · exfalso
    have top : Nonempty T.TopData := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit ℓ with h0 | ⟨i, rfl⟩ | hlimℓ
      · exact absurd h0 hpos.ne'
      · exact infra_12_3_tree_succ K D SD PX hX f ch0 hret hplus T
      · exact infra_12_3_tree_limit K D SD hlim T hlimℓ ((Ordinal.card_le_card hle).trans_lt
        htailEpsilon)
    obtain ⟨top⟩ := top
    obtain ⟨T', hT'⟩ := infra_12_3_tree_extend T hpos top
    have := hm ⟨⟨Order.succ ℓ, T'⟩, h1.trans (Order.le_succ ℓ), Order.succ_le_succ hle⟩
      ⟨Order.le_succ ℓ, hT'⟩
    exact absurd this.1 (not_le.mpr (Order.lt_succ ℓ))
  · exact ⟨T.restrict (Order.succ_le_of_lt (not_le.mp hle))⟩

end
end AEC
