/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-173
- step: (t3c) a nonempty chain of stages (ordered by agreement), of bounded heights, has an upper
  bound: the stage of strict height the supremum of the heights whose level i is that of any member
  of height > i.
- excerpt: aec.tex 4716 "take unions along each branch and in the reference chain"; 4698 "Those
  images will be retained at all later stages."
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

universe u v w

open FirstOrder Cardinal


private theorem treeFieldCongr {A : Sort v} {B : A → Sort w} (f : ∀ a, B a)
    {a b : A} (h : a = b) : HEq (f a) (f b) := by
  cases h
  rfl

private theorem treeAgreesTrans {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier}
    {a b c : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f} :
    StrictTree.Agrees a b → StrictTree.Agrees b c → StrictTree.Agrees a c := by
  rcases a with ⟨la, a⟩
  rcases b with ⟨lb, b⟩
  rcases c with ⟨lc, c⟩
  rintro ⟨h1, e1⟩ ⟨h2, e2⟩
  refine ⟨h1.trans h2, ?_⟩
  simp only at h1 h2 e1 e2 ⊢
  rw [← StrictTree.restrict_restrict h1 h2 c, e2, e1]

private theorem treePairUpper {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier}
    {S : Set (Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f)}
    (hS : IsChain StrictTree.Agrees S) :
    ∀ a ∈ S, ∀ b ∈ S, ∃ m ∈ S, StrictTree.Agrees a m ∧ StrictTree.Agrees b m := by
  classical
  intro a ha b hb
  by_cases hab : a = b
  · subst hab; exact ⟨a, ha, ⟨le_rfl, rfl⟩, ⟨le_rfl, rfl⟩⟩
  rcases hS ha hb hab with h | h
  · exact ⟨b, hb, h, ⟨le_rfl, rfl⟩⟩
  · exact ⟨a, ha, ⟨le_rfl, rfl⟩, h⟩

private theorem treeTripleUpper {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier}
    {S : Set (Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f)}
    (hS : IsChain StrictTree.Agrees S) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∃ m ∈ S, StrictTree.Agrees a m ∧
    StrictTree.Agrees b m ∧ StrictTree.Agrees c m := by
  intro a ha b hb c hc
  obtain ⟨m1, hm1, h1, h2⟩ := treePairUpper hS a ha b hb
  obtain ⟨m, hm, h3, h4⟩ := treePairUpper hS m1 hm1 c hc
  exact ⟨m, hm, treeAgreesTrans h1 h3, treeAgreesTrans h2 h3, h4⟩

private theorem treeAgreesOfHeight {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier}
    {a b : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f}
    (h : StrictTree.Agrees a b) (e : b.1 = a.1) : StrictTree.Agrees b a := by
  obtain ⟨la, A⟩ := a
  obtain ⟨lb, B⟩ := b
  obtain ⟨hle, hrestrict⟩ := h
  change lb = la at e
  subst lb
  change B = A at hrestrict
  exact ⟨le_rfl, hrestrict.symm⟩

theorem infra_12_3_tree_union {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier}
    (S : Set (Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f))
    (hS : IsChain StrictTree.Agrees S) (hne : S.Nonempty) (B : Ordinal.{u})
    (hB : ∀ a ∈ S, a.1 ≤ B) :
    ∃ v : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f, ∀ a ∈ S,
      StrictTree.Agrees a v := by
  classical
  have hbdd : BddAbove (Sigma.fst '' S) := ⟨B, by rintro _ ⟨a, ha, rfl⟩; exact hB a ha⟩
  have hle : ∀ a ∈ S, a.1 ≤ sSup (Sigma.fst '' S) := fun a ha => le_csSup hbdd ⟨a, ha, rfl⟩
  by_cases hatt : ∃ a ∈ S, a.1 = sSup (Sigma.fst '' S)
  · obtain ⟨⟨la, A⟩, ha, hal⟩ := hatt
    refine ⟨⟨la, A⟩, fun b hb => ?_⟩
    obtain ⟨m, hm, hb', ha'⟩ := treePairUpper hS b hb _ ha
    exact treeAgreesTrans hb' (treeAgreesOfHeight ha'
      (le_antisymm (hal ▸ hle _ hm) ha'.1))
  have hex : ∀ i : Ordinal.{u}, ∃ a, a ∈ S ∧ (i < sSup (Sigma.fst '' S) → i < a.1) := by
    intro i
    by_cases hi : i < sSup (Sigma.fst '' S)
    · obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hne.image _) hi
      exact ⟨a, ha, fun _ => h⟩
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, fun h => (hi h).elim⟩
  obtain ⟨sel⟩ : Nonempty (∀ i : Ordinal.{u},
      {a : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f // a ∈ S ∧
        (i < sSup (Sigma.fst '' S) → i < a.1)}) :=
    ⟨fun i => ⟨_, Classical.choose_spec (hex i)⟩⟩
  have overlap (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f)
      (hp : p ∈ S) (hq : q ∈ S) :
      p.2.restrict (min_le_left p.1 q.1) = q.2.restrict (min_le_right p.1 q.1) := by
    obtain ⟨lp, P⟩ := p
    obtain ⟨lq, P'⟩ := q
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := treePairUpper hS _ hp _ hq
    dsimp only at h1 h2 e1 e2
    subst e1 e2
    rfl
  have eC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1)
      (η : Set.Iio i → Bool), p.2.C i hpi η = q.2.C i hqi η := by
    intro p q hp hq i hpi hqi η
    exact congrArg (fun T => T.C i (lt_min hpi hqi) η) (overlap p q hp hq)
  have eR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1),
      p.2.R i hpi = q.2.R i hqi := by
    intro p q hp hq i hpi hqi
    exact congrArg (fun T => T.R i (lt_min hpi hqi)) (overlap p q hp hq)
  have gPC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool),
    HEq (p.2.PC i hpi η) (q.2.PC i hqi η) := by
    intro p q hp hq i hpi hqi η
    exact treeFieldCongr (fun T => T.PC i (lt_min hpi hqi) η) (overlap p q hp hq)
  have gPR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1), HEq (p.2.PR i hpi) (q.2.PR i hqi) := by
    intro p q hp hq i hpi hqi
    exact treeFieldCongr (fun T => T.PR i (lt_min hpi hqi)) (overlap p q hp hq)
  have gcopy : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool),
    HEq (p.2.copyF i hpi η) (q.2.copyF i hqi η) := by
    intro p q hp hq i hpi hqi η
    exact treeFieldCongr (fun T => T.copyF i (lt_min hpi hqi) η) (overlap p q hp hq)
  have gb : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool),
    HEq (p.2.b i hpi η) (q.2.b i hqi η) := by
    intro p q hp hq i hpi hqi η
    exact treeFieldCongr (fun T => T.b i (lt_min hpi hqi) η) (overlap p q hp hq)
  have gtf : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i : Ordinal.{u}) (hpi : Order.succ i < p.1) (hqi : Order.succ i < q.1),
    p.2.testFace i hpi = q.2.testFace i hqi := by
    intro p q hp hq i hpi hqi
    exact congrArg (fun T => T.testFace i (lt_min hpi hqi)) (overlap p q hp hq)
  have gtest : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i : Ordinal.{u}) (hpi : Order.succ i < p.1) (hqi : Order.succ i < q.1) (η : Set.Iio i →
    Bool) (c : Bool) (j : β), HEq (p.2.test i hpi η c j) (q.2.test i hqi η c j) := by
    intro p q hp hq i hpi hqi η c j
    exact treeFieldCongr (fun T => T.test i (lt_min hpi hqi) η c j) (overlap p q hp hq)
  have gincC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i j : Ordinal.{u}) (hij : i ≤ j) (hpj : j < p.1) (hqj : j < q.1) (η : Set.Iio j → Bool),
    HEq (p.2.incC hij hpj η) (q.2.incC hij hqj η) := by
    intro p q hp hq i j hij hpj hqj η
    exact treeFieldCongr (fun T => T.incC hij (lt_min hpj hqj) η) (overlap p q hp hq)
  have gincR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S →
    ∀ (i j : Ordinal.{u}) (hij : i ≤ j) (hpj : j < p.1) (hqj : j < q.1),
    HEq (p.2.incR hij hpj) (q.2.incR hij hqj) := by
    intro p q hp hq i j hij hpj hqj
    exact treeFieldCongr (fun T => T.incR hij (lt_min hpj hqj)) (overlap p q hp hq)
  refine ⟨⟨sSup (Sigma.fst '' S),
    { C := fun i hi η => (sel i).val.2.C i ((sel i).property.2 hi) η
      R := fun i hi => (sel i).val.2.R i ((sel i).property.2 hi)
      PC := fun i hi η => (sel i).val.2.PC i ((sel i).property.2 hi) η
      PR := fun i hi => (sel i).val.2.PR i ((sel i).property.2 hi)
      C_uniform := fun i hi η => (sel i).val.2.C_uniform i ((sel i).property.2 hi) η
      R_uniform := fun i hi => (sel i).val.2.R_uniform i ((sel i).property.2 hi)
      incC := fun {i j} hij hj η => cast (congrArg
        (fun Z => GeometricArrow K Z ((sel j).val.2.C j ((sel j).property.2 hj) η))
        (eC (sel j).val (sel i).val (sel j).property.1 (sel i).property.1 i
          (hij.trans_lt ((sel j).property.2 hj))
          ((sel i).property.2 (hij.trans_lt hj)) (branchRestrict hij η)))
        ((sel j).val.2.incC hij ((sel j).property.2 hj) η)
      incR := fun {i j} hij hj => cast (congrArg
        (fun Z => GeometricArrow K Z ((sel j).val.2.R j ((sel j).property.2 hj)))
        (eR (sel j).val (sel i).val (sel j).property.1 (sel i).property.1 i
          (hij.trans_lt ((sel j).property.2 hj))
          ((sel i).property.2 (hij.trans_lt hj))))
        ((sel j).val.2.incR hij ((sel j).property.2 hj))
      incC_pointed := by
        intro i j hij hj η; generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := treePairUpper hS _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.incC_pointed hij _ η
      incR_pointed := by
        intro i j hij hj; generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := treePairUpper hS _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.incR_pointed hij _
      incC_refl := by
        intro j hj η; generalize sel j = p
        obtain ⟨⟨lp, M⟩, hp, hpi⟩ := p
        exact M.incC_refl _ η
      incR_refl := by
        intro j hj; generalize sel j = p
        obtain ⟨⟨lp, M⟩, hp, hpi⟩ := p
        exact M.incR_refl _
      incC_comp := by
        intro i j k hij hjk hk η
        generalize sel i = p; generalize sel j = q; generalize sel k = r
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lr, P''⟩, hr, hri⟩ := r
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩ := treeTripleUpper hS _ hp _ hq _ hr
        dsimp only at h1 h2 h3 e1 e2 e3; subst e1 e2 e3
        exact M.incC_comp hij hjk _ η
      incR_comp := by
        intro i j k hij hjk hk
        generalize sel i = p; generalize sel j = q; generalize sel k = r
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lr, P''⟩, hr, hri⟩ := r
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩ := treeTripleUpper hS _ hp _ hq _ hr
        dsimp only at h1 h2 h3 e1 e2 e3; subst e1 e2 e3
        exact M.incR_comp hij hjk _
      R_step := by
        intro i hi
        generalize sel i = p; generalize sel (Order.succ i) = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := treePairUpper hS _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.R_step i _
      copyF := fun i hi η => (sel i).val.2.copyF i ((sel i).property.2 hi) η
      copyF_inc := by
        intro i j hij hj η
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := treePairUpper hS _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.copyF_inc hij _ η
      b := fun i hi η => (sel i).val.2.b i ((sel i).property.2 hi) η
      b_pointed := fun i hi η => (sel i).val.2.b_pointed i ((sel i).property.2 hi) η
      b_comm := by
        intro i j hij hj η
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := treePairUpper hS _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.b_comm hij _ η
      testFace := fun i hi =>
        (sel (Order.succ i)).val.2.testFace i ((sel (Order.succ i)).property.2 hi)
      test := fun i hi => (sel (Order.succ i)).val.2.test i ((sel (Order.succ i)).property.2 hi)
      test_same := fun i hi =>
        (sel (Order.succ i)).val.2.test_same i ((sel (Order.succ i)).property.2 hi)
      splits := fun i hi => (sel (Order.succ i)).val.2.splits i ((sel (Order.succ i)).property.2 hi)
      C_root := fun h => (sel 0).val.2.C_root ((sel 0).property.2 h)
      R_root := fun h => (sel 0).val.2.R_root ((sel 0).property.2 h)
      PC_root := fun h => (sel 0).val.2.PC_root ((sel 0).property.2 h)
      PR_root := fun h => (sel 0).val.2.PR_root ((sel 0).property.2 h)
      copyF_root := fun h => (sel 0).val.2.copyF_root ((sel 0).property.2 h)
      b_root := fun h => (sel 0).val.2.b_root ((sel 0).property.2 h) }⟩, fun a ha => ?_⟩
  obtain ⟨la, A⟩ := a
  refine ⟨hle _ ha, StrictTree.ext_pt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i hi η
    exact eC _ _ (sel i).property.1 ha i _ hi η
  · intro i hi
    exact eR _ _ (sel i).property.1 ha i _ hi
  · intro i hi η
    exact gPC _ _ (sel i).property.1 ha i _ hi η
  · intro i hi
    exact gPR _ _ (sel i).property.1 ha i _ hi
  · intro i j hij hj η
    exact (cast_heq _ _).trans (gincC _ _ (sel j).property.1 ha i j hij _ hj η)
  · intro i j hij hj
    exact (cast_heq _ _).trans (gincR _ _ (sel j).property.1 ha i j hij _ hj)
  · intro i hi η
    exact gcopy _ _ (sel i).property.1 ha i _ hi η
  · intro i hi η
    exact gb _ _ (sel i).property.1 ha i _ hi η
  · intro i hi
    exact gtf _ _ (sel (Order.succ i)).property.1 ha i _ hi
  · intro i hi η c j
    exact gtest _ _ (sel (Order.succ i)).property.1 ha i _ hi η c j
end
end AEC
