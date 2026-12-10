/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.SierpinskiContinuum

/-!
# Locally finite `ℤ`-chains of cofinite spaces

Given an infinite type `α`, `TopologyByExample.CofiniteChain α` is the `ℤ`-indexed chain of
cofinite copies of `α` glued end-to-end: points are either gluing vertices `glue n` (`n : ℤ`) or
link interior points `link n a` (`n : ℤ`, `a : α`). A subset `U` is open iff whenever `link n a ∈ U`
the set of `b : α` with `link n b ∉ U` is finite, and whenever `glue n ∈ U` both links `n - 1` and
`n` omit only finitely many interior points from `U`.

For every infinite `α`, `CofiniteChain α` is T₁, not Hausdorff, not compact, paracompact (every
open cover has a locally finite open refinement supported on individual links and glue-point stars),
connected, strongly connected, locally connected, and not biconnected.

* `TopologyByExample.CofiniteNatChain := CofiniteChain ℕ` is countable, hence totally path
  disconnected by Sierpiński's theorem.
* `TopologyByExample.CofiniteRealChain := CofiniteChain ℝ` is arc connected and locally arc
  connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace TopologyByExample

/-- The `ℤ`-chain of cofinite spaces over `α`: link `n` consists of `glue n`, `glue (n + 1)`, and
`link n a` for `a : α`. -/
inductive CofiniteChain (α : Type*) : Type _ where
  /-- The gluing point between link `n - 1` and link `n`. -/
  | glue (n : ℤ)
  /-- An interior point of link `n`. -/
  | link (n : ℤ) (a : α)

namespace CofiniteChain

section General

variable {α : Type*}

/-- Topology on `CofiniteChain α`: open sets omit only finitely many interior points of any link
they meet. -/
instance instTopologicalSpace : TopologicalSpace (CofiniteChain α) where
  IsOpen U :=
    (∀ n : ℤ, glue n ∈ U →
      {a : α | link (n - 1) a ∉ U}.Finite ∧ {a : α | link n a ∉ U}.Finite) ∧
    (∀ n : ℤ, ∀ a : α, link n a ∈ U → {b : α | link n b ∉ U}.Finite)
  isOpen_univ := ⟨fun _ _ ↦ ⟨by simp, by simp⟩, fun _ _ _ ↦ by simp⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun n hn ↦ ⟨?_, ?_⟩, fun n a ha ↦ ?_⟩
    · have hsub : {a : α | link (n - 1) a ∉ U₁ ∩ U₂} ⊆
          {a : α | link (n - 1) a ∉ U₁} ∪ {a : α | link (n - 1) a ∉ U₂} := fun a ha ↦
        or_iff_not_imp_left.mpr fun h1 h2 ↦ ha ⟨not_not.mp h1, h2⟩
      exact ((h₁.1 n hn.1).1.union (h₂.1 n hn.2).1).subset hsub
    · have hsub : {a : α | link n a ∉ U₁ ∩ U₂} ⊆
          {a : α | link n a ∉ U₁} ∪ {a : α | link n a ∉ U₂} := fun a ha ↦
        or_iff_not_imp_left.mpr fun h1 h2 ↦ ha ⟨not_not.mp h1, h2⟩
      exact ((h₁.1 n hn.1).2.union (h₂.1 n hn.2).2).subset hsub
    · have hsub : {b : α | link n b ∉ U₁ ∩ U₂} ⊆
          {b : α | link n b ∉ U₁} ∪ {b : α | link n b ∉ U₂} := fun b hb ↦
        or_iff_not_imp_left.mpr fun h1 h2 ↦ hb ⟨not_not.mp h1, h2⟩
      exact ((h₁.2 n a ha.1).union (h₂.2 n a ha.2)).subset hsub
  isOpen_sUnion S hS := by
    refine ⟨fun n ⟨U, hUS, hnU⟩ ↦ ⟨?_, ?_⟩, fun n a ⟨U, hUS, haU⟩ ↦ ?_⟩
    · exact ((hS U hUS).1 n hnU).1.subset fun b hb hbU ↦ hb ⟨U, hUS, hbU⟩
    · exact ((hS U hUS).1 n hnU).2.subset fun b hb hbU ↦ hb ⟨U, hUS, hbU⟩
    · exact ((hS U hUS).2 n a haU).subset fun b hb hbU ↦ hb ⟨U, hUS, hbU⟩

/-- Open sets in `CofiniteChain α`. -/
theorem isOpen_iff {U : Set (CofiniteChain α)} :
    IsOpen U ↔
      (∀ n : ℤ, glue n ∈ U →
        {a : α | link (n - 1) a ∉ U}.Finite ∧ {a : α | link n a ∉ U}.Finite) ∧
      (∀ n : ℤ, ∀ a : α, link n a ∈ U → {b : α | link n b ∉ U}.Finite) :=
  Iff.rfl

instance : Nonempty (CofiniteChain α) := ⟨glue 0⟩

instance : Nontrivial (CofiniteChain α) :=
  ⟨⟨glue 0, glue 1, fun h ↦ by cases h⟩⟩

/-- Every `CofiniteChain α` is T₁. -/
instance t1Space : T1Space (CofiniteChain α) := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  cases x with
  | glue m =>
    refine ⟨fun n _ ↦ ⟨?_, ?_⟩, fun n a _ ↦ ?_⟩
    · simp only [mem_compl_iff, mem_singleton_iff, not_not, reduceCtorEq, ofPred_false,
        finite_empty]
    · simp only [mem_compl_iff, mem_singleton_iff, not_not, reduceCtorEq, ofPred_false,
        finite_empty]
    · simp only [mem_compl_iff, mem_singleton_iff, not_not, reduceCtorEq, ofPred_false,
        finite_empty]
  | link m c =>
    have hfin (k : ℤ) : {a : α | link k a ∉ ({link m c}ᶜ : Set (CofiniteChain α))}.Finite := by
      refine (finite_singleton c).subset ?_
      intro a ha
      simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, not_not, link.injEq] at ha
      exact ha.2
    exact ⟨fun n _ ↦ ⟨hfin (n - 1), hfin n⟩, fun n _ _ ↦ hfin n⟩

/-- The open star of `glue n`: `glue n` together with all interior points of links `n - 1` and
`n`. -/
def glueStar (n : ℤ) : Set (CofiniteChain α) :=
  {x | x = glue n ∨ ∃ a : α, x = link (n - 1) a ∨ x = link n a}

/-- The open star `glueStar n` is open. -/
theorem isOpen_glueStar (n : ℤ) : IsOpen (glueStar (α := α) n) := by
  refine ⟨fun m hm ↦ ?_, fun m a hm ↦ ?_⟩
  · have hmn : m = n := by
      rcases hm with h | ⟨_, h | h⟩
      · exact glue.inj h
      · cases h
      · cases h
    subst hmn
    exact ⟨finite_empty.subset fun b hb ↦ (hb (Or.inr ⟨b, Or.inl rfl⟩)).elim,
      finite_empty.subset fun b hb ↦ (hb (Or.inr ⟨b, Or.inr rfl⟩)).elim⟩
  · rcases hm with h | ⟨_, h | h⟩
    · cases h
    · have hmn : m = n - 1 := (link.inj h).1
      subst hmn
      exact finite_empty.subset fun b hb ↦ (hb (Or.inr ⟨b, Or.inl rfl⟩)).elim
    · have hmn : m = n := (link.inj h).1
      subst hmn
      exact finite_empty.subset fun b hb ↦ (hb (Or.inr ⟨b, Or.inr rfl⟩)).elim

/-- The open interior of link `n`: `{link n a | a : α}`. -/
def linkInterior (n : ℤ) : Set (CofiniteChain α) :=
  {x | ∃ a : α, x = link n a}

/-- The link interior `linkInterior n` is open. -/
theorem isOpen_linkInterior (n : ℤ) : IsOpen (linkInterior (α := α) n) := by
  refine ⟨fun m hm ↦ ?_, fun m a hm ↦ ?_⟩
  · rcases hm with ⟨_, h⟩; cases h
  · rcases hm with ⟨_, h⟩
    have hmn : m = n := (link.inj h).1
    subst hmn
    exact finite_empty.subset fun b hb ↦ (hb ⟨b, rfl⟩).elim

/-- `CofiniteChain α` is not compact: `{glueStar n | n : ℤ}` has no finite subcover. -/
theorem not_compactSpace : ¬CompactSpace (CofiniteChain α) := by
  intro hc
  have hcov : (univ : Set (CofiniteChain α)) ⊆ ⋃ n : ℤ, glueStar (α := α) n := fun x _ ↦ by
    cases x with
    | glue n => exact mem_iUnion.mpr ⟨n, Or.inl rfl⟩
    | link n a => exact mem_iUnion.mpr ⟨n, Or.inr ⟨a, Or.inr rfl⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (glueStar (α := α)) isOpen_glueStar hcov
  let M : ℕ := s.sup Int.natAbs
  let m : ℤ := (M : ℤ) + 1
  have hm_not : m ∉ s := fun hms ↦ by
    have hle : Int.natAbs m ≤ M := Finset.le_sup (f := Int.natAbs) hms
    have habs : (Int.natAbs m : ℤ) = m := Int.natAbs_of_nonneg (by omega)
    omega
  obtain ⟨n, hns, hmn⟩ := mem_iUnion₂.mp (hs (mem_univ (glue m)))
  rcases hmn with h | ⟨_, h | h⟩
  · exact hm_not (glue.inj h ▸ hns)
  · cases h
  · cases h

/-- `CofiniteChain α` is paracompact. -/
instance paracompactSpace : ParacompactSpace (CofiniteChain α) := by
  classical
  refine paracompactSpace_iff_sets.mpr fun 𝒰 h𝒰o h𝒰cov ↦ ?_
  have hpick_glue : ∀ n : ℤ, ∃ U ∈ 𝒰, glue n ∈ U :=
    fun n ↦ mem_sUnion.mp (h𝒰cov ▸ mem_univ (glue n))
  choose U_glue hU_glue_mem hU_glue_in using hpick_glue
  let W : ℤ → Set (CofiniteChain α) := fun n ↦ U_glue n ∩ glueStar n
  have hWo (n : ℤ) : IsOpen (W n) := (h𝒰o _ (hU_glue_mem n)).inter (isOpen_glueStar n)
  let miss (n : ℤ) : Set α := {a : α | link n a ∉ W n}
  have hmiss_fin (n : ℤ) : (miss n).Finite := by
    refine ((h𝒰o _ (hU_glue_mem n)).1 n (hU_glue_in n)).2.subset ?_
    intro a ha haU
    exact ha ⟨haU, Or.inr ⟨a, Or.inr rfl⟩⟩
  have hpick_link : ∀ n : ℤ, ∀ a : α, ∃ U ∈ 𝒰, link n a ∈ U :=
    fun n a ↦ mem_sUnion.mp (h𝒰cov ▸ mem_univ (link n a))
  choose U_in hU_in_mem hU_in_pt using hpick_link
  let V : ℤ → α → Set (CofiniteChain α) := fun n a ↦ U_in n a ∩ linkInterior n
  have hVo (n : ℤ) (a : α) : IsOpen (V n a) :=
    (h𝒰o _ (hU_in_mem n a)).inter (isOpen_linkInterior n)
  let 𝒱₁ : Set (Set (CofiniteChain α)) := range W
  let 𝒱₂ : Set (Set (CofiniteChain α)) :=
    {S | ∃ n : ℤ, ∃ a ∈ miss n, S = V n a}
  refine ⟨𝒱₁ ∪ 𝒱₂, ?_, ?_, ?_, ?_⟩
  · rintro S (⟨n, rfl⟩ | ⟨n, a, -, rfl⟩)
    · exact hWo n
    · exact hVo n a
  · apply eq_univ_of_forall
    intro x
    cases x with
    | glue n =>
      exact mem_sUnion.mpr ⟨W n, Or.inl ⟨n, rfl⟩, hU_glue_in n, Or.inl rfl⟩
    | link n a =>
      by_cases ha : link n a ∈ W n
      · exact mem_sUnion.mpr ⟨W n, Or.inl ⟨n, rfl⟩, ha⟩
      · exact mem_sUnion.mpr ⟨V n a, Or.inr ⟨n, a, ha, rfl⟩, hU_in_pt n a, a, rfl⟩
  · intro x
    cases x with
    | glue m =>
      refine ⟨glueStar m, (isOpen_glueStar m).mem_nhds (Or.inl rfl), ?_⟩
      have hsub1 : {S : ↥(𝒱₁ ∪ 𝒱₂) | S.val ∈ 𝒱₁ ∧ (S.val ∩ glueStar m).Nonempty}.Finite := by
        have hsub : Subtype.val '' {S : ↥(𝒱₁ ∪ 𝒱₂) | S.val ∈ 𝒱₁ ∧ (S.val ∩ glueStar m).Nonempty} ⊆
            W '' ({m - 1, m, m + 1} : Set ℤ) := by
          rintro _ ⟨⟨S, -⟩, ⟨⟨n, rfl⟩, y, ⟨-, hyW⟩, hyG⟩, rfl⟩
          refine ⟨n, ?_, rfl⟩
          cases y with
          | glue k =>
            have hkn : k = n := by
              rcases hyW with h | ⟨_, h | h⟩
              · exact glue.inj h
              · cases h
              · cases h
            have hkm : k = m := by
              rcases hyG with h | ⟨_, h | h⟩
              · exact glue.inj h
              · cases h
              · cases h
            subst hkn; subst hkm; exact Or.inr (Or.inl rfl)
          | link k c =>
            have hkn : k = n - 1 ∨ k = n := by
              rcases hyW with h | ⟨_, h | h⟩
              · cases h
              · exact Or.inl (link.inj h).1
              · exact Or.inr (link.inj h).1
            have hkm : k = m - 1 ∨ k = m := by
              rcases hyG with h | ⟨_, h | h⟩
              · cases h
              · exact Or.inl (link.inj h).1
              · exact Or.inr (link.inj h).1
            rcases hkn with rfl | rfl <;> rcases hkm with h | h
            · exact Or.inr (Or.inl (show n = m by omega))
            · exact Or.inr (Or.inr (show n = m + 1 by omega))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        exact Finite.of_finite_image (((finite_singleton _).union
          ((finite_singleton _).union (finite_singleton _))).image W |>.subset hsub)
          Subtype.val_injective.injOn
      have hsub2 : {S : ↥(𝒱₁ ∪ 𝒱₂) | S.val ∈ 𝒱₂ ∧ (S.val ∩ glueStar m).Nonempty}.Finite := by
        have hsub : Subtype.val '' {S : ↥(𝒱₁ ∪ 𝒱₂) | S.val ∈ 𝒱₂ ∧ (S.val ∩ glueStar m).Nonempty} ⊆
            (V (m - 1) '' miss (m - 1)) ∪ (V m '' miss m) := by
          rintro _ ⟨⟨S, -⟩, ⟨⟨n, a, ham, rfl⟩, y, ⟨-, hyV⟩, hyG⟩, rfl⟩
          obtain ⟨c, rfl⟩ := hyV
          rcases hyG with h | ⟨_, h | h⟩
          · cases h
          · have hnm : n = m - 1 := (link.inj h).1
            subst hnm
            exact Or.inl ⟨a, ham, rfl⟩
          · have hnm : n = m := (link.inj h).1
            subst hnm
            exact Or.inr ⟨a, ham, rfl⟩
        exact Finite.of_finite_image
          ((((hmiss_fin (m - 1)).image (V (m - 1))).union
            ((hmiss_fin m).image (V m))).subset hsub)
          Subtype.val_injective.injOn
      refine (hsub1.union hsub2).subset ?_
      rintro ⟨S, hS⟩ hne
      rcases hS with h1 | h2
      · exact Or.inl ⟨h1, hne⟩
      · exact Or.inr ⟨h2, hne⟩
    | link m a₀ =>
      refine ⟨linkInterior m, (isOpen_linkInterior m).mem_nhds ⟨a₀, rfl⟩, ?_⟩
      have hsub1 : {S : ↥(𝒱₁ ∪ 𝒱₂) | S.val ∈ 𝒱₁ ∧ (S.val ∩ linkInterior m).Nonempty}.Finite := by
        have hsub :
            Subtype.val '' {S : ↥(𝒱₁ ∪ 𝒱₂) | S.val ∈ 𝒱₁ ∧ (S.val ∩ linkInterior m).Nonempty} ⊆
            W '' ({m, m + 1} : Set ℤ) := by
          rintro _ ⟨⟨S, -⟩, ⟨⟨n, rfl⟩, y, ⟨-, hyW⟩, c, rfl⟩, rfl⟩
          refine ⟨n, ?_, rfl⟩
          rcases hyW with h | ⟨_, h | h⟩
          · cases h
          · have hm : m = n - 1 := (link.inj h).1
            exact Or.inr (show n = m + 1 by omega)
          · have hm : m = n := (link.inj h).1
            exact Or.inl hm.symm
        exact Finite.of_finite_image
          ((((finite_singleton _).union (finite_singleton _)).image W).subset hsub)
          Subtype.val_injective.injOn
      have hsub2 : {S : ↥(𝒱₁ ∪ 𝒱₂) | S.val ∈ 𝒱₂ ∧ (S.val ∩ linkInterior m).Nonempty}.Finite := by
        have hsub :
            Subtype.val '' {S : ↥(𝒱₁ ∪ 𝒱₂) | S.val ∈ 𝒱₂ ∧ (S.val ∩ linkInterior m).Nonempty} ⊆
            V m '' miss m := by
          rintro _ ⟨⟨S, -⟩, ⟨⟨n, a, ham, rfl⟩, y, ⟨-, b, rfl⟩, c, hc⟩, rfl⟩
          have hnm : n = m := (link.inj hc).1
          subst hnm
          exact ⟨a, ham, rfl⟩
        exact Finite.of_finite_image (((hmiss_fin m).image (V m)).subset hsub)
          Subtype.val_injective.injOn
      refine (hsub1.union hsub2).subset ?_
      rintro ⟨S, hS⟩ hne
      rcases hS with h1 | h2
      · exact Or.inl ⟨h1, hne⟩
      · exact Or.inr ⟨h2, hne⟩
  · rintro S (⟨n, rfl⟩ | ⟨n, a, -, rfl⟩)
    · exact ⟨U_glue n, hU_glue_mem n, inter_subset_left⟩
    · exact ⟨U_in n a, hU_in_mem n a, inter_subset_left⟩

section InfiniteAlpha

variable [Infinite α]

/-- Two nonempty open sets meeting the same link `n` intersect inside `linkInterior n`. -/
theorem inter_linkInterior_nonempty {n : ℤ} {U V : Set (CofiniteChain α)}
    (hU : {a : α | link n a ∉ U}.Finite) (hV : {a : α | link n a ∉ V}.Finite) :
    ∃ a : α, link n a ∈ U ∧ link n a ∈ V := by
  obtain ⟨a, ha⟩ := (hU.union hV).exists_notMem
  refine ⟨a, ?_, ?_⟩
  · by_contra h; exact ha (Or.inl h)
  · by_contra h; exact ha (Or.inr h)

/-- `CofiniteChain α` is not Hausdorff when `α` is infinite. -/
theorem not_t2Space : ¬T2Space (CofiniteChain α) := by
  intro h
  obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial α).exists_pair_ne
  obtain ⟨U, V, hUo, hVo, haU, hbV, hdisj⟩ :=
    t2_separation (show link (0 : ℤ) a ≠ link 0 b from fun he ↦ hab (link.inj he).2)
  obtain ⟨c, hcU, hcV⟩ := inter_linkInterior_nonempty (hUo.2 0 a haU) (hVo.2 0 b hbV)
  exact Set.disjoint_left.mp hdisj hcU hcV

/-- Any continuous map from `CofiniteChain α` to a Hausdorff space is constant on each link. -/
private theorem eq_on_link {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : CofiniteChain α → Y} (hf : Continuous f) (n : ℤ) :
    (∀ a : α, f (link n a) = f (glue n)) ∧ f (glue (n + 1)) = f (glue n) := by
  have hsep : ∀ x y : CofiniteChain α,
      (∀ U : Set (CofiniteChain α), IsOpen U → x ∈ U → {a : α | link n a ∉ U}.Finite) →
      (∀ V : Set (CofiniteChain α), IsOpen V → y ∈ V → {a : α | link n a ∉ V}.Finite) →
      f x = f y := by
    intro x y hx hy
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hfx, hfy, hdisj⟩ := t2_separation hne
    obtain ⟨c, hcU, hcV⟩ :=
      inter_linkInterior_nonempty (hx _ (hUo.preimage hf) hfx) (hy _ (hVo.preimage hf) hfy)
    exact Set.disjoint_left.mp hdisj hcU hcV
  refine ⟨fun a ↦ hsep (link n a) (glue n) (fun U hU h ↦ hU.2 n a h) (fun V hV h ↦ (hV.1 n h).2),
    hsep (glue (n + 1)) (glue n)
      (fun U hU h ↦ by simpa using (hU.1 (n + 1) h).1)
      (fun V hV h ↦ (hV.1 n h).2)⟩

/-- `CofiniteChain α` is strongly connected when `α` is infinite. -/
instance stronglyConnectedSpace : StronglyConnectedSpace (CofiniteChain α) := by
  refine ⟨fun f x y ↦ ?_⟩
  have hglue : ∀ n : ℤ, f (glue n) = f (glue 0) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (eq_on_link f.continuous (k : ℤ)).2.trans ih
    | pred k ih =>
      have hstep := (eq_on_link f.continuous (-↑k - 1)).2
      rw [show (-↑k - 1 : ℤ) + 1 = -↑k by ring] at hstep
      exact hstep.symm.trans ih
  have hall : ∀ z : CofiniteChain α, f z = f (glue 0) := by
    intro z
    cases z with
    | glue n => exact hglue n
    | link n a => exact ((eq_on_link f.continuous n).1 a).trans (hglue n)
  exact (hall x).trans (hall y).symm

/-- `CofiniteChain α` is connected when `α` is infinite. -/
instance connectedSpace : ConnectedSpace (CofiniteChain α) := by
  have hpc : PreconnectedSpace (CofiniteChain α) := by
    refine preconnectedSpace_iff_clopen.mpr fun U hcl ↦ ?_
    classical
    let f : CofiniteChain α → Bool := fun x ↦ decide (x ∈ U)
    have hf : Continuous f := by
      rw [continuous_discrete_rng]
      intro b
      cases b
      · convert hcl.isClosed.isOpen_compl
        ext x; simp [f]
      · convert hcl.isOpen
        ext x; simp [f]
    have hglue : ∀ n : ℤ, f (glue n) = f (glue 0) := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih => exact (eq_on_link hf (k : ℤ)).2.trans ih
      | pred k ih =>
        have hstep := (eq_on_link hf (-↑k - 1)).2
        rw [show (-↑k - 1 : ℤ) + 1 = -↑k by ring] at hstep
        exact hstep.symm.trans ih
    have hall : ∀ z : CofiniteChain α, f z = f (glue 0) := fun z ↦ by
      cases z with
      | glue n => exact hglue n
      | link n a => exact ((eq_on_link hf n).1 a).trans (hglue n)
    by_cases h0 : glue 0 ∈ U
    · right
      apply eq_univ_of_forall
      intro z
      have hz := hall z
      simp only [f, h0, decide_true, decide_eq_true_eq] at hz
      exact hz
    · left
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hfz := hall z
      simp only [f, hz, h0, decide_true, decide_false] at hfz
      cases hfz
  exact ⟨inferInstance⟩

/-- Basic open neighbourhoods inside `linkInterior n` are preconnected. -/
private theorem isPreconnected_linkSub (n : ℤ) (F : Set α) (hF : F.Finite) :
    IsPreconnected ({x : CofiniteChain α | ∃ a : α, a ∉ F ∧ x = link n a}) := by
  intro U V hUo hVo _ ⟨_, ⟨a, haF, rfl⟩, haU⟩ ⟨_, ⟨b, hbF, rfl⟩, hbV⟩
  have hfin : (F ∪ {c : α | link n c ∉ U} ∪ {c : α | link n c ∉ V}).Finite :=
    (hF.union (hUo.2 n a haU)).union (hVo.2 n b hbV)
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  refine ⟨link n c, ⟨c, fun h ↦ hc (Or.inl (Or.inl h)), rfl⟩, ?_, ?_⟩
  · by_contra h; exact hc (Or.inl (Or.inr h))
  · by_contra h; exact hc (Or.inr h)

/-- Basic open neighbourhoods around `glue n` are preconnected. -/
private theorem isPreconnected_glueSub (n : ℤ) (F₁ F₂ : Set α) (hF₁ : F₁.Finite) (hF₂ : F₂.Finite) :
    IsPreconnected ({x : CofiniteChain α |
      x = glue n ∨ (∃ a : α, a ∉ F₁ ∧ x = link (n - 1) a) ∨
        (∃ a : α, a ∉ F₂ ∧ x = link n a)}) := by
  let S₁ : Set (CofiniteChain α) :=
    {x | x = glue n ∨ ∃ a : α, a ∉ F₁ ∧ x = link (n - 1) a}
  let S₂ : Set (CofiniteChain α) :=
    {x | x = glue n ∨ ∃ a : α, a ∉ F₂ ∧ x = link n a}
  have hpc₁ : IsPreconnected S₁ := by
    let A₁ : Set (CofiniteChain α) := {x | ∃ a : α, a ∉ F₁ ∧ x = link (n - 1) a}
    have hA₁ : IsPreconnected A₁ := isPreconnected_linkSub (n - 1) F₁ hF₁
    have hcl : glue n ∈ closure A₁ := by
      rw [mem_closure_iff]
      intro U hUo hnU
      obtain ⟨c, hc⟩ := (hF₁.union (hUo.1 n hnU).1).exists_notMem
      exact ⟨link (n - 1) c, by by_contra h; exact hc (Or.inr h),
        c, fun h ↦ hc (Or.inl h), rfl⟩
    exact hA₁.subset_closure (fun x hx ↦ Or.inr hx) (by
      rintro x (rfl | hx)
      · exact hcl
      · exact subset_closure hx)
  have hpc₂ : IsPreconnected S₂ := by
    let A₂ : Set (CofiniteChain α) := {x | ∃ a : α, a ∉ F₂ ∧ x = link n a}
    have hA₂ : IsPreconnected A₂ := isPreconnected_linkSub n F₂ hF₂
    have hcl : glue n ∈ closure A₂ := by
      rw [mem_closure_iff]
      intro U hUo hnU
      obtain ⟨c, hc⟩ := (hF₂.union (hUo.1 n hnU).2).exists_notMem
      exact ⟨link n c, by by_contra h; exact hc (Or.inr h),
        c, fun h ↦ hc (Or.inl h), rfl⟩
    exact hA₂.subset_closure (fun x hx ↦ Or.inr hx) (by
      rintro x (rfl | hx)
      · exact hcl
      · exact subset_closure hx)
  have heq : {x : CofiniteChain α |
      x = glue n ∨ (∃ a : α, a ∉ F₁ ∧ x = link (n - 1) a) ∨
        (∃ a : α, a ∉ F₂ ∧ x = link n a)} = S₁ ∪ S₂ := by
    ext x
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  rw [heq]
  exact hpc₁.union (glue n) (Or.inl rfl) (Or.inl rfl) hpc₂

/-- `CofiniteChain α` is locally connected when `α` is infinite. -/
instance locallyConnectedSpace : LocallyConnectedSpace (CofiniteChain α) := by
  refine ⟨fun x ↦ ⟨fun U ↦ ⟨fun hU ↦ ?_,
    fun ⟨V, ⟨hVo, hxV, _⟩, hVU⟩ ↦ Filter.mem_of_superset (hVo.mem_nhds hxV) hVU⟩⟩⟩
  obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hU
  cases x with
  | glue n =>
    let F₁ : Set α := {a | link (n - 1) a ∉ O}
    let F₂ : Set α := {a | link n a ∉ O}
    have hF₁ : F₁.Finite := (hOo.1 n hxO).1
    have hF₂ : F₂.Finite := (hOo.1 n hxO).2
    let V : Set (CofiniteChain α) :=
      {y | y = glue n ∨ (∃ a : α, a ∉ F₁ ∧ y = link (n - 1) a) ∨
        (∃ a : α, a ∉ F₂ ∧ y = link n a)}
    have hVo : IsOpen V := by
      refine ⟨fun m hm ↦ ?_, fun m a hm ↦ ?_⟩
      · rcases hm with h | ⟨_, -, h⟩ | ⟨_, -, h⟩
        · have hmn : m = n := glue.inj h
          subst hmn
          refine ⟨hF₁.subset ?_, hF₂.subset ?_⟩
          · intro b hb; by_contra hnb; exact hb (Or.inr (Or.inl ⟨b, hnb, rfl⟩))
          · intro b hb; by_contra hnb; exact hb (Or.inr (Or.inr ⟨b, hnb, rfl⟩))
        · cases h
        · cases h
      · rcases hm with h | ⟨_, -, h⟩ | ⟨_, -, h⟩
        · cases h
        · have hmn : m = n - 1 := (link.inj h).1
          subst hmn
          exact hF₁.subset fun b hb ↦ by by_contra hnb; exact hb (Or.inr (Or.inl ⟨b, hnb, rfl⟩))
        · have hmn : m = n := (link.inj h).1
          subst hmn
          exact hF₂.subset fun b hb ↦ by by_contra hnb; exact hb (Or.inr (Or.inr ⟨b, hnb, rfl⟩))
    have hVO : V ⊆ O := by
      rintro y (rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact hxO
      · exact not_not.mp ha
      · exact not_not.mp ha
    exact ⟨V, ⟨hVo, Or.inl rfl, ⟨⟨glue n, Or.inl rfl⟩, isPreconnected_glueSub n F₁ F₂ hF₁ hF₂⟩⟩,
      hVO.trans hOU⟩
  | link n a₀ =>
    let F : Set α := {a | link n a ∉ O}
    have hF : F.Finite := hOo.2 n a₀ hxO
    let V : Set (CofiniteChain α) := {y | ∃ a : α, a ∉ F ∧ y = link n a}
    have hVo : IsOpen V := by
      refine ⟨fun m hm ↦ ?_, fun m a hm ↦ ?_⟩
      · rcases hm with ⟨_, -, h⟩; cases h
      · rcases hm with ⟨_, -, h⟩
        have hmn : m = n := (link.inj h).1
        subst hmn
        exact hF.subset fun b hb ↦ by by_contra hnb; exact hb ⟨b, hnb, rfl⟩
    have hVO : V ⊆ O := by
      rintro y ⟨a, ha, rfl⟩
      exact not_not.mp ha
    exact ⟨V, ⟨hVo, ⟨a₀, not_not.mpr hxO, rfl⟩,
      ⟨⟨link n a₀, a₀, not_not.mpr hxO, rfl⟩, isPreconnected_linkSub n F hF⟩⟩, hVO.trans hOU⟩

/-- `CofiniteChain α` is not biconnected when `α` is infinite: splitting at `glue 0` gives two
disjoint nondegenerate connected subsets. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace (CofiniteChain α) := by
  let S : Set (CofiniteChain α) :=
    {x | match x with | glue n => n ≤ 0 | link n _ => n < 0}
  let T : Set (CofiniteChain α) := Sᶜ
  have hlink_pc (n : ℤ) :
      IsPreconnected ({x : CofiniteChain α |
        x = glue n ∨ x = glue (n + 1) ∨ ∃ a : α, x = link n a}) := by
    let A : Set (CofiniteChain α) := {x | ∃ a : α, a ∉ (∅ : Set α) ∧ x = link n a}
    have hA : IsPreconnected A := isPreconnected_linkSub n ∅ finite_empty
    refine hA.subset_closure (fun x ⟨a, _, hx⟩ ↦ Or.inr (Or.inr ⟨a, hx⟩)) ?_
    rintro x (rfl | rfl | ⟨a, rfl⟩)
    · rw [mem_closure_iff]
      intro U hUo hnU
      obtain ⟨c, hc⟩ := (hUo.1 n hnU).2.exists_notMem
      exact ⟨link n c, not_not.mp hc, c, notMem_empty c, rfl⟩
    · rw [mem_closure_iff]
      intro U hUo hnU
      obtain ⟨c, hc⟩ := (by simpa using (hUo.1 (n + 1) hnU).1 :
        {a : α | link n a ∉ U}.Finite).exists_notMem
      exact ⟨link n c, not_not.mp hc, c, notMem_empty c, rfl⟩
    · exact subset_closure ⟨a, notMem_empty a, rfl⟩
  have hS_pc : IsPreconnected S := by
    let L (k : ℕ) : Set (CofiniteChain α) :=
      {x | x = glue (-(k : ℤ) - 1) ∨ x = glue (-(k : ℤ)) ∨ ∃ a : α, x = link (-(k : ℤ) - 1) a}
    have hS_eq : S = ⋃ k : ℕ, L k := by
      ext x
      simp only [S, L, mem_ofPred_eq, mem_iUnion]
      cases x with
      | glue n =>
        constructor
        · intro hn
          exact ⟨Int.natAbs n, Or.inr (Or.inl (by congr 1; omega))⟩
        · rintro ⟨k, h | h | ⟨_, h⟩⟩
          · have := glue.inj h; omega
          · have := glue.inj h; omega
          · cases h
      | link n a =>
        constructor
        · intro hn
          refine ⟨Int.natAbs (n + 1), Or.inr (Or.inr ⟨a, ?_⟩)⟩
          congr 1; omega
        · rintro ⟨k, h | h | ⟨_, h⟩⟩
          · cases h
          · cases h
          · have := (link.inj h).1; omega
    have hL_pc (k : ℕ) : IsPreconnected (L k) := by
      have h := hlink_pc (-(k : ℤ) - 1)
      have h1 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      simpa only [L, h1] using h
    let P (m : ℕ) : Set (CofiniteChain α) := ⋃ k ≤ m, L k
    have hP_pc (m : ℕ) : IsPreconnected (P m) := by
      induction m with
      | zero =>
        have : P 0 = L 0 := by ext x; simp [P]
        rw [this]; exact hL_pc 0
      | succ m ih =>
        have hstep : P (m + 1) = P m ∪ L (m + 1) := by
          ext x
          simp only [P, mem_iUnion, mem_union]
          constructor
          · rintro ⟨k, hk, hxk⟩
            rcases Nat.le_succ_iff.mp hk with hle | rfl
            · exact Or.inl ⟨k, hle, hxk⟩
            · exact Or.inr hxk
          · rintro (⟨k, hk, hxk⟩ | hx)
            · exact ⟨k, Nat.le_succ_of_le hk, hxk⟩
            · exact ⟨m + 1, le_rfl, hx⟩
        rw [hstep]
        refine ih.union (glue (-(m : ℤ) - 1)) ?_ ?_ (hL_pc (m + 1))
        · exact mem_iUnion₂.mpr ⟨m, le_rfl, Or.inl rfl⟩
        · exact Or.inr (Or.inl (by congr 1; push_cast; ring))
    have hS_iUnion : S = ⋃ m : ℕ, P m := by
      rw [hS_eq]
      ext x
      simp only [P, mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
    rw [hS_iUnion, ← sUnion_range]
    exact isPreconnected_sUnion (glue 0) (range P)
      (by rintro _ ⟨i, rfl⟩; exact mem_iUnion₂.mpr ⟨0, Nat.zero_le i, Or.inr (Or.inl (by simp))⟩)
      (by rintro _ ⟨i, rfl⟩; exact hP_pc i)
  have hT_pc : IsPreconnected T := by
    let R (k : ℕ) : Set (CofiniteChain α) :=
      {x | x = glue ((k : ℤ) + 1) ∨ x = glue ((k : ℤ) + 2) ∨ ∃ a : α, x = link ((k : ℤ) + 1) a}
    have hR_pc (k : ℕ) : IsPreconnected (R k) := by
      have h := hlink_pc ((k : ℤ) + 1)
      have h1 : ((k : ℤ) + 1) + 1 = (k : ℤ) + 2 := by ring
      simpa only [R, h1] using h
    let A0 : Set (CofiniteChain α) := {x | ∃ a : α, a ∉ (∅ : Set α) ∧ x = link 0 a}
    have hA0 : IsPreconnected A0 := isPreconnected_linkSub 0 ∅ finite_empty
    have hA0_glue1 : IsPreconnected (A0 ∪ {glue 1}) := by
      refine hA0.subset_closure subset_union_left ?_
      rintro x (hx | rfl)
      · exact subset_closure hx
      · rw [mem_closure_iff]
        intro U hUo h1U
        obtain ⟨c, hc⟩ := (by simpa using (hUo.1 1 h1U).1 :
          {a : α | link 0 a ∉ U}.Finite).exists_notMem
        exact ⟨link 0 c, not_not.mp hc, c, notMem_empty c, rfl⟩
    let Q (m : ℕ) : Set (CofiniteChain α) := (A0 ∪ {glue 1}) ∪ ⋃ k ≤ m, R k
    have hQ_pc (m : ℕ) : IsPreconnected (Q m) := by
      induction m with
      | zero =>
        have hstep : Q 0 = (A0 ∪ {glue 1}) ∪ R 0 := by ext x; simp [Q]
        rw [hstep]
        exact hA0_glue1.union (glue 1) (Or.inr rfl) (Or.inl (by simp)) (hR_pc 0)
      | succ m ih =>
        have hstep : Q (m + 1) = Q m ∪ R (m + 1) := by
          ext x
          simp only [Q, mem_union, mem_iUnion]
          constructor
          · rintro (hx | ⟨k, hk, hxk⟩)
            · exact Or.inl (Or.inl hx)
            · rcases Nat.le_succ_iff.mp hk with hle | rfl
              · exact Or.inl (Or.inr ⟨k, hle, hxk⟩)
              · exact Or.inr hxk
          · rintro ((hx | ⟨k, hk, hxk⟩) | hx)
            · exact Or.inl hx
            · exact Or.inr ⟨k, Nat.le_succ_of_le hk, hxk⟩
            · exact Or.inr ⟨m + 1, le_rfl, hx⟩
        rw [hstep]
        refine ih.union (glue ((m : ℤ) + 2)) ?_ ?_ (hR_pc (m + 1))
        · exact Or.inr (mem_iUnion₂.mpr ⟨m, le_rfl, Or.inr (Or.inl rfl)⟩)
        · exact Or.inl (congrArg glue (by push_cast; ring))
    have hT_iUnion : T = ⋃ m : ℕ, Q m := by
      ext x
      simp only [T, S, mem_compl_iff, mem_ofPred_eq, mem_iUnion, Q, mem_union, A0, R]
      cases x with
      | glue n =>
        constructor
        · intro hn
          have hn1 : 1 ≤ n := by omega
          refine ⟨Int.natAbs (n - 1),
            Or.inr ⟨Int.natAbs (n - 1), le_rfl, Or.inl (by congr 1; omega)⟩⟩
        · rintro ⟨_, (⟨_, -, h⟩ | h) | ⟨k, _, h | h | ⟨_, h⟩⟩⟩
          · cases h
          · have := glue.inj h; omega
          · have := glue.inj h; omega
          · have := glue.inj h; omega
          · cases h
      | link n a =>
        constructor
        · intro hn
          by_cases h0 : n = 0
          · subst h0
            exact ⟨0, Or.inl (Or.inl ⟨a, notMem_empty a, rfl⟩)⟩
          · have hn1 : 1 ≤ n := by omega
            refine ⟨Int.natAbs (n - 1),
              Or.inr ⟨Int.natAbs (n - 1), le_rfl, Or.inr (Or.inr ⟨a, by congr 1; omega⟩)⟩⟩
        · rintro ⟨_, (⟨_, -, h⟩ | h) | ⟨k, _, h | h | ⟨_, h⟩⟩⟩
          · have := (link.inj h).1; omega
          · cases h
          · cases h
          · cases h
          · have := (link.inj h).1; omega
    rw [hT_iUnion, ← sUnion_range]
    exact isPreconnected_sUnion (glue 1) (range Q)
      (by rintro _ ⟨i, rfl⟩; exact Or.inl (Or.inr rfl))
      (by rintro _ ⟨i, rfl⟩; exact hQ_pc i)
  have hS_nt : ¬S.Subsingleton := fun hs ↦ by
    have h0 : glue 0 ∈ S := show (0 : ℤ) ≤ 0 from le_rfl
    have h1 : glue (-1) ∈ S := show (-1 : ℤ) ≤ 0 from by decide
    have := hs h0 h1
    cases this
  have hT_nt : ¬T.Subsingleton := fun hs ↦ by
    have h1 : glue 1 ∈ T := show ¬((1 : ℤ) ≤ 0) from by decide
    have h2 : glue 2 ∈ T := show ¬((2 : ℤ) ≤ 0) from by decide
    have := hs h1 h2
    cases this
  exact not_biconnectedSpace_of_partition hS_pc hT_pc disjoint_compl_right (union_compl_self S)
    hS_nt hT_nt

end InfiniteAlpha

end General

end CofiniteChain

/-! ### The `ℤ`-chain of cofinite natural numbers -/

/-- The locally finite `ℤ`-chain of cofinite copies of `ℕ`. -/
abbrev CofiniteNatChain : Type :=
  CofiniteChain ℕ

namespace CofiniteNatChain

/-- `CofiniteNatChain` is countable. -/
instance countable : Countable CofiniteNatChain := by
  let e : CofiniteNatChain ≃ ℤ ⊕ (ℤ × ℕ) :=
    { toFun := fun
        | .glue n => .inl n
        | .link n a => .inr (n, a)
      invFun := fun
        | .inl n => .glue n
        | .inr (n, a) => .link n a
      left_inv := fun
        | .glue _ => rfl
        | .link _ _ => rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr (_, _) => rfl }
  exact e.countable_iff.mpr inferInstance

/-- `CofiniteNatChain` is T₁. -/
theorem t1Space : T1Space CofiniteNatChain := inferInstance

/-- `CofiniteNatChain` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space CofiniteNatChain := CofiniteChain.not_t2Space

/-- `CofiniteNatChain` is not compact. -/
theorem not_compactSpace : ¬CompactSpace CofiniteNatChain := CofiniteChain.not_compactSpace

/-- `CofiniteNatChain` is paracompact. -/
theorem paracompactSpace : ParacompactSpace CofiniteNatChain := inferInstance

/-- `CofiniteNatChain` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace CofiniteNatChain := inferInstance

/-- `CofiniteNatChain` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace CofiniteNatChain := inferInstance

/-- `CofiniteNatChain` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace CofiniteNatChain :=
  CofiniteChain.not_biconnectedSpace

/-- `CofiniteNatChain` is totally path disconnected, being countable and T₁. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace CofiniteNatChain :=
  ⟨fun x _ h ↦ (mem_singleton_iff.mp (pathComponent_eq_singleton_of_countable x ▸ h)).symm⟩

end CofiniteNatChain

/-! ### The `ℤ`-chain of cofinite reals -/

/-- The locally finite `ℤ`-chain of cofinite copies of `ℝ`. -/
abbrev CofiniteRealChain : Type :=
  CofiniteChain ℝ

namespace CofiniteRealChain

open CofiniteChain

/-- Upper bound for a finite subset of `ℝ`. -/
private theorem exists_gt_of_finite (F : Set ℝ) (hF : F.Finite) : ∃ M : ℝ, ∀ r ∈ F, r < M := by
  obtain ⟨M, hM⟩ := hF.bddAbove
  exact ⟨M + 1, fun r hr ↦ lt_of_le_of_lt (hM hr) (lt_add_one M)⟩

/-- An injective continuous path inside link `n` of `CofiniteRealChain`, connecting any two
distinct points `x, y` of link `n` through `{link n (M + t) | 0 < t < 1}`. -/
private def linkArc (n : ℤ) (x y : CofiniteRealChain)
    (hx : x = glue n ∨ x = glue (n + 1) ∨ ∃ r : ℝ, x = link n r)
    (hy : y = glue n ∨ y = glue (n + 1) ∨ ∃ r : ℝ, y = link n r)
    (hxy : x ≠ y) (M : ℝ)
    (hxM : ∀ r : ℝ, x = link n r → r ≤ M)
    (hyM : ∀ r : ℝ, y = link n r → r ≤ M) :
    {p : Path x y // Function.Injective p ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → p t = link n (M + (t : ℝ))} := by
  let f : unitInterval → CofiniteRealChain := fun t ↦
    if t = 0 then x else if t = 1 then y else link n (M + (t : ℝ))
  have hf_inj : Function.Injective f := by
    intro s t hst
    have hgt : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → M < M + (u : ℝ) := fun u hu0 _ ↦ by
      have hpos : (0 : ℝ) < (u : ℝ) :=
        lt_of_le_of_ne u.property.1 (fun h ↦ hu0 (Subtype.ext h.symm))
      linarith
    have hne_x : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → link n (M + (u : ℝ)) ≠ x :=
      fun u hu0 hu1 h ↦ by linarith [hxM _ h.symm, hgt u hu0 hu1]
    have hne_y : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → link n (M + (u : ℝ)) ≠ y :=
      fun u hu0 hu1 h ↦ by linarith [hyM _ h.symm, hgt u hu0 hu1]
    dsimp only [f] at hst
    by_cases hs0 : s = 0
    · subst hs0; simp only [↓reduceIte] at hst
      by_cases ht0 : t = 0
      · exact ht0.symm
      · simp only [ht0, ↓reduceIte] at hst
        by_cases ht1 : t = 1
        · simp only [ht1, ↓reduceIte] at hst; exact (hxy hst).elim
        · simp only [ht1, ↓reduceIte] at hst; exact (hne_x t ht0 ht1 hst.symm).elim
    · simp only [hs0, ↓reduceIte] at hst
      by_cases hs1 : s = 1
      · subst hs1; simp only [↓reduceIte] at hst
        by_cases ht0 : t = 0
        · simp only [ht0, ↓reduceIte] at hst; exact (hxy hst.symm).elim
        · simp only [ht0, ↓reduceIte] at hst
          by_cases ht1 : t = 1
          · exact ht1.symm
          · simp only [ht1, ↓reduceIte] at hst; exact (hne_y t ht0 ht1 hst.symm).elim
      · simp only [hs1, ↓reduceIte] at hst
        by_cases ht0 : t = 0
        · simp only [ht0, ↓reduceIte] at hst; exact (hne_x s hs0 hs1 hst).elim
        · simp only [ht0, ↓reduceIte] at hst
          by_cases ht1 : t = 1
          · simp only [ht1, ↓reduceIte] at hst; exact (hne_y s hs0 hs1 hst).elim
          · simp only [ht1, ↓reduceIte] at hst
            have hval := (link.inj hst).2
            exact Subtype.ext (by linarith)
  have hf_cont : Continuous f := by
    rw [continuous_def]
    intro U hUo
    have hfin_of : ∀ t : unitInterval, f t ∈ U → {r : ℝ | link n r ∉ U}.Finite := by
      intro t htU
      dsimp only [f] at htU
      split_ifs at htU with ht0 ht1
      · rcases hx with rfl | rfl | ⟨r, rfl⟩
        · exact (hUo.1 n htU).2
        · simpa using (hUo.1 (n + 1) htU).1
        · exact hUo.2 n r htU
      · rcases hy with rfl | rfl | ⟨r, rfl⟩
        · exact (hUo.1 n htU).2
        · simpa using (hUo.1 (n + 1) htU).1
        · exact hUo.2 n r htU
      · exact hUo.2 n _ htU
    by_cases hne : (f ⁻¹' U).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have hbad_fin : {r : ℝ | link n r ∉ U}.Finite := hfin_of t₀ ht₀
      have hcompl_fin : (f ⁻¹' U)ᶜ.Finite := by
        let badT : Set unitInterval :=
          {0, 1} ∪ (fun t : unitInterval ↦ M + (t : ℝ)) ⁻¹' {r : ℝ | link n r ∉ U}
        have hbadT_fin : badT.Finite := by
          refine ((finite_singleton _).union (finite_singleton _)).union ?_
          exact hbad_fin.preimage (fun a _ b _ h ↦ Subtype.ext (by linarith))
        refine hbadT_fin.subset ?_
        intro t ht
        by_cases ht0 : t = 0
        · exact Or.inl (Or.inl ht0)
        · by_cases ht1 : t = 1
          · exact Or.inl (Or.inr ht1)
          · right
            change link n (M + (t : ℝ)) ∉ U
            have hft : f t = link n (M + (t : ℝ)) := by simp [f, ht0, ht1]
            exact hft ▸ ht
      exact isClosed_compl_iff.mp hcompl_fin.isClosed
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact isOpen_empty
  refine ⟨⟨⟨f, hf_cont⟩, by simp [f], by simp [f]⟩, hf_inj, fun t ht0 ht1 ↦ ?_⟩
  change f t = _
  simp [f, ht0, ht1]

/-- An injective arc from `glue n` to `glue (n + k)` staying inside links `[n, n + k - 1]`. -/
private theorem exists_arc_glue_add (n : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ p : Path (glue (α := ℝ) n) (glue (n + k)),
      Function.Injective p ∧
      ∀ t : unitInterval,
        (∃ m : ℤ, n ≤ m ∧ m ≤ n + k ∧ p t = glue m) ∨
        (∃ m : ℤ, ∃ r : ℝ, n ≤ m ∧ m < n + k ∧ p t = link m r) := by
  induction k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨p, hp_inj, hp_mid⟩ := linkArc n (glue n) (glue (n + 1))
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (fun h ↦ by have := glue.inj h; omega) 0
        (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      refine ⟨p.cast rfl (by simp), hp_inj, fun t ↦ ?_⟩
      by_cases ht0 : t = 0
      · left; exact ⟨n, le_rfl, by omega, by simp [ht0]⟩
      · by_cases ht1 : t = 1
        · left; exact ⟨n + 1, by omega, by simp, by simp [ht1]⟩
        · right; exact ⟨n, 0 + (t : ℝ), le_rfl, by simp, hp_mid t ht0 ht1⟩
    · obtain ⟨p, hp_inj, hp_rng⟩ := ih (Nat.pos_of_ne_zero hk0)
      obtain ⟨q, hq_inj, hq_mid⟩ := linkArc (n + k) (glue (n + k)) (glue (n + k + 1))
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (fun h ↦ by have := glue.inj h; omega) 0
        (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      have hmeet : ∀ s t, p s = q t → s = 1 ∧ t = 0 := by
        intro s t hst
        have ht0 : t = 0 := by
          by_contra ht0
          by_cases ht1 : t = 1
          · rw [ht1, q.target] at hst
            rcases hp_rng s with ⟨m, _, hle, hm⟩ | ⟨m, _, _, _, hm⟩
            · rw [hm] at hst; have := glue.inj hst; omega
            · rw [hm] at hst; cases hst
          · rw [hq_mid t ht0 ht1] at hst
            rcases hp_rng s with ⟨m, _, _, hm⟩ | ⟨m, _, _, hlt, hm⟩
            · rw [hm] at hst; cases hst
            · rw [hm] at hst; have := (link.inj hst).1; omega
        subst ht0
        rw [q.source] at hst
        exact ⟨hp_inj (hst.trans p.target.symm), rfl⟩
      have hcast_eq : n + ((k + 1 : ℕ) : ℤ) = n + (k : ℤ) + 1 := by push_cast; ring
      refine ⟨(p.trans q).cast rfl (congrArg glue hcast_eq),
        injective_path_trans p q hp_inj hq_inj hmeet, fun t ↦ ?_⟩
      rw [Path.cast_coe, Path.trans_apply]
      split_ifs with ht
      · rcases hp_rng _ with ⟨m, h1, h2, hm⟩ | ⟨m, r, h1, h2, hm⟩
        · left; exact ⟨m, h1, by omega, hm⟩
        · right; exact ⟨m, r, h1, by omega, hm⟩
      · set u : unitInterval := ⟨2 * (t : ℝ) - 1, _⟩
        by_cases hu0 : u = 0
        · left; exact ⟨n + k, by omega, by omega, by rw [hu0, q.source]⟩
        · by_cases hu1 : u = 1
          · left; exact ⟨n + k + 1, by omega, by omega, by rw [hu1, q.target]⟩
          · right; exact ⟨n + k, 0 + (u : ℝ), by omega, by omega, hq_mid u hu0 hu1⟩

/-- Link index of a point in `CofiniteRealChain`. -/
private def linkIdx : CofiniteRealChain → ℤ
  | .glue n => n
  | .link n _ => n

/-- Real coordinate of a point in `CofiniteRealChain` (`0` at glue points). -/
private def realCoord : CofiniteRealChain → ℝ
  | .glue _ => 0
  | .link _ r => r

/-- `CofiniteRealChain` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace CofiniteRealChain := by
  refine ⟨fun x y hxy ↦ ?_⟩
  wlog hle : linkIdx x ≤ linkIdx y generalizing x y
  · obtain ⟨p, hp⟩ := this y x hxy.symm (le_of_not_ge hle)
    exact ⟨p.symm, fun s t h ↦ by
      have := hp h
      exact unitInterval.symm_symm s ▸ unitInterval.symm_symm t ▸ congrArg unitInterval.symm this⟩
  by_cases heq : linkIdx x = linkIdx y
  · set n := linkIdx x
    have hx : x = glue n ∨ x = glue (n + 1) ∨ ∃ r : ℝ, x = link n r := by
      cases x with
      | glue m => exact Or.inl rfl
      | link m r => exact Or.inr (Or.inr ⟨r, rfl⟩)
    have hy : y = glue n ∨ y = glue (n + 1) ∨ ∃ r : ℝ, y = link n r := by
      cases y with
      | glue m => exact Or.inl (congrArg glue heq.symm)
      | link m r => exact Or.inr (Or.inr ⟨r, by congr 1; exact heq.symm⟩)
    let M : ℝ := max (realCoord x) (realCoord y)
    obtain ⟨p, hp, -⟩ := linkArc n x y hx hy hxy M
      (fun r hr ↦ by
        have hrc : realCoord x = r := by rw [hr]; rfl
        exact hrc ▸ le_max_left _ _)
      (fun r hr ↦ by
        have hrc : realCoord y = r := by rw [hr]; rfl
        exact hrc ▸ le_max_right _ _)
    exact ⟨p, hp⟩
  · have hlt : linkIdx x < linkIdx y := lt_of_le_of_ne hle heq
    set nx := linkIdx x with hnx_def
    set ny := linkIdx y with hny_def
    have hx_link : x = glue nx ∨ x = glue (nx + 1) ∨ ∃ r : ℝ, x = link nx r := by
      cases x with
      | glue m => exact Or.inl rfl
      | link m r => exact Or.inr (Or.inr ⟨r, rfl⟩)
    have hx_ne : x ≠ glue (nx + 1) := by
      cases x with
      | glue m => intro h; have := glue.inj h; change m = m + 1 at this; omega
      | link m r => intro h; cases h
    obtain ⟨px, hpx_inj, hpx_mid⟩ := linkArc nx x (glue (nx + 1)) hx_link (Or.inr (Or.inl rfl))
      hx_ne (realCoord x) (fun r hr ↦ by rw [hr]; exact le_rfl)
      (fun _ h ↦ by cases h)
    by_cases hy_eq : y = glue (nx + 1)
    · subst hy_eq
      exact ⟨px, hpx_inj⟩
    have h_ne_x_of_ge : ∀ z : CofiniteRealChain, nx + 1 ≤ linkIdx z → z ≠ x := by
      intro z hz hzx
      subst hzx
      exact absurd hz (by omega)
    have h_right : ∃ q : Path (glue (nx + 1)) y, Function.Injective q ∧
        ∀ t : unitInterval, t ≠ 0 →
          (∀ r : ℝ, q t ≠ link nx r) ∧ q t ≠ x ∧ q t ≠ glue (nx + 1) := by
      by_cases h1 : nx + 1 = ny
      · cases y with
        | glue m =>
          have hmy : ny = m := rfl
          exact (hy_eq (congrArg glue (hmy.symm.trans h1.symm))).elim
        | link m ry =>
          have hmy : ny = m := rfl
          have hmn : m = nx + 1 := hmy.symm.trans h1.symm
          subst hmn
          obtain ⟨qy, hqy_inj, hqy_mid⟩ := linkArc (nx + 1) (glue (nx + 1)) (link (nx + 1) ry)
            (Or.inl rfl) (Or.inr (Or.inr ⟨ry, rfl⟩)) (fun h ↦ by cases h) ry
            (fun _ h ↦ by cases h) (fun r hr ↦ (link.inj hr).2.symm.le)
          refine ⟨qy, hqy_inj, fun t ht0 ↦ ?_⟩
          refine ⟨?_, ?_, fun h ↦ ht0 (hqy_inj (h.trans qy.source.symm))⟩
          · by_cases ht1 : t = 1
            · rw [ht1, qy.target]; intro r h; have := (link.inj h).1; omega
            · rw [hqy_mid t ht0 ht1]; intro r h; have := (link.inj h).1; omega
          · by_cases ht1 : t = 1
            · rw [ht1, qy.target]; exact h_ne_x_of_ge _ (by simp [linkIdx])
            · rw [hqy_mid t ht0 ht1]; exact h_ne_x_of_ge _ (by simp [linkIdx])
      · have hk : 0 < Int.natAbs (ny - (nx + 1)) := by omega
        obtain ⟨q₁, hq₁_inj, hq₁_rng⟩ :=
          exists_arc_glue_add (nx + 1) (Int.natAbs (ny - (nx + 1))) hk
        have hadd : ny = nx + 1 + (Int.natAbs (ny - (nx + 1)) : ℤ) := by omega
        let q₁' : Path (glue (nx + 1)) (glue ny) := q₁.cast rfl (congrArg glue hadd)
        cases y with
        | glue m =>
          have hmy : m = ny := rfl
          refine ⟨q₁'.cast rfl (congrArg glue hmy), hq₁_inj, fun t ht0 ↦ ?_⟩
          refine ⟨?_, ?_, fun h ↦ ht0 (hq₁_inj (h.trans q₁'.source.symm))⟩
          · intro r
            rw [Path.cast_coe, Path.cast_coe]
            rcases hq₁_rng t with ⟨k, _, _, hk_eq⟩ | ⟨k, r', h1', _, hk_eq⟩
            · rw [hk_eq]; intro h; cases h
            · rw [hk_eq]; intro h; have := (link.inj h).1; omega
          · rw [Path.cast_coe, Path.cast_coe]
            rcases hq₁_rng t with ⟨k, h1', _, hk_eq⟩ | ⟨k, r', h1', _, hk_eq⟩
            · rw [hk_eq]; exact h_ne_x_of_ge _ h1'
            · rw [hk_eq]; exact h_ne_x_of_ge _ h1'
        | link m ry =>
          have hmy : m = ny := rfl
          let q₁'' : Path (glue (nx + 1)) (glue m) := q₁'.cast rfl (congrArg glue hmy)
          obtain ⟨q₂, hq₂_inj, hq₂_mid⟩ := linkArc m (glue m) (link m ry)
            (Or.inl rfl) (Or.inr (Or.inr ⟨ry, rfl⟩)) (fun h ↦ by cases h) ry
            (fun _ h ↦ by cases h) (fun r hr ↦ (link.inj hr).2.symm.le)
          have hmeet12 : ∀ s t, q₁'' s = q₂ t → s = 1 ∧ t = 0 := by
            intro s t hst
            have ht0 : t = 0 := by
              by_contra ht0
              by_cases ht1 : t = 1
              · rw [ht1, q₂.target] at hst
                rcases hq₁_rng s with ⟨k, _, _, hk_eq⟩ | ⟨k, _, _, h2', hk_eq⟩
                · change q₁ s = _ at hst; rw [hk_eq] at hst; cases hst
                · change q₁ s = _ at hst; rw [hk_eq] at hst
                  have := (link.inj hst).1; omega
              · rw [hq₂_mid t ht0 ht1] at hst
                rcases hq₁_rng s with ⟨k, _, _, hk_eq⟩ | ⟨k, _, _, h2', hk_eq⟩
                · change q₁ s = _ at hst; rw [hk_eq] at hst; cases hst
                · change q₁ s = _ at hst; rw [hk_eq] at hst
                  have := (link.inj hst).1; omega
            subst ht0
            rw [q₂.source] at hst
            exact ⟨hq₁_inj (hst.trans q₁''.target.symm), rfl⟩
          have htrans_inj := injective_path_trans q₁'' q₂ hq₁_inj hq₂_inj hmeet12
          refine ⟨q₁''.trans q₂, htrans_inj, fun t ht0 ↦ ?_⟩
          refine ⟨?_, ?_, fun h ↦ ht0 (htrans_inj (h.trans (q₁''.trans q₂).source.symm))⟩
          · intro r
            rw [Path.trans_apply]
            split_ifs with ht
            · rw [Path.cast_coe, Path.cast_coe]
              rcases hq₁_rng _ with ⟨k, _, _, hk_eq⟩ | ⟨k, r', h1', _, hk_eq⟩
              · rw [hk_eq]; intro h; cases h
              · rw [hk_eq]; intro h; have := (link.inj h).1; omega
            · set u : unitInterval := ⟨2 * (t : ℝ) - 1, _⟩
              by_cases hu0 : u = 0
              · rw [hu0, q₂.source]; intro h; cases h
              · by_cases hu1 : u = 1
                · rw [hu1, q₂.target]; intro h; have := (link.inj h).1; omega
                · rw [hq₂_mid u hu0 hu1]; intro h; have := (link.inj h).1; omega
          · rw [Path.trans_apply]
            split_ifs with ht
            · rw [Path.cast_coe, Path.cast_coe]
              rcases hq₁_rng _ with ⟨k, h1', _, hk_eq⟩ | ⟨k, r', h1', _, hk_eq⟩
              · rw [hk_eq]; exact h_ne_x_of_ge _ h1'
              · rw [hk_eq]; exact h_ne_x_of_ge _ h1'
            · set u : unitInterval := ⟨2 * (t : ℝ) - 1, _⟩
              by_cases hu0 : u = 0
              · rw [hu0, q₂.source]; exact h_ne_x_of_ge _ (by dsimp [linkIdx]; omega)
              · by_cases hu1 : u = 1
                · rw [hu1, q₂.target]; exact h_ne_x_of_ge _ (by dsimp [linkIdx]; omega)
                · rw [hq₂_mid u hu0 hu1]; exact h_ne_x_of_ge _ (by dsimp [linkIdx]; omega)
    obtain ⟨q, hq_inj, hq_avoid⟩ := h_right
    refine ⟨px.trans q, injective_path_trans px q hpx_inj hq_inj fun s t hst ↦ ?_⟩
    have ht0 : t = 0 := by
      by_contra ht0
      obtain ⟨h1, h2, h3⟩ := hq_avoid t ht0
      by_cases hs0 : s = 0
      · rw [hs0, px.source] at hst; exact h2 hst.symm
      · by_cases hs1 : s = 1
        · rw [hs1, px.target] at hst; exact h3 hst.symm
        · rw [hpx_mid s hs0 hs1] at hst; exact h1 _ hst.symm
    subst ht0
    rw [q.source] at hst
    exact ⟨hpx_inj (hst.trans px.target.symm), rfl⟩

/-- Every open neighbourhood of `glue n` in `CofiniteRealChain` contains an open arc-connected
neighbourhood. -/
private theorem exists_open_arcConnected_glue (n : ℤ) (U : Set CofiniteRealChain)
    (hUo : IsOpen U) (hxU : glue n ∈ U) :
    ∃ V : Set CofiniteRealChain, IsOpen V ∧ glue n ∈ V ∧ V ⊆ U ∧ ArcConnectedSpace V := by
  let F₁ : Set ℝ := {r | link (n - 1) r ∉ U}
  let F₂ : Set ℝ := {r | link n r ∉ U}
  have hF₁ : F₁.Finite := (hUo.1 n hxU).1
  have hF₂ : F₂.Finite := (hUo.1 n hxU).2
  let V : Set CofiniteRealChain :=
    {y | y = glue n ∨ (∃ r : ℝ, r ∉ F₁ ∧ y = link (n - 1) r) ∨
      (∃ r : ℝ, r ∉ F₂ ∧ y = link n r)}
  have hVo : IsOpen V := by
    refine ⟨fun m hm ↦ ?_, fun m a hm ↦ ?_⟩
    · rcases hm with h | ⟨_, -, h⟩ | ⟨_, -, h⟩
      · have hmn : m = n := glue.inj h
        subst hmn
        exact ⟨hF₁.subset fun b hb ↦ by by_contra hnb; exact hb (Or.inr (Or.inl ⟨b, hnb, rfl⟩)),
          hF₂.subset fun b hb ↦ by by_contra hnb; exact hb (Or.inr (Or.inr ⟨b, hnb, rfl⟩))⟩
      · cases h
      · cases h
    · rcases hm with h | ⟨_, -, h⟩ | ⟨_, -, h⟩
      · cases h
      · have hmn : m = n - 1 := (link.inj h).1
        subst hmn
        exact hF₁.subset fun b hb ↦ by by_contra hnb; exact hb (Or.inr (Or.inl ⟨b, hnb, rfl⟩))
      · have hmn : m = n := (link.inj h).1
        subst hmn
        exact hF₂.subset fun b hb ↦ by by_contra hnb; exact hb (Or.inr (Or.inr ⟨b, hnb, rfl⟩))
  have hVU : V ⊆ U := by
    rintro y (rfl | ⟨_, hr, rfl⟩ | ⟨_, hr, rfl⟩)
    · exact hxU
    · exact not_not.mp hr
    · exact not_not.mp hr
  obtain ⟨M₁, hM₁⟩ := exists_gt_of_finite F₁ hF₁
  obtain ⟨M₂, hM₂⟩ := exists_gt_of_finite F₂ hF₂
  let gV : V := ⟨glue n, Or.inl rfl⟩
  have hside1 : ∀ a b : V, a ≠ b →
      (a.val = glue n ∨ ∃ r, r ∉ F₁ ∧ a.val = link (n - 1) r) →
      (b.val = glue n ∨ ∃ r, r ∉ F₁ ∧ b.val = link (n - 1) r) →
      ∃ p : Path a b, Function.Injective p ∧
        ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ∃ r, (p t).val = link (n - 1) r := by
    intro a b hab ha hb
    let M : ℝ := max M₁ (max (realCoord a.val) (realCoord b.val))
    have ha' : a.val = glue (n - 1) ∨ a.val = glue ((n - 1) + 1) ∨
        ∃ r, a.val = link (n - 1) r := by
      rcases ha with h | ⟨r, -, h⟩
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inr (Or.inr ⟨r, h⟩)
    have hb' : b.val = glue (n - 1) ∨ b.val = glue ((n - 1) + 1) ∨
        ∃ r, b.val = link (n - 1) r := by
      rcases hb with h | ⟨r, -, h⟩
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inr (Or.inr ⟨r, h⟩)
    obtain ⟨p, hp_inj, hp_mid⟩ := linkArc (n - 1) a.val b.val ha' hb'
      (fun h ↦ hab (Subtype.ext h)) M
      (fun r hr ↦ by
        have hrc : realCoord a.val = r := by rw [hr]; rfl
        exact hrc ▸ (le_max_left _ _).trans (le_max_right _ _))
      (fun r hr ↦ by
        have hrc : realCoord b.val = r := by rw [hr]; rfl
        exact hrc ▸ (le_max_right _ _).trans (le_max_right _ _))
    have hp_mem : ∀ t : unitInterval, p t ∈ V := by
      intro t
      by_cases ht0 : t = 0
      · rw [ht0, p.source]; exact a.property
      · by_cases ht1 : t = 1
        · rw [ht1, p.target]; exact b.property
        · rw [hp_mid t ht0 ht1]
          refine Or.inr (Or.inl ⟨M + (t : ℝ), fun hmem ↦ ?_, rfl⟩)
          have htpos : (0 : ℝ) < (t : ℝ) :=
            lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
          linarith [hM₁ _ hmem, le_max_left M₁ (max (realCoord a.val) (realCoord b.val))]
    let pV : Path a b :=
      { toFun := fun t ↦ ⟨p t, hp_mem t⟩
        continuous_toFun := p.continuous.subtype_mk hp_mem
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact ⟨pV, fun s t h ↦ hp_inj (congrArg Subtype.val h), fun t ht0 ht1 ↦
      ⟨M + (t : ℝ), hp_mid t ht0 ht1⟩⟩
  have hside2 : ∀ a b : V, a ≠ b →
      (a.val = glue n ∨ ∃ r, r ∉ F₂ ∧ a.val = link n r) →
      (b.val = glue n ∨ ∃ r, r ∉ F₂ ∧ b.val = link n r) →
      ∃ p : Path a b, Function.Injective p ∧
        ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ∃ r, (p t).val = link n r := by
    intro a b hab ha hb
    let M : ℝ := max M₂ (max (realCoord a.val) (realCoord b.val))
    have ha' : a.val = glue n ∨ a.val = glue (n + 1) ∨ ∃ r, a.val = link n r := by
      rcases ha with h | ⟨r, -, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨r, h⟩)
    have hb' : b.val = glue n ∨ b.val = glue (n + 1) ∨ ∃ r, b.val = link n r := by
      rcases hb with h | ⟨r, -, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨r, h⟩)
    obtain ⟨p, hp_inj, hp_mid⟩ := linkArc n a.val b.val ha' hb'
      (fun h ↦ hab (Subtype.ext h)) M
      (fun r hr ↦ by
        have hrc : realCoord a.val = r := by rw [hr]; rfl
        exact hrc ▸ (le_max_left _ _).trans (le_max_right _ _))
      (fun r hr ↦ by
        have hrc : realCoord b.val = r := by rw [hr]; rfl
        exact hrc ▸ (le_max_right _ _).trans (le_max_right _ _))
    have hp_mem : ∀ t : unitInterval, p t ∈ V := by
      intro t
      by_cases ht0 : t = 0
      · rw [ht0, p.source]; exact a.property
      · by_cases ht1 : t = 1
        · rw [ht1, p.target]; exact b.property
        · rw [hp_mid t ht0 ht1]
          refine Or.inr (Or.inr ⟨M + (t : ℝ), fun hmem ↦ ?_, rfl⟩)
          have htpos : (0 : ℝ) < (t : ℝ) :=
            lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
          linarith [hM₂ _ hmem, le_max_left M₂ (max (realCoord a.val) (realCoord b.val))]
    let pV : Path a b :=
      { toFun := fun t ↦ ⟨p t, hp_mem t⟩
        continuous_toFun := p.continuous.subtype_mk hp_mem
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact ⟨pV, fun s t h ↦ hp_inj (congrArg Subtype.val h), fun t ht0 ht1 ↦
      ⟨M + (t : ℝ), hp_mid t ht0 ht1⟩⟩
  have hcross : ∀ a b : V,
      (∃ r, r ∉ F₁ ∧ a.val = link (n - 1) r) → (∃ r, r ∉ F₂ ∧ b.val = link n r) →
      ∃ p : Path a b, Function.Injective p := by
    intro a b ha1 hb2
    have hag : a ≠ gV := fun h ↦ by
      obtain ⟨_, -, h1⟩ := ha1
      have := congrArg Subtype.val h
      rw [h1] at this; cases this
    have hgb : gV ≠ b := fun h ↦ by
      obtain ⟨_, -, h2⟩ := hb2
      have := congrArg Subtype.val h
      rw [h2] at this; cases this
    obtain ⟨p, hp_inj, hp_mid⟩ := hside1 a gV hag (Or.inr ha1) (Or.inl rfl)
    obtain ⟨q, hq_inj, hq_mid⟩ := hside2 gV b hgb (Or.inl rfl) (Or.inr hb2)
    refine ⟨p.trans q, injective_path_trans p q hp_inj hq_inj fun s t hst ↦ ?_⟩
    have hval := congrArg Subtype.val hst
    have hside_a : ∀ s', s' ≠ 1 → ∃ r, (p s').val = link (n - 1) r := fun s' hs1 ↦ by
      by_cases hs0 : s' = 0
      · rw [hs0, p.source]; obtain ⟨r, -, hr⟩ := ha1; exact ⟨r, hr⟩
      · exact hp_mid s' hs0 hs1
    have hside_b : ∀ t', t' ≠ 0 → ∃ r, (q t').val = link n r := fun t' ht0 ↦ by
      by_cases ht1 : t' = 1
      · rw [ht1, q.target]; obtain ⟨r, -, hr⟩ := hb2; exact ⟨r, hr⟩
      · exact hq_mid t' ht0 ht1
    have hs1 : s = 1 := by
      by_contra hs1
      obtain ⟨r₁, hr₁⟩ := hside_a s hs1
      by_cases ht0 : t = 0
      · rw [ht0, q.source] at hval; rw [hr₁] at hval; cases hval
      · obtain ⟨r₂, hr₂⟩ := hside_b t ht0
        rw [hr₁, hr₂] at hval; have := (link.inj hval).1; omega
    subst hs1
    rw [p.target] at hst
    exact ⟨rfl, hq_inj (hst.symm.trans q.source.symm)⟩
  refine ⟨V, hVo, Or.inl rfl, hVU, ⟨fun a b hab ↦ ?_⟩⟩
  rcases a.property with ha0 | ha1 | ha2
  · rcases b.property with hb0 | hb1 | hb2
    · exact (hab (Subtype.ext (ha0.trans hb0.symm))).elim
    · obtain ⟨p, hp, -⟩ := hside1 a b hab (Or.inl ha0) (Or.inr hb1); exact ⟨p, hp⟩
    · obtain ⟨p, hp, -⟩ := hside2 a b hab (Or.inl ha0) (Or.inr hb2); exact ⟨p, hp⟩
  · rcases b.property with hb0 | hb1 | hb2
    · obtain ⟨p, hp, -⟩ := hside1 a b hab (Or.inr ha1) (Or.inl hb0); exact ⟨p, hp⟩
    · obtain ⟨p, hp, -⟩ := hside1 a b hab (Or.inr ha1) (Or.inr hb1); exact ⟨p, hp⟩
    · exact hcross a b ha1 hb2
  · rcases b.property with hb0 | hb1 | hb2
    · obtain ⟨p, hp, -⟩ := hside2 a b hab (Or.inr ha2) (Or.inl hb0); exact ⟨p, hp⟩
    · obtain ⟨p, hp⟩ := hcross b a hb1 ha2
      exact ⟨p.symm, fun s t h ↦
        unitInterval.symm_symm s ▸ unitInterval.symm_symm t ▸ congrArg unitInterval.symm (hp h)⟩
    · obtain ⟨p, hp, -⟩ := hside2 a b hab (Or.inr ha2) (Or.inr hb2); exact ⟨p, hp⟩

/-- `CofiniteRealChain` is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace CofiniteRealChain := by
  refine ⟨fun x U hUo hxU ↦ ?_⟩
  cases x with
  | glue n => exact exists_open_arcConnected_glue n U hUo hxU
  | link n r₀ =>
    let F : Set ℝ := {r | link n r ∉ U}
    have hF : F.Finite := hUo.2 n r₀ hxU
    let V : Set CofiniteRealChain := {y | ∃ r : ℝ, r ∉ F ∧ y = link n r}
    have hVo : IsOpen V := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, -, h⟩; cases h
      · rintro m a ⟨_, -, h⟩
        have hmn : m = n := (link.inj h).1
        subst hmn
        exact hF.subset fun b hb ↦ by by_contra hnb; exact hb ⟨b, hnb, rfl⟩
    have hxV : link n r₀ ∈ V := ⟨r₀, not_not.mpr hxU, rfl⟩
    have hVU : V ⊆ U := fun _ ⟨_, hr, hy⟩ ↦ hy ▸ not_not.mp hr
    refine ⟨V, hVo, hxV, hVU, ⟨fun a b hab ↦ ?_⟩⟩
    obtain ⟨ra, hra, haeq⟩ := a.property
    obtain ⟨rb, hrb, hbeq⟩ := b.property
    obtain ⟨MF, hMF⟩ := exists_gt_of_finite F hF
    let M : ℝ := max MF (max ra rb)
    obtain ⟨p, hp_inj, hp_mid⟩ := linkArc n a.val b.val
      (Or.inr (Or.inr ⟨ra, haeq⟩)) (Or.inr (Or.inr ⟨rb, hbeq⟩))
      (fun h ↦ hab (Subtype.ext h)) M
      (fun r hr ↦ by
        rw [haeq] at hr
        have hrr : r = ra := (link.inj hr).2.symm
        exact hrr ▸ (le_max_left ra rb).trans (le_max_right MF _))
      (fun r hr ↦ by
        rw [hbeq] at hr
        have hrr : r = rb := (link.inj hr).2.symm
        exact hrr ▸ (le_max_right ra rb).trans (le_max_right MF _))
    have hp_mem : ∀ t : unitInterval, p t ∈ V := by
      intro t
      by_cases ht0 : t = 0
      · rw [ht0, p.source]; exact a.property
      · by_cases ht1 : t = 1
        · rw [ht1, p.target]; exact b.property
        · rw [hp_mid t ht0 ht1]
          refine ⟨M + (t : ℝ), fun hmem ↦ ?_, rfl⟩
          have htpos : (0 : ℝ) < (t : ℝ) :=
            lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
          linarith [hMF _ hmem, le_max_left MF (max ra rb)]
    let pV : Path a b :=
      { toFun := fun t ↦ ⟨p t, hp_mem t⟩
        continuous_toFun := p.continuous.subtype_mk hp_mem
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact ⟨pV, fun s t h ↦ hp_inj (congrArg Subtype.val h)⟩

/-- `CofiniteRealChain` is T₁. -/
theorem t1Space : T1Space CofiniteRealChain := inferInstance

/-- `CofiniteRealChain` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space CofiniteRealChain := CofiniteChain.not_t2Space

/-- `CofiniteRealChain` is not compact. -/
theorem not_compactSpace : ¬CompactSpace CofiniteRealChain := CofiniteChain.not_compactSpace

/-- `CofiniteRealChain` is paracompact. -/
theorem paracompactSpace : ParacompactSpace CofiniteRealChain := inferInstance

/-- `CofiniteRealChain` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace CofiniteRealChain := inferInstance

/-- `CofiniteRealChain` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace CofiniteRealChain :=
  CofiniteChain.not_biconnectedSpace

end CofiniteRealChain

end TopologyByExample
