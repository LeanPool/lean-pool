/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Cardinals

/-!
# The order topology of `ω₁`

Z. Balogh's spaces are built on `2 ^ κ × ω₁`, and every open set traces on each column to a set
open in the order topology of `ω₁`. This file proves the facts about that topology which the
construction uses. They are routine supporting facts, proved here for the formalization of
Balogh's paper.

The topology is installed on `Omega1` as a **scoped** instance in the namespace
`TopologyByExample.Morita.Balogh`, so it is available in that namespace (and wherever the
namespace is opened) but does not put a global topology on the type
`(aleph 1).ord.ToType`. (The space built on `Col κ × Omega1` carries its own topology, not the
product one.)

* Countable sets are strictly bounded above, `ω₁` has no largest element, and every nonempty
  countable set has a least upper bound.
* `isLUB_mem_of_cofinal`: if `a` is the least upper bound of a nonempty set `s` and the members of
  `s` in a closed set `F` are cofinal in `s`, then `a ∈ F`.
* `exists_eq_univ_of_monotone` (countable compactness, in the form of Balogh's Lemma 2.3): if an
  increasing sequence of open sets covers `ω₁`, one of its members is all of `ω₁`.
* `bddAbove_or_bddAbove_of_disjoint`: of two disjoint closed subsets of `ω₁`, one is bounded.
* `isClopen_Iic`, `isClopen_Ioi`, `isClopen_Ioc`: closed initial segments, open final segments and
  half-open intervals are clopen. (Open initial segments `Iio μ` are open, but not closed when `μ`
  is a limit.)
* `exists_isClopen_between`: a bounded closed set inside an open set lies in a clopen set inside
  that open set.
* `exists_isClopen_shrink` (a form of strong zero-dimensionality, used in Balogh's
  construction): if a clopen set `Q` is covered by open sets `V₀` and `V₁`, there is a clopen
  `P ⊆ Q ∩ V₁` with `Q \ P ⊆ V₀`; thus `(Q \ P, P)` is a clopen partition of `Q` refining
  `(V₀, V₁)`.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, §1 (the column-by-column construction) and Lemma 2.3.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set
open scoped Cardinal

namespace TopologyByExample.Morita.Balogh

/-- The order topology on `Omega1` (scoped to this namespace). -/
scoped instance : TopologicalSpace Omega1 := Preorder.topology Omega1

/-- `Omega1` carries the order topology. -/
scoped instance : OrderTopology Omega1 := ⟨rfl⟩

/-! ## Bounds -/

/-- The initial ordinal of `ℵ₁` has uncountable cofinality. -/
theorem aleph0_lt_cof_omega1 : ℵ₀ < (Cardinal.aleph.{0} 1).ord.cof := by
  rw [Cardinal.isRegular_aleph_one.cof_ord]
  exact Cardinal.aleph0_lt_aleph_one

/-- A countable subset of `Omega1` is strictly bounded above. -/
theorem exists_gt_of_countable {s : Set Omega1} (hs : s.Countable) : ∃ a, ∀ x ∈ s, x < a := by
  obtain ⟨a, ha⟩ := exists_toType_above_of_lt_cof (ι := s)
    ((Cardinal.le_aleph0_iff_set_countable.2 hs).trans_lt aleph0_lt_cof_omega1) Subtype.val
  exact ⟨a, fun x hx ↦ ha ⟨x, hx⟩⟩

/-- `Omega1` has no largest element. -/
instance : NoMaxOrder Omega1 :=
  ⟨fun a ↦ by
    obtain ⟨b, hb⟩ := exists_gt_of_countable (countable_singleton a)
    exact ⟨b, hb a rfl⟩⟩

/-- `Omega1` is nonempty. -/
instance : Nonempty Omega1 := by
  rw [← Cardinal.mk_ne_zero_iff, mk_omega1]
  exact (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'

attribute [local instance] WellFoundedLT.toOrderBot
  WellFoundedLT.conditionallyCompleteLinearOrderBot

/-- A nonempty countable subset of `Omega1` has a least upper bound. -/
theorem exists_isLUB_of_countable {s : Set Omega1} (hs : s.Countable) (hne : s.Nonempty) :
    ∃ a, IsLUB s a := by
  obtain ⟨b, hb⟩ := exists_gt_of_countable hs
  exact ⟨sSup s, isLUB_csSup hne ⟨b, fun x hx ↦ (hb x hx).le⟩⟩

/-- If `a` is the least upper bound of a nonempty set `s` and the members of `s` lying in a closed
set `F` are cofinal in `s`, then `a ∈ F`. -/
theorem isLUB_mem_of_cofinal {s F : Set Omega1} {a : Omega1} (ha : IsLUB s a) (hne : s.Nonempty)
    (hF : IsClosed F) (hcof : ∀ x ∈ s, ∃ y ∈ s ∩ F, x ≤ y) : a ∈ F := by
  have hlub : IsLUB (s ∩ F) a := by
    refine ⟨fun x hx ↦ ha.1 hx.1, fun b hb ↦ ha.2 fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hcof x hx
    exact hxy.trans (hb hy)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, -⟩ := hcof x hx
  exact hF.closure_subset_iff.2 inter_subset_right (hlub.mem_closure ⟨y, hy⟩)

/-! ## Countable compactness -/

/-- **Countable compactness of `ω₁`** (the form used in Balogh's Lemma 2.3): if an increasing
sequence of open sets covers `Omega1`, one of its members is all of `Omega1`. -/
theorem exists_eq_univ_of_monotone {V : ℕ → Set Omega1} (hV : ∀ n, IsOpen (V n))
    (hmono : Monotone V) (hcov : ⋃ n, V n = univ) : ∃ n, V n = univ := by
  by_contra! h
  have hne (n : ℕ) : ((V n)ᶜ).Nonempty := by
    rw [nonempty_compl]
    exact h n
  let f : ℕ → Omega1 := fun n ↦ sInf (V n)ᶜ
  have hf (n : ℕ) : f n ∈ (V n)ᶜ := csInf_mem (hne n)
  have hfm : Monotone f := fun m n hmn ↦
    csInf_le_csInf (OrderBot.bddBelow _) (hne n) (compl_subset_compl.2 (hmono hmn))
  obtain ⟨a, ha⟩ := exists_isLUB_of_countable (countable_range f) (range_nonempty f)
  have hmem (n : ℕ) : a ∈ (V n)ᶜ := by
    refine isLUB_mem_of_cofinal ha (range_nonempty f) (hV n).isClosed_compl ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨f (max k n), ⟨mem_range_self _, compl_subset_compl.2 (hmono (le_max_right k n))
      (hf _)⟩, hfm (le_max_left k n)⟩
  have ha' : a ∈ ⋃ n, V n := hcov ▸ mem_univ a
  obtain ⟨n, hn⟩ := mem_iUnion.1 ha'
  exact hmem n hn

/-- Of two disjoint closed subsets of `Omega1`, one is bounded above. -/
theorem bddAbove_or_bddAbove_of_disjoint {F G : Set Omega1} (hF : IsClosed F) (hG : IsClosed G)
    (hFG : Disjoint F G) : BddAbove F ∨ BddAbove G := by
  by_contra! h
  obtain ⟨hF', hG'⟩ := h
  choose pF hpF hpF' using not_bddAbove_iff.1 hF'
  choose pG hpG hpG' using not_bddAbove_iff.1 hG'
  let g : ℕ → Omega1 := fun n ↦ Nat.rec (pF (Classical.arbitrary Omega1))
    (fun _ x ↦ pF (pG x)) n
  have hg (n : ℕ) : g (n + 1) = pF (pG (g n)) := rfl
  have hgF (n : ℕ) : g n ∈ F := by
    cases n with
    | zero => exact hpF _
    | succ n => rw [hg]; exact hpF _
  let s : Set Omega1 := range g ∪ range (pG ∘ g)
  have hs : s.Countable := (countable_range g).union (countable_range _)
  have hsne : s.Nonempty := ⟨g 0, Or.inl (mem_range_self 0)⟩
  obtain ⟨a, ha⟩ := exists_isLUB_of_countable hs hsne
  have haF : a ∈ F := by
    refine isLUB_mem_of_cofinal ha hsne hF ?_
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨g n, ⟨Or.inl (mem_range_self n), hgF n⟩, le_rfl⟩
    · refine ⟨g (n + 1), ⟨Or.inl ⟨n + 1, rfl⟩, hgF (n + 1)⟩, ?_⟩
      rw [hg]
      exact (hpF' _).le
  have haG : a ∈ G := by
    refine isLUB_mem_of_cofinal ha hsne hG ?_
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨pG (g n), ⟨Or.inr (mem_range_self n), hpG _⟩, (hpG' _).le⟩
    · refine ⟨pG (g (n + 1)), ⟨Or.inr ⟨n + 1, rfl⟩, hpG _⟩, ?_⟩
      rw [hg]
      exact ((hpF' _).trans (hpG' _)).le
  exact disjoint_left.1 hFG haF haG

/-! ## Clopen intervals -/

/-- A closed initial segment `Iic μ` is clopen. -/
theorem isClopen_Iic (μ : Omega1) : IsClopen (Iic μ) :=
  ⟨isClosed_Iic, Order.Iio_succ μ ▸ isOpen_Iio⟩

/-- An open final segment `Ioi μ` is clopen. -/
theorem isClopen_Ioi (μ : Omega1) : IsClopen (Ioi μ) := by
  rw [← compl_Iic]
  exact (isClopen_Iic μ).compl

/-- A half-open interval `Ioc a b` is clopen. -/
theorem isClopen_Ioc (a b : Omega1) : IsClopen (Ioc a b) := by
  rw [← Ioi_inter_Iic]
  exact (isClopen_Ioi a).inter (isClopen_Iic b)

/-- An open initial segment `Iio μ` is open. -/
theorem isOpen_Iio' (μ : Omega1) : IsOpen (Iio μ) := isOpen_Iio

/-- Every point of an open set `W` has a clopen neighbourhood inside `W`. -/
theorem exists_isClopen_mem_subset {x : Omega1} {W : Set Omega1} (hW : IsOpen W) (hx : x ∈ W) :
    ∃ N, IsClopen N ∧ x ∈ N ∧ N ⊆ W := by
  by_cases hmin : ∃ l, l < x
  · obtain ⟨l, hlx, hl⟩ := exists_Ioc_subset_of_mem_nhds (hW.mem_nhds hx) hmin
    exact ⟨Ioc l x, isClopen_Ioc l x, right_mem_Ioc.2 hlx, hl⟩
  · simp only [not_exists, not_lt] at hmin
    refine ⟨Iic x, isClopen_Iic x, mem_Iic.2 le_rfl, fun y hy ↦ ?_⟩
    rwa [le_antisymm hy (hmin y)]

/-- A bounded closed set `F` inside an open set `W` lies in a clopen set inside `W`. -/
theorem exists_isClopen_between {F W : Set Omega1} (hF : IsClosed F) (hbdd : BddAbove F)
    (hW : IsOpen W) (hFW : F ⊆ W) : ∃ P, IsClopen P ∧ F ⊆ P ∧ P ⊆ W := by
  classical
  obtain ⟨δ, hδ⟩ := hbdd
  have hK : IsCompact F := (isCompact_Icc (a := ⊥) (b := δ)).of_isClosed_subset hF
    fun x hx ↦ ⟨bot_le, hδ hx⟩
  choose N hN using fun x : F ↦ exists_isClopen_mem_subset hW (hFW x.property)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : F ↦ N x) (fun x ↦ (hN x).1.isOpen)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, (hN ⟨x, hx⟩).2.1⟩
  refine ⟨⋃ i ∈ t, N i, isClopen_biUnion_finset fun i _ ↦ (hN i).1, ht, ?_⟩
  exact iUnion₂_subset fun i _ ↦ (hN i).2.2

/-! ## Clopen shrinkings of binary covers -/

/-- **Clopen shrinking of a binary cover**, as used in Balogh's construction. If a clopen set
`Q` is covered by open sets `V₀` and `V₁`, there is a clopen set `P ⊆ Q ∩ V₁` with `Q \ P ⊆ V₀`;
thus `Q \ P` and `P` form a clopen partition of `Q` refining `(V₀, V₁)`. -/
theorem exists_isClopen_shrink {Q V₀ V₁ : Set Omega1} (hQ : IsClopen Q) (h₀ : IsOpen V₀)
    (h₁ : IsOpen V₁) (hcov : Q ⊆ V₀ ∪ V₁) : ∃ P, IsClopen P ∧ P ⊆ Q ∩ V₁ ∧ Q \ P ⊆ V₀ := by
  have hdisj : Disjoint (Q \ V₁) (Q \ V₀) := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    rcases hcov hx.1 with h | h
    exacts [hx'.2 h, hx.2 h]
  rcases bddAbove_or_bddAbove_of_disjoint (hQ.isClosed.sdiff h₁) (hQ.isClosed.sdiff h₀) hdisj
    with hb | hb
  · obtain ⟨P, hP, hFP, hPW⟩ := exists_isClopen_between (hQ.isClosed.sdiff h₁) hb
      (hQ.isOpen.inter h₀) fun x hx ↦ ⟨hx.1, (hcov hx.1).resolve_right hx.2⟩
    refine ⟨Q \ P, hQ.diff hP, fun x hx ↦ ⟨hx.1, ?_⟩, fun x hx ↦ ?_⟩
    · by_contra h
      exact hx.2 (hFP ⟨hx.1, h⟩)
    · by_contra h
      exact hx.2 ⟨hx.1, fun hP' ↦ h (hPW hP').2⟩
  · obtain ⟨P, hP, hFP, hPW⟩ := exists_isClopen_between (hQ.isClosed.sdiff h₀) hb
      (hQ.isOpen.inter h₁) fun x hx ↦ ⟨hx.1, (hcov hx.1).resolve_left hx.2⟩
    refine ⟨P, hP, hPW, fun x hx ↦ ?_⟩
    by_contra h
    exact hx.2 (hFP ⟨hx.1, h⟩)

/-- **Clopen shrinking of a binary cover of `ω₁`**: if open sets `V₀` and `V₁` cover `Omega1`,
there is a clopen set `P ⊆ V₁` whose complement lies in `V₀`. -/
theorem exists_isClopen_shrink_univ {V₀ V₁ : Set Omega1} (h₀ : IsOpen V₀) (h₁ : IsOpen V₁)
    (hcov : V₀ ∪ V₁ = univ) : ∃ P, IsClopen P ∧ P ⊆ V₁ ∧ Pᶜ ⊆ V₀ := by
  obtain ⟨P, hP, hP₁, hP₀⟩ := exists_isClopen_shrink isClopen_univ h₀ h₁ hcov.ge
  exact ⟨P, hP, fun x hx ↦ (hP₁ hx).2, fun x hx ↦ hP₀ ⟨mem_univ x, hx⟩⟩

end TopologyByExample.Morita.Balogh
