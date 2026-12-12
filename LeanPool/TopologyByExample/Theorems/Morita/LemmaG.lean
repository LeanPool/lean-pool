/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular
public import LeanPool.TopologyByExample.Theorems.Morita.BingH

/-!
# A criterion for non-normality of products with Bing's Example H

Let `X` be a `T₁` space, `x₀ ∈ X`, `κ` a regular uncountable cardinal, `P` a set of size at least
`κ`, and `W h` (`h ∈ P`) open neighbourhoods of `x₀`. Suppose condition (G) holds: for every
`P' ⊆ P` of size at least `κ` and every choice of neighbourhoods `G f` of `x₀` (`f ∈ P'`), there
are a point `x` and a label `h ∈ P'` with `x ∉ W h` such that `x ∈ G f` for infinitely many
`f ∈ P'`. Then `X × BingH P` is not normal.

The proof separates the closed sets `C = ⋃ h, (X \ W h) × {point h}` and
`D = {x₀} × {point h | h ∈ P}`. Given an open set `O ⊇ D`, choose boxes
`G f ×ˢ spike (point f) (r f) (n f) ⊆ O`. A Δ-system argument and a pigeonhole on the finitely
many membership patterns over the root give `P'` of size at least `κ` on which the finite sets
`r f` form a Δ-system with root `R` and all labels lie in the same members of `R`. Condition (G)
then yields a point `(x, point h)` of `C` in the closure of `O`, by the intersection property of
Bing's Example H.

We also prove the Δ-system lemma for families of finite sets indexed by a set of size at least a
regular uncountable cardinal `κ`. Its proof is adapted from the library's uncountable version in
`TopologyByExample.Spaces.CompactHausdorffConvergenceFSpace` (written by Gemini (Google's AI
model) under the direction of David R. MacIver), replacing countability by the bound `κ`.

## Main results

* `TopologyByExample.Morita.exists_deltaSystem`: the Δ-system lemma at a regular uncountable
  cardinal.
* `TopologyByExample.Morita.not_normalSpace_prod_bingH`: the criterion (Lemma G).

## References

The argument follows the method of K. Chiba (her 1985 thesis, read for its arguments on products
with Bing-type spaces), adapted to the present setting; the formulation of condition (G) is our
reconstruction, not claimed to be new. This file is infrastructure for the proof of Morita's
conjecture M(b) (catalogue problem TBE-OP-0042) in
`TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Cardinal

namespace TopologyByExample.Morita

/-- Pigeonhole at a regular cardinal: a map into a type of size less than `κ` has a fibre meeting
a set of size at least `κ` in at least `κ` points. -/
theorem exists_fiber_card_le {α β : Type} {κ : Cardinal.{0}} (hκ : κ.IsRegular) {S : Set α}
    (hS : κ ≤ #S) (φ : α → β) (hβ : #β < κ) : ∃ b, κ ≤ #(↥(S ∩ φ ⁻¹' {b})) := by
  obtain ⟨b, hb⟩ := infinite_pigeonhole_card (fun x : S ↦ φ x) κ hS hκ.aleph0_le
    (by rwa [hκ.cof_ord])
  refine ⟨b, hb.trans (mk_le_of_injective
    (f := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩) ?_)⟩
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))

/-- The Δ-system lemma for families of `k`-element sets indexed by a set of size at least a
regular cardinal `κ`. -/
theorem exists_deltaSystem_of_card_eq {α ι : Type} [DecidableEq ι] {κ : Cardinal.{0}}
    (hκ : κ.IsRegular) :
    ∀ (k : ℕ) (S : Set α) (F : α → Finset ι), κ ≤ #S → (∀ a ∈ S, (F a).card = k) →
      ∃ T ⊆ S, κ ≤ #T ∧ ∃ R : Finset ι, (∀ a ∈ T, R ⊆ F a) ∧
        T.Pairwise fun a b ↦ Disjoint (F a \ R) (F b \ R) := by
  intro k
  induction k with
  | zero =>
    intro S F hS hcard
    refine ⟨S, Subset.rfl, hS, ∅, fun _ _ ↦ Finset.empty_subset _, fun a ha b hb _ ↦ ?_⟩
    change Disjoint (F a \ ∅) (F b \ ∅)
    rw [Finset.card_eq_zero.1 (hcard a ha), Finset.empty_sdiff]
    exact Finset.disjoint_empty_left _
  | succ k ih =>
    intro S F hS hcard
    by_cases hex : ∃ i : ι, κ ≤ #({a ∈ S | i ∈ F a} : Set α)
    · obtain ⟨i, hi⟩ := hex
      let S' : Set α := {a ∈ S | i ∈ F a}
      let F' : α → Finset ι := fun a ↦ (F a).erase i
      have hcard' : ∀ a ∈ S', (F' a).card = k := by
        intro a ha
        change ((F a).erase i).card = k
        rw [Finset.card_erase_of_mem ha.2, hcard a ha.1]
        rfl
      obtain ⟨T, hTS', hTκ, R', hR'sub, hdisj⟩ := ih S' F' hi hcard'
      refine ⟨T, hTS'.trans (fun _ h ↦ h.1), hTκ, insert i R', fun a ha ↦ ?_, ?_⟩
      · refine Finset.insert_subset (hTS' ha).2 ?_
        exact (hR'sub a ha).trans (Finset.erase_subset i (F a))
      · intro a ha b hb hab
        have hsub : ∀ c, F c \ insert i R' ⊆ F' c \ R' := by
          intro c x hx
          rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
          exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hx.2.1, hx.1⟩, hx.2.2⟩
        exact (hdisj ha hb hab).mono (hsub a) (hsub b)
    · push Not at hex
      let Good : Set (Set α) :=
        {T : Set α | T ⊆ S ∧ T.Pairwise fun a b ↦ Disjoint (F a) (F b)}
      have hchain : ∀ c ⊆ Good, IsChain (· ⊆ ·) c →
          ∃ ub ∈ Good, ∀ T ∈ c, T ⊆ ub := by
        intro c hc hch
        refine ⟨⋃₀ c, ⟨sUnion_subset fun T hT ↦ (hc hT).1, ?_⟩,
          fun T hT ↦ subset_sUnion_of_mem hT⟩
        intro a ha b hb hab
        obtain ⟨T₁, hT₁c, haT₁⟩ := mem_sUnion.1 ha
        obtain ⟨T₂, hT₂c, hbT₂⟩ := mem_sUnion.1 hb
        rcases hch.total hT₁c hT₂c with h12 | h21
        · exact (hc hT₂c).2 (h12 haT₁) hbT₂ hab
        · exact (hc hT₁c).2 haT₁ (h21 hbT₂) hab
      obtain ⟨T, hTmax⟩ := zorn_subset Good hchain
      refine ⟨T, hTmax.prop.1, ?_, ∅, fun _ _ ↦ Finset.empty_subset _, ?_⟩
      · by_contra hlt
        push Not at hlt
        let U : Set α := ⋃ a ∈ T, ⋃ i ∈ (F a : Set ι), {b ∈ S | i ∈ F b}
        have hUκ : #U < κ := by
          refine (card_biUnion_lt_iff_forall_of_isRegular hκ hlt).2 fun a _ ↦ ?_
          refine (card_biUnion_lt_iff_forall_of_isRegular hκ ?_).2 fun i _ ↦ hex i
          exact (lt_aleph0_of_finite _).trans_le hκ.aleph0_le
        have hnsub : ¬(S ⊆ U) := fun hsub ↦
          (hUκ.trans_le hS).not_ge (mk_le_mk_of_subset hsub)
        rw [not_subset] at hnsub
        obtain ⟨c, hcS, hcU⟩ := hnsub
        have hcdisj : ∀ a ∈ T, Disjoint (F c) (F a) := by
          intro a haT
          rw [Finset.disjoint_left]
          intro i hic hia
          exact hcU (mem_iUnion₂.2 ⟨a, haT, mem_iUnion₂.2 ⟨i, hia, hcS, hic⟩⟩)
        have hins : insert c T ∈ Good := by
          refine ⟨insert_subset hcS hTmax.prop.1, ?_⟩
          intro a ha b hb hab
          rcases mem_insert_iff.1 ha with rfl | haT <;>
            rcases mem_insert_iff.1 hb with rfl | hbT
          · exact False.elim (hab rfl)
          · exact hcdisj b hbT
          · exact (hcdisj a haT).symm
          · exact hTmax.prop.2 haT hbT hab
        have hcT : c ∈ T := (hTmax.eq_of_subset hins (subset_insert c T)) ▸ mem_insert c T
        have hne : (F c).Nonempty :=
          Finset.card_pos.1 (by rw [hcard c hcS]; exact Nat.succ_pos k)
        obtain ⟨i, hi⟩ := hne
        exact hcU (mem_iUnion₂.2 ⟨c, hcT, mem_iUnion₂.2 ⟨i, hi, hcS, hi⟩⟩)
      · intro a ha b hb hab
        simpa only [Finset.sdiff_empty] using hTmax.prop.2 ha hb hab

/-- **Δ-system lemma** at a regular uncountable cardinal `κ`: a family of finite sets indexed by
a set of size at least `κ` has a subfamily, indexed by a set of size at least `κ`, whose members
pairwise meet exactly in a common finite root. -/
theorem exists_deltaSystem {α ι : Type} [DecidableEq ι] {κ : Cardinal.{0}}
    (hκ : κ.IsRegular) (hκ₁ : ℵ₀ < κ) {S : Set α} (hS : κ ≤ #S) (F : α → Finset ι) :
    ∃ T ⊆ S, κ ≤ #T ∧ ∃ R : Finset ι, (∀ a ∈ T, R ⊆ F a) ∧
      T.Pairwise fun a b ↦ Disjoint (F a \ R) (F b \ R) := by
  obtain ⟨k, hk⟩ := exists_fiber_card_le hκ hS (fun a ↦ (F a).card) (by rwa [mk_nat])
  obtain ⟨T, hT, hTκ, R, hR⟩ :=
    exists_deltaSystem_of_card_eq hκ k _ F hk fun a ha ↦ ha.2
  exact ⟨T, hT.trans inter_subset_left, hTκ, R, hR⟩

/-- **Lemma G.** Let `X` be `T₁`, `x₀ ∈ X`, `κ` regular uncountable and `W h` (`h ∈ P`) open
neighbourhoods of `x₀`, with `P` of size at least `κ`. If for every `P' ⊆ P` of size at least `κ`
and every choice of neighbourhoods `G f` of `x₀` (`f ∈ P'`) some point `x` lies outside some
`W h` (`h ∈ P'`) and inside infinitely many of the `G f` (`f ∈ P'`), then `X × BingH P` is not
normal. -/
theorem not_normalSpace_prod_bingH {X P : Type} [TopologicalSpace X] [T1Space X]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hκ₁ : ℵ₀ < κ) (hP : κ ≤ #P)
    (x₀ : X) (W : P → Set X) (hWo : ∀ h, IsOpen (W h)) (hWx : ∀ h, x₀ ∈ W h)
    (hG : ∀ P' : Set P, κ ≤ #P' → ∀ G : P → Set X, (∀ f ∈ P', G f ∈ 𝓝 x₀) →
      ∃ x, ∃ h ∈ P', x ∉ W h ∧ {f ∈ P' | x ∈ G f}.Infinite) :
    ¬ NormalSpace (X × BingH P) := by
  classical
  intro hN
  let C : Set (X × BingH P) := {z | ∃ h, z.1 ∉ W h ∧ z.2 = BingH.point h}
  let D : Set (X × BingH P) := {x₀} ×ˢ range BingH.point
  have hD : IsClosed D := isClosed_singleton.prod BingH.isClosed_principals
  have hC : IsClosed C := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ⟨z1, z2⟩ hz ↦ ?_)
    by_cases hzp : z2 ∈ range BingH.point
    · obtain ⟨h, rfl⟩ := hzp
      have hzW : z1 ∈ W h := by
        by_contra hn
        exact hz ⟨h, hn, rfl⟩
      refine mem_of_superset (prod_mem_nhds ((hWo h).mem_nhds hzW)
        ((BingH.isOpen_spike h ∅ 0).mem_nhds (mem_union_left _ rfl))) ?_
      rintro w ⟨hw1, hw2⟩ ⟨h', hh'1, hh'2⟩
      rw [hh'2, BingH.point_mem_spike_iff] at hw2
      rw [BingH.point_injective hw2] at hh'1
      exact hh'1 hw1
    · refine mem_of_superset (prod_mem_nhds univ_mem
        ((BingH.isOpen_singleton_of_not_principal hzp).mem_nhds rfl)) ?_
      rintro w ⟨-, hw2⟩ ⟨h', -, hh'2⟩
      exact hzp ⟨h', hh'2.symm.trans hw2⟩
  have hCD : Disjoint C D := by
    refine disjoint_left.2 ?_
    rintro z ⟨h, hzW, -⟩ ⟨hz1, -⟩
    exact hzW (hz1 ▸ hWx h)
  obtain ⟨U, O, hU, hO, hCU, hDO, hUO⟩ := normal_separation hC hD hCD
  have key : ∀ f : P, ∃ G ∈ 𝓝 x₀, ∃ a : Finset (Set P) × ℕ,
      G ×ˢ BingH.spike (BingH.point f) a.1 a.2 ⊆ O := by
    intro f
    have hmem : O ∈ 𝓝 (x₀, BingH.point f) :=
      hO.mem_nhds (hDO ⟨rfl, mem_range_self f⟩)
    obtain ⟨⟨G, a⟩, ⟨hG0, -⟩, hsub⟩ :=
      ((𝓝 x₀).basis_sets.prod_nhds (BingH.nhds_point f)).mem_iff.1 hmem
    exact ⟨G, hG0, a, hsub⟩
  choose G hGx a hsub using key
  obtain ⟨T, -, hTκ, R, -, hTdisj⟩ :=
    exists_deltaSystem hκ hκ₁ (S := univ) (by rwa [mk_univ]) (fun f ↦ (a f).1)
  let φ : P → (↥R → Prop) := fun f q ↦ f ∈ (q : Set P)
  obtain ⟨c, hc⟩ := exists_fiber_card_le hκ hTκ φ
    ((lt_aleph0_of_finite _).trans_le hκ.aleph0_le)
  obtain ⟨x, h, ⟨hhT, hhc⟩, hxW, hI⟩ :=
    hG (T ∩ φ ⁻¹' {c}) hc G fun f _ ↦ hGx f
  have hxC : (x, BingH.point h) ∈ C := ⟨h, hxW, rfl⟩
  have hcl : (x, BingH.point h) ∈ closure O := by
    refine (mem_closure_iff_nhds_basis
      ((𝓝 x).basis_sets.prod_nhds (BingH.nhds_point h))).2 ?_
    rintro ⟨A, b⟩ ⟨hA, -⟩
    let B : Set P := {f ∈ T ∩ φ ⁻¹' {c} | ∃ q ∈ b.1, q ∈ (a f).1 ∧ q ∉ R}
    have hsing : ∀ q, ({f ∈ T | q ∈ (a f).1 \ R} : Set P).Subsingleton := by
      rintro q f ⟨hf, hqf⟩ f' ⟨hf', hqf'⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hTdisj hf hf' hne) hqf hqf'
    have hB : B.Finite := by
      refine (b.1.finite_toSet.biUnion fun q _ ↦ (hsing q).finite).subset ?_
      rintro f ⟨⟨hfT, -⟩, q, hq, hqf, hqR⟩
      exact mem_iUnion₂.2 ⟨q, hq, hfT, Finset.mem_sdiff.2 ⟨hqf, hqR⟩⟩
    obtain ⟨f, ⟨⟨hfT, hfc⟩, hxf⟩, hfB⟩ := (hI.sdiff hB).nonempty
    have hagree : ∀ q ∈ b.1, q ∈ (a f).1 → (h ∈ q ↔ f ∈ q) := by
      intro q hq hqf
      have hqR : q ∈ R := by
        by_contra hqR
        exact hfB ⟨⟨hfT, hfc⟩, q, hq, hqf, hqR⟩
      have he : φ h = φ f := hhc.trans hfc.symm
      exact Iff.of_eq (congrFun he ⟨q, hqR⟩)
    obtain ⟨z, hz1, hz2⟩ := BingH.tail_inter_tail_nonempty b.2 (a f).2 hagree
    exact ⟨(x, z), hsub f ⟨hxf, Or.inr hz2⟩, mem_of_mem_nhds hA, Or.inr hz1⟩
  obtain ⟨w, hwU, hwO⟩ := mem_closure_iff.1 hcl U hU (hCU hxC)
  exact disjoint_left.1 hUO hwU hwO

end TopologyByExample.Morita
