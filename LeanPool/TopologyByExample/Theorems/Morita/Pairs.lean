/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.DowkerAlephTwo.Ordinals
public import LeanPool.TopologyByExample.Theorems.Morita.LemmaG

/-!
# Products with Bing's Example H and uncountable families of compact pairs

Let `κ` be a regular uncountable cardinal and `P` a label set of size at least `κ`. Suppose that
`X × BingH P` is normal and that `(C p, C' p)` (`p ∈ P`) are pairs of disjoint closed compact
subsets of `X` such that for any two distinct labels `p` and `q`, either `C p` meets `C' q` or
`C q` meets `C' p`. We show that this is impossible (the pairs lemma).

The proof separates the closed sets `⋃ p, C p × {point p}` and `⋃ p, C' p × {point p}` by
disjoint open sets `U₁` and `U₂`. The tube lemma gives a spike neighbourhood `N p` of `point p`
with `C p × N p ⊆ U₁` and `C' p × N p ⊆ U₂`. A Δ-system argument on the finite coordinate sets of
these spikes and a pigeonhole on the membership pattern of the labels over the root give two
distinct labels whose spikes meet, by the intersection property of Bing's Example H. A point of
`C p ∩ C' q` (or of `C q ∩ C' p`) then produces a point of `U₁ ∩ U₂`.

As a consequence, if `Z` is compact and `T₁` and `Z × BingH Omega1` is normal, where `Omega1` is
the initial ordinal of cardinality `ℵ₁` (re-exported from
`TopologyByExample.OpenProblems.Solutions.DowkerAlephTwo.Ordinals`), then every family of open
subsets of `Z` has a countable subfamily with the same union (that is, `Z` is hereditarily
Lindelöf). Otherwise a transfinite recursion of length `ω₁` produces points `z α` and open sets
`U α ∋ z α` with `z β ∉ U α` for `α < β`, and the pairs `({z α}, Z \ U α)` contradict the pairs
lemma.

## Main results

* `TopologyByExample.Morita.false_of_normalSpace_prod_bingH_pairs`: the pairs lemma.
* `TopologyByExample.Morita.exists_countable_biUnion_eq_iUnion`: the hereditary Lindelöf
  property of a compact `T₁` space `Z` with `Z × BingH Omega1` normal.

## References

The argument is our own reconstruction of Bing-type product arguments in the style of K. Chiba's
1985 thesis (read for its arguments on products with Bing-type spaces); nothing here is claimed to
be new. This file is used in the proof of Morita's conjecture M(b) (catalogue problem
TBE-OP-0042) in `TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Cardinal

namespace TopologyByExample.Morita

/-- The set of points `(x, point p)` with `x ∈ C p`. -/
def labelledUnion {X P : Type} (C : P → Set X) : Set (X × BingH P) :=
  {z | ∃ p, z.2 = BingH.point p ∧ z.1 ∈ C p}

/-- The union `⋃ p, C p × {point p}` is closed when every `C p` is closed. -/
theorem isClosed_labelledUnion {X P : Type} [TopologicalSpace X] {C : P → Set X}
    (hC : ∀ p, IsClosed (C p)) : IsClosed (labelledUnion C) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ⟨z1, z2⟩ hz ↦ ?_)
  by_cases hzp : z2 ∈ range BingH.point
  · obtain ⟨h, rfl⟩ := hzp
    have hzC : z1 ∉ C h := fun hn ↦ hz ⟨h, rfl, hn⟩
    refine mem_of_superset (prod_mem_nhds ((hC h).isOpen_compl.mem_nhds hzC)
      ((BingH.isOpen_spike h ∅ 0).mem_nhds (mem_union_left _ rfl))) ?_
    rintro w ⟨hw1, hw2⟩ ⟨h', hh'2, hh'1⟩
    rw [hh'2, BingH.point_mem_spike_iff] at hw2
    rw [BingH.point_injective hw2] at hh'1
    exact hw1 hh'1
  · refine mem_of_superset (prod_mem_nhds univ_mem
      ((BingH.isOpen_singleton_of_not_principal hzp).mem_nhds rfl)) ?_
    rintro w ⟨-, hw2⟩ ⟨h', hh'2, -⟩
    exact hzp ⟨h', hh'2.symm.trans hw2⟩

/-- **Pairs lemma.** Let `κ` be regular uncountable and `P` of size at least `κ`. If
`X × BingH P` is normal, there is no family of pairs `(C p, C' p)` of disjoint closed compact
subsets of `X` such that for distinct `p` and `q`, `C p` meets `C' q` or `C q` meets `C' p`. -/
theorem false_of_normalSpace_prod_bingH_pairs {X P : Type} [TopologicalSpace X]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hκ₁ : ℵ₀ < κ) (hP : κ ≤ #P)
    (hN : NormalSpace (X × BingH P)) (C C' : P → Set X)
    (hCk : ∀ p, IsCompact (C p)) (hCk' : ∀ p, IsCompact (C' p))
    (hCc : ∀ p, IsClosed (C p)) (hCc' : ∀ p, IsClosed (C' p))
    (hd : ∀ p, Disjoint (C p) (C' p))
    (hedge : ∀ p q, p ≠ q → (C p ∩ C' q).Nonempty ∨ (C q ∩ C' p).Nonempty) : False := by
  classical
  have hdisj : Disjoint (labelledUnion C) (labelledUnion C') := by
    refine disjoint_left.2 ?_
    rintro z ⟨p, hp, hpC⟩ ⟨q, hq, hqC⟩
    rw [hp, BingH.point_injective.eq_iff] at hq
    subst hq
    exact disjoint_left.1 (hd p) hpC hqC
  obtain ⟨U₁, U₂, hU₁, hU₂, hCU, hCU', hUU⟩ :=
    normal_separation (isClosed_labelledUnion hCc) (isClosed_labelledUnion hCc') hdisj
  have key : ∀ p : P, ∃ a : Finset (Set P) × ℕ,
      C p ×ˢ BingH.spike (BingH.point p) a.1 a.2 ⊆ U₁ ∧
        C' p ×ˢ BingH.spike (BingH.point p) a.1 a.2 ⊆ U₂ := by
    intro p
    obtain ⟨u, v, -, hv, hsu, hpv, huv⟩ := generalized_tube_lemma (hCk p) isCompact_singleton
      hU₁ (fun z hz ↦ hCU ⟨p, hz.2, hz.1⟩)
    obtain ⟨u', v', -, hv', hsu', hpv', huv'⟩ := generalized_tube_lemma (hCk' p)
      isCompact_singleton hU₂ (fun z hz ↦ hCU' ⟨p, hz.2, hz.1⟩)
    have hmem : v ∩ v' ∈ 𝓝 (BingH.point p) :=
      inter_mem (hv.mem_nhds (hpv rfl)) (hv'.mem_nhds (hpv' rfl))
    obtain ⟨a, -, ha⟩ := (BingH.nhds_point p).mem_iff.1 hmem
    exact ⟨a, fun z hz ↦ huv ⟨hsu hz.1, (ha hz.2).1⟩, fun z hz ↦ huv' ⟨hsu' hz.1, (ha hz.2).2⟩⟩
  choose a ha₁ ha₂ using key
  obtain ⟨T, -, hTκ, R, -, hTdisj⟩ :=
    exists_deltaSystem hκ hκ₁ (S := univ) (by rwa [mk_univ]) (fun f ↦ (a f).1)
  let φ : P → (↥R → Prop) := fun f q ↦ f ∈ (q : Set P)
  obtain ⟨c, hc⟩ := exists_fiber_card_le hκ hTκ φ
    ((lt_aleph0_of_finite _).trans_le hκ.aleph0_le)
  have hone : 1 < #(↥(T ∩ φ ⁻¹' {c})) :=
    (one_lt_aleph0.trans hκ₁).trans_le hc
  obtain ⟨⟨f, hfT, hfc⟩, ⟨g, hgT, hgc⟩, hne⟩ := (one_lt_iff_nontrivial.1 hone).exists_pair_ne
  have hfg : f ≠ g := fun h ↦ hne (Subtype.ext h)
  have hagree : ∀ q ∈ (a f).1, q ∈ (a g).1 → (f ∈ q ↔ g ∈ q) := by
    intro q hqf hqg
    have hqR : q ∈ R := by
      by_contra hqR
      exact Finset.disjoint_left.1 (hTdisj hfT hgT hfg) (Finset.mem_sdiff.2 ⟨hqf, hqR⟩)
        (Finset.mem_sdiff.2 ⟨hqg, hqR⟩)
    have he : φ f = φ g := hfc.trans hgc.symm
    exact Iff.of_eq (congrFun he ⟨q, hqR⟩)
  obtain ⟨z, hzf, hzg⟩ := BingH.tail_inter_tail_nonempty (a f).2 (a g).2 hagree
  rcases hedge f g hfg with ⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩
  · exact disjoint_left.1 hUU (ha₁ f (show (x, z) ∈ _ from ⟨hx, Or.inr hzf⟩))
      (ha₂ g (show (x, z) ∈ _ from ⟨hx', Or.inr hzg⟩))
  · exact disjoint_left.1 hUU (ha₁ g (show (x, z) ∈ _ from ⟨hx, Or.inr hzg⟩))
      (ha₂ f (show (x, z) ∈ _ from ⟨hx', Or.inr hzf⟩))

export DowkerAlephTwo (Omega1 mk_omega1 countable_Iio_omega1)

/-- **Hereditary Lindelöf property.** If `Z` is compact and `T₁` and `Z × BingH Omega1` is
normal, every family of open subsets of `Z` has a countable subfamily with the same union. -/
theorem exists_countable_biUnion_eq_iUnion {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [T1Space Z] (hN : NormalSpace (Z × BingH Omega1)) {ι : Type} (U : ι → Set Z)
    (hU : ∀ i, IsOpen (U i)) : ∃ s : Set ι, s.Countable ∧ ⋃ i ∈ s, U i = ⋃ i, U i := by
  classical
  by_contra hcon
  push Not at hcon
  have hgap : ∀ s : Set ι, s.Countable → ∃ i, ∃ z ∈ U i, ∀ j ∈ s, z ∉ U j := by
    intro s hs
    have hsub : (⋃ i ∈ s, U i) ⊆ ⋃ i, U i := iUnion₂_subset fun i _ ↦ subset_iUnion U i
    obtain ⟨z, hz, hzs⟩ := exists_of_ssubset (hsub.ssubset_of_ne (hcon s hs))
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact ⟨i, z, hi, fun j hj hzj ↦ hzs (mem_biUnion hj hzj)⟩
  obtain ⟨i₀, z₀, -⟩ := hgap ∅ countable_empty
  let Good (α : Omega1) (rec : ∀ β, β < α → ι × Z) (p : ι × Z) : Prop :=
    p.2 ∈ U p.1 ∧ ∀ β (hβ : β < α), p.2 ∉ U (rec β hβ).1
  let step (α : Omega1) (rec : ∀ β, β < α → ι × Z) : ι × Z :=
    if h : ∃ p, Good α rec p then h.choose else (i₀, z₀)
  let g : Omega1 → ι × Z := wellFounded_lt.fix step
  have hg : ∀ α, Good α (fun β _ ↦ g β) (g α) := by
    intro α
    have hex : ∃ p, Good α (fun β _ ↦ g β) p := by
      obtain ⟨i, z, hz, hzs⟩ := hgap ((fun β ↦ (g β).1) '' Iio α)
        ((countable_Iio_omega1 α).image _)
      exact ⟨(i, z), hz, fun β hβ ↦ hzs _ ⟨β, hβ, rfl⟩⟩
    have he : g α = step α (fun β _ ↦ g β) := wellFounded_lt.fix_eq step α
    rw [he]
    simp only [step, hex, ↓reduceDIte]
    exact hex.choose_spec
  refine false_of_normalSpace_prod_bingH_pairs isRegular_aleph_one aleph0_lt_aleph_one
    mk_omega1.ge hN (fun α ↦ {(g α).2}) (fun α ↦ (U (g α).1)ᶜ)
    (fun _ ↦ isCompact_singleton) (fun α ↦ (hU _).isClosed_compl.isCompact)
    (fun _ ↦ isClosed_singleton) (fun α ↦ (hU _).isClosed_compl)
    (fun α ↦ disjoint_singleton_left.2 fun h ↦ h (hg α).1) fun α β hαβ ↦ ?_
  rcases hαβ.lt_or_gt with h | h
  · exact Or.inr ⟨(g β).2, rfl, (hg β).2 α h⟩
  · exact Or.inl ⟨(g α).2, rfl, (hg α).2 β h⟩

end TopologyByExample.Morita
