/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Defs
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.SeparatedNhds

/-!
# The product of a normal Morita P-space with a metrizable space is normal

We prove `TopologyByExample.Morita.moritaPTheorem`: if `Z` is a normal Morita P-space and `M` is
metrizable, then `Z × M` is normal. This is one direction of K. Morita's characterization of the
normal P-spaces (K. Morita, Products of normal spaces with metric spaces, Math. Ann. 154 (1964)
365–382; the statement is also cited by Chiba, Przymusiński and Rudin (1986), p. 30). We have
not read Morita's paper; the argument below is our own direct proof, not claimed to be new. It is
used for Balogh's spaces in Morita's conjecture M(b) (catalogue problem TBE-OP-0042).

## Outline

Fix a metric on `M`. For each `k`, paracompactness of `M` gives a locally finite open cover
`V k x` (`x ∈ M`) with `V k x` inside the ball of radius `1 / (k + 1)` about `x`. For a list `s`
put `cyl V s = ⋂ (i < length s), V i (s i)`; for each `n` the family of these sets over the lists
of length `n` is locally finite, and the sets shrink as the list is extended.

Let `A`, `B` be disjoint closed subsets of `Z × M`. For a closed `C` and a list `s`, the open set
`gset V C s` is the complement of the closure of the projection to `Z` of the part of `C` over the
closure of `cyl V s`; so `gset V C s × closure (cyl V s)` misses `C`, and `gset V C s` increases
along prefixes. The P-property applied to `gset V A s ∪ gset V B s` gives closed sets `F s`; by
normality `F s ⊆ OA s ∪ OB s` with `OA s`, `OB s` open, `closure (OA s) ⊆ gset V A s` and
`closure (OB s) ⊆ gset V B s`. The open sets `P n = ⋃ (length s = n), OB s × cyl V s` have
closures missing `B` (local finiteness), and they cover `A`: for `(z, m) ∈ A` choose `ψ` with
`m ∈ V k (ψ k)` for all `k`; the sets `gset` along `ψ` cover `Z` because the sets `cyl V` along
`ψ` shrink to `m`; so `z ∈ F s` for an initial segment `s` of `ψ`, and `z ∉ OA s` since
`(z, m) ∈ A`. Symmetrically for `B`, and Mathlib's `hasSeparatingCovers_iff_separatedNhds`
finishes the proof.

## Main results

* `TopologyByExample.Morita.normalSpace_prod_of_isMoritaPSpace`: the theorem for a metric space.
* `TopologyByExample.Morita.moritaPTheorem`: the statement `MoritaPTheorem`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample.Morita

variable {M Z : Type} [TopologicalSpace Z]

/-- The basic open set of `M` attached to a finite sequence `s`: the points lying in
`V i (s i)` for every index `i` of `s`. -/
def cyl (V : ℕ → M → Set M) (s : List M) : Set M :=
  {m | ∀ (i : ℕ) (h : i < s.length), m ∈ V i s[i]}

/-- Extending a finite sequence shrinks its basic set. -/
theorem cyl_anti (V : ℕ → M → Set M) {s t : List M} (h : s <+: t) : cyl V t ⊆ cyl V s := by
  intro m hm i hi
  rw [h.getElem hi]
  exact hm i _

/-- Membership in the basic set of an initial segment of an infinite sequence. -/
theorem mem_cyl_ofFn (V : ℕ → M → Set M) {n : ℕ} {ψ : ℕ → M} {m : M} :
    m ∈ cyl V (List.ofFn fun i : Fin n => ψ i) ↔ ∀ i < n, m ∈ V i (ψ i) := by
  simp [cyl]

/-- The basic sets are open when the `V i x` are. -/
theorem isOpen_cyl [TopologicalSpace M] {V : ℕ → M → Set M} (hV : ∀ i x, IsOpen (V i x))
    (s : List M) : IsOpen (cyl V s) := by
  have : cyl V s = ⋂ i : Fin s.length, V i s[i] := by
    ext m
    simp [cyl, Fin.forall_iff]
  rw [this]
  exact isOpen_iInter_of_finite fun i => hV _ _

/-- For each length `n`, the basic sets of the sequences of length `n` form a locally finite
family when every `V i` is locally finite. -/
theorem locallyFinite_cyl [TopologicalSpace M] {V : ℕ → M → Set M}
    (hV : ∀ i, LocallyFinite (V i)) (n : ℕ) :
    LocallyFinite fun s : {s : List M // s.length = n} => cyl V s.val := by
  intro m
  choose t ht hfin using fun i => hV i m
  refine ⟨⋂ i : Fin n, t i, iInter_mem.2 fun i => ht i, ?_⟩
  let g : {s : List M // s.length = n} → (Fin n → M) := fun s i => s.val[i.val]'(by
    rw [s.property]; exact i.isLt)
  have hg : Function.Injective g := by
    rintro ⟨s, hs⟩ ⟨u, hu⟩ h
    exact Subtype.ext (List.ext_getElem (hs.trans hu.symm) fun i h1 _ =>
      congrFun h ⟨i, hs ▸ h1⟩)
  refine ((Set.Finite.pi (t := fun i : Fin n => {x | (V i x ∩ t i).Nonempty})
    fun i => hfin i).preimage hg.injOn).subset ?_
  rintro s ⟨y, hy1, hy2⟩
  simp only [mem_preimage, Set.mem_pi]
  intro i _
  exact ⟨y, hy1 i.val (by rw [s.property]; exact i.isLt), mem_iInter.1 hy2 i⟩

/-- The largest open set `G` of `Z` such that `G × closure (cyl V s)` misses `C`: the complement
of the closure of the projection of `C ∩ (Z × closure (cyl V s))`. -/
def gset [TopologicalSpace M] (V : ℕ → M → Set M) (C : Set (Z × M)) (s : List M) : Set Z :=
  (closure (Prod.fst '' (C ∩ Prod.snd ⁻¹' closure (cyl V s))))ᶜ

/-- The sets `gset V C s` are open. -/
theorem isOpen_gset [TopologicalSpace M] (V : ℕ → M → Set M) (C : Set (Z × M)) (s : List M) :
    IsOpen (gset V C s) :=
  isClosed_closure.isOpen_compl

/-- The sets `gset V C s` increase along prefixes. -/
theorem gset_mono [TopologicalSpace M] (V : ℕ → M → Set M) (C : Set (Z × M)) {s t : List M}
    (h : s <+: t) : gset V C s ⊆ gset V C t :=
  compl_subset_compl.2 (closure_mono (image_mono (inter_subset_inter_right _
    (preimage_mono (closure_mono (cyl_anti V h))))))

/-- `gset V C s × closure (cyl V s)` misses `C`. -/
theorem not_mem_of_mem_gset [TopologicalSpace M] {V : ℕ → M → Set M} {C : Set (Z × M)}
    {s : List M} {z : Z} {m : M} (hz : z ∈ gset V C s) (hm : m ∈ closure (cyl V s)) :
    (z, m) ∉ C := fun hC => hz (subset_closure ⟨(z, m), ⟨hC, hm⟩, rfl⟩)

/-- If `(z, m) ∉ C` with `C` closed, and `m ∈ V k (ψ k)` for all `k`, where `V k x` lies in the
ball of radius `1 / (k + 1)` about `x`, then `z ∈ gset V C s` for some initial segment `s` of
`ψ`. -/
theorem exists_mem_gset [MetricSpace M] {V : ℕ → M → Set M}
    (hVb : ∀ k x, V k x ⊆ Metric.ball x (1 / ((k : ℝ) + 1))) {C : Set (Z × M)}
    (hC : IsClosed C) {z : Z} {m : M} (h : (z, m) ∉ C) {ψ : ℕ → M}
    (hψ : ∀ k, m ∈ V k (ψ k)) : ∃ n, z ∈ gset V C (List.ofFn fun i : Fin n => ψ i) := by
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (hC.isOpen_compl.mem_nhds h)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨n + 1, ?_⟩
  have hsub : closure (cyl V (List.ofFn fun i : Fin (n + 1) => ψ i)) ⊆ Metric.ball m ε := by
    have h1 : cyl V (List.ofFn fun i : Fin (n + 1) => ψ i) ⊆
        Metric.ball (ψ n) (1 / ((n : ℝ) + 1)) := fun y hy =>
      hVb n _ ((mem_cyl_ofFn V).1 hy n (Nat.lt_succ_self n))
    refine (closure_mono h1).trans ((Metric.closure_ball_subset_closedBall).trans ?_)
    intro y hy
    have hm : dist m (ψ n) < 1 / ((n : ℝ) + 1) := hVb n _ (hψ n)
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    calc dist y m ≤ dist y (ψ n) + dist m (ψ n) := dist_triangle_right _ _ _
      _ < ε := by linarith
  intro hz
  obtain ⟨w, hwU, ⟨⟨z', y⟩, ⟨hzy, hy⟩, rfl⟩⟩ := mem_closure_iff_nhds.1 hz U hU
  exact hUW ⟨hwU, hball (hsub hy)⟩ hzy

/-- If `closure (O s) ⊆ gset V C s` for all `s`, then for each `n` the closure of the union of the
sets `O s × cyl V s` over the sequences `s` of length `n` misses `C`. -/
theorem disjoint_closure_iUnion [TopologicalSpace M] {V : ℕ → M → Set M}
    (hV : ∀ i, LocallyFinite (V i)) {C : Set (Z × M)} {O : List M → Set Z}
    (hO : ∀ s, closure (O s) ⊆ gset V C s) (n : ℕ) :
    Disjoint (closure (⋃ s : {s : List M // s.length = n}, O s.val ×ˢ cyl V s.val)) C := by
  rw [((locallyFinite_cyl hV n).prod_left fun s => O s.val).closure_iUnion]
  refine disjoint_iUnion_left.2 fun s => ?_
  rw [closure_prod_eq]
  exact Set.disjoint_left.2 fun p hp hC => not_mem_of_mem_gset (hO s.val hp.1) hp.2 hC

/-- The product of a normal Morita P-space with a metric space is normal. -/
theorem normalSpace_prod_of_isMoritaPSpace [NormalSpace Z] (hP : IsMoritaPSpace Z)
    [MetricSpace M] : NormalSpace (Z × M) := by
  have hV0 : ∀ k : ℕ, ∃ v : M → Set M, (∀ x, IsOpen (v x)) ∧ ⋃ x, v x = univ ∧
      LocallyFinite v ∧ ∀ x, v x ⊆ Metric.ball x (1 / ((k : ℝ) + 1)) := fun k =>
    precise_refinement _ (fun x => Metric.isOpen_ball)
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, Metric.mem_ball_self (by positivity)⟩)
  choose V hVo hVc hVlf hVb using hV0
  refine ⟨fun A B hA hB hAB => ?_⟩
  obtain ⟨F, hF, hFcov⟩ := hP M (fun s => gset V A s ∪ gset V B s)
    (fun s => (isOpen_gset V A s).union (isOpen_gset V B s))
    (fun s t h => union_subset_union (gset_mono V A h) (gset_mono V B h))
  have hsplit : ∀ s, ∃ OA OB : Set Z, IsOpen OA ∧ IsOpen OB ∧ closure OA ⊆ gset V A s ∧
      closure OB ⊆ gset V B s ∧ F s ⊆ OA ∪ OB := by
    intro s
    obtain ⟨O1, hO1, h1, h1'⟩ := normal_exists_closure_subset ((hF s).1.sdiff (isOpen_gset V A s))
      (isOpen_gset V B s) fun z hz => ((hF s).2 hz.1).resolve_left hz.2
    obtain ⟨O2, hO2, h2, h2'⟩ := normal_exists_closure_subset ((hF s).1.sdiff hO1)
      (isOpen_gset V A s) fun z hz => by
        by_contra hzA
        exact hz.2 (h1 ⟨hz.1, hzA⟩)
    refine ⟨O2, O1, hO2, hO1, h2', h1', fun z hz => ?_⟩
    by_cases h : z ∈ O1
    · exact Or.inr h
    · exact Or.inl (h2 ⟨hz, h⟩)
  choose OA OB hOAo hOBo hOAc hOBc hFO using hsplit
  have hcov : ∀ (m : M) (z : Z), ∃ s, m ∈ cyl V s ∧ z ∈ F s := by
    intro m z
    have : ∀ k, ∃ x, m ∈ V k x := fun k => mem_iUnion.1 ((hVc k).symm ▸ mem_univ m)
    choose ψ hψ using this
    have hU : (⋃ n, (gset V A (List.ofFn fun i : Fin n => ψ i) ∪
        gset V B (List.ofFn fun i : Fin n => ψ i))) = univ := by
      refine eq_univ_of_forall fun z' => ?_
      by_cases h : (z', m) ∈ A
      · obtain ⟨n, hn⟩ := exists_mem_gset hVb hB (Set.disjoint_left.1 hAB h) hψ
        exact mem_iUnion.2 ⟨n, Or.inr hn⟩
      · obtain ⟨n, hn⟩ := exists_mem_gset hVb hA h hψ
        exact mem_iUnion.2 ⟨n, Or.inl hn⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((hFcov ψ hU).symm ▸ mem_univ z)
    exact ⟨_, (mem_cyl_ofFn V).2 fun i _ => hψ i, hn⟩
  have hopen : ∀ (O : List M → Set Z), (∀ s, IsOpen (O s)) → ∀ n,
      IsOpen (⋃ s : {s : List M // s.length = n}, O s.val ×ˢ cyl V s.val) := fun O hO n =>
    isOpen_iUnion fun s => (hO s.val).prod (isOpen_cyl hVo s.val)
  refine hasSeparatingCovers_iff_separatedNhds.1 ⟨⟨fun n =>
      ⋃ s : {s : List M // s.length = n}, OB s.val ×ˢ cyl V s.val, ?_, fun n =>
      ⟨hopen OB hOBo n, disjoint_closure_iUnion hVlf hOBc n⟩⟩, ⟨fun n =>
      ⋃ s : {s : List M // s.length = n}, OA s.val ×ˢ cyl V s.val, ?_, fun n =>
      ⟨hopen OA hOAo n, disjoint_closure_iUnion hVlf hOAc n⟩⟩⟩
  · rintro ⟨z, m⟩ hzm
    obtain ⟨s, hms, hzF⟩ := hcov m z
    rcases hFO s hzF with h | h
    · exact absurd hzm (not_mem_of_mem_gset (hOAc s (subset_closure h)) (subset_closure hms))
    · exact mem_iUnion.2 ⟨s.length, mem_iUnion.2 ⟨⟨s, rfl⟩, ⟨h, hms⟩⟩⟩
  · rintro ⟨z, m⟩ hzm
    obtain ⟨s, hms, hzF⟩ := hcov m z
    rcases hFO s hzF with h | h
    · exact mem_iUnion.2 ⟨s.length, mem_iUnion.2 ⟨⟨s, rfl⟩, ⟨h, hms⟩⟩⟩
    · exact absurd hzm (not_mem_of_mem_gset (hOBc s (subset_closure h)) (subset_closure hms))

/-- Morita's theorem, in the direction used here: the product of a normal Morita P-space with a
metrizable space is normal. -/
theorem moritaPTheorem : MoritaPTheorem := by
  intro Z _ _ hP M _ _
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  exact normalSpace_prod_of_isMoritaPSpace hP

end TopologyByExample.Morita
