/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UrysohnsLemma

/-!
# A normal space whose product with its Stone–Čech compactification is normal is paracompact

We prove that a normal `T₁` space `X` such that `X × βX` is normal is paracompact. This is one
direction of Tamano's classical theorem (a Tychonoff space `X` is paracompact if and only if
`X × βX` is normal). The argument is written up here from our own reconstruction of the standard
proof; nothing in it is claimed to be new.

Let `ι : X → βX` be the canonical embedding, let `(U i)` be an open cover of `X`, and choose open
sets `V i` of `βX` with `ι ⁻¹' V i = U i`. The compact set `K = βX ∖ ⋃ i, V i` misses the image of
`ι`, so the graph of `ι` (closed, since `βX` is Hausdorff) is disjoint from the closed set `X × K`.
Urysohn's lemma in `X × βX` gives `f : X × βX → [0, 1]` vanishing on the graph and equal to `1` on
`X × K`. The curried map `φ : X → C(βX, ℝ)` is continuous for the sup metric, and its range is a
metric space, hence paracompact. Pulling back a locally finite refinement of the cover of the range
by balls of radius `1 / 3` about the points `φ x` gives a locally finite open cover `(O s)` of `X`
such that `f (x s, ι x') < 1 / 3` whenever `x' ∈ O s`. The compact set
`{y | f (x s, y) ≤ 1 / 3}` misses `K`, so it is covered by finitely many `V i`, and therefore each
`O s` is covered by finitely many `U i`. Intersecting each `O s` with those finitely many `U i`
gives the required locally finite open refinement.

As a consequence, a normal `T₁` space whose product with every normal `T₁` space `Y` is normal,
provided `Y × M` is normal for every metrizable `M`, is paracompact: apply the hypothesis to the
compact Hausdorff space `Y = βX`, whose product with any metrizable (hence paracompact) space is
paracompact and Hausdorff, hence normal. This hypothesis is the one in Morita's conjecture M(b)
(catalogue problem TBE-OP-0042), and this file is used in the proof of that conjecture in
`TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`.

## Main results

* `TopologyByExample.Morita.paracompactSpace_of_locallyFinite_finiteCover`: a space in which every
  open cover has a locally finite open cover each of whose members lies in a finite union of
  members of the original cover is paracompact.
* `TopologyByExample.Morita.paracompactSpace_of_normalSpace_prod_stoneCech`: the Tamano-type
  theorem.
* `TopologyByExample.Morita.paracompactSpace_of_moritaB_hyp`: the hypothesis of Morita's
  conjecture M(b) implies paracompactness.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample.Morita

universe u

/-- If every open cover of `X` has a locally finite open cover each of whose members is contained
in a finite union of members of the original cover, then `X` is paracompact. -/
theorem paracompactSpace_of_locallyFinite_finiteCover {X : Type u} [TopologicalSpace X]
    (H : ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
      ∃ (β : Type u) (O : β → Set X), (∀ b, IsOpen (O b)) ∧ ⋃ b, O b = univ ∧
        LocallyFinite O ∧ ∀ b, ∃ F : Finset ι, O b ⊆ ⋃ i ∈ F, U i) :
    ParacompactSpace X where
  locallyFinite_refinement ι U hU hcov := by
    obtain ⟨β, O, hO, hOcov, hlf, hF⟩ := H ι U hU hcov
    choose F hF using hF
    refine ⟨Σ b, {i // i ∈ F b}, fun p => O p.fst ∩ U p.snd.val,
      fun p => (hO p.fst).inter (hU p.snd.val),
      ?_, ?_, fun p => ⟨p.snd.val, inter_subset_right⟩⟩
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hOcov ▸ mem_univ x : x ∈ ⋃ b, O b)
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hF b hb)
      exact mem_iUnion.2 ⟨⟨b, i, hi⟩, hb, hxi⟩
    · intro x
      obtain ⟨n, hn, hfin⟩ := hlf x
      refine ⟨n, hn, ?_⟩
      have hsub : {p : Σ b, {i // i ∈ F b} | (O p.fst ∩ U p.snd.val ∩ n).Nonempty} ⊆
          Sigma.fst ⁻¹' {b | (O b ∩ n).Nonempty} := fun p ⟨y, ⟨hy, _⟩, hyn⟩ => ⟨y, hy, hyn⟩
      refine Set.Finite.subset (hfin.preimage' fun b _ => ?_) hsub
      refine (finite_range (Sigma.mk (β := fun b => {i // i ∈ F b}) b)).subset ?_
      rintro ⟨b', i⟩ (rfl : b' = b)
      exact ⟨i, rfl⟩

/-- **Tamano-type theorem.** A normal `T₁` space whose product with its Stone–Čech
compactification is normal is paracompact. -/
theorem paracompactSpace_of_normalSpace_prod_stoneCech {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [T1Space X] (h : NormalSpace (X × StoneCech X)) : ParacompactSpace X := by
  refine paracompactSpace_of_locallyFinite_finiteCover fun ι U hU hcov => ?_
  let e : X → StoneCech X := stoneCechUnit
  have he : Topology.IsInducing e := isInducing_stoneCechUnit
  have hec : Continuous e := continuous_stoneCechUnit
  choose V hV hVU using fun i => he.isOpen_iff.1 (hU i)
  let K : Set (StoneCech X) := (⋃ i, V i)ᶜ
  have hK : IsClosed K := (isOpen_iUnion hV).isClosed_compl
  have hΔ : IsClosed {p : X × StoneCech X | e p.1 = p.2} :=
    isClosed_eq (hec.comp continuous_fst) continuous_snd
  have hXK : IsClosed (Prod.snd ⁻¹' K : Set (X × StoneCech X)) := hK.preimage continuous_snd
  have hdisj : Disjoint {p : X × StoneCech X | e p.1 = p.2} (Prod.snd ⁻¹' K) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ (hxy : e x = y) (hy : y ∈ K)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x : x ∈ ⋃ i, U i)
    rw [← hVU i] at hi
    exact hy (mem_iUnion.2 ⟨i, hxy ▸ hi⟩)
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hΔ hXK hdisj
  -- the curried map into the metric space `C(βX, ℝ)` and its range
  let φ : C(X, C(StoneCech X, ℝ)) := f.curry
  let ψ : X → range φ := rangeFactorization φ
  have hψ : Continuous ψ := φ.continuous.subtype_mk _
  obtain ⟨β, G, hGo, hGcov, hGlf, hGsub⟩ :=
    ParacompactSpace.locallyFinite_refinement (X := range φ) X
      (fun x => {z | dist (z : C(StoneCech X, ℝ)) (φ x) < 1 / 3})
      (fun x => isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
      (eq_univ_of_forall fun z => by
        obtain ⟨x, hx⟩ := z.property
        exact mem_iUnion.2 ⟨x, by simp [← hx]⟩)
  choose c hc using hGsub
  refine ⟨β, fun b => ψ ⁻¹' G b, fun b => (hGo b).preimage hψ, ?_,
    hGlf.preimage_continuous hψ, fun b => ?_⟩
  · simp only [← preimage_iUnion, hGcov, preimage_univ]
  -- the compact set where `f (c b, ·) ≤ 1 / 3` lies in a finite union of the `V i`
  let C : Set (StoneCech X) := {y | f (c b, y) ≤ 1 / 3}
  have hCc : IsCompact C :=
    (isClosed_le (f.continuous.comp (Continuous.prodMk_right (c b))) continuous_const).isCompact
  have hCV : C ⊆ ⋃ i, V i := by
    intro y hy
    by_contra hyK
    have h1 : f (c b, y) = 1 := hf1 (show (c b, y).2 ∈ K from hyK)
    have : f (c b, y) ≤ 1 / 3 := hy
    linarith
  obtain ⟨F, hF⟩ := hCc.elim_finite_subcover V hV hCV
  refine ⟨F, fun x hx => ?_⟩
  have h' := hc b hx
  have hdist : dist (φ x) (φ (c b)) < 1 / 3 := by exact h'
  have hle : dist (f (x, e x)) (f (c b, e x)) < 1 / 3 :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := φ x) (g := φ (c b)) (e x)) hdist
  have h0 : f (x, e x) = 0 := hf0 (show e (x, e x).1 = (x, e x).2 from rfl)
  rw [h0, Real.dist_eq, zero_sub, abs_neg] at hle
  have hxC : e x ∈ C := (le_abs_self _).trans hle.le
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hF hxC)
  exact mem_iUnion₂.2 ⟨i, hi, by rw [← hVU i]; exact hxi⟩

/-- The product of a compact Hausdorff space with a metrizable space is normal. -/
theorem normalSpace_prod_of_metrizable (K M : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M] :
    NormalSpace (K × M) := by
  let := TopologicalSpace.metrizableSpaceMetric M
  infer_instance

/-- The hypothesis of Morita's conjecture M(b) implies paracompactness: if `X` is a normal `T₁`
space whose product with every normal `T₁` space `Y` is normal, as long as `Y × M` is normal for
every metrizable `M`, then `X` is paracompact. -/
theorem paracompactSpace_of_moritaB_hyp {X : Type} [TopologicalSpace X] [NormalSpace X]
    [T1Space X]
    (hX : ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      (∀ (M : Type) [TopologicalSpace M], TopologicalSpace.MetrizableSpace M →
        NormalSpace (Y × M)) →
      NormalSpace (X × Y)) : ParacompactSpace X :=
  paracompactSpace_of_normalSpace_prod_stoneCech
    (hX (StoneCech X) inferInstance inferInstance fun M _ _ =>
      normalSpace_prod_of_metrizable (StoneCech X) M)

end TopologyByExample.Morita
