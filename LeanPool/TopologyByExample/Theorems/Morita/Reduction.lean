/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Topology.MetricSpace.Completion
public import LeanPool.TopologyByExample.OpenProblems.SetTheoreticFlagship
public import LeanPool.TopologyByExample.Spaces.MichaelLineTimesIrrationals
public import LeanPool.TopologyByExample.Theorems.DowkerInterval

/-!
# Morita's conjecture M(b) implies M(c), modulo two classical constructions

K. Morita stated three conjectures on normality of products. This file shows that M(b) implies
M(c), assuming two classical results taken as hypotheses; both are proved in other files, and
`TopologyByExample.OpenProblems.Solutions.Morita.BImpliesC` combines everything into an
implication with no hypotheses.

* `TopologyByExample.Morita.MichaelTypeHyp`: for a subset `A` of a metric space that is not a
  countable union of closed subsets of the ambient space contained in `A`, there is a normal
  `T₁` countably paracompact space `Y` with `A × Y` not normal (a generalised Michael line);
* `TopologyByExample.Morita.HurewiczHyp`: a complete metric space that is not a countable union
  of closed locally compact subspaces contains a closed copy of the irrationals `ℕ → ℕ`
  (a theorem of Hurewicz type).

The argument is as follows. If every product `X × Y` with `Y` normal `T₁` countably paracompact
is normal, then so is every product with `Y` normal `T₁` and normal in product with every
metrizable space, since such `Y` is countably paracompact (its product with the unit interval is
normal). Hence M(b) makes `X` metrizable. Embed `X` densely in its completion `M₀`. If the image
`A` of `X` were not a countable union of `M₀`-closed subsets of `A`, the first hypothesis would
give a `Y` with `X × Y` not normal. So `A` is such a union of complete pieces `Fₙ`. If one piece
were not `σ`-locally compact, the second hypothesis would put a closed copy of the irrationals in
`X`, and then the product of `X` with the Michael line (which is paracompact Hausdorff) would
contain the non-normal closed subspace (irrationals) × (Michael line). So every piece is
`σ`-locally compact, and so is `X`.

## Main results

* `TopologyByExample.Morita.countablyParacompactSpace_of_forall_metrizable_normal`
* `TopologyByExample.Morita.metrizableSpace_of_moritaConjectureB`
* `TopologyByExample.Morita.sigmaLocallyCompact_of_forall_normal_prod`
* `TopologyByExample.Morita.moritaConjectureC_of_moritaConjectureB_of_hyps`

## Status and references

This file does not prove M(b) (catalogue problem TBE-OP-0042) or M(c) (TBE-OP-0066); both are
proved in `TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`.

* K. Morita, "Some problems on normality of products of spaces", Fourth Prague Topological
  Symposium, 1976, Part B (1977), 296–297 (the conjectures; not read).
* M. E. Rudin, "Some conjectures", in Open Problems in Topology (1990), Ch. 10, p. 189 (read;
  reports that Morita proved that M(b) implies M(c)). Morita's own proof was not read; the
  argument here is our own reconstruction and may differ from his. Not claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample.Morita

/-- The generalised Michael line, as a hypothesis: for a subset `A` of a metric space that is not
covered by countably many closed subsets of the ambient space contained in `A`, some normal `T₁`
countably paracompact space has non-normal product with `A`. -/
def MichaelTypeHyp : Prop :=
  ∀ (M : Type) [MetricSpace M] (A : Set M),
    (¬ ∃ F : ℕ → Set M, (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ A) ∧ A ⊆ ⋃ n, F n) →
    ∃ (Y : Type) (_ : TopologicalSpace Y), NormalSpace Y ∧ T1Space Y ∧
      CountablyParacompactSpace Y ∧ ¬ NormalSpace (A × Y)

/-- The Hurewicz-type theorem, as a hypothesis: a complete metric space that is not a countable
union of closed locally compact subspaces contains a closed copy of the irrationals. -/
def HurewiczHyp : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X],
    (¬ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ LocallyCompactSpace (F n)) ∧ ⋃ n, F n = univ) →
    ∃ e : (ℕ → ℕ) → X, IsClosedEmbedding e

/-- A space whose product with every metrizable space is normal is countably paracompact. -/
theorem countablyParacompactSpace_of_forall_metrizable_normal {Y : Type*} [TopologicalSpace Y]
    (h : ∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M)) :
    CountablyParacompactSpace Y :=
  have := h unitInterval inferInstance
  countablyParacompactSpace_of_normalSpace_prod_unitInterval

/-- The hypothesis of M(c) implies the hypothesis of M(b). -/
theorem forall_normal_prod_of_forall_countablyParacompact {X : Type} [TopologicalSpace X]
    (hC : ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      CountablyParacompactSpace Y → NormalSpace (X × Y)) :
    ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      (∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M)) →
      NormalSpace (X × Y) := fun Y _ hN hT hM ↦
  hC Y hN hT (countablyParacompactSpace_of_forall_metrizable_normal hM)

/-- Under M(b), a normal `T₁` space whose product with every normal `T₁` countably paracompact
space is normal is metrizable. -/
theorem metrizableSpace_of_moritaConjectureB
    (hB : OpenProblems.SetTheoreticFlagship.MoritaConjectureB)
    (X : Type) [TopologicalSpace X] (hN : NormalSpace X) (hT : T1Space X)
    (hC : ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      CountablyParacompactSpace Y → NormalSpace (X × Y)) :
    MetrizableSpace X :=
  hB X hN hT (forall_normal_prod_of_forall_countablyParacompact hC)

/-- A space satisfying the hypothesis of M(b) has normal product with every metrizable space,
since metrizable spaces themselves belong to the test class of M(b). -/
theorem normalSpace_prod_metrizable_of_hypB {X : Type} [TopologicalSpace X]
    (hB : ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      (∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M)) →
      NormalSpace (X × Y))
    (M : Type) [TopologicalSpace M] [MetrizableSpace M] : NormalSpace (X × M) := by
  let := metrizableSpaceMetric M
  refine hB M inferInstance inferInstance fun M' _ _ ↦ ?_
  let := metrizableSpaceMetric M'
  infer_instance

/-- A closed embedding of the irrationals into `X` is incompatible with normality of every
product of `X` with a normal `T₁` countably paracompact space. -/
theorem not_isClosedEmbedding_irrationals {X : Type} [TopologicalSpace X]
    (hC : ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      CountablyParacompactSpace Y → NormalSpace (X × Y))
    {g : (ℕ → ℕ) → X} (hg : IsClosedEmbedding g) : False := by
  have := hC MichaelLine inferInstance inferInstance inferInstance
  have : NormalSpace ((ℕ → ℕ) × MichaelLine) :=
    (hg.prodMap IsClosedEmbedding.id).normalSpace
  exact MichaelLineTimesIrrationals.not_normalSpace
    (Homeomorph.prodComm (ℕ → ℕ) MichaelLine).normalSpace

/-- Granting the generalised Michael line and the Hurewicz-type theorem, a metrizable space whose
product with every normal `T₁` countably paracompact space is normal is `σ`-locally compact. -/
theorem sigmaLocallyCompact_of_forall_normal_prod (hM : MichaelTypeHyp) (hH : HurewiczHyp)
    {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    (hC : ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      CountablyParacompactSpace Y → NormalSpace (X × Y)) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ LocallyCompactSpace (F n)) ∧ ⋃ n, F n = univ := by
  let := metrizableSpaceMetric X
  set M₀ := UniformSpace.Completion X
  have hemb : IsEmbedding ((↑) : X → M₀) := UniformSpace.Completion.isUniformEmbedding_coe X
    |>.isEmbedding
  set A : Set M₀ := range ((↑) : X → M₀)
  by_cases hA : ∃ F : ℕ → Set M₀, (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ A) ∧ A ⊆ ⋃ n, F n
  swap
  · obtain ⟨Y, _, hYN, hYT, hYC, hY⟩ := hM M₀ A hA
    have := hC Y hYN hYT hYC
    exact (hY ((hemb.toHomeomorph.prodCongr (Homeomorph.refl Y)).normalSpace)).elim
  obtain ⟨F, hFc, hFA, hAF⟩ := hA
  by_cases hσ : ∀ n, ∃ G : ℕ → Set (F n),
      (∀ m, IsClosed (G m) ∧ LocallyCompactSpace (G m)) ∧ ⋃ m, G m = univ
  swap
  · push Not at hσ
    obtain ⟨n, hn⟩ := hσ
    have : CompleteSpace (F n) := (hFc n).completeSpace_coe
    obtain ⟨e, he⟩ := hH (F n) (by push Not; exact hn)
    have hx : ∀ f, ∃ x : X, (x : M₀) = e f := fun f ↦ hFA n (e f).property
    choose g hg using hx
    have hcomp : ((↑) : X → M₀) ∘ g = Subtype.val ∘ e := funext hg
    have he' : IsClosedEmbedding (Subtype.val ∘ e) :=
      (hFc n).isClosedEmbedding_subtypeVal.comp he
    refine (not_isClosedEmbedding_irrationals hC (g := g) ⟨⟨?_, ?_⟩, ?_⟩).elim
    · exact (hemb.isInducing.of_comp_iff).1 (hcomp ▸ he'.isInducing)
    · exact fun a b hab ↦ he'.injective (by simp only [Function.comp_apply, ← hg, hab])
    · have : range g = (↑) ⁻¹' range (Subtype.val ∘ e) := by
        ext x
        constructor
        · rintro ⟨f, rfl⟩
          exact ⟨f, (congrFun hcomp f).symm⟩
        · rintro ⟨f, hf⟩
          exact ⟨f, hemb.injective ((congrFun hcomp f).trans hf)⟩
      rw [this]
      exact he'.isClosed_range.preimage hemb.continuous
  choose G hG hGu using hσ
  set P : ℕ → ℕ → Set X := fun n m ↦ (↑) ⁻¹' (Subtype.val '' G n m)
  have hPc : ∀ n m, IsClosed (P n m) := fun n m ↦
    ((hFc n).isClosedEmbedding_subtypeVal.isClosedMap _ (hG n m).1).preimage hemb.continuous
  have hPl : ∀ n m, LocallyCompactSpace (P n m) := by
    intro n m
    have := (hG n m).2
    have hmem : ∀ x : P n m, ∃ y ∈ G n m, (y : M₀) = x.val := fun x ↦ x.property
    choose φ hφG hφ using hmem
    let ψ : P n m → G n m := fun x ↦ ⟨φ x, hφG x⟩
    have hcomp : (Subtype.val ∘ Subtype.val) ∘ ψ = (↑) ∘ Subtype.val := funext hφ
    have hind : IsInducing ((Subtype.val ∘ Subtype.val : G n m → M₀)) :=
      IsInducing.subtypeVal.comp IsInducing.subtypeVal
    have hψ : IsInducing ψ :=
      hind.of_comp_iff.1 (hcomp ▸ hemb.isInducing.comp IsInducing.subtypeVal)
    have hinj : Function.Injective ψ := fun a b hab ↦ Subtype.ext <| hemb.injective <| by
      rw [← hφ, ← hφ]; exact congrArg (fun z : G n m ↦ (z : F n).val) hab
    have hsurj : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hFA n y.property
      refine ⟨⟨x, y, hy, hx.symm⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact (hφ _).trans hx
    exact IsClosedEmbedding.locallyCompactSpace
      ⟨⟨hψ, hinj⟩, by rw [hsurj.range_eq]; exact isClosed_univ⟩
  refine ⟨fun k ↦ P k.unpair.1 k.unpair.2, fun k ↦ ⟨hPc _ _, hPl _ _⟩, ?_⟩
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hAF ⟨x, rfl⟩)
  obtain ⟨m, hm⟩ := mem_iUnion.1 ((hGu n).symm ▸ mem_univ (⟨x, hn⟩ : F n))
  exact mem_iUnion.2 ⟨Nat.pair n m, by simpa using ⟨⟨x, hn⟩, hm, rfl⟩⟩

/-- Granting the generalised Michael line and the Hurewicz-type theorem, Morita's conjecture M(b)
implies his conjecture M(c). -/
theorem moritaConjectureC_of_moritaConjectureB_of_hyps (hM : MichaelTypeHyp) (hH : HurewiczHyp)
    (hB : OpenProblems.SetTheoreticFlagship.MoritaConjectureB) :
    OpenProblems.SetTheoreticFlagship.MoritaConjectureC := by
  intro X _ hN hT hC
  have := metrizableSpace_of_moritaConjectureB hB X hN hT hC
  exact ⟨inferInstance, sigmaLocallyCompact_of_forall_normal_prod hM hH hC⟩

end TopologyByExample.Morita
