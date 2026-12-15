/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
public import LeanPool.TopologyByExample.Operators.CountablePower
public import LeanPool.TopologyByExample.Operators.Product
public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Operators.Wedge
public import LeanPool.TopologyByExample.Operators.WedgeAt
public import LeanPool.TopologyByExample.Operators.WedgeBlowUpCovering
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffTransfers
public import LeanPool.TopologyByExample.Theorems.CompactParacompactTransfers
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.Katetov
public import LeanPool.TopologyByExample.Theorems.StoneCechClosedCopies
public import LeanPool.TopologyByExample.Theorems.StoneCechRemainderInterface
public import LeanPool.TopologyByExample.Theorems.UniformCone
public import LeanPool.TopologyByExample.Theorems.UniformConeCovering
public import LeanPool.TopologyByExample.Theorems.UniformConeLocalProperties
public import LeanPool.TopologyByExample.Theorems.UniformConeMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformConePaths
public import LeanPool.TopologyByExample.Theorems.UniformConeProduct
public import LeanPool.TopologyByExample.Theorems.UniformConeTransfers

/-!
# Additional Compact Hausdorff operator transfer theorems

This file establishes cross-universe transfer theorems for the five core topological operators
used in the Compact Hausdorff spaces study:

* **Disjoint sums (`X ⊕ Y`)**: finiteness, Fréchet–Urysohn, and linear orderability for compact
  summands.
* **Binary products (`X × Y`)**: Malyhin's theorem on countable tightness of products with a
  compact Hausdorff factor; factor reflection for countable tightness, F-spaces, hereditary
  paracompactness, hereditary separability, radiality, and linear orderability (for compact
  factors); and failure of radiality when one factor fails countable tightness and the other has
  a nontrivial convergent sequence.
* **Uniform-height cones (`UniformCone X`)**: cardinality `≤ 𝔠`, weight `≤ 𝔠`, separability, ccc,
  first countability, Fréchet–Urysohn reflection, sequentiality, countable tightness (for compact
  Hausdorff bases), radiality reflection and obstruction, sequential compactness, nontrivial
  convergent sequences, copies of `βℕ`, dyadicity, Eberlein and Corson compactness, Katětov
  obstruction to complete normality, failure of scatteredness, zero-dimensionality, F-space, and
  linear orderability (for infinite bases).
* **Closed-point wedges (`ClosedPointWedge X Y`)**: cardinality `≤ 𝔠`, weight `≤ 𝔠`, ccc,
  Fréchet–Urysohn, countable tightness, radiality, nontrivial convergent sequences, copies of
  `βℕ`, hereditary paracompactness, hereditary separability, dyadicity, Eberlein and Corson
  compactness, and F-space reflection.
* **Countable powers (`ℕ → X`)**: cardinality `≤ 𝔠`, weight `≤ 𝔠`, dyadicity, Eberlein and Corson
  compactness, copies of `βℕ`, non-scatteredness, and nontrivial convergent sequences.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal TopologicalSpace Function

namespace TopologyByExample.CompactHausdorff

universe u v

/-! ### Shared cross-universe helpers -/

section Helpers

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]

/-- Left slice embedding `a ↦ (a, b₀)` into `A × B` across universes. -/
private theorem isEmbedding_prodMkLeft_cross (b₀ : B) :
    IsEmbedding (fun a : A ↦ (a, b₀)) :=
  ⟨.of_comp (continuous_id.prodMk continuous_const) continuous_fst .id,
    fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Right slice embedding `b ↦ (a₀, b)` into `A × B` across universes. -/
private theorem isEmbedding_prodMkRight_cross (a₀ : A) :
    IsEmbedding (fun b : B ↦ (a₀, b)) :=
  ⟨.of_comp (continuous_const.prodMk continuous_id) continuous_snd .id,
    fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Pullback of a topological basis along an inducing map across universes. -/
private theorem isTopologicalBasis_preimage_inducing_cross {f : A → B} (hf : IsInducing f)
    {C : Set (Set B)} (hC : IsTopologicalBasis C) :
    IsTopologicalBasis ((fun U ↦ f ⁻¹' U) '' C) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, hUC, rfl⟩
    exact (hC.isOpen hUC).preimage hf.continuous
  · intro a W haW hWo
    rw [hf.isOpen_iff] at hWo
    obtain ⟨V, hVo, rfl⟩ := hWo
    obtain ⟨U, hUC, haU, hUV⟩ := hC.isOpen_iff.1 hVo (f a) haW
    exact ⟨f ⁻¹' U, ⟨U, hUC, rfl⟩, haU, preimage_mono hUV⟩

/-- Weight at most `𝔠` passes backwards along any inducing map across universes. -/
private theorem weightAtMostContinuum_of_isInducing {f : A → B} (hf : IsInducing f)
    [hB : WeightAtMostContinuum B] : WeightAtMostContinuum A := by
  obtain ⟨C, hC, hCcard⟩ := hB.out
  refine ⟨⟨(fun U ↦ f ⁻¹' U) '' C, isTopologicalBasis_preimage_inducing_cross hf hC, ?_⟩⟩
  have h1 : Cardinal.lift.{v, u} #((fun U ↦ f ⁻¹' U) '' C) ≤ Cardinal.lift.{u, v} #C := by
    have hsurj : Surjective (fun U : C ↦
        (⟨f ⁻¹' U.val, ⟨U.val, U.property, rfl⟩⟩ : (fun U ↦ f ⁻¹' U) '' C)) := by
      rintro ⟨_, U, hU, rfl⟩
      exact ⟨⟨U, hU⟩, rfl⟩
    exact Cardinal.lift_mk_le'.2 ⟨⟨Function.surjInv hsurj, Function.injective_surjInv hsurj⟩⟩
  have h2 : Cardinal.lift.{u, v} #C ≤ (𝔠 : Cardinal.{max u v}) := by
    simpa only [Cardinal.lift_continuum] using Cardinal.lift_le.{u, v}.2 hCcard
  have h3 := h1.trans h2
  rw [← Cardinal.lift_continuum.{v, u}] at h3
  exact Cardinal.lift_le.{v, u}.1 h3

/-- Countable tightness passes backwards along any topological embedding across universes. -/
private theorem countablyTightSpace_of_isEmbedding {f : A → B} (hf : IsEmbedding f)
    [hB : CountablyTightSpace B] : CountablyTightSpace A := ⟨fun S a ha ↦ by
  have ha' : f a ∈ closure (f '' S) := by
    rw [hf.isInducing.closure_eq_preimage_closure_image] at ha
    exact ha
  obtain ⟨C, hCsub, hCc, haC⟩ := hB.out (f '' S) (f a) ha'
  refine ⟨f ⁻¹' C, fun x hx ↦ ?_, hCc.preimage hf.injective, ?_⟩
  · obtain ⟨y, hyS, hyx⟩ := hCsub hx
    exact hf.injective hyx ▸ hyS
  · rw [hf.isInducing.closure_eq_preimage_closure_image]
    have hEq : f '' (f ⁻¹' C) = C := by
      ext b
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hb
        obtain ⟨x, _, rfl⟩ := hCsub hb
        exact ⟨x, hb, rfl⟩
    change f a ∈ closure (f '' (f ⁻¹' C))
    rwa [hEq]⟩

/-- Radiality passes backwards along any topological embedding across universes. -/
private theorem radialSpace_of_isEmbedding {f : A → B} (hf : IsEmbedding f)
    [hB : RadialSpace B] : RadialSpace A := ⟨fun S a ha ↦ by
  have ha' : f a ∈ closure (f '' S) := by
    rw [hf.isInducing.closure_eq_preimage_closure_image] at ha
    exact ha
  obtain ⟨T, hTne, hTlo, hTwf, hTsub, hTtend⟩ := hB.out (f '' S) (f a) ha'
  let _ : LinearOrder T := hTlo
  have : WellFoundedLT T := hTwf
  have : Nonempty T := hTne
  have hmem : ∀ t : T, ∃ x ∈ S, f x = t.val := fun t ↦ hTsub t.property
  choose g hgS hgeq using hmem
  refine exists_wellOrdered_subset_of_net (I := T) (f := g) hgS ?_
  rw [hf.isInducing.tendsto_nhds_iff]
  simpa only [Function.comp_def, hgeq] using hTtend⟩

/-- Hereditary paracompactness passes backwards along any topological embedding. -/
private theorem hereditarilyParacompactSpace_of_isEmbedding {f : A → B} (hf : IsEmbedding f)
    [hB : HereditarilyParacompactSpace B] : HereditarilyParacompactSpace A := ⟨fun S ↦ by
  have hemb : IsEmbedding (fun x : S ↦ f x.val) := hf.comp IsEmbedding.subtypeVal
  have hEq : range (fun x : S ↦ f x.val) = f '' S := by
    ext b
    simp only [mem_range, mem_image, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  have hhomeo : S ≃ₜ (f '' S : Set B) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hEq)
  have : ParacompactSpace (f '' S : Set B) := hB.out (f '' S)
  exact (Homeomorph.paracompactSpace_iff hhomeo).2 inferInstance⟩

/-- Hereditary separability passes backwards along any topological embedding. -/
private theorem hereditarilySeparableSpace_of_isEmbedding {f : A → B} (hf : IsEmbedding f)
    [hB : HereditarilySeparableSpace B] : HereditarilySeparableSpace A := ⟨fun S ↦ by
  have hemb : IsEmbedding (fun x : S ↦ f x.val) := hf.comp IsEmbedding.subtypeVal
  have hEq : range (fun x : S ↦ f x.val) = f '' S := by
    ext b
    simp only [mem_range, mem_image, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  have hhomeo : S ≃ₜ (f '' S : Set B) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hEq)
  have : SeparableSpace (f '' S : Set B) := hB.out (f '' S)
  exact (Homeomorph.separableSpace_iff hhomeo).2 inferInstance⟩

/-- Being an F-space passes to any topological retract across universes. -/
private theorem fSpace_of_retract [hB : FSpace B] {i : A → B} {r : B → A}
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ a, r (i a) = a) : FSpace A := ⟨fun f g hd ↦ by
  let f' : C(B, ℝ) := f.comp ⟨r, hr⟩
  let g' : C(B, ℝ) := g.comp ⟨r, hr⟩
  have hd' : Disjoint {b : B | f' b ≠ 0} {b : B | g' b ≠ 0} := by
    rw [disjoint_left]
    intro b hfb hgb
    exact (disjoint_left.1 hd) hfb hgb
  have hcl := hB.out f' g' hd'
  rw [disjoint_left]
  intro a haf hag
  have hfsub : i '' {x : A | f x ≠ 0} ⊆ {b : B | f' b ≠ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    change f (r (i x)) ≠ 0
    rwa [hri x]
  have hgsub : i '' {x : A | g x ≠ 0} ⊆ {b : B | g' b ≠ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    change g (r (i x)) ≠ 0
    rwa [hri x]
  have h1 : i a ∈ closure {b : B | f' b ≠ 0} :=
    closure_mono hfsub (image_closure_subset_closure_image hi ⟨a, haf, rfl⟩)
  have h2 : i a ∈ closure {b : B | g' b ≠ 0} :=
    closure_mono hgsub (image_closure_subset_closure_image hi ⟨a, hag, rfl⟩)
  exact (disjoint_left.1 hcl) h1 h2⟩

/-- Wrapper equipping a linear order with its order topology cleanly without instance clashes. -/
private structure OrderWrap (α : Type u) where
  val : α

private def orderWrapEquiv (α : Type u) : α ≃ OrderWrap α where
  toFun := OrderWrap.mk
  invFun := OrderWrap.val
  left_inv _ := rfl
  right_inv _ := rfl

private instance instLinearOrderOrderWrap {α : Type u} [LinearOrder α] :
    LinearOrder (OrderWrap α) :=
  LinearOrder.lift' OrderWrap.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg OrderWrap.mk h

private instance instTopologicalSpaceOrderWrap {α : Type u} [LinearOrder α] :
    TopologicalSpace (OrderWrap α) :=
  Preorder.topology (OrderWrap α)

private instance instOrderTopologyOrderWrap {α : Type u} [LinearOrder α] :
    OrderTopology (OrderWrap α) :=
  ⟨rfl⟩

/-- Every compact subspace of a linearly orderable space is linearly orderable (carrying the
inherited order topology, since the order topology is Hausdorff and coarser than the compact
subspace topology). -/
private theorem linearlyOrderable_of_isCompact_embedding [CompactSpace A] {f : A → B}
    (hf : IsEmbedding f) (hB : ∃ o : LinearOrder B, @OrderTopology B _ o.toPreorder) :
    ∃ o : LinearOrder A, @OrderTopology A _ o.toPreorder := by
  classical
  rcases hB with ⟨oB, hOrdB⟩
  let _ : LinearOrder B := oB
  have : OrderTopology B := hOrdB
  let _ : LinearOrder A := LinearOrder.lift' f hf.injective
  have hcont : Continuous (orderWrapEquiv A) := by
    rw [OrderTopology.topology_eq_generate_intervals (α := OrderWrap A),
      continuous_generateFrom_iff]
    rintro _ ⟨⟨a⟩, rfl | rfl⟩
    · have hEq : orderWrapEquiv A ⁻¹' Ioi (OrderWrap.mk a) = f ⁻¹' Ioi (f a) := by
        ext x; rfl
      rw [hEq]
      exact isOpen_Ioi.preimage hf.continuous
    · have hEq : orderWrapEquiv A ⁻¹' Iio (OrderWrap.mk a) = f ⁻¹' Iio (f a) := by
        ext x; rfl
      rw [hEq]
      exact isOpen_Iio.preimage hf.continuous
  let hhomeo : A ≃ₜ OrderWrap A := Continuous.homeoOfEquivCompactToT2 (f := orderWrapEquiv A) hcont
  exact (Homeomorph.linearlyOrderable_iff hhomeo).2 ⟨inferInstance, inferInstance⟩

/-- Bounded continuous injection `r ↦ r / (1 + |r|)` from `ℝ` into `(-1, 1)`. -/
private def squashReal (r : ℝ) : ℝ := r / (1 + |r|)

private theorem continuous_squashReal : Continuous squashReal :=
  continuous_id.div (continuous_const.add continuous_abs) fun r ↦ by positivity

private theorem squashReal_zero : squashReal 0 = 0 := by simp [squashReal]

private theorem abs_squashReal_le_one (r : ℝ) : |squashReal r| ≤ 1 := by
  rw [squashReal, abs_div, abs_of_pos (show 0 < 1 + |r| by positivity)]
  rw [div_le_one (by positivity)]
  linarith

private theorem abs_squashReal_le_abs (r : ℝ) : |squashReal r| ≤ |r| := by
  rw [squashReal, abs_div, abs_of_pos (show 0 < 1 + |r| by positivity)]
  exact div_le_self (abs_nonneg r) (by linarith [abs_nonneg r])

private theorem squashReal_injective : Injective squashReal := by
  intro r s h
  have hrpos : 0 < 1 + |r| := by positivity
  have hspos : 0 < 1 + |s| := by positivity
  have hmul : r * (1 + |s|) = s * (1 + |r|) := by
    have h' := h
    rw [squashReal, squashReal, div_eq_div_iff hrpos.ne' hspos.ne'] at h'
    exact h'
  by_cases hr : 0 ≤ r <;> by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hr, abs_of_nonneg hs] at hmul; linarith
  · have hlt : s < 0 := lt_of_not_ge hs
    have h1 : 0 ≤ squashReal r := div_nonneg hr hrpos.le
    have h2 : squashReal s < 0 := div_neg_of_neg_of_pos hlt hspos
    linarith [h]
  · have hlt : r < 0 := lt_of_not_ge hr
    have h1 : squashReal r < 0 := div_neg_of_neg_of_pos hlt hrpos
    have h2 : 0 ≤ squashReal s := div_nonneg hs hspos.le
    linarith [h]
  · have hrl : r < 0 := lt_of_not_ge hr
    have hsl : s < 0 := lt_of_not_ge hs
    rw [abs_of_neg hrl, abs_of_neg hsl] at hmul; linarith

/-- Eberlein compactness passes to closed subspaces across universes. -/
private theorem eberleinCompactSpace_of_isClosedEmbedding {f : A → B} (hf : IsClosedEmbedding f)
    [hB : EberleinCompactSpace B] : EberleinCompactSpace A := by
  have : CompactSpace B := hB.out.1
  have : T2Space B := hB.out.2.1
  have hB' : EberleinCompactSpace (range f) := by
    obtain ⟨_, _, Γ, e, he, hc0⟩ := hB.out
    have hK : CompactSpace (range f) := isCompact_iff_compactSpace.1 hf.isClosed_range.isCompact
    exact ⟨⟨hK, inferInstance, Γ, e ∘ Subtype.val, he.comp IsEmbedding.subtypeVal,
      fun y ε hε ↦ hc0 y.val ε hε⟩⟩
  exact (Homeomorph.eberleinCompactSpace_iff hf.isEmbedding.toHomeomorph).2 hB'

/-- Corson compactness passes to closed subspaces across universes. -/
private theorem corsonCompactSpace_of_isClosedEmbedding {f : A → B} (hf : IsClosedEmbedding f)
    [hB : CorsonCompactSpace B] : CorsonCompactSpace A := by
  have : CompactSpace B := hB.out.1
  have : T2Space B := hB.out.2.1
  have hB' : CorsonCompactSpace (range f) := by
    obtain ⟨_, _, Γ, e, he, hsupp⟩ := hB.out
    have hK : CompactSpace (range f) := isCompact_iff_compactSpace.1 hf.isClosed_range.isCompact
    exact ⟨⟨hK, inferInstance, Γ, e ∘ Subtype.val, he.comp IsEmbedding.subtypeVal,
      fun y ↦ hsupp y.val⟩⟩
  exact (Homeomorph.corsonCompactSpace_iff hf.isEmbedding.toHomeomorph).2 hB'

/-- `Ultrafilter ℕ` is uncountable. -/
private theorem not_countable_ultrafilter_nat : ¬Countable (Ultrafilter ℕ) := by
  intro hc
  have hle : #(Ultrafilter ℕ) ≤ (𝔠 : Cardinal.{0}) :=
    Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  have hbeta : ContainsBetaNat (Ultrafilter ℕ) := ⟨⟨id, IsEmbedding.id⟩⟩
  exact containsBetaNat_not_cardinalityAtMostContinuum hle

/-- In `Ultrafilter ℕ`, `pure : ℕ → Ultrafilter ℕ` tends to `u` along `u`. -/
private theorem tendsto_pure_nhds_ultrafilter (u : Ultrafilter ℕ) :
    Tendsto (pure : ℕ → Ultrafilter ℕ) (u : Filter ℕ) (𝓝 u) := by
  rw [tendsto_nhds]
  intro U hUo huU
  obtain ⟨V, ⟨S, rfl⟩, huS, hSV⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.1 (hUo.mem_nhds huU)
  exact mem_of_superset huS fun n hn ↦ hSV (by simpa using hn)

/-- `Ultrafilter.map q` is a topological embedding when `q : ℕ → ℕ` is injective. -/
private theorem isEmbedding_ultrafilter_map {q : ℕ → ℕ} (hq : Injective q) :
    IsEmbedding (Ultrafilter.map q) := by
  obtain ⟨r, hr⟩ := hq.hasLeftInverse
  have hcont : Continuous (Ultrafilter.map q) := StoneCechNaturals.continuous_map_nat q
  have hinj : Injective (Ultrafilter.map q) := fun u v huv ↦ by
    have h1 := congrArg (Ultrafilter.map r) huv
    simpa only [Ultrafilter.map_map, hr.comp_eq_id, Ultrafilter.map_id] using h1
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- If `A × B` contains a copy of `βℕ` and `B` is sequentially compact Hausdorff, then `A`
already contains a copy of `βℕ`. -/
private theorem containsBetaNat_of_prod_seqCompact_right [T2Space B] [SeqCompactSpace B]
    [hAB : ContainsBetaNat (A × B)] : ContainsBetaNat A := by
  obtain ⟨f, hf⟩ := hAB.out
  obtain ⟨y₀, -, φ, hφ_mono, hφ_tend⟩ :=
    isSeqCompact_univ (x := fun n : ℕ ↦ (f (pure n)).2) (fun _ ↦ mem_univ _)
  let f' : Ultrafilter ℕ → A × B := f ∘ Ultrafilter.map φ
  have hf'_emb : IsEmbedding f' := hf.comp (isEmbedding_ultrafilter_map hφ_mono.injective)
  have hφ_cof : Tendsto (fun n : ℕ ↦ (f' (pure n)).2) cofinite (𝓝 y₀) := by
    rw [Nat.cofinite_eq_atTop]
    simpa only [f', Function.comp_def, Ultrafilter.map_pure] using hφ_tend
  let R : Set (Ultrafilter ℕ) := (range (pure : ℕ → Ultrafilter ℕ))ᶜ
  have hR_closed : IsClosed R := StoneCechRemainder.isOpen_range_pure.isClosed_compl
  have hR_inf : R.Infinite := by
    intro hRfin
    have huniv : (Set.univ : Set (Ultrafilter ℕ)).Countable := by
      rw [← union_compl_self (range (pure : ℕ → Ultrafilter ℕ))]
      exact (countable_range _).union hRfin.countable
    exact not_countable_ultrafilter_nat (countable_univ_iff.1 huniv)
  have hsnd_const : ∀ u ∈ R, (f' u).2 = y₀ := by
    intro u hu
    have hle : (u : Filter ℕ) ≤ cofinite :=
      (StoneCechRemainder.not_mem_range_pure_iff_le_cofinite u).1 hu
    have ht1 : Tendsto (fun n : ℕ ↦ (f' (pure n)).2) (u : Filter ℕ) (𝓝 y₀) :=
      hφ_cof.mono_left hle
    have ht2 : Tendsto (fun n : ℕ ↦ (f' (pure n)).2) (u : Filter ℕ) (𝓝 (f' u).2) :=
      ((continuous_snd.comp hf'_emb.continuous).tendsto u).comp (tendsto_pure_nhds_ultrafilter u)
    exact tendsto_nhds_unique ht2 ht1
  obtain ⟨g, hg⟩ := StoneCechNaturals.exists_closedEmbedding_of_infinite_isClosed hR_inf hR_closed
  let h : Ultrafilter ℕ → A := fun u ↦ (f' (g u).val).1
  have hcomp : (fun a : A ↦ (a, y₀)) ∘ h = f' ∘ Subtype.val ∘ g := by
    funext u
    exact Prod.ext rfl (hsnd_const (g u).val (g u).property).symm
  have hcomp_emb : IsEmbedding ((fun a : A ↦ (a, y₀)) ∘ h) := by
    rw [hcomp]
    exact hf'_emb.comp (IsEmbedding.subtypeVal.comp hg.isEmbedding)
  exact ⟨⟨h, (isEmbedding_prodMkLeft_cross y₀).of_comp_iff.1 hcomp_emb⟩⟩

/-- Every product of a CCC space with a second-countable space satisfies CCC. -/
private theorem ccc_prod_of_secondCountable_right [SecondCountableTopology B]
    (hA : ∀ S : Set (Set A), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) :
    ∀ S : Set (Set (A × B)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable := by
  classical
  intro S hSo hSdisj
  obtain ⟨CB, hCBc, _, hCBbas⟩ := exists_countable_basis B
  have hpick : ∀ s : S, ∃ U : Set A, ∃ V ∈ CB,
      IsOpen U ∧ U.Nonempty ∧ V.Nonempty ∧ U ×ˢ V ⊆ s.val := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := (hSo s.val s.property).2
    obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ :=
      isOpen_prod_iff.1 (hSo s.val s.property).1 a b hab
    obtain ⟨V', hV'CB, hbV', hV'V⟩ := hCBbas.isOpen_iff.1 hVo b hbV
    exact ⟨U, V', hV'CB, hUo, ⟨a, haU⟩, ⟨b, hbV'⟩, (prod_mono Subset.rfl hV'V).trans hUV⟩
  choose U V hVCB hUo hUne hVne hUVsub using hpick
  have hfib : ∀ W ∈ CB, {s : S | V s = W}.Countable := by
    intro W _
    let T : Set (Set A) := U '' {s : S | V s = W}
    have hTc : T.Countable := by
      refine hA T ?_ ?_
      · rintro _ ⟨s, _, rfl⟩
        exact ⟨hUo s, hUne s⟩
      · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
        change Disjoint (U s₁) (U s₂)
        rw [disjoint_left]
        intro a ha₁ ha₂
        have hsne : s₁.val ≠ s₂.val := fun h ↦ hne (by congr 1; exact Subtype.ext h)
        obtain ⟨b, hb⟩ := hVne s₁
        have hb₂ : b ∈ V s₂ := by rw [hs₂, ← hs₁]; exact hb
        exact (disjoint_left.1 (hSdisj s₁.property s₂.property hsne))
          (hUVsub s₁ (show (a, b) ∈ U s₁ ×ˢ V s₁ from ⟨ha₁, hb⟩))
          (hUVsub s₂ (show (a, b) ∈ U s₂ ×ˢ V s₂ from ⟨ha₂, hb₂⟩))
    refine MapsTo.countable_of_injOn (mapsTo_image U _) ?_ hTc
    intro s₁ hs₁ s₂ hs₂ hUeq
    by_contra hne
    obtain ⟨a, ha⟩ := hUne s₁
    obtain ⟨b, hb⟩ := hVne s₁
    have ha₂ : a ∈ U s₂ := hUeq ▸ ha
    have hb₂ : b ∈ V s₂ := by rw [hs₂, ← hs₁]; exact hb
    exact (disjoint_left.1 (hSdisj s₁.property s₂.property (fun h ↦ hne (Subtype.ext h))))
      (hUVsub s₁ (show (a, b) ∈ U s₁ ×ˢ V s₁ from ⟨ha, hb⟩))
      (hUVsub s₂ (show (a, b) ∈ U s₂ ×ˢ V s₂ from ⟨ha₂, hb₂⟩))
  have hSc : (Set.univ : Set S).Countable := by
    have hsub : (Set.univ : Set S) ⊆ ⋃ W ∈ CB, {s : S | V s = W} := fun s _ ↦
      mem_iUnion₂.2 ⟨V s, hVCB s, rfl⟩
    exact (hCBc.biUnion hfib).mono hsub
  have : Countable S := countable_univ_iff.1 hSc
  exact Set.countable_coe_iff.1 this

end Helpers

/-! ### Section A: Missing `sum` (`X ⊕ Y`) transfers -/

section SumTransfers

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- A disjoint sum is finite if and only if both summands are finite. -/
theorem sum_finite_iff : Finite (X ⊕ Y) ↔ Finite X ∧ Finite Y :=
  ⟨fun _ ↦ ⟨Finite.of_injective (Sum.inl : X → X ⊕ Y) Sum.inl_injective,
      Finite.of_injective (Sum.inr : Y → X ⊕ Y) Sum.inr_injective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A disjoint sum is Fréchet–Urysohn if and only if both summands are Fréchet–Urysohn. -/
theorem sum_frechetUrysohn_iff :
    FrechetUrysohnSpace (X ⊕ Y) ↔ FrechetUrysohnSpace X ∧ FrechetUrysohnSpace Y := by
  constructor
  · intro _
    exact ⟨(IsEmbedding.inl (Y := Y)).isInducing.frechetUrysohnSpace,
      (IsEmbedding.inr (X := X)).isInducing.frechetUrysohnSpace⟩
  · rintro ⟨_, _⟩
    refine ⟨fun s z hz ↦ ?_⟩
    cases z with
    | inl x =>
      have hx : x ∈ closure (Sum.inl ⁻¹' s) := by
        rw [mem_closure_iff] at hz ⊢
        intro U hUo hxU
        obtain ⟨w, hwU, hws⟩ := hz (Sum.inl '' U)
          ((IsOpenEmbedding.inl (Y := Y)).isOpenMap _ hUo) ⟨x, hxU, rfl⟩
        obtain ⟨a, haU, rfl⟩ := hwU
        exact ⟨a, haU, hws⟩
      obtain ⟨u, hu, hux⟩ := FrechetUrysohnSpace.closure_subset_seqClosure (Sum.inl ⁻¹' s) hx
      exact ⟨Sum.inl ∘ u, hu, continuous_inl.continuousAt.tendsto.comp hux⟩
    | inr y =>
      have hy : y ∈ closure (Sum.inr ⁻¹' s) := by
        rw [mem_closure_iff] at hz ⊢
        intro V hVo hyV
        obtain ⟨w, hwV, hws⟩ := hz (Sum.inr '' V)
          ((IsOpenEmbedding.inr (X := X)).isOpenMap _ hVo) ⟨y, hyV, rfl⟩
        obtain ⟨b, hbV, rfl⟩ := hwV
        exact ⟨b, hbV, hws⟩
      obtain ⟨v, hv, hvy⟩ := FrechetUrysohnSpace.closure_subset_seqClosure (Sum.inr ⁻¹' s) hy
      exact ⟨Sum.inr ∘ v, hv, continuous_inr.continuousAt.tendsto.comp hvy⟩

/-- Lexicographic strict order on a cross-universe disjoint sum `X ⊕ Y`. -/
private def sumLexLt [LinearOrder X] [LinearOrder Y] : (X ⊕ Y) → (X ⊕ Y) → Prop
  | Sum.inl x₁, Sum.inl x₂ => x₁ < x₂
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr y₁, Sum.inr y₂ => y₁ < y₂

/-- Linear order on a cross-universe disjoint sum `X ⊕ Y` placing `inl` below `inr`. -/
@[instance_reducible]
private def sumLexLinearOrder [LinearOrder X] [LinearOrder Y] : LinearOrder (X ⊕ Y) where
  le a b := sumLexLt a b ∨ a = b
  lt := sumLexLt
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · left
        cases a <;> cases b <;> cases c <;> simp only [sumLexLt] at hab hbc ⊢
        · exact lt_trans hab hbc
        · exact lt_trans hab hbc
      · exact Or.inl hab
    · exact hbc
  lt_iff_le_not_ge a b := by
    have hirr : ∀ z : X ⊕ Y, ¬sumLexLt z z := by
      rintro (x | y)
      · exact lt_irrefl x
      · exact lt_irrefl y
    have htr : ∀ {u v w : X ⊕ Y}, sumLexLt u v → sumLexLt v w → sumLexLt u w := by
      intro u v w huv hvw
      cases u <;> cases v <;> cases w <;> simp only [sumLexLt] at huv hvw ⊢
      · exact lt_trans huv hvw
      · exact lt_trans huv hvw
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (hba | rfl)
      · exact hirr a (htr h hba)
      · exact hirr b h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact (hnot (Or.inr rfl)).elim
  le_antisymm a b hab hba := by
    rcases hab with hab | rfl
    · rcases hba with hba | hEq
      · exfalso
        cases a <;> cases b <;> simp only [sumLexLt] at hab hba
        · exact lt_asymm hab hba
        · exact lt_asymm hab hba
      · exact hEq.symm
    · rfl
  le_total a b := by
    cases a with
    | inl x₁ =>
      cases b with
      | inl x₂ =>
        rcases lt_trichotomy x₁ x₂ with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl h)
      | inr _ => exact Or.inl (Or.inl trivial)
    | inr y₁ =>
      cases b with
      | inl _ => exact Or.inr (Or.inl trivial)
      | inr y₂ =>
        rcases lt_trichotomy y₁ y₂ with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

/-- A disjoint sum of two compact spaces is linearly orderable if and only if both summands are
linearly orderable. -/
theorem sum_linearlyOrderable_iff_of_compact [CompactSpace X] [CompactSpace Y] :
    (∃ o : LinearOrder (X ⊕ Y), @OrderTopology (X ⊕ Y) _ o.toPreorder) ↔
      (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) ∧
        (∃ o : LinearOrder Y, @OrderTopology Y _ o.toPreorder) := by
  constructor
  · intro h
    exact ⟨linearlyOrderable_of_isCompact_embedding (IsEmbedding.inl (Y := Y)) h,
      linearlyOrderable_of_isCompact_embedding (IsEmbedding.inr (X := X)) h⟩
  · rintro ⟨⟨oX, hOrdX⟩, ⟨oY, hOrdY⟩⟩
    let _ : LinearOrder X := oX
    let _ : LinearOrder Y := oY
    have : OrderTopology X := hOrdX
    have : OrderTopology Y := hOrdY
    let _ : LinearOrder (X ⊕ Y) := sumLexLinearOrder
    have hcont : Continuous (orderWrapEquiv (X ⊕ Y)) := by
      rw [OrderTopology.topology_eq_generate_intervals (α := OrderWrap (X ⊕ Y)),
        continuous_generateFrom_iff]
      rintro _ ⟨⟨t⟩, rfl | rfl⟩
      · rw [isOpen_sum_iff]
        cases t with
        | inl x =>
          refine ⟨?_, ?_⟩
          · convert (isOpen_Ioi (a := x)); ext a; rfl
          · convert isOpen_univ; ext a; rfl
        | inr y =>
          refine ⟨?_, ?_⟩
          · convert isOpen_empty; ext a; rfl
          · convert (isOpen_Ioi (a := y)); ext a; rfl
      · rw [isOpen_sum_iff]
        cases t with
        | inl x =>
          refine ⟨?_, ?_⟩
          · convert (isOpen_Iio (a := x)); ext a; rfl
          · convert isOpen_empty; ext a; rfl
        | inr y =>
          refine ⟨?_, ?_⟩
          · convert isOpen_univ; ext a; rfl
          · convert (isOpen_Iio (a := y)); ext a; rfl
    let hhomeo : (X ⊕ Y) ≃ₜ OrderWrap (X ⊕ Y) :=
      Continuous.homeoOfEquivCompactToT2 (f := orderWrapEquiv (X ⊕ Y)) hcont
    exact (Homeomorph.linearlyOrderable_iff hhomeo).2 ⟨inferInstance, inferInstance⟩

end SumTransfers

/-! ### Section B: Missing `product` (`X × Y`) transfers -/

section ProductTransfers

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Malyhin's theorem (1972)**: the product of a compact Hausdorff countably tight space with
any countably tight space is countably tight. -/
theorem product_countablyTight_of_compact_t2 [CompactSpace X] [T2Space X]
    [hX : CountablyTightSpace X] [hY : CountablyTightSpace Y] :
    CountablyTightSpace (X × Y) := ⟨fun A ⟨x₀, y₀⟩ hxy₀ ↦ by
  classical
  let T : Set X := {x : X | ∃ C ⊆ A, C.Countable ∧ (x, y₀) ∈ closure C}
  have hTclosed : IsClosed T := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨D, hDT, hDc, hxD⟩ := hX.out T x hx
    have hchoose : ∀ d : D, ∃ C ⊆ A, C.Countable ∧ (d.val, y₀) ∈ closure C := fun d ↦ hDT d.property
    choose C hCA hCc hdC using hchoose
    have : Countable D := hDc.to_subtype
    refine ⟨⋃ d : D, C d, iUnion_subset hCA, countable_iUnion hCc, ?_⟩
    rw [mem_closure_iff]
    intro W hWo hxyW
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.1 hWo x y₀ hxyW
    obtain ⟨d, hdU, hdD⟩ := mem_closure_iff.1 hxD U hUo hxU
    have hmem : (d, y₀) ∈ closure (C ⟨d, hdD⟩) := hdC ⟨d, hdD⟩
    obtain ⟨p, hpUV, hpC⟩ := mem_closure_iff.1 hmem (U ×ˢ V) (hUo.prod hVo) ⟨hdU, hyV⟩
    exact ⟨p, hUV hpUV, mem_iUnion.2 ⟨⟨d, hdD⟩, hpC⟩⟩
  by_contra hx₀T
  obtain ⟨K, hKnhds, hKclosed, hKT⟩ :=
    exists_mem_nhds_isClosed_subset (hTclosed.isOpen_compl.mem_nhds hx₀T)
  have hKcomp : IsCompact K := hKclosed.isCompact
  let A' : Set (X × Y) := A ∩ (K ×ˢ Set.univ)
  have hxyA' : (x₀, y₀) ∈ closure A' := by
    rw [mem_closure_iff]
    intro W hWo hxyW
    have hW' : IsOpen (W ∩ (interior K ×ˢ Set.univ)) :=
      hWo.inter (isOpen_interior.prod isOpen_univ)
    have hmem' : (x₀, y₀) ∈ W ∩ (interior K ×ˢ Set.univ) :=
      ⟨hxyW, mem_interior_iff_mem_nhds.2 hKnhds, trivial⟩
    obtain ⟨p, ⟨hpW, hpK, _⟩, hpA⟩ := mem_closure_iff.1 hxy₀ _ hW' hmem'
    exact ⟨p, hpW, hpA, interior_subset hpK, trivial⟩
  have hy₀_cl : y₀ ∈ closure (Prod.snd '' A') :=
    image_closure_subset_closure_image continuous_snd ⟨(x₀, y₀), hxyA', rfl⟩
  obtain ⟨D, hDA', hDc, hy₀D⟩ := hY.out (Prod.snd '' A') y₀ hy₀_cl
  have hlift : ∀ d : D, ∃ p ∈ A', p.2 = d.val := fun d ↦ hDA' d.property
  choose p hpA' hpeq using hlift
  have : Countable D := hDc.to_subtype
  let C : Set (X × Y) := range p
  have hCA' : C ⊆ A' := by rintro _ ⟨d, rfl⟩; exact hpA' d
  have hCc : C.Countable := countable_range p
  have hDsub : D ⊆ Prod.snd '' C := fun d hd ↦ ⟨p ⟨d, hd⟩, ⟨⟨d, hd⟩, rfl⟩, hpeq ⟨d, hd⟩⟩
  have hy₀C : y₀ ∈ closure (Prod.snd '' C) := closure_mono hDsub hy₀D
  have hmeet : ∃ x ∈ K, (x, y₀) ∈ closure C := by
    by_contra hno
    push Not at hno
    have hloc : ∀ x : K, ∃ U : Set X, ∃ V : Set Y,
        IsOpen U ∧ IsOpen V ∧ x.val ∈ U ∧ y₀ ∈ V ∧ Disjoint (U ×ˢ V) C := by
      intro x
      have hxopen : IsOpen (closure C)ᶜ := isClosed_closure.isOpen_compl
      obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ :=
        isOpen_prod_iff.1 hxopen x.val y₀ (hno x.val x.property)
      exact ⟨U, V, hUo, hVo, hxU, hyV,
        disjoint_left.2 fun q hqUV hqC ↦ hUV hqUV (subset_closure hqC)⟩
    choose U V hUo hVo hxU hyV hUVdisj using hloc
    obtain ⟨F, hFcov⟩ := hKcomp.elim_finite_subcover U hUo fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
    let V₀ : Set Y := ⋂ x ∈ F, V x
    have hV₀o : IsOpen V₀ := isOpen_biInter_finset fun x _ ↦ hVo x
    have hy₀V₀ : y₀ ∈ V₀ := mem_iInter₂.2 fun x _ ↦ hyV x
    obtain ⟨y, hyV₀, ⟨q, hqC, hqy⟩⟩ := mem_closure_iff.1 hy₀C V₀ hV₀o hy₀V₀
    have hqK : q.1 ∈ K := (hCA' hqC).2.1
    obtain ⟨x, hxF, hqxU⟩ := mem_iUnion₂.1 (hFcov hqK)
    have hqyV : q.2 ∈ V x := hqy ▸ mem_iInter₂.1 hyV₀ x hxF
    exact (disjoint_left.1 (hUVdisj x)) ⟨hqxU, hqyV⟩ hqC
  obtain ⟨x, hxK, hxcl⟩ := hmeet
  exact hKT hxK ⟨C, hCA'.trans inter_subset_left, hCc, hxcl⟩⟩

/-- Countable tightness passes from a product `X × Y` to `X` when `Y` is nonempty. -/
theorem product_countablyTight_left [Nonempty Y] [CountablyTightSpace (X × Y)] :
    CountablyTightSpace X :=
  countablyTightSpace_of_isEmbedding (isEmbedding_prodMkLeft_cross (Classical.arbitrary Y))

/-- Countable tightness passes from a product `X × Y` to `Y` when `X` is nonempty. -/
theorem product_countablyTight_right [Nonempty X] [CountablyTightSpace (X × Y)] :
    CountablyTightSpace Y :=
  countablyTightSpace_of_isEmbedding (isEmbedding_prodMkRight_cross (Classical.arbitrary X))

/-- Being an F-space passes from a product `X × Y` to `X` when `Y` is nonempty. -/
theorem product_fSpace_left [Nonempty Y] [FSpace (X × Y)] : FSpace X :=
  fSpace_of_retract (i := fun x : X ↦ (x, Classical.arbitrary Y)) (r := Prod.fst)
    (continuous_id.prodMk continuous_const) continuous_fst fun _ ↦ rfl

/-- Being an F-space passes from a product `X × Y` to `Y` when `X` is nonempty. -/
theorem product_fSpace_right [Nonempty X] [FSpace (X × Y)] : FSpace Y :=
  fSpace_of_retract (i := fun y : Y ↦ (Classical.arbitrary X, y)) (r := Prod.snd)
    (continuous_const.prodMk continuous_id) continuous_snd fun _ ↦ rfl

/-- Hereditary paracompactness passes from a product `X × Y` to `X` when `Y` is nonempty. -/
theorem product_hereditarilyParacompact_left [Nonempty Y]
    [HereditarilyParacompactSpace (X × Y)] : HereditarilyParacompactSpace X :=
  hereditarilyParacompactSpace_of_isEmbedding (isEmbedding_prodMkLeft_cross (Classical.arbitrary Y))

/-- Hereditary paracompactness passes from a product `X × Y` to `Y` when `X` is nonempty. -/
theorem product_hereditarilyParacompact_right [Nonempty X]
    [HereditarilyParacompactSpace (X × Y)] : HereditarilyParacompactSpace Y :=
  hereditarilyParacompactSpace_of_isEmbedding
    (isEmbedding_prodMkRight_cross (Classical.arbitrary X))

/-- Hereditary separability passes from a product `X × Y` to `X` when `Y` is nonempty. -/
theorem product_hereditarilySeparable_left [Nonempty Y]
    [HereditarilySeparableSpace (X × Y)] : HereditarilySeparableSpace X :=
  hereditarilySeparableSpace_of_isEmbedding (isEmbedding_prodMkLeft_cross (Classical.arbitrary Y))

/-- Hereditary separability passes from a product `X × Y` to `Y` when `X` is nonempty. -/
theorem product_hereditarilySeparable_right [Nonempty X]
    [HereditarilySeparableSpace (X × Y)] : HereditarilySeparableSpace Y :=
  hereditarilySeparableSpace_of_isEmbedding (isEmbedding_prodMkRight_cross (Classical.arbitrary X))

/-- Radiality passes from a product `X × Y` to `X` when `Y` is nonempty. -/
theorem product_radial_left [Nonempty Y] [RadialSpace (X × Y)] : RadialSpace X :=
  radialSpace_of_isEmbedding (isEmbedding_prodMkLeft_cross (Classical.arbitrary Y))

/-- Radiality passes from a product `X × Y` to `Y` when `X` is nonempty. -/
theorem product_radial_right [Nonempty X] [RadialSpace (X × Y)] : RadialSpace Y :=
  radialSpace_of_isEmbedding (isEmbedding_prodMkRight_cross (Classical.arbitrary X))

/-- Linear orderability passes from `X × Y` to a compact factor `X` when `Y` is nonempty. -/
theorem product_linearlyOrderable_left [CompactSpace X] [Nonempty Y]
    (h : ∃ o : LinearOrder (X × Y), @OrderTopology (X × Y) _ o.toPreorder) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
  linearlyOrderable_of_isCompact_embedding (isEmbedding_prodMkLeft_cross (Classical.arbitrary Y)) h

/-- Linear orderability passes from `X × Y` to a compact factor `Y` when `X` is nonempty. -/
theorem product_linearlyOrderable_right [CompactSpace Y] [Nonempty X]
    (h : ∃ o : LinearOrder (X × Y), @OrderTopology (X × Y) _ o.toPreorder) :
    ∃ o : LinearOrder Y, @OrderTopology Y _ o.toPreorder :=
  linearlyOrderable_of_isCompact_embedding (isEmbedding_prodMkRight_cross (Classical.arbitrary X)) h

/-- If `X` is not countably tight and `Y` is `T₁` (in particular Hausdorff) with a nontrivial
convergent sequence, then `X × Y` is not radial. -/
theorem product_not_radial_of_not_countablyTight_of_hasNontrivialConvergentSequence
    [T1Space Y] (hct : ¬CountablyTightSpace X) (hseq : HasNontrivialConvergentSequence Y) :
    ¬RadialSpace (X × Y) := by
  classical
  intro hrad
  have hbad : ∃ (A : Set X) (x₀ : X), x₀ ∈ closure A ∧
      ∀ C ⊆ A, C.Countable → x₀ ∉ closure C := by
    by_contra hall
    push Not at hall
    exact hct ⟨hall⟩
  obtain ⟨A, x₀, hx₀A, hnoC⟩ := hbad
  obtain ⟨y, y₀, hyinj, hytend⟩ := hseq.out
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, y n ≠ y₀ := by
    by_cases hex : ∃ n₀, y n₀ = y₀
    · rcases hex with ⟨n₀, hn₀⟩
      exact ⟨n₀ + 1, fun n hn hEq ↦ by have := hyinj (hEq.trans hn₀.symm); omega⟩
    · push Not at hex
      exact ⟨0, fun n _ ↦ hex n⟩
  let z : ℕ → Y := fun n ↦ y (n + N₀)
  have hztend : Tendsto z atTop (𝓝 y₀) := hytend.comp (tendsto_add_atTop_nat N₀)
  have hzne : ∀ n, z n ≠ y₀ := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hcl : (x₀, y₀) ∈ closure (A ×ˢ range z) := by
    rw [closure_prod_eq]
    refine ⟨hx₀A, mem_closure_iff.2 fun V hVo hy₀V ↦ ?_⟩
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hztend.eventually (hVo.mem_nhds hy₀V))
    exact ⟨z n, hn n le_rfl, ⟨n, rfl⟩⟩
  obtain ⟨I, hIne, hIlo, _, hIsub, hItend⟩ := hrad.out (A ×ˢ range z) (x₀, y₀) hcl
  let _ : LinearOrder I := hIlo
  have : Nonempty I := hIne
  have hf1 : Tendsto (fun i : I ↦ i.val.1) atTop (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp hItend
  have hf2 : Tendsto (fun i : I ↦ i.val.2) atTop (𝓝 y₀) :=
    continuous_snd.continuousAt.tendsto.comp hItend
  have hev : ∀ N : ℕ, ∃ i₀ : I, ∀ i ≥ i₀, i.val.2 ∉ z '' Iic N := by
    intro N
    have hclosed : IsClosed (z '' Iic N) := ((finite_Iic N).image z).isClosed
    have hy₀_not : y₀ ∉ z '' Iic N := by
      rintro ⟨n, _, hn⟩
      exact hzne n hn
    obtain ⟨i₀, hi₀⟩ := mem_atTop_sets.1
      ((tendsto_nhds.1 hf2) (z '' Iic N)ᶜ hclosed.isOpen_compl hy₀_not)
    exact ⟨i₀, hi₀⟩
  choose iN hiN using hev
  by_cases hcof : ∀ i : I, ∃ N : ℕ, i ≤ iN N
  · let C : Set X := range fun N : ℕ ↦ (iN N).val.1
    have hCA : C ⊆ A := by
      rintro _ ⟨N, rfl⟩
      exact (hIsub (iN N).property).1
    have hx₀C : x₀ ∈ closure C := by
      rw [mem_closure_iff]
      intro U hUo hx₀U
      obtain ⟨i, hi⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 hf1) U hUo hx₀U)
      obtain ⟨N, hle⟩ := hcof i
      exact ⟨(iN N).val.1, hi (iN N) hle, ⟨N, rfl⟩⟩
    exact hnoC C hCA (countable_range _) hx₀C
  · push Not at hcof
    obtain ⟨iStar, hiStar⟩ := hcof
    obtain ⟨n, hn⟩ := (hIsub iStar.property).2
    exact hiN n iStar (le_of_lt (hiStar n)) ⟨n, mem_Iic.2 le_rfl, hn⟩

end ProductTransfers

/-! ### Section C: Compact Hausdorff `UniformCone X` transfers -/

section UniformConeTransfers

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- `#(UniformCone X) ≤ 𝔠 ↔ #X ≤ 𝔠`. -/
theorem uniformCone_cardinalityAtMostContinuum_iff :
    #(UniformCone X) ≤ 𝔠 ↔ #X ≤ 𝔠 := by
  constructor
  · intro h
    exact (Cardinal.mk_le_of_injective (f := UniformCone.base) fun x y hxy ↦
      (Prod.mk.inj (UniformCone.of_injective hxy)).1).trans h
  · intro hX
    have hH : #ConeHeight ≤ (𝔠 : Cardinal.{0}) :=
      (Cardinal.mk_le_of_injective Subtype.val_injective).trans Cardinal.mk_real.le
    have hH' : Cardinal.lift.{u, 0} #ConeHeight ≤ (𝔠 : Cardinal.{u}) := by
      simpa only [Cardinal.lift_continuum] using Cardinal.lift_le.{u, 0}.2 hH
    have hprod : #(X × ConeHeight) ≤ (𝔠 : Cardinal.{u}) := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero]
      calc
        #X * Cardinal.lift.{u, 0} #ConeHeight ≤ 𝔠 * 𝔠 := mul_le_mul' hX hH'
        _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    change #(Option (X × ConeHeight)) ≤ 𝔠
    rw [Cardinal.mk_option]
    calc
      #(X × ConeHeight) + 1 ≤ 𝔠 + 𝔠 :=
        add_le_add hprod (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
      _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le

/-- `UniformCone X` has weight at most `𝔠` if and only if `X` does. -/
theorem uniformCone_weightAtMostContinuum_iff :
    WeightAtMostContinuum (UniformCone X) ↔ WeightAtMostContinuum X := by
  constructor
  · intro _
    exact weightAtMostContinuum_of_isInducing UniformCone.isEmbedding_base.isInducing
  · intro hX
    obtain ⟨BX, hBX, hBXc⟩ := hX.out
    obtain ⟨BH, hBHc, _, hBHbas⟩ := exists_countable_basis ConeHeight
    have hBHcard : Cardinal.lift.{u, 0} #BH ≤ (𝔠 : Cardinal.{u}) := by
      have h0 : #BH ≤ (𝔠 : Cardinal.{0}) :=
        (Cardinal.le_aleph0_iff_set_countable.2 hBHc).trans Cardinal.aleph0_lt_continuum.le
      simpa only [Cardinal.lift_continuum] using Cardinal.lift_le.{u, 0}.2 h0
    let Bcyl : Set (Set (X × ConeHeight)) := image2 (· ×ˢ ·) BX BH
    have hBcyl_bas : IsTopologicalBasis Bcyl := hBX.prod hBHbas
    have hBcyl_card : #Bcyl ≤ (𝔠 : Cardinal.{u}) := by
      have hsurj : Surjective (fun p : ↑BX × ↑BH ↦
          (⟨p.1.val ×ˢ p.2.val, ⟨p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩⟩ : Bcyl)) := by
        rintro ⟨_, U, hU, V, hV, rfl⟩
        exact ⟨⟨⟨U, hU⟩, ⟨V, hV⟩⟩, rfl⟩
      calc
        #Bcyl ≤ #(↑BX × ↑BH) := Cardinal.mk_le_of_surjective hsurj
        _ = #BX * Cardinal.lift.{u, 0} #BH := by rw [Cardinal.mk_prod, Cardinal.lift_uzero]
        _ ≤ 𝔠 * 𝔠 := mul_le_mul' hBXc hBHcard
        _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    let C : Set (Set (UniformCone X)) :=
      (fun U ↦ UniformCone.of '' U) '' Bcyl ∪
        range (fun q : ℚ ↦ {z : UniformCone X | UniformCone.height z < (q : ℝ)})
    refine ⟨⟨C, ?_, ?_⟩⟩
    · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ (⟨U, hU, rfl⟩ | ⟨q, rfl⟩)
        · exact UniformCone.isOpen_image_of (hBcyl_bas.isOpen hU)
        · exact isOpen_lt UniformCone.continuous_height continuous_const
      · intro z U hz hUo
        cases z with
        | none =>
          obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds hz)
          obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
          exact ⟨{w | UniformCone.height w < (q : ℝ)}, Or.inr ⟨q, rfl⟩, hq0,
            fun w hw ↦ hstrip (lt_trans hw hqε)⟩
        | some p =>
          obtain ⟨V, hV, hpV, hVU⟩ := hBcyl_bas.isOpen_iff.1
            ((UniformCone.isOpen_iff U).1 hUo).1 p hz
          exact ⟨UniformCone.of '' V, Or.inl ⟨V, hV, rfl⟩, ⟨p, hpV, rfl⟩, image_subset_iff.2 hVU⟩
    · have hQ : #(range fun q : ℚ ↦
          {z : UniformCone X | UniformCone.height z < (q : ℝ)}) ≤ (𝔠 : Cardinal.{u}) :=
        (Cardinal.le_aleph0_iff_set_countable.2 (countable_range _)).trans
          Cardinal.aleph0_lt_continuum.le
      calc
        #C ≤ #((fun U ↦ UniformCone.of '' U) '' Bcyl) +
            #(range fun q : ℚ ↦ {z : UniformCone X | UniformCone.height z < (q : ℝ)}) :=
          Cardinal.mk_union_le _ _
        _ ≤ #Bcyl + 𝔠 := add_le_add Cardinal.mk_image_le hQ
        _ ≤ 𝔠 + 𝔠 := add_le_add hBcyl_card le_rfl
        _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le

/-- `UniformCone X` is separable if and only if `X` is separable. -/
theorem uniformCone_separable_iff :
    SeparableSpace (UniformCone X) ↔ SeparableSpace X :=
  UniformCone.separableSpace_iff

/-- `UniformCone X` satisfies the countable chain condition if and only if `X` does. -/
theorem uniformCone_ccc_iff :
    (∀ S : Set (Set (UniformCone X)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
        S.Countable) ↔
      (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
        S.Countable) := by
  constructor
  · intro hC
    have hcyl := ccc_of_isOpenEmbedding (UniformCone.isOpenEmbedding_of (X := X)) hC
    have : Nonempty ConeHeight := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
    exact ccc_of_continuous_surjective continuous_fst Prod.fst_surjective hcyl
  · intro hX S hSo hSdisj
    have hcyl := ccc_prod_of_secondCountable_right (B := ConeHeight) hX
    let S₀ : Set (Set (UniformCone X)) := {s ∈ S | UniformCone.apex ∈ s}
    let S₁ : Set (Set (UniformCone X)) := {s ∈ S | UniformCone.apex ∉ s}
    have hS₀_sub : S₀.Subsingleton := fun s₁ hs₁ s₂ hs₂ ↦ by
      by_contra hne
      exact (disjoint_left.1 (hSdisj hs₁.1 hs₂.1 hne)) hs₁.2 hs₂.2
    have hS₁c : S₁.Countable := by
      let T : Set (Set (X × ConeHeight)) := (fun s ↦ UniformCone.of ⁻¹' s) '' S₁
      have hTc : T.Countable := by
        refine hcyl T ?_ ?_
        · rintro _ ⟨s, ⟨hsS, hna⟩, rfl⟩
          refine ⟨(hSo s hsS).1.preimage UniformCone.continuous_of, ?_⟩
          obtain ⟨z, hzs⟩ := (hSo s hsS).2
          cases z with
          | none => exact False.elim (hna hzs)
          | some p => exact ⟨p, hzs⟩
        · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
          exact (hSdisj hs₁.1 hs₂.1 fun h ↦ hne (h ▸ rfl)).preimage UniformCone.of
      refine MapsTo.countable_of_injOn (mapsTo_image _ S₁) ?_ hTc
      intro s₁ hs₁ s₂ hs₂ hEq
      ext z
      cases z with
      | none => exact ⟨fun h ↦ False.elim (hs₁.2 h), fun h ↦ False.elim (hs₂.2 h)⟩
      | some p => exact Set.ext_iff.1 hEq p
    have hcov : S ⊆ S₀ ∪ S₁ := fun s hs ↦ by
      by_cases ha : UniformCone.apex ∈ s
      · exact Or.inl ⟨hs, ha⟩
      · exact Or.inr ⟨hs, ha⟩
    exact (hS₀_sub.countable.union hS₁c).mono hcov

/-- `UniformCone X` is first countable if and only if `X` is first countable. -/
theorem uniformCone_firstCountable_iff :
    FirstCountableTopology (UniformCone X) ↔ FirstCountableTopology X :=
  UniformCone.firstCountableTopology_iff

/-- If `UniformCone X` is Fréchet–Urysohn, then `X` is Fréchet–Urysohn. -/
theorem uniformCone_frechetUrysohn_mp [FrechetUrysohnSpace (UniformCone X)] :
    FrechetUrysohnSpace X :=
  UniformCone.isEmbedding_base.isInducing.frechetUrysohnSpace

/-- Helper: `X × ConeHeight` is sequential whenever `X` is sequential (local compactness +
metrizability of `(0, 1]`). -/
private theorem sequentialSpace_prod_coneHeight [SequentialSpace X] :
    SequentialSpace (X × ConeHeight) := by
  refine ⟨fun F hFseq ↦ ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x₀, t₀⟩ hnot
  let r : ℕ → ℝ := fun n ↦ min (t₀.val / 2) (1 / ((n : ℝ) + 1))
  have hrpos : ∀ n, 0 < r n := fun n ↦ lt_min (half_pos t₀.property.1) (by positivity)
  let V : ℕ → Set ConeHeight := fun n ↦ {t | |t.val - t₀.val| < r n}
  let K : ℕ → Set ConeHeight := fun n ↦ {t | |t.val - t₀.val| ≤ r n}
  have hVo : ∀ n, IsOpen (V n) := fun n ↦
    (isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const)) continuous_const)
  have ht₀V : ∀ n, t₀ ∈ V n := fun n ↦ by
    change |t₀.val - t₀.val| < r n
    simpa only [sub_self, abs_zero] using hrpos n
  have hVK : ∀ n, V n ⊆ K n := fun n t (ht : |t.val - t₀.val| < r n) ↦ le_of_lt ht
  have hKseq : ∀ n, IsSeqCompact (K n) := fun n ↦ by
    have hKcomp : IsCompact (K n) := by
      have hEq : (Subtype.val '' K n : Set ℝ) =
          Icc (t₀.val - r n) (min 1 (t₀.val + r n)) := by
        ext s
        simp only [K, mem_image, mem_ofPred_eq, mem_Icc, le_min_iff, abs_le]
        constructor
        · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
          exact ⟨by linarith, t.property.2, by linarith⟩
        · rintro ⟨h1, h2, h3⟩
          have hspos : 0 < s := by
            have hle : r n ≤ t₀.val / 2 := min_le_left _ _
            linarith [t₀.property.1]
          exact ⟨⟨s, hspos, h2⟩, ⟨by linarith, by linarith⟩, rfl⟩
      rw [IsEmbedding.subtypeVal.isInducing.isCompact_iff, hEq]
      exact isCompact_Icc
    exact hKcomp.isSeqCompact
  let W : ℕ → Set X := fun n ↦ {x : X | ∀ t ∈ K n, (x, t) ∉ F}
  have hx₀W : ∃ n : ℕ, x₀ ∈ W n := by
    by_contra hno
    simp only [W, mem_ofPred_eq] at hno
    push Not at hno
    choose t htK htF using hno
    have httend : Tendsto t atTop (𝓝 t₀) := by
      rw [tendsto_subtype_rng, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : |((t n).val - t₀.val)| ≤ r n := htK n
      have h2 : r n ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
      have h3 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact lt_of_le_of_lt (h1.trans (h2.trans h3)) hN
    have hpair : Tendsto (fun n ↦ (x₀, t n)) atTop (𝓝 (x₀, t₀)) :=
      tendsto_const_nhds.prodMk_nhds httend
    exact hnot (hFseq htF hpair)
  have hWo : ∀ n : ℕ, IsOpen (W n) := fun n ↦ by
    rw [← isClosed_compl_iff]
    refine IsSeqClosed.isClosed fun u x hu hux ↦ ?_
    have hex : ∀ k, ∃ t ∈ K n, (u k, t) ∈ F := fun k ↦ by
      have hk : ¬(∀ t ∈ K n, (u k, t) ∉ F) := hu k
      push Not at hk
      exact hk
    choose t htK htF using hex
    obtain ⟨t', ht'K, φ, hφ_mono, ht'lim⟩ := hKseq n htK
    have hpair : Tendsto (fun k ↦ (u (φ k), t (φ k))) atTop (𝓝 (x, t')) :=
      (hux.comp hφ_mono.tendsto_atTop).prodMk_nhds ht'lim
    have hmem : (x, t') ∈ F := hFseq (fun k ↦ htF (φ k)) hpair
    intro hxW
    exact hxW t' ht'K hmem
  obtain ⟨n, hn⟩ := hx₀W
  refine mem_of_superset (((hWo n).prod (hVo n)).mem_nhds ⟨hn, ht₀V n⟩) ?_
  rintro ⟨x, t⟩ ⟨hxW, htV⟩
  exact hxW t (hVK n htV)

/-- `UniformCone X` is sequential if and only if `X` is sequential. -/
theorem uniformCone_sequential_iff :
    SequentialSpace (UniformCone X) ↔ SequentialSpace X := by
  constructor
  · intro _
    refine ⟨fun F hFseq ↦ ?_⟩
    have hcl : IsClosed (UniformCone.base '' F) := by
      refine IsSeqClosed.isClosed fun u z hu huz ↦ ?_
      have hz_range : z ∈ range (UniformCone.base (X := X)) :=
        UniformCone.isClosedEmbedding_base.isClosed_range.mem_of_tendsto huz
          (Eventually.of_forall fun n ↦ by
            obtain ⟨x, _, hx⟩ := hu n
            exact ⟨x, hx⟩)
      obtain ⟨x, rfl⟩ := hz_range
      choose v hvF hveq using hu
      have hvtend : Tendsto v atTop (𝓝 x) := by
        rw [UniformCone.isEmbedding_base.isInducing.tendsto_nhds_iff]
        simpa only [Function.comp_def, hveq] using huz
      exact ⟨x, hFseq hvF hvtend, rfl⟩
    have hEq : F = UniformCone.base ⁻¹' (UniformCone.base '' F) :=
      (UniformCone.isEmbedding_base.injective.preimage_image F).symm
    rw [hEq]
    exact hcl.preimage UniformCone.continuous_base
  · intro _
    have : SequentialSpace (X × ConeHeight) := sequentialSpace_prod_coneHeight
    refine ⟨fun F hFseq ↦ ?_⟩
    rw [← isOpen_compl_iff, UniformCone.isOpen_iff]
    refine ⟨?_, ?_⟩
    · rw [preimage_compl, isOpen_compl_iff]
      refine IsSeqClosed.isClosed fun p q hp hqp ↦
        hFseq hp (UniformCone.continuous_of.continuousAt.tendsto.comp hqp)
    · intro ha
      by_contra hno
      push Not at hno
      have hex : ∀ n : ℕ, ∃ p : X × ConeHeight,
          p.2.val < 1 / ((n : ℝ) + 1) ∧ UniformCone.of p ∈ F := fun n ↦ by
        obtain ⟨p, hp1, hp2⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨p, hp1, by simpa using hp2⟩
      choose p hp_lt hpF using hex
      have hptend : Tendsto (fun n ↦ UniformCone.of (p n)) atTop (𝓝 UniformCone.apex) := by
        rw [tendsto_nhds]
        intro U hUo haU
        obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds haU)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine eventually_atTop.2 ⟨N, fun n hn ↦ hstrip ?_⟩
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        exact lt_trans (hp_lt n) (lt_of_le_of_lt hle hN)
      exact ha (hFseq hpF hptend)

/-- For a compact Hausdorff space `X`, `UniformCone X` is countably tight if and only if `X` is
countably tight. -/
theorem uniformCone_countablyTight_iff [CompactSpace X] [T2Space X] :
    CountablyTightSpace (UniformCone X) ↔ CountablyTightSpace X := by
  constructor
  · intro _
    exact countablyTightSpace_of_isEmbedding UniformCone.isEmbedding_base
  · intro _
    have : CountablyTightSpace ConeHeight := sequential_countablyTight
    have hcyl : CountablyTightSpace (X × ConeHeight) := product_countablyTight_of_compact_t2
    refine ⟨fun A z hz ↦ ?_⟩
    cases z with
    | none =>
      change UniformCone.apex ∈ closure A at hz
      have hpick : ∀ n : ℕ, ∃ a ∈ A, UniformCone.height a < 1 / ((n : ℝ) + 1) := fun n ↦ by
        obtain ⟨a, ha1, ha2⟩ := mem_closure_iff.1 hz
          {w | UniformCone.height w < 1 / ((n : ℝ) + 1)}
          (isOpen_lt UniformCone.continuous_height continuous_const)
          (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
        exact ⟨a, ha2, ha1⟩
      choose a haA halt using hpick
      refine ⟨range a, by rintro _ ⟨n, rfl⟩; exact haA n, countable_range a, ?_⟩
      change UniformCone.apex ∈ closure (range a)
      rw [mem_closure_iff]
      intro U hUo haU
      obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds haU)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨a n, hstrip (lt_trans (halt n) hn), ⟨n, rfl⟩⟩
    | some p =>
      change UniformCone.of p ∈ closure A at hz
      have hp : p ∈ closure (UniformCone.of ⁻¹' A) := by
        rw [mem_closure_iff] at hz ⊢
        intro U hUo hpU
        obtain ⟨w, hwU, hwA⟩ := hz (UniformCone.of '' U) (UniformCone.isOpen_image_of hUo)
          ⟨p, hpU, rfl⟩
        obtain ⟨q, hqU, rfl⟩ := hwU
        exact ⟨q, hqU, hwA⟩
      obtain ⟨C, hCA, hCc, hpC⟩ := hcyl.out (UniformCone.of ⁻¹' A) p hp
      exact ⟨UniformCone.of '' C, image_subset_iff.2 hCA, hCc.image _,
        image_closure_subset_closure_image UniformCone.continuous_of ⟨p, hpC, rfl⟩⟩

/-- If `UniformCone X` is radial, then `X` is radial. -/
theorem uniformCone_radial_mp [RadialSpace (UniformCone X)] : RadialSpace X :=
  radialSpace_of_isEmbedding UniformCone.isEmbedding_base

/-- Helper: a nontrivial convergent sequence inside `Icc (1 / 2 : ℝ) 1`. -/
private theorem hasNontrivialConvergentSequence_Icc_half_one :
    HasNontrivialConvergentSequence (Icc (1 / 2 : ℝ) 1) := by
  let f : ℕ → Icc (1 / 2 : ℝ) 1 := fun n ↦
    ⟨1 / 2 + 1 / (2 * ((n : ℝ) + 1)),
      by
        have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        linarith,
      by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith⟩
  let x₀ : Icc (1 / 2 : ℝ) 1 := ⟨1 / 2, le_rfl, by norm_num⟩
  refine ⟨⟨f, x₀, ?_, ?_⟩⟩
  · intro m n hmn
    have hval : (1 : ℝ) / (2 * ((m : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by
      have h := congrArg Subtype.val hmn
      dsimp only [f] at h
      linarith
    have hmul : 2 * ((m : ℝ) + 1) = 2 * ((n : ℝ) + 1) := by
      rw [one_div, one_div] at hval
      exact inv_injective hval
    have hcast : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective hcast
  · rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hval : (f n).val - x₀.val = 1 / (2 * ((n : ℝ) + 1)) := by dsimp [f, x₀]; ring
    rw [hval, abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact lt_of_le_of_lt (h1.trans h2) hN

/-- If `X` is not countably tight, then `UniformCone X` is not radial. -/
theorem uniformCone_not_radial_of_not_countablyTight (h : ¬CountablyTightSpace X) :
    ¬RadialSpace (UniformCone X) := fun _ ↦ by
  have : RadialSpace (X × Icc (1 / 2 : ℝ) 1) :=
    radialSpace_of_isEmbedding (UniformCone.isEmbedding_slabMap (1 / 2) (by norm_num))
  exact product_not_radial_of_not_countablyTight_of_hasNontrivialConvergentSequence
    h hasNontrivialConvergentSequence_Icc_half_one this

/-- `UniformCone X` is sequentially compact if and only if `X` is sequentially compact. -/
theorem uniformCone_seqCompact_iff :
    SeqCompactSpace (UniformCone X) ↔ SeqCompactSpace X :=
  UniformCone.seqCompactSpace_iff

/-- The uniform-height cone over any nonempty space contains a nontrivial convergent sequence. -/
theorem uniformCone_hasNontrivialConvergentSequence [Nonempty X] :
    HasNontrivialConvergentSequence (UniformCone X) := by
  let x₀ : X := Classical.arbitrary X
  let f : ℕ → UniformCone X := fun n ↦
    UniformCone.of (x₀, ⟨1 / ((n : ℝ) + 1), by positivity, by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩)
  refine ⟨⟨f, UniformCone.apex, ?_, ?_⟩⟩
  · intro m n hmn
    have hval : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg UniformCone.height hmn
    rw [one_div, one_div] at hval
    have hcast : (m : ℝ) = (n : ℝ) := by linarith [inv_injective hval]
    exact Nat.cast_injective hcast
  · rw [tendsto_nhds]
    intro U hUo haU
    obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds haU)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.2 ⟨N, fun n hn ↦ hstrip ?_⟩
    change (1 : ℝ) / ((n : ℝ) + 1) < ε
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact lt_of_le_of_lt hle hN

/-- `UniformCone X` contains a copy of `βℕ` if and only if `X` does. -/
theorem uniformCone_containsBetaNat_iff :
    ContainsBetaNat (UniformCone X) ↔ ContainsBetaNat X := by
  constructor
  · intro hC
    obtain ⟨e, he⟩ := hC.out
    let K : ℕ → Set (Ultrafilter ℕ) := fun k ↦
      {u : Ultrafilter ℕ | 1 / ((k : ℝ) + 1) ≤ UniformCone.height (e u)}
    have hKclosed : ∀ k, IsClosed (K k) := fun k ↦
      isClosed_le continuous_const (UniformCone.continuous_height.comp he.continuous)
    have hex_inf : ∃ k : ℕ, (K k).Infinite := by
      by_contra hall
      push Not at hall
      have hfin_apex : (e ⁻¹' {UniformCone.apex}).Countable :=
        (countable_singleton UniformCone.apex).preimage he.injective
      have huniv : (Set.univ : Set (Ultrafilter ℕ)) ⊆
          (e ⁻¹' {UniformCone.apex}) ∪ ⋃ k : ℕ, K k := by
        intro u _
        cases hval : e u with
        | none => exact Or.inl hval
        | some p =>
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt p.2.property.1
          exact Or.inr (mem_iUnion.2 ⟨k, by
            change 1 / ((k : ℝ) + 1) ≤ UniformCone.height (e u)
            rw [hval]
            exact hk.le⟩)
      have hc : (Set.univ : Set (Ultrafilter ℕ)).Countable :=
        (hfin_apex.union (countable_iUnion fun k ↦ (hall k).countable)).mono huniv
      exact not_countable_ultrafilter_nat (countable_univ_iff.1 hc)
    obtain ⟨k, hk_inf⟩ := hex_inf
    obtain ⟨g, hg⟩ :=
      StoneCechNaturals.exists_closedEmbedding_of_infinite_isClosed hk_inf (hKclosed k)
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hsub : ∀ u : Ultrafilter ℕ,
        e (g u).val ∈ range (UniformCone.slabMap (X := X) δ hδ) := fun u ↦ by
      rw [UniformCone.range_slabMap]
      exact (g u).property
    choose f hf using hsub
    have hf_emb : IsEmbedding f := by
      have hcomp : UniformCone.slabMap (X := X) δ hδ ∘ f = e ∘ Subtype.val ∘ g := funext hf
      have hcomp_emb : IsEmbedding (UniformCone.slabMap (X := X) δ hδ ∘ f) := by
        rw [hcomp]
        exact he.comp (IsEmbedding.subtypeVal.comp hg.isEmbedding)
      exact (UniformCone.isEmbedding_slabMap δ hδ).of_comp_iff.1 hcomp_emb
    have hIcc_comp : CompactSpace (Icc δ 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    have : ContainsBetaNat (X × Icc δ 1) := ⟨⟨f, hf_emb⟩⟩
    exact containsBetaNat_of_prod_seqCompact_right (B := Icc δ 1)
  · intro hX
    obtain ⟨e, he⟩ := hX.out
    exact ⟨⟨UniformCone.base ∘ e, UniformCone.isEmbedding_base.comp he⟩⟩

/-- The uniform-height cone over any dyadic space is dyadic. -/
theorem uniformCone_dyadic [hX : DyadicSpace X] : DyadicSpace (UniformCone X) := by
  have : CompactSpace X := dyadic_compact
  have : T2Space X := dyadic_t2
  rcases isEmpty_or_nonempty X with _ | _
  · have : Subsingleton (UniformCone X) := ⟨fun a b ↦ by
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some p => exact isEmptyElim p.1
      | some p => exact isEmptyElim p.1⟩
    exact finite_t2_dyadic
  · have : DyadicSpace unitInterval := compact_metrizable_dyadic
    have hprod : DyadicSpace (X × unitInterval) := dyadicSpace_prod
    have hComp : CompactSpace (UniformCone X) := UniformCone.compactSpace_iff.2 inferInstance
    obtain ⟨_, _, hemp | ⟨ι, f, hf_cont, hf_surj⟩⟩ := hprod.out
    · exact False.elim (hemp.false (Classical.arbitrary X, 0))
    · exact ⟨⟨hComp, inferInstance, Or.inr ⟨ι, UniformCone.collapse ∘ f,
        UniformCone.continuous_collapse.comp hf_cont,
        UniformCone.surjective_collapse.comp hf_surj⟩⟩⟩

/-- Shared cone-embedding construction into `Option Γ → ℝ` used for both Eberlein and Corson
compactness. -/
private def coneEmbed {Γ : Type u} (e : X → (Γ → ℝ)) : UniformCone X → (Option Γ → ℝ)
  | none, _ => 0
  | some p, none => p.2.val
  | some p, some γ => p.2.val * squashReal (e p.1 γ)

private theorem isEmbedding_coneEmbed [CompactSpace X] {Γ : Type u}
    {e : X → (Γ → ℝ)} (he : IsEmbedding e) : IsEmbedding (coneEmbed e) := by
  have : CompactSpace (UniformCone X) := UniformCone.compactSpace_iff.2 inferInstance
  have hE_cont : Continuous (coneEmbed e) := by
    refine continuous_pi fun k ↦ ?_
    cases k with
    | none =>
      convert UniformCone.continuous_height (X := X) using 1
      funext z
      cases z <;> rfl
    | some γ =>
      rw [continuous_iff_continuousAt]
      intro z
      cases z with
      | none =>
        change ContinuousAt (fun w : UniformCone X ↦ coneEmbed e w (some γ)) UniformCone.apex
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [UniformCone.strip_mem_nhds (X := X) hε] with w hw
        cases w with
        | none => simpa [coneEmbed, UniformCone.apex] using hε
        | some p =>
          change dist (p.2.val * squashReal (e p.1 γ)) 0 < ε
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos p.2.property.1]
          exact lt_of_le_of_lt
            (mul_le_of_le_one_right p.2.property.1.le (abs_squashReal_le_one _)) hw
      | some p =>
        change ContinuousAt (fun w : UniformCone X ↦ coneEmbed e w (some γ)) (UniformCone.of p)
        have hpos : Continuous (fun q : X × ConeHeight ↦ q.2.val * squashReal (e q.1 γ)) :=
          (continuous_subtype_val.comp continuous_snd).mul
            (continuous_squashReal.comp ((continuous_apply γ).comp
              (he.continuous.comp continuous_fst)))
        exact (UniformCone.isOpenEmbedding_of.continuousAt_iff (x := p)).1 hpos.continuousAt
  have hE_inj : Injective (coneEmbed e) := by
    intro z₁ z₂ h
    have hh : UniformCone.height z₁ = UniformCone.height z₂ := by
      have h0 := congrFun h none
      cases z₁ <;> cases z₂ <;> exact h0
    cases z₁ with
    | none =>
      cases z₂ with
      | none => rfl
      | some q => exact False.elim (ne_of_lt q.2.property.1 hh)
    | some p =>
      cases z₂ with
      | none => exact False.elim (ne_of_gt p.2.property.1 hh)
      | some q =>
        have hval : p.2.val = q.2.val := hh
        have hteq : p.2 = q.2 := Subtype.ext hval
        have hxeq : p.1 = q.1 := he.injective (funext fun γ ↦ by
          have hγ : p.2.val * squashReal (e p.1 γ) = q.2.val * squashReal (e q.1 γ) :=
            congrFun h (some γ)
          rw [← hval] at hγ
          exact squashReal_injective (mul_left_cancel₀ p.2.property.1.ne' hγ))
        exact congrArg UniformCone.of (Prod.ext hxeq hteq)
  exact (hE_cont.isClosedEmbedding hE_inj).isEmbedding

/-- `UniformCone X` is Eberlein compact if and only if `X` is Eberlein compact. -/
theorem uniformCone_eberleinCompact_iff :
    EberleinCompactSpace (UniformCone X) ↔ EberleinCompactSpace X := by
  constructor
  · intro _
    exact eberleinCompactSpace_of_isClosedEmbedding UniformCone.isClosedEmbedding_base
  · intro hX
    obtain ⟨hCX, hT2X, Γ, e, he, hc0⟩ := hX.out
    have : CompactSpace X := hCX
    have : T2Space X := hT2X
    have : CompactSpace (UniformCone X) := UniformCone.compactSpace_iff.2 hCX
    refine ⟨⟨inferInstance, inferInstance, Option Γ, coneEmbed e, isEmbedding_coneEmbed he, ?_⟩⟩
    intro z ε hε
    cases z with
    | none =>
      have hEq : {k : Option Γ | ε ≤ |coneEmbed e none k|} = ∅ := by
        ext k
        simp only [coneEmbed, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact hε
      rw [hEq]
      exact finite_empty
    | some p =>
      refine (((hc0 p.1 ε hε).image some).insert none).subset ?_
      rintro (_ | γ) hk
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨γ, ?_, rfl⟩
        change ε ≤ |p.2.val * squashReal (e p.1 γ)| at hk
        rw [abs_mul, abs_of_pos p.2.property.1] at hk
        have h1 : p.2.val * |squashReal (e p.1 γ)| ≤ 1 * |e p.1 γ| :=
          mul_le_mul p.2.property.2 (abs_squashReal_le_abs _) (abs_nonneg _) zero_le_one
        change ε ≤ |e p.1 γ|
        linarith

/-- `UniformCone X` is Corson compact if and only if `X` is Corson compact. -/
theorem uniformCone_corsonCompact_iff :
    CorsonCompactSpace (UniformCone X) ↔ CorsonCompactSpace X := by
  constructor
  · intro _
    exact corsonCompactSpace_of_isClosedEmbedding UniformCone.isClosedEmbedding_base
  · intro hX
    obtain ⟨hCX, hT2X, Γ, e, he, hsupp⟩ := hX.out
    have : CompactSpace X := hCX
    have : T2Space X := hT2X
    have : CompactSpace (UniformCone X) := UniformCone.compactSpace_iff.2 hCX
    refine ⟨⟨inferInstance, inferInstance, Option Γ, coneEmbed e, isEmbedding_coneEmbed he, ?_⟩⟩
    intro z
    cases z with
    | none =>
      have hEq : {k : Option Γ | coneEmbed e none k ≠ 0} = ∅ := by ext k; simp [coneEmbed]
      rw [hEq]
      exact countable_empty
    | some p =>
      refine (((hsupp p.1).image some).insert none).mono ?_
      rintro (_ | γ) hk
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨γ, ?_, rfl⟩
        intro hzero
        apply hk
        change p.2.val * squashReal (e p.1 γ) = 0
        rw [hzero, squashReal_zero, mul_zero]

/-- If `X` is not perfectly normal, then `UniformCone X` is not completely normal (via Katětov's
theorem applied to the embedded slab `X × [1/2, 1]`). -/
theorem uniformCone_not_completelyNormal_of_not_perfectlyNormal
    (h : ¬PerfectlyNormalSpace X) : ¬CompletelyNormalSpace (UniformCone X) := fun _ ↦ by
  have : CompletelyNormalSpace (X × Icc (1 / 2 : ℝ) 1) :=
    (UniformCone.isEmbedding_slabMap (1 / 2) (by norm_num)).isInducing.completelyNormalSpace
  obtain ⟨y, y₀, hyinj, hytend⟩ := hasNontrivialConvergentSequence_Icc_half_one.out
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, y n ≠ y₀ := by
    by_cases hex : ∃ n₀, y n₀ = y₀
    · rcases hex with ⟨n₀, hn₀⟩
      exact ⟨n₀ + 1, fun n hn hEq ↦ by have := hyinj (hEq.trans hn₀.symm); omega⟩
    · push Not at hex
      exact ⟨0, fun n _ ↦ hex n⟩
  exact not_completelyNormalSpace_prod h
    (hytend.comp (tendsto_add_atTop_nat N₀)) (fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)) this

/-- The uniform-height cone over any nonempty space is not scattered. -/
theorem uniformCone_not_scattered [Nonempty X] : ¬ScatteredSpace (UniformCone X) := fun _ ↦ by
  let x₀ : X := Classical.arbitrary X
  have hinj : Injective (UniformCone.radial x₀) := fun s t h ↦ by
    have hh := congrArg UniformCone.height h
    simp only [UniformCone.height_radial] at hh
    exact Subtype.ext hh
  have : ScatteredSpace unitInterval :=
    ScatteredSpace.of_injective hinj (UniformCone.continuous_radial x₀)
  obtain ⟨t, _, U, hU, hUt⟩ :=
    ScatteredSpace.exists_isolated (s := (Set.univ : Set unitInterval)) ⟨0, trivial⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  by_cases ht : t.val ≤ 1 / 2
  · let s : unitInterval := ⟨t.val + δ, by linarith [t.property.1], by linarith⟩
    have hsU : s ∈ U := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : s.val - t.val = δ := by dsimp [s]; ring
      rw [this, abs_of_pos hδpos]; exact hδlt)
    have hst : s = t := hUt ⟨hsU, trivial⟩
    have : t.val + δ = t.val := congrArg Subtype.val hst
    linarith
  · let s : unitInterval := ⟨t.val - δ, by linarith, by linarith [t.property.2]⟩
    have hsU : s ∈ U := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : s.val - t.val = -δ := by dsimp [s]; ring
      rw [this, abs_neg, abs_of_pos hδpos]; exact hδlt)
    have hst : s = t := hUt ⟨hsU, trivial⟩
    have : t.val - δ = t.val := congrArg Subtype.val hst
    linarith

/-- The uniform-height cone over any nonempty space is not zero-dimensional. -/
theorem uniformCone_not_zeroDimensional [Nonempty X] :
    ¬ZeroDimensionalSpace (UniformCone X) := fun _ ↦ by
  let x₀ : X := Classical.arbitrary X
  have hUo : IsOpen {z : UniformCone X | UniformCone.height z < 1 / 2} :=
    isOpen_lt UniformCone.continuous_height continuous_const
  obtain ⟨C, hCclop, haC, hCU⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (show UniformCone.apex ∈ {z : UniformCone X | UniformCone.height z < 1 / 2} by
      change (0 : ℝ) < 1 / 2; norm_num) hUo
  have hCuniv : C = Set.univ := hCclop.eq_univ ⟨UniformCone.apex, haC⟩
  have hbase : UniformCone.height (UniformCone.base x₀) < 1 / 2 :=
    hCU (hCuniv.symm ▸ mem_univ (UniformCone.base x₀))
  change (1 : ℝ) < 1 / 2 at hbase
  norm_num at hbase

/-- Oscillatory continuous helper `t ↦ t * cos (π / t)` (extended by `0` at `0`). -/
private def oscReal (t : ℝ) : ℝ :=
  if t = 0 then 0 else t * Real.cos (Real.pi / t)

private theorem continuous_oscReal : Continuous oscReal := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hs
    rw [Real.dist_eq]
    by_cases hs0 : s = 0
    · simpa [oscReal, hs0] using hε
    · rw [oscReal, ite_eq_right_iff.2 (fun h ↦ (hs0 h).elim),
        oscReal, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), sub_zero, abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg s) (Real.abs_cos_le_one _)) hs
  · have hcont : ContinuousAt (fun s : ℝ ↦ s * Real.cos (Real.pi / s)) t :=
      continuousAt_id.mul (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.div continuousAt_id ht))
    refine hcont.congr ?_
    filter_upwards [(isOpen_ne (x := (0 : ℝ))).mem_nhds ht] with s hs
    exact (ite_eq_right_iff.2 fun h ↦ (hs h).elim).symm

/-- The uniform-height cone over any nonempty space is never an F-space. -/
theorem uniformCone_not_fSpace [Nonempty X] : ¬FSpace (UniformCone X) := fun hF ↦ by
  let x₀ : X := Classical.arbitrary X
  let f : C(UniformCone X, ℝ) :=
    ⟨fun z ↦ max 0 (oscReal (UniformCone.height z)),
      continuous_const.max (continuous_oscReal.comp UniformCone.continuous_height)⟩
  let g : C(UniformCone X, ℝ) :=
    ⟨fun z ↦ max 0 (-oscReal (UniformCone.height z)),
      continuous_const.max ((continuous_oscReal.comp UniformCone.continuous_height).neg)⟩
  have hdisj : Disjoint {z | f z ≠ 0} {z | g z ≠ 0} := by
    rw [disjoint_left]
    intro z hfz hgz
    have hfpos : 0 < oscReal (UniformCone.height z) := by
      by_contra hle
      exact hfz (max_eq_left (not_lt.1 hle))
    have hgpos : 0 < -oscReal (UniformCone.height z) := by
      by_contra hle
      exact hgz (max_eq_left (not_lt.1 hle))
    linarith
  have hcl := hF.out f g hdisj
  have ha1 : UniformCone.apex ∈ closure {z | f z ≠ 0} := by
    rw [mem_closure_iff]
    intro U hUo haU
    obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds haU)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let m : ℕ := 2 * (n + 1)
    have hmpos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
    have hinv_le : (1 : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]
      have : (1 : ℕ) ≤ m := by dsimp [m]; omega
      exact_mod_cast this
    let z : UniformCone X := UniformCone.of (x₀, ⟨1 / (m : ℝ), by positivity, hinv_le⟩)
    have hlt : UniformCone.height z < ε := by
      change (1 : ℝ) / (m : ℝ) < ε
      have hle : (1 : ℝ) / (m : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by
          dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      exact lt_of_le_of_lt hle hn
    refine ⟨z, hstrip hlt, ?_⟩
    have hne : (1 : ℝ) / (m : ℝ) ≠ 0 := by positivity
    have hosc : oscReal (UniformCone.height z) = 1 / (m : ℝ) := by
      change oscReal (1 / (m : ℝ)) = 1 / (m : ℝ)
      rw [oscReal, ite_eq_right_iff.2 (fun h ↦ (hne h).elim), one_div, div_inv_eq_mul,
        show Real.pi * (m : ℝ) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
          dsimp [m]; push_cast; ring,
        Real.cos_nat_mul_two_pi, mul_one, ← one_div]
    have hpos : 0 < f z := by
      change 0 < max 0 (oscReal (UniformCone.height z))
      rw [hosc]
      exact lt_max_of_lt_right (by positivity)
    exact hpos.ne'
  have ha2 : UniformCone.apex ∈ closure {z | g z ≠ 0} := by
    rw [mem_closure_iff]
    intro U hUo haU
    obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds haU)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let m : ℕ := 2 * n + 1
    have hmpos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
    have hinv_le : (1 : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]
      have : (1 : ℕ) ≤ m := by dsimp [m]; omega
      exact_mod_cast this
    let z : UniformCone X := UniformCone.of (x₀, ⟨1 / (m : ℝ), by positivity, hinv_le⟩)
    have hlt : UniformCone.height z < ε := by
      change (1 : ℝ) / (m : ℝ) < ε
      have hle : (1 : ℝ) / (m : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by
          dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      exact lt_of_le_of_lt hle hn
    refine ⟨z, hstrip hlt, ?_⟩
    have hne : (1 : ℝ) / (m : ℝ) ≠ 0 := by positivity
    have hosc : oscReal (UniformCone.height z) = -(1 / (m : ℝ)) := by
      change oscReal (1 / (m : ℝ)) = -(1 / (m : ℝ))
      rw [oscReal, ite_eq_right_iff.2 (fun h ↦ (hne h).elim), one_div, div_inv_eq_mul,
        show Real.pi * (m : ℝ) = (n : ℝ) * (2 * Real.pi) + Real.pi by
          dsimp [m]; push_cast; ring,
        Real.cos_add_pi, Real.cos_nat_mul_two_pi, ← one_div]
      ring
    have hpos : 0 < g z := by
      change 0 < max 0 (-oscReal (UniformCone.height z))
      rw [hosc, neg_neg]
      exact lt_max_of_lt_right (by positivity)
    exact hpos.ne'
  exact (disjoint_left.1 hcl) ha1 ha2

/-- In a linearly orderable `UniformCone X`, two distinct basepoints cannot lie on the same side
of `apex` (since the radial arc to the outer basepoint must pass through the inner one). -/
private theorem not_same_side_of_orderTopology [LinearOrder (UniformCone X)]
    [OrderTopology (UniformCone X)] {a b : X} (hab : a ≠ b)
    (h1 : (UniformCone.base a < UniformCone.base b ∧ UniformCone.base b < UniformCone.apex) ∨
      (UniformCone.apex < UniformCone.base b ∧ UniformCone.base b < UniformCone.base a)) :
    False := by
  have hT : IsPreconnected (range (UniformCone.radial a)) :=
    isPreconnected_range (UniformCone.continuous_radial a)
  have hmem : UniformCone.base b ∈ range (UniformCone.radial a) := by
    by_contra hnot
    have hcov :
        range (UniformCone.radial a) ⊆ Iio (UniformCone.base b) ∪ Ioi (UniformCone.base b) :=
      fun z hz ↦ (ne_of_mem_of_not_mem hz hnot).lt_or_gt
    have ha_mem : UniformCone.base a ∈ range (UniformCone.radial a) := ⟨1, UniformCone.radial_one a⟩
    have hap_mem : UniformCone.apex ∈ range (UniformCone.radial a) := ⟨0, UniformCone.radial_zero a⟩
    have hne1 : (range (UniformCone.radial a) ∩ Iio (UniformCone.base b)).Nonempty := by
      rcases h1 with ⟨hlt, _⟩ | ⟨hlt, _⟩
      · exact ⟨UniformCone.base a, ha_mem, hlt⟩
      · exact ⟨UniformCone.apex, hap_mem, hlt⟩
    have hne2 : (range (UniformCone.radial a) ∩ Ioi (UniformCone.base b)).Nonempty := by
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hlt⟩
      · exact ⟨UniformCone.apex, hap_mem, hlt⟩
      · exact ⟨UniformCone.base a, ha_mem, hlt⟩
    obtain ⟨z, _, hz1, hz2⟩ := hT _ _ isOpen_Iio isOpen_Ioi hcov hne1 hne2
    exact lt_asymm hz1 hz2
  obtain ⟨t, ht⟩ := hmem
  have ht1 : t = 1 := Subtype.ext (by
    have hh := congrArg UniformCone.height ht
    simp only [UniformCone.height_radial, UniformCone.base, UniformCone.height_of] at hh
    exact hh)
  subst ht1
  rw [UniformCone.radial_one] at ht
  exact hab (UniformCone.isEmbedding_base.injective ht)

/-- The uniform-height cone over an infinite space is never linearly orderable (it contains a
triod of three spokes meeting at the apex). -/
theorem uniformCone_not_linearlyOrderable_of_not_finite (hinf : ¬Finite X) :
    ¬∃ o : LinearOrder (UniformCone X), @OrderTopology (UniformCone X) _ o.toPreorder := by
  classical
  rintro ⟨o, hOrd⟩
  let _ : LinearOrder (UniformCone X) := o
  have : OrderTopology (UniformCone X) := hOrd
  have : Infinite X := not_finite_iff_infinite.1 hinf
  obtain ⟨x₁⟩ := (inferInstance : Nonempty X)
  obtain ⟨x₂, hx₂₁⟩ := exists_ne x₁
  have hne3 : ({x₁, x₂}ᶜ : Set X).Nonempty :=
    (infinite_univ.sdiff ((finite_singleton x₁).union (finite_singleton x₂))).nonempty.mono
      fun x hx ↦ by
        simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_singleton_iff, not_or] at hx
        simpa [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using hx
  obtain ⟨x₃, hx₃⟩ := hne3
  have hx₃₁ : x₃ ≠ x₁ := fun h ↦ hx₃ (Or.inl h)
  have hx₃₂ : x₃ ≠ x₂ := fun h ↦ hx₃ (Or.inr h)
  have hne_apex : ∀ x : X, UniformCone.base x < UniformCone.apex ∨
      UniformCone.apex < UniformCone.base x := fun x ↦
    (UniformCone.of_ne_apex _).lt_or_gt
  have hpair : ∀ {a b : X}, a ≠ b →
      ¬((UniformCone.base a < UniformCone.apex ∧ UniformCone.base b < UniformCone.apex) ∨
        (UniformCone.apex < UniformCone.base a ∧ UniformCone.apex < UniformCone.base b)) := by
    intro a b hab hside
    have hbne : UniformCone.base a ≠ UniformCone.base b :=
      fun h ↦ hab (UniformCone.isEmbedding_base.injective h)
    rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hbne.lt_or_gt with hlt | hgt
      · exact not_same_side_of_orderTopology hab (Or.inl ⟨hlt, hb⟩)
      · exact not_same_side_of_orderTopology hab.symm (Or.inl ⟨hgt, ha⟩)
    · rcases hbne.lt_or_gt with hlt | hgt
      · exact not_same_side_of_orderTopology hab.symm (Or.inr ⟨ha, hlt⟩)
      · exact not_same_side_of_orderTopology hab (Or.inr ⟨hb, hgt⟩)
  rcases hne_apex x₁ with h1 | h1 <;> rcases hne_apex x₂ with h2 | h2 <;>
      rcases hne_apex x₃ with h3 | h3
  · exact hpair hx₂₁.symm (Or.inl ⟨h1, h2⟩)
  · exact hpair hx₂₁.symm (Or.inl ⟨h1, h2⟩)
  · exact hpair hx₃₁.symm (Or.inl ⟨h1, h3⟩)
  · exact hpair hx₃₂.symm (Or.inr ⟨h2, h3⟩)
  · exact hpair hx₃₂.symm (Or.inl ⟨h2, h3⟩)
  · exact hpair hx₃₁.symm (Or.inr ⟨h1, h3⟩)
  · exact hpair hx₂₁.symm (Or.inr ⟨h1, h2⟩)
  · exact hpair hx₂₁.symm (Or.inr ⟨h1, h2⟩)

end UniformConeTransfers

/-! ### Section D: Compact Hausdorff `ClosedPointWedge X Y` (`wedge`) transfers -/

section WedgeTransfers

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

section WedgeAtHelpers

variable {x₀ : X} {y₀ : Y}

private def wedgeAtMemGlueToFun {S : Set (WedgeAt X Y x₀ y₀)} (hglue : WedgeAt.glue ∈ S) :
    S → WedgeAt (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
      (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
      ⟨x₀, by simpa using hglue⟩ ⟨y₀, by simpa using hglue⟩
  | ⟨WedgeAt.glue, _⟩ => WedgeAt.glue
  | ⟨WedgeAt.left x, hw⟩ => WedgeAt.left ⟨⟨x.val, by
      change WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x.val ∈ S
      rwa [WedgeAt.inl_of_ne x.property]⟩, fun hEq ↦ x.property (congrArg Subtype.val hEq)⟩
  | ⟨WedgeAt.right y, hw⟩ => WedgeAt.right ⟨⟨y.val, by
      change WedgeAt.inr (x₀ := x₀) (y₀ := y₀) y.val ∈ S
      rwa [WedgeAt.inr_of_ne y.property]⟩, fun hEq ↦ y.property (congrArg Subtype.val hEq)⟩

private def wedgeAtMemGlueInvFun {S : Set (WedgeAt X Y x₀ y₀)} (hglue : WedgeAt.glue ∈ S) :
    WedgeAt (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
      (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
      ⟨x₀, by simpa using hglue⟩ ⟨y₀, by simpa using hglue⟩ → S
  | WedgeAt.glue => ⟨WedgeAt.glue, hglue⟩
  | WedgeAt.left x => ⟨WedgeAt.left ⟨x.val.val, fun hEq ↦ x.property (Subtype.ext hEq)⟩, by
      have hne : x.val.val ≠ x₀ := fun hEq ↦ x.property (Subtype.ext hEq)
      have hx : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x.val.val ∈ S := x.val.property
      rwa [WedgeAt.inl_of_ne hne] at hx⟩
  | WedgeAt.right y => ⟨WedgeAt.right ⟨y.val.val, fun hEq ↦ y.property (Subtype.ext hEq)⟩, by
      have hne : y.val.val ≠ y₀ := fun hEq ↦ y.property (Subtype.ext hEq)
      have hy : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) y.val.val ∈ S := y.val.property
      rwa [WedgeAt.inr_of_ne hne] at hy⟩

/-- Subspace of `WedgeAt X Y x₀ y₀` containing `glue` is homeomorphic to the wedge of its
traces. -/
private def wedgeAtSubtypeMemGlueHomeomorph (S : Set (WedgeAt X Y x₀ y₀))
    (hglue : WedgeAt.glue ∈ S) :
    S ≃ₜ WedgeAt (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
      (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
      ⟨x₀, by simpa using hglue⟩ ⟨y₀, by simpa using hglue⟩ where
  toFun := wedgeAtMemGlueToFun hglue
  invFun := wedgeAtMemGlueInvFun hglue
  left_inv z := by
    rcases z with ⟨w, hw⟩
    cases w <;> rfl
  right_inv w := by
    cases w <;> rfl
  continuous_toFun := by
    rw [continuous_def]
    intro U hUo
    rw [WedgeAt.isOpen_iff] at hUo
    obtain ⟨UX, hUXo, hUXeq⟩ := isOpen_induced_iff.1 hUo.1
    obtain ⟨UY, hUYo, hUYeq⟩ := isOpen_induced_iff.1 hUo.2
    rw [isOpen_induced_iff]
    have hmemL : ∀ (x : {x : X // x ≠ x₀}),
        (WedgeAt.left x : WedgeAt X Y x₀ y₀) ∈ WedgeAt.inl '' UX ∪ WedgeAt.inr '' UY ↔
          x.val ∈ UX := fun x ↦ by
      constructor
      · rintro (⟨a, ha, hax⟩ | ⟨b, _, hbx⟩)
        · rw [← WedgeAt.inl_of_ne x.property] at hax
          exact WedgeAt.inl_injective hax ▸ ha
        · rw [← WedgeAt.inl_of_ne x.property] at hbx
          exact False.elim (x.property (WedgeAt.inl_eq_inr_iff.1 hbx.symm).1)
      · intro hx
        exact Or.inl ⟨x.val, hx, WedgeAt.inl_of_ne x.property⟩
    have hmemR : ∀ (y : {y : Y // y ≠ y₀}),
        (WedgeAt.right y : WedgeAt X Y x₀ y₀) ∈ WedgeAt.inl '' UX ∪ WedgeAt.inr '' UY ↔
          y.val ∈ UY := fun y ↦ by
      constructor
      · rintro (⟨a, _, hay⟩ | ⟨b, hb, hby⟩)
        · rw [← WedgeAt.inr_of_ne y.property] at hay
          exact False.elim (y.property (WedgeAt.inl_eq_inr_iff.1 hay).2)
        · rw [← WedgeAt.inr_of_ne y.property] at hby
          exact WedgeAt.inr_injective hby ▸ hb
      · intro hy
        exact Or.inr ⟨y.val, hy, WedgeAt.inr_of_ne y.property⟩
    have hopen : IsOpen (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' UX ∪ WedgeAt.inr '' UY) := by
      by_cases hgU : WedgeAt.glue ∈ U
      · have hx₀UX : x₀ ∈ UX := by
          have : (⟨x₀, by simpa using hglue⟩ : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S) ∈
              WedgeAt.inl ⁻¹' U := by simpa using hgU
          rw [← hUXeq] at this; exact this
        have hy₀UY : y₀ ∈ UY := by
          have : (⟨y₀, by simpa using hglue⟩ : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S) ∈
              WedgeAt.inr ⁻¹' U := by simpa using hgU
          rw [← hUYeq] at this; exact this
        exact WedgeAt.isOpen_union_image hUXo hUYo hx₀UX hy₀UY
      · have hx₀UX : x₀ ∉ UX := fun hx ↦ by
          have h := Set.ext_iff.1 hUXeq ⟨x₀, by simpa using hglue⟩
          exact hgU (by simpa using h.1 hx)
        have hy₀UY : y₀ ∉ UY := fun hy ↦ by
          have h := Set.ext_iff.1 hUYeq ⟨y₀, by simpa using hglue⟩
          exact hgU (by simpa using h.1 hy)
        exact (WedgeAt.isOpen_image_inl_of_notMem hUXo hx₀UX).union
          (WedgeAt.isOpen_image_inr_of_notMem hUYo hy₀UY)
    refine ⟨WedgeAt.inl '' UX ∪ WedgeAt.inr '' UY, hopen, ?_⟩
    ext ⟨w, hw⟩
    cases w with
    | glue =>
      simp only [mem_preimage, wedgeAtMemGlueToFun]
      constructor
      · rintro (⟨a, ha, hax⟩ | ⟨b, hb, hby⟩)
        · rw [← WedgeAt.inl_base] at hax
          have h := Set.ext_iff.1 hUXeq ⟨x₀, by simpa using hglue⟩
          simpa using h.1 (WedgeAt.inl_injective hax ▸ ha)
        · rw [← WedgeAt.inr_base] at hby
          have h := Set.ext_iff.1 hUYeq ⟨y₀, by simpa using hglue⟩
          simpa using h.1 (WedgeAt.inr_injective hby ▸ hb)
      · intro hgU
        have hx₀UX : x₀ ∈ UX := by
          have h := Set.ext_iff.1 hUXeq ⟨x₀, by simpa using hglue⟩
          exact h.2 (by simpa using hgU)
        exact Or.inl ⟨x₀, hx₀UX, WedgeAt.inl_base⟩
    | left x =>
      simp only [mem_preimage, wedgeAtMemGlueToFun]
      rw [hmemL x]
      have hxS : x.val ∈ WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S := by
        change WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x.val ∈ S
        rwa [WedgeAt.inl_of_ne x.property]
      have h := Set.ext_iff.1 hUXeq ⟨x.val, hxS⟩
      simpa [WedgeAt.inl_of_ne (show (⟨x.val, hxS⟩ : _) ≠ ⟨x₀, _⟩ from
        fun hEq ↦ x.property (congrArg Subtype.val hEq))] using h
    | right y =>
      simp only [mem_preimage, wedgeAtMemGlueToFun]
      rw [hmemR y]
      have hyS : y.val ∈ WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S := by
        change WedgeAt.inr (x₀ := x₀) (y₀ := y₀) y.val ∈ S
        rwa [WedgeAt.inr_of_ne y.property]
      have h := Set.ext_iff.1 hUYeq ⟨y.val, hyS⟩
      simpa [WedgeAt.inr_of_ne (show (⟨y.val, hyS⟩ : _) ≠ ⟨y₀, _⟩ from
        fun hEq ↦ y.property (congrArg Subtype.val hEq))] using h
  continuous_invFun := by
    rw [WedgeAt.continuous_iff]
    refine ⟨Continuous.subtype_mk ?_ _, Continuous.subtype_mk ?_ _⟩
    · convert WedgeAt.continuous_inl.comp continuous_subtype_val using 1
      ext ⟨x, hx⟩
      by_cases hx0 : x = x₀
      · subst hx0; simp [WedgeAt.inl]
      · have hne : (⟨x, hx⟩ : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S) ≠
            ⟨x₀, by simpa using hglue⟩ := fun h ↦ hx0 (congrArg Subtype.val h)
        simp [WedgeAt.inl_of_ne hne, WedgeAt.inl_of_ne hx0]
    · convert WedgeAt.continuous_inr.comp continuous_subtype_val using 1
      ext ⟨y, hy⟩
      by_cases hy0 : y = y₀
      · subst hy0; simp [WedgeAt.inr]
      · have hne : (⟨y, hy⟩ : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S) ≠
            ⟨y₀, by simpa using hglue⟩ := fun h ↦ hy0 (congrArg Subtype.val h)
        simp [WedgeAt.inr_of_ne hne, WedgeAt.inr_of_ne hy0]

private def wedgeAtNotMemGlueToFun {S : Set (WedgeAt X Y x₀ y₀)} (hglue : WedgeAt.glue ∉ S) :
    S → ((WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set X) ⊕
      (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set Y))
  | ⟨WedgeAt.glue, hw⟩ => False.elim (hglue hw)
  | ⟨WedgeAt.left x, hw⟩ => Sum.inl ⟨x.val, by
      change WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x.val ∈ S
      rwa [WedgeAt.inl_of_ne x.property]⟩
  | ⟨WedgeAt.right y, hw⟩ => Sum.inr ⟨y.val, by
      change WedgeAt.inr (x₀ := x₀) (y₀ := y₀) y.val ∈ S
      rwa [WedgeAt.inr_of_ne y.property]⟩

private def wedgeAtNotMemGlueInvFun {S : Set (WedgeAt X Y x₀ y₀)} :
    ((WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set X) ⊕
      (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set Y)) → S
  | Sum.inl x => ⟨WedgeAt.inl x.val, x.property⟩
  | Sum.inr y => ⟨WedgeAt.inr y.val, y.property⟩

/-- Subspace of `WedgeAt X Y x₀ y₀` avoiding `glue` is homeomorphic to the disjoint sum of its
traces when both basepoints are closed. -/
private def wedgeAtSubtypeNotMemGlueHomeomorph (hx₀ : IsClosed ({x₀} : Set X))
    (hy₀ : IsClosed ({y₀} : Set Y)) (S : Set (WedgeAt X Y x₀ y₀))
    (hglue : WedgeAt.glue ∉ S) :
    S ≃ₜ ((WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set X) ⊕
      (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set Y)) where
  toFun := wedgeAtNotMemGlueToFun hglue
  invFun := wedgeAtNotMemGlueInvFun
  left_inv z := by
    rcases z with ⟨w, hw⟩
    cases w with
    | glue => exact False.elim (hglue hw)
    | left x => exact Subtype.ext (WedgeAt.inl_of_ne x.property)
    | right y => exact Subtype.ext (WedgeAt.inr_of_ne y.property)
  right_inv w := by
    cases w with
    | inl x =>
      have hne : x.val ≠ x₀ := fun h ↦ hglue (by simpa [h] using x.property)
      have hsub : (⟨WedgeAt.inl x.val, x.property⟩ : S) =
          ⟨WedgeAt.left ⟨x.val, hne⟩, by
            have hx : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x.val ∈ S := x.property
            rwa [WedgeAt.inl_of_ne hne] at hx⟩ :=
        Subtype.ext (WedgeAt.inl_of_ne hne)
      change wedgeAtNotMemGlueToFun hglue ⟨WedgeAt.inl x.val, x.property⟩ = Sum.inl x
      rw [hsub]
      rfl
    | inr y =>
      have hne : y.val ≠ y₀ := fun h ↦ hglue (by simpa [h] using y.property)
      have hsub : (⟨WedgeAt.inr y.val, y.property⟩ : S) =
          ⟨WedgeAt.right ⟨y.val, hne⟩, by
            have hy : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) y.val ∈ S := y.property
            rwa [WedgeAt.inr_of_ne hne] at hy⟩ :=
        Subtype.ext (WedgeAt.inr_of_ne hne)
      change wedgeAtNotMemGlueToFun hglue ⟨WedgeAt.inr y.val, y.property⟩ = Sum.inr y
      rw [hsub]
      rfl
  continuous_toFun := by
    rw [continuous_def]
    intro U hUo
    rw [isOpen_sum_iff] at hUo
    obtain ⟨UX, hUXo, hUXeq⟩ := isOpen_induced_iff.1 hUo.1
    obtain ⟨UY, hUYo, hUYeq⟩ := isOpen_induced_iff.1 hUo.2
    rw [isOpen_induced_iff]
    refine ⟨WedgeAt.inl '' (UX \ {x₀}) ∪ WedgeAt.inr '' (UY \ {y₀}),
      (WedgeAt.isOpen_image_inl_of_notMem (hUXo.sdiff hx₀) (by simp)).union
        (WedgeAt.isOpen_image_inr_of_notMem (hUYo.sdiff hy₀) (by simp)), ?_⟩
    ext ⟨w, hw⟩
    cases w with
    | glue => exact False.elim (hglue hw)
    | left x =>
      simp only [mem_preimage, wedgeAtNotMemGlueToFun]
      have hmemL : (WedgeAt.left x : WedgeAt X Y x₀ y₀) ∈
          WedgeAt.inl '' (UX \ {x₀}) ∪ WedgeAt.inr '' (UY \ {y₀}) ↔ x.val ∈ UX := by
        constructor
        · rintro (⟨a, ha, hax⟩ | ⟨b, _, hbx⟩)
          · rw [← WedgeAt.inl_of_ne x.property] at hax
            exact (WedgeAt.inl_injective hax ▸ ha).1
          · rw [← WedgeAt.inl_of_ne x.property] at hbx
            exact False.elim (x.property (WedgeAt.inl_eq_inr_iff.1 hbx.symm).1)
        · intro hx
          exact Or.inl ⟨x.val, ⟨hx, x.property⟩, WedgeAt.inl_of_ne x.property⟩
      rw [hmemL]
      have hxS : x.val ∈ WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S := by
        change WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x.val ∈ S
        rwa [WedgeAt.inl_of_ne x.property]
      exact Set.ext_iff.1 hUXeq ⟨x.val, hxS⟩
    | right y =>
      simp only [mem_preimage, wedgeAtNotMemGlueToFun]
      have hmemR : (WedgeAt.right y : WedgeAt X Y x₀ y₀) ∈
          WedgeAt.inl '' (UX \ {x₀}) ∪ WedgeAt.inr '' (UY \ {y₀}) ↔ y.val ∈ UY := by
        constructor
        · rintro (⟨a, _, hay⟩ | ⟨b, hb, hby⟩)
          · rw [← WedgeAt.inr_of_ne y.property] at hay
            exact False.elim (y.property (WedgeAt.inl_eq_inr_iff.1 hay).2)
          · rw [← WedgeAt.inr_of_ne y.property] at hby
            exact (WedgeAt.inr_injective hby ▸ hb).1
        · intro hy
          exact Or.inr ⟨y.val, ⟨hy, y.property⟩, WedgeAt.inr_of_ne y.property⟩
      rw [hmemR]
      have hyS : y.val ∈ WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S := by
        change WedgeAt.inr (x₀ := x₀) (y₀ := y₀) y.val ∈ S
        rwa [WedgeAt.inr_of_ne y.property]
      exact Set.ext_iff.1 hUYeq ⟨y.val, hyS⟩
  continuous_invFun := continuous_sum_dom.2
    ⟨Continuous.subtype_mk (WedgeAt.continuous_inl.comp continuous_subtype_val) _,
      Continuous.subtype_mk (WedgeAt.continuous_inr.comp continuous_subtype_val) _⟩

/-- Closure in `WedgeAt X Y x₀ y₀` splits as the union of closures inside the two closed
summands. -/
private theorem wedgeAt_closure_eq (hx₀ : IsClosed ({x₀} : Set X))
    (hy₀ : IsClosed ({y₀} : Set Y)) (A : Set (WedgeAt X Y x₀ y₀)) :
    closure A =
      WedgeAt.inl '' closure (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' A) ∪
        WedgeAt.inr '' closure (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' A) := by
  have hA : A = WedgeAt.inl '' (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' A) ∪
      WedgeAt.inr '' (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' A) := by
    ext z
    cases z with
    | glue =>
      simp only [mem_union, mem_image, mem_preimage]
      constructor
      · intro h; exact Or.inl ⟨x₀, by simpa using h, WedgeAt.inl_base⟩
      · rintro (⟨a, ha, hax⟩ | ⟨b, hb, hby⟩)
        · rw [← hax]; exact ha
        · rw [← hby]; exact hb
    | left x =>
      simp only [mem_union, mem_image, mem_preimage]
      constructor
      · intro h
        exact Or.inl ⟨x.val, by simpa [WedgeAt.inl_of_ne x.property] using h,
          WedgeAt.inl_of_ne x.property⟩
      · rintro (⟨a, ha, hax⟩ | ⟨b, hb, hby⟩)
        · rw [← hax]; exact ha
        · rw [← hby]; exact hb
    | right y =>
      simp only [mem_union, mem_image, mem_preimage]
      constructor
      · intro h
        exact Or.inr ⟨y.val, by simpa [WedgeAt.inr_of_ne y.property] using h,
          WedgeAt.inr_of_ne y.property⟩
      · rintro (⟨a, ha, hax⟩ | ⟨b, hb, hby⟩)
        · rw [← hax]; exact ha
        · rw [← hby]; exact hb
  conv_lhs => rw [hA]
  rw [closure_union, WedgeAt.closure_image_inl hy₀, WedgeAt.closure_image_inr hx₀]

/-- Shared wedge-embedding construction into `(ΓX ⊕ ΓY) → ℝ` translating basepoints to `0`. -/
private def wedgeEmbed {ΓX : Type u} {ΓY : Type v} (eX : X → (ΓX → ℝ)) (eY : Y → (ΓY → ℝ)) :
    WedgeAt X Y x₀ y₀ → ((ΓX ⊕ ΓY) → ℝ) :=
  WedgeAt.paste
    (fun x k ↦ match k with | Sum.inl γ => eX x γ - eX x₀ γ | Sum.inr _ => 0)
    (fun y k ↦ match k with | Sum.inl _ => 0 | Sum.inr γ => eY y γ - eY y₀ γ)

private theorem isEmbedding_wedgeEmbed [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y))
    {ΓX : Type u} {ΓY : Type v} {eX : X → (ΓX → ℝ)} {eY : Y → (ΓY → ℝ)}
    (heX : IsEmbedding eX) (heY : IsEmbedding eY) :
    IsEmbedding (wedgeEmbed (x₀ := x₀) (y₀ := y₀) eX eY) := by
  have : CompactSpace (WedgeAt X Y x₀ y₀) :=
    WedgeAt.compactSpace_iff.2 ⟨inferInstance, inferInstance⟩
  have : T2Space (WedgeAt X Y x₀ y₀) :=
    (WedgeAt.t2Space_iff hx₀ hy₀).2 ⟨inferInstance, inferInstance⟩
  let fX : X → (ΓX ⊕ ΓY → ℝ) := fun x k ↦ match k with
    | Sum.inl γ => eX x γ - eX x₀ γ
    | Sum.inr _ => 0
  let fY : Y → (ΓX ⊕ ΓY → ℝ) := fun y k ↦ match k with
    | Sum.inl _ => 0
    | Sum.inr γ => eY y γ - eY y₀ γ
  have hfX_cont : Continuous fX := continuous_pi fun k ↦ by
    cases k with
    | inl γ => exact ((continuous_apply γ).comp heX.continuous).sub continuous_const
    | inr _ => exact continuous_const
  have hfY_cont : Continuous fY := continuous_pi fun k ↦ by
    cases k with
    | inl _ => exact continuous_const
    | inr γ => exact ((continuous_apply γ).comp heY.continuous).sub continuous_const
  have hbase_eq : fX x₀ = fY y₀ := by
    funext k
    cases k with
    | inl γ => change eX x₀ γ - eX x₀ γ = 0; exact sub_self _
    | inr γ => change 0 = eY y₀ γ - eY y₀ γ; exact (sub_self _).symm
  have hE_cont : Continuous (wedgeEmbed (x₀ := x₀) (y₀ := y₀) eX eY) :=
    WedgeAt.continuous_paste hfX_cont hfY_cont hbase_eq
  have hE_inj : Injective (wedgeEmbed (x₀ := x₀) (y₀ := y₀) eX eY) := by
    intro z₁ z₂ h
    have h1 : ∀ a b : X, fX a = fX b → a = b := fun a b hab ↦
      heX.injective (funext fun γ ↦ sub_left_inj.1 (congrFun hab (Sum.inl γ)))
    have h2 : ∀ a b : Y, fY a = fY b → a = b := fun a b hab ↦
      heY.injective (funext fun γ ↦ sub_left_inj.1 (congrFun hab (Sum.inr γ)))
    have hL : ∀ x : X, wedgeEmbed (x₀ := x₀) (y₀ := y₀) eX eY (WedgeAt.inl x) = fX x :=
      WedgeAt.paste_inl fX fY
    have hR : ∀ y : Y, wedgeEmbed (x₀ := x₀) (y₀ := y₀) eX eY (WedgeAt.inr y) = fY y :=
      WedgeAt.paste_inr fX fY hbase_eq
    have hz₁ : z₁ ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
      WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ z₁
    have hz₂ : z₂ ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
      WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ z₂
    rcases hz₁ with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hz₂ with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hL, hL] at h; rw [h1 a b h]
    · rw [hL, hR] at h
      have ha : a = x₀ := h1 a x₀ (funext fun k ↦ by
        cases k with
        | inl γ => simpa [fX, fY] using congrFun h (Sum.inl γ)
        | inr _ => rfl)
      have hb : b = y₀ := h2 b y₀ (funext fun k ↦ by
        cases k with
        | inl _ => rfl
        | inr γ => simpa [fX, fY] using (congrFun h (Sum.inr γ)).symm)
      rw [ha, hb, WedgeAt.inl_base, WedgeAt.inr_base]
    · rw [hR, hL] at h
      have hb : b = x₀ := h1 b x₀ (funext fun k ↦ by
        cases k with
        | inl γ => simpa [fX, fY] using (congrFun h (Sum.inl γ)).symm
        | inr _ => rfl)
      have ha : a = y₀ := h2 a y₀ (funext fun k ↦ by
        cases k with
        | inl _ => rfl
        | inr γ => simpa [fX, fY] using congrFun h (Sum.inr γ))
      rw [ha, hb, WedgeAt.inl_base, WedgeAt.inr_base]
    · rw [hR, hR] at h; rw [h2 a b h]
  exact (hE_cont.isClosedEmbedding hE_inj).isEmbedding

end WedgeAtHelpers

variable [hX : HasClosedPoint X] [hY : HasClosedPoint Y]

/-- `#(ClosedPointWedge X Y) ≤ 𝔠 ↔ #X ≤ 𝔠 ∧ #Y ≤ 𝔠`. -/
theorem wedge_cardinalityAtMostContinuum_iff :
    #(ClosedPointWedge X Y) ≤ 𝔠 ↔ #X ≤ 𝔠 ∧ #Y ≤ 𝔠 := by
  rw [cardinalityAtMostContinuum_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  constructor
  · intro h
    have h1 : Cardinal.lift.{max u v, u} #X ≤
        Cardinal.lift.{u, max u v} #(WedgeAt X Y x₀ y₀) :=
      Cardinal.lift_mk_le'.2 ⟨⟨WedgeAt.inl, WedgeAt.inl_injective⟩⟩
    have h2 : Cardinal.lift.{max u v, v} #Y ≤
        Cardinal.lift.{v, max u v} #(WedgeAt X Y x₀ y₀) :=
      Cardinal.lift_mk_le'.2 ⟨⟨WedgeAt.inr, WedgeAt.inr_injective⟩⟩
    have hXle : Cardinal.lift.{max u v, u} #X ≤
        Cardinal.lift.{max u v, u} (𝔠 : Cardinal.{u}) := by
      simpa only [Cardinal.lift_continuum] using
        h1.trans (by simpa only [Cardinal.lift_continuum] using Cardinal.lift_le.{u, max u v}.2 h)
    have hYle : Cardinal.lift.{max u v, v} #Y ≤
        Cardinal.lift.{max u v, v} (𝔠 : Cardinal.{v}) := by
      simpa only [Cardinal.lift_continuum] using
        h2.trans (by simpa only [Cardinal.lift_continuum] using Cardinal.lift_le.{v, max u v}.2 h)
    exact ⟨Cardinal.lift_le.{max u v, u}.1 hXle, Cardinal.lift_le.{max u v, v}.1 hYle⟩
  · rintro ⟨hXc, hYc⟩
    have hsurj : Surjective (Sum.elim (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) WedgeAt.inr) := by
      intro z
      have hz : z ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
        WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ z
      rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr y, rfl⟩
    exact (Cardinal.mk_le_of_surjective hsurj).trans
      (cardinalityAtMostContinuum_sum_iff.2 ⟨hXc, hYc⟩)

/-- A closed-point wedge has weight at most `𝔠` if and only if both summands do. -/
theorem wedge_weightAtMostContinuum_iff :
    WeightAtMostContinuum (ClosedPointWedge X Y) ↔
      WeightAtMostContinuum X ∧ WeightAtMostContinuum Y := by
  rw [Homeomorph.weightAtMostContinuum_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro _
    exact ⟨weightAtMostContinuum_of_isInducing
        (WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀).isInducing,
      weightAtMostContinuum_of_isInducing
        (WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀).isInducing⟩
  · rintro ⟨hWX, hWY⟩
    obtain ⟨BX, hBX, hBXc⟩ := hWX.out
    obtain ⟨BY, hBY, hBYc⟩ := hWY.out
    let B₁ : Set (Set (WedgeAt X Y x₀ y₀)) := (fun U ↦ WedgeAt.inl '' (U \ {x₀})) '' BX
    let B₂ : Set (Set (WedgeAt X Y x₀ y₀)) := (fun V ↦ WedgeAt.inr '' (V \ {y₀})) '' BY
    let B₃ : Set (Set (WedgeAt X Y x₀ y₀)) :=
      (fun p : Set X × Set Y ↦ WedgeAt.inl '' p.1 ∪ WedgeAt.inr '' p.2) ''
        ({U ∈ BX | x₀ ∈ U} ×ˢ {V ∈ BY | y₀ ∈ V})
    refine ⟨⟨(B₁ ∪ B₂) ∪ B₃, ?_, ?_⟩⟩
    · refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun z W hzW hWo ↦ ?_
      · rintro _ ((⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨⟨U, V⟩, ⟨⟨hU, hx₀U⟩, ⟨hV, hy₀V⟩⟩, rfl⟩)
        · exact WedgeAt.isOpen_image_inl_of_notMem ((hBX.isOpen hU).sdiff hx₀) (by simp)
        · exact WedgeAt.isOpen_image_inr_of_notMem ((hBY.isOpen hV).sdiff hy₀) (by simp)
        · exact WedgeAt.isOpen_union_image (hBX.isOpen hU) (hBY.isOpen hV) hx₀U hy₀V
      · cases z with
        | glue =>
          obtain ⟨U, hU, hx₀U, hUW⟩ := hBX.exists_subset_of_mem_open
            (show x₀ ∈ WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' W by simpa using hzW) hWo.1
          obtain ⟨V, hV, hy₀V, hVW⟩ := hBY.exists_subset_of_mem_open
            (show y₀ ∈ WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' W by simpa using hzW) hWo.2
          exact ⟨WedgeAt.inl '' U ∪ WedgeAt.inr '' V,
            Or.inr ⟨(U, V), ⟨⟨hU, hx₀U⟩, ⟨hV, hy₀V⟩⟩, rfl⟩,
            Or.inl ⟨x₀, hx₀U, WedgeAt.inl_base⟩,
            union_subset (image_subset_iff.2 hUW) (image_subset_iff.2 hVW)⟩
        | left x =>
          have hxO : x.val ∈ WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' W \ {x₀} :=
            ⟨by simpa [WedgeAt.inl_of_ne x.property] using hzW, x.property⟩
          obtain ⟨U, hU, hxU, hUW⟩ := hBX.exists_subset_of_mem_open hxO (hWo.1.sdiff hx₀)
          exact ⟨WedgeAt.inl '' (U \ {x₀}), Or.inl (Or.inl ⟨U, hU, rfl⟩),
            ⟨x.val, ⟨hxU, x.property⟩, WedgeAt.inl_of_ne x.property⟩,
            image_subset_iff.2 (sdiff_subset.trans (hUW.trans sdiff_subset))⟩
        | right y =>
          have hyO : y.val ∈ WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' W \ {y₀} :=
            ⟨by simpa [WedgeAt.inr_of_ne y.property] using hzW, y.property⟩
          obtain ⟨V, hV, hyV, hVW⟩ := hBY.exists_subset_of_mem_open hyO (hWo.2.sdiff hy₀)
          exact ⟨WedgeAt.inr '' (V \ {y₀}), Or.inl (Or.inr ⟨V, hV, rfl⟩),
            ⟨y.val, ⟨hyV, y.property⟩, WedgeAt.inr_of_ne y.property⟩,
            image_subset_iff.2 (sdiff_subset.trans (hVW.trans sdiff_subset))⟩
    · have hBX' : Cardinal.lift.{max u v, u} #BX ≤ (𝔠 : Cardinal.{max u v}) := by
        simpa only [Cardinal.lift_continuum] using Cardinal.lift_le.{max u v, u}.2 hBXc
      have hBY' : Cardinal.lift.{max u v, v} #BY ≤ (𝔠 : Cardinal.{max u v}) := by
        simpa only [Cardinal.lift_continuum] using Cardinal.lift_le.{max u v, v}.2 hBYc
      have hB₁ : #B₁ ≤ (𝔠 : Cardinal.{max u v}) := by
        have hsurj : Surjective (fun U : BX ↦
            (⟨WedgeAt.inl '' (U.val \ {x₀}), ⟨U.val, U.property, rfl⟩⟩ : B₁)) := by
          rintro ⟨_, U, hU, rfl⟩; exact ⟨⟨U, hU⟩, rfl⟩
        have h1 : Cardinal.lift.{u, max u v} #B₁ ≤ Cardinal.lift.{max u v, u} #BX :=
          Cardinal.lift_mk_le'.2 ⟨⟨surjInv hsurj, injective_surjInv hsurj⟩⟩
        rw [Cardinal.lift_id'] at h1
        exact h1.trans hBX'
      have hB₂ : #B₂ ≤ (𝔠 : Cardinal.{max u v}) := by
        have hsurj : Surjective (fun V : BY ↦
            (⟨WedgeAt.inr '' (V.val \ {y₀}), ⟨V.val, V.property, rfl⟩⟩ : B₂)) := by
          rintro ⟨_, V, hV, rfl⟩; exact ⟨⟨V, hV⟩, rfl⟩
        have h1 : Cardinal.lift.{v, max u v} #B₂ ≤ Cardinal.lift.{max u v, v} #BY :=
          Cardinal.lift_mk_le'.2 ⟨⟨surjInv hsurj, injective_surjInv hsurj⟩⟩
        rw [Cardinal.lift_id'] at h1
        exact h1.trans hBY'
      have hB₃ : #B₃ ≤ (𝔠 : Cardinal.{max u v}) := by
        have hsub1 : #{U ∈ BX | x₀ ∈ U} ≤ #BX := Cardinal.mk_le_mk_of_subset (sep_subset _ _)
        have hsub2 : #{V ∈ BY | y₀ ∈ V} ≤ #BY := Cardinal.mk_le_mk_of_subset (sep_subset _ _)
        have hprod : #(↑{U ∈ BX | x₀ ∈ U} × ↑{V ∈ BY | y₀ ∈ V}) ≤ (𝔠 : Cardinal.{max u v}) := by
          rw [Cardinal.mk_prod]
          calc
            Cardinal.lift.{v, u} #{U ∈ BX | x₀ ∈ U} *
                Cardinal.lift.{u, v} #{V ∈ BY | y₀ ∈ V}
              ≤ Cardinal.lift.{v, u} (𝔠 : Cardinal.{u}) *
                Cardinal.lift.{u, v} (𝔠 : Cardinal.{v}) :=
              mul_le_mul' (Cardinal.lift_le.{v, u}.2 (hsub1.trans hBXc))
                (Cardinal.lift_le.{u, v}.2 (hsub2.trans hBYc))
            _ = 𝔠 * 𝔠 := by simp only [Cardinal.lift_continuum]
            _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
        have hsurj : Surjective (fun p : ↑{U ∈ BX | x₀ ∈ U} × ↑{V ∈ BY | y₀ ∈ V} ↦
            (⟨WedgeAt.inl '' p.1.val ∪ WedgeAt.inr '' p.2.val,
              ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩, rfl⟩⟩ : B₃)) := by
          rintro ⟨_, ⟨U, V⟩, ⟨hU, hV⟩, rfl⟩
          exact ⟨⟨⟨U, hU⟩, ⟨V, hV⟩⟩, rfl⟩
        exact (Cardinal.mk_le_of_surjective hsurj).trans hprod
      have h12 : #(B₁ ∪ B₂ : Set _) ≤ #B₁ + #B₂ := Cardinal.mk_union_le B₁ B₂
      have h123 : #((B₁ ∪ B₂) ∪ B₃ : Set _) ≤ #(B₁ ∪ B₂ : Set _) + #B₃ :=
        Cardinal.mk_union_le (B₁ ∪ B₂) B₃
      calc
        #((B₁ ∪ B₂) ∪ B₃ : Set _) ≤ #(B₁ ∪ B₂ : Set _) + #B₃ := h123
        _ ≤ (#B₁ + #B₂) + #B₃ := add_le_add h12 le_rfl
        _ ≤ (𝔠 + 𝔠) + 𝔠 := add_le_add (add_le_add hB₁ hB₂) hB₃
        _ = 𝔠 := by
          rw [Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le,
            Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le]

/-- A closed-point wedge satisfies the countable chain condition if and only if both summands
do. -/
theorem wedge_ccc_iff :
    (∀ S : Set (Set (ClosedPointWedge X Y)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
        S.PairwiseDisjoint id → S.Countable) ↔
      (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∧
      (∀ S : Set (Set Y), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
        S.Countable) := by
  classical
  rw [Homeomorph.countableChainCondition_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  constructor
  · intro hW
    refine ⟨fun S hSo hSdisj ↦ ?_, fun S hSo hSdisj ↦ ?_⟩
    · let S₀ : Set (Set X) := {s ∈ S | x₀ ∈ s}
      let S₁ : Set (Set X) := {s ∈ S | x₀ ∉ s}
      have hS₀_sub : S₀.Subsingleton := fun s₁ hs₁ s₂ hs₂ ↦ by
        by_contra hne
        exact (disjoint_left.1 (hSdisj hs₁.1 hs₂.1 hne)) hs₁.2 hs₂.2
      have hS₁c : S₁.Countable := by
        let T : Set (Set (WedgeAt X Y x₀ y₀)) := (fun s ↦ WedgeAt.inl '' s) '' S₁
        have hTc : T.Countable := by
          refine hW T ?_ ?_
          · rintro _ ⟨s, ⟨hsS, hnx₀⟩, rfl⟩
            exact ⟨WedgeAt.isOpen_image_inl_of_notMem (hSo s hsS).1 hnx₀, (hSo s hsS).2.image _⟩
          · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
            exact (disjoint_image_iff WedgeAt.inl_injective).2
              (hSdisj hs₁.1 hs₂.1 fun h ↦ hne (h ▸ rfl))
        exact MapsTo.countable_of_injOn (mapsTo_image _ S₁)
          (image_injective.2 WedgeAt.inl_injective).injOn hTc
      exact (hS₀_sub.countable.union hS₁c).mono fun s hs ↦
        if hx : x₀ ∈ s then Or.inl ⟨hs, hx⟩ else Or.inr ⟨hs, hx⟩
    · let S₀ : Set (Set Y) := {s ∈ S | y₀ ∈ s}
      let S₁ : Set (Set Y) := {s ∈ S | y₀ ∉ s}
      have hS₀_sub : S₀.Subsingleton := fun s₁ hs₁ s₂ hs₂ ↦ by
        by_contra hne
        exact (disjoint_left.1 (hSdisj hs₁.1 hs₂.1 hne)) hs₁.2 hs₂.2
      have hS₁c : S₁.Countable := by
        let T : Set (Set (WedgeAt X Y x₀ y₀)) := (fun s ↦ WedgeAt.inr '' s) '' S₁
        have hTc : T.Countable := by
          refine hW T ?_ ?_
          · rintro _ ⟨s, ⟨hsS, hny₀⟩, rfl⟩
            exact ⟨WedgeAt.isOpen_image_inr_of_notMem (hSo s hsS).1 hny₀, (hSo s hsS).2.image _⟩
          · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
            exact (disjoint_image_iff WedgeAt.inr_injective).2
              (hSdisj hs₁.1 hs₂.1 fun h ↦ hne (h ▸ rfl))
        exact MapsTo.countable_of_injOn (mapsTo_image _ S₁)
          (image_injective.2 WedgeAt.inr_injective).injOn hTc
      exact (hS₀_sub.countable.union hS₁c).mono fun s hs ↦
        if hy : y₀ ∈ s then Or.inl ⟨hs, hy⟩ else Or.inr ⟨hs, hy⟩
  · rintro ⟨hXc, hYc⟩
    have hsum := ccc_sum_iff.2 ⟨hXc, hYc⟩
    have hsurj : Surjective (Sum.elim (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) WedgeAt.inr) := by
      intro z
      have hz : z ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
        WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ z
      rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr y, rfl⟩
    exact ccc_of_continuous_surjective (WedgeAt.continuous_inl.sumElim WedgeAt.continuous_inr)
      hsurj hsum

/-- A closed-point wedge is Fréchet–Urysohn if and only if both summands are. -/
theorem wedge_frechetUrysohn_iff :
    FrechetUrysohnSpace (ClosedPointWedge X Y) ↔
      FrechetUrysohnSpace X ∧ FrechetUrysohnSpace Y := by
  rw [Homeomorph.frechetUrysohnSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro _
    exact ⟨(WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀).isInducing.frechetUrysohnSpace,
      (WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀).isInducing.frechetUrysohnSpace⟩
  · rintro ⟨_, _⟩
    refine ⟨fun A z hz ↦ ?_⟩
    rw [wedgeAt_closure_eq hx₀ hy₀] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨u, hu, hux⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _ hx
      exact ⟨WedgeAt.inl ∘ u, hu, WedgeAt.continuous_inl.continuousAt.tendsto.comp hux⟩
    · obtain ⟨v, hv, hvy⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _ hy
      exact ⟨WedgeAt.inr ∘ v, hv, WedgeAt.continuous_inr.continuousAt.tendsto.comp hvy⟩

/-- A closed-point wedge is countably tight if and only if both summands are. -/
theorem wedge_countablyTight_iff :
    CountablyTightSpace (ClosedPointWedge X Y) ↔
      CountablyTightSpace X ∧ CountablyTightSpace Y := by
  rw [Homeomorph.countablyTightSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro _
    exact ⟨countablyTightSpace_of_isEmbedding
        (WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding,
      countablyTightSpace_of_isEmbedding
        (WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding⟩
  · rintro ⟨hctX, hctY⟩
    refine ⟨fun A z hz ↦ ?_⟩
    rw [wedgeAt_closure_eq hx₀ hy₀] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨C, hCA, hCc, hxC⟩ := hctX.out _ x hx
      exact ⟨WedgeAt.inl '' C, image_subset_iff.2 hCA, hCc.image _,
        image_closure_subset_closure_image WedgeAt.continuous_inl ⟨x, hxC, rfl⟩⟩
    · obtain ⟨C, hCA, hCc, hyC⟩ := hctY.out _ y hy
      exact ⟨WedgeAt.inr '' C, image_subset_iff.2 hCA, hCc.image _,
        image_closure_subset_closure_image WedgeAt.continuous_inr ⟨y, hyC, rfl⟩⟩

/-- A closed-point wedge is radial if and only if both summands are. -/
theorem wedge_radial_iff :
    RadialSpace (ClosedPointWedge X Y) ↔ RadialSpace X ∧ RadialSpace Y := by
  rw [Homeomorph.radialSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro _
    exact ⟨radialSpace_of_isEmbedding (WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding,
      radialSpace_of_isEmbedding (WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding⟩
  · rintro ⟨hrX, hrY⟩
    refine ⟨fun A z hz ↦ ?_⟩
    rw [wedgeAt_closure_eq hx₀ hy₀] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨S, hSne, hSlo, hSwf, hSsub, hStend⟩ := hrX.out _ x hx
      let _ : LinearOrder S := hSlo
      have : WellFoundedLT S := hSwf
      have : Nonempty S := hSne
      exact exists_wellOrdered_subset_of_net (I := S) (f := fun s : S ↦ WedgeAt.inl s.val)
        (fun s ↦ hSsub s.property) (WedgeAt.continuous_inl.continuousAt.tendsto.comp hStend)
    · obtain ⟨S, hSne, hSlo, hSwf, hSsub, hStend⟩ := hrY.out _ y hy
      let _ : LinearOrder S := hSlo
      have : WellFoundedLT S := hSwf
      have : Nonempty S := hSne
      exact exists_wellOrdered_subset_of_net (I := S) (f := fun s : S ↦ WedgeAt.inr s.val)
        (fun s ↦ hSsub s.property) (WedgeAt.continuous_inr.continuousAt.tendsto.comp hStend)

/-- A closed-point wedge has a nontrivial convergent sequence if and only if at least one summand
does. -/
theorem wedge_hasNontrivialConvergentSequence_iff :
    HasNontrivialConvergentSequence (ClosedPointWedge X Y) ↔
      HasNontrivialConvergentSequence X ∨ HasNontrivialConvergentSequence Y := by
  classical
  rw [Homeomorph.hasNontrivialConvergentSequence_iff
    (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro ⟨⟨f, z, hfinj, hftend⟩⟩
    let AL : Set ℕ := {n | f n ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀))}
    let AR : Set ℕ := {n | f n ∈ range (WedgeAt.inr (x₀ := x₀) (y₀ := y₀))}
    have hinf : AL.Infinite ∨ AR.Infinite := by
      by_contra h
      push Not at h
      have huniv : (Set.univ : Set ℕ) ⊆ AL ∪ AR := fun n _ ↦ by
        have hm : f n ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
          WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ (f n)
        exact hm
      exact infinite_univ ((h.1.union h.2).subset huniv)
    rcases hinf with hAL | hAR
    · let φ := Nat.nth (· ∈ AL)
      have hφ_mono : StrictMono φ := Nat.nth_strictMono hAL
      have hφ_mem : ∀ n, f (φ n) ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) :=
        Nat.nth_mem_of_infinite hAL
      have hce := WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀
      have hz_range : z ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) :=
        hce.isClosed_range.mem_of_tendsto (hftend.comp hφ_mono.tendsto_atTop)
          (Eventually.of_forall hφ_mem)
      obtain ⟨x, rfl⟩ := hz_range
      choose g hg using hφ_mem
      refine Or.inl ⟨⟨g, x, fun m n hmn ↦ ?_, ?_⟩⟩
      · have hEq : f (φ m) = f (φ n) := by rw [← hg m, ← hg n, hmn]
        exact hφ_mono.injective (hfinj hEq)
      · rw [hce.isInducing.tendsto_nhds_iff]
        simpa only [Function.comp_def, hg] using hftend.comp hφ_mono.tendsto_atTop
    · let φ := Nat.nth (· ∈ AR)
      have hφ_mono : StrictMono φ := Nat.nth_strictMono hAR
      have hφ_mem : ∀ n, f (φ n) ∈ range (WedgeAt.inr (x₀ := x₀) (y₀ := y₀)) :=
        Nat.nth_mem_of_infinite hAR
      have hce := WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀
      have hz_range : z ∈ range (WedgeAt.inr (x₀ := x₀) (y₀ := y₀)) :=
        hce.isClosed_range.mem_of_tendsto (hftend.comp hφ_mono.tendsto_atTop)
          (Eventually.of_forall hφ_mem)
      obtain ⟨y, rfl⟩ := hz_range
      choose g hg using hφ_mem
      refine Or.inr ⟨⟨g, y, fun m n hmn ↦ ?_, ?_⟩⟩
      · have hEq : f (φ m) = f (φ n) := by rw [← hg m, ← hg n, hmn]
        exact hφ_mono.injective (hfinj hEq)
      · rw [hce.isInducing.tendsto_nhds_iff]
        simpa only [Function.comp_def, hg] using hftend.comp hφ_mono.tendsto_atTop
  · rintro (⟨⟨f, x, hfinj, hftend⟩⟩ | ⟨⟨g, y, hginj, hgtend⟩⟩)
    · exact ⟨⟨WedgeAt.inl ∘ f, WedgeAt.inl x, WedgeAt.inl_injective.comp hfinj,
        WedgeAt.continuous_inl.continuousAt.tendsto.comp hftend⟩⟩
    · exact ⟨⟨WedgeAt.inr ∘ g, WedgeAt.inr y, WedgeAt.inr_injective.comp hginj,
        WedgeAt.continuous_inr.continuousAt.tendsto.comp hgtend⟩⟩

/-- A closed-point wedge contains a copy of `βℕ` if and only if at least one summand does. -/
theorem wedge_containsBetaNat_iff :
    ContainsBetaNat (ClosedPointWedge X Y) ↔ ContainsBetaNat X ∨ ContainsBetaNat Y := by
  rw [Homeomorph.containsBetaNat_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  have hceL := WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀
  have hceR := WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀
  constructor
  · intro ⟨⟨e, he⟩⟩
    let KL : Set (Ultrafilter ℕ) := e ⁻¹' range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀))
    let KR : Set (Ultrafilter ℕ) := e ⁻¹' range (WedgeAt.inr (x₀ := x₀) (y₀ := y₀))
    have hKLc : IsClosed KL := hceL.isClosed_range.preimage he.continuous
    have hKRc : IsClosed KR := hceR.isClosed_range.preimage he.continuous
    have hinf : KL.Infinite ∨ KR.Infinite := by
      by_contra h
      push Not at h
      have huniv : (Set.univ : Set (Ultrafilter ℕ)) ⊆ KL ∪ KR := fun u _ ↦ by
        have hm : e u ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
          WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ (e u)
        exact hm
      have hfin : (Set.univ : Set (Ultrafilter ℕ)).Finite := (h.1.union h.2).subset huniv
      exact not_countable_ultrafilter_nat (countable_univ_iff.1 hfin.countable)
    rcases hinf with hKL | hKR
    · obtain ⟨g, hg⟩ := StoneCechNaturals.exists_closedEmbedding_of_infinite_isClosed hKL hKLc
      choose f hf using fun u : Ultrafilter ℕ ↦ (g u).property
      have hcomp : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ∘ f = e ∘ Subtype.val ∘ g := funext hf
      have hcomp_emb : IsEmbedding (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ∘ f) := by
        rw [hcomp]
        exact he.comp (IsEmbedding.subtypeVal.comp hg.isEmbedding)
      exact Or.inl ⟨⟨f, hceL.isEmbedding.of_comp_iff.1 hcomp_emb⟩⟩
    · obtain ⟨g, hg⟩ := StoneCechNaturals.exists_closedEmbedding_of_infinite_isClosed hKR hKRc
      choose f hf using fun u : Ultrafilter ℕ ↦ (g u).property
      have hcomp : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ∘ f = e ∘ Subtype.val ∘ g := funext hf
      have hcomp_emb : IsEmbedding (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ∘ f) := by
        rw [hcomp]
        exact he.comp (IsEmbedding.subtypeVal.comp hg.isEmbedding)
      exact Or.inr ⟨⟨f, hceR.isEmbedding.of_comp_iff.1 hcomp_emb⟩⟩
  · rintro (⟨⟨e, he⟩⟩ | ⟨⟨e, he⟩⟩)
    · exact ⟨⟨WedgeAt.inl ∘ e, hceL.isEmbedding.comp he⟩⟩
    · exact ⟨⟨WedgeAt.inr ∘ e, hceR.isEmbedding.comp he⟩⟩

/-- A closed-point wedge is hereditarily paracompact if and only if both summands are. -/
theorem wedge_hereditarilyParacompact_iff :
    HereditarilyParacompactSpace (ClosedPointWedge X Y) ↔
      HereditarilyParacompactSpace X ∧ HereditarilyParacompactSpace Y := by
  rw [Homeomorph.hereditarilyParacompactSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro _
    exact ⟨hereditarilyParacompactSpace_of_isEmbedding
        (WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding,
      hereditarilyParacompactSpace_of_isEmbedding
        (WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding⟩
  · rintro ⟨hpX, hpY⟩
    refine ⟨fun S ↦ ?_⟩
    have : ParacompactSpace (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S) := hpX.out _
    have : ParacompactSpace (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S) := hpY.out _
    by_cases hglue : WedgeAt.glue ∈ S
    · have hclX : IsClosed ({⟨x₀, by simpa using hglue⟩} :
          Set (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S)) := by
        have hEq : ({⟨x₀, by simpa using hglue⟩} :
            Set (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S)) = Subtype.val ⁻¹' {x₀} := by
          ext ⟨x, _⟩; simp [Subtype.ext_iff]
        rw [hEq]
        exact hx₀.preimage continuous_subtype_val
      have hclY : IsClosed ({⟨y₀, by simpa using hglue⟩} :
          Set (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S)) := by
        have hEq : ({⟨y₀, by simpa using hglue⟩} :
            Set (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S)) = Subtype.val ⁻¹' {y₀} := by
          ext ⟨y, _⟩; simp [Subtype.ext_iff]
        rw [hEq]
        exact hy₀.preimage continuous_subtype_val
      have : ParacompactSpace (WedgeAt (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
          (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
          ⟨x₀, by simpa using hglue⟩ ⟨y₀, by simpa using hglue⟩) :=
        (WedgeAt.paracompactSpace_iff hclX hclY).2 ⟨inferInstance, inferInstance⟩
      exact (Homeomorph.paracompactSpace_iff
        (wedgeAtSubtypeMemGlueHomeomorph S hglue)).2 inferInstance
    · have : ParacompactSpace ((WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set X) ⊕
          (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set Y)) :=
        paracompactSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
      exact (Homeomorph.paracompactSpace_iff
        (wedgeAtSubtypeNotMemGlueHomeomorph hx₀ hy₀ S hglue)).2 inferInstance

/-- A closed-point wedge is hereditarily separable if and only if both summands are. -/
theorem wedge_hereditarilySeparable_iff :
    HereditarilySeparableSpace (ClosedPointWedge X Y) ↔
      HereditarilySeparableSpace X ∧ HereditarilySeparableSpace Y := by
  rw [Homeomorph.hereditarilySeparableSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro _
    exact ⟨hereditarilySeparableSpace_of_isEmbedding
        (WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding,
      hereditarilySeparableSpace_of_isEmbedding
        (WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding⟩
  · rintro ⟨hsX, hsY⟩
    refine ⟨fun S ↦ ?_⟩
    have : SeparableSpace (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S) := hsX.out _
    have : SeparableSpace (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S) := hsY.out _
    by_cases hglue : WedgeAt.glue ∈ S
    · have : SeparableSpace (WedgeAt (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
          (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S)
          ⟨x₀, by simpa using hglue⟩ ⟨y₀, by simpa using hglue⟩) :=
        WedgeAt.separableSpace_iff.2 ⟨inferInstance, inferInstance⟩
      exact (Homeomorph.separableSpace_iff
        (wedgeAtSubtypeMemGlueHomeomorph S hglue)).2 inferInstance
    · have : SeparableSpace ((WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set X) ⊕
          (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' S : Set Y)) :=
        separableSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
      exact (Homeomorph.separableSpace_iff
        (wedgeAtSubtypeNotMemGlueHomeomorph hx₀ hy₀ S hglue)).2 inferInstance

/-- The closed-point wedge of two dyadic spaces is dyadic. -/
theorem wedge_dyadic [DyadicSpace X] [DyadicSpace Y] :
    DyadicSpace (ClosedPointWedge X Y) := by
  rw [Homeomorph.dyadicSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  have : CompactSpace X := dyadic_compact
  have : CompactSpace Y := dyadic_compact
  have : T2Space X := dyadic_t2
  have : T2Space Y := dyadic_t2
  have hCompW : CompactSpace (WedgeAt X Y x₀ y₀) :=
    WedgeAt.compactSpace_iff.2 ⟨inferInstance, inferInstance⟩
  have hT2W : T2Space (WedgeAt X Y x₀ y₀) :=
    (WedgeAt.t2Space_iff hx₀ hy₀).2 ⟨inferInstance, inferInstance⟩
  have hsum : DyadicSpace (X ⊕ Y) := dyadicSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _, hemp | ⟨ι, f, hf_cont, hf_surj⟩⟩ := hsum.out
  · exact False.elim (hemp.false (Sum.inl x₀))
  · have hq_cont : Continuous (Sum.elim (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) WedgeAt.inr) :=
      WedgeAt.continuous_inl.sumElim WedgeAt.continuous_inr
    have hq_surj : Surjective (Sum.elim (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) WedgeAt.inr) := by
      intro z
      have hz : z ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
        WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ z
      rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr y, rfl⟩
    exact ⟨⟨hCompW, hT2W, Or.inr ⟨ι, Sum.elim WedgeAt.inl WedgeAt.inr ∘ f,
      hq_cont.comp hf_cont, hq_surj.comp hf_surj⟩⟩⟩

/-- A closed-point wedge is Eberlein compact if and only if both summands are. -/
theorem wedge_eberleinCompact_iff :
    EberleinCompactSpace (ClosedPointWedge X Y) ↔
      EberleinCompactSpace X ∧ EberleinCompactSpace Y := by
  rw [Homeomorph.eberleinCompactSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro _
    exact ⟨eberleinCompactSpace_of_isClosedEmbedding (WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀),
      eberleinCompactSpace_of_isClosedEmbedding (WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀)⟩
  · rintro ⟨hEX, hEY⟩
    obtain ⟨hCX, hT2X, ΓX, eX, heX, hc0X⟩ := hEX.out
    obtain ⟨hCY, hT2Y, ΓY, eY, heY, hc0Y⟩ := hEY.out
    have : CompactSpace X := hCX
    have : CompactSpace Y := hCY
    have : T2Space X := hT2X
    have : T2Space Y := hT2Y
    have hCompW : CompactSpace (WedgeAt X Y x₀ y₀) := WedgeAt.compactSpace_iff.2 ⟨hCX, hCY⟩
    have hT2W : T2Space (WedgeAt X Y x₀ y₀) := (WedgeAt.t2Space_iff hx₀ hy₀).2 ⟨hT2X, hT2Y⟩
    refine ⟨⟨hCompW, hT2W, ΓX ⊕ ΓY, wedgeEmbed (x₀ := x₀) (y₀ := y₀) eX eY,
      isEmbedding_wedgeEmbed hx₀ hy₀ heX heY, ?_⟩⟩
    intro z ε hε
    have hbase : (fun k : ΓX ⊕ ΓY ↦
          match k with | Sum.inl γ => eX x₀ γ - eX x₀ γ | Sum.inr _ => 0) =
        fun k ↦ match k with | Sum.inl _ => 0 | Sum.inr γ => eY y₀ γ - eY y₀ γ := by
      funext k; cases k <;> simp
    have hz : z ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
      WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ z
    rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · refine (((hc0X x (ε / 2) (half_pos hε)).union
          (hc0X x₀ (ε / 2) (half_pos hε))).image Sum.inl).subset ?_
      rintro (γ | γ) hk
      · rw [wedgeEmbed, WedgeAt.paste_inl] at hk
        have htri : |eX x γ - eX x₀ γ| ≤ |eX x γ| + |eX x₀ γ| := abs_sub _ _
        have hor : ε / 2 ≤ |eX x γ| ∨ ε / 2 ≤ |eX x₀ γ| := by
          by_contra hboth; push Not at hboth
          change ε ≤ |eX x γ - eX x₀ γ| at hk; linarith
        exact ⟨γ, hor, rfl⟩
      · rw [wedgeEmbed, WedgeAt.paste_inl] at hk
        change ε ≤ |(0 : ℝ)| at hk
        rw [abs_zero] at hk
        exact False.elim (not_lt_of_ge hk hε)
    · refine (((hc0Y y (ε / 2) (half_pos hε)).union
          (hc0Y y₀ (ε / 2) (half_pos hε))).image Sum.inr).subset ?_
      rintro (γ | γ) hk
      · rw [wedgeEmbed, WedgeAt.paste_inr _ _ hbase] at hk
        change ε ≤ |(0 : ℝ)| at hk
        rw [abs_zero] at hk
        exact False.elim (not_lt_of_ge hk hε)
      · rw [wedgeEmbed, WedgeAt.paste_inr _ _ hbase] at hk
        have htri : |eY y γ - eY y₀ γ| ≤ |eY y γ| + |eY y₀ γ| := abs_sub _ _
        have hor : ε / 2 ≤ |eY y γ| ∨ ε / 2 ≤ |eY y₀ γ| := by
          by_contra hboth; push Not at hboth
          change ε ≤ |eY y γ - eY y₀ γ| at hk; linarith
        exact ⟨γ, hor, rfl⟩

/-- A closed-point wedge is Corson compact if and only if both summands are. -/
theorem wedge_corsonCompact_iff :
    CorsonCompactSpace (ClosedPointWedge X Y) ↔
      CorsonCompactSpace X ∧ CorsonCompactSpace Y := by
  rw [Homeomorph.corsonCompactSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  constructor
  · intro _
    exact ⟨corsonCompactSpace_of_isClosedEmbedding (WedgeAt.isClosedEmbedding_inl (x₀ := x₀) hy₀),
      corsonCompactSpace_of_isClosedEmbedding (WedgeAt.isClosedEmbedding_inr (y₀ := y₀) hx₀)⟩
  · rintro ⟨hCX', hCY'⟩
    obtain ⟨hCX, hT2X, ΓX, eX, heX, hsuppX⟩ := hCX'.out
    obtain ⟨hCY, hT2Y, ΓY, eY, heY, hsuppY⟩ := hCY'.out
    have : CompactSpace X := hCX
    have : CompactSpace Y := hCY
    have : T2Space X := hT2X
    have : T2Space Y := hT2Y
    have hCompW : CompactSpace (WedgeAt X Y x₀ y₀) := WedgeAt.compactSpace_iff.2 ⟨hCX, hCY⟩
    have hT2W : T2Space (WedgeAt X Y x₀ y₀) := (WedgeAt.t2Space_iff hx₀ hy₀).2 ⟨hT2X, hT2Y⟩
    refine ⟨⟨hCompW, hT2W, ΓX ⊕ ΓY, wedgeEmbed (x₀ := x₀) (y₀ := y₀) eX eY,
      isEmbedding_wedgeEmbed hx₀ hy₀ heX heY, ?_⟩⟩
    intro z
    have hbase : (fun k : ΓX ⊕ ΓY ↦
          match k with | Sum.inl γ => eX x₀ γ - eX x₀ γ | Sum.inr _ => 0) =
        fun k ↦ match k with | Sum.inl _ => 0 | Sum.inr γ => eY y₀ γ - eY y₀ γ := by
      funext k; cases k <;> simp
    have hz : z ∈ range (WedgeAt.inl (x₀ := x₀) (y₀ := y₀)) ∪ range WedgeAt.inr :=
      WedgeAt.range_inl_union_range_inr.symm ▸ mem_univ z
    rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · refine (((hsuppX x).union (hsuppX x₀)).image Sum.inl).mono ?_
      rintro (γ | γ) hk
      · rw [wedgeEmbed, WedgeAt.paste_inl] at hk
        change eX x γ - eX x₀ γ ≠ 0 at hk
        refine ⟨γ, ?_, rfl⟩
        by_contra hboth
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hboth
        exact hk (by rw [hboth.1, hboth.2, sub_self])
      · rw [wedgeEmbed, WedgeAt.paste_inl] at hk
        exact False.elim (hk rfl)
    · refine (((hsuppY y).union (hsuppY y₀)).image Sum.inr).mono ?_
      rintro (γ | γ) hk
      · rw [wedgeEmbed, WedgeAt.paste_inr _ _ hbase] at hk
        exact False.elim (hk rfl)
      · rw [wedgeEmbed, WedgeAt.paste_inr _ _ hbase] at hk
        change eY y γ - eY y₀ γ ≠ 0 at hk
        refine ⟨γ, ?_, rfl⟩
        by_contra hboth
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hboth
        exact hk (by rw [hboth.1, hboth.2, sub_self])

/-- Being an F-space passes from a closed-point wedge to its left summand. -/
theorem wedge_fSpace_left [FSpace (ClosedPointWedge X Y)] : FSpace X := by
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have : FSpace (WedgeAt X Y x₀ y₀) :=
    (Homeomorph.fSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1 inferInstance
  exact fSpace_of_retract (WedgeAt.continuous_inl (x₀ := x₀) (y₀ := y₀))
    (WedgeAt.continuous_retractLeft (x₀ := x₀) (y₀ := y₀))
    (WedgeAt.retractLeft_inl (x₀ := x₀) (y₀ := y₀))

/-- Being an F-space passes from a closed-point wedge to its right summand. -/
theorem wedge_fSpace_right [FSpace (ClosedPointWedge X Y)] : FSpace Y := by
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have : FSpace (WedgeAt X Y x₀ y₀) :=
    (Homeomorph.fSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1 inferInstance
  exact fSpace_of_retract (WedgeAt.continuous_inr (x₀ := x₀) (y₀ := y₀))
    (WedgeAt.continuous_retractRight (x₀ := x₀) (y₀ := y₀))
    (WedgeAt.retractRight_inr (x₀ := x₀) (y₀ := y₀))

end WedgeTransfers

/-! ### Section E: Key `CountablePower` (`ℕ → X`) transfers -/

section CountablePowerTransfers

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- If `#X ≤ 𝔠`, then `#(ℕ → X) ≤ 𝔠`. -/
theorem countablePower_cardinalityAtMostContinuum (h : #X ≤ 𝔠) : #(ℕ → X) ≤ 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
  calc
    #X ^ (ℵ₀ : Cardinal.{u}) ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right h
    _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
    _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
    _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- If `X` has weight at most `𝔠`, then its countable power `ℕ → X` has weight at most `𝔠`. -/
theorem countablePower_weightAtMostContinuum [hX : WeightAtMostContinuum X] :
    WeightAtMostContinuum (ℕ → X) := by
  classical
  obtain ⟨B, hB, hBc⟩ := hX.out
  let cyl : (Σ I : Finset ℕ, I → B) → Set (ℕ → X) := fun p ↦
    ⋂ i : p.1, Function.eval i.val ⁻¹' (p.2 i).val
  refine ⟨⟨range cyl, ?_, ?_⟩⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact isOpen_iInter_of_finite fun i ↦
        (hB.isOpen (p.2 i).property).preimage (continuous_apply _)
    · intro g W hgW hWo
      obtain ⟨I, u, hux, hIW⟩ := isOpen_pi_iff.1 hWo g hgW
      have hpick : ∀ i : I, ∃ b : B, g i.val ∈ b.val ∧ b.val ⊆ u i.val := fun i ↦ by
        obtain ⟨V, hVB, hgiV, hVu⟩ :=
          hB.isOpen_iff.1 (hux i.val i.property).1 (g i.val) (hux i.val i.property).2
        exact ⟨⟨V, hVB⟩, hgiV, hVu⟩
      choose f hgf hfu using hpick
      refine ⟨cyl ⟨I, f⟩, ⟨⟨I, f⟩, rfl⟩, mem_iInter.2 hgf, fun h hh ↦ hIW fun i hi ↦ ?_⟩
      exact hfu ⟨i, hi⟩ (mem_iInter.1 hh ⟨i, hi⟩)
  · have hfib : ∀ I : Finset ℕ, #(I → B) ≤ (𝔠 : Cardinal.{u}) := fun I ↦ by
      rw [Cardinal.mk_arrow, Cardinal.lift_uzero]
      have hI : Cardinal.lift.{u, 0} #I ≤ (ℵ₀ : Cardinal.{u}) := by
        have h0 : #I ≤ (ℵ₀ : Cardinal.{0}) := Cardinal.mk_le_aleph0
        simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 0}.2 h0
      calc
        #B ^ Cardinal.lift.{u, 0} #I ≤ (max 1 #B) ^ Cardinal.lift.{u, 0} #I :=
          Cardinal.power_le_power_right (le_max_right 1 #B)
        _ ≤ 𝔠 ^ Cardinal.lift.{u, 0} #I :=
          Cardinal.power_le_power_right (max_le
            (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le) hBc)
        _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) :=
          Cardinal.power_le_power_left (by
            have hpos : (0 : Cardinal.{u}) < 𝔠 :=
              lt_of_lt_of_le (zero_lt_one) (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
            exact hpos.ne') hI
        _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
        _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
        _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
        _ = 𝔠 := Cardinal.two_power_aleph0
    have hfinset : #(ULift.{u, 0} (Finset ℕ)) ≤ (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift]
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_le.{u, 0}.2 (Cardinal.mk_le_aleph0 (α := Finset ℕ))
    let eSig : (Σ I : Finset ℕ, I → B) ≃ Σ I : ULift.{u, 0} (Finset ℕ), I.down → B :=
      { toFun := fun ⟨I, f⟩ ↦ ⟨ULift.up I, f⟩
        invFun := fun ⟨I, f⟩ ↦ ⟨I.down, f⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    calc
      #(range cyl) ≤ #(Σ I : Finset ℕ, I → B) := Cardinal.mk_range_le
      _ = #(Σ I : ULift.{u, 0} (Finset ℕ), I.down → B) := Cardinal.mk_congr eSig
      _ = Cardinal.sum (fun I : ULift.{u, 0} (Finset ℕ) ↦ #(I.down → B)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : ULift.{u, 0} (Finset ℕ) ↦ (𝔠 : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun I ↦ hfib I.down
      _ = #(ULift.{u, 0} (Finset ℕ)) * 𝔠 := by
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ ℵ₀ * 𝔠 := mul_le_mul' hfinset le_rfl
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' Cardinal.aleph0_lt_continuum.le le_rfl
      _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le

/-- The countable power of a dyadic space is dyadic. -/
theorem countablePower_dyadic [hX : DyadicSpace X] : DyadicSpace (ℕ → X) := by
  obtain ⟨hCX, hT2X, hDX⟩ := hX.out
  have : CompactSpace X := hCX
  have : T2Space X := hT2X
  refine ⟨⟨inferInstance, inferInstance, ?_⟩⟩
  rcases hDX with hemp | ⟨ι, f, hf_cont, hf_surj⟩
  · exact Or.inl ⟨fun g ↦ hemp.false (g 0)⟩
  · refine Or.inr ⟨ℕ × ι, fun g n ↦ f fun i ↦ g (n, i), ?_, ?_⟩
    · exact continuous_pi fun n ↦ hf_cont.comp (continuous_pi fun i ↦ continuous_apply (n, i))
    · intro h
      choose w hw using fun n ↦ hf_surj (h n)
      exact ⟨fun p ↦ w p.1 p.2, funext hw⟩

/-- The countable power of an Eberlein compact space is Eberlein compact. -/
theorem countablePower_eberleinCompact [hX : EberleinCompactSpace X] :
    EberleinCompactSpace (ℕ → X) := by
  obtain ⟨hCX, hT2X, Γ, e, he, hc0⟩ := hX.out
  have : CompactSpace X := hCX
  have : T2Space X := hT2X
  let E : (ℕ → X) → (ℕ × Γ → ℝ) := fun f p ↦
    (1 / ((p.1 : ℝ) + 1)) * squashReal (e (f p.1) p.2)
  have hE_cont : Continuous E := continuous_pi fun ⟨n, γ⟩ ↦
    continuous_const.mul (continuous_squashReal.comp
      ((continuous_apply γ).comp (he.continuous.comp (continuous_apply n))))
  have hE_inj : Injective E := by
    intro f₁ f₂ h
    funext n
    refine he.injective (funext fun γ ↦ ?_)
    have hγ := congrFun h (n, γ)
    dsimp only [E] at hγ
    have hpos : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    exact squashReal_injective (mul_left_cancel₀ hpos hγ)
  have hc0E : ∀ (f : ℕ → X) (ε : ℝ), 0 < ε → {p : ℕ × Γ | ε ≤ |E f p|}.Finite := by
    intro f ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ((Finset.range N).finite_toSet.biUnion fun n _ ↦
        (hc0 (f n) ε hε).image (fun γ ↦ (n, γ))).subset ?_
    rintro ⟨n, γ⟩ hp
    change ε ≤ |(1 / ((n : ℝ) + 1)) * squashReal (e (f n) γ)| at hp
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)] at hp
    have hnlt : n < N := by
      by_contra hge
      have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (not_lt.1 hge))
      have hle2 : (1 / ((n : ℝ) + 1)) * |squashReal (e (f n) γ)| ≤ 1 / ((n : ℝ) + 1) :=
        mul_le_of_le_one_right (by positivity) (abs_squashReal_le_one _)
      linarith
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 / ((n : ℝ) + 1)) * |squashReal (e (f n) γ)| ≤ 1 * |e (f n) γ| :=
      mul_le_mul h1 (abs_squashReal_le_abs _) (abs_nonneg _) zero_le_one
    exact mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hnlt,
      ⟨γ, by change ε ≤ |e (f n) γ|; linarith, rfl⟩⟩
  exact ⟨⟨inferInstance, inferInstance, ℕ × Γ, E,
    (hE_cont.isClosedEmbedding hE_inj).isEmbedding, hc0E⟩⟩

/-- The countable power of a Corson compact space is Corson compact. -/
theorem countablePower_corsonCompact [hX : CorsonCompactSpace X] :
    CorsonCompactSpace (ℕ → X) := by
  obtain ⟨hCX, hT2X, Γ, e, he, hsupp⟩ := hX.out
  have : CompactSpace X := hCX
  have : T2Space X := hT2X
  let E : (ℕ → X) → (ℕ × Γ → ℝ) := fun f p ↦ e (f p.1) p.2
  have hE_cont : Continuous E := continuous_pi fun ⟨n, γ⟩ ↦
    (continuous_apply γ).comp (he.continuous.comp (continuous_apply n))
  have hE_inj : Injective E := by
    intro f₁ f₂ h
    funext n
    exact he.injective (funext fun γ ↦ congrFun h (n, γ))
  have hsuppE : ∀ f : ℕ → X, {p : ℕ × Γ | E f p ≠ 0}.Countable := fun f ↦ by
    refine (countable_iUnion fun n : ℕ ↦ (hsupp (f n)).image (fun γ ↦ (n, γ))).mono ?_
    rintro ⟨n, γ⟩ hp
    exact mem_iUnion.2 ⟨n, ⟨γ, hp, rfl⟩⟩
  exact ⟨⟨inferInstance, inferInstance, ℕ × Γ, E,
    (hE_cont.isClosedEmbedding hE_inj).isEmbedding, hsuppE⟩⟩

/-- If `X` contains a copy of `βℕ`, then its countable power `ℕ → X` contains a copy of `βℕ`. -/
theorem countablePower_containsBetaNat [hX : ContainsBetaNat X] :
    ContainsBetaNat (ℕ → X) := by
  obtain ⟨e, he⟩ := hX.out
  exact ⟨⟨(fun x _ ↦ x) ∘ e, isEmbedding_const_pi_nat.comp he⟩⟩

/-- The countable power of any nontrivial space is not scattered. -/
theorem countablePower_not_scattered [Nontrivial X] : ¬ScatteredSpace (ℕ → X) :=
  fun h ↦ not_subsingleton X (scatteredSpace_pi_nat_iff.1 h)

/-- The countable power of any nontrivial space contains a nontrivial convergent sequence. -/
theorem countablePower_hasNontrivialConvergentSequence [Nontrivial X] :
    HasNontrivialConvergentSequence (ℕ → X) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  let f : ℕ → (ℕ → X) := fun n k ↦ if k = n then b else a
  refine ⟨⟨f, fun _ ↦ a, ?_, ?_⟩⟩
  · intro m n hmn
    by_contra hne
    have hm := congrFun hmn m
    simp only [f, ↓reduceIte, hne] at hm
    exact hab hm.symm
  · rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [f, (ne_of_lt hn)]

end CountablePowerTransfers

end TopologyByExample.CompactHausdorff
