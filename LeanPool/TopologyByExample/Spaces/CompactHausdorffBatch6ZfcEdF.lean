/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Zorn
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular
import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses
import LeanPool.TopologyByExample.Theorems.CompactHausdorffClassicalTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
import LeanPool.TopologyByExample.Theorems.Katetov
import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# Batch 6 ZFC Compact Hausdorff theorems and spaces (`ED`, `F`, and connected Eberlein comb)

This file proves ZFC structural theorems for completely regular and compact Hausdorff F-spaces
satisfying the countable chain condition, and constructs two landmark ZFC compact Hausdorff spaces
in `Type`:

1. **F-spaces with the countable chain condition** (`TopologyByExample.CompactHausdorff`):
   * `completelyRegular_fSpace_ccc_extremallyDisconnected` and
     `compact_t2_fSpace_ccc_extremallyDisconnected`: every completely regular (in particular,
     compact Hausdorff) F-space satisfying the countable chain condition is extremally
     disconnected. This eliminates all compact Hausdorff `F ∧ ccc ∧ ¬ED` combinations in ZFC.
   * `completelyRegular_fSpace_ccc_zeroDimensional` and
     `compact_t2_fSpace_ccc_zeroDimensional`: every completely regular (in particular, compact
     Hausdorff) F-space satisfying the countable chain condition is zero-dimensional.
   * `completelyRegular_fSpace_separable_extremallyDisconnected` and
     `compact_t2_fSpace_separable_extremallyDisconnected`: every separable completely regular (in
     particular, compact Hausdorff) F-space is extremally disconnected.
2. `TopologyByExample.MeasureAlgebraTwoToC.Space`: the Stone space of the measure algebra of the
   fair-coin product measure on `{0, 1}^{Set ℝ}`, a non-separable extremally disconnected compact
   Hausdorff space satisfying the countable chain condition and having weight strictly greater than
   `𝔠`.
3. `TopologyByExample.ConnectedEberleinComb.Space`: a connected, first-countable, hereditarily
   paracompact Eberlein compactum of cardinality `𝔠` failing the countable chain condition (hence
   non-metrizable) and not linearly orderable, realized by attaching a vertical unit interval
   `{t} × [0, 1]` at every point `t ∈ [0, 1]` inside `c₀(Option [0, 1])`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal TopologicalSpace Function MeasureTheory
open scoped unitInterval ENNReal

namespace TopologyByExample

/-! ## Part 1: F-spaces with the countable chain condition are extremally disconnected -/

namespace CompactHausdorff

universe u

section FSpaceCCC

variable {X : Type u} [TopologicalSpace X]

/-- In a completely regular space satisfying the countable chain condition, every open set `W`
contains a cozero set `{x | f x ≠ 0}` dense in `W`. -/
private theorem exists_dense_cozero_subset_of_isOpen [CompletelyRegularSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable)
    {W : Set X} (hWo : IsOpen W) :
    ∃ f : C(X, ℝ), {x : X | f x ≠ 0} ⊆ W ∧ W ⊆ closure {x : X | f x ≠ 0} := by
  classical
  let IsCozero : Set X → Prop := fun C ↦ ∃ f : C(X, ℝ), C = {x : X | f x ≠ 0}
  let Good : Set (Set (Set X)) :=
    {ℱ | (∀ C ∈ ℱ, C.Nonempty ∧ C ⊆ W ∧ IsCozero C) ∧ ℱ.PairwiseDisjoint id}
  have hchain : ∀ c ⊆ Good, IsChain (· ⊆ ·) c → ∃ ub ∈ Good, ∀ ℱ ∈ c, ℱ ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun ℱ hℱ ↦ subset_sUnion_of_mem hℱ⟩
    · intro C hC
      rcases mem_sUnion.1 hC with ⟨ℱ, hℱc, hCℱ⟩
      exact (hc hℱc).1 C hCℱ
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases mem_sUnion.1 hC₁ with ⟨ℱ₁, hℱ₁c, hC₁ℱ₁⟩
      rcases mem_sUnion.1 hC₂ with ⟨ℱ₂, hℱ₂c, hC₂ℱ₂⟩
      rcases hch.total hℱ₁c hℱ₂c with h12 | h21
      · exact (hc hℱ₂c).2 (h12 hC₁ℱ₁) hC₂ℱ₂ hne
      · exact (hc hℱ₁c).2 hC₁ℱ₁ (h21 hC₂ℱ₂) hne
  obtain ⟨ℱ, hℱmax⟩ := zorn_subset Good hchain
  have hℱgood : ℱ ∈ Good := hℱmax.prop
  have hℱcnt : ℱ.Countable := by
    refine hccc ℱ (fun C hC ↦ ?_) hℱgood.2
    obtain ⟨hne, _, f, rfl⟩ := hℱgood.1 C hC
    exact ⟨isOpen_ne_fun f.continuous continuous_const, hne⟩
  have hW₀_cozero : IsCozero (⋃₀ ℱ) := by
    by_cases hℱne : ℱ.Nonempty
    · have : Countable ℱ := hℱcnt.to_subtype
      have : Nonempty ℱ := hℱne.to_subtype
      obtain ⟨e, he⟩ := exists_surjective_nat ℱ
      have hpick : ∀ n : ℕ, ∃ f : C(X, ℝ), (e n).val = {x : X | f x ≠ 0} :=
        fun n ↦ (hℱgood.1 (e n).val (e n).property).2.2
      choose fn hfn using hpick
      let term : ℕ → X → ℝ := fun n x ↦ ((1 / 2 : ℝ) ^ n) * min |fn n x| 1
      have hterm_cont : ∀ n : ℕ, Continuous (term n) := fun n ↦
        continuous_const.mul (((fn n).continuous.abs).min continuous_const)
      have hterm_nonneg : ∀ (n : ℕ) (x : X), 0 ≤ term n x := fun n x ↦
        mul_nonneg (by positivity) (le_min (abs_nonneg _) zero_le_one)
      have hterm_le : ∀ (n : ℕ) (x : X), ‖term n x‖ ≤ (1 / 2 : ℝ) ^ n := fun n x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg n x)]
        exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
      have hFcont : Continuous (fun x : X ↦ ∑' n : ℕ, term n x) :=
        continuous_tsum hterm_cont summable_geometric_two hterm_le
      refine ⟨⟨fun x ↦ ∑' n : ℕ, term n x, hFcont⟩, ?_⟩
      ext x
      simp only [mem_sUnion, mem_ofPred_eq, ContinuousMap.coe_mk]
      have hsumm : Summable (fun n : ℕ ↦ term n x) :=
        Summable.of_nonneg_of_le (fun n ↦ hterm_nonneg n x)
          (fun n ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg n x)] using hterm_le n x)
          summable_geometric_two
      constructor
      · rintro ⟨C, hCℱ, hxC⟩
        obtain ⟨n, hn⟩ := he ⟨C, hCℱ⟩
        have hxn : x ∈ (e n).val := by rw [hn]; exact hxC
        rw [hfn n] at hxn
        have hpos : 0 < term n x := by
          refine mul_pos (by positivity) (lt_min (abs_pos.2 hxn) zero_lt_one)
        have hle : term n x ≤ ∑' k : ℕ, term k x :=
          hsumm.le_tsum n (fun k _ ↦ hterm_nonneg k x)
        exact ne_of_gt (lt_of_lt_of_le hpos hle)
      · intro hne
        by_contra hnot
        push Not at hnot
        have hall : ∀ n : ℕ, term n x = 0 := fun n ↦ by
          have hxnot : x ∉ (e n).val := hnot (e n).val (e n).property
          rw [hfn n] at hxnot
          have h0 : fn n x = 0 := not_not.1 hxnot
          simp [term, h0]
        exact hne (by simp [hall])
    · rw [not_nonempty_iff_eq_empty] at hℱne
      subst hℱne
      refine ⟨0, ?_⟩
      ext x
      simp
  obtain ⟨F, hF⟩ := hW₀_cozero
  refine ⟨F, ?_, ?_⟩
  · rw [← hF]
    exact sUnion_subset fun C hC ↦ (hℱgood.1 C hC).2.1
  · intro x hxW
    by_contra hxcl
    let O : Set X := W ∩ (closure (⋃₀ ℱ))ᶜ
    have hOo : IsOpen O := hWo.inter isClosed_closure.isOpen_compl
    have hxO : x ∈ O := ⟨hxW, hF ▸ hxcl⟩
    obtain ⟨g, hgcont, hgx, hgO⟩ := CompletelyRegularSpace.completely_regular_isOpen x O hOo hxO
    let h : C(X, ℝ) :=
      ⟨fun y ↦ 1 - (g y : ℝ), continuous_const.sub (continuous_subtype_val.comp hgcont)⟩
    let C : Set X := {y : X | h y ≠ 0}
    have hxC : x ∈ C := by
      change 1 - (g x : ℝ) ≠ 0
      rw [hgx]
      norm_num
    have hCO : C ⊆ O := fun y hy ↦ by
      by_contra hyO
      have hg1 : g y = 1 := hgO hyO
      apply hy
      change 1 - (g y : ℝ) = 0
      rw [hg1]
      norm_num
    have hCdisj : ∀ D ∈ ℱ, Disjoint C D := fun D hD ↦
      disjoint_left.2 fun y hyC hyD ↦
        (hCO hyC).2 (subset_closure (mem_sUnion.2 ⟨D, hD, hyD⟩))
    have hCnot : C ∉ ℱ := fun hCℱ ↦
      (hCO hxC).2 (subset_closure (mem_sUnion.2 ⟨C, hCℱ, hxC⟩))
    have hins : insert C ℱ ∈ Good := by
      refine ⟨fun D hD ↦ ?_, ?_⟩
      · rcases mem_insert_iff.1 hD with rfl | hDℱ
        · exact ⟨⟨x, hxC⟩, hCO.trans inter_subset_left, ⟨h, rfl⟩⟩
        · exact hℱgood.1 D hDℱ
      · intro D₁ hD₁ D₂ hD₂ hne
        rcases mem_insert_iff.1 hD₁ with rfl | hD₁ℱ <;>
          rcases mem_insert_iff.1 hD₂ with rfl | hD₂ℱ
        · exact False.elim (hne rfl)
        · exact hCdisj D₂ hD₂ℱ
        · exact (hCdisj D₁ hD₁ℱ).symm
        · exact hℱgood.2 hD₁ℱ hD₂ℱ hne
    have hCeq : C ∈ ℱ := (hℱmax.eq_of_subset hins (subset_insert C ℱ)) ▸ mem_insert C ℱ
    exact hCnot hCeq

/-- Every completely regular F-space satisfying the countable chain condition is extremally
disconnected. -/
theorem completelyRegular_fSpace_ccc_extremallyDisconnected
    [CompletelyRegularSpace X] [hF : FSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) :
    ExtremallyDisconnected X := ⟨fun U hUo ↦ by
  let V : Set X := (closure U)ᶜ
  have hVo : IsOpen V := isClosed_closure.isOpen_compl
  obtain ⟨f, hfU, hUcl⟩ := exists_dense_cozero_subset_of_isOpen hccc hUo
  obtain ⟨g, hgV, hVcl⟩ := exists_dense_cozero_subset_of_isOpen hccc hVo
  have hclU : closure {x : X | f x ≠ 0} = closure U :=
    Subset.antisymm (closure_mono hfU) (closure_minimal hUcl isClosed_closure)
  have hclV : closure {x : X | g x ≠ 0} = closure V :=
    Subset.antisymm (closure_mono hgV) (closure_minimal hVcl isClosed_closure)
  have hdisj_fg : Disjoint {x : X | f x ≠ 0} {x : X | g x ≠ 0} :=
    disjoint_left.2 fun x hxf hxg ↦ (hgV hxg) (subset_closure (hfU hxf))
  have hdisj_cl : Disjoint (closure U) (closure V) := by
    rw [← hclU, ← hclV]
    exact hF.out f g hdisj_fg
  have hEq : closure U = (closure V)ᶜ := by
    apply Subset.antisymm
    · exact hdisj_cl.subset_compl_right
    · intro x hx
      by_contra hxU
      exact hx (subset_closure hxU)
  rw [hEq]
  exact isClosed_closure.isOpen_compl⟩

/-- Every compact Hausdorff F-space satisfying the countable chain condition is extremally
disconnected. -/
theorem compact_t2_fSpace_ccc_extremallyDisconnected
    [CompactSpace X] [T2Space X] [FSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) :
    ExtremallyDisconnected X :=
  completelyRegular_fSpace_ccc_extremallyDisconnected hccc

/-- Every completely regular F-space satisfying the countable chain condition is
zero-dimensional. -/
theorem completelyRegular_fSpace_ccc_zeroDimensional
    [CompletelyRegularSpace X] [FSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) :
    ZeroDimensionalSpace X :=
  have : ExtremallyDisconnected X := completelyRegular_fSpace_ccc_extremallyDisconnected hccc
  zeroDimensionalSpace_of_extremallyDisconnected_of_semiregularSpace

/-- Every compact Hausdorff F-space satisfying the countable chain condition is
zero-dimensional. -/
theorem compact_t2_fSpace_ccc_zeroDimensional
    [CompactSpace X] [T2Space X] [FSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) :
    ZeroDimensionalSpace X :=
  completelyRegular_fSpace_ccc_zeroDimensional hccc

/-- Every separable completely regular F-space is extremally disconnected. -/
theorem completelyRegular_fSpace_separable_extremallyDisconnected
    [CompletelyRegularSpace X] [FSpace X] [SeparableSpace X] :
    ExtremallyDisconnected X :=
  completelyRegular_fSpace_ccc_extremallyDisconnected countableChainCondition_of_separableSpace

/-- Every separable compact Hausdorff F-space is extremally disconnected. -/
theorem compact_t2_fSpace_separable_extremallyDisconnected
    [CompactSpace X] [T2Space X] [FSpace X] [SeparableSpace X] :
    ExtremallyDisconnected X :=
  completelyRegular_fSpace_separable_extremallyDisconnected

/-- **Katětov's theorem** (cluster-point form): if `X × Y` is completely normal and `Y` is a
compact `T₁` infinite space, then `X` is perfectly normal. No convergent sequence in `Y` is
required; any non-closed countable subset suffices. -/
theorem product_completelyNormal_compact_t1_infinite_perfectlyNormal
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T1Space Y]
    (hinf : ¬Finite Y) [CompletelyNormalSpace (X × Y)] :
    PerfectlyNormalSpace X := by
  have : Infinite Y := not_finite_iff_infinite.1 hinf
  let emb : ℕ ↪ Y := Infinite.natEmbedding Y
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_clusterPt (f := Filter.map emb Filter.atTop)
    (Filter.le_principal_iff.2 (Filter.univ_mem))
  have hy₀_cl : y₀ ∈ closure (Set.range emb \ {y₀}) := by
    rw [mem_closure_iff]
    intro U hUo hy₀U
    have hfreq : ∃ᶠ n in Filter.atTop, emb n ∈ U :=
      Filter.frequently_map.1 ((clusterPt_iff_frequently.1 hy₀) U (hUo.mem_nhds hy₀U))
    rcases (Filter.frequently_atTop.1 hfreq) 0 with ⟨n₁, -, hn₁U⟩
    by_cases h1 : emb n₁ = y₀
    · rcases (Filter.frequently_atTop.1 hfreq) (n₁ + 1) with ⟨n₂, hn₂ge, hn₂U⟩
      refine ⟨emb n₂, hn₂U, Set.mem_range_self n₂, fun h2 ↦ ?_⟩
      have : n₂ = n₁ := emb.injective (h2.trans h1.symm)
      omega
    · exact ⟨emb n₁, hn₁U, Set.mem_range_self n₁, h1⟩
  have hcount : (Set.range emb \ {y₀}).Countable := (Set.countable_range emb).mono Set.sdiff_subset
  have hne_set : (Set.range emb \ {y₀}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, closure_empty] at hy₀_cl
    exact hy₀_cl
  obtain ⟨y, hy_range⟩ := hcount.exists_eq_range hne_set
  have hne : ∀ n, y n ≠ y₀ := fun n ↦ by
    have hmem : y n ∈ Set.range emb \ {y₀} := hy_range ▸ Set.mem_range_self n
    exact hmem.2
  have hy_cl : y₀ ∈ closure (Set.range y) := hy_range ▸ hy₀_cl
  have : Nonempty Y := ⟨y₀⟩
  have : CompletelyNormalSpace X :=
    completelyNormalSpace_of_completelyNormalSpace_prod_left (Y := Y)
  refine ⟨fun F hF ↦ ?_⟩
  have h₁ : Disjoint (closure (Fᶜ ×ˢ {y₀})) (F ×ˢ Set.range y) := by
    rw [closure_prod_eq, closure_singleton]
    exact Set.disjoint_left.2 fun p hpA hpB ↦ by
      obtain ⟨n, hn⟩ := hpB.2
      exact hne n (hn.trans hpA.2)
  have h₂ : Disjoint (Fᶜ ×ˢ {y₀}) (closure (F ×ˢ Set.range y)) := by
    rw [closure_prod_eq, hF.closure_eq]
    exact Set.disjoint_left.2 fun p hpA hpB ↦ hpA.1 hpB.1
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal h₁ h₂)
  have hG (n : ℕ) : IsOpen {x : X | (x, y n) ∈ V} :=
    hV.preimage (continuous_id.prodMk (continuous_const (y := y n)))
  have hF' : F = ⋂ n : ℕ, {x : X | (x, y n) ∈ V} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hx n ↦ hBV ⟨hx, Set.mem_range_self n⟩, fun hx ↦ by_contra fun hnotF ↦ ?_⟩
    have hUx_open : IsOpen {z : Y | (x, z) ∈ U} :=
      hU.preimage ((continuous_const (y := x)).prodMk continuous_id)
    have hUx_mem : y₀ ∈ {z : Y | (x, z) ∈ U} := hAU ⟨hnotF, rfl⟩
    obtain ⟨z, hzU, n, rfl⟩ := mem_closure_iff.1 hy_cl _ hUx_open hUx_mem
    exact Set.disjoint_left.1 hUV hzU (hx n)
  rw [hF']
  exact .iInter_of_isOpen hG

end FSpaceCCC

end CompactHausdorff

/-! ## Part 2: Stone space of the measure algebra on `{0, 1}^{Set ℝ}` (`ED ∧ ccc ∧ ¬w≤c`) -/

namespace MeasureAlgebraTwoToC

/-- Index set of cardinality `2 ^ 𝔠` in `Type 0`. -/
abbrev Idx : Type := Set ℝ

/-- Ambient probability space `{0, 1}^{Set ℝ}` in `Type 0`. -/
abbrev Ω : Type := Idx → Bool

/-- Fair coin probability measure on `Bool`. -/
def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- `coin` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

/-- The fair-coin product probability measure on `{0, 1}^{Set ℝ}`. -/
def μ : Measure Ω := Measure.infinitePi fun _ : Idx ↦ coin

/-- `μ` is a probability measure on `Ω`. -/
instance instIsProbabilityMeasureμ : IsProbabilityMeasure μ := by
  dsimp only [μ]
  infer_instance

/-- Total measure of `Ω` is `1`. -/
theorem μ_univ : μ Set.univ = 1 := measure_univ

/-- Equivalence relation of `μ`-a.e. equality on measurable subsets of `Ω`. -/
def aeSetoid : Setoid {E : Set Ω // MeasurableSet E} where
  r a b := a.val =ᵐ[μ] b.val
  iseqv :=
    ⟨fun _ ↦ Eventually.of_forall fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The measure algebra of `(Ω, μ)`: measurable subsets of `{0, 1}^{Set ℝ}` modulo `μ`-null
sets, living in `Type 0`. -/
abbrev MeasureAlg : Type := Quotient aeSetoid

namespace MeasureAlg

/-- `μ`-a.e. equality respects set union. -/
theorem ae_eq_union {s₁ t₁ s₂ t₂ : Set Ω} (h1 : s₁ =ᵐ[μ] t₁) (h2 : s₂ =ᵐ[μ] t₂) :
    (s₁ ∪ s₂ : Set Ω) =ᵐ[μ] (t₁ ∪ t₂ : Set Ω) := by
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [mem_union] at hx1 hx2 ⊢
  exact or_congr hx1 hx2

/-- `μ`-a.e. equality respects set intersection. -/
theorem ae_eq_inter {s₁ t₁ s₂ t₂ : Set Ω} (h1 : s₁ =ᵐ[μ] t₁) (h2 : s₂ =ᵐ[μ] t₂) :
    (s₁ ∩ s₂ : Set Ω) =ᵐ[μ] (t₁ ∩ t₂ : Set Ω) := by
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [mem_inter_iff] at hx1 hx2 ⊢
  exact and_congr hx1 hx2

/-- `μ`-a.e. equality respects set complement. -/
theorem ae_eq_compl {s t : Set Ω} (h : s =ᵐ[μ] t) : (sᶜ : Set Ω) =ᵐ[μ] (tᶜ : Set Ω) := by
  filter_upwards [h] with x hx
  simp only [mem_compl_iff] at hx ⊢
  exact not_congr hx

/-- Quotient constructor from a measurable set in `Ω`. -/
def mk (E : Set Ω) (hE : MeasurableSet E) : MeasureAlg :=
  Quotient.mk aeSetoid ⟨E, hE⟩

/-- Chosen measurable representative of a measure-algebra element. -/
def rep (a : MeasureAlg) : Set Ω := (Quotient.out a).val

/-- The chosen representative is measurable. -/
theorem measurableSet_rep (a : MeasureAlg) : MeasurableSet (rep a) := (Quotient.out a).property

/-- Re-quotienting the representative recovers `a`. -/
theorem mk_rep (a : MeasureAlg) : mk (rep a) (measurableSet_rep a) = a := Quotient.out_eq a

/-- Any measurable set is `μ`-a.e. equal to the representative of its class. -/
theorem rep_mk_ae (E : Set Ω) (hE : MeasurableSet E) : rep (mk E hE) =ᵐ[μ] E :=
  Quotient.exact (mk_rep (mk E hE))

/-- The bottom element `∅`. -/
def bot : MeasureAlg := mk ∅ MeasurableSet.empty

/-- The top element `Set.univ`. -/
def top : MeasureAlg := mk Set.univ MeasurableSet.univ

/-- Binary join (union) in `MeasureAlg`. -/
def sup : MeasureAlg → MeasureAlg → MeasureAlg :=
  Quotient.lift₂ (fun a b ↦ mk (a.val ∪ b.val) (a.property.union b.property))
    fun _ _ _ _ ha hb ↦ Quotient.sound (ae_eq_union ha hb)

/-- Binary meet (intersection) in `MeasureAlg`. -/
def inf : MeasureAlg → MeasureAlg → MeasureAlg :=
  Quotient.lift₂ (fun a b ↦ mk (a.val ∩ b.val) (a.property.inter b.property))
    fun _ _ _ _ ha hb ↦ Quotient.sound (ae_eq_inter ha hb)

/-- Boolean complement in `MeasureAlg`. -/
def compl : MeasureAlg → MeasureAlg :=
  Quotient.lift (fun a ↦ mk a.valᶜ a.property.compl)
    fun _ _ ha ↦ Quotient.sound (ae_eq_compl ha)

/-- The real-valued measure `μ` descended to `MeasureAlg`. -/
def val : MeasureAlg → ℝ :=
  Quotient.lift (fun a ↦ (μ a.val).toReal)
    fun _ _ ha ↦ by simp only [measure_congr ha]

/-- `val a = (μ (rep a)).toReal`. -/
theorem val_eq_toReal (a : MeasureAlg) : val a = (μ (rep a)).toReal := by
  nth_rw 1 [← mk_rep a]
  rfl

/-- Order on `MeasureAlg`: `a ≤ b` iff `μ (a \ b) = 0`. -/
def le (a b : MeasureAlg) : Prop :=
  μ (rep a \ rep b) = 0

/-- `le` on `mk` reduces to `μ (E \ F) = 0`. -/
theorem le_iff_measure_diff_eq_zero (E F : Set Ω) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    le (mk E hE) (mk F hF) ↔ μ (E \ F) = 0 := by
  have hdiff : rep (mk E hE) \ rep (mk F hF) =ᵐ[μ] E \ F :=
    (rep_mk_ae E hE).diff (rep_mk_ae F hF)
  simp only [le, measure_congr hdiff]

/-- `val (mk E hE) = (μ E).toReal`. -/
theorem val_mk (E : Set Ω) (hE : MeasurableSet E) : val (mk E hE) = (μ E).toReal := rfl

/-- `val a = 0` iff `a = bot`. -/
theorem val_eq_zero_iff (a : MeasureAlg) : val a = 0 ↔ a = bot := by
  rw [val_eq_toReal, ENNReal.toReal_eq_zero_iff]
  have hne : μ (rep a) ≠ ⊤ := measure_ne_top μ _
  simp only [hne, or_false]
  constructor
  · intro h0
    rw [← mk_rep a]
    apply Quotient.sound
    change rep a =ᵐ[μ] (∅ : Set Ω)
    exact ae_eq_empty.2 h0
  · intro hq
    rw [← mk_rep a] at hq
    have hae : rep a =ᵐ[μ] (∅ : Set Ω) := Quotient.exact hq
    rw [measure_congr hae, measure_empty]

/-- `a ≤ b` implies `sup a b = b`. -/
theorem sup_eq_right_of_le {a b : MeasureAlg} (hab : le a b) : sup a b = b := by
  rw [← mk_rep a, ← mk_rep b]
  apply Quotient.sound
  change (rep a ∪ rep b : Set Ω) =ᵐ[μ] rep b
  rw [ae_eq_set]
  refine ⟨?_, by rw [Set.sdiff_eq_empty.2 subset_union_right, measure_empty]⟩
  have hEq : (rep a ∪ rep b) \ rep b = rep a \ rep b := by ext x; simp
  rw [hEq]
  exact hab

/-- `a ≤ b` iff `inf a (compl b) = bot`. -/
theorem le_iff_inf_compl_eq_bot (a b : MeasureAlg) : le a b ↔ inf a (compl b) = bot := by
  rw [← mk_rep a, ← mk_rep b]
  change le (mk (rep a) (measurableSet_rep a)) (mk (rep b) (measurableSet_rep b)) ↔
    mk (rep a ∩ (rep b)ᶜ) ((measurableSet_rep a).inter (measurableSet_rep b).compl) =
      mk ∅ MeasurableSet.empty
  rw [le_iff_measure_diff_eq_zero]
  constructor
  · intro h0
    apply Quotient.sound
    change (rep a ∩ (rep b)ᶜ : Set Ω) =ᵐ[μ] (∅ : Set Ω)
    exact ae_eq_empty.2 (by rwa [← Set.sdiff_eq])
  · intro hq
    have hae : (rep a ∩ (rep b)ᶜ : Set Ω) =ᵐ[μ] (∅ : Set Ω) := Quotient.exact hq
    rw [Set.sdiff_eq, measure_congr hae, measure_empty]

/-- Completeness of `MeasureAlg`: every subset `A ⊆ MeasureAlg` has a least upper bound attained
by a countable union. -/
theorem exists_lub (A : Set MeasureAlg) :
    ∃ s : MeasureAlg, (∀ a ∈ A, le a s) ∧ ∀ u, (∀ a ∈ A, le a u) → le s u := by
  classical
  let C : Set ℝ :=
    {r | ∃ T : Set MeasureAlg, T ⊆ A ∧ T.Countable ∧ r = (μ (⋃ a ∈ T, rep a)).toReal}
  have hCne : C.Nonempty := ⟨0, ∅, empty_subset A, countable_empty, by simp⟩
  have hCbdd : BddAbove C := by
    refine ⟨1, ?_⟩
    rintro r ⟨T, _, _, rfl⟩
    have hle : μ (⋃ a ∈ T, rep a) ≤ μ Set.univ := measure_mono (subset_univ _)
    rw [μ_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  let M : ℝ := sSup C
  have hpick : ∀ n : ℕ, ∃ T : Set MeasureAlg, T ⊆ A ∧ T.Countable ∧
      M - 1 / ((n : ℝ) + 1) < (μ (⋃ a ∈ T, rep a)).toReal := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < M := sub_lt_self M (by positivity)
    obtain ⟨r, hrC, hrl⟩ := exists_lt_of_lt_csSup hCne hlt
    rcases hrC with ⟨T, hTA, hTc, rfl⟩
    exact ⟨T, hTA, hTc, hrl⟩
  choose T hTA hTc hTgt using hpick
  let Tall : Set MeasureAlg := ⋃ n : ℕ, T n
  have hTallA : Tall ⊆ A := iUnion_subset hTA
  have hTallc : Tall.Countable := countable_iUnion hTc
  let E : Set Ω := ⋃ a ∈ Tall, rep a
  have hEmeas : MeasurableSet E := MeasurableSet.biUnion hTallc fun a _ ↦ measurableSet_rep a
  have hEM : (μ E).toReal = M := by
    apply le_antisymm
    · exact le_csSup hCbdd ⟨Tall, hTallA, hTallc, rfl⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hsub : (⋃ a ∈ T n, rep a) ⊆ E :=
        biUnion_subset_biUnion_left (subset_iUnion T n)
      have hle : (μ (⋃ a ∈ T n, rep a)).toReal ≤ (μ E).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ E) (measure_mono hsub)
      linarith [hTgt n]
  let s : MeasureAlg := mk E hEmeas
  refine ⟨s, ?_, ?_⟩
  · intro a haA
    rw [← mk_rep a]
    change le (mk (rep a) (measurableSet_rep a)) (mk E hEmeas)
    rw [le_iff_measure_diff_eq_zero]
    have hleM : (μ (rep a ∪ E)).toReal ≤ M := by
      refine le_csSup hCbdd ⟨insert a Tall, insert_subset haA hTallA, hTallc.insert a, ?_⟩
      congr 1
      congr 1
      ext x
      simp [E]
    have hgeM : M ≤ (μ (rep a ∪ E)).toReal := by
      rw [← hEM]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono subset_union_right)
    have hEq_real : (μ (rep a ∪ E)).toReal = (μ E).toReal :=
      (le_antisymm hleM hgeM).trans hEM.symm
    have hEq : μ (rep a ∪ E) = μ E :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).1 hEq_real
    have hsplit : μ (rep a ∪ E) = μ (rep a \ E) + μ E := by
      have h1 : rep a ∪ E = (rep a \ E) ∪ E := (Set.sdiff_union_self).symm
      rw [h1, measure_union disjoint_sdiff_left hEmeas]
    rw [hsplit] at hEq
    exact ENNReal.add_right_inj (measure_ne_top μ E) |>.1 (by simpa using hEq)
  · intro u hu
    rw [← mk_rep u]
    change le (mk E hEmeas) (mk (rep u) (measurableSet_rep u))
    rw [le_iff_measure_diff_eq_zero]
    have hEq : E \ rep u = ⋃ a ∈ Tall, rep a \ rep u := by
      ext x
      simp only [E, Set.mem_sdiff, mem_iUnion]
      exact ⟨fun ⟨⟨a, ha, hxa⟩, hxu⟩ ↦ ⟨a, ha, hxa, hxu⟩,
        fun ⟨a, ha, hxa, hxu⟩ ↦ ⟨⟨a, ha, hxa⟩, hxu⟩⟩
    rw [hEq, measure_biUnion_null_iff hTallc]
    intro a haTall
    exact hu a (hTallA haTall)

end MeasureAlg

/-- The Stone space of the measure algebra of `{0, 1}^{Set ℝ}`: Boolean homomorphisms
`MeasureAlg → Bool` with the subspace topology from `MeasureAlg → Bool`, living in `Type 0`. -/
abbrev Space : Type :=
  {φ : MeasureAlg → Bool //
    φ MeasureAlg.bot = false ∧ φ MeasureAlg.top = true ∧
    (∀ a b, φ (MeasureAlg.sup a b) = (φ a || φ b)) ∧
    (∀ a b, φ (MeasureAlg.inf a b) = (φ a && φ b)) ∧
    (∀ a, φ (MeasureAlg.compl a) = !φ a)}

/-- The carrier of `Space` is closed in `MeasureAlg → Bool`. -/
private theorem isClosed_space_carrier :
    IsClosed {φ : MeasureAlg → Bool |
      φ MeasureAlg.bot = false ∧ φ MeasureAlg.top = true ∧
      (∀ a b, φ (MeasureAlg.sup a b) = (φ a || φ b)) ∧
      (∀ a b, φ (MeasureAlg.inf a b) = (φ a && φ b)) ∧
      (∀ a, φ (MeasureAlg.compl a) = !φ a)} := by
  have h1 : IsClosed {φ : MeasureAlg → Bool | φ MeasureAlg.bot = false} :=
    isClosed_eq (continuous_apply _) continuous_const
  have h2 : IsClosed {φ : MeasureAlg → Bool | φ MeasureAlg.top = true} :=
    isClosed_eq (continuous_apply _) continuous_const
  have h3 : IsClosed {φ : MeasureAlg → Bool |
      ∀ a b, φ (MeasureAlg.sup a b) = (φ a || φ b)} := by
    have hEq : {φ : MeasureAlg → Bool | ∀ a b, φ (MeasureAlg.sup a b) = (φ a || φ b)} =
        ⋂ a : MeasureAlg, ⋂ b : MeasureAlg,
          {φ : MeasureAlg → Bool | φ (MeasureAlg.sup a b) = (φ a || φ b)} := by
      ext φ; simp
    rw [hEq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply _) ?_
    have hpair : Continuous (fun φ : MeasureAlg → Bool ↦ (φ a, φ b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact (continuous_of_discreteTopology (α := Bool × Bool) (f := fun p ↦ p.1 || p.2)).comp hpair
  have h4 : IsClosed {φ : MeasureAlg → Bool |
      ∀ a b, φ (MeasureAlg.inf a b) = (φ a && φ b)} := by
    have hEq : {φ : MeasureAlg → Bool | ∀ a b, φ (MeasureAlg.inf a b) = (φ a && φ b)} =
        ⋂ a : MeasureAlg, ⋂ b : MeasureAlg,
          {φ : MeasureAlg → Bool | φ (MeasureAlg.inf a b) = (φ a && φ b)} := by
      ext φ; simp
    rw [hEq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply _) ?_
    have hpair : Continuous (fun φ : MeasureAlg → Bool ↦ (φ a, φ b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact (continuous_of_discreteTopology (α := Bool × Bool) (f := fun p ↦ p.1 && p.2)).comp hpair
  have h5 : IsClosed {φ : MeasureAlg → Bool | ∀ a, φ (MeasureAlg.compl a) = !φ a} := by
    have hEq : {φ : MeasureAlg → Bool | ∀ a, φ (MeasureAlg.compl a) = !φ a} =
        ⋂ a : MeasureAlg, {φ : MeasureAlg → Bool | φ (MeasureAlg.compl a) = !φ a} := by
      ext φ; simp
    rw [hEq]
    refine isClosed_iInter fun a ↦
      isClosed_eq (continuous_apply _)
        ((continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply a))
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- `MeasureAlgebraTwoToC.Space` is compact. -/
theorem compactSpace : CompactSpace Space :=
  isCompact_iff_compactSpace.1 isClosed_space_carrier.isCompact

/-- `MeasureAlgebraTwoToC.Space` is Hausdorff. -/
theorem t2Space : T2Space Space := inferInstance

/-- `MeasureAlgebraTwoToC.Space` is zero-dimensional. -/
theorem zeroDimensionalSpace : ZeroDimensionalSpace Space := inferInstance

/-- The basic clopen set `[a]` in `Space` associated to `a : MeasureAlg`. -/
def clopen (a : MeasureAlg) : Set Space := {φ : Space | φ.val a = true}

/-- `clopen a` is clopen in `Space`. -/
theorem isClopen_clopen (a : MeasureAlg) : IsClopen (clopen a) := by
  have hcont : Continuous fun φ : Space ↦ φ.val a :=
    (continuous_apply a).comp continuous_subtype_val
  have hEq : clopen a = (fun φ : Space ↦ φ.val a) ⁻¹' {true} := rfl
  rw [hEq]
  exact ⟨isClosed_singleton.preimage hcont, (isOpen_discrete _).preimage hcont⟩

/-- `clopen` is monotone with respect to `MeasureAlg.le`. -/
theorem clopen_mono {a b : MeasureAlg} (hab : MeasureAlg.le a b) : clopen a ⊆ clopen b := by
  intro φ hφ
  have hsup : MeasureAlg.sup a b = b := MeasureAlg.sup_eq_right_of_le hab
  have hval := φ.property.2.2.1 a b
  rw [hsup, hφ] at hval
  change φ.val b = true
  simpa using hval

/-- `clopen (inf a b) = clopen a ∩ clopen b`. -/
theorem clopen_inf (a b : MeasureAlg) : clopen (MeasureAlg.inf a b) = clopen a ∩ clopen b := by
  ext φ
  simp only [clopen, mem_ofPred_eq, mem_inter_iff, φ.property.2.2.2.1 a b, Bool.and_eq_true]

/-- `clopen (compl a) = (clopen a)ᶜ`. -/
theorem clopen_compl (a : MeasureAlg) : clopen (MeasureAlg.compl a) = (clopen a)ᶜ := by
  ext φ
  simp only [clopen, mem_ofPred_eq, mem_compl_iff, φ.property.2.2.2.2 a, Bool.not_eq_true',
    Bool.eq_false_iff]

/-- `clopen bot = ∅`. -/
theorem clopen_bot : clopen MeasureAlg.bot = ∅ := by
  ext φ
  simp only [clopen, mem_ofPred_eq, mem_empty_iff_false, iff_false, φ.property.1]
  exact Bool.false_ne_true

/-- Stone nonemptiness: every nonzero element `a ≠ bot` of `MeasureAlg` belongs to some
ultrafilter `φ ∈ clopen a`. -/
theorem exists_mem_clopen {a : MeasureAlg} (ha : a ≠ MeasureAlg.bot) :
    (clopen a).Nonempty := by
  classical
  let F : Filter Ω := ae μ ⊓ 𝓟 (MeasureAlg.rep a)
  have hFne : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hemp
    have hmem : (∅ : Set Ω) ∈ F := hemp ▸ Filter.empty_mem_iff_bot.2 rfl
    rcases Filter.mem_inf_iff.1 hmem with ⟨s, hsae, t, htP, hst⟩
    have hsub : MeasureAlg.rep a ⊆ sᶜ := fun x hx hxs ↦ by
      have hx0 : x ∈ (∅ : Set Ω) := hst ▸ ⟨hxs, htP hx⟩
      exact hx0
    have hzero : μ (MeasureAlg.rep a) = 0 :=
      measure_mono_null hsub (mem_ae_iff.1 hsae)
    apply ha
    rw [← MeasureAlg.val_eq_zero_iff, MeasureAlg.val_eq_toReal, hzero, ENNReal.toReal_zero]
  let u : Ultrafilter Ω := Ultrafilter.of F
  have hu_le : (u : Filter Ω) ≤ ae μ := (Ultrafilter.of_le F).trans inf_le_left
  have hu_rep : MeasureAlg.rep a ∈ u :=
    (Ultrafilter.of_le F) (Filter.mem_inf_of_right (mem_principal_self _))
  have hae_iff : ∀ {s t : Set Ω}, s =ᵐ[μ] t → (s ∈ u ↔ t ∈ u) := by
    intro s t hst
    have hmem : {x : Ω | x ∈ s ↔ x ∈ t} ∈ u := hu_le hst
    constructor
    · intro hs
      exact Filter.mem_of_superset (Filter.inter_mem hs hmem) fun x ⟨hxs, hxeq⟩ ↦ hxeq.1 hxs
    · intro ht
      exact Filter.mem_of_superset (Filter.inter_mem ht hmem) fun x ⟨hxt, hxeq⟩ ↦ hxeq.2 hxt
  let φ : MeasureAlg → Bool := fun x ↦ decide (MeasureAlg.rep x ∈ u)
  have hφ_mk : ∀ (s : Set Ω) (hs : MeasurableSet s), φ (MeasureAlg.mk s hs) = decide (s ∈ u) :=
    fun s hs ↦ by
      simp only [φ, decide_eq_decide]
      exact hae_iff (MeasureAlg.rep_mk_ae s hs)
  have hφ_prop :
      φ MeasureAlg.bot = false ∧ φ MeasureAlg.top = true ∧
      (∀ x y, φ (MeasureAlg.sup x y) = (φ x || φ y)) ∧
      (∀ x y, φ (MeasureAlg.inf x y) = (φ x && φ y)) ∧
      (∀ x, φ (MeasureAlg.compl x) = !φ x) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [MeasureAlg.bot, hφ_mk, decide_eq_false_iff_not]
      exact Ultrafilter.empty_notMem
    · rw [MeasureAlg.top, hφ_mk, decide_eq_true_eq]
      exact Filter.univ_mem
    · intro x y
      rw [← MeasureAlg.mk_rep x, ← MeasureAlg.mk_rep y]
      change φ (MeasureAlg.mk (MeasureAlg.rep x ∪ MeasureAlg.rep y) _) =
        (φ (MeasureAlg.mk (MeasureAlg.rep x) _) || φ (MeasureAlg.mk (MeasureAlg.rep y) _))
      rw [hφ_mk, hφ_mk, hφ_mk]
      by_cases hx : MeasureAlg.rep x ∈ u <;> by_cases hy : MeasureAlg.rep y ∈ u <;>
        simp [Ultrafilter.union_mem_iff, hx, hy]
    · intro x y
      rw [← MeasureAlg.mk_rep x, ← MeasureAlg.mk_rep y]
      change φ (MeasureAlg.mk (MeasureAlg.rep x ∩ MeasureAlg.rep y) _) =
        (φ (MeasureAlg.mk (MeasureAlg.rep x) _) && φ (MeasureAlg.mk (MeasureAlg.rep y) _))
      rw [hφ_mk, hφ_mk, hφ_mk]
      have hinter : (MeasureAlg.rep x ∩ MeasureAlg.rep y ∈ u) ↔
          (MeasureAlg.rep x ∈ u ∧ MeasureAlg.rep y ∈ u) := Filter.inter_mem_iff
      by_cases hx : MeasureAlg.rep x ∈ u <;> by_cases hy : MeasureAlg.rep y ∈ u <;>
        simp [hinter, hx, hy]
    · intro x
      rw [← MeasureAlg.mk_rep x]
      change φ (MeasureAlg.mk (MeasureAlg.rep x)ᶜ _) = !φ (MeasureAlg.mk (MeasureAlg.rep x) _)
      rw [hφ_mk, hφ_mk]
      by_cases hx : MeasureAlg.rep x ∈ u <;> simp [Ultrafilter.compl_mem_iff_notMem, hx]
  refine ⟨⟨φ, hφ_prop⟩, ?_⟩
  change decide (MeasureAlg.rep a ∈ u) = true
  exact decide_eq_true hu_rep

/-- The family `{clopen a | a : MeasureAlg}` is a topological basis of `Space`. -/
theorem isTopologicalBasis_clopen : IsTopologicalBasis (range clopen) := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨a, rfl⟩; exact (isClopen_clopen a).isOpen) ?_
  intro φ W hφW hWo
  rw [isOpen_induced_iff] at hWo
  rcases hWo with ⟨V, hVo, rfl⟩
  obtain ⟨F, t, ht, hFt⟩ := isOpen_pi_iff.1 hVo φ.val hφW
  have hbuild : ∀ G : Finset MeasureAlg,
      ∃ c : MeasureAlg, φ ∈ clopen c ∧
        ∀ ψ ∈ clopen c, ∀ a ∈ G, ψ.val a = φ.val a := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      exact ⟨MeasureAlg.top, φ.property.2.1, fun _ _ _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
    | @insert a G' ha ih =>
      obtain ⟨c, hφc, hc⟩ := ih
      let a' : MeasureAlg := if φ.val a = true then a else MeasureAlg.compl a
      have hφa' : φ ∈ clopen a' := by
        dsimp only [a']
        cases h : φ.val a
        · simp [clopen, φ.property.2.2.2.2, h]
        · simp [clopen, h]
      refine ⟨MeasureAlg.inf a' c, ?_, fun ψ hψ b hb ↦ ?_⟩
      · rw [clopen_inf]
        exact ⟨hφa', hφc⟩
      · rw [clopen_inf] at hψ
        rcases Finset.mem_insert.1 hb with rfl | hbG'
        · have h1 := hψ.1
          dsimp only [a'] at h1
          cases h : φ.val b
          · simp only [h, Bool.false_eq_true, ite_false] at h1
            rw [clopen_compl] at h1
            exact Bool.eq_false_iff.2 h1
          · simp only [h, ite_true] at h1
            exact h1
        · exact hc ψ hψ.2 b hbG'
  obtain ⟨c, hφc, hc⟩ := hbuild F
  refine ⟨clopen c, ⟨c, rfl⟩, hφc, fun ψ hψ ↦ hFt fun a haF ↦ ?_⟩
  rw [hc ψ hψ a haF]
  exact (ht a haF).2

/-- `MeasureAlgebraTwoToC.Space` is extremally disconnected. -/
theorem extremallyDisconnected : ExtremallyDisconnected Space := ⟨fun U hUo ↦ by
  let A : Set MeasureAlg := {a : MeasureAlg | clopen a ⊆ U}
  obtain ⟨s, hs_ub, hs_lub⟩ := MeasureAlg.exists_lub A
  have hcl : closure U = clopen s := by
    apply Subset.antisymm
    · refine closure_minimal (fun φ hφU ↦ ?_) (isClopen_clopen s).isClosed
      obtain ⟨_, ⟨a, rfl⟩, hφa, haU⟩ := isTopologicalBasis_clopen.isOpen_iff.1 hUo φ hφU
      exact clopen_mono (hs_ub a haU) hφa
    · intro φ hφs
      rw [mem_closure_iff]
      intro W hWo hφW
      obtain ⟨_, ⟨b, rfl⟩, hφb, hbW⟩ := isTopologicalBasis_clopen.isOpen_iff.1 hWo φ hφW
      by_contra hdisj
      have hdisj' : ∀ a ∈ A, MeasureAlg.le a (MeasureAlg.compl b) := by
        intro a haA
        rw [MeasureAlg.le_iff_inf_compl_eq_bot]
        by_contra hne
        obtain ⟨ψ, hψ⟩ := exists_mem_clopen hne
        have hcomp : MeasureAlg.compl (MeasureAlg.compl b) = b := by
          rw [← MeasureAlg.mk_rep b]
          apply Quotient.sound
          simp [compl_compl]
        rw [hcomp, clopen_inf] at hψ
        exact hdisj ⟨ψ, hbW hψ.2, haA hψ.1⟩
      have hs_le : MeasureAlg.le s (MeasureAlg.compl b) := hs_lub (MeasureAlg.compl b) hdisj'
      have hφnb : φ ∈ clopen (MeasureAlg.compl b) := clopen_mono hs_le hφs
      rw [clopen_compl] at hφnb
      exact hφnb hφb
  rw [hcl]
  exact (isClopen_clopen s).isOpen⟩

/-- `MeasureAlgebraTwoToC.Space` satisfies the countable chain condition. -/
theorem countableChainCondition :
    ∀ S : Set (Set Space), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable := by
  classical
  intro S hSo hSdisj
  have hpick : ∀ U : S, ∃ a : MeasureAlg, clopen a ⊆ U.val ∧ a ≠ MeasureAlg.bot := by
    intro U
    obtain ⟨φ, hφU⟩ := (hSo U.val U.property).2
    obtain ⟨_, ⟨a, rfl⟩, hφa, haU⟩ :=
      isTopologicalBasis_clopen.isOpen_iff.1 (hSo U.val U.property).1 φ hφU
    refine ⟨a, haU, fun hbot ↦ ?_⟩
    rw [hbot, clopen_bot] at hφa
    exact hφa
  choose a haSub haNe using hpick
  have haPos : ∀ U : S, 0 < MeasureAlg.val (a U) := fun U ↦ by
    rw [MeasureAlg.val_eq_toReal]
    exact lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm fun h0 ↦ haNe U ((MeasureAlg.val_eq_zero_iff _).1
        (by rw [MeasureAlg.val_eq_toReal]; exact h0)))
  have haDisj : ∀ {U V : S}, U ≠ V → μ (MeasureAlg.rep (a U) ∩ MeasureAlg.rep (a V)) = 0 := by
    intro U V hUV
    have hbot : MeasureAlg.inf (a U) (a V) = MeasureAlg.bot := by
      by_contra hne
      obtain ⟨φ, hφ⟩ := exists_mem_clopen hne
      rw [clopen_inf] at hφ
      have hne' : U.val ≠ V.val := fun h ↦ hUV (Subtype.ext h)
      exact (disjoint_left.1 (hSdisj U.property V.property hne')) (haSub U hφ.1) (haSub V hφ.2)
    have h0 := (MeasureAlg.val_eq_zero_iff _).2 hbot
    rw [← MeasureAlg.mk_rep (a U), ← MeasureAlg.mk_rep (a V)] at h0
    change MeasureAlg.val (MeasureAlg.mk (MeasureAlg.rep (a U) ∩ MeasureAlg.rep (a V)) _) = 0 at h0
    rw [MeasureAlg.val_mk, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top μ _)
  let Sn : ℕ → Set S := fun n ↦ {U : S | 1 / ((n : ℝ) + 1) ≤ MeasureAlg.val (a U)}
  have hSn_fin : ∀ n : ℕ, (Sn n).Finite := by
    intro n
    by_contra hinf
    have hinf' : (Sn n).Infinite := hinf
    obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq (n + 2)
    have hsum_le : ∑ U ∈ F, μ (MeasureAlg.rep (a U)) ≤ 1 := by
      have hle_ind : ∀ G : Finset S,
          ∑ U ∈ G, μ (MeasureAlg.rep (a U)) = μ (⋃ U ∈ G, MeasureAlg.rep (a U)) := by
        intro G
        induction G using Finset.induction_on with
        | empty => simp
        | @insert U G' hUG' ih =>
          rw [Finset.sum_insert hUG', ih, Finset.set_biUnion_insert]
          have hmeasG' : MeasurableSet (⋃ V ∈ G', MeasureAlg.rep (a V)) :=
            G'.finite_toSet.measurableSet_biUnion fun V _ ↦ MeasureAlg.measurableSet_rep (a V)
          have hnull : μ (MeasureAlg.rep (a U) ∩ ⋃ V ∈ G', MeasureAlg.rep (a V)) = 0 := by
            rw [inter_iUnion₂]
            exact (measure_biUnion_null_iff G'.countable_toSet).2 fun V hVG' ↦
              haDisj fun heq ↦ hUG' (heq ▸ hVG')
          have hadd := measure_union_add_inter (μ := μ) (s := MeasureAlg.rep (a U)) hmeasG'
          rw [hnull, add_zero] at hadd
          exact hadd.symm
      rw [hle_ind F, ← μ_univ]
      exact measure_mono (subset_univ _)
    have hsum_real : ∑ U ∈ F, MeasureAlg.val (a U) ≤ 1 := by
      have h1 : (∑ U ∈ F, μ (MeasureAlg.rep (a U))).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
      rw [ENNReal.toReal_sum (fun U _ ↦ measure_ne_top μ _), ENNReal.toReal_one] at h1
      simpa only [MeasureAlg.val_eq_toReal] using h1
    have hsum_ge : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ∑ U ∈ F, MeasureAlg.val (a U) := by
      calc
        (F.card : ℝ) * (1 / ((n : ℝ) + 1)) = ∑ _U ∈ F, (1 / ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ U ∈ F, MeasureAlg.val (a U) :=
          Finset.sum_le_sum fun U hUF ↦ hFsub hUF
    rw [hFcard] at hsum_ge
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : ((n + 2 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      have h2 := hsum_ge.trans hsum_real
      rwa [mul_one_div] at h2
    rw [div_le_one hpos] at h1
    push_cast at h1
    linarith
  have huniv : (Set.univ : Set S) = ⋃ n : ℕ, Sn n := by
    ext U
    simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (haPos U)
    exact ⟨n, le_of_lt hn⟩
  have hSc : (Set.univ : Set S).Countable := by
    rw [huniv]
    exact countable_iUnion fun n ↦ (hSn_fin n).countable
  have : Countable S := countable_univ_iff.1 hSc
  exact Set.countable_coe_iff.1 inferInstance

/-- Coordinate cylinder `{ω : Ω | ω i = true}` for `i : Idx`. -/
def cyl (i : Idx) : Set Ω := {ω : Ω | ω i = true}

/-- Each coordinate cylinder is measurable. -/
theorem measurableSet_cyl (i : Idx) : MeasurableSet (cyl i) :=
  (measurableSet_singleton true).preimage (measurable_pi_apply i)

/-- The clopen set in `Space` corresponding to the `i`-th coordinate cylinder. -/
def coordClopen (i : Idx) : Set Space := clopen (MeasureAlg.mk (cyl i) (measurableSet_cyl i))

/-- Distinct indices yield distinct coordinate clopen sets (since `μ (cyl i \ cyl j) = 1 / 4`). -/
theorem coordClopen_injective : Injective coordClopen := by
  classical
  intro i j hij
  by_contra hne
  let d : MeasureAlg := MeasureAlg.inf (MeasureAlg.mk (cyl i) (measurableSet_cyl i))
    (MeasureAlg.compl (MeasureAlg.mk (cyl j) (measurableSet_cyl j)))
  have hdiff_eq : cyl i ∩ (cyl j)ᶜ =
      Set.pi ({i, j} : Finset Idx) (fun k ↦ if k = i then {true} else {false}) := by
    ext ω
    simp only [cyl, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_pi, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hi, hj⟩ k (rfl | rfl)
      · simp [hi]
      · simp [Ne.symm hne, Bool.eq_false_iff.2 hj]
    · intro h
      have h1 := h i (Or.inl rfl)
      have h2 := h j (Or.inr rfl)
      simp only [ite_true, mem_singleton_iff] at h1
      simp only [Ne.symm hne, ite_false, mem_singleton_iff] at h2
      exact ⟨h1, by simp [h2]⟩
  have hμdiff : μ (cyl i ∩ (cyl j)ᶜ) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
    rw [hdiff_eq, μ, Measure.infinitePi_pi (fun _ : Idx ↦ coin)
      (fun k _ ↦ by split_ifs <;> exact measurableSet_singleton _)]
    rw [Finset.prod_pair hne]
    simp [coin, Ne.symm hne]
  have hd_ne : d ≠ MeasureAlg.bot := by
    intro hbot
    have h0 := (MeasureAlg.val_eq_zero_iff d).2 hbot
    change MeasureAlg.val (MeasureAlg.mk (cyl i ∩ (cyl j)ᶜ)
      ((measurableSet_cyl i).inter (measurableSet_cyl j).compl)) = 0 at h0
    rw [MeasureAlg.val_mk, hμdiff, ENNReal.toReal_mul] at h0
    norm_num at h0
  obtain ⟨φ, hφ⟩ := exists_mem_clopen hd_ne
  rw [clopen_inf, clopen_compl] at hφ
  change φ ∈ coordClopen i ∧ φ ∉ coordClopen j at hφ
  rw [hij] at hφ
  exact hφ.2 hφ.1

/-- `MeasureAlgebraTwoToC.Space` has weight strictly greater than `𝔠`: a compact space with a
basis `B` of size `≤ 𝔠` has at most `#(Finset B) ≤ 𝔠` clopen sets, whereas `Space` has `2 ^ 𝔠`
distinct clopen sets `coordClopen i`. -/
theorem not_weightAtMostContinuum : ¬WeightAtMostContinuum Space := by
  classical
  have : CompactSpace Space := compactSpace
  rintro ⟨⟨B, hB, hBcard⟩⟩
  have hcov : ∀ i : Idx, ∃ F : Finset B, coordClopen i = ⋃ V ∈ F, V.val := by
    intro i
    have hcl : IsClopen (coordClopen i) := isClopen_clopen _
    let sub : Set B := {V : B | V.val ⊆ coordClopen i}
    have hopenCov : coordClopen i ⊆ ⋃ V : sub, V.val.val := by
      intro φ hφ
      obtain ⟨U, hUB, hφU, hUsub⟩ := hB.isOpen_iff.1 hcl.isOpen φ hφ
      exact mem_iUnion.2 ⟨⟨⟨U, hUB⟩, hUsub⟩, hφU⟩
    obtain ⟨t, ht⟩ := hcl.isClosed.isCompact.elim_finite_subcover
      (fun V : sub ↦ V.val.val) (fun V ↦ hB.isOpen V.val.property) hopenCov
    refine ⟨t.image Subtype.val, Subset.antisymm ?_ ?_⟩
    · intro φ hφ
      obtain ⟨V, hVt, hφV⟩ := mem_iUnion₂.1 (ht hφ)
      exact mem_iUnion₂.2 ⟨V.val, Finset.mem_image_of_mem _ hVt, hφV⟩
    · intro φ hφ
      obtain ⟨V, hVt, hφV⟩ := mem_iUnion₂.1 hφ
      rcases Finset.mem_image.1 hVt with ⟨W, _, rfl⟩
      exact W.property hφV
  choose F hF using hcov
  have hFinj : Injective F := fun i j hij ↦ by
    apply coordClopen_injective
    rw [hF i, hF j, hij]
  have hfinset : #(Finset B) ≤ 𝔠 := by
    by_cases hinf : Infinite B
    · rw [Cardinal.mk_finset_of_infinite]
      exact hBcard
    · have : Finite B := not_infinite_iff_finite.1 hinf
      have : Countable (Finset B) := inferInstance
      exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  have hle : (2 : Cardinal) ^ 𝔠 ≤ 𝔠 := by
    calc
      (2 : Cardinal) ^ 𝔠 = #Idx := by rw [Idx, Cardinal.mk_set, Cardinal.mk_real]
      _ ≤ #(Finset B) := Cardinal.mk_le_of_injective hFinj
      _ ≤ 𝔠 := hfinset
  exact not_lt_of_ge hle (Cardinal.cantor 𝔠)

/-- `MeasureAlgebraTwoToC.Space` is not separable (every separable regular space has weight
`≤ 𝔠`). -/
theorem not_separableSpace : ¬SeparableSpace Space := fun _ ↦
  have : CompactSpace Space := compactSpace
  not_weightAtMostContinuum CompactHausdorff.separable_regular_weightAtMostContinuum

/-- `MeasureAlgebraTwoToC.Space` is infinite (every finite compact Hausdorff space has weight
`≤ 𝔠`). -/
theorem infinite : Infinite Space := by
  by_contra h
  have : Finite Space := not_infinite_iff_finite.1 h
  have : CompactSpace Space := compactSpace
  have hcard : #Space ≤ 𝔠 :=
    Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  exact not_weightAtMostContinuum
    (CompactHausdorff.compact_t2_cardinalityAtMostContinuum_weight hcard)

/-- `MeasureAlgebraTwoToC.Space` is nonempty. -/
theorem nonempty : Nonempty Space :=
  have : Infinite Space := infinite
  inferInstance

/-- `MeasureAlgebraTwoToC.Space` is nontrivial. -/
theorem nontrivial : Nontrivial Space :=
  have : Infinite Space := infinite
  inferInstance

/-- `MeasureAlgebraTwoToC.Space` is not finite. -/
theorem not_finite : ¬Finite Space :=
  not_finite_iff_infinite.2 infinite

/-- `MeasureAlgebraTwoToC.Space` is an F-space. -/
theorem fSpace : FSpace Space :=
  have : ExtremallyDisconnected Space := extremallyDisconnected
  CompactHausdorff.extremallyDisconnected_fSpace

/-- `MeasureAlgebraTwoToC.Space` contains a copy of `βℕ`. -/
theorem containsBetaNat : ContainsBetaNat Space :=
  have : CompactSpace Space := compactSpace
  have : FSpace Space := fSpace
  CompactHausdorff.fSpace_compact_t2_infinite_containsBetaNat not_finite

/-- `MeasureAlgebraTwoToC.Space` has no nontrivial convergent sequence. -/
theorem not_hasNontrivialConvergentSequence : ¬HasNontrivialConvergentSequence Space :=
  have : CompactSpace Space := compactSpace
  have : FSpace Space := fSpace
  CompactHausdorff.fSpace_completelyRegular_t2_not_hasNontrivialConvergentSequence

/-- `MeasureAlgebraTwoToC.Space` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace Space := fun _ ↦
  not_separableSpace (CompactHausdorff.scattered_ccc_separable countableChainCondition)

/-- `MeasureAlgebraTwoToC.Space` is not connected. -/
theorem not_preconnectedSpace : ¬PreconnectedSpace Space := by
  have : Nontrivial Space := nontrivial
  exact not_preconnectedSpace_of_nontrivial

/-- `MeasureAlgebraTwoToC.Space` has cardinality strictly greater than `𝔠`. -/
theorem not_cardinalityAtMostContinuum : ¬(#Space ≤ 𝔠) :=
  have : ContainsBetaNat Space := containsBetaNat
  CompactHausdorff.containsBetaNat_not_cardinalityAtMostContinuum

end MeasureAlgebraTwoToC

/-! ## Part 3: Connected hereditarily paracompact Eberlein comb (`Eb ∧ C_1 ∧ hPar ∧ C ∧ ¬Met`) -/

namespace ConnectedEberleinComb

/-- Underlying point type of the connected Eberlein comb in `Type 0`: a base coordinate
`base ∈ [0, 1]` and a hair height `height ∈ [0, 1]`. -/
structure Space : Type where
  /-- Base coordinate along `[0, 1]`. -/
  base : I
  /-- Height coordinate along the hair `{base} × [0, 1]`. -/
  height : I

/-- Embedding of `Space` into `c₀(Option [0, 1]) ⊆ (Option [0, 1] → ℝ)`: the `none` coordinate
records `base`, and the `some u` coordinate is `height` when `u = base` and `0` otherwise. -/
def emb (x : Space) : Option I → ℝ
  | none => (x.base : ℝ)
  | some u => if u = x.base then (x.height : ℝ) else 0

/-- `emb` is injective. -/
theorem emb_injective : Injective emb := by
  intro x y h
  have hbase : x.base = y.base := by
    apply Subtype.ext
    simpa [emb] using congrFun h none
  have hheight : x.height = y.height := by
    apply Subtype.ext
    have hs := congrFun h (some x.base)
    simpa [emb, hbase] using hs
  cases x; cases y; simp only [Space.mk.injEq]; exact ⟨hbase, hheight⟩

/-- Topology on `Space`, induced from the pointwise topology on `Option [0, 1] → ℝ` via `emb`. -/
instance instTopologicalSpace : TopologicalSpace Space :=
  TopologicalSpace.induced emb inferInstance

/-- `emb` is a topological embedding. -/
theorem isEmbedding_emb : IsEmbedding emb :=
  ⟨⟨rfl⟩, emb_injective⟩

/-- `emb` is continuous. -/
theorem continuous_emb : Continuous emb :=
  isEmbedding_emb.continuous

/-- The base projection `Space → [0, 1]` is continuous. -/
theorem continuous_base : Continuous Space.base := by
  refine continuous_induced_rng.2 ?_
  have hEq : (Subtype.val : I → ℝ) ∘ Space.base = (fun p : Option I → ℝ ↦ p none) ∘ emb := rfl
  rw [hEq]
  exact (continuous_apply (none : Option I)).comp continuous_emb

/-- Every `emb x` has support of size at most `2`, hence vanishes at infinity (`c₀`). -/
theorem finite_support_emb (x : Space) (ε : ℝ) (hε : 0 < ε) :
    {γ : Option I | ε ≤ |emb x γ|}.Finite := by
  refine (({none, some x.base} : Set (Option I)).toFinite).subset fun γ hγ ↦ ?_
  cases γ with
  | none => exact Or.inl rfl
  | some u =>
    by_cases hu : u = x.base
    · exact Or.inr (by simp [hu])
    · simp only [mem_ofPred_eq, emb, hu, ite_false, abs_zero] at hγ
      exact False.elim (not_le_of_gt hε hγ)

/-- Characterization of `range emb` as a closed subset of the compact cube `[0, 1]^{Option I}`. -/
private theorem range_emb_eq :
    range emb =
      {f : Option I → ℝ |
        f none ∈ Icc (0 : ℝ) 1 ∧
        (∀ u : I, f (some u) ∈ Icc (0 : ℝ) 1) ∧
        (∀ u : I, (f none - (u : ℝ)) * f (some u) = 0)} := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x.base.property, fun u ↦ ?_, fun u ↦ ?_⟩
    · dsimp only [emb]
      split_ifs
      · exact x.height.property
      · exact ⟨le_rfl, zero_le_one⟩
    · dsimp only [emb]
      split_ifs with hu
      · subst hu; simp
      · simp
  · rintro ⟨hf0, hf1, hf2⟩
    let t : I := ⟨f none, hf0⟩
    let s : I := ⟨f (some t), hf1 t⟩
    refine ⟨⟨t, s⟩, ?_⟩
    funext γ
    cases γ with
    | none => rfl
    | some u =>
      dsimp only [emb]
      split_ifs with hu
      · subst hu; rfl
      · have hne : f none - (u : ℝ) ≠ 0 :=
          sub_ne_zero.2 fun h ↦ hu (Subtype.ext h.symm)
        exact (mul_eq_zero.1 (hf2 u)).resolve_left hne |>.symm

/-- `range emb` is closed in `Option I → ℝ`. -/
private theorem isClosed_range_emb : IsClosed (range emb) := by
  rw [range_emb_eq]
  have h1 : IsClosed {f : Option I → ℝ | f none ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (continuous_apply none)
  have h2 : IsClosed {f : Option I → ℝ | ∀ u : I, f (some u) ∈ Icc (0 : ℝ) 1} := by
    have hEq : {f : Option I → ℝ | ∀ u : I, f (some u) ∈ Icc (0 : ℝ) 1} =
        ⋂ u : I, {f : Option I → ℝ | f (some u) ∈ Icc (0 : ℝ) 1} := by
      ext f; simp
    rw [hEq]
    exact isClosed_iInter fun u ↦ isClosed_Icc.preimage (continuous_apply (some u))
  have h3 : IsClosed {f : Option I → ℝ | ∀ u : I, (f none - (u : ℝ)) * f (some u) = 0} := by
    have hEq : {f : Option I → ℝ | ∀ u : I, (f none - (u : ℝ)) * f (some u) = 0} =
        ⋂ u : I, {f : Option I → ℝ | (f none - (u : ℝ)) * f (some u) = 0} := by
      ext f; simp
    rw [hEq]
    exact isClosed_iInter fun u ↦
      isClosed_eq (((continuous_apply none).sub continuous_const).mul (continuous_apply (some u)))
        continuous_const
  exact h1.inter (h2.inter h3)

/-- `ConnectedEberleinComb.Space` is compact. -/
theorem compactSpace : CompactSpace Space := by
  have hsub : range emb ⊆ Set.pi Set.univ fun _ : Option I ↦ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, rfl⟩ γ _
    cases γ with
    | none => exact x.base.property
    | some u =>
      dsimp only [emb]
      split_ifs
      · exact x.height.property
      · exact ⟨le_rfl, zero_le_one⟩
  have hK : IsCompact (range emb) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_range_emb hsub
  have hK' : IsCompact (Set.univ : Set Space) :=
    isEmbedding_emb.isCompact_iff.2 (by simpa only [image_univ] using hK)
  exact ⟨hK'⟩

/-- `ConnectedEberleinComb.Space` is Hausdorff. -/
theorem t2Space : T2Space Space := isEmbedding_emb.t2Space

/-- `ConnectedEberleinComb.Space` is nonempty. -/
theorem nonempty : Nonempty Space := ⟨⟨0, 0⟩⟩

/-- `ConnectedEberleinComb.Space` is nontrivial. -/
theorem nontrivial : Nontrivial Space :=
  ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ zero_ne_one (congrArg (fun x : Space ↦ (x.base : ℝ)) h)⟩⟩

/-- `ConnectedEberleinComb.Space` is an Eberlein compactum. -/
theorem eberleinCompactSpace : EberleinCompactSpace Space :=
  ⟨⟨compactSpace, t2Space, Option I, emb, isEmbedding_emb, finite_support_emb⟩⟩

/-- Basic open hair set `{x : Space | x.base = t ∧ 0 < (x.height : ℝ)}`. -/
def openHair (t : I) : Set Space := {x : Space | x.base = t ∧ 0 < (x.height : ℝ)}

/-- Each open hair `{t} × (0, 1]` is open in `Space`. -/
theorem isOpen_openHair (t : I) : IsOpen (openHair t) := by
  have hEq : openHair t = (fun x : Space ↦ emb x (some t)) ⁻¹' Ioi 0 := by
    ext x
    simp only [openHair, mem_ofPred_eq, mem_preimage, mem_Ioi, emb]
    by_cases h : t = x.base
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hEq]
  exact isOpen_Ioi.preimage ((continuous_apply (some t)).comp continuous_emb)

/-- Basic open neighborhood around a base point `⟨t, 0⟩` of radius `r > 0`. -/
def baseNhd (t : I) (r : ℝ) : Set Space :=
  {x : Space | |(x.base : ℝ) - (t : ℝ)| < r ∧ (x.base = t → (x.height : ℝ) < r)}

/-- `baseNhd t r` is open in `Space` whenever `0 < r`. -/
theorem isOpen_baseNhd (t : I) {r : ℝ} (hr : 0 < r) : IsOpen (baseNhd t r) := by
  have hEq : baseNhd t r =
      ((fun x : Space ↦ |(x.base : ℝ) - (t : ℝ)|) ⁻¹' Iio r) ∩
      ((fun x : Space ↦ emb x (some t)) ⁻¹' Iio r) := by
    ext x
    simp only [baseNhd, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, emb]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      split_ifs with h
      · exact h2 h.symm
      · exact hr
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h ↦ ?_⟩
      simpa [h] using h2
  rw [hEq]
  have hc1 : Continuous (fun x : Space ↦ |(x.base : ℝ) - (t : ℝ)|) :=
    ((continuous_subtype_val.comp continuous_base).sub continuous_const).abs
  have hc2 : Continuous (fun x : Space ↦ emb x (some t)) :=
    (continuous_apply (some t)).comp continuous_emb
  exact (isOpen_Iio.preimage hc1).inter (isOpen_Iio.preimage hc2)

/-- Every open neighborhood of `⟨t, 0⟩` contains `baseNhd t r` for some `r > 0`. -/
theorem exists_baseNhd_subset {t : I} {U : Set Space} (hUo : IsOpen U)
    (htU : (⟨t, 0⟩ : Space) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ baseNhd t r ⊆ U := by
  classical
  rw [isOpen_induced_iff] at hUo
  rcases hUo with ⟨V, hVo, rfl⟩
  obtain ⟨F, s, hs, hFs⟩ := isOpen_pi_iff.1 hVo (emb ⟨t, 0⟩) htU
  have hε : ∀ γ ∈ F, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (emb ⟨t, 0⟩ γ) δ ⊆ s γ := fun γ hγ ↦
    Metric.isOpen_iff.1 (hs γ hγ).1 (emb ⟨t, 0⟩ γ) (hs γ hγ).2
  choose δ hδpos hδsub using hε
  let G : Finset I := F.biUnion fun γ ↦ match γ with
    | none => ∅
    | some u => if u = t then ∅ else {u}
  have hGne : ∀ u ∈ G, u ≠ t := by
    intro u hu
    rcases Finset.mem_biUnion.1 hu with ⟨γ, _, hγu⟩
    cases γ with
    | none => simp at hγu
    | some v =>
      dsimp only at hγu
      split_ifs at hγu with hv
      · simp at hγu
      · rw [Finset.mem_singleton] at hγu
        exact hγu ▸ hv
  have hδmin : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ γ (hγ : γ ∈ F), r₁ ≤ δ γ hγ := by
    by_cases hFne : F.Nonempty
    · let img : Finset ℝ := F.attach.image fun γ ↦ δ γ.val γ.property
      have himg : img.Nonempty := (Finset.attach_nonempty_iff.2 hFne).image _
      refine ⟨img.min' himg, ?_, fun γ hγ ↦ ?_⟩
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.1 (Finset.min'_mem img himg)
        rw [← hp]
        exact hδpos p.val p.property
      · exact Finset.min'_le img _ (Finset.mem_image.2 ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      exact ⟨1, zero_lt_one, fun γ hγ ↦ False.elim (by simp [hFne] at hγ)⟩
  have hsep : ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ u ∈ G, r₂ ≤ |(u : ℝ) - (t : ℝ)| := by
    by_cases hGne' : G.Nonempty
    · let img : Finset ℝ := G.image fun u : I ↦ |(u : ℝ) - (t : ℝ)|
      have himg : img.Nonempty := hGne'.image _
      refine ⟨img.min' himg, ?_, fun u hu ↦ ?_⟩
      · obtain ⟨u, huG, hu⟩ := Finset.mem_image.1 (Finset.min'_mem img himg)
        rw [← hu]
        exact abs_pos.2 (sub_ne_zero.2 fun h ↦ hGne u huG (Subtype.ext h))
      · exact Finset.min'_le img _ (Finset.mem_image_of_mem _ hu)
    · rw [Finset.not_nonempty_iff_eq_empty] at hGne'
      exact ⟨1, zero_lt_one, fun u hu ↦ False.elim (by simp [hGne'] at hu)⟩
  obtain ⟨r₁, hr₁pos, hr₁le⟩ := hδmin
  obtain ⟨r₂, hr₂pos, hr₂le⟩ := hsep
  refine ⟨min r₁ r₂, lt_min hr₁pos hr₂pos, fun x hx ↦ hFs fun γ hγ ↦ ?_⟩
  refine hδsub γ hγ ?_
  rw [Metric.mem_ball, Real.dist_eq]
  cases γ with
  | none =>
    change |(x.base : ℝ) - (t : ℝ)| < δ none hγ
    exact lt_of_lt_of_le hx.1 ((min_le_left r₁ r₂).trans (hr₁le none hγ))
  | some u =>
    have hzero : emb ⟨t, 0⟩ (some u) = 0 := by simp [emb]
    rw [hzero, sub_zero]
    by_cases hut : u = t
    · subst hut
      dsimp only [emb]
      split_ifs with h
      · rw [abs_of_nonneg x.height.property.1]
        exact lt_of_lt_of_le (hx.2 h.symm) ((min_le_left r₁ r₂).trans (hr₁le (some u) hγ))
      · rw [abs_zero]
        exact hδpos (some u) hγ
    · have huG : u ∈ G := Finset.mem_biUnion.2 ⟨some u, hγ, by simp [hut]⟩
      have hxu : u ≠ x.base := by
        intro heq
        have h1 : r₂ ≤ |(u : ℝ) - (t : ℝ)| := hr₂le u huG
        have h2 : |(u : ℝ) - (t : ℝ)| < r₂ := by
          rw [heq]
          exact lt_of_lt_of_le hx.1 (min_le_right r₁ r₂)
        exact not_lt_of_ge h1 h2
      simp only [emb, hxu, ite_false, abs_zero]
      exact hδpos (some u) hγ

/-- Basic open neighborhood around a hair point `⟨t, s⟩` (`0 < s`) of radius `r`. -/
def hairNhd (t s : I) (r : ℝ) : Set Space :=
  {x : Space | x.base = t ∧ 0 < (x.height : ℝ) ∧ |(x.height : ℝ) - (s : ℝ)| < r}

/-- `hairNhd t s r` is open in `Space`. -/
theorem isOpen_hairNhd (t s : I) (r : ℝ) : IsOpen (hairNhd t s r) := by
  have hEq : hairNhd t s r =
      openHair t ∩ ((fun x : Space ↦ |emb x (some t) - (s : ℝ)|) ⁻¹' Iio r) := by
    ext x
    simp only [hairNhd, openHair, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, emb]
    constructor
    · rintro ⟨rfl, hs0, hlt⟩
      exact ⟨⟨rfl, hs0⟩, by simpa using hlt⟩
    · rintro ⟨⟨rfl, hs0⟩, hlt⟩
      exact ⟨rfl, hs0, by simpa using hlt⟩
  rw [hEq]
  have hc : Continuous (fun x : Space ↦ |emb x (some t) - (s : ℝ)|) :=
    (((continuous_apply (some t)).comp continuous_emb).sub continuous_const).abs
  exact (isOpen_openHair t).inter (isOpen_Iio.preimage hc)

/-- Every open neighborhood of `⟨t, s⟩` contains `hairNhd t s r` for some `r > 0`. -/
theorem exists_hairNhd_subset {t s : I} {U : Set Space} (hUo : IsOpen U)
    (hxU : (⟨t, s⟩ : Space) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ hairNhd t s r ⊆ U := by
  classical
  rw [isOpen_induced_iff] at hUo
  rcases hUo with ⟨V, hVo, rfl⟩
  obtain ⟨F, S, hS, hFS⟩ := isOpen_pi_iff.1 hVo (emb ⟨t, s⟩) hxU
  have hε : ∀ γ ∈ F, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (emb ⟨t, s⟩ γ) δ ⊆ S γ := fun γ hγ ↦
    Metric.isOpen_iff.1 (hS γ hγ).1 (emb ⟨t, s⟩ γ) (hS γ hγ).2
  choose δ hδpos hδsub using hε
  by_cases hmem : some t ∈ F
  · refine ⟨δ (some t) hmem, hδpos (some t) hmem, fun x ⟨hxbase, _, hlt⟩ ↦ hFS fun γ hγ ↦ ?_⟩
    cases γ with
    | none =>
      have hEq : emb x none = emb ⟨t, s⟩ none := by simp [emb, hxbase]
      rw [hEq]
      exact (hS none hγ).2
    | some u =>
      by_cases hu : u = t
      · subst hu
        refine hδsub (some u) hγ ?_
        rw [Metric.mem_ball, Real.dist_eq]
        simpa [emb, hxbase] using hlt
      · have hEq : emb x (some u) = emb ⟨t, s⟩ (some u) := by simp [emb, hxbase, hu]
        rw [hEq]
        exact (hS (some u) hγ).2
  · refine ⟨1, zero_lt_one, fun x ⟨hxbase, _, _⟩ ↦ hFS fun γ hγ ↦ ?_⟩
    cases γ with
    | none =>
      have hEq : emb x none = emb ⟨t, s⟩ none := by simp [emb, hxbase]
      rw [hEq]
      exact (hS none hγ).2
    | some u =>
      have hu : u ≠ t := fun h ↦ hmem (h ▸ hγ)
      have hEq : emb x (some u) = emb ⟨t, s⟩ (some u) := by simp [emb, hxbase, hu]
      rw [hEq]
      exact (hS (some u) hγ).2

/-- `ConnectedEberleinComb.Space` is first countable. -/
theorem firstCountableTopology : FirstCountableTopology Space := ⟨fun x ↦ by
  by_cases hs0 : (x.height : ℝ) = 0
  · have hx : x = ⟨x.base, 0⟩ := by
      cases x with | mk t s =>
      simp only [Space.mk.injEq, true_and]
      exact Subtype.ext hs0
    rw [hx]
    refine Filter.isCountablyGenerated_iff_exists_antitone_basis.2 ?_
    refine ⟨fun n : ℕ ↦ baseNhd x.base (1 / ((n : ℝ) + 1)), ⟨⟨fun U ↦ ?_⟩, fun m n hmn y hy ↦ ?_⟩⟩
    · constructor
      · intro hU
        obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1 hU
        obtain ⟨r, hrpos, hrW⟩ := exists_baseNhd_subset hWo hxW
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrpos
        refine ⟨n, trivial, fun y hy ↦ hWU (hrW ⟨hy.1.trans hn, fun h ↦ (hy.2 h).trans hn⟩)⟩
      · rintro ⟨n, -, hsub⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        refine Filter.mem_of_superset ((isOpen_baseNhd x.base hpos).mem_nhds ?_) hsub
        exact ⟨by simp only [sub_self, abs_zero]; exact hpos, fun _ ↦ by simpa using hpos⟩
    · have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact ⟨hy.1.trans_le hle, fun h ↦ (hy.2 h).trans_le hle⟩
  · have hpos : 0 < (x.height : ℝ) := lt_of_le_of_ne x.height.property.1 (Ne.symm hs0)
    refine Filter.isCountablyGenerated_iff_exists_antitone_basis.2 ?_
    refine ⟨fun n : ℕ ↦ hairNhd x.base x.height (1 / ((n : ℝ) + 1)),
      ⟨⟨fun U ↦ ?_⟩, fun m n hmn y ⟨h1, h2, h3⟩ ↦ ?_⟩⟩
    · constructor
      · intro hU
        obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1 hU
        obtain ⟨r, hrpos, hrW⟩ := exists_hairNhd_subset hWo hxW
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrpos
        refine ⟨n, trivial, fun y ⟨h1, h2, h3⟩ ↦ hWU (hrW ⟨h1, h2, h3.trans hn⟩)⟩
      · rintro ⟨n, -, hsub⟩
        have hrpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        refine Filter.mem_of_superset ((isOpen_hairNhd x.base x.height _).mem_nhds ?_) hsub
        exact ⟨rfl, hpos, by simpa using hrpos⟩
    · have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact ⟨h1, h2, h3.trans_le hle⟩⟩

/-- Each open hair `{t} × (0, 1]` is metrizable (embeds into `ℝ` via `height`). -/
private theorem isEmbedding_height_openHair (t : I) :
    IsEmbedding (fun x : openHair t ↦ (x.val.height : ℝ)) := by
  have hcont : Continuous (fun x : openHair t ↦ (x.val.height : ℝ)) := by
    have hEq : (fun x : openHair t ↦ (x.val.height : ℝ)) =
        fun x : openHair t ↦ emb x.val (some t) := by
      funext x
      simp [emb, x.property.1]
    rw [hEq]
    exact ((continuous_apply (some t)).comp continuous_emb).comp continuous_subtype_val
  have hinj : Injective (fun x : openHair t ↦ (x.val.height : ℝ)) := fun x y h ↦ by
    apply Subtype.ext
    cases hx : x.val with | mk bx hx' =>
    cases hy : y.val with | mk by_ hy' =>
    have hbx : bx = t := by simpa [hx] using x.property.1
    have hby : by_ = t := by simpa [hy] using y.property.1
    simp only [Space.mk.injEq]
    refine ⟨hbx.trans hby.symm, Subtype.ext ?_⟩
    simpa [hx, hy] using h
  refine ⟨⟨?level⟩, hinj⟩
  apply le_antisymm
  · exact hcont.le_induced
  · intro U hUo
    rw [isOpen_induced_iff]
    rw [isOpen_induced_iff] at hUo
    rcases hUo with ⟨W, hWo, hWU⟩
    have hpick : ∀ x : U, ∃ r : ℝ, 0 < r ∧ hairNhd t x.val.val.height r ⊆ W := fun x ↦ by
      have hxW : x.val.val ∈ W := by
        have hx' : x.val ∈ Subtype.val ⁻¹' W := hWU.symm ▸ x.property
        exact hx'
      have hxEq : x.val.val = ⟨t, x.val.val.height⟩ := by
        cases h : x.val.val with | mk b s =>
        simp only [Space.mk.injEq, and_true]
        simpa [h] using x.val.property.1
      exact exists_hairNhd_subset hWo (hxEq ▸ hxW)
    choose r hrpos hrW using hpick
    let O : Set ℝ := ⋃ x : U, Metric.ball (x.val.val.height : ℝ) (r x)
    refine ⟨O, isOpen_iUnion fun x ↦ Metric.isOpen_ball, ?_⟩
    ext y
    simp only [O, mem_preimage, mem_iUnion, Metric.mem_ball, Real.dist_eq]
    constructor
    · rintro ⟨x, hlt⟩
      have hyW : y.val ∈ W := hrW x ⟨y.property.1, y.property.2, hlt⟩
      rw [← hWU]
      exact hyW
    · intro hyU
      exact ⟨⟨y, hyU⟩, by simpa using hrpos ⟨y, hyU⟩⟩

/-- Helper for `hereditarilyParacompactSpace`: on a single open hair `HS t` inside a subspace
`S`, any open subset `D ⊆ HS t` can be covered by a family of open subsets refining `U` that is
locally finite at every point of `HS t`. -/
private theorem hair_locallyFinite_refinement (S : Set Space) {U : Set (Set S)}
    (hUo : ∀ u ∈ U, IsOpen u) (hUcov : ⋃₀ U = Set.univ) (t : I) {D : Set S}
    (hDo : IsOpen D) (hDsub : D ⊆ (Subtype.val : S → Space) ⁻¹' openHair t) :
    ∃ M : Set (Set S),
      (∀ m ∈ M, IsOpen m ∧ m ⊆ D ∧ ∃ u ∈ U, m ⊆ u) ∧
      D ⊆ ⋃₀ M ∧
      ∀ y ∈ (Subtype.val : S → Space) ⁻¹' openHair t,
        ∃ N : Set S, IsOpen N ∧ y ∈ N ∧ {m ∈ M | (m ∩ N).Nonempty}.Finite := by
  let HS : Set S := (Subtype.val : S → Space) ⁻¹' openHair t
  have hHSo : IsOpen HS := (isOpen_openHair t).preimage continuous_subtype_val
  have hemb : IsEmbedding (fun y : HS ↦ (y.val.val.height : ℝ)) := by
    let f : HS → openHair t := fun y ↦ ⟨y.val.val, y.property⟩
    have hf_ind : IsInducing f := by
      have hcomp : IsInducing ((Subtype.val : openHair t → Space) ∘ f) := by
        change IsInducing ((Subtype.val : S → Space) ∘ (Subtype.val : HS → S))
        exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
      exact IsInducing.of_comp (f := f) (g := Subtype.val)
        (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _)
        continuous_subtype_val hcomp
    have hf : IsEmbedding f :=
      ⟨hf_ind, fun y₁ y₂ h ↦ Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : openHair t → Space) h))⟩
    exact (isEmbedding_height_openHair t).comp hf
  have : MetrizableSpace HS := hemb.metrizableSpace
  let : MetricSpace HS := TopologicalSpace.metrizableSpaceMetric HS
  have : ParacompactSpace HS := inferInstance
  let covH : Set (Set HS) := (fun u : Set S ↦ (Subtype.val : HS → S) ⁻¹' u) '' U
  have hcovHo : ∀ v ∈ covH, IsOpen v := by
    rintro _ ⟨u, huU, rfl⟩
    exact (hUo u huU).preimage continuous_subtype_val
  have hcovH : ⋃₀ covH = Set.univ := by
    ext y
    simp only [mem_sUnion, mem_univ, iff_true, covH]
    obtain ⟨u, huU, hyu⟩ := mem_sUnion.1 (hUcov.symm ▸ mem_univ y.val)
    exact ⟨(Subtype.val : HS → S) ⁻¹' u, ⟨u, huU, rfl⟩, hyu⟩
  obtain ⟨L, hLo, hLcov, hLlf, hLref⟩ :=
    paracompactSpace_iff_sets.1 inferInstance covH hcovHo hcovH
  let img : Set HS → Set S := fun l ↦ ((Subtype.val : HS → S) '' l) ∩ D
  let M : Set (Set S) := img '' L
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro _ ⟨l, hlL, rfl⟩
    refine ⟨(hHSo.isOpenEmbedding_subtypeVal.isOpenMap _ (hLo l hlL)).inter hDo,
      inter_subset_right, ?_⟩
    obtain ⟨v, ⟨u, huU, rfl⟩, hlv⟩ := hLref l hlL
    refine ⟨u, huU, ?_⟩
    rintro _ ⟨⟨y, hyl, rfl⟩, _⟩
    exact hlv hyl
  · intro y hyD
    have hyH : y ∈ HS := hDsub hyD
    obtain ⟨l, hlL, hyl⟩ := mem_sUnion.1 (hLcov.symm ▸ mem_univ (⟨y, hyH⟩ : HS))
    exact mem_sUnion.2 ⟨img l, ⟨l, hlL, rfl⟩, ⟨⟨⟨y, hyH⟩, hyl, rfl⟩, hyD⟩⟩
  · intro y hyH
    rw [locallyFinite_subtype_iff] at hLlf
    obtain ⟨T, hTnhd, hTfin⟩ := hLlf ⟨y, hyH⟩
    obtain ⟨O, hOT, hOo, hyO⟩ := mem_nhds_iff.1 hTnhd
    let N : Set S := (Subtype.val : HS → S) '' O
    have hNo : IsOpen N := hHSo.isOpenEmbedding_subtypeVal.isOpenMap _ hOo
    refine ⟨N, hNo, ⟨⟨y, hyH⟩, hyO, rfl⟩, (hTfin.image img).subset ?_⟩
    rintro m ⟨⟨l, hlL, rfl⟩, z, ⟨⟨z₁, hz₁l, rfl⟩, _⟩, ⟨z₂, hz₂O, hz2eq⟩⟩
    have hz12 : z₁ = z₂ := Subtype.ext hz2eq.symm
    exact ⟨l, ⟨hlL, z₁, hz₁l, hOT (hz12 ▸ hz₂O)⟩, rfl⟩

/-- Helper for `base_and_hair_decomposition`: refines the open cover `U` locally finitely along
the base `BS` using paracompactness of an open subset of `[0, 1]`. -/
private theorem base_locallyFinite_refinement (S : Set Space) {U : Set (Set S)}
    (hUo : ∀ u ∈ U, IsOpen u) (hUcov : ⋃₀ U = Set.univ) :
    ∃ (α : Type) (W' : α → Set I) (xW : α → I) (rW : α → ℝ) (V : α → Set S),
      (∀ a, IsOpen (W' a) ∧ 0 < rW a) ∧
      (∀ a, V a = {y : S | y.val.base ∈ W' a ∧ (y.val.base = xW a → (y.val.height : ℝ) < rW a)}) ∧
      (∀ a, IsOpen (V a) ∧ ∃ u ∈ U, V a ⊆ u) ∧
      LocallyFinite V ∧
      (∀ y : S, (y.val.height : ℝ) = 0 → ∃ a, y ∈ V a) := by
  classical
  let BS : Set S := {x : S | (x.val.height : ℝ) = 0}
  have hpickB : ∀ x : BS, ∃ (u : Set S) (r : ℝ), u ∈ U ∧ 0 < r ∧
      (Subtype.val : S → Space) ⁻¹' baseNhd x.val.val.base r ⊆ u := by
    intro x
    obtain ⟨u, huU, hxu⟩ := mem_sUnion.1 (hUcov.symm ▸ mem_univ x.val)
    obtain ⟨W, hWo, hWu⟩ := isOpen_induced_iff.1 (hUo u huU)
    have hxEq : x.val.val = ⟨x.val.val.base, 0⟩ := by
      have h0 : (x.val.val.height : ℝ) = 0 := x.property
      cases h : x.val.val with | mk b s =>
      simp only [Space.mk.injEq, true_and]
      exact Subtype.ext (by simpa [h] using h0)
    have hxW : (⟨x.val.val.base, 0⟩ : Space) ∈ W := by
      rw [← hxEq]
      have hx' : x.val ∈ Subtype.val ⁻¹' W := hWu.symm ▸ hxu
      exact hx'
    obtain ⟨r, hrpos, hrW⟩ := exists_baseNhd_subset hWo hxW
    exact ⟨u, r, huU, hrpos, by rw [← hWu]; exact preimage_mono hrW⟩
  choose uB rB huBU hrBpos hrBsub using hpickB
  let IB : BS → Set I := fun x ↦ {t : I | |(t : ℝ) - (x.val.val.base : ℝ)| < rB x}
  have hIBo : ∀ x : BS, IsOpen (IB x) := fun x ↦
    isOpen_Iio.preimage ((continuous_subtype_val.sub continuous_const).abs)
  let G : Set I := ⋃ x : BS, IB x
  have hGo : IsOpen G := isOpen_iUnion hIBo
  have : ParacompactSpace G := inferInstance
  let covG : BS → Set G := fun x ↦ (Subtype.val : G → I) ⁻¹' IB x
  have hcovGo : ∀ x : BS, IsOpen (covG x) := fun x ↦ (hIBo x).preimage continuous_subtype_val
  have hcovG : ⋃ x : BS, covG x = Set.univ := by
    ext ⟨t, htG⟩
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, covG]
    exact mem_iUnion.1 htG
  obtain ⟨α, W, hWo, hWcov, hWlf, hWref⟩ :=
    ParacompactSpace.locallyFinite_refinement BS covG hcovGo hcovG
  let W' : α → Set I := fun a ↦ (Subtype.val : G → I) '' W a
  have hW'o : ∀ a : α, IsOpen (W' a) := fun a ↦
    hGo.isOpenEmbedding_subtypeVal.isOpenMap _ (hWo a)
  have hW'subG : ∀ a : α, W' a ⊆ G := fun a ↦ by
    rintro _ ⟨t, _, rfl⟩; exact t.property
  choose xW hxW using hWref
  have hW'subI : ∀ a : α, W' a ⊆ IB (xW a) := by
    rintro a _ ⟨t, htW, rfl⟩
    exact hxW a htW
  let V : α → Set S := fun a ↦
    {y : S | y.val.base ∈ W' a ∧
      (y.val.base = (xW a).val.val.base → (y.val.height : ℝ) < rB (xW a))}
  refine ⟨α, W', fun a ↦ (xW a).val.val.base, fun a ↦ rB (xW a), V,
    fun a ↦ ⟨hW'o a, hrBpos (xW a)⟩, fun _ ↦ rfl, fun a ↦ ⟨?_, uB (xW a), huBU (xW a),
      fun y hy ↦ hrBsub (xW a) ⟨hW'subI a hy.1, hy.2⟩⟩, ?_, ?_⟩
  · have hEq : V a =
        ((fun y : S ↦ y.val.base) ⁻¹' W' a) ∩
        ((fun y : S ↦ emb y.val (some (xW a).val.val.base)) ⁻¹' Iio (rB (xW a))) := by
      ext y
      simp only [V, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, emb]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        split_ifs with h
        · exact h2 h.symm
        · exact hrBpos (xW a)
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h ↦ ?_⟩
        simpa [h] using h2
    rw [hEq]
    have hc1 : Continuous (fun y : S ↦ y.val.base) := continuous_base.comp continuous_subtype_val
    have hc2 : Continuous (fun y : S ↦ emb y.val (some (xW a).val.val.base)) :=
      ((continuous_apply (some (xW a).val.val.base)).comp continuous_emb).comp
        continuous_subtype_val
    exact ((hW'o a).preimage hc1).inter (isOpen_Iio.preimage hc2)
  · intro y
    by_cases hyG : y.val.base ∈ G
    · obtain ⟨T, hTnhd, hTfin⟩ := hWlf ⟨y.val.base, hyG⟩
      obtain ⟨O, hOT, hOo, hyO⟩ := mem_nhds_iff.1 hTnhd
      let O' : Set I := (Subtype.val : G → I) '' O
      have hO'o : IsOpen O' := hGo.isOpenEmbedding_subtypeVal.isOpenMap _ hOo
      let N : Set S := (fun z : S ↦ z.val.base) ⁻¹' O'
      have hNo : IsOpen N := hO'o.preimage (continuous_base.comp continuous_subtype_val)
      refine ⟨N, hNo.mem_nhds ⟨⟨y.val.base, hyG⟩, hyO, rfl⟩, hTfin.subset ?_⟩
      rintro a ⟨z, hzV, hzN⟩
      rcases hzN with ⟨t₁, ht₁O, ht₁eq⟩
      rcases hzV.1 with ⟨t₂, ht₂W, ht₂eq⟩
      exact ⟨t₂, ht₂W, hOT (Subtype.ext (ht₁eq.trans ht₂eq.symm) ▸ ht₁O)⟩
    · have hypos : 0 < (y.val.height : ℝ) := by
        refine lt_of_le_of_ne y.val.height.property.1 (Ne.symm fun h0 ↦ hyG ?_)
        exact mem_iUnion.2 ⟨⟨y, h0⟩, by simp [IB, hrBpos]⟩
      let N : Set S := (Subtype.val : S → Space) ⁻¹' openHair y.val.base
      have hNo : IsOpen N := (isOpen_openHair y.val.base).preimage continuous_subtype_val
      refine ⟨N, hNo.mem_nhds ⟨rfl, hypos⟩, finite_empty.subset ?_⟩
      rintro a ⟨z, hzV, hzN⟩
      exact hyG (hzN.1 ▸ hW'subG a hzV.1)
  · intro y hyB
    have hyG : y.val.base ∈ G := mem_iUnion.2 ⟨⟨y, hyB⟩, by simp [IB, hrBpos]⟩
    have hmem : (⟨y.val.base, hyG⟩ : G) ∈ ⋃ a : α, W a := by rw [hWcov]; exact mem_univ _
    obtain ⟨a, ha⟩ := mem_iUnion.1 hmem
    refine ⟨a, ⟨⟨y.val.base, hyG⟩, ha, rfl⟩, fun _ ↦ ?_⟩
    rw [hyB]
    exact hrBpos (xW a)

/-- Helper for `hereditarilyParacompactSpace`: given an open cover `U` of a subspace `S`,
constructs a locally finite family `V : α → Set S` of open refinements covering the base `BS`
together with open hair pieces `D t ⊆ HS t` covering the remainder and avoided by open
neighborhoods of every base point. -/
private theorem base_and_hair_decomposition (S : Set Space) {U : Set (Set S)}
    (hUo : ∀ u ∈ U, IsOpen u) (hUcov : ⋃₀ U = Set.univ) :
    ∃ (α : Type) (V : α → Set S) (D : I → Set S),
      (∀ a, IsOpen (V a) ∧ ∃ u ∈ U, V a ⊆ u) ∧
      LocallyFinite V ∧
      (∀ t, IsOpen (D t) ∧ D t ⊆ (Subtype.val : S → Space) ⁻¹' openHair t) ∧
      (∀ y : S, (∃ a, y ∈ V a) ∨ y ∈ D y.val.base) ∧
      (∀ y : S, (y.val.height : ℝ) = 0 →
        ∃ N : Set S, IsOpen N ∧ y ∈ N ∧ ∀ t : I, Disjoint N (D t)) := by
  classical
  obtain ⟨α, W', xW, rW, V, hWr, hVeq, hVprop, hVlf, hVcovB⟩ :=
    base_locallyFinite_refinement S hUo hUcov
  let HS : I → Set S := fun t ↦ (Subtype.val : S → Space) ⁻¹' openHair t
  have hHSo : ∀ t : I, IsOpen (HS t) := fun t ↦
    (isOpen_openHair t).preimage continuous_subtype_val
  let D : I → Set S := fun t ↦
    if _ : ∃ a : α, t ∈ W' a ∧ t ≠ xW a then ∅
    else if h : ∃ a : α, t ∈ W' a then
      let a₀ := Classical.choose h
      {y : S | y ∈ HS t ∧ rW a₀ / 2 < (y.val.height : ℝ)}
    else HS t
  have hDsub : ∀ t : I, D t ⊆ HS t := fun t ↦ by
    dsimp only [D]
    split_ifs
    · exact empty_subset _
    · exact fun _ h ↦ h.1
    · exact Subset.rfl
  refine ⟨α, V, D, hVprop, hVlf, fun t ↦ ⟨?_, hDsub t⟩, ?_, ?_⟩
  · dsimp only [D]
    split_ifs with h1 h2
    · exact isOpen_empty
    · let a₀ := Classical.choose h2
      have hEq : {y : S | y ∈ HS t ∧ rW a₀ / 2 < (y.val.height : ℝ)} =
          HS t ∩ ((fun y : S ↦ emb y.val (some t)) ⁻¹' Ioi (rW a₀ / 2)) := by
        ext y
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, HS, openHair, emb]
        constructor <;> rintro ⟨⟨hbt, hpos⟩, hlt⟩ <;> exact ⟨⟨hbt, hpos⟩, by simpa [hbt] using hlt⟩
      rw [hEq]
      exact (hHSo t).inter
        (isOpen_Ioi.preimage (((continuous_apply (some t)).comp continuous_emb).comp
          continuous_subtype_val))
    · exact hHSo t
  · intro y
    by_cases hVmem : ∃ a : α, y ∈ V a
    · exact Or.inl hVmem
    · right
      push Not at hVmem
      have hypos : 0 < (y.val.height : ℝ) := by
        refine lt_of_le_of_ne y.val.height.property.1 (Ne.symm fun h0 ↦ ?_)
        obtain ⟨a, ha⟩ := hVcovB y h0
        exact hVmem a ha
      have hyHS : y ∈ HS y.val.base := ⟨rfl, hypos⟩
      dsimp only [D]
      split_ifs with h1 h2
      · rcases h1 with ⟨a, haW, hane⟩
        have hyVa : y ∈ V a := by
          rw [hVeq a]
          exact ⟨haW, fun heq ↦ False.elim (hane heq)⟩
        exact False.elim (hVmem a hyVa)
      · let a₀ := Classical.choose h2
        have ha₀W : y.val.base ∈ W' a₀ := Classical.choose_spec h2
        have hge : rW a₀ ≤ (y.val.height : ℝ) := by
          by_contra hlt
          have hyVa : y ∈ V a₀ := by
            rw [hVeq a₀]
            exact ⟨ha₀W, fun _ ↦ lt_of_not_ge hlt⟩
          exact hVmem a₀ hyVa
        exact ⟨hyHS, by linarith [(hWr a₀).2]⟩
      · exact hyHS
  · intro y hyB
    obtain ⟨a, haV⟩ := hVcovB y hyB
    rw [hVeq a] at haV
    have haW : y.val.base ∈ W' a := haV.1
    by_cases hne : y.val.base ≠ xW a
    · let N : Set S := {z : S | z.val.base ∈ W' a ∧ z.val.base ≠ xW a}
      have hNo : IsOpen N :=
        ((hWr a).1.preimage (continuous_base.comp continuous_subtype_val)).inter
          (isOpen_ne_fun (continuous_base.comp continuous_subtype_val) continuous_const)
      refine ⟨N, hNo, ⟨haW, hne⟩, fun t ↦ disjoint_left.2 fun z hzN hzD ↦ ?_⟩
      have hzt : z.val.base = t := (hDsub t hzD).1
      have hcond : ∃ a' : α, t ∈ W' a' ∧ t ≠ xW a' := ⟨a, hzt ▸ hzN.1, hzt ▸ hzN.2⟩
      simp only [D, hcond, dite_true] at hzD
      exact hzD
    · push Not at hne
      by_cases h1 : ∃ a' : α, y.val.base ∈ W' a' ∧ y.val.base ≠ xW a'
      · let N : Set S := (fun z : S ↦ z.val.base) ⁻¹' W' a
        have hNo : IsOpen N := (hWr a).1.preimage (continuous_base.comp continuous_subtype_val)
        refine ⟨N, hNo, haW, fun t ↦ disjoint_left.2 fun z hzN hzD ↦ ?_⟩
        have hzt : z.val.base = t := (hDsub t hzD).1
        have hcond : ∃ a' : α, t ∈ W' a' ∧ t ≠ xW a' := by
          by_cases hty : t = y.val.base
          · exact hty ▸ h1
          · exact ⟨a, hzt ▸ hzN, fun h ↦ hty (h.trans hne.symm)⟩
        simp only [D, hcond, dite_true] at hzD
        exact hzD
      · have h2 : ∃ a' : α, y.val.base ∈ W' a' := ⟨a, haW⟩
        let a₀ := Classical.choose h2
        let r₀ : ℝ := rW a₀ / 2
        have hr₀pos : 0 < r₀ := half_pos (hWr a₀).2
        let N : Set S :=
          {z : S | z.val.base ∈ W' a ∧ (z.val.base = y.val.base → (z.val.height : ℝ) < r₀)}
        have hNo : IsOpen N := by
          have hEq : N =
              ((fun z : S ↦ z.val.base) ⁻¹' W' a) ∩
              ((fun z : S ↦ emb z.val (some y.val.base)) ⁻¹' Iio r₀) := by
            ext z
            simp only [N, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, emb]
            constructor
            · rintro ⟨h1', h2'⟩
              refine ⟨h1', ?_⟩
              split_ifs with h
              · exact h2' h.symm
              · exact hr₀pos
            · rintro ⟨h1', h2'⟩
              refine ⟨h1', fun h ↦ ?_⟩
              simpa [h] using h2'
          rw [hEq]
          exact ((hWr a).1.preimage (continuous_base.comp continuous_subtype_val)).inter
            (isOpen_Iio.preimage (((continuous_apply (some y.val.base)).comp continuous_emb).comp
              continuous_subtype_val))
        have hyN : y ∈ N := ⟨haW, fun _ ↦ by rw [hyB]; exact hr₀pos⟩
        refine ⟨N, hNo, hyN, fun t ↦ disjoint_left.2 fun z hzN hzD ↦ ?_⟩
        have hzt : z.val.base = t := (hDsub t hzD).1
        by_cases hty : t = y.val.base
        · subst hty
          have hlt : (z.val.height : ℝ) < r₀ := hzN.2 hzt
          simp only [D, h1, dite_false, h2, dite_true] at hzD
          exact not_lt_of_gt hzD.2 hlt
        · have hcond : ∃ a' : α, t ∈ W' a' ∧ t ≠ xW a' :=
            ⟨a, hzt ▸ hzN.1, fun h ↦ hty (h.trans hne.symm)⟩
          simp only [D, hcond, dite_true] at hzD
          exact hzD

/-- `ConnectedEberleinComb.Space` is hereditarily paracompact: for any subspace `S`, every open
cover is refined locally finitely on the base `B_S` via the paracompactness of an open subset of
`[0, 1]`, and on the uncovered vertical hair pieces via paracompactness of each open hair
`{t} × (0, 1] ∩ S`. -/
theorem hereditarilyParacompactSpace : HereditarilyParacompactSpace Space := ⟨fun S ↦ by
  classical
  refine paracompactSpace_iff_sets.2 fun U hUo hUcov ↦ ?_
  obtain ⟨α, V, D, hVprop, hVlf, hDprop, hcov, hBdisjD⟩ :=
    base_and_hair_decomposition S hUo hUcov
  have hHairRef : ∀ t : I, ∃ M : Set (Set S),
      (∀ m ∈ M, IsOpen m ∧ m ⊆ D t ∧ ∃ u ∈ U, m ⊆ u) ∧
      D t ⊆ ⋃₀ M ∧
      ∀ y ∈ (Subtype.val : S → Space) ⁻¹' openHair t,
        ∃ N : Set S, IsOpen N ∧ y ∈ N ∧ {m ∈ M | (m ∩ N).Nonempty}.Finite := fun t ↦
    hair_locallyFinite_refinement S hUo hUcov t (hDprop t).1 (hDprop t).2
  choose MH hMHprop hMHcov hMHlf using hHairRef
  let Vset : Set (Set S) := range V ∪ ⋃ t : I, MH t
  refine ⟨Vset, ?_, ?_, ?_, ?_⟩
  · rintro v (⟨a, rfl⟩ | hv)
    · exact (hVprop a).1
    · rcases mem_iUnion.1 hv with ⟨t, hvt⟩
      exact (hMHprop t v hvt).1
  · refine eq_univ_of_forall fun y ↦ ?_
    rcases hcov y with ⟨a, ha⟩ | hyD
    · exact mem_sUnion.2 ⟨V a, Or.inl ⟨a, rfl⟩, ha⟩
    · obtain ⟨m, hmM, hym⟩ := mem_sUnion.1 (hMHcov y.val.base hyD)
      exact mem_sUnion.2 ⟨m, Or.inr (mem_iUnion.2 ⟨y.val.base, hmM⟩), hym⟩
  · rw [locallyFinite_subtype_iff]
    intro y
    obtain ⟨T₁, hT₁nhd, hT₁fin⟩ := hVlf y
    by_cases hyB : (y.val.height : ℝ) = 0
    · obtain ⟨N, hNo, hyN, hNdisj⟩ := hBdisjD y hyB
      refine ⟨T₁ ∩ N, inter_mem hT₁nhd (hNo.mem_nhds hyN), (hT₁fin.image V).subset ?_⟩
      rintro v ⟨(⟨a, rfl⟩ | hv), z, hzv, hzT₁, hzN⟩
      · exact ⟨a, ⟨z, hzv, hzT₁⟩, rfl⟩
      · rcases mem_iUnion.1 hv with ⟨t, hvt⟩
        exact False.elim ((disjoint_left.1 (hNdisj t)) hzN ((hMHprop t v hvt).2.1 hzv))
    · have hypos : 0 < (y.val.height : ℝ) :=
        lt_of_le_of_ne y.val.height.property.1 (Ne.symm hyB)
      have hyH : y ∈ (Subtype.val : S → Space) ⁻¹' openHair y.val.base := ⟨rfl, hypos⟩
      obtain ⟨N, hNo, hyN, hNfin⟩ := hMHlf y.val.base y hyH
      have hHSo : IsOpen ((Subtype.val : S → Space) ⁻¹' openHair y.val.base) :=
        (isOpen_openHair y.val.base).preimage continuous_subtype_val
      refine ⟨T₁ ∩ (N ∩ (Subtype.val : S → Space) ⁻¹' openHair y.val.base),
        inter_mem hT₁nhd (inter_mem (hNo.mem_nhds hyN) (hHSo.mem_nhds hyH)),
        ((hT₁fin.image V).union hNfin).subset ?_⟩
      rintro v ⟨(⟨a, rfl⟩ | hv), z, hzv, hzT₁, hzN, hzH⟩
      · exact Or.inl ⟨a, ⟨z, hzv, hzT₁⟩, rfl⟩
      · rcases mem_iUnion.1 hv with ⟨t, hvt⟩
        have hzD : z ∈ D t := (hMHprop t v hvt).2.1 hzv
        have hteq : t = y.val.base := ((hDprop t).2 hzD).1.symm.trans hzH.1
        subst hteq
        exact Or.inr ⟨hvt, z, hzv, hzN⟩
  · rintro v (⟨a, rfl⟩ | hv)
    · exact (hVprop a).2
    · rcases mem_iUnion.1 hv with ⟨t, hvt⟩
      exact (hMHprop t v hvt).2.2⟩

/-- The horizontal base embedding `[0, 1] → Space`, `t ↦ ⟨t, 0⟩`. -/
def baseMap (t : I) : Space := ⟨t, 0⟩

/-- `baseMap` is continuous. -/
theorem continuous_baseMap : Continuous baseMap := by
  refine continuous_induced_rng.2 (continuous_pi fun γ ↦ ?_)
  change Continuous (fun t : I ↦ emb (baseMap t) γ)
  cases γ with
  | none => exact continuous_subtype_val
  | some u =>
    have hEq : (fun t : I ↦ emb (baseMap t) (some u)) = fun _ ↦ (0 : ℝ) := by
      funext t
      simp only [baseMap, emb, Set.Icc.coe_zero]
      by_cases h : u = t <;> simp [h]
    rw [hEq]
    exact continuous_const

/-- The vertical hair embedding `[0, 1] → Space` over `t ∈ [0, 1]`, `s ↦ ⟨t, s⟩`. -/
def hairMap (t : I) (s : I) : Space := ⟨t, s⟩

/-- `hairMap t` is continuous. -/
theorem continuous_hairMap (t : I) : Continuous (hairMap t) := by
  refine continuous_induced_rng.2 (continuous_pi fun γ ↦ ?_)
  change Continuous (fun s : I ↦ emb (hairMap t s) γ)
  cases γ with
  | none => exact continuous_const (y := (t : ℝ))
  | some u =>
    by_cases hu : u = t
    · subst hu
      have hEq : (fun s : I ↦ emb (hairMap u s) (some u)) = fun s : I ↦ (s : ℝ) := by
        funext s; simp [hairMap, emb]
      rw [hEq]
      exact continuous_subtype_val
    · have hEq : (fun s : I ↦ emb (hairMap t s) (some u)) = fun _ ↦ (0 : ℝ) := by
        funext s; simp [hairMap, emb, hu]
      rw [hEq]
      exact continuous_const

/-- `ConnectedEberleinComb.Space` is connected. -/
theorem preconnectedSpace : PreconnectedSpace Space := by
  refine ⟨?_⟩
  have hbase : IsPreconnected (range baseMap) := isPreconnected_range continuous_baseMap
  have hhair : ∀ t : I, IsPreconnected (range (hairMap t)) := fun t ↦
    isPreconnected_range (continuous_hairMap t)
  have hEq : (Set.univ : Set Space) = range baseMap ∪ ⋃ t : I, range (hairMap t) := by
    ext ⟨t, s⟩
    simp only [mem_univ, mem_union, mem_range, mem_iUnion, true_iff]
    exact Or.inr ⟨t, s, rfl⟩
  rw [hEq]
  have hcov : range baseMap ∪ ⋃ t : I, range (hairMap t) =
      ⋃ t : I, (range baseMap ∪ range (hairMap t)) := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | ⟨t, ht⟩)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨t, Or.inr ht⟩
    · rintro ⟨t, h | ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, ht⟩
  rw [hcov]
  refine isPreconnected_iUnion (⟨(⟨0, 0⟩ : Space), mem_iInter.2 fun _ ↦ Or.inl ⟨0, rfl⟩⟩) fun t ↦ ?_
  exact hbase.union (⟨t, 0⟩ : Space) ⟨t, rfl⟩ ⟨0, rfl⟩ (hhair t)

/-- Equivalence `Space ≃ I × I`. -/
def equivProd : Space ≃ I × I where
  toFun x := (x.base, x.height)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- `ConnectedEberleinComb.Space` has cardinality `𝔠`. -/
theorem cardinality_eq_continuum : #Space = 𝔠 := by
  have hI : #I = 𝔠 := Cardinal.mk_Icc_real zero_lt_one
  rw [Cardinal.mk_congr equivProd, Cardinal.mk_prod, Cardinal.lift_id, hI,
    Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le]

/-- `ConnectedEberleinComb.Space` has cardinality at most `𝔠`. -/
theorem cardinalityAtMostContinuum : #Space ≤ 𝔠 := cardinality_eq_continuum.le

/-- `ConnectedEberleinComb.Space` does not have cardinality strictly smaller than `𝔠`. -/
theorem not_cardinalityLessThanContinuum : ¬(#Space < 𝔠) := by
  rw [cardinality_eq_continuum]
  exact lt_irrefl _

/-- `ConnectedEberleinComb.Space` is not finite. -/
theorem not_finite : ¬Finite Space := fun _ ↦ by
  have hlt : #Space < 𝔠 :=
    (Cardinal.mk_lt_aleph0_iff.2 inferInstance).trans Cardinal.aleph0_lt_continuum
  exact not_cardinalityLessThanContinuum hlt

/-- `ConnectedEberleinComb.Space` has weight at most `𝔠`. -/
theorem weightAtMostContinuum : WeightAtMostContinuum Space :=
  have : CompactSpace Space := compactSpace
  have : T2Space Space := t2Space
  CompactHausdorff.compact_t2_cardinalityAtMostContinuum_weight cardinalityAtMostContinuum

/-- `ConnectedEberleinComb.Space` fails the countable chain condition: the `𝔠` open hairs
`openHair t` (`t ∈ [0, 1]`) are pairwise disjoint and nonempty. -/
theorem not_countableChainCondition :
    ¬(∀ S : Set (Set Space), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) := by
  intro hccc
  have hinj : Injective openHair := fun t₁ t₂ h ↦ by
    have hmem : (⟨t₁, 1⟩ : Space) ∈ openHair t₁ := ⟨rfl, zero_lt_one⟩
    rw [h] at hmem
    exact hmem.1
  have hcnt : (range openHair).Countable := by
    refine hccc (range openHair) ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨isOpen_openHair t, ⟨⟨t, 1⟩, rfl, zero_lt_one⟩⟩
    · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne
      exact disjoint_left.2 fun x hx₁ hx₂ ↦
        hne (congrArg openHair (hx₁.1.symm.trans hx₂.1))
  have hIcnt : (Set.univ : Set I).Countable := by
    have h1 : Countable (range openHair) := hcnt.to_subtype
    have h2 : Countable I :=
      Function.Injective.countable (f := fun t : I ↦ (⟨openHair t, ⟨t, rfl⟩⟩ : range openHair))
        fun t₁ t₂ h ↦ hinj (congrArg Subtype.val h)
    exact countable_univ
  have hIle : #I ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 (countable_univ_iff.1 hIcnt)
  rw [Cardinal.mk_Icc_real zero_lt_one] at hIle
  exact not_lt_of_ge hIle Cardinal.aleph0_lt_continuum

/-- `ConnectedEberleinComb.Space` is not separable. -/
theorem not_separableSpace : ¬SeparableSpace Space := fun _ ↦
  not_countableChainCondition countableChainCondition_of_separableSpace

/-- `ConnectedEberleinComb.Space` is not metrizable (a compact metrizable space is separable). -/
theorem not_metrizableSpace : ¬MetrizableSpace Space := fun _ ↦
  have : CompactSpace Space := compactSpace
  have : SecondCountableTopology Space := inferInstance
  not_separableSpace inferInstance

/-- `ConnectedEberleinComb.Space` is not zero-dimensional (being connected and nontrivial). -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace Space := fun _ ↦
  have : T2Space Space := t2Space
  have : Nontrivial Space := nontrivial
  not_preconnectedSpace_of_nontrivial preconnectedSpace

/-- `ConnectedEberleinComb.Space` is not scattered (being connected, `T₁`, and nontrivial). -/
theorem not_scatteredSpace : ¬ScatteredSpace Space := fun _ ↦ by
  have : T2Space Space := t2Space
  have : TotallyDisconnectedSpace Space := ScatteredSpace.totallyDisconnectedSpace
  have : Nontrivial Space := nontrivial
  exact not_preconnectedSpace_of_nontrivial preconnectedSpace

/-- Helper: in an order topology on a linear order, if two disjoint nonempty preconnected sets `S`
and `T` both lie strictly below `p` and both have `p` in their closure, we get a contradiction. -/
private theorem not_two_preconnected_Iio_closure {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {p : α} {S T : Set α}
    (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hdisj : Disjoint S T)
    (hSlt : S ⊆ Iio p) (hTlt : T ⊆ Iio p)
    (hpS : p ∈ closure S) (hpT : p ∈ closure T) : False := by
  obtain ⟨a, haS⟩ := hSne
  obtain ⟨b, hbT⟩ := hTne
  have hab : a ≠ b := fun h ↦ (disjoint_left.1 hdisj) haS (h ▸ hbT)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hbS : b ∉ S := fun hbS ↦ (disjoint_left.1 hdisj) hbS hbT
    have hcov : S ⊆ Iio b ∪ Ioi b := fun x hx ↦ by
      rcases lt_or_gt_of_ne (fun (h : x = b) ↦ hbS (h ▸ hx)) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hbp : b < p := hTlt hbT
    obtain ⟨c, hcIoi, hcS⟩ := mem_closure_iff.1 hpS (Ioi b) isOpen_Ioi hbp
    obtain ⟨w, _, hw1, hw2⟩ := hS (Iio b) (Ioi b) isOpen_Iio isOpen_Ioi hcov
      ⟨a, haS, hlt⟩ ⟨c, hcS, hcIoi⟩
    exact lt_asymm hw1 hw2
  · have haT : a ∉ T := fun haT ↦ (disjoint_left.1 hdisj) haS haT
    have hcov : T ⊆ Iio a ∪ Ioi a := fun x hx ↦ by
      rcases lt_or_gt_of_ne (fun (h : x = a) ↦ haT (h ▸ hx)) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hap : a < p := hSlt haS
    obtain ⟨c, hcIoi, hcT⟩ := mem_closure_iff.1 hpT (Ioi a) isOpen_Ioi hap
    obtain ⟨w, _, hw1, hw2⟩ := hT (Iio a) (Ioi a) isOpen_Iio isOpen_Ioi hcov
      ⟨b, hbT, hgt⟩ ⟨c, hcT, hcIoi⟩
    exact lt_asymm hw1 hw2

/-- Symmetric helper for two disjoint preconnected sets strictly above `p`. -/
private theorem not_two_preconnected_Ioi_closure {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {p : α} {S T : Set α}
    (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hdisj : Disjoint S T)
    (hSgt : S ⊆ Ioi p) (hTgt : T ⊆ Ioi p)
    (hpS : p ∈ closure S) (hpT : p ∈ closure T) : False := by
  obtain ⟨a, haS⟩ := hSne
  obtain ⟨b, hbT⟩ := hTne
  have hab : a ≠ b := fun h ↦ (disjoint_left.1 hdisj) haS (h ▸ hbT)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have haT : a ∉ T := fun haT ↦ (disjoint_left.1 hdisj) haS haT
    have hcov : T ⊆ Iio a ∪ Ioi a := fun x hx ↦ by
      rcases lt_or_gt_of_ne (fun (h : x = a) ↦ haT (h ▸ hx)) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hpa : p < a := hSgt haS
    obtain ⟨c, hcIio, hcT⟩ := mem_closure_iff.1 hpT (Iio a) isOpen_Iio hpa
    obtain ⟨w, _, hw1, hw2⟩ := hT (Iio a) (Ioi a) isOpen_Iio isOpen_Ioi hcov
      ⟨c, hcT, hcIio⟩ ⟨b, hbT, hlt⟩
    exact lt_asymm hw1 hw2
  · have hbS : b ∉ S := fun hbS ↦ (disjoint_left.1 hdisj) hbS hbT
    have hcov : S ⊆ Iio b ∪ Ioi b := fun x hx ↦ by
      rcases lt_or_gt_of_ne (fun (h : x = b) ↦ hbS (h ▸ hx)) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hpb : p < b := hTgt hbT
    obtain ⟨c, hcIio, hcS⟩ := mem_closure_iff.1 hpS (Iio b) isOpen_Iio hpb
    obtain ⟨w, _, hw1, hw2⟩ := hS (Iio b) (Ioi b) isOpen_Iio isOpen_Ioi hcov
      ⟨c, hcS, hcIio⟩ ⟨a, haS, hgt⟩
    exact lt_asymm hw1 hw2

/-- `ConnectedEberleinComb.Space` is not linearly orderable: it contains a triod centered at
`⟨1 / 2, 0⟩` formed by the left base segment, the right base segment, and the vertical hair at
`1 / 2`. -/
theorem not_linearlyOrderable :
    ¬∃ o : LinearOrder Space, @OrderTopology Space _ o.toPreorder := by
  rintro ⟨o, ho⟩
  let := o
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Space := ⟨half, 0⟩
  let A : Set Space := baseMap '' {t : I | (t : ℝ) < 1 / 2}
  let B : Set Space := baseMap '' {t : I | (1 / 2 : ℝ) < (t : ℝ)}
  let C : Set Space := hairMap half '' {s : I | 0 < (s : ℝ)}
  have hApre : IsPreconnected A := by
    have h1 : IsPreconnected {t : I | (t : ℝ) < 1 / 2} := by
      have hEq : {t : I | (t : ℝ) < 1 / 2} = Iio half := rfl
      rw [hEq]
      exact isPreconnected_Iio
    exact h1.image baseMap continuous_baseMap.continuousOn
  have hBpre : IsPreconnected B := by
    have h1 : IsPreconnected {t : I | (1 / 2 : ℝ) < (t : ℝ)} := by
      have hEq : {t : I | (1 / 2 : ℝ) < (t : ℝ)} = Ioi half := rfl
      rw [hEq]
      exact isPreconnected_Ioi
    exact h1.image baseMap continuous_baseMap.continuousOn
  have hCpre : IsPreconnected C := by
    have h1 : IsPreconnected {s : I | 0 < (s : ℝ)} := by
      have hEq : {s : I | 0 < (s : ℝ)} = Ioi (0 : I) := rfl
      rw [hEq]
      exact isPreconnected_Ioi
    exact h1.image (hairMap half) (continuous_hairMap half).continuousOn
  have hAne : A.Nonempty := ⟨⟨0, 0⟩, 0, by norm_num, rfl⟩
  have hBne : B.Nonempty := ⟨⟨1, 0⟩, 1, by norm_num, rfl⟩
  have hCne : C.Nonempty := ⟨⟨half, 1⟩, 1, by norm_num, rfl⟩
  have hAB : Disjoint A B := disjoint_left.2 fun _ h1 h2 ↦ by
    rcases h1 with ⟨t₁, ht₁, rfl⟩
    rcases h2 with ⟨t₂, ht₂, hEq⟩
    have ht : t₁ = t₂ := congrArg Space.base hEq.symm
    subst ht
    have h1' : (t₁ : ℝ) < 1 / 2 := ht₁
    have h2' : (1 / 2 : ℝ) < (t₁ : ℝ) := ht₂
    exact lt_asymm h1' h2'
  have hAC : Disjoint A C := disjoint_left.2 fun _ h1 h2 ↦ by
    rcases h1 with ⟨t₁, _, rfl⟩
    rcases h2 with ⟨s₂, hs₂, hEq⟩
    have hs : (0 : I) = s₂ := congrArg Space.height hEq.symm
    have h0 : (0 : ℝ) = (s₂ : ℝ) := congrArg Subtype.val hs
    have hpos : (0 : ℝ) < (s₂ : ℝ) := hs₂
    linarith
  have hBC : Disjoint B C := disjoint_left.2 fun _ h1 h2 ↦ by
    rcases h1 with ⟨t₁, _, rfl⟩
    rcases h2 with ⟨s₂, hs₂, hEq⟩
    have hs : (0 : I) = s₂ := congrArg Space.height hEq.symm
    have h0 : (0 : ℝ) = (s₂ : ℝ) := congrArg Subtype.val hs
    have hpos : (0 : ℝ) < (s₂ : ℝ) := hs₂
    linarith
  have hpA_not : p ∉ A := by
    rintro ⟨t, ht, hEq⟩
    have htb : t = half := congrArg Space.base hEq
    subst htb
    exact lt_irrefl (1 / 2 : ℝ) ht
  have hpB_not : p ∉ B := by
    rintro ⟨t, ht, hEq⟩
    have htb : t = half := congrArg Space.base hEq
    subst htb
    exact lt_irrefl (1 / 2 : ℝ) ht
  have hpC_not : p ∉ C := by
    rintro ⟨s, hs, hEq⟩
    have hsh : s = 0 := congrArg Space.height hEq
    subst hsh
    exact lt_irrefl (0 : ℝ) hs
  have hpA : p ∈ closure A := by
    rw [mem_closure_iff]
    intro U hUo hpU
    obtain ⟨r, hrpos, hrU⟩ := exists_baseNhd_subset hUo hpU
    let δ : ℝ := min (r / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (half_pos hrpos) (by norm_num)
    let t : I := ⟨1 / 2 - δ, by linarith [min_le_right (r / 2) (1 / 4)], by linarith⟩
    refine ⟨baseMap t, hrU ⟨?_, fun _ ↦ hrpos⟩, ⟨t, by change 1 / 2 - δ < 1 / 2; linarith, rfl⟩⟩
    change |(1 / 2 - δ) - (1 / 2 : ℝ)| < r
    have h1 : (1 / 2 - δ) - (1 / 2 : ℝ) = -δ := by ring
    rw [h1, abs_neg, abs_of_pos hδpos]
    linarith [min_le_left (r / 2) (1 / 4)]
  have hpB : p ∈ closure B := by
    rw [mem_closure_iff]
    intro U hUo hpU
    obtain ⟨r, hrpos, hrU⟩ := exists_baseNhd_subset hUo hpU
    let δ : ℝ := min (r / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (half_pos hrpos) (by norm_num)
    let t : I := ⟨1 / 2 + δ, by linarith, by linarith [min_le_right (r / 2) (1 / 4)]⟩
    refine ⟨baseMap t, hrU ⟨?_, fun _ ↦ hrpos⟩,
      ⟨t, by change (1 / 2 : ℝ) < 1 / 2 + δ; linarith, rfl⟩⟩
    change |(1 / 2 + δ) - (1 / 2 : ℝ)| < r
    have h1 : (1 / 2 + δ) - (1 / 2 : ℝ) = δ := by ring
    rw [h1, abs_of_pos hδpos]
    linarith [min_le_left (r / 2) (1 / 4)]
  have hpC : p ∈ closure C := by
    rw [mem_closure_iff]
    intro U hUo hpU
    obtain ⟨r, hrpos, hrU⟩ := exists_baseNhd_subset hUo hpU
    let δ : ℝ := min (r / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hrpos) (by norm_num)
    let s : I := ⟨δ, hδpos.le, (min_le_right _ _).trans (by norm_num)⟩
    refine ⟨hairMap half s, hrU ⟨by simp [hairMap, hrpos], fun _ ↦ ?_⟩, ⟨s, hδpos, rfl⟩⟩
    change δ < r
    linarith [min_le_left (r / 2) (1 / 2)]
  have hside : ∀ {S : Set Space}, IsPreconnected S → p ∉ S → S ⊆ Iio p ∨ S ⊆ Ioi p := by
    intro S hS hpS
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    rw [not_subset] at h1 h2
    obtain ⟨x, hxS, hx1⟩ := h1
    obtain ⟨y, hyS, hy2⟩ := h2
    have hxgt : p < x := lt_of_le_of_ne (le_of_not_gt hx1) fun heq ↦ hpS (heq ▸ hxS)
    have hylt : y < p := lt_of_le_of_ne (le_of_not_gt hy2) fun heq ↦ hpS (heq.symm ▸ hyS)
    have hcov : S ⊆ Iio p ∪ Ioi p := fun z hz ↦ by
      rcases lt_or_gt_of_ne (fun (heq : z = p) ↦ hpS (heq ▸ hz)) with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    obtain ⟨w, _, hw1, hw2⟩ := hS (Iio p) (Ioi p) isOpen_Iio isOpen_Ioi hcov
      ⟨y, hyS, hylt⟩ ⟨x, hxS, hxgt⟩
    exact lt_asymm hw1 hw2
  rcases hside hApre hpA_not with hAl | hAr <;>
    rcases hside hBpre hpB_not with hBl | hBr <;>
    rcases hside hCpre hpC_not with hCl | hCr
  · exact not_two_preconnected_Iio_closure hApre hBpre hAne hBne hAB hAl hBl hpA hpB
  · exact not_two_preconnected_Iio_closure hApre hBpre hAne hBne hAB hAl hBl hpA hpB
  · exact not_two_preconnected_Iio_closure hApre hCpre hAne hCne hAC hAl hCl hpA hpC
  · exact not_two_preconnected_Ioi_closure hBpre hCpre hBne hCne hBC hBr hCr hpB hpC
  · exact not_two_preconnected_Iio_closure hBpre hCpre hBne hCne hBC hBl hCl hpB hpC
  · exact not_two_preconnected_Ioi_closure hApre hCpre hAne hCne hAC hAr hCr hpA hpC
  · exact not_two_preconnected_Ioi_closure hApre hBpre hAne hBne hAB hAr hBr hpA hpB
  · exact not_two_preconnected_Ioi_closure hApre hBpre hAne hBne hAB hAr hBr hpA hpB

end ConnectedEberleinComb

end TopologyByExample
