/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Partial
public import LeanPool.FiniteStateNormality.DoobSelection.Domination

/-!
# Doob's theorem for non-anticipating selection

The true infinite-output domain is retained throughout. Its pushforward is
always dominated by the iid input law. Only the a.e.-infinite-output hypothesis
upgrades that subprobability conclusion to equality. Zero-probability letters
are permitted, and the selector state space need not be finite or countable.
-/
@[expose] public section
noncomputable section
namespace DoobSelection
open MeasureTheory Set
open scoped ENNReal
variable {α : Type*} {Q : Type*}

/-- The output of the actual partial map, with its domain as a subtype. -/
def partialOutput (M : Selector α Q) (x : {x : ℕ → α // M.InfiniteOutput x}) : ℕ → α :=
  Classical.choose x.property.exists_produces

theorem partialOutput_produces (M : Selector α Q)
    (x : {x : ℕ → α // M.InfiniteOutput x}) : M.Produces x.val (partialOutput M x) :=
  Classical.choose_spec x.property.exists_produces

theorem partialOutput_eq_totalOutput (M : Selector α Q) (a : α)
    (x : {x : ℕ → α // M.InfiniteOutput x}) : partialOutput M x = totalOutput M a x.val := by
  classical
  simp [partialOutput, totalOutput, x.property]

/-- Ordinary measurability on the measurable domain of the partial map. -/
theorem measurable_partialOutput [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) : Measurable (partialOutput M) := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  have he : partialOutput M = totalOutput M a ∘ Subtype.val := by
    funext x
    exact partialOutput_eq_totalOutput M a x
  rw [he]
  exact (measurable_totalOutput M a).comp measurable_subtype_coe

/-- Partial inverse image: an input belongs only if an infinite output exists. -/
def selectedPreimage (M : Selector α Q) (s : Set (ℕ → α)) : Set (ℕ → α) :=
  {x | ∃ h : M.InfiniteOutput x, partialOutput M ⟨x, h⟩ ∈ s}

section PartialMeasure

theorem selectedPreimage_eq (M : Selector α Q) (a : α) (s : Set (ℕ → α)) :
    selectedPreimage M s = (totalOutput M a ⁻¹' s) ∩ {x | M.InfiniteOutput x} := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨by simpa only [partialOutput_eq_totalOutput M a ⟨x,hx⟩, mem_preimage] using hs, hx⟩
  · rintro ⟨hs, hx⟩
    exact ⟨hx, by simpa only [partialOutput_eq_totalOutput M a ⟨x,hx⟩, mem_preimage] using hs⟩

variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurableSet_selectedPreimage (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) {s : Set (ℕ → α)} (hs : MeasurableSet s) :
    MeasurableSet (selectedPreimage M s) := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  rw [selectedPreimage_eq M a]
  exact ((measurable_totalOutput M a) hs).inter (measurableSet_infiniteOutput M)

/-- Measure domination for arbitrary non-anticipating partial selection. -/
theorem partialLaw_le (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (a : α) : partialLaw μ M a ≤ bernoulli μ :=
  measure_le_of_prefixAtom_le _ _ (partialLaw_atom_le μ M a)

/-- Source-facing form of the partial measure bound, with no default letter. -/
theorem measure_selectedPreimage_le (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) {s : Set (ℕ → α)} (hs : MeasurableSet s) :
    bernoulli μ (selectedPreimage M s) ≤ bernoulli μ s := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  rw [selectedPreimage_eq M a, ← partialLaw_apply μ M a hs]
  exact partialLaw_le μ M a s

/-- Full domain mass upgrades domination to equality. -/
theorem partialLaw_eq_of_ae_infinite (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (a : α) (h : ∀ᵐ x ∂bernoulli μ, M.InfiniteOutput x) :
    partialLaw μ M a = bernoulli μ := by
  classical
  apply Measure.eq_of_le_of_measure_univ_eq (partialLaw_le μ M a)
  rw [partialLaw_univ, measure_univ]
  exact (mem_ae_iff_prob_eq_one (measurableSet_infiniteOutput M)).mp h

/-- Doob's measure-preservation identity for the true partial inverse image. -/
theorem measure_selectedPreimage_eq_of_ae_infinite (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (h : ∀ᵐ x ∂bernoulli μ, M.InfiniteOutput x)
    {s : Set (ℕ → α)} (hs : MeasurableSet s) :
    bernoulli μ (selectedPreimage M s) = bernoulli μ s := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  rw [selectedPreimage_eq M a, ← partialLaw_apply μ M a hs,
    partialLaw_eq_of_ae_infinite μ M a h]

/-- Totalization is harmless exactly here: the added inputs form a null set. -/
theorem measurePreserving_totalOutput (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (a : α) (h : ∀ᵐ x ∂bernoulli μ, M.InfiniteOutput x) :
    MeasurePreserving (totalOutput M a) (bernoulli μ) (bernoulli μ) := by
  classical
  refine ⟨measurable_totalOutput M a, ?_⟩
  have hp := partialLaw_eq_of_ae_infinite μ M a h
  change ((bernoulli μ).restrict {x | M.InfiniteOutput x}).map (totalOutput M a) = _ at hp
  rw [Measure.restrict_eq_self_of_ae_mem (s := {x | M.InfiniteOutput x}) h] at hp
  exact hp

/-- Any totalization agreeing with the genuine output on its domain
has the same law when that domain has full measure. -/
theorem map_eq_of_ae_infinite (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (h : ∀ᵐ x ∂bernoulli μ, M.InfiniteOutput x)
    (T : (ℕ → α) → (ℕ → α))
    (hT : ∀ x, M.InfiniteOutput x → M.Produces x (T x)) :
    (bernoulli μ).map T = bernoulli μ := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  have he : T =ᵐ[bernoulli μ] totalOutput M a := by
    filter_upwards [h] with x hx
    exact (hT x hx).unique (totalOutput_produces M a hx) hx
  rw [Measure.map_congr he]
  exact (measurePreserving_totalOutput μ M a h).map_eq

/-- The whole-history strategies of Huang and Mayordomo, Section 3.1, require no
finite-state assumption. -/
theorem historyStrategy_measure_preserving (μ : Measure α) [IsProbabilityMeasure μ]
    (τ : List α → Bool)
    (h : ∀ᵐ x ∂bernoulli μ, (historySelector τ).InfiniteOutput x)
    {s : Set (ℕ → α)} (hs : MeasurableSet s) :
    bernoulli μ (selectedPreimage (historySelector τ) s) = bernoulli μ s :=
  measure_selectedPreimage_eq_of_ae_infinite μ (historySelector τ) h hs

/-- Domination also controls the completed sigma-algebra used in the exposition. -/
theorem nullMeasurableSet_selectedPreimage (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) {s : Set (ℕ → α)} (hs : NullMeasurableSet s (bernoulli μ)) :
    NullMeasurableSet (selectedPreimage M s) (bernoulli μ) := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  have hf : QuasiMeasurePreserving (totalOutput M a)
      ((bernoulli μ).restrict {x | M.InfiniteOutput x}) (bernoulli μ) :=
    ⟨(measurable_totalOutput M a).aemeasurable, (partialLaw_le μ M a).absolutelyContinuous⟩
  rw [selectedPreimage_eq M a]
  exact (nullMeasurableSet_restrict (measurableSet_infiniteOutput M).nullMeasurableSet).mp
    (hs.preimage hf)

theorem partialLaw_apply_null (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (a : α) {s : Set (ℕ → α)}
    (hs : NullMeasurableSet s (bernoulli μ)) :
    partialLaw μ M a s = bernoulli μ (selectedPreimage M s) := by
  classical
  have hs' : NullMeasurableSet s (partialLaw μ M a) := hs.mono (partialLaw_le μ M a)
  rw [selectedPreimage_eq M a]
  change (((bernoulli μ).restrict {x | M.InfiniteOutput x}).map (totalOutput M a)) s = _
  rw [Measure.map_apply₀ (measurable_totalOutput M a).aemeasurable hs',
    Measure.restrict_apply₀' (measurableSet_infiniteOutput M).nullMeasurableSet]

theorem measure_selectedPreimage_le_null (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) {s : Set (ℕ → α)} (hs : NullMeasurableSet s (bernoulli μ)) :
    bernoulli μ (selectedPreimage M s) ≤ bernoulli μ s := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  rw [← partialLaw_apply_null μ M a hs]
  exact partialLaw_le μ M a s

/-- Doob's equality, including measurable sets completed by arbitrary null subsets. -/
theorem measure_selectedPreimage_eq_of_ae_infinite_null
    (μ : Measure α) [IsProbabilityMeasure μ] (M : Selector α Q)
    (h : ∀ᵐ x ∂bernoulli μ, M.InfiniteOutput x)
    {s : Set (ℕ → α)} (hs : NullMeasurableSet s (bernoulli μ)) :
    bernoulli μ (selectedPreimage M s) = bernoulli μ s := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  rw [← partialLaw_apply_null μ M a hs, partialLaw_eq_of_ae_infinite μ M a h]

end PartialMeasure

/-- The empty selector illustrates why domination, not preservation, is the
unconditional statement. Its partial output law has total mass zero. -/
theorem partialLaw_none
    [MeasurableSpace α] (μ : Measure α) (a : α) :
    partialLaw μ (Selector.none α) a = 0 := by
  classical
  have he : {x : ℕ → α | (Selector.none α).InfiniteOutput x} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact Selector.none_not_infiniteOutput x
  simp [partialLaw, he]

end DoobSelection
end
