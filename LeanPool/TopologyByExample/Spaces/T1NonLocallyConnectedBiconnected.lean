/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.FreeUltrafilterTopology
public import LeanPool.TopologyByExample.Spaces.MillerAttachmentSpaces
public import LeanPool.TopologyByExample.Spaces.MillerNyikosBlowUpSpaces
public import LeanPool.TopologyByExample.Spaces.Rationals
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.TwoLimitSequence
public import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.PSpaces

/-!
# Four `T₁`, non-Hausdorff, non-locally-connected dispersion-free biconnected spaces

This file settles the four `T₁ ∧ ¬T₂ ∧ ¬LC` dispersion-free biconnected rows in the 28-property
study:

1. `MillerTwoLimit` (under CH): `T₁`, `¬T₂`, `¬LC`, `¬SC`, biconnected, dispersion-free, TPD,
   countably metacompact (`1100000000100000100100000001`).
2. `MillerNyikosTwoLimitBlowUp` (under diamond): `T₁`, `¬T₂`, `¬LC`, `¬SC`, biconnected,
   dispersion-free, TPD, not countably metacompact (`1100000000100000100100000000`).
3. `UltrafilterDoubledRationals` (in ZFC): `T₁`, `¬T₂`, `¬LC`, `SC`, biconnected,
   dispersion-free, TPD, countably metacompact (`1100000000100000101100000001`).
4. `UltrafilterDoubledRudinRationals` (in ZFC): `T₁`, `¬T₂`, `¬LC`, `SC`, biconnected,
   dispersion-free, TPD, not countably metacompact (`1100000000100000101100000000`).

For rows 3 and 4, we introduce the general functor `UltrafilterDoubleSpace U` in ZFC: given any
nonempty `T₁`, totally disconnected space `U` with no isolated points, we form
`ℕ ⊔ U ⊔ U` where `ℕ` is open with the free ultrafilter topology of `Filter.hyperfilter ℕ`, the
first copy `base '' univ` of `U` is open with the topology of `U`, and a basic open neighbourhood
of each duplicate point `dup u` combines a set in `hyperfilter ℕ` on `ℕ` with a deleted
neighbourhood `W \ {u}` in `base '' univ`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample.T1NonLocallyConnectedBiconnected

/-! ### Row 1: `MillerAttach hCH TwoLimitSequence` (under CH) -/

private theorem millerAttach_t1Space {hCH : continuum.{0} = aleph 1} {D : Type*}
    [TopologicalSpace D] [SeparableSpace D] [T1Space D] :
    T1Space (S2MillerRefinements.MillerAttach hCH D) := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  rw [S2MillerRefinements.MillerAttach.isOpen_iff]
  cases x with
  | old z =>
    refine ⟨?_, fun d _ ↦ ?_⟩
    · have heq : S2MillerRefinements.MillerAttach.old ⁻¹'
          ({S2MillerRefinements.MillerAttach.old z}ᶜ :
            Set (S2MillerRefinements.MillerAttach hCH D)) = {z}ᶜ := by
        ext w
        simp
      rw [heq]
      exact isClosed_singleton.isOpen_compl
    · let ε : ℝ := dist z.val (S2MillerRefinements.millerOffSeedPoint hCH)
      have hε : 0 < ε := dist_pos.mpr z.property
      refine ⟨Set.univ, ε, 1, isOpen_univ, trivial, hε, zero_lt_one, le_rfl, fun w hw ↦ ?_⟩
      cases w with
      | rem _ => simp
      | old v =>
        intro hvz
        have hveq : v = z := by cases hvz; rfl
        subst hveq
        have hlt : dist v.val (S2MillerRefinements.millerOffSeedPoint hCH) < ε :=
          Metric.mem_ball.mp hw.1
        exact lt_irrefl _ hlt
  | rem d₀ =>
    refine ⟨?_, fun d hd ↦ ?_⟩
    · have heq : S2MillerRefinements.MillerAttach.old ⁻¹'
          ({S2MillerRefinements.MillerAttach.rem d₀}ᶜ :
            Set (S2MillerRefinements.MillerAttach hCH D)) = Set.univ := by
        ext w
        simp
      rw [heq]
      exact isOpen_univ
    · have hne : d ≠ d₀ := fun h ↦ hd (congrArg S2MillerRefinements.MillerAttach.rem h)
      refine ⟨{d₀}ᶜ, 1, 1, isClosed_singleton.isOpen_compl, hne, zero_lt_one, zero_lt_one, le_rfl,
        fun w hw ↦ ?_⟩
      cases w with
      | old _ => simp
      | rem d' =>
        intro hEq
        have hd' : d' = d₀ := by cases hEq; rfl
        exact hw hd'

private theorem millerAttach_not_t2Space {hCH : continuum.{0} = aleph 1} {D : Type*}
    [TopologicalSpace D] [SeparableSpace D] (h : ¬T2Space D) :
    ¬T2Space (S2MillerRefinements.MillerAttach hCH D) := fun _ ↦
  h (S2MillerRefinements.MillerAttach.isClosedEmbedding_rem
    (hCH := hCH) (D := D)).isEmbedding.t2Space

/-- Row 1 (`T₁ ∧ ¬T₂ ∧ ¬LC ∧ ¬SC ∧ CM` under CH): Miller attachment of `TwoLimitSequence`. -/
abbrev MillerTwoLimit (hCH : continuum.{0} = aleph 1) : Type :=
  S2MillerRefinements.MillerAttach hCH TwoLimitSequence

namespace MillerTwoLimit

/-- `MillerTwoLimit` is nonempty. -/
theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty (MillerTwoLimit hCH) :=
  inferInstance

/-- `MillerTwoLimit` is nontrivial. -/
theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial (MillerTwoLimit hCH) :=
  S2MillerRefinements.MillerAttach.nontrivial

/-- `MillerTwoLimit` is T₁. -/
theorem t1Space (hCH : continuum.{0} = aleph 1) : T1Space (MillerTwoLimit hCH) :=
  millerAttach_t1Space

/-- `MillerTwoLimit` is not Hausdorff. -/
theorem not_t2Space (hCH : continuum.{0} = aleph 1) : ¬T2Space (MillerTwoLimit hCH) :=
  millerAttach_not_t2Space TwoLimitSequence.not_t2Space

/-- `MillerTwoLimit` is biconnected. -/
theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) :
    BiconnectedSpace (MillerTwoLimit hCH) :=
  S2MillerRefinements.MillerAttach.biconnectedSpace

/-- `MillerTwoLimit` has no dispersion point. -/
theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint (MillerTwoLimit hCH) :=
  S2MillerRefinements.MillerAttach.not_hasDispersionPoint

/-- `MillerTwoLimit` is not strongly connected. -/
theorem not_stronglyConnectedSpace (hCH : continuum.{0} = aleph 1) :
    ¬StronglyConnectedSpace (MillerTwoLimit hCH) :=
  S2MillerRefinements.MillerAttach.not_stronglyConnectedSpace

/-- `MillerTwoLimit` is countably metacompact. -/
theorem countablyMetacompactSpace (hCH : continuum.{0} = aleph 1) :
    CountablyMetacompactSpace (MillerTwoLimit hCH) := by
  let _ : CountablyMetacompactSpace TwoLimitSequence :=
    S2MillerRefinements.countablyMetacompactSpace_of_countable_t1
  exact S2MillerRefinements.MillerAttach.countablyMetacompactSpace

end MillerTwoLimit

/-! ### Row 2: `MillerConeBlowUp` over `NyikosDowker.Space ⊕ TwoLimitSequence` (under diamond) -/

/-- Row 2 (`T₁ ∧ ¬T₂ ∧ ¬LC ∧ ¬SC ∧ ¬CM` under diamond): Miller cone blow-up over
`NyikosDowker.Space hdiam ⊕ TwoLimitSequence`. -/
abbrev MillerNyikosTwoLimitBlowUp (hdiam : OrdinalCombinatorics.Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis (NyikosDowker.Space hdiam ⊕ TwoLimitSequence)

namespace MillerNyikosTwoLimitBlowUp

/-- `MillerNyikosTwoLimitBlowUp` is nonempty. -/
theorem nonempty (hdiam : OrdinalCombinatorics.Diamond) :
    Nonempty (MillerNyikosTwoLimitBlowUp hdiam) := inferInstance

/-- `MillerNyikosTwoLimitBlowUp` is nontrivial. -/
theorem nontrivial (hdiam : OrdinalCombinatorics.Diamond) :
    Nontrivial (MillerNyikosTwoLimitBlowUp hdiam) := inferInstance

/-- `MillerNyikosTwoLimitBlowUp` is T₁. -/
theorem t1Space (hdiam : OrdinalCombinatorics.Diamond) :
    T1Space (MillerNyikosTwoLimitBlowUp hdiam) := inferInstance

/-- `MillerNyikosTwoLimitBlowUp` is not Hausdorff. -/
theorem not_t2Space (hdiam : OrdinalCombinatorics.Diamond) :
    ¬T2Space (MillerNyikosTwoLimitBlowUp hdiam) := by
  intro _
  let _ : T2Space (NyikosDowker.Space hdiam ⊕ TwoLimitSequence) :=
    MillerConeBlowUp.isClosedEmbedding_fibre.isEmbedding.t2Space
  have hinr : IsClosedEmbedding
      (Sum.inr : TwoLimitSequence → NyikosDowker.Space hdiam ⊕ TwoLimitSequence) :=
    IsClosedEmbedding.inr
  exact TwoLimitSequence.not_t2Space hinr.isEmbedding.t2Space

/-- `MillerNyikosTwoLimitBlowUp` is biconnected. -/
theorem biconnectedSpace (hdiam : OrdinalCombinatorics.Diamond) :
    BiconnectedSpace (MillerNyikosTwoLimitBlowUp hdiam) := by
  let _ : TotallyDisconnectedSpace (NyikosDowker.Space hdiam ⊕ TwoLimitSequence) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact MillerConeBlowUp.biconnectedSpace

/-- `MillerNyikosTwoLimitBlowUp` has no dispersion point. -/
theorem not_hasDispersionPoint (hdiam : OrdinalCombinatorics.Diamond) :
    ¬HasDispersionPoint (MillerNyikosTwoLimitBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint

/-- `MillerNyikosTwoLimitBlowUp` is not strongly connected. -/
theorem not_stronglyConnectedSpace (hdiam : OrdinalCombinatorics.Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosTwoLimitBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace

/-- `MillerNyikosTwoLimitBlowUp` is not countably metacompact. -/
theorem not_countablyMetacompactSpace (hdiam : OrdinalCombinatorics.Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosTwoLimitBlowUp hdiam) := by
  refine MillerConeBlowUp.not_countablyMetacompactSpace_of_not fun h ↦ ?_
  have hc : IsClosedEmbedding
      (Sum.inl : NyikosDowker.Space hdiam → NyikosDowker.Space hdiam ⊕ TwoLimitSequence) :=
    IsClosedEmbedding.inl
  exact NyikosDowker.physical_not_countablyMetacompactSpace _ _ hc.countablyMetacompactSpace

end MillerNyikosTwoLimitBlowUp

/-! ### The `UltrafilterDoubleSpace` functor (ZFC) -/

/-- Given a space `U`, `UltrafilterDoubleSpace U` is the disjoint union of `ℕ` (carrying the free
ultrafilter topology of `Filter.hyperfilter ℕ`), a copy `base '' univ` of `U` (open with the
topology of `U`), and a duplicate copy `dup '' univ` of `U` whose neighbourhoods meet `ℕ` in
members of `hyperfilter ℕ` and contain deleted neighbourhoods in `base '' univ`. -/
inductive UltrafilterDoubleSpace (U : Type*) : Type _
  | nat (n : ℕ)
  | base (u : U)
  | dup (u : U)

namespace UltrafilterDoubleSpace

section Core

variable {U : Type*}

/-- `UltrafilterDoubleSpace U` is nonempty. -/
instance instNonempty : Nonempty (UltrafilterDoubleSpace U) := ⟨.nat 0⟩

/-- `UltrafilterDoubleSpace U` is nontrivial. -/
instance instNontrivial : Nontrivial (UltrafilterDoubleSpace U) :=
  ⟨⟨.nat 0, .nat 1, by simp⟩⟩

/-- `UltrafilterDoubleSpace U` is countable whenever `U` is countable. -/
instance instCountable [Countable U] : Countable (UltrafilterDoubleSpace U) := by
  let enc : UltrafilterDoubleSpace U → ℕ ⊕ (U ⊕ U)
    | .nat n => .inl n
    | .base u => .inr (.inl u)
    | .dup u => .inr (.inr u)
  have hinj : Function.Injective enc := by
    rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [enc]
  exact hinj.countable

/-- Membership in `hyperfilter ℕ` excludes finite sets. -/
private theorem notMem_hyperfilter_of_finite {s : Set ℕ} (hs : s.Finite) :
    s ∉ (hyperfilter ℕ : Filter ℕ) := fun h ↦
  (hyperfilter ℕ).compl_notMem_iff.mpr h (hyperfilter_le_cofinite hs.compl_mem_cofinite)

variable [TopologicalSpace U]

/-- The topology on `UltrafilterDoubleSpace U`. -/
instance instTopologicalSpace : TopologicalSpace (UltrafilterDoubleSpace U) where
  IsOpen O :=
    ((nat ⁻¹' O) ∈ (hyperfilter ℕ : Filter ℕ) ∨ nat ⁻¹' O = ∅) ∧
    IsOpen (base ⁻¹' O) ∧
    ∀ u : U, dup u ∈ O →
      (nat ⁻¹' O) ∈ (hyperfilter ℕ : Filter ℕ) ∧
      ∃ W : Set U, IsOpen W ∧ u ∈ W ∧ W \ {u} ⊆ base ⁻¹' O
  isOpen_univ :=
    ⟨Or.inl univ_mem, isOpen_univ, fun u _ ↦
      ⟨univ_mem, Set.univ, isOpen_univ, trivial, subset_univ _⟩⟩
  isOpen_inter O₁ O₂ h₁ h₂ := by
    refine ⟨?_, h₁.2.1.inter h₂.2.1, fun u ⟨hu₁, hu₂⟩ ↦ ?_⟩
    · rcases h₁.1 with h1 | h1 <;> rcases h₂.1 with h2 | h2
      · exact Or.inl (inter_mem h1 h2)
      · exact Or.inr (by rw [preimage_inter, h2, inter_empty])
      · exact Or.inr (by rw [preimage_inter, h1, empty_inter])
      · exact Or.inr (by rw [preimage_inter, h1, empty_inter])
    · obtain ⟨hf1, W₁, hW₁, huW₁, hsub₁⟩ := h₁.2.2 u hu₁
      obtain ⟨hf2, W₂, hW₂, huW₂, hsub₂⟩ := h₂.2.2 u hu₂
      refine ⟨inter_mem hf1 hf2, W₁ ∩ W₂, hW₁.inter hW₂, ⟨huW₁, huW₂⟩, fun v ⟨⟨hv1, hv2⟩, hvu⟩ ↦
        ⟨hsub₁ ⟨hv1, hvu⟩, hsub₂ ⟨hv2, hvu⟩⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_, fun u ⟨O, hOS, huO⟩ ↦ ?_⟩
    · by_cases hex : ∃ O ∈ S, nat ⁻¹' O ∈ (hyperfilter ℕ : Filter ℕ)
      · obtain ⟨O, hOS, hOf⟩ := hex
        exact Or.inl (mem_of_superset hOf (preimage_mono (subset_sUnion_of_mem hOS)))
      · push Not at hex
        refine Or.inr ?_
        ext n
        simp only [mem_preimage, mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro O hOS hn
        have hemp : nat ⁻¹' O = ∅ := (hS O hOS).1.resolve_left (hex O hOS)
        exact Set.eq_empty_iff_forall_notMem.mp hemp n hn
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun O hOS ↦ (hS O hOS).2.1
    · obtain ⟨hf, W, hWo, huW, hsub⟩ := (hS O hOS).2.2 u huO
      exact ⟨mem_of_superset hf (preimage_mono (subset_sUnion_of_mem hOS)),
        W, hWo, huW, hsub.trans (preimage_mono (subset_sUnion_of_mem hOS))⟩

/-- Characterisation of open sets in `UltrafilterDoubleSpace U`. -/
theorem isOpen_iff {O : Set (UltrafilterDoubleSpace U)} :
    IsOpen O ↔
      ((nat ⁻¹' O) ∈ (hyperfilter ℕ : Filter ℕ) ∨ nat ⁻¹' O = ∅) ∧
      IsOpen (base ⁻¹' O) ∧
      ∀ u : U, dup u ∈ O →
        (nat ⁻¹' O) ∈ (hyperfilter ℕ : Filter ℕ) ∧
        ∃ W : Set U, IsOpen W ∧ u ∈ W ∧ W \ {u} ⊆ base ⁻¹' O := Iff.rfl

/-- An open set meeting `range nat` has preimage in `hyperfilter ℕ`. -/
theorem nat_preimage_mem_of_isOpen {O : Set (UltrafilterDoubleSpace U)} (hO : IsOpen O)
    {n : ℕ} (hn : nat n ∈ O) : nat ⁻¹' O ∈ (hyperfilter ℕ : Filter ℕ) :=
  (isOpen_iff.mp hO).1.resolve_right (Set.Nonempty.ne_empty ⟨n, hn⟩)

/-- For any `S ∈ hyperfilter ℕ`, `nat '' S` is open in `UltrafilterDoubleSpace U`. -/
theorem isOpen_image_nat {S : Set ℕ} (hS : S ∈ (hyperfilter ℕ : Filter ℕ)) :
    IsOpen (nat '' S : Set (UltrafilterDoubleSpace U)) := by
  refine isOpen_iff.mpr ⟨Or.inl ?_, ?_, fun u ⟨n, _, hn⟩ ↦ by cases hn⟩
  · convert hS using 1
    ext n
    simp
  · have heq : base ⁻¹' (nat '' S : Set (UltrafilterDoubleSpace U)) = ∅ := by
      ext u
      simp
    rw [heq]
    exact isOpen_empty

/-- `range nat` is open in `UltrafilterDoubleSpace U`. -/
theorem isOpen_range_nat : IsOpen (range (nat : ℕ → UltrafilterDoubleSpace U)) := by
  simpa only [image_univ] using isOpen_image_nat (U := U) univ_mem

/-- `base : U → UltrafilterDoubleSpace U` is an open embedding. -/
theorem isOpenEmbedding_base : IsOpenEmbedding (base : U → UltrafilterDoubleSpace U) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_def.mpr fun _ hO ↦ (isOpen_iff.mp hO).2.1
  · intro u₁ u₂ h; cases h; rfl
  · intro W hW
    refine isOpen_iff.mpr ⟨Or.inr (by ext n; simp), ?_, fun u ⟨v, _, hv⟩ ↦ by cases hv⟩
    convert hW using 1
    ext u
    simp

/-- `UltrafilterDoubleSpace U` is `T₁` whenever `U` is `T₁`. -/
theorem t1Space [T1Space U] : T1Space (UltrafilterDoubleSpace U) := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  rw [isOpen_iff]
  cases x with
  | nat n₀ =>
    have hmem : ({n₀}ᶜ : Set ℕ) ∈ (hyperfilter ℕ : Filter ℕ) :=
      hyperfilter_le_cofinite (finite_singleton n₀).compl_mem_cofinite
    have hpre : nat ⁻¹' ({nat n₀}ᶜ : Set (UltrafilterDoubleSpace U)) = {n₀}ᶜ := by
      ext n; simp
    refine ⟨Or.inl (hpre ▸ hmem), ?_, fun u _ ↦ ⟨hpre ▸ hmem, Set.univ, isOpen_univ, trivial, ?_⟩⟩
    · have : base ⁻¹' ({nat n₀}ᶜ : Set (UltrafilterDoubleSpace U)) = Set.univ := by ext u; simp
      rw [this]; exact isOpen_univ
    · intro v _; simp
  | base u₀ =>
    have hpre : nat ⁻¹' ({base u₀}ᶜ : Set (UltrafilterDoubleSpace U)) = Set.univ := by
      ext n; simp
    have hb : base ⁻¹' ({base u₀}ᶜ : Set (UltrafilterDoubleSpace U)) = {u₀}ᶜ := by
      ext u; simp
    refine ⟨Or.inl (hpre ▸ univ_mem), hb ▸ isClosed_singleton.isOpen_compl, fun u _ ↦
      ⟨hpre ▸ univ_mem, ?_⟩⟩
    by_cases hu : u = u₀
    · subst hu
      refine ⟨Set.univ, isOpen_univ, trivial, fun v hv ↦ ?_⟩
      rw [hb]
      exact hv.2
    · refine ⟨{u₀}ᶜ, isClosed_singleton.isOpen_compl, hu, fun v hv ↦ ?_⟩
      rw [hb]
      exact hv.1
  | dup u₀ =>
    have hpre : nat ⁻¹' ({dup u₀}ᶜ : Set (UltrafilterDoubleSpace U)) = Set.univ := by
      ext n; simp
    refine ⟨Or.inl (hpre ▸ univ_mem), ?_, fun u _ ↦
      ⟨hpre ▸ univ_mem, Set.univ, isOpen_univ, trivial, fun v _ ↦ by simp⟩⟩
    have : base ⁻¹' ({dup u₀}ᶜ : Set (UltrafilterDoubleSpace U)) = Set.univ := by ext u; simp
    rw [this]; exact isOpen_univ

/-- `UltrafilterDoubleSpace U` is never Hausdorff. -/
theorem not_t2Space : ¬T2Space (UltrafilterDoubleSpace U) := by
  intro _
  obtain ⟨O₁, O₂, hO₁, hO₂, h0, h1, hdisj⟩ :=
    t2_separation (show (nat 0 : UltrafilterDoubleSpace U) ≠ nat 1 by simp)
  have hf1 := nat_preimage_mem_of_isOpen hO₁ h0
  have hf2 := nat_preimage_mem_of_isOpen hO₂ h1
  obtain ⟨m, hm1, hm2⟩ := (hyperfilter ℕ).nonempty_of_mem (inter_mem hf1 hf2)
  exact disjoint_left.mp hdisj hm1 hm2

/-- `UltrafilterDoubleSpace U` is strongly connected whenever `U` has no isolated points. -/
theorem stronglyConnectedSpace (hno : ∀ u : U, ¬IsOpen ({u} : Set U)) :
    StronglyConnectedSpace (UltrafilterDoubleSpace U) := by
  refine ⟨fun f x y ↦ ?_⟩
  have hconst : ∀ z : UltrafilterDoubleSpace U, f z = f (nat 0) := by
    have hnat : ∀ n : ℕ, f (nat n) = f (nat 0) := by
      intro n
      by_contra hne
      obtain ⟨I, J, hIo, hJo, hnI, h0J, hIJ⟩ := t2_separation hne
      have hf1 := nat_preimage_mem_of_isOpen (hIo.preimage f.continuous) hnI
      have hf2 := nat_preimage_mem_of_isOpen (hJo.preimage f.continuous) h0J
      obtain ⟨m, hm1, hm2⟩ := (hyperfilter ℕ).nonempty_of_mem (inter_mem hf1 hf2)
      exact disjoint_left.mp hIJ hm1 hm2
    have hdup : ∀ u : U, f (dup u) = f (nat 0) := by
      intro u
      by_contra hne
      obtain ⟨I, J, hIo, hJo, huI, h0J, hIJ⟩ := t2_separation hne
      have hf := ((isOpen_iff.mp (hIo.preimage f.continuous)).2.2 u huI).1
      obtain ⟨m, hm⟩ := (hyperfilter ℕ).nonempty_of_mem hf
      exact disjoint_left.mp hIJ hm (hnat m ▸ h0J)
    intro z
    cases z with
    | nat n => exact hnat n
    | dup u => exact hdup u
    | base u =>
      rw [← hdup u]
      by_contra hne
      obtain ⟨I, J, hIo, hJo, hbI, hdJ, hIJ⟩ := t2_separation hne
      have hO₁ : IsOpen (f ⁻¹' I) := hIo.preimage f.continuous
      have hO₂ : IsOpen (f ⁻¹' J) := hJo.preimage f.continuous
      have hV₁ : IsOpen (base ⁻¹' (f ⁻¹' I)) := (isOpen_iff.mp hO₁).2.1
      obtain ⟨-, W, hWo, huW, hWsub⟩ := (isOpen_iff.mp hO₂).2.2 u hdJ
      have hVW_open : IsOpen (base ⁻¹' (f ⁻¹' I) ∩ W) := hV₁.inter hWo
      have huVW : u ∈ base ⁻¹' (f ⁻¹' I) ∩ W := ⟨hbI, huW⟩
      have hne_sing : base ⁻¹' (f ⁻¹' I) ∩ W ≠ {u} := fun heq ↦ hno u (heq ▸ hVW_open)
      obtain ⟨v, hvVW, hvu⟩ : ∃ v ∈ base ⁻¹' (f ⁻¹' I) ∩ W, v ≠ u := by
        by_contra hall
        push Not at hall
        apply hne_sing
        ext w
        exact ⟨fun hw ↦ hall w hw, fun hw ↦ hw ▸ huVW⟩
      exact disjoint_left.mp hIJ hvVW.1 (hWsub ⟨hvVW.2, hvu⟩)
  exact (hconst x).trans (hconst y).symm

/-- `UltrafilterDoubleSpace U` is not locally connected whenever `U` is nonempty, totally
disconnected, and has no isolated points. -/
theorem not_locallyConnectedSpace [Nonempty U] [TotallyDisconnectedSpace U]
    (hno : ∀ u : U, ¬IsOpen ({u} : Set U)) :
    ¬LocallyConnectedSpace (UltrafilterDoubleSpace U) := by
  intro hlc
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hnb : range (base : U → UltrafilterDoubleSpace U) ∈ 𝓝 (base u₀) :=
    isOpenEmbedding_base.isOpen_range.mem_nhds ⟨u₀, rfl⟩
  obtain ⟨O, hOsub, hOo, hu₀O, hOconn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hlc) (base u₀) _ hnb
  let W : Set U := base ⁻¹' O
  have hWo : IsOpen W := hOo.preimage isOpenEmbedding_base.continuous
  have hu₀W : u₀ ∈ W := hu₀O
  have himg : base '' W = O := image_preimage_eq_of_subset hOsub
  have hWpc : IsPreconnected W :=
    isOpenEmbedding_base.isInducing.isPreconnected_image.mp (himg.symm ▸ hOconn.isPreconnected)
  have hWsub : W.Subsingleton :=
    (isTotallyDisconnected_of_totallyDisconnectedSpace (univ : Set U)) W (subset_univ _) hWpc
  have hWeq : W = {u₀} := by
    ext v
    exact ⟨fun hv ↦ hWsub hv hu₀W, fun hv ↦ hv ▸ hu₀W⟩
  exact hno u₀ (hWeq ▸ hWo)

/-- The closed complement `(range nat)ᶜ` in `UltrafilterDoubleSpace U`. -/
abbrev ComplNat (U : Type*) : Type _ :=
  ↥((range (nat : ℕ → UltrafilterDoubleSpace U))ᶜ)

/-- Projection of the closed complement `(range nat)ᶜ` onto `U`. -/
def projCompl : ComplNat U → U
  | ⟨.nat n, h⟩ => (h ⟨n, rfl⟩).elim
  | ⟨.base u, _⟩ => u
  | ⟨.dup u, _⟩ => u

/-- `projCompl` is continuous. -/
theorem continuous_projCompl : Continuous (projCompl (U := U)) := by
  refine continuous_def.mpr fun A hA ↦ ?_
  let O : Set (UltrafilterDoubleSpace U) :=
    {x | match x with | .nat _ => True | .base u => u ∈ A | .dup u => u ∈ A}
  have hOo : IsOpen O := by
    refine isOpen_iff.mpr ⟨Or.inl univ_mem, hA, fun u hu ↦
      ⟨univ_mem, A, hA, hu, fun v hv ↦ hv.1⟩⟩
  have hpre : projCompl ⁻¹' A = Subtype.val ⁻¹' O := by
    ext ⟨x, hx⟩
    cases x with
    | nat n => exact (hx ⟨n, rfl⟩).elim
    | base u => rfl
    | dup u => rfl
  rw [hpre]
  exact hOo.preimage continuous_subtype_val

/-- The closed complement `(range nat)ᶜ` is totally disconnected whenever `U` is `T₁` and totally
disconnected. -/
theorem isTotallyDisconnected_compl_range_nat [T1Space U] [TotallyDisconnectedSpace U] :
    IsTotallyDisconnected ((range (nat : ℕ → UltrafilterDoubleSpace U))ᶜ) := by
  let _ : T1Space (UltrafilterDoubleSpace U) := t1Space
  intro S hSsub hSpc x hx y hy
  let S' : Set (ComplNat U) := Subtype.val ⁻¹' S
  have hS'img : Subtype.val '' S' = S := by
    ext w
    simp only [S', mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hSsub hw, hw⟩⟩
  have hS'pc : IsPreconnected S' :=
    IsInducing.subtypeVal.isPreconnected_image.mp (hS'img.symm ▸ hSpc)
  have hproj_pc : IsPreconnected (projCompl '' S') :=
    hS'pc.image projCompl continuous_projCompl.continuousOn
  have hproj_sub : (projCompl '' S').Subsingleton :=
    (isTotallyDisconnected_of_totallyDisconnectedSpace (univ : Set U)) _ (subset_univ _) hproj_pc
  let x' : ComplNat U := ⟨x, hSsub hx⟩
  let y' : ComplNat U := ⟨y, hSsub hy⟩
  have hu : projCompl x' = projCompl y' :=
    hproj_sub (mem_image_of_mem projCompl hx) (mem_image_of_mem projCompl hy)
  cases hx_case : x with
  | nat n => exact (hSsub hx ⟨n, hx_case.symm⟩).elim
  | base u =>
    cases hy_case : y with
    | nat n => exact (hSsub hy ⟨n, hy_case.symm⟩).elim
    | base v =>
      have huv : u = v := by simpa [x', y', hx_case, hy_case, projCompl] using hu
      rw [huv]
    | dup v =>
      have huv : u = v := by simpa [x', y', hx_case, hy_case, projCompl] using hu
      subst huv
      -- Separate `base u` and `dup u` inside `S` by `range base` and `{base u}ᶜ`.
      have hcov : S ⊆ range base ∪ ({base u}ᶜ : Set (UltrafilterDoubleSpace U)) := by
        intro z _
        by_cases hzu : z = base u
        · exact Or.inl ⟨u, hzu.symm⟩
        · exact Or.inr hzu
      obtain ⟨w, hwS, ⟨u', rfl⟩, hwu⟩ := hSpc (range base) ({base u}ᶜ)
        isOpenEmbedding_base.isOpen_range isClosed_singleton.isOpen_compl hcov
        ⟨base u, hx_case ▸ hx, ⟨u, rfl⟩⟩ ⟨dup u, hy_case ▸ hy, by simp⟩
      have hu' : projCompl (⟨base u', hSsub hwS⟩ : ComplNat U) = projCompl x' :=
        hproj_sub (mem_image_of_mem projCompl hwS) (mem_image_of_mem projCompl hx)
      have hu'eq : u' = u := by simpa [x', hx_case, projCompl] using hu'
      exact (hwu (congrArg base hu'eq)).elim
  | dup u =>
    cases hy_case : y with
    | nat n => exact (hSsub hy ⟨n, hy_case.symm⟩).elim
    | dup v =>
      have huv : u = v := by simpa [x', y', hx_case, hy_case, projCompl] using hu
      rw [huv]
    | base v =>
      have huv : u = v := by simpa [x', y', hx_case, hy_case, projCompl] using hu
      subst huv
      have hcov : S ⊆ range base ∪ ({base u}ᶜ : Set (UltrafilterDoubleSpace U)) := by
        intro z _
        by_cases hzu : z = base u
        · exact Or.inl ⟨u, hzu.symm⟩
        · exact Or.inr hzu
      obtain ⟨w, hwS, ⟨u', rfl⟩, hwu⟩ := hSpc (range base) ({base u}ᶜ)
        isOpenEmbedding_base.isOpen_range isClosed_singleton.isOpen_compl hcov
        ⟨base u, hy_case ▸ hy, ⟨u, rfl⟩⟩ ⟨dup u, hx_case ▸ hx, by simp⟩
      have hu' : projCompl (⟨base u', hSsub hwS⟩ : ComplNat U) = projCompl y' :=
        hproj_sub (mem_image_of_mem projCompl hwS) (mem_image_of_mem projCompl hy)
      have hu'eq : u' = u := by simpa [y', hy_case, projCompl] using hu'
      exact (hwu (congrArg base hu'eq)).elim

/-- `UltrafilterDoubleSpace U` is biconnected whenever `U` is `T₁`, totally disconnected, and has
no isolated points. -/
theorem biconnectedSpace [T1Space U] [TotallyDisconnectedSpace U]
    (hno : ∀ u : U, ¬IsOpen ({u} : Set U)) :
    BiconnectedSpace (UltrafilterDoubleSpace U) := by
  let _ : T1Space (UltrafilterDoubleSpace U) := t1Space
  let _ : StronglyConnectedSpace (UltrafilterDoubleSpace U) := stronglyConnectedSpace hno
  let _ : PreconnectedSpace (UltrafilterDoubleSpace U) := inferInstance
  have hmem_of_pc : ∀ {A : Set (UltrafilterDoubleSpace U)},
      IsPreconnected A → ¬A.Subsingleton → nat ⁻¹' A ∈ (hyperfilter ℕ : Filter ℕ) := by
    intro A hApc hAns
    have hmeet : (A ∩ range (nat : ℕ → UltrafilterDoubleSpace U)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : A ⊆ (range (nat : ℕ → UltrafilterDoubleSpace U))ᶜ :=
        (Set.disjoint_iff_inter_eq_empty.mpr hemp).subset_compl_right
      exact hAns (isTotallyDisconnected_compl_range_nat A hsub hApc)
    obtain ⟨_, hAn, n, rfl⟩ := hmeet
    by_contra hnot
    have hcompl : (nat ⁻¹' A)ᶜ ∈ (hyperfilter ℕ : Filter ℕ) :=
      (hyperfilter ℕ).compl_mem_iff_notMem.mpr hnot
    let S : Set ℕ := insert n (nat ⁻¹' A)ᶜ
    have hSf : S ∈ (hyperfilter ℕ : Filter ℕ) := mem_of_superset hcompl (subset_insert _ _)
    have hOo : IsOpen (nat '' S : Set (UltrafilterDoubleSpace U)) := isOpen_image_nat hSf
    obtain ⟨a, haA, han⟩ : ∃ a ∈ A, a ≠ nat n := by
      by_contra hall
      push Not at hall
      exact hAns fun x hx y hy ↦ (hall x hx).trans (hall y hy).symm
    have hcov : A ⊆ (nat '' S : Set (UltrafilterDoubleSpace U)) ∪ {nat n}ᶜ := by
      intro z _
      by_cases hzn : z = nat n
      · exact Or.inl ⟨n, mem_insert _ _, hzn.symm⟩
      · exact Or.inr hzn
    obtain ⟨w, hwA, ⟨m, hmS, rfl⟩, hmn⟩ := hApc (nat '' S) ({nat n}ᶜ) hOo
      isClosed_singleton.isOpen_compl hcov
      ⟨nat n, hAn, ⟨n, mem_insert _ _, rfl⟩⟩ ⟨a, haA, han⟩
    rcases hmS with rfl | hmnot
    · exact hmn rfl
    · exact hmnot hwA
  exact
    { isPreconnected_univ := PreconnectedSpace.isPreconnected_univ
      partition_subsingleton := by
        intro A B hA hB hdisj _
        by_cases hAs : A.Subsingleton
        · exact Or.inl hAs
        by_cases hBs : B.Subsingleton
        · exact Or.inr hBs
        exfalso
        obtain ⟨m, hmA, hmB⟩ :=
          (hyperfilter ℕ).nonempty_of_mem (inter_mem (hmem_of_pc hA hAs) (hmem_of_pc hB hBs))
        exact disjoint_left.mp hdisj hmA hmB }

/-- `UltrafilterDoubleSpace U` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint (UltrafilterDoubleSpace U) := by
  intro hdisp
  obtain ⟨p, hp⟩ := hdisp.exists_point
  let S : Set (UltrafilterDoubleSpace U) := range nat \ {p}
  have hSsub : S ⊆ {p}ᶜ := fun _ h ↦ h.2
  have hpre : nat ⁻¹' S ∈ (hyperfilter ℕ : Filter ℕ) := by
    cases p with
    | nat n₀ =>
      have heq : nat ⁻¹' S = {n₀}ᶜ := by ext n; simp [S]
      rw [heq]
      exact hyperfilter_le_cofinite (finite_singleton n₀).compl_mem_cofinite
    | base _ | dup _ =>
      have heq : nat ⁻¹' S = Set.univ := by ext n; simp [S]
      rw [heq]
      exact univ_mem
  have hSpc : IsPreconnected S := by
    intro O₁ O₂ hO₁ hO₂ _ ⟨_, ⟨⟨n₁, rfl⟩, _⟩, hn₁⟩ ⟨_, ⟨⟨n₂, rfl⟩, _⟩, hn₂⟩
    have hf1 := nat_preimage_mem_of_isOpen hO₁ hn₁
    have hf2 := nat_preimage_mem_of_isOpen hO₂ hn₂
    obtain ⟨m, hmS, hm1, hm2⟩ :=
      (hyperfilter ℕ).nonempty_of_mem (inter_mem hpre (inter_mem hf1 hf2))
    exact ⟨nat m, hmS, hm1, hm2⟩
  have hSsub_sing := hp S hSsub hSpc
  obtain ⟨m₁, hm₁⟩ := (hyperfilter ℕ).nonempty_of_mem hpre
  have hpre2 : (nat ⁻¹' S) ∩ {m₁}ᶜ ∈ (hyperfilter ℕ : Filter ℕ) :=
    inter_mem hpre (hyperfilter_le_cofinite (finite_singleton m₁).compl_mem_cofinite)
  obtain ⟨m₂, hm₂, hm2ne⟩ := (hyperfilter ℕ).nonempty_of_mem hpre2
  have heq : (nat m₂ : UltrafilterDoubleSpace U) = nat m₁ := hSsub_sing hm₂ hm₁
  exact hm2ne (by cases heq; rfl)

/-- Countable metacompactness passes to continuous retracts. -/
private theorem countablyMetacompactSpace_of_retract {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CountablyMetacompactSpace X]
    {r : X → Y} {i : Y → X} (hr : Continuous r) (hi : Continuous i) (hri : ∀ y, r (i y) = y) :
    CountablyMetacompactSpace Y := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  let U' : Set (Set X) := (fun s ↦ r ⁻¹' s) '' U
  have hU'c : U'.Countable := hUc.image _
  have hU'o : ∀ t ∈ U', IsOpen t := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hUo s hs).preimage hr
  have hU'cov : ⋃₀ U' = Set.univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨s, hs, hx⟩ := mem_sUnion.mp (hU ▸ mem_univ (r x))
    exact mem_sUnion.mpr ⟨r ⁻¹' s, mem_image_of_mem _ hs, hx⟩
  obtain ⟨V, hVo, hVcov, hVfin, hVref⟩ :=
    CountablyMetacompactSpace.pointFinite_refinement U' hU'c hU'o hU'cov
  let W : Set (Set Y) := (fun v ↦ i ⁻¹' v) '' V
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hVo v hv).preimage hi
  · apply eq_univ_of_forall
    intro y
    obtain ⟨v, hvV, hyv⟩ := mem_sUnion.mp (hVcov ▸ mem_univ (i y))
    exact mem_sUnion.mpr ⟨i ⁻¹' v, mem_image_of_mem _ hvV, hyv⟩
  · intro y
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    have hsub : Subtype.val '' {w : W | y ∈ (w : Set Y)} ⊆
        (fun v : V ↦ i ⁻¹' (v : Set X)) '' {v : V | i y ∈ (v : Set X)} := by
      rintro _ ⟨⟨w, ⟨v, hvV, rfl⟩⟩, hyw, rfl⟩
      exact ⟨⟨v, hvV⟩, hyw, rfl⟩
    exact ((hVfin (i y)).image _).subset hsub
  · rintro _ ⟨v, hvV, rfl⟩
    obtain ⟨_, ⟨u, huU, rfl⟩, hvu⟩ := hVref v hvV
    refine ⟨u, huU, fun y hy ↦ ?_⟩
    have := hvu hy
    rwa [mem_preimage, hri y] at this

/-- `UltrafilterDoubleSpace U` is not countably metacompact whenever `U` is not countably
metacompact (since `U` is a continuous retract of the closed subspace `(range nat)ᶜ`). -/
theorem not_countablyMetacompactSpace_of_not (h : ¬CountablyMetacompactSpace U) :
    ¬CountablyMetacompactSpace (UltrafilterDoubleSpace U) := by
  intro _
  have hcl : IsClosed ((range (nat : ℕ → UltrafilterDoubleSpace U))ᶜ) :=
    isOpen_range_nat.isClosed_compl
  let _ : CountablyMetacompactSpace (ComplNat U) :=
    hcl.isClosedEmbedding_subtypeVal.countablyMetacompactSpace
  let sec : U → ComplNat U := fun u ↦ ⟨base u, by simp⟩
  have hsec : Continuous sec := isOpenEmbedding_base.continuous.subtype_mk _
  exact h (countablyMetacompactSpace_of_retract continuous_projCompl hsec (fun _ ↦ rfl))

end Core

end UltrafilterDoubleSpace

/-! ### Row 3: `UltrafilterDoubledRationals` (ZFC) -/

private theorem rat_not_isOpen_singleton (q : ℚ) : ¬IsOpen ({q} : Set ℚ) :=
  fun h ↦ Rationals.not_hasIsolatedPoint ⟨q, h⟩

/-- Row 3 (`T₁ ∧ ¬T₂ ∧ ¬LC ∧ SC ∧ BIC ∧ ¬DP ∧ TPD ∧ CM` in ZFC): ultrafilter-attached doubled
rationals. -/
abbrev UltrafilterDoubledRationals : Type := UltrafilterDoubleSpace ℚ

namespace UltrafilterDoubledRationals

/-- `UltrafilterDoubledRationals` is nonempty. -/
theorem nonempty : Nonempty UltrafilterDoubledRationals := inferInstance

/-- `UltrafilterDoubledRationals` is nontrivial. -/
theorem nontrivial : Nontrivial UltrafilterDoubledRationals := inferInstance

/-- `UltrafilterDoubledRationals` is T₁. -/
theorem t1Space : T1Space UltrafilterDoubledRationals :=
  UltrafilterDoubleSpace.t1Space

/-- `UltrafilterDoubledRationals` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space UltrafilterDoubledRationals :=
  UltrafilterDoubleSpace.not_t2Space

/-- `UltrafilterDoubledRationals` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace UltrafilterDoubledRationals :=
  UltrafilterDoubleSpace.not_locallyConnectedSpace rat_not_isOpen_singleton

/-- `UltrafilterDoubledRationals` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterDoubledRationals :=
  UltrafilterDoubleSpace.biconnectedSpace rat_not_isOpen_singleton

/-- `UltrafilterDoubledRationals` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint UltrafilterDoubledRationals :=
  UltrafilterDoubleSpace.not_hasDispersionPoint

/-- `UltrafilterDoubledRationals` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace UltrafilterDoubledRationals :=
  UltrafilterDoubleSpace.stronglyConnectedSpace rat_not_isOpen_singleton

/-- `UltrafilterDoubledRationals` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace UltrafilterDoubledRationals := by
  let _ : T1Space UltrafilterDoubledRationals := t1Space
  exact S2MillerRefinements.countablyMetacompactSpace_of_countable_t1

end UltrafilterDoubledRationals

/-! ### Row 4: `UltrafilterDoubledRudinRationals` (ZFC) -/

private theorem rudin_prod_rat_not_isOpen_singleton (p : RudinDowker.Space × ℚ) :
    ¬IsOpen ({p} : Set (RudinDowker.Space × ℚ)) := by
  intro h
  have hq : IsOpen ({p.2} : Set ℚ) := by
    have heq : (fun q : ℚ ↦ (p.1, q)) ⁻¹' ({p} : Set (RudinDowker.Space × ℚ)) = {p.2} := by
      ext q
      simp [Prod.ext_iff]
    rw [← heq]
    exact h.preimage (continuous_const.prodMk continuous_id)
  exact rat_not_isOpen_singleton p.2 hq

/-- Row 4 (`T₁ ∧ ¬T₂ ∧ ¬LC ∧ SC ∧ BIC ∧ ¬DP ∧ TPD ∧ ¬CM` in ZFC): ultrafilter-attached doubled
product of Rudin's Dowker space and the rationals. -/
abbrev UltrafilterDoubledRudinRationals : Type :=
  UltrafilterDoubleSpace (RudinDowker.Space × ℚ)

namespace UltrafilterDoubledRudinRationals

/-- `UltrafilterDoubledRudinRationals` is nonempty. -/
theorem nonempty : Nonempty UltrafilterDoubledRudinRationals := inferInstance

/-- `UltrafilterDoubledRudinRationals` is nontrivial. -/
theorem nontrivial : Nontrivial UltrafilterDoubledRudinRationals := inferInstance

/-- `UltrafilterDoubledRudinRationals` is T₁. -/
theorem t1Space : T1Space UltrafilterDoubledRudinRationals :=
  UltrafilterDoubleSpace.t1Space

/-- `UltrafilterDoubledRudinRationals` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space UltrafilterDoubledRudinRationals :=
  UltrafilterDoubleSpace.not_t2Space

/-- `UltrafilterDoubledRudinRationals` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace UltrafilterDoubledRudinRationals := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact UltrafilterDoubleSpace.not_locallyConnectedSpace rudin_prod_rat_not_isOpen_singleton

/-- `UltrafilterDoubledRudinRationals` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterDoubledRudinRationals := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact UltrafilterDoubleSpace.biconnectedSpace rudin_prod_rat_not_isOpen_singleton

/-- `UltrafilterDoubledRudinRationals` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint UltrafilterDoubledRudinRationals :=
  UltrafilterDoubleSpace.not_hasDispersionPoint

/-- `UltrafilterDoubledRudinRationals` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace UltrafilterDoubledRudinRationals :=
  UltrafilterDoubleSpace.stronglyConnectedSpace rudin_prod_rat_not_isOpen_singleton

/-- `UltrafilterDoubledRudinRationals` is not countably metacompact. -/
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace UltrafilterDoubledRudinRationals := by
  refine UltrafilterDoubleSpace.not_countablyMetacompactSpace_of_not fun h ↦ ?_
  have hcl : IsClosedEmbedding (fun x : RudinDowker.Space ↦ (x, (0 : ℚ))) := by
    refine ⟨isEmbedding_prodMkLeft (0 : ℚ), ?_⟩
    have hrange : range (fun x : RudinDowker.Space ↦ (x, (0 : ℚ))) = Prod.snd ⁻¹' {(0 : ℚ)} := by
      ext ⟨x, q⟩
      simp [eq_comm]
    rw [hrange]
    exact isClosed_singleton.preimage continuous_snd
  let _ : CountablyMetacompactSpace RudinDowker.Space := hcl.countablyMetacompactSpace
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

end UltrafilterDoubledRudinRationals

end TopologyByExample.T1NonLocallyConnectedBiconnected
