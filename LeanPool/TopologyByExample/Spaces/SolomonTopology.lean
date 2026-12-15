/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Algebra.Indicator
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The three-layer topology used in Solomon's example

An almost-disjoint family of supports converging to real levels gives a discrete
extension. An apex is adjoined using final intervals of levels.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace Filter

namespace TopologyByExample

/-- The isolated carrier of Solomon's construction. -/
abbrev SolomonInterval := Ioo (0 : ℝ) 1

/-- The support data for a three-layer space with a final-level apex. -/
structure SolomonSystem where
  /-- Labels of the middle-layer points. -/
  Middle : Type
  /-- The level of each middle point. -/
  level : Middle → SolomonInterval
  /-- Its isolated support. -/
  support : Middle → Set SolomonInterval
  /-- Different supports have finite intersection. -/
  finite_inter : ∀ a b, a ≠ b → (support a ∩ support b).Finite
  /-- Each support converges cofinitely to its level in the usual real topology. -/
  converges : ∀ a U, IsOpen U → (level a : ℝ) ∈ U →
    (support a \ (fun x : SolomonInterval ↦ (x : ℝ)) ⁻¹' U).Finite
  /-- Every support stays a positive distance below the apex level. -/
  bounded : ∀ a, ∃ t : ℝ, t < 1 ∧ ∀ x ∈ support a, (x : ℝ) ≤ t

namespace SolomonSystem

/-- The three strata: isolated interval points, support points and an apex. -/
inductive Space (d : SolomonSystem)
  /-- An isolated point. -/
  | isolated (x : SolomonInterval)
  /-- A middle point. -/
  | middle (a : d.Middle)
  /-- The final point. -/
  | apex

namespace Space

variable {d : SolomonSystem}

/-- The apex always supplies a point. -/
instance : Nonempty (Space d) := ⟨apex⟩

/-- The isolated midpoint and the apex are distinct. -/
instance : Nontrivial (Space d) :=
  ⟨⟨isolated ⟨1 / 2, by norm_num⟩, apex, by simp⟩⟩

/-- The real coordinate on all three strata. -/
def height : Space d → ℝ
  | isolated x => x
  | middle a => d.level a
  | apex => 1

/-- Every point has level at most one. -/
theorem height_le_one (x : Space d) : height x ≤ 1 := by
  cases x with
  | isolated x => exact x.property.2.le
  | middle a => exact (d.level a).property.2.le
  | apex => exact le_rfl

/-- Every point other than the apex has level strictly below one. -/
theorem height_lt_one {x : Space d} (hx : x ≠ apex) : height x < 1 := by
  cases x with
  | isolated x => exact x.property.2
  | middle a => exact (d.level a).property.2
  | apex => exact (hx rfl).elim

/-- Openness consists of cofinite support tails and a final interval at the apex. -/
instance : TopologicalSpace (Space d) where
  IsOpen U := (∀ a, middle a ∈ U → (d.support a \ isolated ⁻¹' U).Finite) ∧
    (apex ∈ U → ∃ t : ℝ, t < 1 ∧ ∀ x, t < height x → x ∈ U)
  isOpen_univ := ⟨by simp, fun _ ↦ ⟨0, zero_lt_one, by simp⟩⟩
  isOpen_inter U V hU hV := by
    constructor
    · intro a ha
      simpa only [preimage_inter, sdiff_inter] using (hU.1 a ha.1).union (hV.1 a ha.2)
    · intro ha
      obtain ⟨t, ht, hUt⟩ := hU.2 ha.1
      obtain ⟨s, hs, hVs⟩ := hV.2 ha.2
      exact ⟨max t s, max_lt ht hs, fun x hx ↦
        ⟨hUt x (lt_of_le_of_lt (le_max_left _ _) hx),
         hVs x (lt_of_le_of_lt (le_max_right _ _) hx)⟩⟩
  isOpen_sUnion S hS := by
    constructor
    · intro a ha
      obtain ⟨U, hUS, haU⟩ := ha
      apply (hS U hUS).1 a haU |>.subset
      intro x hx
      exact ⟨hx.1, fun h ↦ hx.2 ⟨U, hUS, h⟩⟩
    · rintro ⟨U, hUS, haU⟩
      obtain ⟨t, ht, hUt⟩ := (hS U hUS).2 haU
      exact ⟨t, ht, fun x hx ↦ ⟨U, hUS, hUt x hx⟩⟩

/-- Isolated points have open singletons. -/
theorem isOpen_singleton_isolated (x : SolomonInterval) :
    IsOpen ({isolated x} : Set (Space d)) := by
  constructor <;> simp

/-- A support neighbourhood with finitely many isolated points removed. -/
def basic (a : d.Middle) (F : Finset SolomonInterval) : Set (Space d) :=
  {middle a} ∪ isolated '' (d.support a \ (F : Set SolomonInterval))

/-- The middle point lies in its basic neighbourhood. -/
theorem mem_basic (a : d.Middle) (F : Finset SolomonInterval) : middle a ∈ basic a F :=
  Or.inl rfl

/-- Middle-point membership in a basic set. -/
@[simp] theorem middle_mem_basic {a b : d.Middle} {F : Finset SolomonInterval} :
    middle b ∈ basic a F ↔ b = a := by simp [basic]

/-- Isolated-point membership in a basic set. -/
@[simp] theorem isolated_mem_basic {a : d.Middle} {F : Finset SolomonInterval}
    {x : SolomonInterval} : isolated x ∈ basic a F ↔ x ∈ d.support a ∧ x ∉ F := by
  simp [basic]

/-- No basic middle neighbourhood contains the apex. -/
@[simp] theorem apex_notMem_basic {a : d.Middle} {F : Finset SolomonInterval} :
    apex ∉ basic a F := by simp [basic]

/-- Every basic middle neighbourhood is open. -/
theorem isOpen_basic (a : d.Middle) (F : Finset SolomonInterval) : IsOpen (basic a F) := by
  constructor
  · intro b hb
    have hba := middle_mem_basic.mp hb
    subst b
    apply F.finite_toSet.subset
    intro x hx
    by_contra hxF
    exact hx.2 (isolated_mem_basic.mpr ⟨hx.1, hxF⟩)
  · exact fun h ↦ (apex_notMem_basic h).elim

/-- Every open neighbourhood of a middle point contains a basic one. -/
theorem exists_basic_subset {a : d.Middle} {U : Set (Space d)}
    (hU : IsOpen U) (ha : middle a ∈ U) : ∃ F, basic a F ⊆ U := by
  classical
  let F := (hU.1 a ha).toFinset
  refine ⟨F, ?_⟩
  rintro x (hx | ⟨y, hy, rfl⟩)
  · simpa only [mem_singleton_iff.mp hx] using ha
  · by_contra hyU
    exact hy.2 (by simpa [F] using (show y ∈ d.support a \ isolated ⁻¹' U from ⟨hy.1, hyU⟩))

/-- Every singleton is closed. -/
instance t1Space : T1Space (Space d) := by
  constructor
  intro x
  apply isOpen_compl_iff.mp
  constructor
  · intro a ha
    cases x with
    | isolated y =>
      apply (finite_singleton y).subset
      intro z hz
      simpa using not_not.mp hz.2
    | middle b =>
      convert (finite_empty : (∅ : Set SolomonInterval).Finite) using 1
      ext z
      simp
    | apex =>
      convert (finite_empty : (∅ : Set SolomonInterval).Finite) using 1
      ext z
      simp
  · intro hx
    have hx' : x ≠ apex := by simpa [eq_comm] using hx
    refine ⟨height x, height_lt_one hx', ?_⟩
    intro y hy
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (fun h : y = x ↦ by simp [h] at hy : y ≠ x)

/-- Basic middle neighbourhoods are clopen. -/
theorem isClopen_basic (a : d.Middle) (F : Finset SolomonInterval) : IsClopen (basic a F) := by
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_basic a F⟩
  constructor
  · intro b hb
    have hba : b ≠ a := by simpa using hb
    apply (d.finite_inter b a hba).subset
    intro x hx
    have hx' : isolated x ∈ basic a F := not_not.mp hx.2
    exact ⟨hx.1, (isolated_mem_basic.mp hx').1⟩
  · intro _
    obtain ⟨t, ht, hts⟩ := d.bounded a
    refine ⟨max t (d.level a : ℝ), max_lt ht (d.level a).property.2, ?_⟩
    intro x hx hxb
    cases x with
    | isolated x =>
      exact (not_lt_of_ge (le_trans (hts x (isolated_mem_basic.mp hxb).1)
        (le_max_left _ _))) hx
    | middle b =>
      have hba := middle_mem_basic.mp hxb
      subst b
      exact (not_lt_of_ge (le_max_right _ _)) hx
    | apex => exact apex_notMem_basic hxb

/-- Every non-apex point has a clopen neighbourhood inside any given open neighbourhood. -/
theorem exists_clopen_subset {x : Space d} (hx : x ≠ apex)
    {U : Set (Space d)} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  cases x with
  | isolated x =>
    exact ⟨{isolated x}, ⟨isClosed_singleton, isOpen_singleton_isolated x⟩,
      rfl, singleton_subset_iff.mpr hxU⟩
  | middle a =>
    obtain ⟨F, hF⟩ := exists_basic_subset hU hxU
    exact ⟨basic a F, isClopen_basic a F, mem_basic a F, hF⟩
  | apex => exact (hx rfl).elim

/-- Distinct points can be separated by a clopen set. -/
instance totallySeparatedSpace : TotallySeparatedSpace (Space d) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  by_cases hx : x = apex
  · obtain ⟨V, hV, hyV, hVx⟩ := exists_clopen_subset
      (U := ({x} : Set (Space d))ᶜ)
      (show y ≠ apex by simpa [hx] using hxy.symm)
      isClosed_singleton.isOpen_compl (by simpa [eq_comm] using hxy)
    exact ⟨Vᶜ, hV.compl, fun h ↦ hVx h rfl, by simpa using hyV⟩
  · obtain ⟨V, hV, hxV, hVy⟩ := exists_clopen_subset hx
      isClosed_singleton.isOpen_compl (by simpa using hxy)
    exact ⟨V, hV, hxV, fun h ↦ hVy h rfl⟩

/-- Three strata suffice to isolate a point in every nonempty subset. -/
instance scatteredSpace : ScatteredSpace (Space d) := by
  refine ⟨fun s hs ↦ eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
  have hi (x : SolomonInterval) (hx : isolated x ∈ s) : False := by
    obtain ⟨y, ⟨hy, _⟩, hne⟩ := accPt_iff_nhds.mp (hs _ hx) _
      ((isOpen_singleton_isolated x).mem_nhds rfl)
    exact hne hy
  have hm (a : d.Middle) (ha : middle a ∈ s) : False := by
    obtain ⟨y, ⟨hy, hys⟩, hne⟩ := accPt_iff_nhds.mp (hs _ ha) _
      ((isOpen_basic a ∅).mem_nhds (mem_basic a ∅))
    cases y with
    | isolated x => exact hi x hys
    | middle b => exact hne (congrArg middle (middle_mem_basic.mp hy))
    | apex => exact apex_notMem_basic hy
  cases z with
  | isolated x => exact hi x hz
  | middle a => exact hm a hz
  | apex =>
    obtain ⟨y, ⟨_, hys⟩, hne⟩ := accPt_iff_nhds.mp (hs _ hz) _ (univ_mem : univ ∈ 𝓝 apex)
    cases y with
    | isolated x => exact hi x hys
    | middle a => exact hm a hys
    | apex => exact hne rfl

/-- The coordinate extends continuously across both the middle layer and the apex. -/
theorem continuous_height : Continuous (height : Space d → ℝ) := by
  rw [continuous_def]
  intro U hU
  constructor
  · intro a ha
    exact d.converges a U hU ha
  · intro ha
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 1 ha
    refine ⟨1 - ε, by linarith, ?_⟩
    intro x hx
    apply hεU
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (height_le_one x))]
    linarith

/-- The continuous level and the off-apex clopen bases give complete regularity. -/
instance completelyRegularSpace : CompletelyRegularSpace (Space d) := by
  classical
  rw [completelyRegularSpace_iff_isOpen]
  intro x U hU hxU
  by_cases hx : x = apex
  · subst x
    obtain ⟨t, ht, htU⟩ := hU.2 hxU
    let g : Space d → unitInterval := fun y ↦ projIcc 0 1 zero_le_one ((1 - height y) / (1 - t))
    have hden : 0 < 1 - t := sub_pos.mpr ht
    refine ⟨g, continuous_projIcc.comp ((continuous_const.sub continuous_height).div_const _),
      ?_, ?_⟩
    · simp [g, height, projIcc_left]
    · intro y hy
      have hyt : height y ≤ t := le_of_not_gt (fun h ↦ hy (htU y h))
      have hfrac : 1 ≤ (1 - height y) / (1 - t) :=
        (le_div_iff₀ hden).mpr (by linarith)
      exact projIcc_of_right_le _ hfrac
  · obtain ⟨V, hV, hxV, hVU⟩ := exists_clopen_subset hx hU hxU
    refine ⟨Vᶜ.indicator (fun _ ↦ (1 : unitInterval)),
      IsClopen.continuous_indicator hV.compl continuous_const, ?_, ?_⟩
    · simp [hxV]
    · intro y hy
      exact indicator_of_mem (show y ∈ Vᶜ from fun h ↦ hy (hVU h)) _

/-- A bounded collection of middle points is closed. -/
theorem isClosed_middle_image {A : Set d.Middle}
    (hA : ∃ t : ℝ, t < 1 ∧ ∀ a ∈ A, (d.level a : ℝ) ≤ t) :
    IsClosed (middle '' A : Set (Space d)) := by
  apply isOpen_compl_iff.mp
  constructor
  · intro a _
    convert (finite_empty : (∅ : Set SolomonInterval).Finite) using 1
    ext x
    simp
  · intro _
    obtain ⟨t, ht, hAt⟩ := hA
    refine ⟨t, ht, ?_⟩
    rintro x hx ⟨a, ha, rfl⟩
    exact (not_lt_of_ge (hAt a ha)) hx

end Space
end SolomonSystem
end TopologyByExample
