/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
public import LeanPool.TopologyByExample.Theorems.StoneCechConstruction

/-!
# Extending continuous maps from maximal zero-set filters

The extension is the limit of a representing ordinary ultrafilter. Continuity
uses zero-set neighborhoods; it does not identify inverse images of arbitrary
zero-sets with their membership sets.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace unitInterval
namespace TopologyByExample.ZeroSets

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed lower level set of a continuous real function is a zero-set. -/
theorem isZeroSet_le {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    IsZeroSet {x | f x ≤ c} := by
  refine ⟨fun x ↦ max (f x - c) 0, (hf.sub continuous_const).max continuous_const, ?_⟩
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  rw [max_eq_right_iff, sub_nonpos]

/-- A closed upper level set of a continuous real function is a zero-set. -/
theorem isZeroSet_ge {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    IsZeroSet {x | c ≤ f x} := by
  refine ⟨fun x ↦ max (c - f x) 0, (continuous_const.sub hf).max continuous_const, ?_⟩
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  rw [max_eq_right_iff, sub_nonpos]

/-- Pulling back a bundled zero-set along a continuous function. -/
def pullback {f : X → Y} (hf : Continuous f) (Z : ZeroSet Y) : ZeroSet X :=
  ⟨f ⁻¹' (Z : Set Y), Z.property.preimage hf⟩

namespace ZUltrafilter

variable [CompactSpace Y]

/-- The value of an extension at a maximal zero-set filter. -/
def value (f : X → Y) (F : ZUltrafilter X) : Y :=
  (F.representingUltrafilter.map f).lim

/-- The representing ordinary ultrafilter converges to the extension value. -/
theorem tendsto_value (f : X → Y) (F : ZUltrafilter X) :
    Tendsto f (F.representingUltrafilter : Filter X) (𝓝 (value f F)) :=
  (F.representingUltrafilter.map f).le_nhds_lim

/-- The extension value lies in the closure of the image of every member zero-set. -/
theorem value_mem_closure (f : X → Y) (F : ZUltrafilter X) {Z : ZeroSet X}
    (hZ : Z ∈ F.val) : value f F ∈ closure (f '' (Z : Set X)) := by
  apply mem_closure_of_tendsto (tendsto_value f F)
  exact Filter.mem_of_superset ((F.mem_representingUltrafilter Z).mpr hZ)
    (fun x hx ↦ mem_image_of_mem f hx)

/-- Membership of a pulled-back zero-set forces the value into that zero-set. -/
theorem value_mem_of_mem {f : X → Y} (hf : Continuous f) (F : ZUltrafilter X)
    (Z : ZeroSet Y) (hZ : pullback hf Z ∈ F.val) : value f F ∈ (Z : Set Y) :=
  (ZeroSet.isClosed Z).mem_of_tendsto (tendsto_value f F)
    ((F.mem_representingUltrafilter (pullback hf Z)).mpr hZ)

/-- An interior zero-set neighborhood of the value pulls back to a filter member. -/
theorem mem_of_value_mem_interior {f : X → Y} (hf : Continuous f) (F : ZUltrafilter X)
    (Z : ZeroSet Y) (hZ : value f F ∈ interior (Z : Set Y)) : pullback hf Z ∈ F.val := by
  by_contra hn
  obtain ⟨W, hW, hd⟩ := F.exists_disjoint_of_notMem hn
  have hs : f '' (W : Set X) ⊆ (interior (Z : Set Y))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact disjoint_left.mp hd (show f x ∈ (Z : Set Y) from interior_subset h) hx
  exact (closure_minimal hs isOpen_interior.isClosed_compl) (value_mem_closure f F hW) hZ

variable [T2Space Y]

/-- A compact Hausdorff target admits continuous extensions from the zero-set filter space. -/
theorem continuous_value {f : X → Y} (hf : Continuous f) :
    Continuous (value f : ZUltrafilter X → Y) := by
  apply continuous_def.mpr
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  intro F hF
  obtain ⟨g, hg, hgF, hgV⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen (value f F) V hV hF
  let Z : ZeroSet Y := ⟨{y | (1 / 2 : ℝ) ≤ g y},
    isZeroSet_ge (continuous_subtype_val.comp hg) (1 / 2)⟩
  have hFn : F ∉ basic (pullback hf Z) := by
    intro h
    have hm := value_mem_of_mem hf F Z h
    change (1 / 2 : ℝ) ≤ g (value f F) at hm
    rw [hgF] at hm
    norm_num at hm
  refine mem_of_superset ((isClosed_basic (pullback hf Z)).isOpen_compl.mem_nhds hFn) ?_
  intro G hG
  by_contra hGV
  have hgG : (g (value f G) : ℝ) = 1 := congrArg Subtype.val (hgV hGV)
  have hGi : value f G ∈ interior (Z : Set Y) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hopen : IsOpen {y | (1 / 2 : ℝ) < g y} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp hg)
    refine mem_of_superset (hopen.mem_nhds ?_) (fun y h ↦ by
      change (1 / 2 : ℝ) ≤ g y
      exact le_of_lt h)
    change (1 / 2 : ℝ) < g (value f G)
    rw [hgG]
    norm_num
  exact hG (mem_of_value_mem_interior hf G Z hGi)

/-- The extension agrees with the original map at point filters. -/
@[simp] theorem value_pure {f : X → Y} (hf : Continuous f) (x : X) :
    value f (pure x) = f x := by
  by_contra hne
  obtain ⟨g, hg, hg0, hg1⟩ := CompletelyRegularSpace.completely_regular
    (f x) {value f (pure x)} isClosed_singleton
      (by simpa only [mem_singleton_iff, eq_comm] using hne)
  let Z : ZeroSet Y := ⟨{y | (g y : ℝ) = 0},
    ⟨fun y ↦ g y, continuous_subtype_val.comp hg, rfl⟩⟩
  have hZ : pullback hf Z ∈ (pure x).val := (mem_pure x _).mpr (by
    change (g (f x) : ℝ) = 0
    rw [hg0]; rfl)
  have hm := value_mem_of_mem hf (pure x) Z hZ
  change (g (value f (pure x)) : ℝ) = 0 at hm
  have h1 := congrArg Subtype.val (hg1 (mem_singleton _))
  exact one_ne_zero (h1.symm.trans hm)

end ZUltrafilter
end TopologyByExample.ZeroSets
