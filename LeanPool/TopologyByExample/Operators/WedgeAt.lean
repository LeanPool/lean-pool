/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcPathTools
import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.CompletelyMetrizableUnion
import LeanPool.TopologyByExample.Theorems.CountablyMetacompactProducts
import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationVariants
import LeanPool.TopologyByExample.Theorems.UniformConeMetacompact
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Wedge sum at explicit closed basepoints

Given spaces `X` and `Y` with points `x₀ : X` and `y₀ : Y`, `WedgeAt X Y x₀ y₀` glues `x₀`
to `y₀` into a single point `glue`, carrying the final topology with respect to the two
inclusions `inl : X → WedgeAt X Y x₀ y₀` and `inr : Y → WedgeAt X Y x₀ y₀`.

When `{x₀}` and `{y₀}` are closed, both inclusions are closed embeddings, both complements
of `glue` are open subspaces, and the wedge preserves and reflects separation axioms,
connectedness, path/arc connectedness, local connectedness, strong connectedness,
scatteredness, total disconnectedness, and countable metacompactness.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

universe u v

namespace TopologyByExample

/-- The one-point union of `X` and `Y` identifying `x₀ : X` with `y₀ : Y`. -/
inductive WedgeAt (X : Type u) (Y : Type v) (x₀ : X) (y₀ : Y) : Type (max u v)
  | glue : WedgeAt X Y x₀ y₀
  | left (x : {x : X // x ≠ x₀}) : WedgeAt X Y x₀ y₀
  | right (y : {y : Y // y ≠ y₀}) : WedgeAt X Y x₀ y₀

namespace WedgeAt

variable {X : Type u} {Y : Type v} {x₀ : X} {y₀ : Y}

open Classical in
/-- Inclusion of the left summand into the wedge. -/
def inl (x : X) : WedgeAt X Y x₀ y₀ :=
  if h : x = x₀ then glue else left ⟨x, h⟩

open Classical in
/-- Inclusion of the right summand into the wedge. -/
def inr (y : Y) : WedgeAt X Y x₀ y₀ :=
  if h : y = y₀ then glue else right ⟨y, h⟩

@[simp] theorem inl_base : inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀) x₀ = glue := by
  simp [inl]

@[simp] theorem inr_base : inr (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀) y₀ = glue := by
  simp [inr]

theorem inl_of_ne {x : X} (hx : x ≠ x₀) :
    inl (Y := Y) (y₀ := y₀) x = left ⟨x, hx⟩ := by
  simp [inl, hx]

theorem inr_of_ne {y : Y} (hy : y ≠ y₀) :
    inr (X := X) (x₀ := x₀) y = right ⟨y, hy⟩ := by
  simp [inr, hy]

/-- Left inclusion is injective. -/
theorem inl_injective : Function.Injective (inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) := by
  intro a b h
  by_cases ha : a = x₀ <;> by_cases hb : b = x₀
  · exact ha.trans hb.symm
  · rw [ha, inl_base, inl_of_ne hb] at h; cases h
  · rw [inl_of_ne ha, hb, inl_base] at h; cases h
  · rw [inl_of_ne ha, inl_of_ne hb] at h
    exact congrArg Subtype.val (left.inj h)

/-- Right inclusion is injective. -/
theorem inr_injective : Function.Injective (inr (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) := by
  intro a b h
  by_cases ha : a = y₀ <;> by_cases hb : b = y₀
  · exact ha.trans hb.symm
  · rw [ha, inr_base, inr_of_ne hb] at h; cases h
  · rw [inr_of_ne ha, hb, inr_base] at h; cases h
  · rw [inr_of_ne ha, inr_of_ne hb] at h
    exact congrArg Subtype.val (right.inj h)

/-- The left and right inclusions meet only at the glued basepoint. -/
theorem inl_eq_inr_iff {x : X} {y : Y} :
    inl (x₀ := x₀) (y₀ := y₀) x = inr y ↔ x = x₀ ∧ y = y₀ := by
  by_cases hx : x = x₀ <;> by_cases hy : y = y₀ <;> simp [inl, inr, hx, hy]

/-- Retraction onto `X` collapsing `Y` to `x₀`. -/
def retractLeft : WedgeAt X Y x₀ y₀ → X
  | glue => x₀
  | left x => x.val
  | right _ => x₀

/-- Retraction onto `Y` collapsing `X` to `y₀`. -/
def retractRight : WedgeAt X Y x₀ y₀ → Y
  | glue => y₀
  | left _ => y₀
  | right y => y.val

@[simp] theorem retractLeft_inl (x : X) :
    retractLeft (x₀ := x₀) (y₀ := y₀) (inl x) = x := by
  by_cases hx : x = x₀ <;> simp [retractLeft, inl, hx]

@[simp] theorem retractLeft_inr (y : Y) :
    retractLeft (x₀ := x₀) (y₀ := y₀) (inr y) = x₀ := by
  by_cases hy : y = y₀ <;> simp [retractLeft, inr, hy]

@[simp] theorem retractRight_inr (y : Y) :
    retractRight (x₀ := x₀) (y₀ := y₀) (inr y) = y := by
  by_cases hy : y = y₀ <;> simp [retractRight, inr, hy]

@[simp] theorem retractRight_inl (x : X) :
    retractRight (x₀ := x₀) (y₀ := y₀) (inl x) = y₀ := by
  by_cases hx : x = x₀ <;> simp [retractRight, inl, hx]

/-- Swap the two summands of a wedge. -/
def swap : WedgeAt X Y x₀ y₀ → WedgeAt Y X y₀ x₀
  | glue => glue
  | left x => right x
  | right y => left y

@[simp] theorem swap_swap (z : WedgeAt X Y x₀ y₀) : swap (swap z) = z := by
  cases z <;> rfl

@[simp] theorem swap_inl (x : X) : swap (inl (x₀ := x₀) (y₀ := y₀) x) = inr x := by
  by_cases hx : x = x₀ <;> simp [swap, inl, inr, hx]

@[simp] theorem swap_inr (y : Y) : swap (inr (x₀ := x₀) (y₀ := y₀) y) = inl y := by
  by_cases hy : y = y₀ <;> simp [swap, inl, inr, hy]

/-- Paste two functions that agree at the basepoints. -/
def paste {Z : Type*} (f : X → Z) (g : Y → Z) : WedgeAt X Y x₀ y₀ → Z
  | glue => f x₀
  | left x => f x.val
  | right y => g y.val

@[simp] theorem paste_inl {Z : Type*} (f : X → Z) (g : Y → Z) (x : X) :
    paste (x₀ := x₀) (y₀ := y₀) f g (inl x) = f x := by
  by_cases hx : x = x₀ <;> simp [paste, inl, hx]

@[simp] theorem paste_inr {Z : Type*} (f : X → Z) (g : Y → Z) (hfg : f x₀ = g y₀) (y : Y) :
    paste (x₀ := x₀) (y₀ := y₀) f g (inr y) = g y := by
  by_cases hy : y = y₀ <;> simp [paste, inr, hy, hfg]

instance : Nonempty (WedgeAt X Y x₀ y₀) := ⟨glue⟩

/-- The wedge is nontrivial whenever either summand is nontrivial. -/
theorem nontrivial_of_left [Nontrivial X] : Nontrivial (WedgeAt X Y x₀ y₀) :=
  inl_injective.nontrivial

/-- The wedge is nontrivial whenever the right summand is nontrivial. -/
theorem nontrivial_of_right [Nontrivial Y] : Nontrivial (WedgeAt X Y x₀ y₀) :=
  inr_injective.nontrivial

/-! ### Topology -/

variable [TopologicalSpace X] [TopologicalSpace Y]

instance : TopologicalSpace (WedgeAt X Y x₀ y₀) where
  IsOpen s := IsOpen (inl ⁻¹' s) ∧ IsOpen (inr ⁻¹' s)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter s t hs ht := ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ (hS s hs).1
    · rw [preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ (hS s hs).2

theorem isOpen_iff (s : Set (WedgeAt X Y x₀ y₀)) :
    IsOpen s ↔ IsOpen (inl ⁻¹' s) ∧ IsOpen (inr ⁻¹' s) := Iff.rfl

theorem isClosed_iff (s : Set (WedgeAt X Y x₀ y₀)) :
    IsClosed s ↔ IsClosed (inl ⁻¹' s) ∧ IsClosed (inr ⁻¹' s) := by
  rw [← isOpen_compl_iff, isOpen_iff, preimage_compl, preimage_compl,
    isOpen_compl_iff, isOpen_compl_iff]

theorem continuous_inl : Continuous (inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
  continuous_def.mpr fun _ hs ↦ hs.1

theorem continuous_inr : Continuous (inr (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
  continuous_def.mpr fun _ hs ↦ hs.2

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : WedgeAt X Y x₀ y₀ → Z} :
    Continuous f ↔ Continuous (f ∘ inl) ∧ Continuous (f ∘ inr) := by
  simp only [continuous_def, isOpen_iff, preimage_comp]
  exact ⟨fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩,
    fun ⟨h1, h2⟩ s hs ↦ ⟨h1 s hs, h2 s hs⟩⟩

theorem continuous_paste {Z : Type*} [TopologicalSpace Z] {f : X → Z} {g : Y → Z}
    (hf : Continuous f) (hg : Continuous g) (hfg : f x₀ = g y₀) :
    Continuous (paste (x₀ := x₀) (y₀ := y₀) f g) := by
  rw [continuous_iff]
  refine ⟨?_, ?_⟩
  · convert hf using 1; ext x; exact paste_inl f g x
  · convert hg using 1; ext y; exact paste_inr f g hfg y

theorem continuous_retractLeft : Continuous (retractLeft (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
  continuous_iff.mpr ⟨by convert continuous_id using 1; · ext x; exact retractLeft_inl x,
                      by convert continuous_const using 1; · ext y; exact retractLeft_inr y⟩

theorem continuous_retractRight :
    Continuous (retractRight (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
  continuous_iff.mpr ⟨by convert continuous_const using 1; · ext x; exact retractRight_inl x,
                      by convert continuous_id using 1; · ext y; exact retractRight_inr y⟩

/-- Symmetry homeomorphism exchanging the two summands. -/
def swapHomeomorph : WedgeAt X Y x₀ y₀ ≃ₜ WedgeAt Y X y₀ x₀ where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap
  continuous_toFun := continuous_iff.mpr
    ⟨by convert continuous_inr using 1; · ext x; exact swap_inl x,
     by convert continuous_inl using 1; · ext y; exact swap_inr y⟩
  continuous_invFun := continuous_iff.mpr
    ⟨by convert continuous_inr using 1; · ext y; exact swap_inl y,
     by convert continuous_inl using 1; · ext x; exact swap_inr x⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem range_inl_union_range_inr :
    range (inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) ∪ range inr = univ := by
  ext z
  cases z with
  | glue => exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨x₀, inl_base⟩⟩
  | left x => exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨x.val, inl_of_ne x.property⟩⟩
  | right y => exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr ⟨y.val, inr_of_ne y.property⟩⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem range_inl_inter_range_inr :
    range (inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) ∩ range inr = {glue} := by
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have ⟨hx, _⟩ := inl_eq_inr_iff.mp hy.symm
    simp [hx]
  · rintro rfl
    exact ⟨⟨x₀, inl_base⟩, ⟨y₀, inr_base⟩⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
open Classical in
theorem inr_preimage_image_inl (s : Set X) :
    inr ⁻¹' (inl (x₀ := x₀) (y₀ := y₀) '' s) = if x₀ ∈ s then {y₀} else ∅ := by
  ext y
  simp only [mem_preimage, mem_image]
  split_ifs with h
  · constructor
    · rintro ⟨x, _, hxy⟩; exact (inl_eq_inr_iff.mp hxy).2
    · rintro rfl; exact ⟨x₀, h, by simp⟩
  · constructor
    · rintro ⟨x, hxs, hxy⟩; exact h ((inl_eq_inr_iff.mp hxy).1 ▸ hxs)
    · exact False.elim

omit [TopologicalSpace X] [TopologicalSpace Y] in
open Classical in
theorem inl_preimage_image_inr (s : Set Y) :
    inl ⁻¹' (inr (x₀ := x₀) (y₀ := y₀) '' s) = if y₀ ∈ s then {x₀} else ∅ := by
  ext x
  simp only [mem_preimage, mem_image]
  split_ifs with h
  · constructor
    · rintro ⟨y, _, hxy⟩; exact (inl_eq_inr_iff.mp hxy.symm).1
    · rintro rfl; exact ⟨y₀, h, by simp⟩
  · constructor
    · rintro ⟨y, hys, hxy⟩; exact h ((inl_eq_inr_iff.mp hxy.symm).2 ▸ hys)
    · exact False.elim

/-- Open set of `X` avoiding `x₀` maps to an open set in the wedge. -/
theorem isOpen_image_inl_of_notMem {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∉ U) :
    IsOpen (inl (x₀ := x₀) (y₀ := y₀) '' U) := by
  rw [isOpen_iff, inl_injective.preimage_image, inr_preimage_image_inl]
  simp only [hx₀, ↓reduceIte]
  exact ⟨hU, isOpen_empty⟩

/-- Open set of `Y` avoiding `y₀` maps to an open set in the wedge. -/
theorem isOpen_image_inr_of_notMem {V : Set Y} (hV : IsOpen V) (hy₀ : y₀ ∉ V) :
    IsOpen (inr (x₀ := x₀) (y₀ := y₀) '' V) := by
  rw [isOpen_iff, inr_injective.preimage_image, inl_preimage_image_inr]
  simp only [hy₀, ↓reduceIte]
  exact ⟨isOpen_empty, hV⟩

/-- Union of open sets containing the basepoints is open in the wedge. -/
theorem isOpen_union_image {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V) :
    IsOpen (inl (x₀ := x₀) (y₀ := y₀) '' U ∪ inr '' V) := by
  rw [isOpen_iff, preimage_union, preimage_union,
    inl_injective.preimage_image, inr_injective.preimage_image,
    inl_preimage_image_inr, inr_preimage_image_inl]
  simp only [hy₀, hx₀, ↓reduceIte,
    union_eq_left.mpr (singleton_subset_iff.mpr hx₀),
    union_eq_right.mpr (singleton_subset_iff.mpr hy₀)]
  exact ⟨hU, hV⟩

/-- Closed sets of `X` map to closed sets in the wedge whenever `{y₀}` is closed. -/
theorem isClosed_image_inl (hy₀ : IsClosed ({y₀} : Set Y)) {F : Set X} (hF : IsClosed F) :
    IsClosed (inl (x₀ := x₀) (y₀ := y₀) '' F) := by
  rw [isClosed_iff, inl_injective.preimage_image, inr_preimage_image_inl]
  split_ifs
  · exact ⟨hF, hy₀⟩
  · exact ⟨hF, isClosed_empty⟩

/-- Closed sets of `Y` map to closed sets in the wedge whenever `{x₀}` is closed. -/
theorem isClosed_image_inr (hx₀ : IsClosed ({x₀} : Set X)) {F : Set Y} (hF : IsClosed F) :
    IsClosed (inr (x₀ := x₀) (y₀ := y₀) '' F) := by
  rw [isClosed_iff, inr_injective.preimage_image, inl_preimage_image_inr]
  split_ifs
  · exact ⟨hx₀, hF⟩
  · exact ⟨isClosed_empty, hF⟩

/-- When `{y₀}` is closed, `inl : X → WedgeAt X Y x₀ y₀` is a closed embedding. -/
theorem isClosedEmbedding_inl (hy₀ : IsClosed ({y₀} : Set Y)) :
    IsClosedEmbedding (inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
  .of_continuous_injective_isClosedMap continuous_inl inl_injective fun _ ↦ isClosed_image_inl hy₀

/-- When `{x₀}` is closed, `inr : Y → WedgeAt X Y x₀ y₀` is a closed embedding. -/
theorem isClosedEmbedding_inr (hx₀ : IsClosed ({x₀} : Set X)) :
    IsClosedEmbedding (inr (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
  .of_continuous_injective_isClosedMap continuous_inr inr_injective fun _ ↦ isClosed_image_inr hx₀

/-- The glued point is closed when both basepoints are closed. -/
theorem isClosed_singleton_glue (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    IsClosed ({glue} : Set (WedgeAt X Y x₀ y₀)) := by
  simpa only [image_singleton, inl_base] using isClosed_image_inl (x₀ := x₀) hy₀ hx₀

/-- Closure in the wedge of a set contained in the left summand. -/
theorem closure_image_inl (hy₀ : IsClosed ({y₀} : Set Y)) (s : Set X) :
    closure (inl (x₀ := x₀) (y₀ := y₀) '' s) = inl '' closure s :=
  (isClosedEmbedding_inl hy₀).closure_image_eq s

/-- Closure in the wedge of a set contained in the right summand. -/
theorem closure_image_inr (hx₀ : IsClosed ({x₀} : Set X)) (s : Set Y) :
    closure (inr (x₀ := x₀) (y₀ := y₀) '' s) = inr '' closure s :=
  (isClosedEmbedding_inr hx₀).closure_image_eq s

/-! ### Separation axioms (all `iff` when both basepoints are closed) -/

theorem t0Space_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    T0Space (WedgeAt X Y x₀ y₀) ↔ T0Space X ∧ T0Space Y := by
  refine ⟨fun _ ↦ ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.t0Space,
    (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.t0Space⟩, fun ⟨_, _⟩ ↦ ⟨fun a b hab ↦ ?_⟩⟩
  have h1 : retractLeft a = retractLeft b := (hab.map continuous_retractLeft).eq
  have h2 : retractRight a = retractRight b := (hab.map continuous_retractRight).eq
  cases a with
  | glue =>
    cases b with
    | glue => rfl
    | left x => exact False.elim (x.property h1.symm)
    | right y => exact False.elim (y.property h2.symm)
  | left x =>
    cases b with
    | glue => exact False.elim (x.property h1)
    | left x' => exact congrArg left (Subtype.ext h1)
    | right y => exact False.elim (x.property h1)
  | right y =>
    cases b with
    | glue => exact False.elim (y.property h2)
    | left x => exact False.elim (y.property h2)
    | right y' => exact congrArg right (Subtype.ext h2)

theorem t1Space_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    T1Space (WedgeAt X Y x₀ y₀) ↔ T1Space X ∧ T1Space Y := by
  refine ⟨fun _ ↦ ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.t1Space,
    (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.t1Space⟩, fun ⟨_, _⟩ ↦ ⟨fun z ↦ ?_⟩⟩
  cases z with
  | glue => exact isClosed_singleton_glue hx₀ hy₀
  | left x =>
    have : ({left x} : Set (WedgeAt X Y x₀ y₀)) = inl '' {x.val} := by
      simp [image_singleton, inl_of_ne x.property]
    rw [this]; exact isClosed_image_inl hy₀ isClosed_singleton
  | right y =>
    have : ({right y} : Set (WedgeAt X Y x₀ y₀)) = inr '' {y.val} := by
      simp [image_singleton, inr_of_ne y.property]
    rw [this]; exact isClosed_image_inr hx₀ isClosed_singleton

theorem t2Space_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    T2Space (WedgeAt X Y x₀ y₀) ↔ T2Space X ∧ T2Space Y := by
  refine ⟨fun _ ↦ ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.t2Space,
    (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.t2Space⟩, fun ⟨_, _⟩ ↦ ⟨fun a b hab ↦ ?_⟩⟩
  have hleft_open : IsOpen (inl (x₀ := x₀) (y₀ := y₀) '' ({x₀}ᶜ : Set X)) :=
    isOpen_image_inl_of_notMem hx₀.isOpen_compl (by simp)
  have hright_open : IsOpen (inr (x₀ := x₀) (y₀ := y₀) '' ({y₀}ᶜ : Set Y)) :=
    isOpen_image_inr_of_notMem hy₀.isOpen_compl (by simp)
  have hdis_lr :
      Disjoint (inl (x₀ := x₀) (y₀ := y₀) '' ({x₀}ᶜ : Set X)) (inr '' ({y₀}ᶜ : Set Y)) := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hx (inl_eq_inr_iff.mp hxy.symm).1
  cases a with
  | glue =>
    cases b with
    | glue => exact False.elim (hab rfl)
    | left x =>
      obtain ⟨U, V, hU, hV, hx₀U, hxV, hd⟩ := t2_separation x.property.symm
      refine ⟨inl '' U ∪ inr '' univ, inl '' (V \ {x₀}),
        isOpen_union_image hU isOpen_univ hx₀U trivial,
        isOpen_image_inl_of_notMem (hV.sdiff hx₀) (by simp),
        Or.inl ⟨x₀, hx₀U, inl_base⟩, ⟨x.val, ⟨hxV, x.property⟩, inl_of_ne x.property⟩, ?_⟩
      rw [disjoint_union_left]
      refine ⟨?_, ?_⟩
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd hu (inl_injective huv.symm ▸ hv.1)
      · rw [disjoint_left]; rintro _ ⟨y, _, rfl⟩ ⟨v, hv, hvy⟩
        exact hv.2 (inl_eq_inr_iff.mp hvy).1
    | right y =>
      obtain ⟨U, V, hU, hV, hy₀U, hyV, hd⟩ := t2_separation y.property.symm
      refine ⟨inl '' univ ∪ inr '' U, inr '' (V \ {y₀}),
        isOpen_union_image isOpen_univ hU trivial hy₀U,
        isOpen_image_inr_of_notMem (hV.sdiff hy₀) (by simp),
        Or.inr ⟨y₀, hy₀U, inr_base⟩, ⟨y.val, ⟨hyV, y.property⟩, inr_of_ne y.property⟩, ?_⟩
      rw [disjoint_union_left]
      refine ⟨?_, ?_⟩
      · rw [disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨v, hv, hxv⟩
        exact hv.2 (inl_eq_inr_iff.mp hxv.symm).2
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd hu (inr_injective huv.symm ▸ hv.1)
  | left x =>
    cases b with
    | glue =>
      obtain ⟨U, V, hU, hV, hxU, hx₀V, hd⟩ := t2_separation x.property
      refine ⟨inl '' (U \ {x₀}), inl '' V ∪ inr '' univ,
        isOpen_image_inl_of_notMem (hU.sdiff hx₀) (by simp),
        isOpen_union_image hV isOpen_univ hx₀V trivial,
        ⟨x.val, ⟨hxU, x.property⟩, inl_of_ne x.property⟩, Or.inl ⟨x₀, hx₀V, inl_base⟩, ?_⟩
      rw [disjoint_union_right]
      refine ⟨?_, ?_⟩
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd hu.1 (inl_injective huv.symm ▸ hv)
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨y, _, huy⟩
        exact hu.2 (inl_eq_inr_iff.mp huy.symm).1
    | left x' =>
      have hne : x.val ≠ x'.val := fun h ↦ hab (congrArg left (Subtype.ext h))
      obtain ⟨U, V, hU, hV, hxU, hx'V, hd⟩ := t2_separation hne
      refine ⟨inl '' (U \ {x₀}), inl '' (V \ {x₀}),
        isOpen_image_inl_of_notMem (hU.sdiff hx₀) (by simp),
        isOpen_image_inl_of_notMem (hV.sdiff hx₀) (by simp),
        ⟨x.val, ⟨hxU, x.property⟩, inl_of_ne x.property⟩,
        ⟨x'.val, ⟨hx'V, x'.property⟩, inl_of_ne x'.property⟩, ?_⟩
      rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact disjoint_left.mp hd hu.1 (inl_injective huv.symm ▸ hv.1)
    | right y =>
      exact ⟨inl '' ({x₀}ᶜ : Set X), inr '' ({y₀}ᶜ : Set Y), hleft_open, hright_open,
        ⟨x.val, x.property, inl_of_ne x.property⟩, ⟨y.val, y.property, inr_of_ne y.property⟩,
        hdis_lr⟩
  | right y =>
    cases b with
    | glue =>
      obtain ⟨U, V, hU, hV, hyU, hy₀V, hd⟩ := t2_separation y.property
      refine ⟨inr '' (U \ {y₀}), inl '' univ ∪ inr '' V,
        isOpen_image_inr_of_notMem (hU.sdiff hy₀) (by simp),
        isOpen_union_image isOpen_univ hV trivial hy₀V,
        ⟨y.val, ⟨hyU, y.property⟩, inr_of_ne y.property⟩, Or.inr ⟨y₀, hy₀V, inr_base⟩, ?_⟩
      rw [disjoint_union_right]
      refine ⟨?_, ?_⟩
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨x, _, hux⟩
        exact hu.2 (inl_eq_inr_iff.mp hux).2
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd hu.1 (inr_injective huv.symm ▸ hv)
    | left x =>
      exact ⟨inr '' ({y₀}ᶜ : Set Y), inl '' ({x₀}ᶜ : Set X), hright_open, hleft_open,
        ⟨y.val, y.property, inr_of_ne y.property⟩, ⟨x.val, x.property, inl_of_ne x.property⟩,
        hdis_lr.symm⟩
    | right y' =>
      have hne : y.val ≠ y'.val := fun h ↦ hab (congrArg right (Subtype.ext h))
      obtain ⟨U, V, hU, hV, hyU, hy'V, hd⟩ := t2_separation hne
      refine ⟨inr '' (U \ {y₀}), inr '' (V \ {y₀}),
        isOpen_image_inr_of_notMem (hU.sdiff hy₀) (by simp),
        isOpen_image_inr_of_notMem (hV.sdiff hy₀) (by simp),
        ⟨y.val, ⟨hyU, y.property⟩, inr_of_ne y.property⟩,
        ⟨y'.val, ⟨hy'V, y'.property⟩, inr_of_ne y'.property⟩, ?_⟩
      rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact disjoint_left.mp hd hu.1 (inr_injective huv.symm ▸ hv.1)

theorem t25Space_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    T25Space (WedgeAt X Y x₀ y₀) ↔ T25Space X ∧ T25Space Y := by
  refine ⟨fun _ ↦ ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.t25Space,
    (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.t25Space⟩, fun ⟨_, _⟩ ↦ ?_⟩
  refine t25Space_of_exists_nhds_disjoint_closure fun a b hab ↦ ?_
  have sep_left_glue : ∀ x : {x : X // x ≠ x₀},
      ∃ U ∈ 𝓝 (left x : WedgeAt X Y x₀ y₀), ∃ V ∈ 𝓝 (glue : WedgeAt X Y x₀ y₀),
        Disjoint (closure U) (closure V) := by
    intro x
    obtain ⟨U, hU, V, hV, hd⟩ := exists_nhds_disjoint_closure x.property
    obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.mp hU
    obtain ⟨V', hV'V, hV'o, hx₀V'⟩ := mem_nhds_iff.mp hV
    have hx₀_not_clU : x₀ ∉ closure U :=
      fun h ↦ disjoint_left.mp hd h (subset_closure (mem_of_mem_nhds hV))
    have hx₀_notU' : x₀ ∉ U' := fun h ↦ hx₀_not_clU (subset_closure (hU'U h))
    refine ⟨inl '' U', (isOpen_image_inl_of_notMem hU'o hx₀_notU').mem_nhds
      ⟨x.val, hxU', inl_of_ne x.property⟩,
      inl '' V' ∪ inr '' univ, (isOpen_union_image hV'o isOpen_univ hx₀V' trivial).mem_nhds
      (Or.inl ⟨x₀, hx₀V', inl_base⟩), ?_⟩
    rw [closure_image_inl hy₀, closure_union, closure_image_inl hy₀, closure_image_inr hx₀,
      disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact disjoint_left.mp hd (closure_mono hU'U hu)
        (inl_injective huv.symm ▸ closure_mono hV'V hv)
    · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨y, _, huy⟩
      exact hx₀_not_clU ((inl_eq_inr_iff.mp huy.symm).1 ▸ closure_mono hU'U hu)
  have sep_right_glue : ∀ y : {y : Y // y ≠ y₀},
      ∃ U ∈ 𝓝 (right y : WedgeAt X Y x₀ y₀), ∃ V ∈ 𝓝 (glue : WedgeAt X Y x₀ y₀),
        Disjoint (closure U) (closure V) := by
    intro y
    obtain ⟨U, hU, V, hV, hd⟩ := exists_nhds_disjoint_closure y.property
    obtain ⟨U', hU'U, hU'o, hyU'⟩ := mem_nhds_iff.mp hU
    obtain ⟨V', hV'V, hV'o, hy₀V'⟩ := mem_nhds_iff.mp hV
    have hy₀_not_clU : y₀ ∉ closure U :=
      fun h ↦ disjoint_left.mp hd h (subset_closure (mem_of_mem_nhds hV))
    have hy₀_notU' : y₀ ∉ U' := fun h ↦ hy₀_not_clU (subset_closure (hU'U h))
    refine ⟨inr '' U', (isOpen_image_inr_of_notMem hU'o hy₀_notU').mem_nhds
      ⟨y.val, hyU', inr_of_ne y.property⟩,
      inl '' univ ∪ inr '' V', (isOpen_union_image isOpen_univ hV'o trivial hy₀V').mem_nhds
      (Or.inr ⟨y₀, hy₀V', inr_base⟩), ?_⟩
    rw [closure_image_inr hx₀, closure_union, closure_image_inl hy₀, closure_image_inr hx₀,
      disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨x, _, hux⟩
      exact hy₀_not_clU ((inl_eq_inr_iff.mp hux).2 ▸ closure_mono hU'U hu)
    · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact disjoint_left.mp hd (closure_mono hU'U hu)
        (inr_injective huv.symm ▸ closure_mono hV'V hv)
  cases a with
  | glue =>
    cases b with
    | glue => exact False.elim (hab rfl)
    | left x =>
      obtain ⟨U, hU, V, hV, hd⟩ := sep_left_glue x
      exact ⟨V, hV, U, hU, hd.symm⟩
    | right y =>
      obtain ⟨U, hU, V, hV, hd⟩ := sep_right_glue y
      exact ⟨V, hV, U, hU, hd.symm⟩
  | left x =>
    cases b with
    | glue => exact sep_left_glue x
    | left x' =>
      have hne : x.val ≠ x'.val := fun h ↦ hab (congrArg left (Subtype.ext h))
      obtain ⟨U, hU, V, hV, hd⟩ := exists_nhds_disjoint_closure hne
      obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.mp hU
      obtain ⟨V', hV'V, hV'o, hx'V'⟩ := mem_nhds_iff.mp hV
      refine ⟨inl '' (U' \ {x₀}), (isOpen_image_inl_of_notMem (hU'o.sdiff hx₀) (by simp)).mem_nhds
        ⟨x.val, ⟨hxU', x.property⟩, inl_of_ne x.property⟩,
        inl '' (V' \ {x₀}), (isOpen_image_inl_of_notMem (hV'o.sdiff hx₀) (by simp)).mem_nhds
        ⟨x'.val, ⟨hx'V', x'.property⟩, inl_of_ne x'.property⟩, ?_⟩
      rw [closure_image_inl hy₀, closure_image_inl hy₀]
      rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact disjoint_left.mp hd (closure_mono (sdiff_subset.trans hU'U) hu)
        (inl_injective huv.symm ▸ closure_mono (sdiff_subset.trans hV'V) hv)
    | right y =>
      obtain ⟨Ux, hUx, Vx, hVx, hdx⟩ := exists_nhds_disjoint_closure x.property
      obtain ⟨Uy, hUy, Vy, hVy, hdy⟩ := exists_nhds_disjoint_closure y.property
      obtain ⟨Ux', hUx'U, hUx'o, hxUx'⟩ := mem_nhds_iff.mp hUx
      obtain ⟨Uy', hUy'U, hUy'o, hyUy'⟩ := mem_nhds_iff.mp hUy
      have hx₀_not : x₀ ∉ closure Ux :=
        fun h ↦ disjoint_left.mp hdx h (subset_closure (mem_of_mem_nhds hVx))
      refine ⟨inl '' (Ux' \ {x₀}), (isOpen_image_inl_of_notMem (hUx'o.sdiff hx₀) (by simp)).mem_nhds
        ⟨x.val, ⟨hxUx', x.property⟩, inl_of_ne x.property⟩,
        inr '' (Uy' \ {y₀}), (isOpen_image_inr_of_notMem (hUy'o.sdiff hy₀) (by simp)).mem_nhds
        ⟨y.val, ⟨hyUy', y.property⟩, inr_of_ne y.property⟩, ?_⟩
      rw [closure_image_inl hy₀, closure_image_inr hx₀, disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact hx₀_not ((inl_eq_inr_iff.mp huv.symm).1 ▸ closure_mono (sdiff_subset.trans hUx'U) hu)
  | right y =>
    cases b with
    | glue => exact sep_right_glue y
    | left x =>
      obtain ⟨Ux, hUx, Vx, hVx, hdx⟩ := exists_nhds_disjoint_closure x.property
      obtain ⟨Uy, hUy, Vy, hVy, hdy⟩ := exists_nhds_disjoint_closure y.property
      obtain ⟨Ux', hUx'U, hUx'o, hxUx'⟩ := mem_nhds_iff.mp hUx
      obtain ⟨Uy', hUy'U, hUy'o, hyUy'⟩ := mem_nhds_iff.mp hUy
      have hx₀_not : x₀ ∉ closure Ux :=
        fun h ↦ disjoint_left.mp hdx h (subset_closure (mem_of_mem_nhds hVx))
      refine ⟨inr '' (Uy' \ {y₀}), (isOpen_image_inr_of_notMem (hUy'o.sdiff hy₀) (by simp)).mem_nhds
        ⟨y.val, ⟨hyUy', y.property⟩, inr_of_ne y.property⟩,
        inl '' (Ux' \ {x₀}), (isOpen_image_inl_of_notMem (hUx'o.sdiff hx₀) (by simp)).mem_nhds
        ⟨x.val, ⟨hxUx', x.property⟩, inl_of_ne x.property⟩, ?_⟩
      rw [closure_image_inr hx₀, closure_image_inl hy₀, disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, huv⟩
      exact hx₀_not ((inl_eq_inr_iff.mp huv).1 ▸ closure_mono (sdiff_subset.trans hUx'U) hu)
    | right y' =>
      have hne : y.val ≠ y'.val := fun h ↦ hab (congrArg right (Subtype.ext h))
      obtain ⟨U, hU, V, hV, hd⟩ := exists_nhds_disjoint_closure hne
      obtain ⟨U', hU'U, hU'o, hyU'⟩ := mem_nhds_iff.mp hU
      obtain ⟨V', hV'V, hV'o, hy'V'⟩ := mem_nhds_iff.mp hV
      refine ⟨inr '' (U' \ {y₀}), (isOpen_image_inr_of_notMem (hU'o.sdiff hy₀) (by simp)).mem_nhds
        ⟨y.val, ⟨hyU', y.property⟩, inr_of_ne y.property⟩,
        inr '' (V' \ {y₀}), (isOpen_image_inr_of_notMem (hV'o.sdiff hy₀) (by simp)).mem_nhds
        ⟨y'.val, ⟨hy'V', y'.property⟩, inr_of_ne y'.property⟩, ?_⟩
      rw [closure_image_inr hx₀, closure_image_inr hx₀, disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact disjoint_left.mp hd (closure_mono (sdiff_subset.trans hU'U) hu)
        (inr_injective huv.symm ▸ closure_mono (sdiff_subset.trans hV'V) hv)

theorem functionallyHausdorffSpace_iff :
    FunctionallyHausdorffSpace (WedgeAt X Y x₀ y₀) ↔
      FunctionallyHausdorffSpace X ∧ FunctionallyHausdorffSpace Y := by
  refine ⟨fun _ ↦ ⟨FunctionallyHausdorffSpace.of_injective_continuous
        (inl_injective (x₀ := x₀) (y₀ := y₀)) continuous_inl,
      FunctionallyHausdorffSpace.of_injective_continuous
        (inr_injective (x₀ := x₀) (y₀ := y₀)) continuous_inr⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  rw [functionallyHausdorffSpace_iff_real]
  intro a b hab
  by_cases h1 : retractLeft a = retractLeft b
  · have h2 : retractRight a ≠ retractRight b := by
      intro h2
      cases a with
      | glue =>
        cases b with
        | glue => exact hab rfl
        | left x => exact x.property h1.symm
        | right y => exact y.property h2.symm
      | left x =>
        cases b with
        | glue => exact x.property h1
        | left x' => exact hab (congrArg left (Subtype.ext h1))
        | right y => exact x.property h1
      | right y =>
        cases b with
        | glue => exact y.property h2
        | left x => exact y.property h2
        | right y' => exact hab (congrArg right (Subtype.ext h2))
    obtain ⟨f, hf⟩ := functionallyHausdorffSpace_iff_real.mp
      (inferInstance : FunctionallyHausdorffSpace Y) _ _ h2
    exact ⟨⟨f ∘ retractRight, f.continuous.comp continuous_retractRight⟩, hf⟩
  · obtain ⟨f, hf⟩ := functionallyHausdorffSpace_iff_real.mp
      (inferInstance : FunctionallyHausdorffSpace X) _ _ h1
    exact ⟨⟨f ∘ retractLeft, f.continuous.comp continuous_retractLeft⟩, hf⟩

theorem regularSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    RegularSpace (WedgeAt X Y x₀ y₀) ↔ RegularSpace X ∧ RegularSpace Y := by
  refine ⟨fun _ ↦ ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.isInducing.regularSpace,
    (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.isInducing.regularSpace⟩, fun ⟨_, _⟩ ↦ ?_⟩
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro z W hW
  obtain ⟨O, hOW, hOo, hzO⟩ := mem_nhds_iff.mp hW
  cases z with
  | glue =>
    obtain ⟨Kx, hKxn, hKxc, hKxO⟩ := exists_mem_nhds_isClosed_subset
      (hOo.1.mem_nhds (show x₀ ∈ inl (x₀ := x₀) (y₀ := y₀) ⁻¹' O by simpa using hzO))
    obtain ⟨Ky, hKyn, hKyc, hKyO⟩ := exists_mem_nhds_isClosed_subset
      (hOo.2.mem_nhds (show y₀ ∈ inr (x₀ := x₀) (y₀ := y₀) ⁻¹' O by simpa using hzO))
    obtain ⟨Ux, hUxK, hUxo, hx₀Ux⟩ := mem_nhds_iff.mp hKxn
    obtain ⟨Uy, hUyK, hUyo, hy₀Uy⟩ := mem_nhds_iff.mp hKyn
    refine ⟨inl '' Kx ∪ inr '' Ky, ?_,
      (isClosed_image_inl hy₀ hKxc).union (isClosed_image_inr hx₀ hKyc), ?_⟩
    · exact mem_of_superset ((isOpen_union_image hUxo hUyo hx₀Ux hy₀Uy).mem_nhds
        (Or.inl ⟨x₀, hx₀Ux, inl_base⟩)) (union_subset_union (image_mono hUxK) (image_mono hUyK))
    · exact (union_subset (image_subset_iff.mpr hKxO) (image_subset_iff.mpr hKyO)).trans hOW
  | left x =>
    have hO' : IsOpen (inl ⁻¹' O \ {x₀}) := hOo.1.sdiff hx₀
    have hxO' : x.val ∈ inl ⁻¹' O \ {x₀} := ⟨by simpa [inl_of_ne x.property] using hzO, x.property⟩
    obtain ⟨K, hKn, hKc, hKO⟩ := exists_mem_nhds_isClosed_subset (hO'.mem_nhds hxO')
    obtain ⟨U, hUK, hUo, hxU⟩ := mem_nhds_iff.mp hKn
    have hx₀_notU : x₀ ∉ U := fun h ↦ (hKO (hUK h)).2 rfl
    refine ⟨inl '' K, ?_, isClosed_image_inl hy₀ hKc, ?_⟩
    · exact mem_of_superset ((isOpen_image_inl_of_notMem hUo hx₀_notU).mem_nhds
        ⟨x.val, hxU, inl_of_ne x.property⟩) (image_mono hUK)
    · exact (image_subset_iff.mpr (hKO.trans sdiff_subset)).trans hOW
  | right y =>
    have hO' : IsOpen (inr ⁻¹' O \ {y₀}) := hOo.2.sdiff hy₀
    have hyO' : y.val ∈ inr ⁻¹' O \ {y₀} := ⟨by simpa [inr_of_ne y.property] using hzO, y.property⟩
    obtain ⟨K, hKn, hKc, hKO⟩ := exists_mem_nhds_isClosed_subset (hO'.mem_nhds hyO')
    obtain ⟨U, hUK, hUo, hyU⟩ := mem_nhds_iff.mp hKn
    have hy₀_notU : y₀ ∉ U := fun h ↦ (hKO (hUK h)).2 rfl
    refine ⟨inr '' K, ?_, isClosed_image_inr hx₀ hKc, ?_⟩
    · exact mem_of_superset ((isOpen_image_inr_of_notMem hUo hy₀_notU).mem_nhds
        ⟨y.val, hyU, inr_of_ne y.property⟩) (image_mono hUK)
    · exact (image_subset_iff.mpr (hKO.trans sdiff_subset)).trans hOW

theorem completelyRegularSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    CompletelyRegularSpace (WedgeAt X Y x₀ y₀) ↔
      CompletelyRegularSpace X ∧ CompletelyRegularSpace Y := by
  refine ⟨fun _ ↦
      ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.isInducing.completelyRegularSpace,
       (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.isInducing.completelyRegularSpace⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  rw [completelyRegularSpace_iff_isOpen]
  intro z W hW hz
  cases z with
  | glue =>
    obtain ⟨f, hf, hf0, hf1⟩ := CompletelyRegularSpace.completely_regular_isOpen x₀
      (inl ⁻¹' W) hW.1 (by simpa using hz)
    obtain ⟨g, hg, hg0, hg1⟩ := CompletelyRegularSpace.completely_regular_isOpen y₀
      (inr ⁻¹' W) hW.2 (by simpa using hz)
    refine ⟨paste f g, continuous_paste hf hg (hf0.trans hg0.symm), hf0, fun w hw ↦ ?_⟩
    cases w with
    | glue => exact False.elim (hw hz)
    | left x => exact hf1 (by simpa [inl_of_ne x.property] using hw)
    | right y => exact hg1 (by simpa [inr_of_ne y.property] using hw)
  | left x =>
    have hO : IsOpen (inl ⁻¹' W \ {x₀}) := hW.1.sdiff hx₀
    have hxO : x.val ∈ inl ⁻¹' W \ {x₀} := ⟨by simpa [inl_of_ne x.property] using hz, x.property⟩
    obtain ⟨f, hf, hf0, hf1⟩ := CompletelyRegularSpace.completely_regular_isOpen x.val _ hO hxO
    have hfx₀ : f x₀ = 1 := hf1 (by simp)
    refine ⟨paste f (fun _ ↦ 1), continuous_paste hf continuous_const hfx₀, hf0, fun w hw ↦ ?_⟩
    cases w with
    | glue => exact hfx₀
    | left x' => exact hf1 (fun h ↦ hw (by simpa [inl_of_ne x'.property] using h.1))
    | right y => rfl
  | right y =>
    have hO : IsOpen (inr ⁻¹' W \ {y₀}) := hW.2.sdiff hy₀
    have hyO : y.val ∈ inr ⁻¹' W \ {y₀} := ⟨by simpa [inr_of_ne y.property] using hz, y.property⟩
    obtain ⟨g, hg, hg0, hg1⟩ := CompletelyRegularSpace.completely_regular_isOpen y.val _ hO hyO
    have hgy₀ : g y₀ = 1 := hg1 (by simp)
    refine ⟨paste (fun _ ↦ 1) g, continuous_paste continuous_const hg hgy₀.symm, hg0, fun w hw ↦ ?_⟩
    cases w with
    | glue => rfl
    | left x => rfl
    | right y' => exact hg1 (fun h ↦ hw (by simpa [inr_of_ne y'.property] using h.1))

theorem normalSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    NormalSpace (WedgeAt X Y x₀ y₀) ↔ NormalSpace X ∧ NormalSpace Y := by
  refine ⟨fun _ ↦ ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).normalSpace,
    (isClosedEmbedding_inr (y₀ := y₀) hx₀).normalSpace⟩, fun ⟨_, _⟩ ↦ ⟨fun A B hA hB hAB ↦ ?_⟩⟩
  have main : ∀ {A' B' : Set (WedgeAt X Y x₀ y₀)}, IsClosed A' → IsClosed B' →
      Disjoint A' B' → glue ∉ B' → SeparatedNhds A' B' := by
    intro A' B' hA' hB' hdis hglue
    let A₁ : Set X := insert x₀ (inl ⁻¹' A')
    let B₁ : Set X := inl ⁻¹' B'
    let A₂ : Set Y := insert y₀ (inr ⁻¹' A')
    let B₂ : Set Y := inr ⁻¹' B'
    have ⟨hA'1, hA'2⟩ := (isClosed_iff A').mp hA'
    have ⟨hB'1, hB'2⟩ := (isClosed_iff B').mp hB'
    have hA₁ : IsClosed A₁ := hx₀.union hA'1
    have hA₂ : IsClosed A₂ := hy₀.union hA'2
    have hdis₁ : Disjoint A₁ B₁ := by
      rw [disjoint_left]; rintro x (rfl | hxA) hxB
      · exact hglue (by simpa [B₁] using hxB)
      · exact disjoint_left.mp hdis hxA hxB
    have hdis₂ : Disjoint A₂ B₂ := by
      rw [disjoint_left]; rintro y (rfl | hyA) hyB
      · exact hglue (by simpa [B₂] using hyB)
      · exact disjoint_left.mp hdis hyA hyB
    obtain ⟨U₁, V₁, hU₁, hV₁, hAU₁, hBV₁, hd₁⟩ := normal_separation hA₁ hB'1 hdis₁
    obtain ⟨U₂, V₂, hU₂, hV₂, hAU₂, hBV₂, hd₂⟩ := normal_separation hA₂ hB'2 hdis₂
    have hx₀_notV₁ : x₀ ∉ V₁ := fun h ↦ disjoint_left.mp hd₁ (hAU₁ (mem_insert _ _)) h
    have hy₀_notV₂ : y₀ ∉ V₂ := fun h ↦ disjoint_left.mp hd₂ (hAU₂ (mem_insert _ _)) h
    refine ⟨inl '' U₁ ∪ inr '' U₂, inl '' V₁ ∪ inr '' V₂,
      isOpen_union_image hU₁ hU₂ (hAU₁ (mem_insert _ _)) (hAU₂ (mem_insert _ _)),
      (isOpen_image_inl_of_notMem hV₁ hx₀_notV₁).union (isOpen_image_inr_of_notMem hV₂ hy₀_notV₂),
      ?_, ?_, ?_⟩
    · intro z hz
      cases z with
      | glue => exact Or.inl ⟨x₀, hAU₁ (mem_insert _ _), inl_base⟩
      | left x => exact Or.inl ⟨x.val, hAU₁ (Or.inr (by simpa [inl_of_ne x.property] using hz)),
          inl_of_ne x.property⟩
      | right y => exact Or.inr ⟨y.val, hAU₂ (Or.inr (by simpa [inr_of_ne y.property] using hz)),
          inr_of_ne y.property⟩
    · intro z hz
      cases z with
      | glue => exact False.elim (hglue hz)
      | left x => exact Or.inl ⟨x.val, hBV₁ (by simpa [inl_of_ne x.property] using hz),
          inl_of_ne x.property⟩
      | right y => exact Or.inr ⟨y.val, hBV₂ (by simpa [inr_of_ne y.property] using hz),
          inr_of_ne y.property⟩
    · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd₁ hu (inl_injective huv.symm ▸ hv)
      · rw [disjoint_left]; rintro _ ⟨u, _, rfl⟩ ⟨v, hv, huv⟩
        exact hy₀_notV₂ ((inl_eq_inr_iff.mp huv.symm).2 ▸ hv)
      · rw [disjoint_left]; rintro _ ⟨u, _, rfl⟩ ⟨v, hv, huv⟩
        exact hx₀_notV₁ ((inl_eq_inr_iff.mp huv).1 ▸ hv)
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd₂ hu (inr_injective huv.symm ▸ hv)
  by_cases hglueB : glue ∈ B
  · exact (main hB hA hAB.symm (fun hA' ↦ disjoint_left.mp hAB hA' hglueB)).symm
  · exact main hA hB hAB hglueB

theorem completelyNormalSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    CompletelyNormalSpace (WedgeAt X Y x₀ y₀) ↔
      CompletelyNormalSpace X ∧ CompletelyNormalSpace Y := by
  refine ⟨fun _ ↦
      ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.isInducing.completelyNormalSpace,
       (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.isInducing.completelyNormalSpace⟩,
    fun ⟨_, _⟩ ↦ ⟨fun A B hAB hBA ↦ ?_⟩⟩
  have hsepX : ∀ {A' B' : Set (WedgeAt X Y x₀ y₀)},
      Disjoint (closure A') B' → Disjoint A' (closure B') →
      Disjoint (closure (inl (x₀ := x₀) (y₀ := y₀) ⁻¹' A')) (inl ⁻¹' B') ∧
      Disjoint (inl (x₀ := x₀) (y₀ := y₀) ⁻¹' A') (closure (inl ⁻¹' B')) := by
    intro A' B' h1 h2
    refine ⟨?_, ?_⟩
    · rw [disjoint_left]; intro x hx1 hx2
      exact disjoint_left.mp h1 (continuous_inl.closure_preimage_subset _ hx1) hx2
    · rw [disjoint_left]; intro x hx1 hx2
      exact disjoint_left.mp h2 hx1 (continuous_inl.closure_preimage_subset _ hx2)
  have hsepY : ∀ {A' B' : Set (WedgeAt X Y x₀ y₀)},
      Disjoint (closure A') B' → Disjoint A' (closure B') →
      Disjoint (closure (inr (x₀ := x₀) (y₀ := y₀) ⁻¹' A')) (inr ⁻¹' B') ∧
      Disjoint (inr (x₀ := x₀) (y₀ := y₀) ⁻¹' A') (closure (inr ⁻¹' B')) := by
    intro A' B' h1 h2
    refine ⟨?_, ?_⟩
    · rw [disjoint_left]; intro y hy1 hy2
      exact disjoint_left.mp h1 (continuous_inr.closure_preimage_subset _ hy1) hy2
    · rw [disjoint_left]; intro y hy1 hy2
      exact disjoint_left.mp h2 hy1 (continuous_inr.closure_preimage_subset _ hy2)
  have case_not_mem : ∀ {A' B' : Set (WedgeAt X Y x₀ y₀)},
      Disjoint (closure A') B' → Disjoint A' (closure B') → glue ∉ A' → glue ∉ B' →
      SeparatedNhds A' B' := by
    intro A' B' h1 h2 hgA hgB
    have ⟨hX1, hX2⟩ := hsepX h1 h2
    have ⟨hY1, hY2⟩ := hsepY h1 h2
    obtain ⟨U₁, V₁, hU₁, hV₁, hAU₁, hBV₁, hd₁⟩ := separatedNhds_iff_disjoint.mpr
      (CompletelyNormalSpace.completely_normal hX1 hX2)
    obtain ⟨U₂, V₂, hU₂, hV₂, hAU₂, hBV₂, hd₂⟩ := separatedNhds_iff_disjoint.mpr
      (CompletelyNormalSpace.completely_normal hY1 hY2)
    refine ⟨inl '' (U₁ \ {x₀}) ∪ inr '' (U₂ \ {y₀}),
      inl '' (V₁ \ {x₀}) ∪ inr '' (V₂ \ {y₀}),
      (isOpen_image_inl_of_notMem (hU₁.sdiff hx₀) (by simp)).union
        (isOpen_image_inr_of_notMem (hU₂.sdiff hy₀) (by simp)),
      (isOpen_image_inl_of_notMem (hV₁.sdiff hx₀) (by simp)).union
        (isOpen_image_inr_of_notMem (hV₂.sdiff hy₀) (by simp)),
      ?_, ?_, ?_⟩
    · intro z hz
      cases z with
      | glue => exact False.elim (hgA hz)
      | left x =>
        exact Or.inl ⟨x.val, ⟨hAU₁ (by simpa [inl_of_ne x.property] using hz), x.property⟩,
          inl_of_ne x.property⟩
      | right y =>
        exact Or.inr ⟨y.val, ⟨hAU₂ (by simpa [inr_of_ne y.property] using hz), y.property⟩,
          inr_of_ne y.property⟩
    · intro z hz
      cases z with
      | glue => exact False.elim (hgB hz)
      | left x =>
        exact Or.inl ⟨x.val, ⟨hBV₁ (by simpa [inl_of_ne x.property] using hz), x.property⟩,
          inl_of_ne x.property⟩
      | right y =>
        exact Or.inr ⟨y.val, ⟨hBV₂ (by simpa [inr_of_ne y.property] using hz), y.property⟩,
          inr_of_ne y.property⟩
    · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd₁ hu.1 (inl_injective huv.symm ▸ hv.1)
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact hu.2 (inl_eq_inr_iff.mp huv.symm).1
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact hv.2 (inl_eq_inr_iff.mp huv).1
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd₂ hu.1 (inr_injective huv.symm ▸ hv.1)
  have case_mem_left : ∀ {A' B' : Set (WedgeAt X Y x₀ y₀)},
      Disjoint (closure A') B' → Disjoint A' (closure B') → glue ∈ A' →
      SeparatedNhds A' B' := by
    intro A' B' h1 h2 hgA
    have ⟨hX1, hX2⟩ := hsepX h1 h2
    have ⟨hY1, hY2⟩ := hsepY h1 h2
    obtain ⟨U₁, V₁, hU₁, hV₁, hAU₁, hBV₁, hd₁⟩ := separatedNhds_iff_disjoint.mpr
      (CompletelyNormalSpace.completely_normal hX1 hX2)
    obtain ⟨U₂, V₂, hU₂, hV₂, hAU₂, hBV₂, hd₂⟩ := separatedNhds_iff_disjoint.mpr
      (CompletelyNormalSpace.completely_normal hY1 hY2)
    have hx₀U₁ : x₀ ∈ U₁ := hAU₁ (by simpa using hgA)
    have hy₀U₂ : y₀ ∈ U₂ := hAU₂ (by simpa using hgA)
    have hx₀_notV₁ : x₀ ∉ V₁ := fun h ↦ disjoint_left.mp hd₁ hx₀U₁ h
    have hy₀_notV₂ : y₀ ∉ V₂ := fun h ↦ disjoint_left.mp hd₂ hy₀U₂ h
    have hgB : glue ∉ B' := fun h ↦ disjoint_left.mp h1 (subset_closure hgA) h
    refine ⟨inl '' U₁ ∪ inr '' U₂, inl '' V₁ ∪ inr '' V₂,
      isOpen_union_image hU₁ hU₂ hx₀U₁ hy₀U₂,
      (isOpen_image_inl_of_notMem hV₁ hx₀_notV₁).union (isOpen_image_inr_of_notMem hV₂ hy₀_notV₂),
      ?_, ?_, ?_⟩
    · intro z hz
      cases z with
      | glue => exact Or.inl ⟨x₀, hx₀U₁, inl_base⟩
      | left x => exact Or.inl ⟨x.val, hAU₁ (by simpa [inl_of_ne x.property] using hz),
          inl_of_ne x.property⟩
      | right y => exact Or.inr ⟨y.val, hAU₂ (by simpa [inr_of_ne y.property] using hz),
          inr_of_ne y.property⟩
    · intro z hz
      cases z with
      | glue => exact False.elim (hgB hz)
      | left x => exact Or.inl ⟨x.val, hBV₁ (by simpa [inl_of_ne x.property] using hz),
          inl_of_ne x.property⟩
      | right y => exact Or.inr ⟨y.val, hBV₂ (by simpa [inr_of_ne y.property] using hz),
          inr_of_ne y.property⟩
    · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd₁ hu (inl_injective huv.symm ▸ hv)
      · rw [disjoint_left]; rintro _ ⟨u, _, rfl⟩ ⟨v, hv, huv⟩
        exact hy₀_notV₂ ((inl_eq_inr_iff.mp huv.symm).2 ▸ hv)
      · rw [disjoint_left]; rintro _ ⟨u, _, rfl⟩ ⟨v, hv, huv⟩
        exact hx₀_notV₁ ((inl_eq_inr_iff.mp huv).1 ▸ hv)
      · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact disjoint_left.mp hd₂ hu (inr_injective huv.symm ▸ hv)
  by_cases hgA : glue ∈ A
  · exact separatedNhds_iff_disjoint.mp (case_mem_left hAB hBA hgA)
  · by_cases hgB : glue ∈ B
    · exact separatedNhds_iff_disjoint.mp (case_mem_left hBA.symm hAB.symm hgB).symm
    · exact separatedNhds_iff_disjoint.mp (case_not_mem hAB hBA hgA hgB)

theorem perfectlyNormalSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    PerfectlyNormalSpace (WedgeAt X Y x₀ y₀) ↔
      PerfectlyNormalSpace X ∧ PerfectlyNormalSpace Y := by
  refine ⟨fun _ ↦
      ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.isInducing.perfectlyNormalSpace,
       (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.isInducing.perfectlyNormalSpace⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  have hnorm : NormalSpace (WedgeAt X Y x₀ y₀) :=
    (normalSpace_iff hx₀ hy₀).mpr ⟨inferInstance, inferInstance⟩
  refine ⟨fun F hF ↦ ?_⟩
  have ⟨hF1, hF2⟩ := (isClosed_iff F).mp hF
  obtain ⟨U, hUo, hFU⟩ := isGδ_iff_eq_iInter_nat.mp hF1.isGδ
  obtain ⟨V, hVo, hFV⟩ := isGδ_iff_eq_iInter_nat.mp hF2.isGδ
  by_cases hglue : glue ∈ F
  · have hx₀U : ∀ n, x₀ ∈ U n := fun n ↦ by
      have : x₀ ∈ ⋂ k, U k := hFU.symm ▸ (by simpa using hglue : x₀ ∈ inl ⁻¹' F)
      exact mem_iInter.mp this n
    have hy₀V : ∀ n, y₀ ∈ V n := fun n ↦ by
      have : y₀ ∈ ⋂ k, V k := hFV.symm ▸ (by simpa using hglue : y₀ ∈ inr ⁻¹' F)
      exact mem_iInter.mp this n
    have hEq : F = ⋂ n, (inl '' U n ∪ inr '' V n) := by
      ext z
      simp only [mem_iInter, mem_union, mem_image]
      cases z with
      | glue =>
        refine ⟨fun _ n ↦ Or.inl ⟨x₀, hx₀U n, inl_base⟩, fun _ ↦ hglue⟩
      | left x =>
        constructor
        · intro hz n
          have hx : x.val ∈ ⋂ k, U k := hFU.symm ▸ (by simpa [inl_of_ne x.property] using hz)
          exact Or.inl ⟨x.val, mem_iInter.mp hx n, inl_of_ne x.property⟩
        · intro hall
          have hx : x.val ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ by
            rcases hall n with ⟨u, hu, hux⟩ | ⟨v, _, hvx⟩
            · exact (inl_injective (hux.trans (inl_of_ne x.property).symm)) ▸ hu
            · exact False.elim
                (x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans hvx.symm)).1)
          rw [← hFU] at hx
          simpa [inl_of_ne x.property] using hx
      | right y =>
        constructor
        · intro hz n
          have hy : y.val ∈ ⋂ k, V k := hFV.symm ▸ (by simpa [inr_of_ne y.property] using hz)
          exact Or.inr ⟨y.val, mem_iInter.mp hy n, inr_of_ne y.property⟩
        · intro hall
          have hy : y.val ∈ ⋂ n, V n := mem_iInter.mpr fun n ↦ by
            rcases hall n with ⟨u, _, huy⟩ | ⟨v, hv, hvy⟩
            · exact False.elim
                (y.property (inl_eq_inr_iff.mp (huy.trans (inr_of_ne y.property).symm)).2)
            · exact (inr_injective (hvy.trans (inr_of_ne y.property).symm)) ▸ hv
          rw [← hFV] at hy
          simpa [inr_of_ne y.property] using hy
    rw [hEq]
    exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_union_image (hUo n) (hVo n) (hx₀U n) (hy₀V n)
  · have hEq : F = ⋂ n, (inl '' (U n \ {x₀}) ∪ inr '' (V n \ {y₀})) := by
      ext z
      simp only [mem_iInter, mem_union, mem_image]
      cases z with
      | glue =>
        refine ⟨fun h ↦ False.elim (hglue h), fun hall ↦ ?_⟩
        rcases hall 0 with ⟨u, hu, hug⟩ | ⟨v, hv, hvg⟩
        · exact False.elim (hu.2 (inl_injective (hug.trans inl_base.symm)))
        · exact False.elim (hv.2 (inr_injective (hvg.trans inr_base.symm)))
      | left x =>
        constructor
        · intro hz n
          have hx : x.val ∈ ⋂ k, U k := hFU.symm ▸ (by simpa [inl_of_ne x.property] using hz)
          exact Or.inl ⟨x.val, ⟨mem_iInter.mp hx n, x.property⟩, inl_of_ne x.property⟩
        · intro hall
          have hx : x.val ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ by
            rcases hall n with ⟨u, hu, hux⟩ | ⟨v, hv, hvx⟩
            · exact (inl_injective (hux.trans (inl_of_ne x.property).symm)) ▸ hu.1
            · exact False.elim
                (x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans hvx.symm)).1)
          rw [← hFU] at hx
          simpa [inl_of_ne x.property] using hx
      | right y =>
        constructor
        · intro hz n
          have hy : y.val ∈ ⋂ k, V k := hFV.symm ▸ (by simpa [inr_of_ne y.property] using hz)
          exact Or.inr ⟨y.val, ⟨mem_iInter.mp hy n, y.property⟩, inr_of_ne y.property⟩
        · intro hall
          have hy : y.val ∈ ⋂ n, V n := mem_iInter.mpr fun n ↦ by
            rcases hall n with ⟨u, hu, huy⟩ | ⟨v, hv, hvy⟩
            · exact False.elim
                (y.property (inl_eq_inr_iff.mp (huy.trans (inr_of_ne y.property).symm)).2)
            · exact (inr_injective (hvy.trans (inr_of_ne y.property).symm)) ▸ hv.1
          rw [← hFV] at hy
          simpa [inr_of_ne y.property] using hy
    rw [hEq]
    exact IsGδ.iInter_of_isOpen fun n ↦
      (isOpen_image_inl_of_notMem ((hUo n).sdiff hx₀) (by simp)).union
        (isOpen_image_inr_of_notMem ((hVo n).sdiff hy₀) (by simp))

/-! ### Connectedness, path/arc connectedness, local connectedness, strong connectedness -/

theorem preconnectedSpace_iff :
    PreconnectedSpace (WedgeAt X Y x₀ y₀) ↔ PreconnectedSpace X ∧ PreconnectedSpace Y := by
  constructor
  · intro _
    have h1 : IsPreconnected (univ : Set X) := by
      have : range (retractLeft (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) = univ :=
        eq_univ_of_forall fun x ↦ ⟨inl x, retractLeft_inl x⟩
      rw [← this]
      exact isPreconnected_range continuous_retractLeft
    have h2 : IsPreconnected (univ : Set Y) := by
      have : range (retractRight (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) = univ :=
        eq_univ_of_forall fun y ↦ ⟨inr y, retractRight_inr y⟩
      rw [← this]
      exact isPreconnected_range continuous_retractRight
    exact ⟨⟨h1⟩, ⟨h2⟩⟩
  · rintro ⟨_, _⟩
    refine ⟨?_⟩
    rw [← range_inl_union_range_inr (x₀ := x₀) (y₀ := y₀)]
    exact (isPreconnected_range continuous_inl).union glue
      ⟨x₀, inl_base⟩ ⟨y₀, inr_base⟩ (isPreconnected_range continuous_inr)

theorem pathPreconnectedSpace_iff :
    PathPreconnectedSpace (WedgeAt X Y x₀ y₀) ↔
      PathPreconnectedSpace X ∧ PathPreconnectedSpace Y := by
  constructor
  · intro _
    refine ⟨⟨fun a b ↦ ?_⟩, ⟨fun a b ↦ ?_⟩⟩
    · obtain ⟨p⟩ := PathPreconnectedSpace.joined (inl (y₀ := y₀) (x₀ := x₀) a) (inl b)
      exact ⟨(p.map continuous_retractLeft).cast (retractLeft_inl a).symm (retractLeft_inl b).symm⟩
    · obtain ⟨p⟩ := PathPreconnectedSpace.joined (inr (y₀ := y₀) (x₀ := x₀) a) (inr b)
      exact ⟨(p.map continuous_retractRight).cast
        (retractRight_inr a).symm (retractRight_inr b).symm⟩
  · rintro ⟨_, _⟩
    have hj : ∀ z : WedgeAt X Y x₀ y₀, Joined glue z := by
      intro z
      cases z with
      | glue => exact Joined.refl glue
      | left x =>
        obtain ⟨p⟩ := PathPreconnectedSpace.joined x₀ x.val
        exact ⟨(p.map continuous_inl).cast inl_base.symm (inl_of_ne x.property).symm⟩
      | right y =>
        obtain ⟨p⟩ := PathPreconnectedSpace.joined y₀ y.val
        exact ⟨(p.map continuous_inr).cast inr_base.symm (inr_of_ne y.property).symm⟩
    exact ⟨fun a b ↦ (hj a).symm.trans (hj b)⟩

/-- Arc connectedness of a closed-point wedge passes to its left summand. -/
theorem arcConnectedSpace_left (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y))
    [h : ArcConnectedSpace (WedgeAt X Y x₀ y₀)] : ArcConnectedSpace X := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨p, hp⟩ := h.exists_injective_path (inl (x₀ := x₀) (y₀ := y₀) a) (inl b)
    (fun e ↦ hab (inl_injective e))
  have hnoY : ∀ t : unitInterval, p t ∈ range (inl (x₀ := x₀) (y₀ := y₀)) := by
    intro t
    by_contra hnot
    have hopen : IsOpen (p ⁻¹' (inr (x₀ := x₀) (y₀ := y₀) '' ({y₀}ᶜ : Set Y))) :=
      (isOpen_image_inr_of_notMem hy₀.isOpen_compl (by simp)).preimage p.continuous
    have htU : t ∈ p ⁻¹' (inr '' ({y₀}ᶜ : Set Y)) := by
      cases hpt : p t with
      | glue => exact False.elim (hnot ⟨x₀, inl_base.trans hpt.symm⟩)
      | left x => exact False.elim (hnot ⟨x.val, (inl_of_ne x.property).trans hpt.symm⟩)
      | right y => exact ⟨y.val, y.property, (inr_of_ne y.property).trans hpt.symm⟩
    let S : Set unitInterval := p ⁻¹' (inr '' ({y₀}ᶜ : Set Y))
    have h0_notS : (0 : unitInterval) ∉ S := by
      rintro ⟨y, hy, hyeq⟩
      rw [p.source] at hyeq
      exact hy (inl_eq_inr_iff.mp hyeq.symm).2
    have h1_notS : (1 : unitInterval) ∉ S := by
      rintro ⟨y, hy, hyeq⟩
      rw [p.target] at hyeq
      exact hy (inl_eq_inr_iff.mp hyeq.symm).2
    let L : Set unitInterval := {s | s ≤ t ∧ s ∉ S}
    let R : Set unitInterval := {s | t ≤ s ∧ s ∉ S}
    have hLne : L.Nonempty := ⟨0, unitInterval.nonneg t, h0_notS⟩
    have hRne : R.Nonempty := ⟨1, unitInterval.le_one t, h1_notS⟩
    have hLcl : IsClosed L :=
      (isClosed_le continuous_id continuous_const).inter hopen.isClosed_compl
    have hRcl : IsClosed R :=
      (isClosed_le continuous_const continuous_id).inter hopen.isClosed_compl
    obtain ⟨s₁, hs₁⟩ := hLcl.isCompact.exists_isGreatest hLne
    obtain ⟨s₂, hs₂⟩ := hRcl.isCompact.exists_isLeast hRne
    have hs₁_lt : s₁ < t := lt_of_le_of_ne hs₁.1.1 (fun e ↦ hs₁.1.2 (e ▸ htU))
    have hs₂_gt : t < s₂ := lt_of_le_of_ne hs₂.1.1 (fun e ↦ hs₂.1.2 (e.symm ▸ htU))
    have hs₁_ne : s₁ ≠ s₂ := ne_of_lt (hs₁_lt.trans hs₂_gt)
    have hmem_cl : ∀ s : unitInterval, s ∈ closure S → s ∉ S → p s = glue := by
      intro s hscl hsnot
      have hp_cl : p s ∈ closure (inr (x₀ := x₀) (y₀ := y₀) '' ({y₀}ᶜ : Set Y)) :=
        closure_mono (image_preimage_subset p _) (mem_closure_image p.continuous.continuousAt hscl)
      rw [closure_image_inr hx₀] at hp_cl
      obtain ⟨y, _, hyeq⟩ := hp_cl
      cases hps : p s with
      | glue => rfl
      | left x =>
        rw [hps] at hyeq
        exact False.elim
          (x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans hyeq.symm)).1)
      | right y' =>
        exact False.elim (hsnot ⟨y'.val, y'.property, (inr_of_ne y'.property).trans hps.symm⟩)
    have hs₁_cl : s₁ ∈ closure S := by
      rw [mem_closure_iff]
      intro W hW hs₁W
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW s₁ hs₁W
      let ε := min (δ / 2) ((t.val - s₁.val) / 2)
      have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hs₁_lt))
      let u : unitInterval := ⟨s₁.val + ε, by linarith [s₁.property.1],
        by have : ε ≤ (t.val - s₁.val) / 2 := min_le_right _ _; linarith [t.property.2]⟩
      have hu_lt : u < t := by
        change s₁.val + ε < t.val
        have : ε ≤ (t.val - s₁.val) / 2 := min_le_right _ _
        linarith [show (s₁ : ℝ) < t from hs₁_lt]
      have hu_gt : s₁ < u := by change s₁.val < s₁.val + ε; linarith
      have huS : u ∈ S := by
        by_contra hu_not
        exact not_lt.mpr (hs₁.2 ⟨le_of_lt hu_lt, hu_not⟩) hu_gt
      have huW : u ∈ W := hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : ε ≤ δ / 2 := min_le_left _ _
        have : |(s₁.val + ε) - s₁.val| = ε := by rw [add_sub_cancel_left, abs_of_pos hε]
        change |(s₁.val + ε) - s₁.val| < δ
        linarith)
      exact ⟨u, huW, huS⟩
    have hs₂_cl : s₂ ∈ closure S := by
      rw [mem_closure_iff]
      intro W hW hs₂W
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW s₂ hs₂W
      let ε := min (δ / 2) ((s₂.val - t.val) / 2)
      have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hs₂_gt))
      let u : unitInterval := ⟨s₂.val - ε,
        by have : ε ≤ (s₂.val - t.val) / 2 := min_le_right _ _; linarith [t.property.1],
        by linarith [s₂.property.2]⟩
      have hu_gt : t < u := by
        change t.val < s₂.val - ε
        have : ε ≤ (s₂.val - t.val) / 2 := min_le_right _ _
        linarith [show (t : ℝ) < s₂ from hs₂_gt]
      have hu_lt : u < s₂ := by change s₂.val - ε < s₂.val; linarith
      have huS : u ∈ S := by
        by_contra hu_not
        exact not_lt.mpr (hs₂.2 ⟨le_of_lt hu_gt, hu_not⟩) hu_lt
      have huW : u ∈ W := hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : ε ≤ δ / 2 := min_le_left _ _
        have : |(s₂.val - ε) - s₂.val| = ε := by
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
        change |(s₂.val - ε) - s₂.val| < δ
        linarith)
      exact ⟨u, huW, huS⟩
    exact hs₁_ne (hp ((hmem_cl s₁ hs₁_cl hs₁.1.2).trans (hmem_cl s₂ hs₂_cl hs₂.1.2).symm))
  refine ⟨(p.map continuous_retractLeft).cast (retractLeft_inl a).symm (retractLeft_inl b).symm, ?_⟩
  intro s t hst
  obtain ⟨xs, hxs⟩ := hnoY s
  obtain ⟨xt, hxt⟩ := hnoY t
  change retractLeft (p s) = retractLeft (p t) at hst
  rw [← hxs, ← hxt, retractLeft_inl, retractLeft_inl] at hst
  exact hp (hxs.symm.trans ((congrArg inl hst).trans hxt))

theorem arcConnectedSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    ArcConnectedSpace (WedgeAt X Y x₀ y₀) ↔ ArcConnectedSpace X ∧ ArcConnectedSpace Y := by
  constructor
  · intro h
    have hX : ArcConnectedSpace X := arcConnectedSpace_left hx₀ hy₀
    have hswap : ArcConnectedSpace (WedgeAt Y X y₀ x₀) :=
      (Homeomorph.arcConnectedSpace_iff swapHomeomorph).mp h
    have hY : ArcConnectedSpace Y := arcConnectedSpace_left hy₀ hx₀
    exact ⟨hX, hY⟩
  · rintro ⟨hX, hY⟩
    refine ⟨fun a b hab ↦ ?_⟩
    cases a with
    | glue =>
      cases b with
      | glue => exact False.elim (hab rfl)
      | left x =>
        obtain ⟨p, hp⟩ := hX.exists_injective_path x₀ x.val x.property.symm
        exact ⟨(p.map continuous_inl).cast inl_base.symm (inl_of_ne x.property).symm,
          inl_injective.comp hp⟩
      | right y =>
        obtain ⟨p, hp⟩ := hY.exists_injective_path y₀ y.val y.property.symm
        exact ⟨(p.map continuous_inr).cast inr_base.symm (inr_of_ne y.property).symm,
          inr_injective.comp hp⟩
    | left x =>
      cases b with
      | glue =>
        obtain ⟨p, hp⟩ := hX.exists_injective_path x.val x₀ x.property
        exact ⟨(p.map continuous_inl).cast (inl_of_ne x.property).symm inl_base.symm,
          inl_injective.comp hp⟩
      | left x' =>
        have hne : x.val ≠ x'.val := fun e ↦ hab (congrArg left (Subtype.ext e))
        obtain ⟨p, hp⟩ := hX.exists_injective_path x.val x'.val hne
        exact ⟨(p.map continuous_inl).cast (inl_of_ne x.property).symm
            (inl_of_ne x'.property).symm, inl_injective.comp hp⟩
      | right y =>
        obtain ⟨p, hp⟩ := hX.exists_injective_path x.val x₀ x.property
        obtain ⟨q, hq⟩ := hY.exists_injective_path y₀ y.val y.property.symm
        let a' : Path (left x : WedgeAt X Y x₀ y₀) glue :=
          (p.map continuous_inl).cast (inl_of_ne x.property).symm inl_base.symm
        let b' : Path (glue : WedgeAt X Y x₀ y₀) (right y) :=
          (q.map continuous_inr).cast inr_base.symm (inr_of_ne y.property).symm
        have ha' : Function.Injective a' := inl_injective.comp hp
        have hb' : Function.Injective b' := inr_injective.comp hq
        refine ⟨a'.trans b', injective_path_trans a' b' ha' hb' ?_⟩
        intro s t hst
        change inl (p s) = inr (q t) at hst
        have ⟨hps, hqt⟩ := inl_eq_inr_iff.mp hst
        exact ⟨hp (hps.trans p.target.symm), hq (hqt.trans q.source.symm)⟩
    | right y =>
      cases b with
      | glue =>
        obtain ⟨p, hp⟩ := hY.exists_injective_path y.val y₀ y.property
        exact ⟨(p.map continuous_inr).cast (inr_of_ne y.property).symm inr_base.symm,
          inr_injective.comp hp⟩
      | left x =>
        obtain ⟨p, hp⟩ := hY.exists_injective_path y.val y₀ y.property
        obtain ⟨q, hq⟩ := hX.exists_injective_path x₀ x.val x.property.symm
        let a' : Path (right y : WedgeAt X Y x₀ y₀) glue :=
          (p.map continuous_inr).cast (inr_of_ne y.property).symm inr_base.symm
        let b' : Path (glue : WedgeAt X Y x₀ y₀) (left x) :=
          (q.map continuous_inl).cast inl_base.symm (inl_of_ne x.property).symm
        have ha' : Function.Injective a' := inr_injective.comp hp
        have hb' : Function.Injective b' := inl_injective.comp hq
        refine ⟨a'.trans b', injective_path_trans a' b' ha' hb' ?_⟩
        intro s t hst
        change inr (p s) = inl (q t) at hst
        have ⟨hqt, hps⟩ := inl_eq_inr_iff.mp hst.symm
        exact ⟨hp (hps.trans p.target.symm), hq (hqt.trans q.source.symm)⟩
      | right y' =>
        have hne : y.val ≠ y'.val := fun e ↦ hab (congrArg right (Subtype.ext e))
        obtain ⟨p, hp⟩ := hY.exists_injective_path y.val y'.val hne
        exact ⟨(p.map continuous_inr).cast (inr_of_ne y.property).symm
            (inr_of_ne y'.property).symm, inr_injective.comp hp⟩

theorem locallyConnectedSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    LocallyConnectedSpace (WedgeAt X Y x₀ y₀) ↔
      LocallyConnectedSpace X ∧ LocallyConnectedSpace Y := by
  constructor
  · intro hLC
    have hX : LocallyConnectedSpace X := by
      rw [locallyConnectedSpace_iff_connected_subsets]
      intro x U hU
      obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hU
      by_cases hx : x = x₀
      · subst x
        let W : Set (WedgeAt X Y x₀ y₀) := inl '' O ∪ inr '' univ
        have hWo : IsOpen W := isOpen_union_image hOo isOpen_univ hxO trivial
        obtain ⟨V, hVn, hVc, hVW⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLC
          glue W (hWo.mem_nhds (Or.inl ⟨x₀, hxO, inl_base⟩))
        have hpre : inl ⁻¹' V ∈ 𝓝 x₀ :=
          continuous_inl.continuousAt.preimage_mem_nhds (by simpa using hVn)
        refine ⟨retractLeft '' V, mem_of_superset hpre fun u hu ↦ ⟨inl u, hu, retractLeft_inl u⟩,
          hVc.image _ continuous_retractLeft.continuousOn, ?_⟩
        rintro _ ⟨z, hzV, rfl⟩
        rcases hVW hzV with ⟨u, huO, rfl⟩ | ⟨y, _, rfl⟩
        · exact hOU (by simpa using huO)
        · exact hOU (by simpa using hxO)
      · let W : Set (WedgeAt X Y x₀ y₀) := inl '' (O \ {x₀})
        have hWo : IsOpen W := isOpen_image_inl_of_notMem (hOo.sdiff hx₀) (by simp)
        obtain ⟨V, hVn, hVc, hVW⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLC
          (inl x) W (hWo.mem_nhds ⟨x, ⟨hxO, hx⟩, rfl⟩)
        have hpre : inl ⁻¹' V ∈ 𝓝 x := continuous_inl.continuousAt.preimage_mem_nhds hVn
        refine ⟨retractLeft '' V, mem_of_superset hpre fun u hu ↦ ⟨inl u, hu, retractLeft_inl u⟩,
          hVc.image _ continuous_retractLeft.continuousOn, ?_⟩
        rintro _ ⟨z, hzV, rfl⟩
        obtain ⟨u, huO, rfl⟩ := hVW hzV
        exact hOU (by simpa using huO.1)
    have hY : LocallyConnectedSpace Y := by
      rw [locallyConnectedSpace_iff_connected_subsets]
      intro y U hU
      obtain ⟨O, hOU, hOo, hyO⟩ := mem_nhds_iff.mp hU
      by_cases hy : y = y₀
      · subst y
        let W : Set (WedgeAt X Y x₀ y₀) := inl '' univ ∪ inr '' O
        have hWo : IsOpen W := isOpen_union_image isOpen_univ hOo trivial hyO
        obtain ⟨V, hVn, hVc, hVW⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLC
          glue W (hWo.mem_nhds (Or.inr ⟨y₀, hyO, inr_base⟩))
        have hpre : inr ⁻¹' V ∈ 𝓝 y₀ :=
          continuous_inr.continuousAt.preimage_mem_nhds (by simpa using hVn)
        refine ⟨retractRight '' V, mem_of_superset hpre fun u hu ↦ ⟨inr u, hu, retractRight_inr u⟩,
          hVc.image _ continuous_retractRight.continuousOn, ?_⟩
        rintro _ ⟨z, hzV, rfl⟩
        rcases hVW hzV with ⟨x, _, rfl⟩ | ⟨u, huO, rfl⟩
        · exact hOU (by simpa using hyO)
        · exact hOU (by simpa using huO)
      · let W : Set (WedgeAt X Y x₀ y₀) := inr '' (O \ {y₀})
        have hWo : IsOpen W := isOpen_image_inr_of_notMem (hOo.sdiff hy₀) (by simp)
        obtain ⟨V, hVn, hVc, hVW⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLC
          (inr y) W (hWo.mem_nhds ⟨y, ⟨hyO, hy⟩, rfl⟩)
        have hpre : inr ⁻¹' V ∈ 𝓝 y := continuous_inr.continuousAt.preimage_mem_nhds hVn
        refine ⟨retractRight '' V, mem_of_superset hpre fun u hu ↦ ⟨inr u, hu, retractRight_inr u⟩,
          hVc.image _ continuous_retractRight.continuousOn, ?_⟩
        rintro _ ⟨z, hzV, rfl⟩
        obtain ⟨u, huO, rfl⟩ := hVW hzV
        exact hOU (by simpa using huO.1)
    exact ⟨hX, hY⟩
  · rintro ⟨hLCX, hLCY⟩
    rw [locallyConnectedSpace_iff_connected_subsets]
    intro z W hW
    obtain ⟨O, hOW, hOo, hzO⟩ := mem_nhds_iff.mp hW
    cases z with
    | glue =>
      obtain ⟨U, hUn, hUc, hUO⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLCX
        x₀ (inl ⁻¹' O) (hOo.1.mem_nhds (by simpa using hzO))
      obtain ⟨V, hVn, hVc, hVO⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLCY
        y₀ (inr ⁻¹' O) (hOo.2.mem_nhds (by simpa using hzO))
      obtain ⟨U', hU'U, hU'o, hx₀U'⟩ := mem_nhds_iff.mp hUn
      obtain ⟨V', hV'V, hV'o, hy₀V'⟩ := mem_nhds_iff.mp hVn
      refine ⟨inl '' U ∪ inr '' V,
        mem_of_superset ((isOpen_union_image hU'o hV'o hx₀U' hy₀V').mem_nhds
          (Or.inl ⟨x₀, hx₀U', inl_base⟩)) (union_subset_union (image_mono hU'U) (image_mono hV'V)),
        ?_, (union_subset (image_subset_iff.mpr hUO) (image_subset_iff.mpr hVO)).trans hOW⟩
      exact (hUc.image _ continuous_inl.continuousOn).union glue
        ⟨x₀, hU'U hx₀U', inl_base⟩ ⟨y₀, hV'V hy₀V', inr_base⟩
        (hVc.image _ continuous_inr.continuousOn)
    | left x =>
      have hO' : IsOpen (inl ⁻¹' O \ {x₀}) := hOo.1.sdiff hx₀
      have hxO' : x.val ∈ inl ⁻¹' O \ {x₀} :=
        ⟨by simpa [inl_of_ne x.property] using hzO, x.property⟩
      obtain ⟨U, hUn, hUc, hUO⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLCX
        x.val _ (hO'.mem_nhds hxO')
      obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.mp hUn
      have hx₀_notU' : x₀ ∉ U' := fun h ↦ (hUO (hU'U h)).2 rfl
      refine ⟨inl '' U,
        mem_of_superset ((isOpen_image_inl_of_notMem hU'o hx₀_notU').mem_nhds
          ⟨x.val, hxU', inl_of_ne x.property⟩) (image_mono hU'U),
        hUc.image _ continuous_inl.continuousOn,
        (image_subset_iff.mpr (hUO.trans sdiff_subset)).trans hOW⟩
    | right y =>
      have hO' : IsOpen (inr ⁻¹' O \ {y₀}) := hOo.2.sdiff hy₀
      have hyO' : y.val ∈ inr ⁻¹' O \ {y₀} :=
        ⟨by simpa [inr_of_ne y.property] using hzO, y.property⟩
      obtain ⟨V, hVn, hVc, hVO⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLCY
        y.val _ (hO'.mem_nhds hyO')
      obtain ⟨V', hV'V, hV'o, hyV'⟩ := mem_nhds_iff.mp hVn
      have hy₀_notV' : y₀ ∉ V' := fun h ↦ (hVO (hV'V h)).2 rfl
      refine ⟨inr '' V,
        mem_of_superset ((isOpen_image_inr_of_notMem hV'o hy₀_notV').mem_nhds
          ⟨y.val, hyV', inr_of_ne y.property⟩) (image_mono hV'V),
        hVc.image _ continuous_inr.continuousOn,
        (image_subset_iff.mpr (hVO.trans sdiff_subset)).trans hOW⟩

theorem locallyPathConnectedSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    LocallyPathConnectedSpace (WedgeAt X Y x₀ y₀) ↔
      LocallyPathConnectedSpace X ∧ LocallyPathConnectedSpace Y := by
  constructor
  · intro hLPC
    have hX : LocallyPathConnectedSpace X := by
      constructor; intro x; rw [hasBasis_self]; intro U hU
      obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hU
      by_cases hx : x = x₀
      · subst x
        let W : Set (WedgeAt X Y x₀ y₀) := inl '' O ∪ inr '' univ
        have hWo : IsOpen W := isOpen_union_image hOo isOpen_univ hxO trivial
        obtain ⟨V, hVn, hVpc, hVW⟩ := (hasBasis_self.mp
          (LocallyPathConnectedSpace.path_connected_basis (glue : WedgeAt X Y x₀ y₀))) W
          (hWo.mem_nhds (Or.inl ⟨x₀, hxO, inl_base⟩))
        have hpre : inl ⁻¹' V ∈ 𝓝 x₀ :=
          continuous_inl.continuousAt.preimage_mem_nhds (by simpa using hVn)
        refine ⟨retractLeft '' V, mem_of_superset hpre fun u hu ↦ ⟨inl u, hu, retractLeft_inl u⟩,
          hVpc.image continuous_retractLeft, ?_⟩
        rintro _ ⟨z, hzV, rfl⟩
        rcases hVW hzV with ⟨u, huO, rfl⟩ | ⟨y, _, rfl⟩
        · exact hOU (by simpa using huO)
        · exact hOU (by simpa using hxO)
      · let W : Set (WedgeAt X Y x₀ y₀) := inl '' (O \ {x₀})
        have hWo : IsOpen W := isOpen_image_inl_of_notMem (hOo.sdiff hx₀) (by simp)
        obtain ⟨V, hVn, hVpc, hVW⟩ := (hasBasis_self.mp
          (LocallyPathConnectedSpace.path_connected_basis (inl (y₀ := y₀) (x₀ := x₀) x))) W
          (hWo.mem_nhds ⟨x, ⟨hxO, hx⟩, rfl⟩)
        have hpre : inl ⁻¹' V ∈ 𝓝 x := continuous_inl.continuousAt.preimage_mem_nhds hVn
        refine ⟨retractLeft '' V, mem_of_superset hpre fun u hu ↦ ⟨inl u, hu, retractLeft_inl u⟩,
          hVpc.image continuous_retractLeft, ?_⟩
        rintro _ ⟨z, hzV, rfl⟩
        obtain ⟨u, huO, rfl⟩ := hVW hzV
        exact hOU (by simpa using huO.1)
    have hY : LocallyPathConnectedSpace Y := by
      constructor; intro y; rw [hasBasis_self]; intro U hU
      obtain ⟨O, hOU, hOo, hyO⟩ := mem_nhds_iff.mp hU
      by_cases hy : y = y₀
      · subst y
        let W : Set (WedgeAt X Y x₀ y₀) := inl '' univ ∪ inr '' O
        have hWo : IsOpen W := isOpen_union_image isOpen_univ hOo trivial hyO
        obtain ⟨V, hVn, hVpc, hVW⟩ := (hasBasis_self.mp
          (LocallyPathConnectedSpace.path_connected_basis (glue : WedgeAt X Y x₀ y₀))) W
          (hWo.mem_nhds (Or.inr ⟨y₀, hyO, inr_base⟩))
        have hpre : inr ⁻¹' V ∈ 𝓝 y₀ :=
          continuous_inr.continuousAt.preimage_mem_nhds (by simpa using hVn)
        refine ⟨retractRight '' V, mem_of_superset hpre fun u hu ↦ ⟨inr u, hu, retractRight_inr u⟩,
          hVpc.image continuous_retractRight, ?_⟩
        rintro _ ⟨z, hzV, rfl⟩
        rcases hVW hzV with ⟨x, _, rfl⟩ | ⟨u, huO, rfl⟩
        · exact hOU (by simpa using hyO)
        · exact hOU (by simpa using huO)
      · let W : Set (WedgeAt X Y x₀ y₀) := inr '' (O \ {y₀})
        have hWo : IsOpen W := isOpen_image_inr_of_notMem (hOo.sdiff hy₀) (by simp)
        obtain ⟨V, hVn, hVpc, hVW⟩ := (hasBasis_self.mp
          (LocallyPathConnectedSpace.path_connected_basis (inr (x₀ := x₀) (y₀ := y₀) y))) W
          (hWo.mem_nhds ⟨y, ⟨hyO, hy⟩, rfl⟩)
        have hpre : inr ⁻¹' V ∈ 𝓝 y := continuous_inr.continuousAt.preimage_mem_nhds hVn
        refine ⟨retractRight '' V, mem_of_superset hpre fun u hu ↦ ⟨inr u, hu, retractRight_inr u⟩,
          hVpc.image continuous_retractRight, ?_⟩
        rintro _ ⟨z, hzV, rfl⟩
        obtain ⟨u, huO, rfl⟩ := hVW hzV
        exact hOU (by simpa using huO.1)
    exact ⟨hX, hY⟩
  · rintro ⟨hLPCX, hLPCY⟩
    constructor; intro z; rw [hasBasis_self]; intro W hW
    obtain ⟨O, hOW, hOo, hzO⟩ := mem_nhds_iff.mp hW
    cases z with
    | glue =>
      obtain ⟨U, hUn, hUpc, hUO⟩ := (hasBasis_self.mp
        (LocallyPathConnectedSpace.path_connected_basis x₀)) (inl ⁻¹' O)
        (hOo.1.mem_nhds (by simpa using hzO))
      obtain ⟨V, hVn, hVpc, hVO⟩ := (hasBasis_self.mp
        (LocallyPathConnectedSpace.path_connected_basis y₀)) (inr ⁻¹' O)
        (hOo.2.mem_nhds (by simpa using hzO))
      obtain ⟨U', hU'U, hU'o, hx₀U'⟩ := mem_nhds_iff.mp hUn
      obtain ⟨V', hV'V, hV'o, hy₀V'⟩ := mem_nhds_iff.mp hVn
      refine ⟨inl '' U ∪ inr '' V,
        mem_of_superset ((isOpen_union_image hU'o hV'o hx₀U' hy₀V').mem_nhds
          (Or.inl ⟨x₀, hx₀U', inl_base⟩)) (union_subset_union (image_mono hU'U) (image_mono hV'V)),
        ?_, (union_subset (image_subset_iff.mpr hUO) (image_subset_iff.mpr hVO)).trans hOW⟩
      refine ⟨glue, Or.inl ⟨x₀, hU'U hx₀U', inl_base⟩, fun w hw ↦ ?_⟩
      rcases hw with hwL | hwR
      · exact ((hUpc.image continuous_inl).joinedIn glue ⟨x₀, hU'U hx₀U', inl_base⟩
          w hwL).mono subset_union_left
      · exact ((hVpc.image continuous_inr).joinedIn glue ⟨y₀, hV'V hy₀V', inr_base⟩
          w hwR).mono subset_union_right
    | left x =>
      have hO' : IsOpen (inl ⁻¹' O \ {x₀}) := hOo.1.sdiff hx₀
      have hxO' : x.val ∈ inl ⁻¹' O \ {x₀} :=
        ⟨by simpa [inl_of_ne x.property] using hzO, x.property⟩
      obtain ⟨U, hUn, hUpc, hUO⟩ := (hasBasis_self.mp
        (LocallyPathConnectedSpace.path_connected_basis x.val)) _ (hO'.mem_nhds hxO')
      obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.mp hUn
      have hx₀_notU' : x₀ ∉ U' := fun h ↦ (hUO (hU'U h)).2 rfl
      refine ⟨inl '' U,
        mem_of_superset ((isOpen_image_inl_of_notMem hU'o hx₀_notU').mem_nhds
          ⟨x.val, hxU', inl_of_ne x.property⟩) (image_mono hU'U),
        hUpc.image continuous_inl, (image_subset_iff.mpr (hUO.trans sdiff_subset)).trans hOW⟩
    | right y =>
      have hO' : IsOpen (inr ⁻¹' O \ {y₀}) := hOo.2.sdiff hy₀
      have hyO' : y.val ∈ inr ⁻¹' O \ {y₀} :=
        ⟨by simpa [inr_of_ne y.property] using hzO, y.property⟩
      obtain ⟨V, hVn, hVpc, hVO⟩ := (hasBasis_self.mp
        (LocallyPathConnectedSpace.path_connected_basis y.val)) _ (hO'.mem_nhds hyO')
      obtain ⟨V', hV'V, hV'o, hyV'⟩ := mem_nhds_iff.mp hVn
      have hy₀_notV' : y₀ ∉ V' := fun h ↦ (hVO (hV'V h)).2 rfl
      refine ⟨inr '' V,
        mem_of_superset ((isOpen_image_inr_of_notMem hV'o hy₀_notV').mem_nhds
          ⟨y.val, hyV', inr_of_ne y.property⟩) (image_mono hV'V),
        hVpc.image continuous_inr, (image_subset_iff.mpr (hVO.trans sdiff_subset)).trans hOW⟩

/-- Homeomorphism between `WedgeAt U V ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩` and `inl '' U ∪ inr '' V`. -/
private def openSubspaceWedgeHomeomorph {U : Set X} {V : Set Y}
    (hx₀U : x₀ ∈ U) (hy₀V : y₀ ∈ V) :
    WedgeAt U V ⟨x₀, hx₀U⟩ ⟨y₀, hy₀V⟩ ≃ₜ ↥(inl (x₀ := x₀) (y₀ := y₀) '' U ∪ inr '' V) where
  toFun
    | .glue => ⟨glue, Or.inl ⟨x₀, hx₀U, inl_base⟩⟩
    | .left x => ⟨left ⟨x.val.val, fun h ↦ x.property (Subtype.ext h)⟩,
        Or.inl ⟨x.val.val, x.val.property, inl_of_ne (fun h ↦ x.property (Subtype.ext h))⟩⟩
    | .right y => ⟨right ⟨y.val.val, fun h ↦ y.property (Subtype.ext h)⟩,
        Or.inr ⟨y.val.val, y.val.property, inr_of_ne (fun h ↦ y.property (Subtype.ext h))⟩⟩
  invFun z :=
    match h : z.val with
    | .glue => .glue
    | .left x => .left ⟨⟨x.val, by
        rcases z.property with ⟨u, hu, heq⟩ | ⟨v, _, heq⟩
        · have h1 := h.symm.trans heq.symm
          have h2 : u = x.val := inl_injective (h1.symm.trans (inl_of_ne x.property).symm)
          exact h2 ▸ hu
        · exact False.elim (x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans
            (h.symm.trans heq.symm))).1)⟩, fun e ↦ x.property (congrArg Subtype.val e)⟩
    | .right y => .right ⟨⟨y.val, by
        rcases z.property with ⟨u, _, heq⟩ | ⟨v, hv, heq⟩
        · exact False.elim
            (y.property (inl_eq_inr_iff.mp (heq.trans (h.trans (inr_of_ne y.property).symm))).2)
        · have h1 := h.symm.trans heq.symm
          have h2 : v = y.val := inr_injective (h1.symm.trans (inr_of_ne y.property).symm)
          exact h2 ▸ hv⟩, fun e ↦ y.property (congrArg Subtype.val e)⟩
  left_inv w := by cases w <;> rfl
  right_inv z := by
    rcases z with ⟨w, hw⟩
    cases w <;> rfl
  continuous_toFun := by
    rw [continuous_induced_rng, continuous_iff]
    constructor
    · convert (continuous_inl (x₀ := x₀) (y₀ := y₀)).comp continuous_subtype_val using 1
      ext ⟨u, hu⟩
      by_cases h : u = x₀
      · subst h; simp [WedgeAt.inl]
      · have h' : (⟨u, hu⟩ : U) ≠ ⟨x₀, hx₀U⟩ := fun e ↦ h (congrArg Subtype.val e)
        simp [WedgeAt.inl, h, h']
    · convert (continuous_inr (x₀ := x₀) (y₀ := y₀)).comp continuous_subtype_val using 1
      ext ⟨v, hv⟩
      by_cases h : v = y₀
      · subst h; simp [WedgeAt.inr]
      · have h' : (⟨v, hv⟩ : V) ≠ ⟨y₀, hy₀V⟩ := fun e ↦ h (congrArg Subtype.val e)
        simp [WedgeAt.inr, h, h']
  continuous_invFun := by
    rw [continuous_def]
    intro S hS
    have hS1 : IsOpen (WedgeAt.inl ⁻¹' S) := hS.1
    have hS2 : IsOpen (WedgeAt.inr ⁻¹' S) := hS.2
    obtain ⟨A, hAo, hAU⟩ := isOpen_induced_iff.mp hS1
    obtain ⟨B, hBo, hBV⟩ := isOpen_induced_iff.mp hS2
    -- Note: `x₀ ∈ A ↔ y₀ ∈ B` since both correspond to `glue ∈ S`!
    rw [isOpen_induced_iff]
    by_cases hg : (WedgeAt.glue : WedgeAt U V ⟨x₀, hx₀U⟩ ⟨y₀, hy₀V⟩) ∈ S
    · have hx₀A : x₀ ∈ A := by
        have : (⟨x₀, hx₀U⟩ : U) ∈ WedgeAt.inl ⁻¹' S := by simpa using hg
        rw [← hAU] at this; exact this
      have hy₀B : y₀ ∈ B := by
        have : (⟨y₀, hy₀V⟩ : V) ∈ WedgeAt.inr ⁻¹' S := by simpa using hg
        rw [← hBV] at this; exact this
      refine ⟨inl '' A ∪ inr '' B, isOpen_union_image hAo hBo hx₀A hy₀B, ?_⟩
      ext ⟨z, hz⟩
      cases z with
      | glue =>
        simp only [mem_preimage, mem_union, mem_image]
        exact ⟨fun _ ↦ hg, fun _ ↦ Or.inl ⟨x₀, hx₀A, inl_base⟩⟩
      | left x =>
        have hxU : x.val ∈ U := by
          rcases hz with ⟨u, hu, heq⟩ | ⟨v, _, heq⟩
          · exact (inl_injective (heq.trans (inl_of_ne x.property).symm)) ▸ hu
          · exact False.elim
              (x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans heq.symm)).1)
        have hmem : (⟨x.val, hxU⟩ : U) ∈ WedgeAt.inl ⁻¹' S ↔ x.val ∈ A := by rw [← hAU]; rfl
        have hleft_eq : (WedgeAt.left ⟨⟨x.val, hxU⟩, fun e ↦ x.property (congrArg Subtype.val e)⟩ :
            WedgeAt U V ⟨x₀, hx₀U⟩ ⟨y₀, hy₀V⟩) = WedgeAt.inl ⟨x.val, hxU⟩ := by
          simp [WedgeAt.inl,
            show (⟨x.val, hxU⟩ : U) ≠ ⟨x₀, hx₀U⟩ from fun e ↦ x.property (congrArg Subtype.val e)]
        constructor
        · rintro (⟨u, hu, heq⟩ | ⟨v, _, heq⟩)
          · have hux : u = x.val := inl_injective (heq.trans (inl_of_ne x.property).symm)
            change WedgeAt.left _ ∈ S
            rw [hleft_eq]
            exact hmem.mpr (hux ▸ hu)
          · exact False.elim
              (x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans heq.symm)).1)
        · intro hmemS
          change WedgeAt.left _ ∈ S at hmemS
          rw [hleft_eq] at hmemS
          exact Or.inl ⟨x.val, hmem.mp hmemS, inl_of_ne x.property⟩
      | right y =>
        have hyV : y.val ∈ V := by
          rcases hz with ⟨u, _, heq⟩ | ⟨v, hv, heq⟩
          · exact False.elim
              (y.property (inl_eq_inr_iff.mp (heq.trans (inr_of_ne y.property).symm)).2)
          · exact (inr_injective (heq.trans (inr_of_ne y.property).symm)) ▸ hv
        have hmem : (⟨y.val, hyV⟩ : V) ∈ WedgeAt.inr ⁻¹' S ↔ y.val ∈ B := by rw [← hBV]; rfl
        have hright_eq :
            (WedgeAt.right ⟨⟨y.val, hyV⟩, fun e ↦ y.property (congrArg Subtype.val e)⟩ :
            WedgeAt U V ⟨x₀, hx₀U⟩ ⟨y₀, hy₀V⟩) = WedgeAt.inr ⟨y.val, hyV⟩ := by
          simp [WedgeAt.inr,
            show (⟨y.val, hyV⟩ : V) ≠ ⟨y₀, hy₀V⟩ from fun e ↦ y.property (congrArg Subtype.val e)]
        constructor
        · rintro (⟨u, _, heq⟩ | ⟨v, hv, heq⟩)
          · exact False.elim
              (y.property (inl_eq_inr_iff.mp (heq.trans (inr_of_ne y.property).symm)).2)
          · have hvy : v = y.val := inr_injective (heq.trans (inr_of_ne y.property).symm)
            change WedgeAt.right _ ∈ S
            rw [hright_eq]
            exact hmem.mpr (hvy ▸ hv)
        · intro hmemS
          change WedgeAt.right _ ∈ S at hmemS
          rw [hright_eq] at hmemS
          exact Or.inr ⟨y.val, hmem.mp hmemS, inr_of_ne y.property⟩
    · have hx₀_notA : x₀ ∉ A := by
        intro h
        have : (⟨x₀, hx₀U⟩ : U) ∈ WedgeAt.inl ⁻¹' S := hAU ▸ h
        exact hg (by simpa using this)
      have hy₀_notB : y₀ ∉ B := by
        intro h
        have : (⟨y₀, hy₀V⟩ : V) ∈ WedgeAt.inr ⁻¹' S := hBV ▸ h
        exact hg (by simpa using this)
      refine ⟨inl '' A ∪ inr '' B,
        (isOpen_image_inl_of_notMem hAo hx₀_notA).union
          (isOpen_image_inr_of_notMem hBo hy₀_notB), ?_⟩
      ext ⟨z, hz⟩
      cases z with
      | glue =>
        simp only [mem_preimage, mem_union, mem_image]
        constructor
        · rintro (⟨u, hu, heq⟩ | ⟨v, hv, heq⟩)
          · exact False.elim (hx₀_notA ((inl_injective (heq.trans inl_base.symm)) ▸ hu))
          · exact False.elim (hy₀_notB ((inr_injective (heq.trans inr_base.symm)) ▸ hv))
        · intro h; exact False.elim (hg h)
      | left x =>
        have hxU : x.val ∈ U := by
          rcases hz with ⟨u, hu, heq⟩ | ⟨v, _, heq⟩
          · exact (inl_injective (heq.trans (inl_of_ne x.property).symm)) ▸ hu
          · exact False.elim
              (x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans heq.symm)).1)
        have hmem : (⟨x.val, hxU⟩ : U) ∈ WedgeAt.inl ⁻¹' S ↔ x.val ∈ A := by rw [← hAU]; rfl
        have hleft_eq : (WedgeAt.left ⟨⟨x.val, hxU⟩, fun e ↦ x.property (congrArg Subtype.val e)⟩ :
            WedgeAt U V ⟨x₀, hx₀U⟩ ⟨y₀, hy₀V⟩) = WedgeAt.inl ⟨x.val, hxU⟩ := by
          simp [WedgeAt.inl,
            show (⟨x.val, hxU⟩ : U) ≠ ⟨x₀, hx₀U⟩ from fun e ↦ x.property (congrArg Subtype.val e)]
        constructor
        · rintro (⟨u, hu, heq⟩ | ⟨v, _, heq⟩)
          · have hux : u = x.val := inl_injective (heq.trans (inl_of_ne x.property).symm)
            change WedgeAt.left _ ∈ S
            rw [hleft_eq]
            exact hmem.mpr (hux ▸ hu)
          · exact False.elim
              (x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans heq.symm)).1)
        · intro hmemS
          change WedgeAt.left _ ∈ S at hmemS
          rw [hleft_eq] at hmemS
          exact Or.inl ⟨x.val, hmem.mp hmemS, inl_of_ne x.property⟩
      | right y =>
        have hyV : y.val ∈ V := by
          rcases hz with ⟨u, _, heq⟩ | ⟨v, hv, heq⟩
          · exact False.elim
              (y.property (inl_eq_inr_iff.mp (heq.trans (inr_of_ne y.property).symm)).2)
          · exact (inr_injective (heq.trans (inr_of_ne y.property).symm)) ▸ hv
        have hmem : (⟨y.val, hyV⟩ : V) ∈ WedgeAt.inr ⁻¹' S ↔ y.val ∈ B := by rw [← hBV]; rfl
        have hright_eq :
            (WedgeAt.right ⟨⟨y.val, hyV⟩, fun e ↦ y.property (congrArg Subtype.val e)⟩ :
            WedgeAt U V ⟨x₀, hx₀U⟩ ⟨y₀, hy₀V⟩) = WedgeAt.inr ⟨y.val, hyV⟩ := by
          simp [WedgeAt.inr,
            show (⟨y.val, hyV⟩ : V) ≠ ⟨y₀, hy₀V⟩ from fun e ↦ y.property (congrArg Subtype.val e)]
        constructor
        · rintro (⟨u, _, heq⟩ | ⟨v, hv, heq⟩)
          · exact False.elim
              (y.property (inl_eq_inr_iff.mp (heq.trans (inr_of_ne y.property).symm)).2)
          · have hvy : v = y.val := inr_injective (heq.trans (inr_of_ne y.property).symm)
            change WedgeAt.right _ ∈ S
            rw [hright_eq]
            exact hmem.mpr (hvy ▸ hv)
        · intro hmemS
          change WedgeAt.right _ ∈ S at hmemS
          rw [hright_eq] at hmemS
          exact Or.inr ⟨y.val, hmem.mp hmemS, inr_of_ne y.property⟩

theorem locallyArcConnectedSpace_left
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y))
    [hLAC : LocallyArcConnectedSpace (WedgeAt X Y x₀ y₀)] : LocallyArcConnectedSpace X := by
  refine ⟨fun x U hU hxU ↦ ?_⟩
  by_cases hx : x = x₀
  · subst x
    let W : Set (WedgeAt X Y x₀ y₀) := inl '' U ∪ inr '' univ
    have hWo : IsOpen W := isOpen_union_image hU isOpen_univ hxU trivial
    obtain ⟨V, hVo, hgV, hVW, hVarc⟩ := hLAC.exists_open glue W hWo (Or.inl ⟨x₀, hxU, inl_base⟩)
    let U' : Set X := inl ⁻¹' V
    have hU'o : IsOpen U' := hVo.1
    have hx₀U' : x₀ ∈ U' := by simpa [U'] using hgV
    have hU'U : U' ⊆ U := by
      intro u hu
      rcases hVW hu with ⟨w, hw, hwu⟩ | ⟨y, _, hwy⟩
      · exact (inl_injective hwu) ▸ hw
      · exact (inl_eq_inr_iff.mp hwy.symm).1.symm ▸ hxU
    let V' : Set Y := inr ⁻¹' V
    have hy₀V' : y₀ ∈ V' := by simpa [V'] using hgV
    have hVeq : V = inl '' U' ∪ inr '' V' := by
      ext z
      cases z with
      | glue => exact ⟨fun h ↦ Or.inl ⟨x₀, by simpa [U'] using h, inl_base⟩, fun _ ↦ hgV⟩
      | left u =>
        constructor
        · intro h
          exact Or.inl ⟨u.val, by simpa [U', inl_of_ne u.property] using h, inl_of_ne u.property⟩
        · rintro (⟨w, hw, heq⟩ | ⟨v, _, heq⟩)
          · have hwu : w = u.val := inl_injective (heq.trans (inl_of_ne u.property).symm)
            simpa [U', hwu, inl_of_ne u.property] using hw
          · exact False.elim
              (u.property (inl_eq_inr_iff.mp ((inl_of_ne u.property).trans heq.symm)).1)
      | right v =>
        constructor
        · intro h
          exact Or.inr ⟨v.val, by simpa [V', inr_of_ne v.property] using h, inr_of_ne v.property⟩
        · rintro (⟨w, _, heq⟩ | ⟨w, hw, heq⟩)
          · exact False.elim
              (v.property (inl_eq_inr_iff.mp (heq.trans (inr_of_ne v.property).symm)).2)
          · have hwv : w = v.val := inr_injective (heq.trans (inr_of_ne v.property).symm)
            simpa [V', hwv, inr_of_ne v.property] using hw
    have hVarc' : ArcConnectedSpace ↥(inl (x₀ := x₀) (y₀ := y₀) '' U' ∪ inr '' V') := by
      rw [← hVeq]; exact hVarc
    have hWarc : ArcConnectedSpace (WedgeAt U' V' ⟨x₀, hx₀U'⟩ ⟨y₀, hy₀V'⟩) :=
      (Homeomorph.arcConnectedSpace_iff (openSubspaceWedgeHomeomorph hx₀U' hy₀V')).mpr hVarc'
    have hx₀_sub : IsClosed ({(⟨x₀, hx₀U'⟩ : U')} : Set U') := by
      have : ({(⟨x₀, hx₀U'⟩ : U')} : Set U') = Subtype.val ⁻¹' {x₀} := by ext ⟨u, _⟩; simp
      rw [this]; exact hx₀.preimage continuous_subtype_val
    have hy₀_sub : IsClosed ({(⟨y₀, hy₀V'⟩ : V')} : Set V') := by
      have : ({(⟨y₀, hy₀V'⟩ : V')} : Set V') = Subtype.val ⁻¹' {y₀} := by ext ⟨v, _⟩; simp
      rw [this]; exact hy₀.preimage continuous_subtype_val
    exact ⟨U', hU'o, hx₀U', hU'U, arcConnectedSpace_left hx₀_sub hy₀_sub⟩
  · let W : Set (WedgeAt X Y x₀ y₀) := inl '' (U \ {x₀})
    have hWo : IsOpen W := isOpen_image_inl_of_notMem (hU.sdiff hx₀) (by simp)
    obtain ⟨V, hVo, hxV, hVW, hVarc⟩ := hLAC.exists_open (inl x) W hWo ⟨x, ⟨hxU, hx⟩, rfl⟩
    refine ⟨inl ⁻¹' V, hVo.1, hxV, fun u hu ↦ ?_, ?_⟩
    · obtain ⟨w, hw, hwu⟩ := hVW hu
      exact (inl_injective hwu) ▸ hw.1
    · refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
      have hne : (⟨inl a, ha⟩ : V) ≠ ⟨inl b, hb⟩ := fun e ↦
        hab (Subtype.ext (inl_injective (congrArg Subtype.val e)))
      obtain ⟨p, hp⟩ := hVarc.exists_injective_path ⟨inl a, ha⟩ ⟨inl b, hb⟩ hne
      have hsub : ∀ t, ∃ u ∈ inl ⁻¹' V, inl (x₀ := x₀) (y₀ := y₀) u = (p t).val := fun t ↦ by
        obtain ⟨u, _, hu⟩ := hVW (p t).property
        exact ⟨u, by simpa only [mem_preimage, hu] using (p t).property, hu⟩
      have hmem_t : ∀ t, retractLeft (p t).val ∈ inl (x₀ := x₀) (y₀ := y₀) ⁻¹' V := fun t ↦ by
        obtain ⟨u, hu, heq⟩ := hsub t
        simpa [← heq] using hu
      let q : Path (⟨a, ha⟩ : ↥(inl (x₀ := x₀) (y₀ := y₀) ⁻¹' V)) ⟨b, hb⟩ :=
        { toFun := fun t ↦ ⟨retractLeft (p t).val, hmem_t t⟩
          continuous_toFun :=
            ((continuous_retractLeft.comp continuous_subtype_val).comp p.continuous).subtype_mk _
          source' := Subtype.ext (by simp [p.source])
          target' := Subtype.ext (by simp [p.target]) }
      refine ⟨q, ?_⟩
      intro s t hst
      obtain ⟨us, _, hus⟩ := hsub s
      obtain ⟨ut, _, hut⟩ := hsub t
      have h1 : retractLeft (p s).val = retractLeft (p t).val := congrArg Subtype.val hst
      rw [← hus, ← hut, retractLeft_inl, retractLeft_inl] at h1
      exact hp (Subtype.ext (hus.symm.trans ((congrArg inl h1).trans hut)))

theorem locallyArcConnectedSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    LocallyArcConnectedSpace (WedgeAt X Y x₀ y₀) ↔
      LocallyArcConnectedSpace X ∧ LocallyArcConnectedSpace Y := by
  constructor
  · intro h
    have hX : LocallyArcConnectedSpace X := locallyArcConnectedSpace_left hx₀ hy₀
    have hswap : LocallyArcConnectedSpace (WedgeAt Y X y₀ x₀) :=
      (Homeomorph.locallyArcConnectedSpace_iff swapHomeomorph).mp h
    have hY : LocallyArcConnectedSpace Y := locallyArcConnectedSpace_left hy₀ hx₀
    exact ⟨hX, hY⟩
  · rintro ⟨hX, hY⟩
    refine ⟨fun z W hW hz ↦ ?_⟩
    cases z with
    | glue =>
      obtain ⟨U, hUo, hx₀U, hUW, hUarc⟩ :=
        hX.exists_open x₀ (inl ⁻¹' W) hW.1 (by simpa using hz)
      obtain ⟨V, hVo, hy₀V, hVW, hVarc⟩ :=
        hY.exists_open y₀ (inr ⁻¹' W) hW.2 (by simpa using hz)
      have hx₀_sub : IsClosed ({(⟨x₀, hx₀U⟩ : U)} : Set U) := by
        have : ({(⟨x₀, hx₀U⟩ : U)} : Set U) = Subtype.val ⁻¹' {x₀} := by ext ⟨u, _⟩; simp
        rw [this]; exact hx₀.preimage continuous_subtype_val
      have hy₀_sub : IsClosed ({(⟨y₀, hy₀V⟩ : V)} : Set V) := by
        have : ({(⟨y₀, hy₀V⟩ : V)} : Set V) = Subtype.val ⁻¹' {y₀} := by ext ⟨v, _⟩; simp
        rw [this]; exact hy₀.preimage continuous_subtype_val
      have hWarc : ArcConnectedSpace (WedgeAt U V ⟨x₀, hx₀U⟩ ⟨y₀, hy₀V⟩) :=
        (arcConnectedSpace_iff hx₀_sub hy₀_sub).mpr ⟨hUarc, hVarc⟩
      refine ⟨inl '' U ∪ inr '' V, isOpen_union_image hUo hVo hx₀U hy₀V,
        Or.inl ⟨x₀, hx₀U, inl_base⟩,
        union_subset (image_subset_iff.mpr hUW) (image_subset_iff.mpr hVW),
        (Homeomorph.arcConnectedSpace_iff (openSubspaceWedgeHomeomorph hx₀U hy₀V)).mp hWarc⟩
    | left x =>
      have hO : IsOpen (inl ⁻¹' W \ {x₀}) := hW.1.sdiff hx₀
      have hxO : x.val ∈ inl ⁻¹' W \ {x₀} := ⟨by simpa [inl_of_ne x.property] using hz, x.property⟩
      obtain ⟨U, hUo, hxU, hUO, hUarc⟩ := hX.exists_open x.val _ hO hxO
      have hx₀_notU : x₀ ∉ U := fun h ↦ (hUO h).2 rfl
      refine ⟨inl '' U, isOpen_image_inl_of_notMem hUo hx₀_notU,
        ⟨x.val, hxU, inl_of_ne x.property⟩, image_subset_iff.mpr (hUO.trans sdiff_subset), ?_⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
      obtain ⟨ua, hua, rfl⟩ := ha
      obtain ⟨ub, hub, rfl⟩ := hb
      have hne : (⟨ua, hua⟩ : U) ≠ ⟨ub, hub⟩ := fun e ↦
        hab (Subtype.ext (congrArg (fun u : U ↦ inl u.val) e))
      obtain ⟨p, hp⟩ := hUarc.exists_injective_path ⟨ua, hua⟩ ⟨ub, hub⟩ hne
      refine ⟨⟨⟨fun t ↦ ⟨inl (p t).val, mem_image_of_mem inl (p t).property⟩,
          (continuous_inl.comp continuous_subtype_val).comp p.continuous |>.subtype_mk _⟩,
        Subtype.ext (congrArg (fun u : U ↦ inl u.val) p.source),
        Subtype.ext (congrArg (fun u : U ↦ inl u.val) p.target)⟩, ?_⟩
      intro s t hst
      exact hp (Subtype.ext (inl_injective (congrArg Subtype.val hst)))
    | right y =>
      have hO : IsOpen (inr ⁻¹' W \ {y₀}) := hW.2.sdiff hy₀
      have hyO : y.val ∈ inr ⁻¹' W \ {y₀} := ⟨by simpa [inr_of_ne y.property] using hz, y.property⟩
      obtain ⟨V, hVo, hyV, hVO, hVarc⟩ := hY.exists_open y.val _ hO hyO
      have hy₀_notV : y₀ ∉ V := fun h ↦ (hVO h).2 rfl
      refine ⟨inr '' V, isOpen_image_inr_of_notMem hVo hy₀_notV,
        ⟨y.val, hyV, inr_of_ne y.property⟩, image_subset_iff.mpr (hVO.trans sdiff_subset), ?_⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
      obtain ⟨va, hva, rfl⟩ := ha
      obtain ⟨vb, hvb, rfl⟩ := hb
      have hne : (⟨va, hva⟩ : V) ≠ ⟨vb, hvb⟩ := fun e ↦
        hab (Subtype.ext (congrArg (fun v : V ↦ inr v.val) e))
      obtain ⟨p, hp⟩ := hVarc.exists_injective_path ⟨va, hva⟩ ⟨vb, hvb⟩ hne
      refine ⟨⟨⟨fun t ↦ ⟨inr (p t).val, mem_image_of_mem inr (p t).property⟩,
          (continuous_inr.comp continuous_subtype_val).comp p.continuous |>.subtype_mk _⟩,
        Subtype.ext (congrArg (fun v : V ↦ inr v.val) p.source),
        Subtype.ext (congrArg (fun v : V ↦ inr v.val) p.target)⟩, ?_⟩
      intro s t hst
      exact hp (Subtype.ext (inr_injective (congrArg Subtype.val hst)))

theorem stronglyConnectedSpace_iff :
    StronglyConnectedSpace (WedgeAt X Y x₀ y₀) ↔
      StronglyConnectedSpace X ∧ StronglyConnectedSpace Y := by
  constructor
  · intro _
    refine ⟨⟨fun f a b ↦ ?_⟩, ⟨fun g a b ↦ ?_⟩⟩
    · have := StronglyConnectedSpace.apply_eq_apply
        ⟨f ∘ retractLeft, f.continuous.comp continuous_retractLeft⟩
        (inl (y₀ := y₀) (x₀ := x₀) a) (inl b)
      simpa using this
    · have := StronglyConnectedSpace.apply_eq_apply
        ⟨g ∘ retractRight, g.continuous.comp continuous_retractRight⟩
        (inr (x₀ := x₀) (y₀ := y₀) a) (inr b)
      simpa using this
  · rintro ⟨_, _⟩
    refine ⟨fun f a b ↦ ?_⟩
    have hL : ∀ z : WedgeAt X Y x₀ y₀, f z = f glue := by
      intro z
      cases z with
      | glue => rfl
      | left x =>
        have := StronglyConnectedSpace.apply_eq_apply
          ⟨f ∘ inl, f.continuous.comp continuous_inl⟩ x.val x₀
        simpa [inl_of_ne x.property] using this
      | right y =>
        have := StronglyConnectedSpace.apply_eq_apply
          ⟨f ∘ inr, f.continuous.comp continuous_inr⟩ y.val y₀
        simpa [inr_of_ne y.property] using this
    exact (hL a).trans (hL b).symm

/-! ### Disconnectedness, scatteredness, biconnectedness, dispersion, countable metacompactness -/

theorem totallyPathDisconnectedSpace_iff :
    TotallyPathDisconnectedSpace (WedgeAt X Y x₀ y₀) ↔
      TotallyPathDisconnectedSpace X ∧ TotallyPathDisconnectedSpace Y := by
  constructor
  · intro _
    refine ⟨⟨fun a b h ↦ inl_injective (TotallyPathDisconnectedSpace.eq_of_joined _ _
        (h.map (continuous_inl (x₀ := x₀) (y₀ := y₀))))⟩,
      ⟨fun a b h ↦ inr_injective (TotallyPathDisconnectedSpace.eq_of_joined _ _
        (h.map (continuous_inr (x₀ := x₀) (y₀ := y₀))))⟩⟩
  · rintro ⟨_, _⟩
    refine ⟨fun a b h ↦ ?_⟩
    have h1 : retractLeft a = retractLeft b :=
      TotallyPathDisconnectedSpace.eq_of_joined _ _ (h.map continuous_retractLeft)
    have h2 : retractRight a = retractRight b :=
      TotallyPathDisconnectedSpace.eq_of_joined _ _ (h.map continuous_retractRight)
    cases a with
    | glue =>
      cases b with
      | glue => rfl
      | left x => exact False.elim (x.property h1.symm)
      | right y => exact False.elim (y.property h2.symm)
    | left x =>
      cases b with
      | glue => exact False.elim (x.property h1)
      | left x' => exact congrArg left (Subtype.ext h1)
      | right y => exact False.elim (x.property h1)
    | right y =>
      cases b with
      | glue => exact False.elim (y.property h2)
      | left x => exact False.elim (y.property h2)
      | right y' => exact congrArg right (Subtype.ext h2)

theorem totallyDisconnectedSpace_iff :
    TotallyDisconnectedSpace (WedgeAt X Y x₀ y₀) ↔
      TotallyDisconnectedSpace X ∧ TotallyDisconnectedSpace Y := by
  constructor
  · intro h
    refine ⟨⟨fun s _ hs ↦ ?_⟩, ⟨fun s _ hs ↦ ?_⟩⟩
    · intro a ha b hb
      exact inl_injective (h.isTotallyDisconnected_univ _ (subset_univ _)
        (hs.image _ continuous_inl.continuousOn)
        (mem_image_of_mem inl ha) (mem_image_of_mem inl hb))
    · intro a ha b hb
      exact inr_injective (h.isTotallyDisconnected_univ _ (subset_univ _)
        (hs.image _ continuous_inr.continuousOn)
        (mem_image_of_mem inr ha) (mem_image_of_mem inr hb))
  · rintro ⟨hX, hY⟩
    refine ⟨fun s _ hs a ha b hb ↦ ?_⟩
    have h1 : retractLeft a = retractLeft b :=
      hX.isTotallyDisconnected_univ _ (subset_univ _)
        (hs.image _ continuous_retractLeft.continuousOn)
        (mem_image_of_mem retractLeft ha) (mem_image_of_mem retractLeft hb)
    have h2 : retractRight a = retractRight b :=
      hY.isTotallyDisconnected_univ _ (subset_univ _)
        (hs.image _ continuous_retractRight.continuousOn)
        (mem_image_of_mem retractRight ha) (mem_image_of_mem retractRight hb)
    cases a with
    | glue =>
      cases b with
      | glue => rfl
      | left x => exact False.elim (x.property h1.symm)
      | right y => exact False.elim (y.property h2.symm)
    | left x =>
      cases b with
      | glue => exact False.elim (x.property h1)
      | left x' => exact congrArg left (Subtype.ext h1)
      | right y => exact False.elim (x.property h1)
    | right y =>
      cases b with
      | glue => exact False.elim (y.property h2)
      | left x => exact False.elim (y.property h2)
      | right y' => exact congrArg right (Subtype.ext h2)

theorem scatteredSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    ScatteredSpace (WedgeAt X Y x₀ y₀) ↔ ScatteredSpace X ∧ ScatteredSpace Y := by
  constructor
  · intro _
    exact ⟨ScatteredSpace.of_injective (inl_injective (x₀ := x₀) (y₀ := y₀)) continuous_inl,
      ScatteredSpace.of_injective (inr_injective (x₀ := x₀) (y₀ := y₀)) continuous_inr⟩
  · rintro ⟨_, _⟩
    refine scatteredSpace_iff_exists_isolated.mpr fun S hS ↦ ?_
    by_cases hL : (S ∩ inl '' ({x₀}ᶜ : Set X)).Nonempty
    · let S₁ : Set X := inl ⁻¹' S \ {x₀}
      have hS₁ : S₁.Nonempty := by
        obtain ⟨z, hzS, x, hx, rfl⟩ := hL
        exact ⟨x, hzS, hx⟩
      obtain ⟨x, hxS₁, U, hUn, hUsub⟩ := ScatteredSpace.exists_isolated (s := S₁) hS₁
      obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hUn
      refine ⟨inl x, hxS₁.1, inl '' (O \ {x₀}),
        (isOpen_image_inl_of_notMem (hOo.sdiff hx₀) (by simp)).mem_nhds
          ⟨x, ⟨hxO, hxS₁.2⟩, rfl⟩, ?_⟩
      rintro z ⟨⟨u, ⟨huO, hux₀⟩, rfl⟩, huS⟩
      have hu : u ∈ U ∩ S₁ := ⟨hOU huO, huS, hux₀⟩
      exact congrArg inl (hUsub hu)
    · by_cases hR : (S ∩ inr '' ({y₀}ᶜ : Set Y)).Nonempty
      · let S₂ : Set Y := inr ⁻¹' S \ {y₀}
        have hS₂ : S₂.Nonempty := by
          obtain ⟨z, hzS, y, hy, rfl⟩ := hR
          exact ⟨y, hzS, hy⟩
        obtain ⟨y, hyS₂, V, hVn, hVsub⟩ := ScatteredSpace.exists_isolated (s := S₂) hS₂
        obtain ⟨O, hOV, hOo, hyO⟩ := mem_nhds_iff.mp hVn
        refine ⟨inr y, hyS₂.1, inr '' (O \ {y₀}),
          (isOpen_image_inr_of_notMem (hOo.sdiff hy₀) (by simp)).mem_nhds
            ⟨y, ⟨hyO, hyS₂.2⟩, rfl⟩, ?_⟩
        rintro z ⟨⟨v, ⟨hvO, hvy₀⟩, rfl⟩, hvS⟩
        have hv : v ∈ V ∩ S₂ := ⟨hOV hvO, hvS, hvy₀⟩
        exact congrArg inr (hVsub hv)
      · obtain ⟨z, hzS⟩ := hS
        have hzg : z = glue := by
          cases z with
          | glue => rfl
          | left x => exact False.elim (hL ⟨left x, hzS, x.val, x.property, inl_of_ne x.property⟩)
          | right y => exact False.elim (hR ⟨right y, hzS, y.val, y.property, inr_of_ne y.property⟩)
        subst hzg
        refine ⟨glue, hzS, univ, univ_mem, ?_⟩
        rintro w ⟨_, hwS⟩
        cases w with
        | glue => rfl
        | left x => exact False.elim (hL ⟨left x, hwS, x.val, x.property, inl_of_ne x.property⟩)
        | right y => exact False.elim (hR ⟨right y, hwS, y.val, y.property, inr_of_ne y.property⟩)

theorem countablyMetacompactSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    CountablyMetacompactSpace (WedgeAt X Y x₀ y₀) ↔
      CountablyMetacompactSpace X ∧ CountablyMetacompactSpace Y := by
  constructor
  · intro _
    exact ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).countablyMetacompactSpace,
      (isClosedEmbedding_inr (y₀ := y₀) hx₀).countablyMetacompactSpace⟩
  · rintro ⟨_, _⟩
    let C : ℕ → Set (WedgeAt X Y x₀ y₀)
      | 0 => range (inl (x₀ := x₀) (y₀ := y₀))
      | _ + 1 => range (inr (x₀ := x₀) (y₀ := y₀))
    apply countablyMetacompactSpace_of_countable_closed_cover C
    · intro n
      cases n with
      | zero => exact (isClosedEmbedding_inl (x₀ := x₀) hy₀).isClosed_range
      | succ _ => exact (isClosedEmbedding_inr (y₀ := y₀) hx₀).isClosed_range
    · apply eq_univ_of_forall
      intro z
      have hz : z ∈ range (inl (x₀ := x₀) (y₀ := y₀)) ∪ range inr :=
        range_inl_union_range_inr.symm ▸ trivial
      rcases hz with h | h
      · exact mem_iUnion.mpr ⟨0, h⟩
      · exact mem_iUnion.mpr ⟨1, h⟩
    · intro n
      cases n with
      | zero =>
        exact (Homeomorph.countablyMetacompactSpace_iff
          (isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.toHomeomorph).mp inferInstance
      | succ _ =>
        exact (Homeomorph.countablyMetacompactSpace_iff
          (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.toHomeomorph).mp inferInstance

/-- If `x₀` is not a dispersion point of `X` and `Y` is connected and nontrivial,
then the wedge is not biconnected. -/
theorem not_biconnectedSpace_of_not_dispersion_left
    (hnd : ¬IsTotallyDisconnected ({x₀}ᶜ : Set X))
    [PreconnectedSpace Y] [Nontrivial Y] :
    ¬BiconnectedSpace (WedgeAt X Y x₀ y₀) := by
  intro hb
  unfold IsTotallyDisconnected at hnd
  push Not at hnd
  obtain ⟨C, hCsub, hCc, hCns⟩ := hnd
  have h1 : IsPreconnected (inl (x₀ := x₀) (y₀ := y₀) '' C) :=
    hCc.image _ continuous_inl.continuousOn
  have h2 : IsPreconnected (range (inr (x₀ := x₀) (y₀ := y₀))) :=
    isPreconnected_range continuous_inr
  have hdis : Disjoint (inl (x₀ := x₀) (y₀ := y₀) '' C) (range inr) := by
    rw [disjoint_left]
    rintro _ ⟨x, hxC, rfl⟩ ⟨y, hxy⟩
    exact hCsub hxC (inl_eq_inr_iff.mp hxy.symm).1
  rcases BiconnectedSpace.subsingleton_or_subsingleton h1 h2 hdis with hs1 | hs2
  · obtain ⟨a, ha, b, hb, hab⟩ := hCns
    exact hab (inl_injective (hs1 (mem_image_of_mem inl ha) (mem_image_of_mem inl hb)))
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Y
    exact hab (inr_injective (hs2 ⟨a, rfl⟩ ⟨b, rfl⟩))

/-- If `y₀` is not a dispersion point of `Y` and `X` is connected and nontrivial,
then the wedge is not biconnected. -/
theorem not_biconnectedSpace_of_not_dispersion_right
    (hnd : ¬IsTotallyDisconnected ({y₀}ᶜ : Set Y))
    [PreconnectedSpace X] [Nontrivial X] :
    ¬BiconnectedSpace (WedgeAt X Y x₀ y₀) := by
  intro hb
  have : BiconnectedSpace (WedgeAt Y X y₀ x₀) :=
    (Homeomorph.biconnectedSpace_iff swapHomeomorph).mp hb
  exact not_biconnectedSpace_of_not_dispersion_left hnd this

/-- If both basepoints are closed dispersion points of connected spaces, then `glue` is a
dispersion point of the wedge. -/
theorem hasDispersionPoint_of_dispersion
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y))
    [PreconnectedSpace X] [PreconnectedSpace Y]
    (hdx : IsTotallyDisconnected ({x₀}ᶜ : Set X))
    (hdy : IsTotallyDisconnected ({y₀}ᶜ : Set Y)) :
    HasDispersionPoint (WedgeAt X Y x₀ y₀) := by
  have : PreconnectedSpace (WedgeAt X Y x₀ y₀) :=
    preconnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩
  refine ⟨glue, ?_⟩
  intro C hCsub hCc
  have hL_open : IsOpen (inl (x₀ := x₀) (y₀ := y₀) '' ({x₀}ᶜ : Set X)) :=
    isOpen_image_inl_of_notMem hx₀.isOpen_compl (by simp)
  have hR_open : IsOpen (inr (x₀ := x₀) (y₀ := y₀) '' ({y₀}ᶜ : Set Y)) :=
    isOpen_image_inr_of_notMem hy₀.isOpen_compl (by simp)
  have hCcov : C ⊆ inl '' ({x₀}ᶜ : Set X) ∪ inr '' ({y₀}ᶜ : Set Y) := by
    intro z hz
    cases z with
    | glue => exact False.elim (hCsub hz rfl)
    | left x => exact Or.inl ⟨x.val, x.property, inl_of_ne x.property⟩
    | right y => exact Or.inr ⟨y.val, y.property, inr_of_ne y.property⟩
  have hdis : Disjoint (inl (x₀ := x₀) (y₀ := y₀) '' ({x₀}ᶜ : Set X)) (inr '' ({y₀}ᶜ : Set Y)) := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, _, hxy⟩
    exact hx (inl_eq_inr_iff.mp hxy.symm).1
  -- Since `C` is preconnected and covered by disjoint open sets `L` and `R`, `C ⊆ L` or `C ⊆ R`.
  have hside : C ⊆ inl '' ({x₀}ᶜ : Set X) ∨ C ⊆ inr '' ({y₀}ᶜ : Set Y) := by
    by_contra h
    push Not at h
    obtain ⟨a, haC, haL⟩ := not_subset.mp h.1
    obtain ⟨b, hbC, hbR⟩ := not_subset.mp h.2
    have haR : a ∈ inr '' ({y₀}ᶜ : Set Y) := (hCcov haC).resolve_left haL
    have hbL : b ∈ inl '' ({x₀}ᶜ : Set X) := (hCcov hbC).resolve_right hbR
    obtain ⟨w, _, hwL, hwR⟩ := hCc _ _ hL_open hR_open hCcov ⟨b, hbC, hbL⟩ ⟨a, haC, haR⟩
    exact disjoint_left.mp hdis hwL hwR
  rcases hside with hCL | hCR
  · intro a ha b hb
    obtain ⟨xa, hxa, rfl⟩ := hCL ha
    obtain ⟨xb, hxb, rfl⟩ := hCL hb
    have himg : retractLeft '' C ⊆ ({x₀}ᶜ : Set X) := by
      rintro _ ⟨z, hzC, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hCL hzC
      simpa using hx
    have heq := hdx _ himg (hCc.image _ continuous_retractLeft.continuousOn)
      ⟨inl xa, ha, retractLeft_inl xa⟩ ⟨inl xb, hb, retractLeft_inl xb⟩
    exact congrArg inl heq
  · intro a ha b hb
    obtain ⟨ya, hya, rfl⟩ := hCR ha
    obtain ⟨yb, hyb, rfl⟩ := hCR hb
    have himg : retractRight '' C ⊆ ({y₀}ᶜ : Set Y) := by
      rintro _ ⟨z, hzC, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hCR hzC
      simpa using hy
    have heq := hdy _ himg (hCc.image _ continuous_retractRight.continuousOn)
      ⟨inr ya, ha, retractRight_inr ya⟩ ⟨inr yb, hb, retractRight_inr yb⟩
    exact congrArg inr heq

/-! ### Hyperconnectedness, ultraconnectedness, total separation, zero-dimensionality,
discreteness, metrizability, and complete metrizability -/

/-- The wedge of two nontrivial spaces at closed points is never hyperconnected. -/
theorem not_preirreducibleSpace
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y))
    [Nontrivial X] [Nontrivial Y] :
    ¬PreirreducibleSpace (WedgeAt X Y x₀ y₀) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne x₀
  obtain ⟨y, hy⟩ := exists_ne y₀
  have h1 : IsOpen (inl (x₀ := x₀) (y₀ := y₀) '' ({x₀}ᶜ : Set X)) :=
    isOpen_image_inl_of_notMem hx₀.isOpen_compl (by simp)
  have h2 : IsOpen (inr (x₀ := x₀) (y₀ := y₀) '' ({y₀}ᶜ : Set Y)) :=
    isOpen_image_inr_of_notMem hy₀.isOpen_compl (by simp)
  obtain ⟨z, -, ⟨x', hx', rfl⟩, ⟨y', _, hxy⟩⟩ :=
    h.isPreirreducible_univ _ _ h1 h2 ⟨inl x, trivial, ⟨x, hx, rfl⟩⟩
      ⟨inr y, trivial, ⟨y, hy, rfl⟩⟩
  exact hx' (inl_eq_inr_iff.mp hxy.symm).1

/-- A wedge at closed points is ultraconnected if and only if both summands are. -/
theorem ultraconnectedSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    UltraconnectedSpace (WedgeAt X Y x₀ y₀) ↔
      UltraconnectedSpace X ∧ UltraconnectedSpace Y := by
  constructor
  · intro _
    have hX : UltraconnectedSpace X := ⟨fun a b ↦ by
      obtain ⟨z, hza, hzb⟩ := UltraconnectedSpace.closure_inter_closure_nonempty
        (inl (x₀ := x₀) (y₀ := y₀) a) (inl b)
      refine ⟨retractLeft z, ?_, ?_⟩
      · have h1 := mem_closure_image continuous_retractLeft.continuousAt hza
        simpa [image_singleton, retractLeft_inl] using h1
      · have h2 := mem_closure_image continuous_retractLeft.continuousAt hzb
        simpa [image_singleton, retractLeft_inl] using h2⟩
    have hY : UltraconnectedSpace Y := ⟨fun a b ↦ by
      obtain ⟨z, hza, hzb⟩ := UltraconnectedSpace.closure_inter_closure_nonempty
        (inr (x₀ := x₀) (y₀ := y₀) a) (inr b)
      refine ⟨retractRight z, ?_, ?_⟩
      · have h1 := mem_closure_image continuous_retractRight.continuousAt hza
        simpa [image_singleton, retractRight_inr] using h1
      · have h2 := mem_closure_image continuous_retractRight.continuousAt hzb
        simpa [image_singleton, retractRight_inr] using h2⟩
    exact ⟨hX, hY⟩
  · rintro ⟨_, _⟩
    have hglue : ∀ z : WedgeAt X Y x₀ y₀, glue ∈ closure ({z} : Set (WedgeAt X Y x₀ y₀)) := by
      intro z
      cases z with
      | glue => exact subset_closure rfl
      | left x =>
        obtain ⟨u, hux, hux₀⟩ := UltraconnectedSpace.closure_inter_closure_nonempty x.val x₀
        rw [hx₀.closure_eq, mem_singleton_iff] at hux₀
        subst u
        have h1 := mem_closure_image (continuous_inl (x₀ := x₀) (y₀ := y₀)).continuousAt hux
        simpa [image_singleton, inl_of_ne x.property] using h1
      | right y =>
        obtain ⟨v, hvy, hvy₀⟩ := UltraconnectedSpace.closure_inter_closure_nonempty y.val y₀
        rw [hy₀.closure_eq, mem_singleton_iff] at hvy₀
        subst v
        have h1 := mem_closure_image (continuous_inr (x₀ := x₀) (y₀ := y₀)).continuousAt hvy
        simpa [image_singleton, inr_of_ne y.property] using h1
    exact ⟨fun a b ↦ ⟨glue, hglue a, hglue b⟩⟩

/-- A wedge at closed points is totally separated if and only if both summands are. -/
theorem totallySeparatedSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    TotallySeparatedSpace (WedgeAt X Y x₀ y₀) ↔
      TotallySeparatedSpace X ∧ TotallySeparatedSpace Y := by
  constructor
  · intro _
    exact ⟨totallySeparatedSpace_of_injective (continuous_inl (x₀ := x₀) (y₀ := y₀)) inl_injective,
      totallySeparatedSpace_of_injective (continuous_inr (x₀ := x₀) (y₀ := y₀)) inr_injective⟩
  · rintro ⟨_, _⟩
    rw [totallySeparatedSpace_iff_exists_isClopen]
    have sep_left_glue : ∀ x : {x : X // x ≠ x₀},
        ∃ U : Set (WedgeAt X Y x₀ y₀), IsClopen U ∧ left x ∈ U ∧ glue ∉ U := by
      intro x
      obtain ⟨U, hU, hxU, hx₀U⟩ := exists_isClopen_of_totally_separated x.property
      refine ⟨inl '' U, ⟨isClosed_image_inl hy₀ hU.isClosed,
        isOpen_image_inl_of_notMem hU.isOpen hx₀U⟩,
        ⟨x.val, hxU, inl_of_ne x.property⟩, ?_⟩
      rintro ⟨u, hu, heq⟩
      exact hx₀U ((inl_injective (heq.trans inl_base.symm)) ▸ hu)
    have sep_right_glue : ∀ y : {y : Y // y ≠ y₀},
        ∃ U : Set (WedgeAt X Y x₀ y₀), IsClopen U ∧ right y ∈ U ∧ glue ∉ U := by
      intro y
      obtain ⟨V, hV, hyV, hy₀V⟩ := exists_isClopen_of_totally_separated y.property
      refine ⟨inr '' V, ⟨isClosed_image_inr hx₀ hV.isClosed,
        isOpen_image_inr_of_notMem hV.isOpen hy₀V⟩,
        ⟨y.val, hyV, inr_of_ne y.property⟩, ?_⟩
      rintro ⟨v, hv, heq⟩
      exact hy₀V ((inr_injective (heq.trans inr_base.symm)) ▸ hv)
    intro a b hab
    cases a with
    | glue =>
      cases b with
      | glue => exact False.elim (hab rfl)
      | left x =>
        obtain ⟨U, hU, hxU, hgU⟩ := sep_left_glue x
        exact ⟨Uᶜ, hU.compl, hgU, not_not.mpr hxU⟩
      | right y =>
        obtain ⟨U, hU, hyU, hgU⟩ := sep_right_glue y
        exact ⟨Uᶜ, hU.compl, hgU, not_not.mpr hyU⟩
    | left x =>
      cases b with
      | glue => exact sep_left_glue x
      | left x' =>
        have hne : x.val ≠ x'.val := fun e ↦ hab (congrArg left (Subtype.ext e))
        obtain ⟨U, hU, hxU, hx'U⟩ := exists_isClopen_of_totally_separated hne
        by_cases hx₀U : x₀ ∈ U
        · refine ⟨inl '' U ∪ inr '' univ,
            ⟨(isClosed_image_inl hy₀ hU.isClosed).union (isClosed_image_inr hx₀ isClosed_univ),
             isOpen_union_image hU.isOpen isOpen_univ hx₀U trivial⟩,
            Or.inl ⟨x.val, hxU, inl_of_ne x.property⟩, ?_⟩
          rintro (⟨u, hu, heq⟩ | ⟨v, _, heq⟩)
          · exact hx'U ((inl_injective (heq.trans (inl_of_ne x'.property).symm)) ▸ hu)
          · exact x'.property (inl_eq_inr_iff.mp ((inl_of_ne x'.property).trans heq.symm)).1
        · refine ⟨inl '' U, ⟨isClosed_image_inl hy₀ hU.isClosed,
            isOpen_image_inl_of_notMem hU.isOpen hx₀U⟩,
            ⟨x.val, hxU, inl_of_ne x.property⟩, ?_⟩
          rintro ⟨u, hu, heq⟩
          exact hx'U ((inl_injective (heq.trans (inl_of_ne x'.property).symm)) ▸ hu)
      | right y =>
        obtain ⟨U, hU, hxU, hx₀U⟩ := exists_isClopen_of_totally_separated x.property
        refine ⟨inl '' U, ⟨isClosed_image_inl hy₀ hU.isClosed,
          isOpen_image_inl_of_notMem hU.isOpen hx₀U⟩,
          ⟨x.val, hxU, inl_of_ne x.property⟩, ?_⟩
        rintro ⟨u, _, heq⟩
        exact y.property (inl_eq_inr_iff.mp (heq.trans (inr_of_ne y.property).symm)).2
    | right y =>
      cases b with
      | glue => exact sep_right_glue y
      | left x =>
        obtain ⟨V, hV, hyV, hy₀V⟩ := exists_isClopen_of_totally_separated y.property
        refine ⟨inr '' V, ⟨isClosed_image_inr hx₀ hV.isClosed,
          isOpen_image_inr_of_notMem hV.isOpen hy₀V⟩,
          ⟨y.val, hyV, inr_of_ne y.property⟩, ?_⟩
        rintro ⟨v, _, heq⟩
        exact x.property (inl_eq_inr_iff.mp ((inl_of_ne x.property).trans heq.symm)).1
      | right y' =>
        have hne : y.val ≠ y'.val := fun e ↦ hab (congrArg right (Subtype.ext e))
        obtain ⟨V, hV, hyV, hy'V⟩ := exists_isClopen_of_totally_separated hne
        by_cases hy₀V : y₀ ∈ V
        · refine ⟨inl '' univ ∪ inr '' V,
            ⟨(isClosed_image_inl hy₀ isClosed_univ).union (isClosed_image_inr hx₀ hV.isClosed),
             isOpen_union_image isOpen_univ hV.isOpen trivial hy₀V⟩,
            Or.inr ⟨y.val, hyV, inr_of_ne y.property⟩, ?_⟩
          rintro (⟨u, _, heq⟩ | ⟨v, hv, heq⟩)
          · exact y'.property (inl_eq_inr_iff.mp (heq.trans (inr_of_ne y'.property).symm)).2
          · exact hy'V ((inr_injective (heq.trans (inr_of_ne y'.property).symm)) ▸ hv)
        · refine ⟨inr '' V, ⟨isClosed_image_inr hx₀ hV.isClosed,
            isOpen_image_inr_of_notMem hV.isOpen hy₀V⟩,
            ⟨y.val, hyV, inr_of_ne y.property⟩, ?_⟩
          rintro ⟨v, hv, heq⟩
          exact hy'V ((inr_injective (heq.trans (inr_of_ne y'.property).symm)) ▸ hv)

/-- A wedge at closed points is zero-dimensional if and only if both summands are. -/
theorem zeroDimensionalSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    ZeroDimensionalSpace (WedgeAt X Y x₀ y₀) ↔
      ZeroDimensionalSpace X ∧ ZeroDimensionalSpace Y := by
  constructor
  · intro _
    exact ⟨zeroDimensionalSpace_of_isInducing (isClosedEmbedding_inl (x₀ := x₀) hy₀).isInducing,
      zeroDimensionalSpace_of_isInducing (isClosedEmbedding_inr (y₀ := y₀) hx₀).isInducing⟩
  · rintro ⟨_, _⟩
    refine .of_isTopologicalBasis (u := {W | IsClopen W}) (fun _ h ↦ h) ?_
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) ?_
    intro z W hz hW
    cases z with
    | glue =>
      obtain ⟨U, hUc, hx₀U, hUW⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
        (show x₀ ∈ inl (x₀ := x₀) (y₀ := y₀) ⁻¹' W by simpa using hz) hW.1
      obtain ⟨V, hVc, hy₀V, hVW⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
        (show y₀ ∈ inr (x₀ := x₀) (y₀ := y₀) ⁻¹' W by simpa using hz) hW.2
      refine ⟨inl '' U ∪ inr '' V,
        ⟨(isClosed_image_inl hy₀ hUc.isClosed).union (isClosed_image_inr hx₀ hVc.isClosed),
         isOpen_union_image hUc.isOpen hVc.isOpen hx₀U hy₀V⟩,
        Or.inl ⟨x₀, hx₀U, inl_base⟩,
        union_subset (image_subset_iff.mpr hUW) (image_subset_iff.mpr hVW)⟩
    | left x =>
      have hO : IsOpen (inl ⁻¹' W \ {x₀}) := hW.1.sdiff hx₀
      have hxO : x.val ∈ inl ⁻¹' W \ {x₀} :=
        ⟨by simpa [inl_of_ne x.property] using hz, x.property⟩
      obtain ⟨U, hUc, hxU, hUO⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open hxO hO
      have hx₀_notU : x₀ ∉ U := fun h ↦ (hUO h).2 rfl
      refine ⟨inl '' U, ⟨isClosed_image_inl hy₀ hUc.isClosed,
        isOpen_image_inl_of_notMem hUc.isOpen hx₀_notU⟩,
        ⟨x.val, hxU, inl_of_ne x.property⟩, image_subset_iff.mpr (hUO.trans sdiff_subset)⟩
    | right y =>
      have hO : IsOpen (inr ⁻¹' W \ {y₀}) := hW.2.sdiff hy₀
      have hyO : y.val ∈ inr ⁻¹' W \ {y₀} :=
        ⟨by simpa [inr_of_ne y.property] using hz, y.property⟩
      obtain ⟨V, hVc, hyV, hVO⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open hyO hO
      have hy₀_notV : y₀ ∉ V := fun h ↦ (hVO h).2 rfl
      refine ⟨inr '' V, ⟨isClosed_image_inr hx₀ hVc.isClosed,
        isOpen_image_inr_of_notMem hVc.isOpen hy₀_notV⟩,
        ⟨y.val, hyV, inr_of_ne y.property⟩, image_subset_iff.mpr (hVO.trans sdiff_subset)⟩

/-- A wedge at closed points is discrete if and only if both summands are. -/
theorem discreteTopology_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    DiscreteTopology (WedgeAt X Y x₀ y₀) ↔ DiscreteTopology X ∧ DiscreteTopology Y := by
  constructor
  · intro _
    exact ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.discreteTopology,
      (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.discreteTopology⟩
  · rintro ⟨_, _⟩
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    exact ⟨isOpen_discrete _, isOpen_discrete _⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The wedge distance induced by metrics on `X` and `Y`. -/
private def wedgeDist [MetricSpace X] [MetricSpace Y] :
    WedgeAt X Y x₀ y₀ → WedgeAt X Y x₀ y₀ → ℝ
  | glue, glue => 0
  | glue, left x => dist x₀ x.val
  | glue, right y => dist y₀ y.val
  | left x, glue => dist x.val x₀
  | left x, left x' => dist x.val x'.val
  | left x, right y => dist x.val x₀ + dist y₀ y.val
  | right y, glue => dist y.val y₀
  | right y, left x => dist y.val y₀ + dist x₀ x.val
  | right y, right y' => dist y.val y'.val

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem wedgeDist_inl_inl [MetricSpace X] [MetricSpace Y] (a b : X) :
    wedgeDist (inl (x₀ := x₀) (y₀ := y₀) a) (inl b) = dist a b := by
  by_cases ha : a = x₀ <;> by_cases hb : b = x₀
  · subst ha; subst hb; simp [wedgeDist]
  · subst ha; simp [inl_of_ne hb, wedgeDist]
  · subst hb; simp [inl_of_ne ha, wedgeDist]
  · simp [inl_of_ne ha, inl_of_ne hb, wedgeDist]

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem wedgeDist_inr_inr [MetricSpace X] [MetricSpace Y] (a b : Y) :
    wedgeDist (inr (x₀ := x₀) (y₀ := y₀) a) (inr b) = dist a b := by
  by_cases ha : a = y₀ <;> by_cases hb : b = y₀
  · subst ha; subst hb; simp [wedgeDist]
  · subst ha; simp [inr_of_ne hb, wedgeDist]
  · subst hb; simp [inr_of_ne ha, wedgeDist]
  · simp [inr_of_ne ha, inr_of_ne hb, wedgeDist]

/-- A wedge at closed points is metrizable if and only if both summands are. -/
theorem metrizableSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    TopologicalSpace.MetrizableSpace (WedgeAt X Y x₀ y₀) ↔
      TopologicalSpace.MetrizableSpace X ∧ TopologicalSpace.MetrizableSpace Y := by
  constructor
  · intro _
    exact ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.metrizableSpace,
      (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.metrizableSpace⟩
  · rintro ⟨_, _⟩
    let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
    let m : MetricSpace (WedgeAt X Y x₀ y₀) :=
      { dist := wedgeDist (x₀ := x₀) (y₀ := y₀)
        dist_self := fun a ↦ by cases a <;> simp [wedgeDist]
        dist_comm := fun a b ↦ by
          cases a <;> cases b <;> simp [wedgeDist, dist_comm, add_comm]
        dist_triangle := fun a b c ↦ by
          cases a with
          | glue =>
            cases b with
            | glue => cases c <;> simp [wedgeDist]
            | left x =>
              cases c with
              | glue => simp only [wedgeDist]; positivity
              | left x' => simpa [wedgeDist] using dist_triangle x₀ x.val x'.val
              | right y =>
                simp only [wedgeDist]
                linarith [dist_nonneg (x := x₀) (y := x.val),
                  dist_nonneg (x := x.val) (y := x₀)]
            | right y =>
              cases c with
              | glue => simp only [wedgeDist]; positivity
              | left x =>
                simp only [wedgeDist]
                linarith [dist_nonneg (x := y₀) (y := y.val),
                  dist_nonneg (x := y.val) (y := y₀)]
              | right y' => simpa [wedgeDist] using dist_triangle y₀ y.val y'.val
          | left x =>
            cases b with
            | glue =>
              cases c with
              | glue => simp [wedgeDist]
              | left x' => simpa [wedgeDist] using dist_triangle x.val x₀ x'.val
              | right y => simp [wedgeDist]
            | left x' =>
              cases c with
              | glue => simpa [wedgeDist] using dist_triangle x.val x'.val x₀
              | left x'' => simpa [wedgeDist] using dist_triangle x.val x'.val x''.val
              | right y =>
                simp only [wedgeDist]
                linarith [dist_triangle x.val x'.val x₀]
            | right y =>
              cases c with
              | glue =>
                simp only [wedgeDist]
                linarith [dist_nonneg (x := y₀) (y := y.val), dist_comm y.val y₀]
              | left x' =>
                simp only [wedgeDist]
                linarith [dist_triangle x.val x₀ x'.val, dist_nonneg (x := y₀) (y := y.val),
                  dist_comm y.val y₀]
              | right y' =>
                simp only [wedgeDist]
                linarith [dist_triangle y₀ y.val y'.val]
          | right y =>
            cases b with
            | glue =>
              cases c with
              | glue => simp [wedgeDist]
              | left x => simp [wedgeDist]
              | right y' => simpa [wedgeDist] using dist_triangle y.val y₀ y'.val
            | left x =>
              cases c with
              | glue =>
                simp only [wedgeDist]
                linarith [dist_nonneg (x := x₀) (y := x.val), dist_comm x.val x₀]
              | left x' =>
                simp only [wedgeDist]
                linarith [dist_triangle x₀ x.val x'.val]
              | right y' =>
                simp only [wedgeDist]
                linarith [dist_triangle y.val y₀ y'.val, dist_nonneg (x := x₀) (y := x.val),
                  dist_comm x.val x₀]
            | right y' =>
              cases c with
              | glue => simpa [wedgeDist] using dist_triangle y.val y'.val y₀
              | left x =>
                simp only [wedgeDist]
                linarith [dist_triangle y.val y'.val y₀]
              | right y'' => simpa [wedgeDist] using dist_triangle y.val y'.val y''.val
        eq_of_dist_eq_zero := fun {a b} h ↦ by
          cases a with
          | glue =>
            cases b with
            | glue => rfl
            | left x => exact False.elim (x.property (dist_eq_zero.mp h).symm)
            | right y => exact False.elim (y.property (dist_eq_zero.mp h).symm)
          | left x =>
            cases b with
            | glue => exact False.elim (x.property (dist_eq_zero.mp h))
            | left x' => exact congrArg left (Subtype.ext (dist_eq_zero.mp h))
            | right y =>
              have h0 : dist x.val x₀ = 0 := by
                have h1 : 0 ≤ dist x.val x₀ := dist_nonneg
                have h2 : 0 ≤ dist y₀ y.val := dist_nonneg
                change dist x.val x₀ + dist y₀ y.val = 0 at h
                linarith
              exact False.elim (x.property (dist_eq_zero.mp h0))
          | right y =>
            cases b with
            | glue => exact False.elim (y.property (dist_eq_zero.mp h))
            | left x =>
              have h0 : dist y.val y₀ = 0 := by
                have h1 : 0 ≤ dist y.val y₀ := dist_nonneg
                have h2 : 0 ≤ dist x₀ x.val := dist_nonneg
                change dist y.val y₀ + dist x₀ x.val = 0 at h
                linarith
              exact False.elim (y.property (dist_eq_zero.mp h0))
            | right y' => exact congrArg right (Subtype.ext (dist_eq_zero.mp h))
        edist_dist := fun _ _ ↦ rfl }
    have htop : m.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (WedgeAt X Y x₀ y₀)) := by
      ext s
      rw [@Metric.isOpen_iff _ m.toPseudoMetricSpace, isOpen_iff]
      constructor
      · intro hs
        refine ⟨Metric.isOpen_iff.mpr fun x hx ↦ ?_, Metric.isOpen_iff.mpr fun y hy ↦ ?_⟩
        · obtain ⟨ε, hε, hball⟩ := hs (inl x) hx
          refine ⟨ε, hε, fun x' hx' ↦ hball ?_⟩
          change wedgeDist (inl (x₀ := x₀) (y₀ := y₀) x') (inl x) < ε
          rw [wedgeDist_inl_inl]
          exact hx'
        · obtain ⟨ε, hε, hball⟩ := hs (inr y) hy
          refine ⟨ε, hε, fun y' hy' ↦ hball ?_⟩
          change wedgeDist (inr (x₀ := x₀) (y₀ := y₀) y') (inr y) < ε
          rw [wedgeDist_inr_inr]
          exact hy'
      · rintro ⟨h1, h2⟩ z hz
        cases z with
        | glue =>
          obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp h1 x₀ (by simpa using hz)
          obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp h2 y₀ (by simpa using hz)
          refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw ↦ ?_⟩
          cases w with
          | glue => exact hz
          | left x =>
            have hx : dist x.val x₀ < ε₁ := lt_of_lt_of_le hw (min_le_left _ _)
            simpa [inl_of_ne x.property] using hb₁ hx
          | right y =>
            have hy : dist y.val y₀ < ε₂ := lt_of_lt_of_le hw (min_le_right _ _)
            simpa [inr_of_ne y.property] using hb₂ hy
        | left x =>
          obtain ⟨ε₁, hε₁, hb₁⟩ :=
            Metric.isOpen_iff.mp h1 x.val (by simpa [inl_of_ne x.property] using hz)
          have hpos : 0 < dist x.val x₀ := dist_pos.mpr x.property
          refine ⟨min ε₁ (dist x.val x₀), lt_min hε₁ hpos, fun w hw ↦ ?_⟩
          cases w with
          | glue =>
            have : dist x₀ x.val < dist x.val x₀ := lt_of_lt_of_le hw (min_le_right _ _)
            rw [dist_comm] at this
            exact False.elim (lt_irrefl _ this)
          | left x' =>
            have hx' : dist x'.val x.val < ε₁ := lt_of_lt_of_le hw (min_le_left _ _)
            simpa [inl_of_ne x'.property] using hb₁ hx'
          | right y =>
            have hlt : dist y.val y₀ + dist x₀ x.val < dist x.val x₀ :=
              lt_of_lt_of_le hw (min_le_right _ _)
            have hnn : 0 ≤ dist y.val y₀ := dist_nonneg
            rw [dist_comm x₀ x.val] at hlt
            linarith
        | right y =>
          obtain ⟨ε₂, hε₂, hb₂⟩ :=
            Metric.isOpen_iff.mp h2 y.val (by simpa [inr_of_ne y.property] using hz)
          have hpos : 0 < dist y.val y₀ := dist_pos.mpr y.property
          refine ⟨min ε₂ (dist y.val y₀), lt_min hε₂ hpos, fun w hw ↦ ?_⟩
          cases w with
          | glue =>
            have : dist y₀ y.val < dist y.val y₀ := lt_of_lt_of_le hw (min_le_right _ _)
            rw [dist_comm] at this
            exact False.elim (lt_irrefl _ this)
          | left x =>
            have hlt : dist x.val x₀ + dist y₀ y.val < dist y.val y₀ :=
              lt_of_lt_of_le hw (min_le_right _ _)
            have hnn : 0 ≤ dist x.val x₀ := dist_nonneg
            rw [dist_comm y₀ y.val] at hlt
            linarith
          | right y' =>
            have hy' : dist y'.val y.val < ε₂ := lt_of_lt_of_le hw (min_le_left _ _)
            simpa [inr_of_ne y'.property] using hb₂ hy'
    have hmet : @TopologicalSpace.MetrizableSpace (WedgeAt X Y x₀ y₀)
        m.toUniformSpace.toTopologicalSpace :=
      let := m
      inferInstance
    exact @Eq.subst (TopologicalSpace (WedgeAt X Y x₀ y₀))
      (fun t ↦ @TopologicalSpace.MetrizableSpace (WedgeAt X Y x₀ y₀) t) _ _ htop hmet

/-- A wedge at closed points is completely metrizable if and only if both summands are. -/
theorem isCompletelyMetrizableSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    TopologicalSpace.IsCompletelyMetrizableSpace (WedgeAt X Y x₀ y₀) ↔
      TopologicalSpace.IsCompletelyMetrizableSpace X ∧
        TopologicalSpace.IsCompletelyMetrizableSpace Y := by
  constructor
  · intro _
    exact ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).IsCompletelyMetrizableSpace,
      (isClosedEmbedding_inr (y₀ := y₀) hx₀).IsCompletelyMetrizableSpace⟩
  · rintro ⟨_, _⟩
    have : TopologicalSpace.MetrizableSpace (WedgeAt X Y x₀ y₀) :=
      (metrizableSpace_iff hx₀ hy₀).mpr ⟨inferInstance, inferInstance⟩
    have : TopologicalSpace.IsCompletelyMetrizableSpace
        (range (inl (x₀ := x₀) (y₀ := y₀))) :=
      (Homeomorph.isCompletelyMetrizableSpace_iff
        (isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.toHomeomorph).mp inferInstance
    have : TopologicalSpace.IsCompletelyMetrizableSpace
        (range (inr (x₀ := x₀) (y₀ := y₀))) :=
      (Homeomorph.isCompletelyMetrizableSpace_iff
        (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.toHomeomorph).mp inferInstance
    exact isCompletelyMetrizableSpace_of_union_eq_univ range_inl_union_range_inr

end WedgeAt
end TopologyByExample
