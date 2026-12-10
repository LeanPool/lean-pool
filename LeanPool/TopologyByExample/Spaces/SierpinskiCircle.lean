/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Compactness.Compact
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# The Sierpiński circle

`TopologyByExample.SierpinskiCircle` is the unit circle `Circle` with the point `-1 : Circle`
blown up into a Sierpiński pair `{dup, of (-1)}`: `dup` is a closed point whose every open
neighbourhood also contains `of (-1)`, while `of : Circle → SierpinskiCircle` is an open
embedding onto `{dup}ᶜ`.

This gives a compact, T₀, non-T₁, completely normal, arc-connected, locally path-connected space
that is not locally arc connected and not strongly connected, and has a closed point.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace unitInterval
open scoped Real

namespace TopologyByExample

/-- The unit circle with `-1` blown up into a Sierpiński pair `{dup, of (-1)}`. -/
inductive SierpinskiCircle : Type where
  /-- The closed duplicate of `-1`. -/
  | dup : SierpinskiCircle
  /-- A point of the open copy of `Circle`. -/
  | of (z : Circle) : SierpinskiCircle

namespace SierpinskiCircle

/-- Retraction collapsing `{dup, of (-1)}` onto `-1 : Circle`. -/
def retract : SierpinskiCircle → Circle
  | dup => -1
  | of z => z

@[simp] theorem retract_dup : retract dup = -1 := rfl
@[simp] theorem retract_of (z : Circle) : retract (of z) = z := rfl

/-- `of : Circle → SierpinskiCircle` is injective. -/
theorem of_injective : Function.Injective of := fun _ _ h ↦ of.inj h

/-- `dup` is not in the range of `of`. -/
theorem dup_ne_of (z : Circle) : dup ≠ of z := fun h ↦ by cases h

/-- If `retract w ≠ -1`, then `w = of (retract w)`. -/
theorem eq_of_retract_ne {w : SierpinskiCircle} (hw : retract w ≠ -1) :
    w = of (retract w) := by
  cases w with
  | dup => exact (hw rfl).elim
  | of z => rfl

/-- `SierpinskiCircle` is nonempty. -/
instance nonempty : Nonempty SierpinskiCircle := ⟨dup⟩

/-- `SierpinskiCircle` is nontrivial. -/
instance nontrivial : Nontrivial SierpinskiCircle := ⟨⟨dup, of (-1), dup_ne_of (-1)⟩⟩

/-- Open-set predicate on `SierpinskiCircle`: `of ⁻¹' U` is open in `Circle`, and whenever
`dup ∈ U` we also have `of (-1) ∈ U`. -/
def IsOpenSet (U : Set SierpinskiCircle) : Prop :=
  IsOpen (of ⁻¹' U) ∧ (dup ∈ U → of (-1) ∈ U)

instance instTopologicalSpace : TopologicalSpace SierpinskiCircle where
  IsOpen := IsOpenSet
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ trivial⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun ⟨h1, h2⟩ ↦ ⟨hU.2 h1, hV.2 h2⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · obtain ⟨U, hU, hd⟩ := mem_sUnion.1 h
      exact mem_sUnion.2 ⟨U, hU, (hS U hU).2 hd⟩

/-- Characterisation of open sets in `SierpinskiCircle`. -/
theorem isOpen_iff {U : Set SierpinskiCircle} : IsOpen U ↔ IsOpenSet U := Iff.rfl

/-- `retract : SierpinskiCircle → Circle` is continuous. -/
theorem continuous_retract : Continuous retract :=
  continuous_def.2 fun _ hW ↦ ⟨hW, fun h ↦ h⟩

/-- `of : Circle → SierpinskiCircle` is continuous. -/
theorem continuous_of : Continuous of :=
  continuous_def.2 fun _ hU ↦ hU.1

/-- `of : Circle → SierpinskiCircle` is an open embedding. -/
theorem isOpenEmbedding_of : IsOpenEmbedding of := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of of_injective fun V hV ↦ ?_
  refine ⟨?_, fun h ↦ ?_⟩
  · rwa [preimage_image_eq V of_injective]
  · obtain ⟨z, _, hz⟩ := h
    exact (dup_ne_of z hz.symm).elim

/-- `{dup}` is closed in `SierpinskiCircle`. -/
theorem isClosed_singleton_dup : IsClosed ({dup} : Set SierpinskiCircle) := by
  rw [← isOpen_compl_iff]
  refine ⟨?_, fun h ↦ (h rfl).elim⟩
  have hpre : of ⁻¹' ({dup}ᶜ : Set SierpinskiCircle) = univ := by
    ext z
    simp
  rw [hpre]
  exact isOpen_univ

/-- `SierpinskiCircle` has a closed point, namely `dup`. -/
instance hasClosedPoint : HasClosedPoint SierpinskiCircle :=
  ⟨dup, isClosed_singleton_dup⟩

/-- `dup` lies in the closure of `{of (-1)}`. -/
theorem specializes_of_neg_one_dup : (of (-1) : SierpinskiCircle) ⤳ dup := by
  rw [specializes_iff_forall_open]
  intro U hU hd
  exact hU.2 hd

/-- `SierpinskiCircle` is `T₀`. -/
instance t0Space : T0Space SierpinskiCircle := by
  refine ⟨fun w₁ w₂ h ↦ ?_⟩
  cases w₁ with
  | dup =>
    cases w₂ with
    | dup => rfl
    | of z =>
      have hopen : IsOpen ({dup}ᶜ : Set SierpinskiCircle) := isClosed_singleton_dup.isOpen_compl
      have hd : dup ∈ ({dup}ᶜ : Set SierpinskiCircle) :=
        (h.mem_open_iff hopen).2 (dup_ne_of z).symm
      exact (hd rfl).elim
  | of z₁ =>
    cases w₂ with
    | dup =>
      have hopen : IsOpen ({dup}ᶜ : Set SierpinskiCircle) := isClosed_singleton_dup.isOpen_compl
      have hd : dup ∈ ({dup}ᶜ : Set SierpinskiCircle) :=
        (h.mem_open_iff hopen).1 (dup_ne_of z₁).symm
      exact (hd rfl).elim
    | of z₂ =>
      have hz : Inseparable z₁ z₂ :=
        (isOpenEmbedding_of.isEmbedding.isInducing.inseparable_iff).1 h
      exact congrArg of hz.eq

/-- `SierpinskiCircle` is not `T₁`. -/
theorem not_t1Space : ¬T1Space SierpinskiCircle := fun _ ↦
  (dup_ne_of (-1)) specializes_of_neg_one_dup.eq.symm

/-- `SierpinskiCircle` is compact. -/
instance compactSpace : CompactSpace SierpinskiCircle := by
  refine isCompact_univ_iff.1 (isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_)
  have hcovC : (univ : Set Circle) ⊆ ⋃ i, of ⁻¹' (U i) := fun z _ ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ (of z)))
    exact mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ of ⁻¹' (U i))
    (fun i ↦ (hU i).1) hcovC
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov (mem_univ dup))
  classical
  refine ⟨insert i₀ t, fun w _ ↦ ?_⟩
  cases w with
  | dup =>
    exact mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self i₀ t, hi₀⟩
  | of z =>
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_of_mem hi, hz⟩

/-- Helper for complete normality when `dup ∈ A` and `A, B` are separated. -/
private theorem separatedNhds_of_mem_dup {A B : Set SierpinskiCircle}
    (hdA : dup ∈ A) (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) :
    Disjoint (𝓝ˢ A) (𝓝ˢ B) := by
  have hdB : dup ∉ B := fun h ↦ disjoint_left.1 hAB (subset_closure hdA) h
  have hm1B : of (-1) ∉ B := fun h ↦
    disjoint_left.1 hBA hdA
      (closure_mono (singleton_subset_iff.2 h) specializes_of_neg_one_dup.mem_closure)
  have hBsub : ∀ w ∈ B, retract w ≠ -1 := fun w hw ↦ by
    cases w with
    | dup => exact (hdB hw).elim
    | of z =>
      intro hz
      exact hm1B (hz ▸ hw)
  have hsep1 : Disjoint (closure (retract '' A)) (retract '' B) := by
    rw [disjoint_left]
    rintro z hzA ⟨w, hwB, rfl⟩
    have hwne : retract w ≠ -1 := hBsub w hwB
    have hwA : w ∉ closure A := fun h ↦ disjoint_left.1 hAB h hwB
    rw [mem_closure_iff] at hwA
    push Not at hwA
    obtain ⟨W, hW, hwW, hWA⟩ := hwA
    have hopen : IsOpen (of ⁻¹' W \ {-1}) := hW.1.sdiff isClosed_singleton
    have hmem : retract w ∈ of ⁻¹' W \ {-1} := by
      refine ⟨?_, hwne⟩
      change of (retract w) ∈ W
      rwa [← eq_of_retract_ne hwne]
    obtain ⟨u, ⟨huW, hune⟩, ⟨a, haA, rfl⟩⟩ :=
      mem_closure_iff.1 hzA (of ⁻¹' W \ {-1}) hopen hmem
    have haeq : a = of (retract a) := eq_of_retract_ne hune
    exact Set.eq_empty_iff_forall_notMem.1 hWA a ⟨haeq.symm ▸ huW, haA⟩
  have hsep2 : Disjoint (retract '' A) (closure (retract '' B)) := by
    rw [disjoint_left]
    rintro z ⟨a, haA, rfl⟩ hzB
    have haB : a ∉ closure B := fun h ↦ disjoint_left.1 hBA haA h
    rw [mem_closure_iff] at haB
    push Not at haB
    obtain ⟨W, hW, haW, hWB⟩ := haB
    by_cases hane : retract a = -1
    · have hm1W : (-1 : Circle) ∈ of ⁻¹' W := by
        cases a with
        | dup => exact hW.2 haW
        | of z => exact hane ▸ haW
      obtain ⟨u, huW, ⟨b, hbB, rfl⟩⟩ := mem_closure_iff.1 hzB (of ⁻¹' W) hW.1 (hane ▸ hm1W)
      have hbeq : b = of (retract b) := eq_of_retract_ne (hBsub b hbB)
      exact Set.eq_empty_iff_forall_notMem.1 hWB b ⟨hbeq.symm ▸ huW, hbB⟩
    · have hopen : IsOpen (of ⁻¹' W \ {-1}) := hW.1.sdiff isClosed_singleton
      have hmem : retract a ∈ of ⁻¹' W \ {-1} := by
        refine ⟨?_, hane⟩
        change of (retract a) ∈ W
        rwa [← eq_of_retract_ne hane]
      obtain ⟨u, ⟨huW, hune⟩, ⟨b, hbB, rfl⟩⟩ :=
        mem_closure_iff.1 hzB (of ⁻¹' W \ {-1}) hopen hmem
      have hbeq : b = of (retract b) := eq_of_retract_ne hune
      exact Set.eq_empty_iff_forall_notMem.1 hWB b ⟨hbeq.symm ▸ huW, hbB⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal hsep1 hsep2)
  exact separatedNhds_iff_disjoint.1 ⟨retract ⁻¹' U, retract ⁻¹' V,
    hU.preimage continuous_retract, hV.preimage continuous_retract,
    fun a ha ↦ hAU ⟨a, ha, rfl⟩, fun b hb ↦ hBV ⟨b, hb, rfl⟩,
    hUV.preimage retract⟩

/-- `SierpinskiCircle` is completely normal. -/
instance completelyNormalSpace : CompletelyNormalSpace SierpinskiCircle := by
  refine ⟨fun A B hAB hBA ↦ ?_⟩
  by_cases hdA : dup ∈ A
  · exact separatedNhds_of_mem_dup hdA hAB hBA
  · by_cases hdB : dup ∈ B
    · exact (separatedNhds_of_mem_dup hdB hBA.symm hAB.symm).symm
    · have hsep1 : Disjoint (closure (of ⁻¹' A)) (of ⁻¹' B) :=
        (hAB.preimage of).mono_left (continuous_of.closure_preimage_subset A)
      have hsep2 : Disjoint (of ⁻¹' A) (closure (of ⁻¹' B)) :=
        (hBA.preimage of).mono_right (continuous_of.closure_preimage_subset B)
      obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
        separatedNhds_iff_disjoint.2 (completely_normal hsep1 hsep2)
      refine separatedNhds_iff_disjoint.1 ⟨of '' U, of '' V,
        isOpenEmbedding_of.isOpenMap U hU, isOpenEmbedding_of.isOpenMap V hV, ?_, ?_,
        disjoint_image_of_injective of_injective hUV⟩
      · intro a ha
        cases a with
        | dup => exact (hdA ha).elim
        | of z => exact ⟨z, hAU ha, rfl⟩
      · intro b hb
        cases b with
        | dup => exact (hdB hb).elim
        | of z => exact ⟨z, hBV hb, rfl⟩

/-- Helper: `Circle.exp π = -1`. -/
private theorem circle_exp_pi : Circle.exp π = -1 := by
  apply Subtype.ext
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp

/-- Helper: `Circle.exp θ₁ = Circle.exp θ₂` iff `θ₁ - θ₂` is an integer multiple of `2π`. -/
private theorem circle_exp_eq_exp_iff {θ₁ θ₂ : ℝ} :
    Circle.exp θ₁ = Circle.exp θ₂ ↔ ∃ k : ℤ, θ₁ = θ₂ + k * (2 * π) := by
  constructor
  · intro h
    have hc : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
      simpa [Circle.coe_exp] using congrArg (fun z : Circle ↦ (z : ℂ)) h
    rw [Complex.exp_eq_exp_iff_exists_int] at hc
    obtain ⟨k, hk⟩ := hc
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  · rintro ⟨k, rfl⟩
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add]
    have hk : Complex.exp (↑k * (2 * ↑π) * Complex.I) = 1 := by
      rw [show (↑k : ℂ) * (2 * ↑π) * Complex.I = ↑k * (2 * ↑π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hk, mul_one]

/-- Helper: continuous `Circle` path lifted to `SierpinskiCircle` starting at `dup` when
`α 0 = -1` and `α` is injective. -/
private theorem exists_path_from_dup_of_circle (α : unitInterval → Circle) (hα : Continuous α)
    (hα0 : α 0 = -1) (hα_inj : Function.Injective α) :
    ∃ p : Path dup (of (α 1)), Function.Injective p := by
  let g : unitInterval → SierpinskiCircle := fun t ↦ if t.val = 0 then dup else of (α t)
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro W hW
    by_cases hdW : dup ∈ W
    · have hpre : g ⁻¹' W = α ⁻¹' (of ⁻¹' W) := by
        ext t
        simp only [mem_preimage, g]
        split_ifs with h0
        · have ht0 : t = 0 := Subtype.ext h0
          rw [ht0, hα0]
          exact ⟨fun _ ↦ hW.2 hdW, fun _ ↦ hdW⟩
        · rfl
      rw [hpre]
      exact hW.1.preimage hα
    · have hpre : g ⁻¹' W = { t : unitInterval | 0 < t.val } ∩ α ⁻¹' (of ⁻¹' W) := by
        ext t
        simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, g]
        split_ifs with h0
        · exact ⟨fun h ↦ (hdW h).elim, fun ⟨h, _⟩ ↦ (h.ne' h0).elim⟩
        · exact ⟨fun h ↦ ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [hpre]
      exact (isOpen_lt continuous_const continuous_subtype_val).inter (hW.1.preimage hα)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · exact Subtype.ext (h1.trans h2.symm)
    · simp only [g, h1, h2, ↓reduceIte] at h
      exact (dup_ne_of _ h).elim
    · simp only [g, h1, h2, ↓reduceIte] at h
      exact (dup_ne_of _ h.symm).elim
    · simp only [g, h1, h2, ↓reduceIte] at h
      exact hα_inj (of_injective h)
  exact ⟨{ toFun := g
           continuous_toFun := hg_cont
           source' := by simp [g]
           target' := by simp [g] }, hg_inj⟩

/-- Helper: injective path in `SierpinskiCircle` from `dup` to `of (-1)` going around `Circle`. -/
private theorem exists_path_dup_of_neg_one :
    ∃ p : Path dup (of (-1)), Function.Injective p := by
  let α : unitInterval → Circle := fun t ↦ Circle.exp (π + 2 * π * t.val)
  have hα : Continuous α :=
    Circle.exp.continuous.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))
  have hα0 : α 0 = -1 := by
    change Circle.exp (π + 2 * π * 0) = -1
    simpa using circle_exp_pi
  have hα1 : α 1 = -1 := by
    change Circle.exp (π + 2 * π * 1) = -1
    apply Subtype.ext
    rw [Circle.coe_exp, show (π + 2 * π * 1 : ℝ) = π + 2 * π by ring]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_mul_I]
    simp
  let g : unitInterval → SierpinskiCircle := fun t ↦ if t.val = 0 then dup else of (α t)
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro W hW
    by_cases hdW : dup ∈ W
    · have hpre : g ⁻¹' W = α ⁻¹' (of ⁻¹' W) := by
        ext t
        simp only [mem_preimage, g]
        split_ifs with h0
        · have ht0 : t = 0 := Subtype.ext h0
          rw [ht0, hα0]
          exact ⟨fun _ ↦ hW.2 hdW, fun _ ↦ hdW⟩
        · rfl
      rw [hpre]
      exact hW.1.preimage hα
    · have hpre : g ⁻¹' W = { t : unitInterval | 0 < t.val } ∩ α ⁻¹' (of ⁻¹' W) := by
        ext t
        simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, g]
        split_ifs with h0
        · exact ⟨fun h ↦ (hdW h).elim, fun ⟨h, _⟩ ↦ (h.ne' h0).elim⟩
        · exact ⟨fun h ↦ ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [hpre]
      exact (isOpen_lt continuous_const continuous_subtype_val).inter (hW.1.preimage hα)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · exact Subtype.ext (h1.trans h2.symm)
    · simp only [g, h1, h2, ↓reduceIte] at h
      exact (dup_ne_of _ h).elim
    · simp only [g, h1, h2, ↓reduceIte] at h
      exact (dup_ne_of _ h.symm).elim
    · simp only [g, h1, h2, ↓reduceIte] at h
      have hEq : α t₁ = α t₂ := of_injective h
      have h1pos : 0 < t₁.val := lt_of_le_of_ne t₁.property.1 (Ne.symm h1)
      have h2pos : 0 < t₂.val := lt_of_le_of_ne t₂.property.1 (Ne.symm h2)
      have h1mem : π + 2 * π * t₁.val ∈ Set.Ioc π (π + 2 * π) :=
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, t₁.property.2]⟩
      have h2mem : π + 2 * π * t₂.val ∈ Set.Ioc π (π + 2 * π) :=
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, t₂.property.2]⟩
      have harg : π + 2 * π * t₁.val = π + 2 * π * t₂.val := by
        rw [circle_exp_eq_exp_iff] at hEq
        obtain ⟨k, hk⟩ := hEq
        have hk0 : (k : ℝ) = 0 := by
          have hlt1 : (k : ℝ) * (2 * π) < 2 * π := by linarith [h1mem.2, h2mem.1]
          have hlt2 : -(2 * π) < (k : ℝ) * (2 * π) := by linarith [h1mem.1, h2mem.2]
          have h2pi : 0 < 2 * π := by positivity
          have hk1 : (k : ℝ) < 1 := by nlinarith
          have hk2 : (-1 : ℝ) < (k : ℝ) := by nlinarith
          have : k = 0 := by
            have hk1' : k < 1 := by exact_mod_cast hk1
            have hk2' : (-1 : ℤ) < k := by exact_mod_cast hk2
            omega
          exact_mod_cast this
        rw [hk0, zero_mul, add_zero] at hk
        exact hk
      have hpi : 2 * π ≠ 0 := by positivity
      exact Subtype.ext (mul_left_cancel₀ hpi (by linarith))
  exact ⟨{ toFun := g
           continuous_toFun := hg_cont
           source' := by simp [g]
           target' := by simp [g, hα1] }, hg_inj⟩

/-- Helper: injective path in `Circle` between any two distinct points. -/
private theorem circle_exists_injective_path (z₁ z₂ : Circle) (hne : z₁ ≠ z₂) :
    ∃ α : Path z₁ z₂, Function.Injective α := by
  let w : Circle := z₁⁻¹ * z₂
  have hw_ne : w ≠ 1 := fun h ↦ hne (by
    have := congrArg (z₁ * ·) h
    simpa [w] using this.symm)
  let θ : ℝ := Complex.arg (w : ℂ)
  have hθ_ne : θ ≠ 0 := by
    intro h0
    apply hw_ne
    apply Subtype.ext
    have hnorm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    have hEq := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
    rw [hnorm, show Complex.arg (w : ℂ) = 0 from h0] at hEq
    simpa using hEq.symm
  have hθ_mem : θ ∈ Ioc (-π) π := Complex.arg_mem_Ioc (w : ℂ)
  have hexp_w : Circle.exp θ = w := by
    apply Subtype.ext
    rw [Circle.coe_exp]
    have hnorm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    have hEq := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
    rw [hnorm] at hEq
    simpa [θ] using hEq
  let f : unitInterval → Circle := fun t ↦ z₁ * Circle.exp (t.val * θ)
  have hf_cont : Continuous f :=
    continuous_const.mul (Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const))
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have hEq : Circle.exp (t₁.val * θ) = Circle.exp (t₂.val * θ) := mul_left_cancel h
    rw [circle_exp_eq_exp_iff] at hEq
    obtain ⟨k, hk⟩ := hEq
    have hdiff : |(t₁.val - t₂.val) * θ| ≤ π := by
      have habs : |t₁.val - t₂.val| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [t₁.property.1, t₁.property.2, t₂.property.1, t₂.property.2]
      have hθabs : |θ| ≤ π := abs_le.2 ⟨hθ_mem.1.le, hθ_mem.2⟩
      rw [abs_mul]
      calc |t₁.val - t₂.val| * |θ| ≤ 1 * π :=
            mul_le_mul habs hθabs (abs_nonneg _) zero_le_one
        _ = π := one_mul π
    have hk0 : k = 0 := by
      have hkabs : |(k : ℝ) * (2 * π)| ≤ π := by
        have : (k : ℝ) * (2 * π) = (t₁.val - t₂.val) * θ := by linarith
        rwa [this]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hkabs
      have h1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have h2 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.1 h1
      have hlt1 : k < 1 := by exact_mod_cast h2.2
      have hlt2 : (-1 : ℤ) < k := by exact_mod_cast h2.1
      omega
    have hmul : (t₁.val - t₂.val) * θ = 0 := by
      have hk0' : (k : ℝ) = 0 := by exact_mod_cast hk0
      rw [hk0', zero_mul, add_zero] at hk
      linarith
    exact Subtype.ext (by
      rcases mul_eq_zero.1 hmul with h0 | h0
      · linarith
      · exact (hθ_ne h0).elim)
  exact ⟨{ toFun := f
           continuous_toFun := hf_cont
           source' := by simp [f]
           target' := by simp [f, hexp_w, w] }, hf_inj⟩

/-- `SierpinskiCircle` is arc connected. -/
instance arcConnectedSpace : ArcConnectedSpace SierpinskiCircle := by
  refine ⟨fun w₁ w₂ hne ↦ ?_⟩
  cases w₁ with
  | dup =>
    cases w₂ with
    | dup => exact (hne rfl).elim
    | of z =>
      by_cases hz : z = -1
      · subst hz
        exact exists_path_dup_of_neg_one
      · obtain ⟨α, hα⟩ := circle_exists_injective_path (-1) z (Ne.symm hz)
        obtain ⟨p, hp⟩ := exists_path_from_dup_of_circle α α.continuous α.source hα
        exact ⟨p.cast rfl (by simp [α.target]), hp⟩
  | of z₁ =>
    cases w₂ with
    | dup =>
      by_cases hz : z₁ = -1
      · subst hz
        obtain ⟨p, hp⟩ := exists_path_dup_of_neg_one
        exact ⟨p.symm, fun t₁ t₂ h ↦ by
          have h1 := congrArg Subtype.val (hp h)
          change 1 - t₁.val = 1 - t₂.val at h1
          exact Subtype.ext (by linarith)⟩
      · obtain ⟨α, hα⟩ := circle_exists_injective_path (-1) z₁ (Ne.symm hz)
        obtain ⟨p, hp⟩ := exists_path_from_dup_of_circle α α.continuous α.source hα
        exact ⟨(p.cast rfl (by simp [α.target])).symm, fun t₁ t₂ h ↦ by
          have h1 := congrArg Subtype.val (hp h)
          change 1 - t₁.val = 1 - t₂.val at h1
          exact Subtype.ext (by linarith)⟩
    | of z₂ =>
      have hz : z₁ ≠ z₂ := fun h ↦ hne (congrArg of h)
      obtain ⟨α, hα⟩ := circle_exists_injective_path z₁ z₂ hz
      exact ⟨α.map continuous_of, of_injective.comp hα⟩

/-- `SierpinskiCircle` is locally path connected. -/
instance locallyPathConnectedSpace : LocallyPathConnectedSpace SierpinskiCircle := by
  let _ : LocallyPathConnectedSpace Circle := TopologyByExample.Circle.locallyPathConnectedSpace
  refine ⟨fun w ↦ ?_⟩
  rw [hasBasis_self]
  intro S hS
  obtain ⟨W, hWS, hW, hwW⟩ := mem_nhds_iff.1 hS
  cases w with
  | of z =>
    obtain ⟨V, hVnhds, hVpc, hVW⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis z)) (of ⁻¹' W)
        (hW.1.mem_nhds hwW)
    refine ⟨of '' V, ?_, hVpc.image continuous_of, ?_⟩
    · rw [← isOpenEmbedding_of.map_nhds_eq z]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  | dup =>
    have hm1W : (-1 : Circle) ∈ of ⁻¹' W := hW.2 hwW
    obtain ⟨V, hVnhds, hVpc, hVW⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis (-1 : Circle)))
        (of ⁻¹' W) (hW.1.mem_nhds hm1W)
    have hm1V : (-1 : Circle) ∈ V := mem_of_mem_nhds hVnhds
    refine ⟨retract ⁻¹' V, continuous_retract.continuousAt.preimage_mem_nhds hVnhds, ?_, ?_⟩
    · refine ⟨dup, hm1V, fun u hu ↦ ?_⟩
      have hjoin_m1 : JoinedIn (retract ⁻¹' V) dup (of (-1)) :=
        (specializes_of_neg_one_dup.joinedIn (F := retract ⁻¹' V) hm1V hm1V).symm
      cases u with
      | dup =>
        exact JoinedIn.refl hm1V
      | of z =>
        have hjoin_z : JoinedIn (retract ⁻¹' V) (of (-1)) (of z) := by
          obtain ⟨p, hpV⟩ := hVpc.joinedIn (-1) hm1V z hu
          exact ⟨p.map continuous_of, fun t ↦ hpV t⟩
        exact hjoin_m1.trans hjoin_z
    · intro u hu
      cases u with
      | dup => exact hWS hwW
      | of z => exact hWS (hVW hu)

/-- Helper: on the open left semicircle `re < 0`, imaginary part determines the point. -/
private theorem circle_eq_of_im_eq_of_re_neg {c₁ c₂ : Circle}
    (h1 : (c₁ : ℂ).re < 0) (h2 : (c₂ : ℂ).re < 0) (him : (c₁ : ℂ).im = (c₂ : ℂ).im) :
    c₁ = c₂ := by
  have hn1 : (c₁ : ℂ).re ^ 2 + (c₁ : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (c₁ : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hn2 : (c₂ : ℂ).re ^ 2 + (c₂ : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (c₂ : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hsq : (c₁ : ℂ).re ^ 2 = (c₂ : ℂ).re ^ 2 := by rw [him] at hn1; linarith
  have hre : (c₁ : ℂ).re = (c₂ : ℂ).re := by nlinarith
  exact Subtype.ext (Complex.ext hre him)

/-- `SierpinskiCircle` is not locally arc connected: no arc-connected open neighbourhood of `dup`
lies inside the open left semicircle `retract ⁻¹' {c | c.re < 0}`. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace SierpinskiCircle := by
  intro hLAC
  let S : Set Circle := { c : Circle | (c : ℂ).re < 0 }
  have hSopen : IsOpen S :=
    isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  have hm1S : (-1 : Circle) ∈ S := by change ((-1 : ℂ).re < 0); norm_num
  let W : Set SierpinskiCircle := retract ⁻¹' S
  have hWopen : IsOpen W := hSopen.preimage continuous_retract
  obtain ⟨V, hVopen, hdV, hVW, hVarc⟩ := hLAC.exists_open dup W hWopen hm1S
  have hm1V : of (-1) ∈ V := hVopen.2 hdV
  obtain ⟨p, hp⟩ := hVarc.exists_injective_path ⟨dup, hdV⟩ ⟨of (-1), hm1V⟩
    (fun h ↦ dup_ne_of (-1) (congrArg Subtype.val h))
  let γ : Path dup (of (-1)) := p.map continuous_subtype_val
  have hγ_inj : Function.Injective γ := Subtype.val_injective.comp hp
  have hγS : ∀ t : unitInterval, ((retract (γ t) : Circle) : ℂ).re < 0 := fun t ↦
    hVW (p t).property
  let f : ℝ → ℝ := fun x ↦
    ((retract (γ (projIcc 0 1 zero_le_one x)) : Circle) : ℂ).im
  have hf_cont : Continuous f :=
    Complex.continuous_im.comp
      (continuous_subtype_val.comp (continuous_retract.comp (γ.continuous.comp continuous_projIcc)))
  have hf0 : f 0 = 0 := by simp [f, γ.source]
  have hf1 : f 1 = 0 := by simp [f, γ.target]
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid0 : mid ≠ 0 := by intro e; have := congrArg Subtype.val e; norm_num [mid] at this
  have hmid1 : mid ≠ 1 := by intro e; have := congrArg Subtype.val e; norm_num [mid] at this
  have hne_dup : γ mid ≠ dup := fun e ↦ hmid0 (hγ_inj (e.trans γ.source.symm))
  have hne_of : γ mid ≠ of (-1) := fun e ↦ hmid1 (hγ_inj (e.trans γ.target.symm))
  have hret_mid : retract (γ mid) ≠ -1 := by
    cases h : γ mid with
    | dup => exact (hne_dup h).elim
    | of z =>
      intro hz
      exact hne_of (h.trans (congrArg of hz))
  have hfmid_eq : f (1 / 2) = ((retract (γ mid) : Circle) : ℂ).im := by
    have hproj : projIcc 0 1 zero_le_one (1 / 2 : ℝ) = mid :=
      Set.projIcc_of_mem zero_le_one ⟨mid.property.1, mid.property.2⟩
    dsimp only [f]
    rw [hproj]
  have hfmid_ne : f (1 / 2) ≠ 0 := by
    intro h0
    rw [hfmid_eq] at h0
    exact hret_mid (circle_eq_of_im_eq_of_re_neg (hγS mid) hm1S (by simpa using h0))
  let y : ℝ := f (1 / 2) / 2
  have hy_def : y = f (1 / 2) / 2 := rfl
  have hy_ne : y ≠ 0 := div_ne_zero hfmid_ne two_ne_zero
  have hpair : ∃ x₁ ∈ Ioo (0 : ℝ) (1 / 2), ∃ x₂ ∈ Ioo (1 / 2 : ℝ) 1,
      f x₁ = y ∧ f x₂ = y := by
    rcases lt_or_gt_of_ne hfmid_ne with hneg | hpos
    · have hy1 : y ∈ Ioo (f (1 / 2)) (f 0) := ⟨by linarith, by linarith⟩
      have hy2 : y ∈ Ioo (f (1 / 2)) (f 1) := ⟨by linarith, by linarith⟩
      obtain ⟨x₁, hx₁, hfx₁⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        hf_cont.continuousOn hy1
      obtain ⟨x₂, hx₂, hfx₂⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
        hf_cont.continuousOn hy2
      exact ⟨x₁, hx₁, x₂, hx₂, hfx₁, hfx₂⟩
    · have hy1 : y ∈ Ioo (f 0) (f (1 / 2)) := ⟨by linarith, by linarith⟩
      have hy2 : y ∈ Ioo (f 1) (f (1 / 2)) := ⟨by linarith, by linarith⟩
      obtain ⟨x₁, hx₁, hfx₁⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
        hf_cont.continuousOn hy1
      obtain ⟨x₂, hx₂, hfx₂⟩ := intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 1)
        hf_cont.continuousOn hy2
      exact ⟨x₁, hx₁, x₂, hx₂, hfx₁, hfx₂⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, hfx₁, hfx₂⟩ := hpair
  let t₁ : unitInterval := ⟨x₁, hx₁.1.le, hx₁.2.le.trans (by norm_num)⟩
  let t₂ : unitInterval := ⟨x₂, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx₂.1.le, hx₂.2.le⟩
  have hp1 : projIcc 0 1 zero_le_one x₁ = t₁ :=
    Set.projIcc_of_mem zero_le_one ⟨t₁.property.1, t₁.property.2⟩
  have hp2 : projIcc 0 1 zero_le_one x₂ = t₂ :=
    Set.projIcc_of_mem zero_le_one ⟨t₂.property.1, t₂.property.2⟩
  have him1 : ((retract (γ t₁) : Circle) : ℂ).im = y := by simpa [f, hp1] using hfx₁
  have him2 : ((retract (γ t₂) : Circle) : ℂ).im = y := by simpa [f, hp2] using hfx₂
  have hret_eq : retract (γ t₁) = retract (γ t₂) :=
    circle_eq_of_im_eq_of_re_neg (hγS t₁) (hγS t₂) (him1.trans him2.symm)
  have hne1 : retract (γ t₁) ≠ -1 := fun h ↦ hy_ne (by simpa [h] using him1.symm)
  have hne2 : retract (γ t₂) ≠ -1 := hret_eq ▸ hne1
  have hγ_eq : γ t₁ = γ t₂ :=
    (eq_of_retract_ne hne1).trans ((congrArg of hret_eq).trans (eq_of_retract_ne hne2).symm)
  have ht_eq : t₁ = t₂ := hγ_inj hγ_eq
  have hx_eq : x₁ = x₂ := congrArg Subtype.val ht_eq
  linarith [hx₁.2, hx₂.1]

/-- `SierpinskiCircle` is not strongly connected: `z ↦ (retract z).re` is continuous and
nonconstant. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace SierpinskiCircle := by
  intro h
  let f : C(SierpinskiCircle, ℝ) :=
    ⟨fun w ↦ ((retract w : Circle) : ℂ).re,
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_retract)⟩
  have heq := h.apply_eq_apply f dup (of 1)
  have h1 : f dup = -1 := by simp [f]
  have h2 : f (of 1) = 1 := by simp [f]
  linarith

end SierpinskiCircle

end TopologyByExample
