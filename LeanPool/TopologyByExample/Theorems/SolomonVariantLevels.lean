/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover
public import LeanPool.TopologyByExample.Operators.OnePoint
public import LeanPool.TopologyByExample.Operators.Product
public import LeanPool.TopologyByExample.Spaces.SolomonScattered

/-!
# Replacing isolated points by countably many isolated copies

Inside the product of a space with the convergent sequence, keep the isolated stratum
at every finite level and the complementary stratum at infinity. Taking the
ultrafilter limit of the indicators on the finite levels sends clopen sets in
this subspace to clopen sets in the original space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace OnePoint
namespace TopologyByExample.IsolatedLevels

variable {X : Type*} [TopologicalSpace X]

/-- The level at infinity is the complementary stratum. -/
abbrev Space (D : Set X) := {z : X × OnePoint ℕ // z.2 = ∞ ↔ z.1 ∉ D}

variable (D : Set X)

/-- Projection to the old space. -/
def proj (z : Space D) : X := z.val.1

/-- Projection to the convergent sequence. -/
def level (z : Space D) : OnePoint ℕ := z.val.2

theorem continuous_proj : Continuous (proj D) := continuous_fst.comp continuous_subtype_val

theorem continuous_level : Continuous (level D) := continuous_snd.comp continuous_subtype_val

/-- At an ordinary point use the requested copy, at a residual point use the limit copy. -/
noncomputable def sample (x : X) (n : ℕ) : Space D := by
  classical
  exact if h : x ∈ D then ⟨(x,n), by simp [h]⟩ else ⟨(x,∞), by simp [h]⟩

omit [TopologicalSpace X] in
@[simp] theorem proj_sample (x : X) (n : ℕ) : proj D (sample D x n) = x := by
  classical
  by_cases h : x ∈ D <;> simp [proj, sample, h]

/-- A clopen indicator will be evaluated along a free ultrafilter on the isolated copies. -/
noncomputable def trace (C : Set (Space D)) : Set X :=
  {x | {n | sample D x n ∈ C} ∈ Ultrafilter.of (cofinite : Filter ℕ)}

omit [TopologicalSpace X] in
theorem trace_compl (C : Set (Space D)) : trace D Cᶜ = (trace D C)ᶜ := by
  ext x
  change ({n | sample D x n ∈ C}ᶜ ∈ Ultrafilter.of (cofinite : Filter ℕ)) ↔ _
  exact Ultrafilter.compl_mem_iff_notMem

omit [TopologicalSpace X] in
theorem trace_preimage (U : Set X) : trace D (proj D ⁻¹' U) = U := by
  ext x
  have hall : univ ∈ Ultrafilter.of (cofinite : Filter ℕ) := Filter.univ_mem
  by_cases h : x ∈ U <;> simp [trace, h, hall]

omit [TopologicalSpace X] in
theorem trace_mono {C B : Set (Space D)} (h : C ⊆ B) : trace D C ⊆ trace D B :=
  fun _ hx ↦ mem_of_superset hx fun _ hn ↦ h hn

omit [TopologicalSpace X] in
theorem mem_trace_of_notMem {x : X} (hx : x ∉ D) (C : Set (Space D)) :
    x ∈ trace D C ↔ sample D x 0 ∈ C := by
  classical
  have hall : univ ∈ Ultrafilter.of (cofinite : Filter ℕ) := Filter.univ_mem
  by_cases h : (⟨(x,∞), by simp [hx]⟩ : Space D) ∈ C <;> simp [trace, sample, hx, h, hall]

/-- Traces of open sets are open when the ordinary stratum consists of isolated points. -/
theorem isOpen_trace (hD : ∀ x ∈ D, IsOpen ({x} : Set X))
    {C : Set (Space D)} (hC : IsOpen C) : IsOpen (trace D C) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxD : x ∈ D
  · exact ⟨{x}, singleton_subset_iff.mpr hx, hD x hxD, rfl⟩
  obtain ⟨W, hWo, hWC⟩ := isOpen_induced_iff.mp hC
  have hxC := (mem_trace_of_notMem D hxD C).mp hx
  rw [← hWC] at hxC
  have hxW : (x, (∞ : OnePoint ℕ)) ∈ W := by simpa [sample, hxD] using hxC
  obtain ⟨U, V, hU, hV, hxU, hv, huv⟩ := isOpen_prod_iff.mp hWo _ _ hxW
  refine ⟨U, ?_, hU, hxU⟩
  intro y hy
  have hvlim : Tendsto ((↑) : ℕ → OnePoint ℕ) cofinite (𝓝 ∞) := by
    simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite] using
      (OnePoint.tendsto_coe_infty (X := ℕ))
  have hvf := (Ultrafilter.of_le (cofinite : Filter ℕ)) (hvlim (hV.mem_nhds hv))
  apply mem_of_superset hvf
  intro n hn
  rw [← hWC]
  by_cases hyd : y ∈ D
  · simpa [sample, hyd] using huv (show (y, (n : OnePoint ℕ)) ∈ U ×ˢ V from ⟨hy, hn⟩)
  · simpa [sample, hyd] using huv (show (y, (∞ : OnePoint ℕ)) ∈ U ×ˢ V from ⟨hy, hv⟩)

/-- Both sides of a clopen partition have open trace. -/
theorem isClopen_trace (hD : ∀ x ∈ D, IsOpen ({x} : Set X))
    {C : Set (Space D)} (hC : IsClopen C) : IsClopen (trace D C) :=
  ⟨isOpen_compl_iff.mp (trace_compl D C ▸ isOpen_trace D hD hC.compl.isOpen),
    isOpen_trace D hD hC.isOpen⟩

/-- The original stratum present at coordinate i. -/
def stratum (i : OnePoint ℕ) : Set X := {x | i = ∞ ↔ x ∉ D}

/-- Forget the fixed coordinate of a horizontal level. -/
def down (i : OnePoint ℕ) (z : ↥(level D ⁻¹' {i})) : stratum D i :=
  ⟨proj D z, ⟨fun hi ↦ z.val.property.mp ((show level D z = i from z.property).trans hi),
    fun hx ↦ (show level D z = i from z.property).symm.trans (z.val.property.mpr hx)⟩⟩

/-- Include a point on its specified level. -/
def up (i : OnePoint ℕ) (x : stratum D i) : ↥(level D ⁻¹' {i}) :=
  ⟨⟨(x.val, i), x.property⟩, rfl⟩

/-- Each horizontal level is a copy of its old stratum. -/
def stratumHomeomorph (i : OnePoint ℕ) :
    ↥(level D ⁻¹' {i}) ≃ₜ stratum D i where
  toFun := down D i
  invFun := up D i
  left_inv z := by
    rcases z with ⟨⟨⟨x,j⟩, hj⟩, hj'⟩
    have he : j = i := hj'
    subst j
    rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact ((continuous_proj D).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const

/-- Countable metacompactness of the two strata suffices because the countably many
horizontal levels are closed. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace D] [CountablyMetacompactSpace ↥(Dᶜ)] :
    CountablyMetacompactSpace (Space D) := by
  classical
  let i : ℕ → OnePoint ℕ := fun n ↦ n.casesOn ∞ fun k ↦ (k : OnePoint ℕ)
  have hs : Function.Surjective i := by
    intro j
    induction j using OnePoint.rec with
    | infty => exact ⟨0, rfl⟩
    | coe k => exact ⟨k+1, rfl⟩
  apply countablyMetacompactSpace_of_countable_closed_cover (fun k ↦ level D ⁻¹' {i k})
    (fun _ ↦ isClosed_singleton.preimage (continuous_level D))
  · exact eq_univ_of_forall fun z ↦ let ⟨n, hn⟩ := hs (level D z); mem_iUnion.mpr ⟨n, hn.symm⟩
  · intro n
    apply (Homeomorph.countablyMetacompactSpace_iff (stratumHomeomorph D (i n))).mpr
    generalize i n = j
    induction j using OnePoint.rec with
    | infty =>
      have he : stratum D (∞ : OnePoint ℕ) = Dᶜ := by ext x; simp [stratum]
      rw [he]
      infer_instance
    | coe k =>
      have he : stratum D (k : OnePoint ℕ) = D := by ext x; simp [stratum]
      rw [he]
      infer_instance

end TopologyByExample.IsolatedLevels
