/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.LinesWithOrigins

/-!
# Points that cannot be told apart by regular open sets

Let `x` and `y` be points of a topological space such that the closure of every neighbourhood of
`x` is a neighbourhood of `y`. Then every neighbourhood of `x` meets every neighbourhood of `y`,
every regular open set containing `x` contains `y`, and so, if some open set contains `x` but not
`y`, the space is not semiregular.

The hypothesis holds for *twin points*: if `x` is not isolated and `x` and `y` have the same
punctured neighbourhoods (`𝓝[≠] x = 𝓝[≠] y`), then the closure of every neighbourhood of `x` is a
neighbourhood of `y`. This covers the doubled points of the line with two origins, the telophase
space and the everywhere doubled line; the modified telophase space satisfies the hypothesis
without its two endpoints being twins.

## Main statements

* `TopologyByExample.closure_mem_nhds_of_nhdsNE_eq`: twin points satisfy the hypothesis.
* `TopologyByExample.closure_mem_nhds_consequences`: the three consequences.
* `TopologyByExample.WithOrigins.nhdsNE_origin_eq`: the origins of `WithOrigins X p I` are twins.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- If `x` is not isolated and `x` and `y` have the same punctured neighbourhoods, then the
closure of every neighbourhood of `x` is a neighbourhood of `y`. -/
theorem closure_mem_nhds_of_nhdsNE_eq (h : 𝓝[≠] x = 𝓝[≠] y) [(𝓝[≠] x).NeBot] :
    ∀ U ∈ 𝓝 x, closure U ∈ 𝓝 y := by
  intro U hU
  have hUy : U ∈ 𝓝[≠] y := h ▸ mem_nhdsWithin_of_mem_nhds hU
  have : (𝓝[≠] y).NeBot := h ▸ inferInstance
  have hy : y ∈ closure U :=
    mem_closure_iff_nhds.2 fun W hW ↦
      nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hW) hUy)
  have := insert_mem_nhds_iff.2 (mem_of_superset hUy subset_closure)
  rwa [insert_eq_of_mem hy] at this

/-- If the closure of every neighbourhood of `x` is a neighbourhood of `y`, then every regular open
set containing `x` contains `y`. -/
theorem mem_of_isRegularOpen_of_closure_mem_nhds (h : ∀ U ∈ 𝓝 x, closure U ∈ 𝓝 y) {V : Set X}
    (hV : IsRegularOpen V) (hx : x ∈ V) : y ∈ V := by
  rw [← hV, mem_interior_iff_mem_nhds]
  exact h V (hV.isOpen.mem_nhds hx)

/-- If the closure of every neighbourhood of `x` is a neighbourhood of `y`, then every neighbourhood
of `x` meets every neighbourhood of `y`. -/
theorem inter_nonempty_of_closure_mem_nhds (h : ∀ U ∈ 𝓝 x, closure U ∈ 𝓝 y) {U W : Set X}
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 y) : (U ∩ W).Nonempty := by
  obtain ⟨z, hzW, hz⟩ := mem_closure_iff_nhds.1 (mem_of_mem_nhds (h U hU)) W hW
  exact ⟨z, hz, hzW⟩

/-- If the closure of every neighbourhood of `x` is a neighbourhood of `y`, and some open set
contains `x` but not `y`, then the space is not semiregular. -/
theorem not_semiregularSpace_of_closure_mem_nhds (h : ∀ U ∈ 𝓝 x, closure U ∈ 𝓝 y) {U : Set X}
    (hU : IsOpen U) (hxU : x ∈ U) (hyU : y ∉ U) : ¬SemiregularSpace X := by
  intro hs
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (semiregularSpace_iff_isRegularOpen.1 hs).exists_subset_of_mem_open hxU hU
  exact hyU (hVU (mem_of_isRegularOpen_of_closure_mem_nhds h hV hxV))

/-- If the closure of every neighbourhood of `x` is a neighbourhood of `y`, then every
neighbourhood of `x` meets every neighbourhood of `y`, every regular open set containing `x`
contains `y`, and, if some open set contains `x` but not `y`, the space is not semiregular. -/
theorem closure_mem_nhds_consequences (h : ∀ U ∈ 𝓝 x, closure U ∈ 𝓝 y) :
    (∀ U ∈ 𝓝 x, ∀ W ∈ 𝓝 y, (U ∩ W).Nonempty) ∧
      (∀ V : Set X, IsRegularOpen V → x ∈ V → y ∈ V) ∧
      ((∃ U : Set X, IsOpen U ∧ x ∈ U ∧ y ∉ U) → ¬SemiregularSpace X) :=
  ⟨fun _ hU _ hW ↦ inter_nonempty_of_closure_mem_nhds h hU hW,
    fun _ hV hx ↦ mem_of_isRegularOpen_of_closure_mem_nhds h hV hx,
    fun ⟨_, hU, hxU, hyU⟩ ↦ not_semiregularSpace_of_closure_mem_nhds h hU hxU hyU⟩

/-- In a T₁ space, if the closure of every neighbourhood of `x` is a neighbourhood of a point
`y ≠ x`, the space is not semiregular. -/
theorem not_semiregularSpace_of_closure_mem_nhds_of_ne [T1Space X]
    (h : ∀ U ∈ 𝓝 x, closure U ∈ 𝓝 y) (hxy : x ≠ y) : ¬SemiregularSpace X :=
  not_semiregularSpace_of_closure_mem_nhds h isOpen_compl_singleton hxy (by simp)

/-- If the closure of every neighbourhood of `x` is a neighbourhood of a point `y ≠ x`, the space
is not Hausdorff. -/
theorem not_t2Space_of_closure_mem_nhds (h : ∀ U ∈ 𝓝 x, closure U ∈ 𝓝 y) (hxy : x ≠ y) :
    ¬T2Space X := by
  intro _
  obtain ⟨U, W, hU, hW, hxU, hyW, hUW⟩ := t2_separation hxy
  obtain ⟨z, hzU, hzW⟩ := inter_nonempty_of_closure_mem_nhds h (hU.mem_nhds hxU) (hW.mem_nhds hyW)
  exact hUW.le_bot ⟨hzU, hzW⟩

namespace WithOrigins

variable {Y : Type*} [TopologicalSpace Y] [T1Space Y] {p : Y} {I : Type*}

/-- The punctured neighbourhoods of an origin are the images of the punctured neighbourhoods of
`p` on its sheet. -/
theorem nhdsNE_origin (i : I) :
    𝓝[≠] (origin i : WithOrigins Y p I) = map (chart i) (𝓝[≠] p) := by
  rw [nhdsWithin, origin, nhds_mk, ← map_inf_principal_preimage, nhdsWithin]
  congr 3
  ext x
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, chart_apply]
  exact (chart_injective i).ne_iff

/-- Any two origins have the same punctured neighbourhoods. -/
theorem nhdsNE_origin_eq (i j : I) :
    𝓝[≠] (origin i : WithOrigins Y p I) = 𝓝[≠] (origin j) := by
  rw [nhdsNE_origin, nhdsNE_origin]
  exact map_congr (eventually_nhdsWithin_of_forall fun x hx ↦ mk_eq_mk_of_ne hx i j)

/-- If `p` is not isolated, neither is any origin. -/
instance [(𝓝[≠] p).NeBot] (i : I) : (𝓝[≠] (origin i : WithOrigins Y p I)).NeBot := by
  rw [nhdsNE_origin]
  infer_instance

/-- If `p` is not isolated, the closure of every neighbourhood of one origin is a neighbourhood of
any other. -/
theorem closure_mem_nhds_origin [(𝓝[≠] p).NeBot] (i j : I) :
    ∀ U ∈ 𝓝 (origin i : WithOrigins Y p I), closure U ∈ 𝓝 (origin j) :=
  closure_mem_nhds_of_nhdsNE_eq (nhdsNE_origin_eq i j)

end WithOrigins

end TopologyByExample
