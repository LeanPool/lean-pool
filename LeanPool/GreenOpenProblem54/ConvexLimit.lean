/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool.
The port extracts these declarations into a separate importable module. -/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Regular

/-! # Compact limits of convex sets with a uniform lower measure bound -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- **A Blaschke-type selection principle.**  Let `T` be a compact subset of a Hausdorff
topological vector space, `B` a compact set and `γ` an outer regular measure.  If every open
neighbourhood `U` of `T` contains a convex subset of `B` of measure at least `c`, then `T` itself
contains a compact convex set of measure at least `c`.

The limit set is the Kuratowski limit of the approximating convex sets along an ultrafilter on the
neighbourhoods of `T`. -/
public theorem GreenOpenProblem54.exists_convex_limit {X : Type*}
    [TopologicalSpace X] [T2Space X] [AddCommGroup X] [Module ℝ X]
    [ContinuousAdd X] [ContinuousSMul ℝ X] [MeasurableSpace X]
    (γ : Measure X) [γ.OuterRegular] {B T : Set X} (hB : IsCompact B) (hT : IsCompact T)
    (c : ℝ≥0∞)
    (h : ∀ U : Set X, IsOpen U → T ⊆ U →
      ∃ C : Set X, C ⊆ U ∧ C ⊆ B ∧ Convex ℝ C ∧ c ≤ γ C) :
    ∃ C : Set X, IsCompact C ∧ Convex ℝ C ∧ C ⊆ T ∧ c ≤ γ C := by
  classical
  have h' : ∀ U : Set X, U ∈ 𝓝ˢ T → ∃ C : Set X, C ⊆ U ∧ C ⊆ B ∧ Convex ℝ C ∧ c ≤ γ C := by
    intro U hU
    obtain ⟨V, hVo, hTV, hVU⟩ := mem_nhdsSet_iff_exists.mp hU
    obtain ⟨C, hCV, hCB, hCc, hCm⟩ := h V hVo hTV
    exact ⟨C, hCV.trans hVU, hCB, hCc, hCm⟩
  choose! C hCU hCB hCc hCm using h'
  -- the index filter: small neighbourhoods of `T`
  set S : Set (Set X) := {U | U ∈ 𝓝ˢ T} with hSdef
  set F : Filter (Set X) := (𝓝ˢ T).smallSets ⊓ 𝓟 S with hFdef
  have : F.NeBot := by
    rw [hFdef, ← frequently_mem_iff_neBot, frequently_smallSets]
    intro t ht
    exact ⟨t, Subset.rfl, ht⟩
  set 𝒰 : Ultrafilter (Set X) := Ultrafilter.of F with h𝒰def
  have h𝒰F : (𝒰 : Filter (Set X)) ≤ F := Ultrafilter.of_le F
  have hS : S ∈ (𝒰 : Filter (Set X)) := h𝒰F (mem_inf_of_right (mem_principal_self S))
  have hsmall : ∀ t ∈ 𝓝ˢ T, {U : Set X | U ⊆ t} ∈ (𝒰 : Filter (Set X)) := by
    intro t ht
    exact h𝒰F (mem_inf_of_left (eventually_smallSets_subset.2 ht))
  set L : Set X := {x | ∀ W ∈ 𝓝 x, {U : Set X | (C U ∩ W).Nonempty} ∈ (𝒰 : Filter (Set X))}
    with hLdef
  have hBcl : IsClosed B := hB.isClosed
  have hTcl : IsClosed T := hT.isClosed
  -- `L ⊆ B`
  have hLB : L ⊆ B := by
    intro x hx
    by_contra hxB
    have h1 := hx Bᶜ (hBcl.isOpen_compl.mem_nhds hxB)
    obtain ⟨U, hU1, hU2⟩ := (𝒰 : Filter (Set X)).nonempty_of_mem (inter_mem h1 hS)
    obtain ⟨y, hyC, hyB⟩ := hU1
    exact hyB (hCB U hU2 hyC)
  -- `L` is closed
  have hLcl : IsClosed L := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx' : ∃ W ∈ 𝓝 x, {U : Set X | (C U ∩ W).Nonempty} ∉ (𝒰 : Filter (Set X)) := by
      by_contra hcon
      apply hx
      intro W hW
      by_contra hW2
      exact hcon ⟨W, hW, hW2⟩
    obtain ⟨W, hW, hWU⟩ := hx'
    obtain ⟨W', hW'W, hW'o, hxW'⟩ := mem_nhds_iff.mp hW
    refine mem_of_superset (hW'o.mem_nhds hxW') ?_
    intro y hy hyL
    apply hWU
    refine mem_of_superset (hyL W' (hW'o.mem_nhds hy)) ?_
    rintro U ⟨z, hzC, hzW⟩
    exact ⟨z, hzC, hW'W hzW⟩
  -- `L ⊆ T`
  have hLT : L ⊆ T := by
    intro x hx
    by_contra hxT
    have hdisj : Disjoint T {x} := by
      rw [disjoint_singleton_right]; exact hxT
    obtain ⟨U₀, W, hU₀o, hWo, hTU₀, hxW, hUW⟩ :=
      SeparatedNhds.of_isCompact_isCompact hT isCompact_singleton hdisj
    have hxW' : x ∈ W := hxW (mem_singleton x)
    have h1 := hx W (hWo.mem_nhds hxW')
    have h2 := hsmall U₀ (hU₀o.mem_nhdsSet.mpr hTU₀)
    obtain ⟨U, ⟨hU1, hU2⟩, hU3⟩ :=
      (𝒰 : Filter (Set X)).nonempty_of_mem (inter_mem (inter_mem h1 h2) hS)
    obtain ⟨y, hyC, hyW⟩ := hU1
    have hyU₀ : y ∈ U₀ := hU2 (hCU U hU3 hyC)
    exact (disjoint_left.mp hUW) hyU₀ hyW
  -- `L` is convex
  have hLconv : Convex ℝ L := by
    intro x hx y hy a b ha hb hab W hW
    have hcont : Continuous (fun p : X × X => a • p.1 + b • p.2) := by fun_prop
    have hW' : (fun p : X × X => a • p.1 + b • p.2) ⁻¹' W ∈ 𝓝 (x, y) :=
      hcont.continuousAt.preimage_mem_nhds hW
    rw [nhds_prod_eq] at hW'
    obtain ⟨Wx, hWx, Wy, hWy, hsub⟩ := Filter.mem_prod_iff.mp hW'
    refine mem_of_superset (inter_mem (inter_mem (hx Wx hWx) (hy Wy hWy)) hS) ?_
    rintro U ⟨⟨⟨u, huC, huW⟩, ⟨v, hvC, hvW⟩⟩, hU⟩
    refine ⟨a • u + b • v, hCc U hU huC hvC ha hb hab, ?_⟩
    exact hsub (mk_mem_prod huW hvW)
  -- measure of `L`
  have hLmeas : c ≤ γ L := by
    rw [Set.measure_eq_iInf_isOpen L γ]
    refine le_iInf fun W => le_iInf fun hLW => le_iInf fun hWo => ?_
    have hkey : {U : Set X | C U ⊆ W} ∈ (𝒰 : Filter (Set X)) := by
      by_contra hcon
      have hcon' : {U : Set X | C U ⊆ W}ᶜ ∈ (𝒰 : Filter (Set X)) :=
        Ultrafilter.compl_mem_iff_notMem.mpr hcon
      have hbad := inter_mem hcon' hS
      obtain ⟨U₁, hU₁a, hU₁b⟩ := (𝒰 : Filter (Set X)).nonempty_of_mem hbad
      have hex₁ : ∃ y, y ∈ C U₁ ∧ y ∉ W := by
        have : ¬ C U₁ ⊆ W := hU₁a
        rw [not_subset] at this
        obtain ⟨y, hy1, hy2⟩ := this
        exact ⟨y, hy1, hy2⟩
      obtain ⟨x₀, hx₀C, hx₀W⟩ := hex₁
      set xf : Set X → X := fun U => if hU : ∃ y, y ∈ C U ∧ y ∉ W then hU.choose else x₀ with hxf
      have hxf_spec : ∀ U, U ∈ {U : Set X | C U ⊆ W}ᶜ ∩ S → xf U ∈ C U ∧ xf U ∉ W := by
        intro U hU
        have hex : ∃ y, y ∈ C U ∧ y ∉ W := by
          have : ¬ C U ⊆ W := hU.1
          rw [not_subset] at this
          obtain ⟨y, hy1, hy2⟩ := this
          exact ⟨y, hy1, hy2⟩
        simp only [hxf, dite_eq_left hex]
        exact hex.choose_spec
      have hcomp : IsCompact (B ∩ Wᶜ) := hB.inter_right hWo.isClosed_compl
      have hmap : ((𝒰.map xf : Ultrafilter X) : Filter X) ≤ 𝓟 (B ∩ Wᶜ) := by
        rw [le_principal_iff]
        change xf ⁻¹' (B ∩ Wᶜ) ∈ (𝒰 : Filter (Set X))
        refine mem_of_superset hbad ?_
        intro U hU
        obtain ⟨h1, h2⟩ := hxf_spec U hU
        exact ⟨hCB U hU.2 h1, h2⟩
      obtain ⟨x, hxBW, hxlim⟩ := hcomp.ultrafilter_le_nhds (𝒰.map xf) hmap
      have hxL : x ∈ L := by
        intro W' hW'
        have h1 : xf ⁻¹' W' ∈ (𝒰 : Filter (Set X)) := hxlim hW'
        refine mem_of_superset (inter_mem h1 hbad) ?_
        intro U hU
        obtain ⟨h2, h3⟩ := hxf_spec U hU.2
        exact ⟨xf U, h2, hU.1⟩
      exact hxBW.2 (hLW hxL)
    obtain ⟨U, hU1, hU2⟩ := (𝒰 : Filter (Set X)).nonempty_of_mem (inter_mem hkey hS)
    exact (hCm U hU2).trans (measure_mono hU1)
  exact ⟨L, hB.of_isClosed_subset hLcl hLB, hLconv, hLT, hLmeas⟩
