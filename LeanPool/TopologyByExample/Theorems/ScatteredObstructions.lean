/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.LocallyConstant.Basic
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Strong connectedness obstructions for scattered spaces

A scattered space admits no non-constant real-valued continuous function along any continuous path
and no non-constant real-valued continuous function on any connected locally connected space:

* `stronglyConnectedSpace_of_pathPreconnectedSpace_scatteredSpace`:
  every path-connected scattered space is strongly connected.
* `stronglyConnectedSpace_of_preconnectedSpace_locallyConnectedSpace_scatteredSpace`:
  every connected, locally connected, scattered space is strongly connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- A countable preconnected subset of `ℝ` is a subsingleton. -/
private theorem subsingleton_of_isPreconnected_countable {s : Set ℝ}
    (hs : IsPreconnected s) (hc : s.Countable) : s.Subsingleton := by
  intro x hx y hy
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hsub : Icc x y ⊆ s := hs.Icc_subset hx hy
  have hunc : ¬(Icc x y).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    push Not
    rw [Cardinal.mk_Icc_real hlt]
    exact Cardinal.aleph0_lt_continuum
  exact hunc (hc.mono hsub)

/-- Along any continuous map `g : ℝ → X` into a scattered space, every continuous real-valued
function `f : C(X, ℝ)` is constant on every closed interval `[a, b]`. -/
private theorem apply_comp_const_of_scattered [ScatteredSpace X]
    (f : C(X, ℝ)) {g : ℝ → X} (hg : Continuous g) :
    ∀ a b : ℝ, a ≤ b → ∀ t ∈ Icc a b, f (g t) = f (g a) := by
  let P : Set X → Prop := fun W ↦
    IsOpen W ∧ ∀ a b : ℝ, a ≤ b → g '' Icc a b ⊆ W → ∀ t ∈ Icc a b, f (g t) = f (g a)
  let U : Set X := ⋃₀ {W : Set X | P W}
  have hU_open : IsOpen U := isOpen_sUnion fun _ hW ↦ hW.1
  have hU_const : ∀ a b : ℝ, a ≤ b → g '' Icc a b ⊆ U → ∀ t ∈ Icc a b, f (g t) = f (g a) := by
    intro a b hab hsub
    have hloc : IsLocallyConstant (fun t : Icc a b ↦ f (g t)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      obtain ⟨W, hW, hgtW⟩ := hsub ⟨t.val, t.property, rfl⟩
      have hpre : IsOpen (g ⁻¹' W) := hW.1.preimage hg
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre t.val hgtW
      have hIcc_sub : Icc (t.val - ε / 2) (t.val + ε / 2) ⊆ g ⁻¹' W := by
        intro s hs
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      have hnhds : Ioo (t.val - ε / 2) (t.val + ε / 2) ∈ 𝓝 t.val :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hnhds] with s hs
      have hle : t.val - ε / 2 ≤ t.val + ε / 2 := by linarith
      have hg_sub : g '' Icc (t.val - ε / 2) (t.val + ε / 2) ⊆ W := image_subset_iff.mpr hIcc_sub
      have hs_eq := hW.2 (t.val - ε / 2) (t.val + ε / 2) hle hg_sub s.val ⟨hs.1.le, hs.2.le⟩
      have ht_eq := hW.2 (t.val - ε / 2) (t.val + ε / 2) hle hg_sub t.val ⟨by linarith, by linarith⟩
      exact hs_eq.trans ht_eq.symm
    have : PreconnectedSpace (Icc a b) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    intro t ht
    exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ ⟨t, ht⟩)
      (mem_univ ⟨a, left_mem_Icc.mpr hab⟩)
  have hU_univ : U = univ := by
    by_contra hne
    have hcomp_ne : Uᶜ.Nonempty := nonempty_compl.mpr hne
    obtain ⟨p, hpU, V, hV, hVU⟩ := scatteredSpace_iff_exists_isolated.mp ‹_› Uᶜ hcomp_ne
    obtain ⟨V₀, hV₀sub, hV₀o, hpV₀⟩ := mem_nhds_iff.mp hV
    have hW'_eq : U ∪ V₀ = insert p U := by
      ext x
      constructor
      · rintro (hxU | hxV)
        · exact Or.inr hxU
        · by_cases hx : x ∈ U
          · exact Or.inr hx
          · exact Or.inl (mem_singleton_iff.mp (hVU ⟨hV₀sub hxV, hx⟩))
      · rintro (rfl | hxU)
        · exact Or.inr hpV₀
        · exact Or.inl hxU
    have hW'_open : IsOpen (insert p U) := hW'_eq ▸ hU_open.union hV₀o
    have hW'_P : P (insert p U) := by
      refine ⟨hW'_open, fun a b hab hsub ↦ ?_⟩
      have himg_conn : IsPreconnected ((f ∘ g) '' Icc a b) :=
        isPreconnected_Icc.image (f ∘ g) (f.continuous.comp hg).continuousOn
      have himg_sub : (f ∘ g) '' Icc a b ⊆
          ({f (g a), f (g b), f p} : Set ℝ) ∪ range (fun q : ℚ ↦ f (g q)) := by
        rintro _ ⟨t, ht, rfl⟩
        by_cases hta : t = a
        · exact Or.inl (Or.inl (by simp [hta]))
        by_cases htb : t = b
        · exact Or.inl (Or.inr (Or.inl (by simp [htb])))
        by_cases hgtU : g t ∈ U
        · have ht_Ioo : t ∈ Ioo a b :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
          have hO : IsOpen (Ioo a b ∩ g ⁻¹' U) := isOpen_Ioo.inter (hU_open.preimage hg)
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO t ⟨ht_Ioo, hgtU⟩
          obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (show t - ε / 2 < t by linarith)
          obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (show t < t + ε / 2 by linarith)
          have hq_sub : g '' Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ U := by
            rintro _ ⟨s, hs, rfl⟩
            have hs_ball : s ∈ Metric.ball t ε := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              constructor <;> linarith [hs.1, hs.2, hq₁l, hq₂r]
            exact (hball hs_ball).2
          have hft : f (g t) = f (g q₁) :=
            hU_const q₁ q₂ (hq₁r.trans hq₂l).le hq_sub t ⟨hq₁r.le, hq₂l.le⟩
          exact Or.inr ⟨q₁, hft.symm⟩
        · have hgp : g t = p := (hsub ⟨t, ht, rfl⟩).resolve_right hgtU
          exact Or.inl (Or.inr (Or.inr (by simp [hgp])))
      have himg_count : ((f ∘ g) '' Icc a b).Countable :=
        (((toFinite ({f (g a), f (g b), f p} : Set ℝ)).countable).union
          (countable_range _)).mono himg_sub
      have hss := subsingleton_of_isPreconnected_countable himg_conn himg_count
      intro t ht
      exact hss ⟨t, ht, rfl⟩ ⟨a, left_mem_Icc.mpr hab, rfl⟩
    have hp_in_U : p ∈ U := mem_sUnion.mpr ⟨insert p U, hW'_P, mem_insert p U⟩
    exact hpU hp_in_U
  intro a b hab
  exact hU_const a b hab (by simp [hU_univ])

/-- Every path-connected scattered space is strongly connected. -/
theorem stronglyConnectedSpace_of_pathPreconnectedSpace_scatteredSpace
    [PathPreconnectedSpace X] [ScatteredSpace X] : StronglyConnectedSpace X := by
  refine ⟨fun f x y ↦ ?_⟩
  obtain ⟨γ⟩ := PathPreconnectedSpace.joined x y
  let g : ℝ → X := fun r ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one r)
  have hg : Continuous g := γ.continuous.comp continuous_projIcc
  have hconst :=
    apply_comp_const_of_scattered f hg 0 1 zero_le_one 1 (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = x := by simp [g]
  have hg1 : g 1 = y := by simp [g]
  rw [← hg0, ← hg1]
  exact hconst.symm

/-- Every continuous real-valued function on a locally connected scattered space is locally
constant. -/
theorem isLocallyConstant_of_locallyConnectedSpace_scatteredSpace
    [LocallyConnectedSpace X] [ScatteredSpace X] (f : C(X, ℝ)) :
    IsLocallyConstant f := by
  let U : Set X := {x : X | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, f y = f x}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨V, hV, hxV, hVc⟩
    refine ⟨V, fun y hyV ↦ ⟨V, hV, hyV, fun z hzV ↦ (hVc z hzV).trans (hVc y hyV).symm⟩, hV, hxV⟩
  have hU_const : ∀ {K : Set X}, K ⊆ U → IsPreconnected K → ∀ x ∈ K, ∀ y ∈ K, f y = f x := by
    intro K hKU hK x hxK y hyK
    have hloc : IsLocallyConstant (fun z : K ↦ f z) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      obtain ⟨V, hV, hzV, hVc⟩ := hKU z.property
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hV.mem_nhds hzV)] with w hw
      exact hVc w.val hw
    have : PreconnectedSpace K := Subtype.preconnectedSpace hK
    exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ ⟨y, hyK⟩)
      (mem_univ ⟨x, hxK⟩)
  have hU_univ : U = univ := by
    by_contra hne
    obtain ⟨p, hpU, V, hV, hVU⟩ :=
      scatteredSpace_iff_exists_isolated.mp ‹_› Uᶜ (nonempty_compl.mpr hne)
    obtain ⟨C, hCV, hCo, hpC, hCc⟩ :=
      (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹_› p V hV)
    have hCU : C \ {p} ⊆ U := by
      intro y ⟨hyC, hyp⟩
      by_contra hyU
      exact hyp (mem_singleton_iff.mp (hVU ⟨hCV hyC, hyU⟩))
    have hC_const : ∀ y ∈ C, f y = f p := by
      intro y hyC
      by_cases hyp : y = p
      · exact congrArg f hyp
      · have hCU_open : IsOpen (C ∩ U) := hCo.inter hU_open
        let K : Set X := connectedComponentIn (C ∩ U) y
        have hyK : y ∈ K := mem_connectedComponentIn ⟨hyC, hCU ⟨hyC, hyp⟩⟩
        have hK_sub : K ⊆ C ∩ U := connectedComponentIn_subset (C ∩ U) y
        have hK_open : IsOpen K := hCU_open.connectedComponentIn
        have hK_conn : IsPreconnected K := isPreconnected_connectedComponentIn
        have hp_cl : p ∈ closure K := by
          by_contra hp_ncl
          let W : Set X := ((C ∩ U) \ K) ∪ (C ∩ (closure K)ᶜ)
          have hCU_sdiff_open : IsOpen ((C ∩ U) \ K) := by
            rw [isOpen_iff_forall_mem_open]
            intro z ⟨hzCU, hzK⟩
            refine ⟨connectedComponentIn (C ∩ U) z, ?_, hCU_open.connectedComponentIn,
              mem_connectedComponentIn hzCU⟩
            intro w hw
            refine ⟨connectedComponentIn_subset _ _ hw, fun hwK ↦ hzK ?_⟩
            have heq : connectedComponentIn (C ∩ U) z = K :=
              (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwK).symm
            exact heq ▸ mem_connectedComponentIn hzCU
          have hW_open : IsOpen W :=
            hCU_sdiff_open.union (hCo.inter isClosed_closure.isOpen_compl)
          have hC_cov : C ⊆ K ∪ W := by
            intro z hzC
            by_cases hzK : z ∈ K
            · exact Or.inl hzK
            · right
              by_cases hzp : z = p
              · exact Or.inr ⟨hzC, hzp ▸ hp_ncl⟩
              · exact Or.inl ⟨⟨hzC, hCU ⟨hzC, hzp⟩⟩, hzK⟩
          obtain ⟨w, -, hwK, hwW⟩ := hCc.isPreconnected K W hK_open hW_open hC_cov
            ⟨y, hyC, hyK⟩ ⟨p, hpC, Or.inr ⟨hpC, hp_ncl⟩⟩
          rcases hwW with ⟨-, hw_nK⟩ | ⟨-, hw_ncl⟩
          · exact hw_nK hwK
          · exact hw_ncl (subset_closure hwK)
        have hK_pre : K ⊆ f ⁻¹' {f y} := fun z hzK ↦
          hU_const (hK_sub.trans inter_subset_right) hK_conn y hyK z hzK
        have hcl_pre : closure K ⊆ f ⁻¹' {f y} :=
          closure_minimal hK_pre (isClosed_singleton.preimage f.continuous)
        exact (hcl_pre hp_cl).symm
    exact hpU ⟨C, hCo, hpC, hC_const⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hxU : x ∈ U := hU_univ.symm ▸ mem_univ x
  obtain ⟨V, hV, hxV, hVc⟩ := hxU
  filter_upwards [hV.mem_nhds hxV] with y hyV
  exact hVc y hyV

/-- Every connected, locally connected, scattered space is strongly connected. -/
theorem stronglyConnectedSpace_of_preconnectedSpace_locallyConnectedSpace_scatteredSpace
    [PreconnectedSpace X] [LocallyConnectedSpace X] [ScatteredSpace X] :
    StronglyConnectedSpace X := by
  refine ⟨fun f x y ↦ ?_⟩
  exact (isLocallyConstant_of_locallyConnectedSpace_scatteredSpace f).apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ x) (mem_univ y)

end TopologyByExample
