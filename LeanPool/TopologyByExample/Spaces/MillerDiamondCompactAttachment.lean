/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import LeanPool.TopologyByExample.Theorems.DiamondScatteredProperties
public import LeanPool.TopologyByExample.Spaces.MillerAttachmentSpaces

/-!
# Diamond compactification attachment to Miller's biconnected set

Under `Diamond`, we show that the locally compact, Hausdorff, scattered, perfectly normal space
`Conj3ScatteredNormalZD.SpaceOf D` is separable and noncompact, and that its one-point
compactification `OnePoint (SpaceOf D)` is a compact, Hausdorff, separable, totally disconnected,
completely normal, countably metacompact space that is not perfectly normal (its point at infinity
is not `G_δ`).

Attaching `OnePoint (SpaceOf D)` at an off-seed point of Miller's biconnected set via
`MillerAttach` yields `MillerDiamondCompact`: under `Diamond`, a completely normal,
non-perfectly-normal, biconnected, dispersion-free, totally path-disconnected,
non-strongly-connected, countably metacompact space.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order Filter Topology TopologicalSpace Function
open scoped Cardinal unitInterval

namespace TopologyByExample.S2MillerRefinements

open Conj3ScatteredNormalZD OrdinalCombinatorics

/-- Alias for `OrdinalCombinatorics.OmegaOne` to avoid shadowing `TopologyByExample.OmegaOne`. -/
abbrev Ω₁ : Type := OrdinalCombinatorics.OmegaOne

/-- Bottom element on `Ω₁` from its well-founded linear order. -/
local instance : OrderBot Ω₁ := WellFoundedLT.toOrderBot Ω₁
/-- Successor order on `Ω₁` from its well-founded linear order. -/
local instance : SuccOrder Ω₁ := SuccOrder.ofLinearWellFoundedLT Ω₁

namespace DiamondCompact

/-- `SpaceOf D` is locally compact because every point has a basis of compact clopen sets. -/
instance instLocallyCompactSpaceSpaceOf (D : DiamondData) : LocallyCompactSpace (SpaceOf D) :=
  LocallyCompactSpace.of_hasBasis (nhds_hasBasis_nhdSet D) fun p k _ ↦ isCompact_nhdSet D p k

/-- Persistence of `NonCompactNear` for `belowOf D γ₀` upward to every level `α ≥ γ₀`. -/
private theorem persist_below_dense (D : DiamondData) {γ₀ : Ω₁}
    (hγ₀ne : γ₀ ≠ ⊥)
    (hbase : ∀ t : I, NonCompactNear D (N D) γ₀ (closureBelow (N D) γ₀ (D.guess γ₀)) t)
    (hdense : ∀ t : I, ∀ ε > 0, ∃ ζ < γ₀, dist (D.coord ζ) t < ε) :
    ∀ α : Ω₁, γ₀ ≤ α →
      (∀ t : I, NonCompactNear D (N D) α (closureBelow (N D) α (D.guess γ₀)) t) ∧
      (∀ p : Point, p.level = α → (p : SpaceOf D) ∈ closure (setOf D (D.guess γ₀))) := by
  intro α
  refine wellFounded_lt.induction (C := fun α ↦ γ₀ ≤ α →
    (∀ t : I, NonCompactNear D (N D) α (closureBelow (N D) α (D.guess γ₀)) t) ∧
    (∀ p : Point, p.level = α → (p : SpaceOf D) ∈ closure (setOf D (D.guess γ₀))))
    α fun α ih hγα ↦ ?_
  have hαne : α ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.2 hγ₀ne) hγα)
  have hnc_all : ∀ t : I, NonCompactNear D (N D) α (closureBelow (N D) α (D.guess γ₀)) t := by
    intro t s k hs
    rcases eq_or_lt_of_le hγα with rfl | hγlt
    · exact hbase t s k hs
    · obtain ⟨ζ, hζγ, hζDist⟩ := hdense t (1 / (k + 1 : ℝ)) (by positivity)
      by_cases hlim : IsSuccLimit α
      · obtain ⟨δ, hδγ, hδα, hδs⟩ : ∃ δ, γ₀ ≤ δ ∧ δ < α ∧ ∀ w ∈ s, w.level < δ := by
          rcases s.eq_empty_or_nonempty with rfl | hsne
          · exact ⟨γ₀, le_rfl, hγlt, by simp⟩
          · let m := max γ₀ (Order.succ (s.sup' hsne Point.level))
            have hmα : m < α :=
              max_lt hγlt (hlim.succ_lt ((Finset.sup'_lt_iff hsne).2 fun w hw ↦ hs w hw))
            exact ⟨m, le_max_left _ _, hmα, fun w hw ↦
              (Order.lt_succ_of_le (Finset.le_sup' Point.level hw)).trans_le (le_max_right _ _)⟩
        let a : Point := ⟨δ, ζ, 0, le_of_lt (hζγ.trans_le hδγ)⟩
        have ha_cl : (a : SpaceOf D) ∈ closure (setOf D (D.guess γ₀)) :=
          (ih δ hδα hδγ).2 a rfl
        have ha_mem : a ∈ closureBelow (N D) α (D.guess γ₀) := by
          have heq := closureBelow_eq_closure_inter_below D α (D.guess γ₀)
          change (a : SpaceOf D) ∈ setOf D (closureBelow (N D) α (D.guess γ₀))
          rw [heq]
          exact ⟨ha_cl, hδα⟩
        have ha_not : a ∉ ⋃ w ∈ s, N D w 0 := by
          intro hmem
          obtain ⟨w, hws, haw⟩ := mem_iUnion₂.1 hmem
          have hle : a.level ≤ w.level := by
            rcases sub_below_N D w 0 haw with hlt | rfl
            · exact le_of_lt hlt
            · exact le_rfl
          exact not_lt.2 hle (hδs w hws)
        exact ⟨a, ha_mem, ha_not, hζDist⟩
      · have hnotmin : ¬ IsMin α := fun hmin ↦ hαne (le_antisymm (hmin bot_le) bot_le)
        have hex : ∃ β, CovBy β α := by
          by_contra hall
          push Not at hall
          exact hlim ⟨hnotmin, fun β hβα ↦ hall β hβα⟩
        obtain ⟨β, hβα⟩ := hex
        have hβlt : β < α := hβα.lt
        have hγβ : γ₀ ≤ β := by
          by_contra h
          exact hβα.2 (not_le.1 h) hγlt
        let n : ℕ := s.sup Point.copy + 1
        let a : Point := ⟨β, ζ, n, le_of_lt (hζγ.trans_le hγβ)⟩
        have ha_cl : (a : SpaceOf D) ∈ closure (setOf D (D.guess γ₀)) :=
          (ih β hβlt hγβ).2 a rfl
        have ha_mem : a ∈ closureBelow (N D) α (D.guess γ₀) := by
          have heq := closureBelow_eq_closure_inter_below D α (D.guess γ₀)
          change (a : SpaceOf D) ∈ setOf D (closureBelow (N D) α (D.guess γ₀))
          rw [heq]
          exact ⟨ha_cl, hβlt⟩
        have ha_not : a ∉ ⋃ w ∈ s, N D w 0 := by
          intro hmem
          obtain ⟨w, hws, haw⟩ := mem_iUnion₂.1 hmem
          have hwβ : w.level ≤ β := hβα.le_of_lt (hs w hws)
          rcases sub_below_N D w 0 haw with hlt | rfl
          · exact not_lt.2 hwβ hlt
          · have hle : a.copy ≤ s.sup Point.copy := Finset.le_sup (f := Point.copy) hws
            dsimp only [a, n] at hle
            omega
        exact ⟨a, ha_mem, ha_not, hζDist⟩
  refine ⟨hnc_all, fun p hp ↦ ?_⟩
  exact mem_closure_of_hits_closureBelow D fun k ↦
    hits_closureBelow D hαne hγα hp (hnc_all (D.proj p)) k

/-- `SpaceOf D` is separable: at a limit stage `γ₀` where `D.guess γ₀ = below γ₀` and the first
`γ₀` coordinates are dense in `[0, 1]`, the countable set `belowOf D γ₀` is dense. -/
instance instSeparableSpaceSpaceOf (D : DiamondData) : SeparableSpace (SpaceOf D) := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense I
  obtain ⟨β₀, hβ₀⟩ := exists_bound_of_countable (hQc.image D.coord.symm)
  have hclub : IsClub {α : Ω₁ | IsSuccLimit α ∧ β₀ < α} :=
    isClub_limitStages.inter cof_omegaOne_ne_aleph0 (isClub_Ioi β₀)
  obtain ⟨γ₀, hγ₀g, hγ₀lim, hβ₀γ₀⟩ := D.stationary univ hclub
  have hguess : D.guess γ₀ = below γ₀ := by
    simpa [univ_inter] using hγ₀g
  have hγ₀ne : γ₀ ≠ ⊥ := ne_of_gt (bot_le.trans_lt hβ₀γ₀)
  have hdense : ∀ t : I, ∀ ε > 0, ∃ ζ < γ₀, dist (D.coord ζ) t < ε := by
    intro t ε hε
    obtain ⟨q, hqball, hqQ⟩ := hQd.inter_open_nonempty (Metric.ball t ε) Metric.isOpen_ball
      ⟨t, Metric.mem_ball_self hε⟩
    refine ⟨D.coord.symm q, (hβ₀ (mem_image_of_mem _ hqQ)).trans hβ₀γ₀, ?_⟩
    rw [D.coord.apply_symm_apply]
    exact Metric.mem_ball.mp hqball
  have hbase : ∀ t : I, NonCompactNear D (N D) γ₀ (closureBelow (N D) γ₀ (D.guess γ₀)) t := by
    intro t s k hs
    obtain ⟨ζ, hζγ, hζDist⟩ := hdense t (1 / (k + 1 : ℝ)) (by positivity)
    obtain ⟨δ, hζδ, hδγ, hδs⟩ : ∃ δ, ζ < δ ∧ δ < γ₀ ∧ ∀ w ∈ s, w.level < δ := by
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact ⟨Order.succ ζ, Order.lt_succ ζ, hγ₀lim.succ_lt hζγ, by simp⟩
      · let m := max (Order.succ ζ) (Order.succ (s.sup' hsne Point.level))
        have hmγ : m < γ₀ := max_lt (hγ₀lim.succ_lt hζγ)
          (hγ₀lim.succ_lt ((Finset.sup'_lt_iff hsne).2 fun w hw ↦ hs w hw))
        exact ⟨m, (Order.lt_succ ζ).trans_le (le_max_left _ _), hmγ, fun w hw ↦
          (Order.lt_succ_of_le (Finset.le_sup' Point.level hw)).trans_le (le_max_right _ _)⟩
    let a : Point := ⟨δ, ζ, 0, le_of_lt hζδ⟩
    have ha_mem : a ∈ closureBelow (N D) γ₀ (D.guess γ₀) := by
      refine ⟨hδγ, fun m ↦ ⟨a, mem_N D a m, ?_⟩⟩
      rw [hguess]
      exact hδγ
    have ha_not : a ∉ ⋃ w ∈ s, N D w 0 := by
      intro hmem
      obtain ⟨w, hws, haw⟩ := mem_iUnion₂.1 hmem
      have hle : a.level ≤ w.level := by
        rcases sub_below_N D w 0 haw with hlt | rfl
        · exact le_of_lt hlt
        · exact le_rfl
      exact not_lt.2 hle (hδs w hws)
    exact ⟨a, ha_mem, ha_not, hζDist⟩
  have hpers := persist_below_dense D hγ₀ne hbase hdense
  refine ⟨⟨belowOf D γ₀, countable_below γ₀,
    dense_iff_closure_eq.mpr (eq_univ_of_forall fun p ↦ ?_)⟩⟩
  by_cases hlt : p.level < γ₀
  · exact subset_closure hlt
  · have hmem := (hpers p.level (not_lt.mp hlt)).2 p rfl
    have heq : setOf D (D.guess γ₀) = belowOf D γ₀ := hguess
    rwa [heq] at hmem

/-- Every compact subset of `SpaceOf D` is bounded below some countable ordinal level. -/
theorem exists_subset_belowOf_of_isCompact (D : DiamondData) {K : Set (SpaceOf D)}
    (hK : IsCompact K) : ∃ α : Ω₁, K ⊆ belowOf D α := by
  have hcov : K ⊆ ⋃ α : Ω₁, belowOf D α := fun p _ ↦
    mem_iUnion.mpr ⟨Order.succ p.level, Order.lt_succ p.level⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun α ↦ belowOf D α) (fun α ↦ isOpen_belowOf D α) hcov
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ⟨⊥, fun p hp ↦ by simpa using hs hp⟩
  · refine ⟨s.sup' hsne id, fun p hp ↦ ?_⟩
    obtain ⟨α, hαs, hpα⟩ := mem_iUnion₂.mp (hs hp)
    exact lt_of_lt_of_le hpα (Finset.le_sup' id hαs)

/-- The one-point compactification of `SpaceOf D` is separable. -/
instance instSeparableSpaceOnePoint (D : DiamondData) : SeparableSpace (OnePoint (SpaceOf D)) := by
  obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense (SpaceOf D)
  refine ⟨⟨insert OnePoint.infty ((OnePoint.some : SpaceOf D → OnePoint (SpaceOf D)) '' E),
    (hEc.image _).insert _, ?_⟩⟩
  refine dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_
  by_cases hinf : OnePoint.infty ∈ U
  · exact ⟨OnePoint.infty, hinf, Or.inl rfl⟩
  · obtain ⟨p, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hinf (h ▸ hxU))
    have hpre : IsOpen ((OnePoint.some : SpaceOf D → OnePoint (SpaceOf D)) ⁻¹' U) :=
      hUo.preimage OnePoint.continuous_coe
    obtain ⟨q, hqU, hqE⟩ := hEd.inter_open_nonempty _ hpre ⟨p, hxU⟩
    exact ⟨OnePoint.some q, hqU, Or.inr ⟨q, hqE, rfl⟩⟩

/-- The one-point compactification of `SpaceOf D` is totally disconnected. -/
instance instTotallyDisconnectedSpaceOnePoint (D : DiamondData) :
    TotallyDisconnectedSpace (OnePoint (SpaceOf D)) := by
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  by_contra hxy
  have hsep : ∀ (p : SpaceOf D) (z : OnePoint (SpaceOf D)),
      OnePoint.some p ∈ s → z ∈ s → OnePoint.some p ≠ z → False := by
    intro p z hpz hzs hne
    obtain ⟨k, hk⟩ : ∃ k : ℕ, z ∉ (OnePoint.some : SpaceOf D → OnePoint (SpaceOf D)) ''
        nhdSet D p k := by
      cases z using OnePoint.rec with
      | infty => exact ⟨0, OnePoint.infty_notMem_image_coe⟩
      | coe q =>
        have hpq : p ≠ q := fun h ↦ hne (congrArg OnePoint.some h)
        obtain ⟨U, hUo, hpU, hqU⟩ := t1Space_iff_exists_open.mp inferInstance hpq
        obtain ⟨k, -, hk⟩ := (nhds_hasBasis_nhdSet D p).mem_iff.mp (hUo.mem_nhds hpU)
        refine ⟨k, fun h ↦ ?_⟩
        obtain ⟨r, hrk, hrq⟩ := h
        exact hqU (hk (OnePoint.coe_injective hrq ▸ hrk))
    let U : Set (OnePoint (SpaceOf D)) :=
      (OnePoint.some : SpaceOf D → OnePoint (SpaceOf D)) '' nhdSet D p k
    have hUo : IsOpen U := OnePoint.isOpen_image_coe.mpr (isOpen_nhdSet D p k)
    have hUc : IsClosed U :=
      ((isCompact_nhdSet D p k).image OnePoint.continuous_coe).isClosed
    obtain ⟨w, -, hwU, hwUc⟩ := hs U Uᶜ hUo hUc.isOpen_compl (fun w _ ↦ em (w ∈ U))
      ⟨OnePoint.some p, hpz, ⟨p, mem_N D p k, rfl⟩⟩ ⟨z, hzs, hk⟩
    exact hwUc hwU
  cases x using OnePoint.rec with
  | coe p => exact hsep p y hx hy hxy
  | infty =>
    cases y using OnePoint.rec with
    | infty => exact hxy rfl
    | coe q => exact hsep q OnePoint.infty hy hx (Ne.symm hxy)

/-- The one-point compactification of `SpaceOf D` is completely normal. -/
instance instCompletelyNormalSpaceOnePoint (D : DiamondData) :
    CompletelyNormalSpace (OnePoint (SpaceOf D)) := by
  have hhalf : ∀ A B : Set (OnePoint (SpaceOf D)),
      Disjoint (closure A) B → Disjoint A (closure B) → OnePoint.infty ∉ B →
      ∃ U V : Set (OnePoint (SpaceOf D)), IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
    intro A B hAB hBA hinfB
    let coe : SpaceOf D → OnePoint (SpaceOf D) := OnePoint.some
    have hcoe_open : IsOpenEmbedding coe := OnePoint.isOpenEmbedding_coe
    let A' : Set (SpaceOf D) := coe ⁻¹' A
    let B' : Set (SpaceOf D) := coe ⁻¹' B
    have hclA' : closure A' ⊆ coe ⁻¹' closure A :=
      hcoe_open.continuous.closure_preimage_subset A
    have hclB' : closure B' ⊆ coe ⁻¹' closure B :=
      hcoe_open.continuous.closure_preimage_subset B
    have hA'B' : Disjoint (closure A') B' :=
      (hAB.preimage coe).mono_left hclA'
    have hB'A' : Disjoint A' (closure B') :=
      (hBA.preimage coe).mono_right hclB'
    obtain ⟨U', V', hU'o, hV'o, hA'U', hB'V', hU'V'⟩ :=
      separatedNhds_iff_disjoint.mpr (CompletelyNormalSpace.completely_normal hA'B' hB'A')
    by_cases hinfA : OnePoint.infty ∈ A
    · have hinfClB : OnePoint.infty ∉ closure B := fun h ↦ disjoint_left.mp hBA hinfA h
      have hopenCompl : IsOpen (closure B)ᶜ := isClosed_closure.isOpen_compl
      have hKcomp : IsCompact (coe ⁻¹' closure B) := by
        have heq : (coe '' (coe ⁻¹' closure B))ᶜ = (closure B)ᶜ := by
          congr 1
          ext x
          cases x using OnePoint.rec with
          | infty =>
            exact ⟨fun h ↦ (OnePoint.infty_notMem_image_coe h).elim, fun h ↦ (hinfClB h).elim⟩
          | coe p =>
            exact ⟨fun ⟨q, hq, hqp⟩ ↦ OnePoint.coe_injective hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
        rw [← heq] at hopenCompl
        exact (OnePoint.isOpen_compl_image_coe.mp hopenCompl).2
      have hKcov : coe ⁻¹' closure B ⊆ ⋃ p : SpaceOf D, nhdSet D p 0 := fun p _ ↦
        mem_iUnion.mpr ⟨p, mem_N D p 0⟩
      obtain ⟨s, hs⟩ := hKcomp.elim_finite_subcover (fun p ↦ nhdSet D p 0)
        (fun p ↦ isOpen_nhdSet D p 0) hKcov
      let C : Set (SpaceOf D) := ⋃ p ∈ s, nhdSet D p 0
      have hCo : IsOpen C := isOpen_biUnion fun p _ ↦ isOpen_nhdSet D p 0
      have hCcomp : IsCompact C := (Finset.finite_toSet s).isCompact_biUnion fun p _ ↦
        isCompact_nhdSet D p 0
      have hCimg_open : IsOpen (coe '' C) := OnePoint.isOpen_image_coe.mpr hCo
      have hCimg_cl : IsClosed (coe '' C) := (hCcomp.image OnePoint.continuous_coe).isClosed
      let U : Set (OnePoint (SpaceOf D)) := (coe '' U') ∪ (coe '' C)ᶜ
      let V : Set (OnePoint (SpaceOf D)) := (coe '' V') ∩ (coe '' C)
      refine ⟨U, V, (OnePoint.isOpen_image_coe.mpr hU'o).union hCimg_cl.isOpen_compl,
        (OnePoint.isOpen_image_coe.mpr hV'o).inter hCimg_open, ?_, ?_, ?_⟩
      · intro x hxA
        cases x using OnePoint.rec with
        | infty => exact Or.inr OnePoint.infty_notMem_image_coe
        | coe p => exact Or.inl ⟨p, hA'U' hxA, rfl⟩
      · intro x hxB
        cases x using OnePoint.rec with
        | infty => exact (hinfB hxB).elim
        | coe p =>
          have hpC : p ∈ C := hs (subset_closure hxB)
          exact ⟨⟨p, hB'V' hxB, rfl⟩, ⟨p, hpC, rfl⟩⟩
      · refine disjoint_left.mpr fun x hxU hxV ↦ ?_
        rcases hxU with ⟨p, hpU', rfl⟩ | hxnotC
        · obtain ⟨⟨q, hqV', hqp⟩, -⟩ := hxV
          have hpq : q = p := OnePoint.coe_injective hqp
          exact disjoint_left.mp hU'V' hpU' (hpq ▸ hqV')
        · exact hxnotC hxV.2
    · refine ⟨coe '' U', coe '' V', OnePoint.isOpen_image_coe.mpr hU'o,
        OnePoint.isOpen_image_coe.mpr hV'o, ?_, ?_,
        disjoint_image_of_injective OnePoint.coe_injective hU'V'⟩
      · intro x hxA
        cases x using OnePoint.rec with
        | infty => exact (hinfA hxA).elim
        | coe p => exact ⟨p, hA'U' hxA, rfl⟩
      · intro x hxB
        cases x using OnePoint.rec with
        | infty => exact (hinfB hxB).elim
        | coe p => exact ⟨p, hB'V' hxB, rfl⟩
  refine ⟨fun A B hAB hBA ↦ separatedNhds_iff_disjoint.mp ?_⟩
  by_cases hinfB : OnePoint.infty ∈ B
  · have hinfA : OnePoint.infty ∉ A := fun h ↦ disjoint_left.mp hAB (subset_closure h) hinfB
    obtain ⟨V, U, hVo, hUo, hBV, hAU, hVU⟩ := hhalf B A hBA.symm hAB.symm hinfA
    exact ⟨U, V, hUo, hVo, hAU, hBV, hVU.symm⟩
  · exact hhalf A B hAB hBA hinfB

/-- The point at infinity of `OnePoint (SpaceOf D)` is not `G_δ`, so `OnePoint (SpaceOf D)` is not
perfectly normal. -/
theorem not_perfectlyNormalSpaceOnePoint (D : DiamondData) :
    ¬ PerfectlyNormalSpace (OnePoint (SpaceOf D)) := by
  intro hPN
  have hcl : IsClosed ({OnePoint.infty} : Set (OnePoint (SpaceOf D))) := isClosed_singleton
  obtain ⟨U, hUo, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hcl.isGδ
  have hcomp (n : ℕ) :
      IsCompact ((OnePoint.some : SpaceOf D → OnePoint (SpaceOf D)) ⁻¹' (U n)ᶜ) := by
    have hinf : OnePoint.infty ∈ U n := by
      have : OnePoint.infty ∈ ⋂ m, U m := hUeq ▸ mem_singleton OnePoint.infty
      exact mem_iInter.mp this n
    have hUn : IsOpen (U n) := hUo n
    have heq : ((OnePoint.some : SpaceOf D → OnePoint (SpaceOf D)) ''
        ((OnePoint.some : SpaceOf D → OnePoint (SpaceOf D)) ⁻¹' (U n)ᶜ))ᶜ = U n := by
      ext x
      cases x using OnePoint.rec with
      | infty => exact ⟨fun _ ↦ hinf, fun _ ↦ OnePoint.infty_notMem_image_coe⟩
      | coe p =>
        exact ⟨fun h ↦ by_contra fun hp ↦ h ⟨p, hp, rfl⟩,
          fun hp ⟨q, hq, hqp⟩ ↦ hq (OnePoint.coe_injective hqp ▸ hp)⟩
    rw [← heq] at hUn
    exact (OnePoint.isOpen_compl_image_coe.mp hUn).2
  have hbdd (n : ℕ) : ∃ α : Ω₁,
      (OnePoint.some : SpaceOf D → OnePoint (SpaceOf D)) ⁻¹' (U n)ᶜ ⊆ belowOf D α :=
    exists_subset_belowOf_of_isCompact D (hcomp n)
  choose α hα using hbdd
  obtain ⟨β, hβ⟩ := exists_bound_of_countable (countable_range α)
  let p0 : Point := ⟨β, β, 0, le_rfl⟩
  let p : SpaceOf D := p0
  have hnotmem : (OnePoint.some p : OnePoint (SpaceOf D)) ∉ ⋂ n, U n := by
    rw [← hUeq]
    intro h
    exact OnePoint.coe_ne_infty p h
  simp only [mem_iInter, not_forall] at hnotmem
  obtain ⟨n, hnp⟩ := hnotmem
  have hp_lt : p.level < α n := hα n hnp
  have hα_lt : α n < β := hβ (mem_range_self n)
  exact lt_irrefl β (hp_lt.trans hα_lt)

/-- `OnePoint (SpaceOf D)` is compact, hence countably metacompact. -/
instance instCountablyMetacompactSpaceOnePoint (D : DiamondData) :
    CountablyMetacompactSpace (OnePoint (SpaceOf D)) := by
  refine ⟨fun U _ hUo hU ↦ ?_⟩
  have hcov : (univ : Set (OnePoint (SpaceOf D))) ⊆ ⋃ s ∈ U, s := by
    rw [← sUnion_eq_biUnion, hU]
  obtain ⟨F, hFU, hFfin, hFcov⟩ := isCompact_univ.elim_finite_subcover_image hUo hcov
  have : Finite F := hFfin.to_subtype
  refine ⟨F, fun s hs ↦ hUo s (hFU hs), eq_univ_of_forall fun x ↦ ?_,
    fun _ ↦ Set.toFinite _, fun s hs ↦ ⟨s, hFU hs, subset_rfl⟩⟩
  obtain ⟨s, hsF, hxs⟩ := mem_iUnion₂.mp (hFcov (mem_univ x))
  exact mem_sUnion.mpr ⟨s, hsF, hxs⟩

end DiamondCompact

/-! ### Row 2: Completely normal, non-perfectly-normal, biconnected, CM (under `diamond`) -/

/-- Attachment of `OnePoint (SpaceOf D)` at an off-seed point of Miller's biconnected set under
`Diamond`. -/
def MillerDiamondCompact (hdiam : OrdinalCombinatorics.Diamond) : Type :=
  MillerAttach (Diamond.continuum_hypothesis hdiam)
    (OnePoint (SpaceOf (Classical.choice (Diamond.exists_diamondData hdiam))))

namespace MillerDiamondCompact

instance instTopologicalSpace (hdiam : OrdinalCombinatorics.Diamond) :
    TopologicalSpace (MillerDiamondCompact hdiam) :=
  inferInstanceAs (TopologicalSpace (MillerAttach _ _))

theorem nonempty (hdiam : OrdinalCombinatorics.Diamond) :
    Nonempty (MillerDiamondCompact hdiam) :=
  MillerAttach.instNonempty

theorem nontrivial (hdiam : OrdinalCombinatorics.Diamond) :
    Nontrivial (MillerDiamondCompact hdiam) :=
  MillerAttach.nontrivial

theorem t2Space (hdiam : OrdinalCombinatorics.Diamond) :
    T2Space (MillerDiamondCompact hdiam) :=
  MillerAttach.t2Space

theorem completelyNormalSpace (hdiam : OrdinalCombinatorics.Diamond) :
    CompletelyNormalSpace (MillerDiamondCompact hdiam) :=
  MillerAttach.completelyNormalSpace

theorem not_perfectlyNormalSpace (hdiam : OrdinalCombinatorics.Diamond) :
    ¬ PerfectlyNormalSpace (MillerDiamondCompact hdiam) :=
  MillerAttach.not_perfectlyNormalSpace
    (DiamondCompact.not_perfectlyNormalSpaceOnePoint _)

theorem biconnectedSpace (hdiam : OrdinalCombinatorics.Diamond) :
    BiconnectedSpace (MillerDiamondCompact hdiam) :=
  MillerAttach.biconnectedSpace

theorem not_hasDispersionPoint (hdiam : OrdinalCombinatorics.Diamond) :
    ¬ HasDispersionPoint (MillerDiamondCompact hdiam) :=
  MillerAttach.not_hasDispersionPoint

theorem totallyPathDisconnectedSpace (hdiam : OrdinalCombinatorics.Diamond) :
    TotallyPathDisconnectedSpace (MillerDiamondCompact hdiam) :=
  MillerAttach.totallyPathDisconnectedSpace

theorem not_stronglyConnectedSpace (hdiam : OrdinalCombinatorics.Diamond) :
    ¬ StronglyConnectedSpace (MillerDiamondCompact hdiam) :=
  MillerAttach.not_stronglyConnectedSpace

theorem countablyMetacompactSpace (hdiam : OrdinalCombinatorics.Diamond) :
    CountablyMetacompactSpace (MillerDiamondCompact hdiam) :=
  MillerAttach.countablyMetacompactSpace

end MillerDiamondCompact

end TopologyByExample.S2MillerRefinements
