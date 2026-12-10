/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Separation.GDelta
public import LeanPool.TopologyByExample.Theorems.Separation
public import LeanPool.TopologyByExample.Theorems.DiamondScatteredConstruction

/-!
# Global properties of the diamond scattered space over `[0, 1]`

For `D : DiamondData` and `SpaceOf D` constructed in `Conj3ScatteredNormalZDConstruction`, we prove:

* `isCompact_of_isClosed_of_countable`: every countable closed subset of `SpaceOf D` is compact.
* `exists_closed_tail`: for every closed `F ⊆ SpaceOf D`, there exist a closed `K ⊆ [0, 1]` and
  `α < ω₁` such that `F \ belowOf D α = projOf D ⁻¹' K \ belowOf D α`.
* `instNormalSpaceSpaceOf` and `instPerfectlyNormalSpaceSpaceOf`: `SpaceOf D` is perfectly normal.
* `not_clopen_sep_zero_one`: the disjoint closed fibres `projOf D ⁻¹' {0}` and `projOf D ⁻¹' {1}`
  cannot be separated by any clopen subset of `SpaceOf D`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order Filter Topology TopologicalSpace Function
open scoped Cardinal unitInterval

namespace TopologyByExample.Conj3ScatteredNormalZD

open OrdinalCombinatorics

/-- Bottom element on `OmegaOne` from its well-founded linear order. -/
local instance : OrderBot OmegaOne := WellFoundedLT.toOrderBot OmegaOne
/-- Successor order on `OmegaOne` from its well-founded linear order. -/
local instance : SuccOrder OmegaOne := SuccOrder.ofLinearWellFoundedLT OmegaOne

/-! ### Closure helpers -/

/-- View a subset of `Point` as a subset of `SpaceOf D`. -/
abbrev setOf (D : DiamondData) (A : Set Point) : Set (SpaceOf D) := A

theorem mem_closure_iff_nhdSet (D : DiamondData) {S : Set (SpaceOf D)} {p : SpaceOf D} :
    p ∈ closure S ↔ ∀ k : ℕ, (nhdSet D p k ∩ S).Nonempty := by
  rw [mem_closure_iff_nhds_basis (nhds_hasBasis_nhdSet D p)]
  simp only [true_imp_iff]
  exact forall_congr' fun k ↦
    ⟨fun ⟨y, hyS, hyN⟩ ↦ ⟨y, hyN, hyS⟩, fun ⟨y, hyN, hyS⟩ ↦ ⟨y, hyS, hyN⟩⟩

theorem closureBelow_eq_closure_inter_below (D : DiamondData) (α : OmegaOne) (A : Set Point) :
    setOf D (closureBelow (N D) α A) = closure (setOf D A) ∩ belowOf D α := by
  ext w
  change (w ∈ below α ∧ ∀ k : ℕ, (N D w k ∩ A).Nonempty) ↔
    w ∈ closure (setOf D A) ∧ w ∈ belowOf D α
  rw [mem_closure_iff_nhdSet]
  exact and_comm

theorem mem_closure_of_hits_closureBelow (D : DiamondData) {α : OmegaOne} {A : Set Point}
    {p : Point} (h : ∀ k : ℕ, (N D p k ∩ closureBelow (N D) α A).Nonempty) :
    (p : SpaceOf D) ∈ closure (setOf D A) := by
  let p' : SpaceOf D := p
  change p' ∈ closure (setOf D A)
  rw [mem_closure_iff_nhdSet]
  intro k
  obtain ⟨q, hqN, hqcl⟩ := h k
  obtain ⟨m, hm⟩ := open_like_N D p k hqN
  obtain ⟨a, haN, haA⟩ := hqcl.2 m
  exact ⟨a, hm haN, haA⟩

/-! ### Countable closed sets are compact -/

/-- Every countable closed subset of `SpaceOf D` is compact. -/
theorem isCompact_of_isClosed_of_countable (D : DiamondData) {E : Set (SpaceOf D)}
    (hEcl : IsClosed E) (hEc : E.Countable) : IsCompact E := by
  by_contra hnc
  have hex_t : ∃ t : I, ∀ ε > 0, ¬ IsCompact (E ∩ projOf D ⁻¹' Metric.closedBall t ε) := by
    by_contra hall
    push Not at hall
    choose ε hεpos hεcomp using hall
    have hcov : (univ : Set I) ⊆ ⋃ t : I, Metric.ball t (ε t) := fun t _ ↦
      mem_iUnion.2 ⟨t, Metric.mem_ball_self (hεpos t)⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun t : I ↦ Metric.ball t (ε t))
      (fun _ ↦ Metric.isOpen_ball) hcov
    have hEsub : E ⊆ ⋃ t ∈ s, E ∩ projOf D ⁻¹' Metric.closedBall t (ε t) := by
      intro p hpE
      obtain ⟨t, hts, htball⟩ := mem_iUnion₂.1 (hs (mem_univ (projOf D p)))
      exact mem_iUnion₂.2 ⟨t, hts, hpE, Metric.ball_subset_closedBall htball⟩
    have hcompU : IsCompact (⋃ t ∈ s, E ∩ projOf D ⁻¹' Metric.closedBall t (ε t)) :=
      (Finset.finite_toSet s).isCompact_biUnion fun t _ ↦ hεcomp t
    exact hnc (hcompU.of_isClosed_subset hEcl hEsub)
  obtain ⟨t, ht⟩ := hex_t
  let ξ : OmegaOne := D.coord.symm t
  have hξt : D.coord ξ = t := D.coord.apply_symm_apply t
  obtain ⟨β, hβ⟩ := exists_bound_below_of_countable (S := E) hEc
  obtain ⟨γ, hγg, hγgt⟩ := D.stationary E (isClub_Ioi (max β ξ))
  change max β ξ < γ at hγgt
  have hβγ : β < γ := lt_of_le_of_lt (le_max_left β ξ) hγgt
  have hξγ : ξ < γ := lt_of_le_of_lt (le_max_right β ξ) hγgt
  have hγne : γ ≠ ⊥ := ne_of_gt (bot_le.trans_lt hγgt)
  have hE_sub_γ : (E : Set Point) ⊆ below γ := fun p hp ↦ (hβ hp).trans hβγ
  have hguess_eq : D.guess γ = E := hγg.trans (inter_eq_left.2 hE_sub_γ)
  have hcl_eq : closureBelow (N D) γ (D.guess γ) = E := by
    have h1 := closureBelow_eq_closure_inter_below D γ (D.guess γ)
    have h2 : setOf D (D.guess γ) = E := hguess_eq
    rw [h2, hEcl.closure_eq] at h1
    exact h1.trans (inter_eq_left.2 hE_sub_γ)
  have hncNear : NonCompactNear D (N D) γ (closureBelow (N D) γ (D.guess γ)) t := by
    rw [hcl_eq]
    intro s k _
    let ε : ℝ := 1 / (2 * (k + 1 : ℝ))
    have hεpos : 0 < ε := by positivity
    let E' : Set (SpaceOf D) := E ∩ projOf D ⁻¹' Metric.closedBall t ε
    have hE'cl : IsClosed E' :=
      hEcl.inter (Metric.isClosed_closedBall.preimage (continuous_projOf D))
    have hUcomp : IsCompact (⋃ w ∈ s, nhdSet D w 0) :=
      (Finset.finite_toSet s).isCompact_biUnion fun w _ ↦ isCompact_nhdSet D w 0
    have hnotSub : ¬ E' ⊆ ⋃ w ∈ s, nhdSet D w 0 := fun hsub ↦
      ht ε hεpos (hUcomp.of_isClosed_subset hE'cl hsub)
    obtain ⟨a, ⟨haE, haBall⟩, haNot⟩ := not_subset.1 hnotSub
    refine ⟨a, haE, haNot, ?_⟩
    have h1 : dist (D.proj a) t ≤ ε := haBall
    have h2 : ε < 1 / (k + 1 : ℝ) := by
      dsimp only [ε]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact lt_of_le_of_lt h1 h2
  let p : Point := ⟨γ, ξ, 0, le_of_lt hξγ⟩
  have hp_proj : D.proj p = t := hξt
  have hp_hits : ∀ k : ℕ, (N D p k ∩ closureBelow (N D) γ (D.guess γ)).Nonempty := fun k ↦
    hits_closureBelow D hγne le_rfl rfl (hp_proj ▸ hncNear) k
  have hp_cl : (p : SpaceOf D) ∈ closure E := by
    have h := mem_closure_of_hits_closureBelow D hp_hits
    have h2 : setOf D (D.guess γ) = E := hguess_eq
    rwa [h2] at h
  rw [hEcl.closure_eq] at hp_cl
  exact lt_asymm hβγ (hβ hp_cl)

/-! ### Master closure property `(★)` -/

/-- Transfinite persistence of `NonCompactNear` from a guessed stage `γ` upward to all `α ≥ γ`. -/
private theorem persist_nonCompactNear (D : DiamondData) {K : Set I} {γ : OmegaOne}
    (hγne : γ ≠ ⊥)
    (hbase : ∀ t ∈ K, NonCompactNear D (N D) γ (closureBelow (N D) γ (D.guess γ)) t)
    (hdense : ∀ t ∈ K, ∀ ε > 0, ∃ ζ < γ, D.coord ζ ∈ K ∧ dist (D.coord ζ) t < ε) :
    ∀ α : OmegaOne, γ ≤ α →
      (∀ t ∈ K, NonCompactNear D (N D) α (closureBelow (N D) α (D.guess γ)) t) ∧
      (∀ p : Point, p.level = α → D.proj p ∈ K →
        (p : SpaceOf D) ∈ closure (setOf D (D.guess γ))) := by
  intro α
  refine wellFounded_lt.induction (C := fun α ↦ γ ≤ α →
    (∀ t ∈ K, NonCompactNear D (N D) α (closureBelow (N D) α (D.guess γ)) t) ∧
    (∀ p : Point, p.level = α → D.proj p ∈ K →
      (p : SpaceOf D) ∈ closure (setOf D (D.guess γ)))) α fun α ih hγα ↦ ?_
  have hαne : α ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.2 hγne) hγα)
  have hnc_all : ∀ t ∈ K, NonCompactNear D (N D) α (closureBelow (N D) α (D.guess γ)) t := by
    intro t htK s k hs
    rcases eq_or_lt_of_le hγα with rfl | hγlt
    · exact hbase t htK s k hs
    · obtain ⟨ζ, hζγ, hζK, hζDist⟩ := hdense t htK (1 / (k + 1 : ℝ)) (by positivity)
      by_cases hlim : IsSuccLimit α
      · obtain ⟨δ, hδγ, hδα, hδs⟩ : ∃ δ, γ ≤ δ ∧ δ < α ∧ ∀ w ∈ s, w.level < δ := by
          rcases s.eq_empty_or_nonempty with rfl | hsne
          · exact ⟨γ, le_rfl, hγlt, by simp⟩
          · let m := max γ (Order.succ (s.sup' hsne Point.level))
            have hmα : m < α :=
              max_lt hγlt (hlim.succ_lt ((Finset.sup'_lt_iff hsne).2 fun w hw ↦ hs w hw))
            exact ⟨m, le_max_left _ _, hmα, fun w hw ↦
              (Order.lt_succ_of_le (Finset.le_sup' Point.level hw)).trans_le (le_max_right _ _)⟩
        let a : Point := ⟨δ, ζ, 0, le_of_lt (hζγ.trans_le hδγ)⟩
        have ha_cl : (a : SpaceOf D) ∈ closure (setOf D (D.guess γ)) :=
          (ih δ hδα hδγ).2 a rfl hζK
        have ha_mem : a ∈ closureBelow (N D) α (D.guess γ) := by
          have heq := closureBelow_eq_closure_inter_below D α (D.guess γ)
          change (a : SpaceOf D) ∈ setOf D (closureBelow (N D) α (D.guess γ))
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
        have hγβ : γ ≤ β := by
          by_contra h
          exact hβα.2 (not_le.1 h) hγlt
        let n : ℕ := s.sup Point.copy + 1
        let a : Point := ⟨β, ζ, n, le_of_lt (hζγ.trans_le hγβ)⟩
        have ha_cl : (a : SpaceOf D) ∈ closure (setOf D (D.guess γ)) :=
          (ih β hβlt hγβ).2 a rfl hζK
        have ha_mem : a ∈ closureBelow (N D) α (D.guess γ) := by
          have heq := closureBelow_eq_closure_inter_below D α (D.guess γ)
          change (a : SpaceOf D) ∈ setOf D (closureBelow (N D) α (D.guess γ))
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
  refine ⟨hnc_all, fun p hp hpK ↦ ?_⟩
  exact mem_closure_of_hits_closureBelow D fun k ↦
    hits_closureBelow D hαne hγα hp (hnc_all (D.proj p) hpK) k

/-- For every closed set `F` of `SpaceOf D`, there exist a closed set `K ⊆ [0, 1]` and a countable
ordinal `α` such that `F` agrees with `projOf D ⁻¹' K` outside `belowOf D α`. -/
theorem exists_closed_tail (D : DiamondData) {F : Set (SpaceOf D)} (hF : IsClosed F) :
    ∃ (K : Set I) (α : OmegaOne), IsClosed K ∧
      F \ belowOf D α = projOf D ⁻¹' K \ belowOf D α := by
  classical
  let tailCl (α : OmegaOne) : Set I := closure (projOf D '' (F \ belowOf D α))
  let K : Set I := ⋂ α : OmegaOne, tailCl α
  have hKcl : IsClosed K := isClosed_iInter fun _ ↦ isClosed_closure
  have htail_anti : Antitone tailCl := fun α β hαβ ↦
    closure_mono (image_mono (sdiff_subset_sdiff_right fun _ hp ↦ lt_of_lt_of_le hp hαβ))
  rcases K.eq_empty_or_nonempty with hKemp | hKne
  · have hcov : (univ : Set I) ⊆ ⋃ α : OmegaOne, (tailCl α)ᶜ := by
      rw [← compl_iInter]
      change univ ⊆ Kᶜ
      rw [hKemp, compl_empty]
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun α ↦ (tailCl α)ᶜ)
      (fun _ ↦ isClosed_closure.isOpen_compl) hcov
    obtain ⟨α₀, hα₀⟩ : ∃ α₀ : OmegaOne, ∀ α ∈ s, α ≤ α₀ := by
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact ⟨⊥, by simp⟩
      · exact ⟨s.sup' hsne id, fun α hα ↦ Finset.le_sup' id hα⟩
    refine ⟨∅, α₀, isClosed_empty, ?_⟩
    rw [preimage_empty, empty_sdiff]
    ext p
    simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
    rintro ⟨hpF, hpNot⟩
    obtain ⟨α, hαs, hαnot⟩ := mem_iUnion₂.1 (hs (mem_univ (projOf D p)))
    exact hαnot (htail_anti (hα₀ α hαs) (subset_closure ⟨p, ⟨hpF, hpNot⟩, rfl⟩))
  · have hopen_eq : Kᶜ = ⋃ α : OmegaOne, (tailCl α)ᶜ := by
      change (⋂ α, tailCl α)ᶜ = _
      rw [compl_iInter]
    obtain ⟨T, hTc, hT⟩ := eq_open_union_countable (fun α : OmegaOne ↦ (tailCl α)ᶜ)
      (fun _ ↦ isClosed_closure.isOpen_compl)
    obtain ⟨α₁, hα₁⟩ := exists_bound_of_countable hTc
    have hK_eq_α₁ : tailCl α₁ = K := by
      refine subset_antisymm ?_ (iInter_subset tailCl α₁)
      intro t ht
      by_contra htK
      have htU : t ∈ ⋃ α ∈ T, (tailCl α)ᶜ := by
        rw [hT, ← hopen_eq]; exact htK
      obtain ⟨α, hαT, htnot⟩ := mem_iUnion₂.1 htU
      exact htnot (htail_anti (le_of_lt (hα₁ hαT)) ht)
    obtain ⟨DKsub, hDKc, hDKd⟩ := TopologicalSpace.exists_countable_dense K
    let DK : Set I := Subtype.val '' DKsub
    have hDK_sub : DK ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hDK_cnt : DK.Countable := hDKc.image Subtype.val
    have hDK_dense : ∀ t ∈ K, ∀ ε > 0, ∃ s ∈ DK, dist s t < ε := by
      intro t ht ε hε
      have hopen : IsOpen (Subtype.val ⁻¹' Metric.ball t ε : Set K) :=
        Metric.isOpen_ball.preimage continuous_subtype_val
      have hne : (Subtype.val ⁻¹' Metric.ball t ε : Set K).Nonempty :=
        ⟨⟨t, ht⟩, Metric.mem_ball_self hε⟩
      obtain ⟨x, hxBall, hxDK⟩ := hDKd.inter_open_nonempty _ hopen hne
      exact ⟨x.val, mem_image_of_mem Subtype.val hxDK, hxBall⟩
    obtain ⟨α₂, hα₂⟩ := exists_bound_of_countable (hDK_cnt.image D.coord.symm)
    let B (qn : ℚ × ℕ) : Set Point :=
      {p : Point | p ∈ F ∧ dist (D.proj p : ℝ) (qn.1 : ℝ) < 1 / (qn.2 + 1 : ℝ)}
    have hB_unb : ∀ qn : ℚ × ℕ, (∃ t ∈ K, dist (t : ℝ) (qn.1 : ℝ) < 1 / (qn.2 + 1 : ℝ)) →
        ∀ α : OmegaOne, ∃ p ∈ B qn, α ≤ p.level := by
      intro qn ⟨t, htK, htDist⟩ α
      have htCl : t ∈ closure (projOf D '' (F \ belowOf D α)) := iInter_subset tailCl α htK
      let U : Set I := {u : I | dist (u : ℝ) (qn.1 : ℝ) < 1 / (qn.2 + 1 : ℝ)}
      have hUo : IsOpen U := by
        have : U = Subtype.val ⁻¹' Metric.ball (qn.1 : ℝ) (1 / (qn.2 + 1 : ℝ)) := rfl
        rw [this]
        exact Metric.isOpen_ball.preimage continuous_subtype_val
      obtain ⟨_, hpU, p, ⟨hpF, hpNot⟩, rfl⟩ := mem_closure_iff.1 htCl U hUo htDist
      exact ⟨p, ⟨hpF, hpU⟩, not_lt.1 hpNot⟩
    let stepFn (α : OmegaOne) (qn : ℚ × ℕ) : OmegaOne :=
      if h : ∃ p ∈ B qn, α ≤ p.level then Order.succ (Classical.choose h).level else α
    have hbound : ∀ α : OmegaOne, ∃ β : OmegaOne, ∀ qn : ℚ × ℕ, stepFn α qn < β := fun α ↦ by
      obtain ⟨β, hβ⟩ := exists_bound_of_countable (Set.countable_range (stepFn α))
      exact ⟨β, fun qn ↦ hβ (mem_range_self qn)⟩
    choose g hg using hbound
    have hcf : Order.cof OmegaOne ≠ ℵ₀ := cof_omegaOne_ne_aleph0
    let C1 : Set OmegaOne := {β | ∀ α < β, g α < β}
    have hC1 : IsClub C1 := IsClub.diag hcf fun α ↦ isClub_Ioi (g α)
    let CF : Set OmegaOne := (C1 ∩ {β | IsSuccLimit β}) ∩ Ioi (max α₁ α₂)
    have hCF : IsClub CF := (hC1.inter hcf isClub_limitStages).inter hcf (isClub_Ioi (max α₁ α₂))
    obtain ⟨γ, hγg, ⟨⟨hγC1, hγlim⟩, hγgt⟩⟩ := D.stationary F hCF
    change max α₁ α₂ < γ at hγgt
    have hα₁γ : α₁ < γ := lt_of_le_of_lt (le_max_left α₁ α₂) hγgt
    have hα₂γ : α₂ < γ := lt_of_le_of_lt (le_max_right α₁ α₂) hγgt
    have hγne : γ ≠ ⊥ := ne_of_gt (bot_le.trans_lt hγgt)
    have hbase : ∀ t ∈ K, NonCompactNear D (N D) γ (closureBelow (N D) γ (D.guess γ)) t := by
      intro t htK s k hs
      obtain ⟨δ, hδγ, hδs⟩ : ∃ δ < γ, ∀ w ∈ s, w.level < δ := by
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · exact ⟨⊥, hγlim.bot_lt, by simp⟩
        · let m := s.sup' hsne Point.level
          have hmγ : m < γ := (Finset.sup'_lt_iff hsne).2 fun w hw ↦ hs w hw
          exact ⟨Order.succ m, hγlim.succ_lt hmγ, fun w hw ↦
            Order.lt_succ_of_le (Finset.le_sup' Point.level hw)⟩
      let r : ℝ := 1 / (2 * (k + 1 : ℝ))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < r by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show (t : ℝ) - 1 / (n + 1 : ℝ) < (t : ℝ) by
          linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
      have htq : dist (t : ℝ) (q : ℝ) < 1 / (n + 1 : ℝ) := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hexB : ∃ p ∈ B (q, n), δ ≤ p.level := hB_unb (q, n) ⟨t, htK, htq⟩ δ
      let a : Point := Classical.choose hexB
      have haSpec := Classical.choose_spec hexB
      have ha_lt_γ : a.level < γ := by
        have h1 : a.level < stepFn δ (q, n) := by
          dsimp only [stepFn]
          rw [dite_eq_left_of_eq_true (eq_true hexB)]
          exact Order.lt_succ a.level
        exact h1.trans ((hg δ (q, n)).trans (hγC1 δ hδγ))
      have ha_mem : a ∈ closureBelow (N D) γ (D.guess γ) := by
        refine ⟨ha_lt_γ, fun m ↦ ⟨a, mem_N D a m, ?_⟩⟩
        rw [hγg]
        exact ⟨haSpec.1.1, ha_lt_γ⟩
      have ha_not : a ∉ ⋃ w ∈ s, N D w 0 := by
        intro hmem
        obtain ⟨w, hws, haw⟩ := mem_iUnion₂.1 hmem
        have hle : a.level ≤ w.level := by
          rcases sub_below_N D w 0 haw with hlt | rfl
          · exact le_of_lt hlt
          · exact le_rfl
        exact not_lt.2 haSpec.2 (lt_of_le_of_lt hle (hδs w hws))
      have ha_dist : dist (D.proj a) t < 1 / (k + 1 : ℝ) := by
        change dist (D.proj a : ℝ) (t : ℝ) < 1 / (k + 1 : ℝ)
        have htri := dist_triangle (D.proj a : ℝ) (q : ℝ) (t : ℝ)
        have hqsym : dist (q : ℝ) (t : ℝ) < 1 / (n + 1 : ℝ) := by rwa [dist_comm]
        have h2r : 2 * r = 1 / (k + 1 : ℝ) := by dsimp only [r]; field_simp
        linarith [haSpec.1.2]
      exact ⟨a, ha_mem, ha_not, ha_dist⟩
    have hdense : ∀ t ∈ K, ∀ ε > 0, ∃ ζ < γ, D.coord ζ ∈ K ∧ dist (D.coord ζ) t < ε := by
      intro t htK ε hε
      obtain ⟨u, huDK, huDist⟩ := hDK_dense t htK ε hε
      refine ⟨D.coord.symm u, (hα₂ (mem_image_of_mem D.coord.symm huDK)).trans hα₂γ, ?_, ?_⟩
      · simpa using hDK_sub huDK
      · simpa using huDist
    have hpersist := persist_nonCompactNear D hγne hbase hdense
    refine ⟨K, γ, hKcl, ?_⟩
    ext p
    simp only [Set.mem_sdiff, mem_preimage]
    refine and_congr_left fun hpNot ↦ ?_
    have hγp : γ ≤ Point.level p := not_lt.1 hpNot
    constructor
    · intro hpF
      rw [← hK_eq_α₁]
      exact subset_closure ⟨p, ⟨hpF, fun hlt ↦ hpNot (lt_trans hlt hα₁γ)⟩, rfl⟩
    · intro hpK
      have hp_cl : (p : SpaceOf D) ∈ closure (setOf D (D.guess γ)) :=
        (hpersist (Point.level p) hγp).2 p rfl hpK
      have hsub : setOf D (D.guess γ) ⊆ F := by
        change D.guess γ ⊆ F
        rw [hγg]
        exact inter_subset_left
      exact hF.closure_eq ▸ closure_mono hsub hp_cl

/-! ### Normality and perfect normality -/

/-- General countable open-cover separation lemma: if two sets are covered by countably many open
sets whose closures miss the other set, they can be separated by disjoint open sets. -/
private theorem exists_disjoint_open_of_countable_cover {X : Type*} [TopologicalSpace X]
    {A B : Set X} {U V : ℕ → Set X}
    (hUo : ∀ n, IsOpen (U n)) (hVo : ∀ n, IsOpen (V n))
    (hAU : A ⊆ ⋃ n, U n) (hBV : B ⊆ ⋃ n, V n)
    (hUB : ∀ n, Disjoint (closure (U n)) B) (hVA : ∀ n, Disjoint (closure (V n)) A) :
    ∃ G H : Set X, IsOpen G ∧ IsOpen H ∧ A ⊆ G ∧ B ⊆ H ∧ Disjoint G H := by
  let G : Set X := ⋃ n, U n \ ⋃ m ∈ Finset.range (n + 1), closure (V m)
  let H : Set X := ⋃ n, V n \ ⋃ m ∈ Finset.range (n + 1), closure (U m)
  refine ⟨G, H, ?_, ?_, ?_, ?_, ?_⟩
  · refine isOpen_iUnion fun n ↦ (hUo n).sdiff ?_
    exact (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ isClosed_closure
  · refine isOpen_iUnion fun n ↦ (hVo n).sdiff ?_
    exact (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ isClosed_closure
  · intro x hxA
    obtain ⟨n, hxn⟩ := mem_iUnion.1 (hAU hxA)
    refine mem_iUnion.2 ⟨n, hxn, ?_⟩
    intro hmem
    obtain ⟨m, _, hxm⟩ := mem_iUnion₂.1 hmem
    exact Set.disjoint_left.1 (hVA m) hxm hxA
  · intro x hxB
    obtain ⟨n, hxn⟩ := mem_iUnion.1 (hBV hxB)
    refine mem_iUnion.2 ⟨n, hxn, ?_⟩
    intro hmem
    obtain ⟨m, _, hxm⟩ := mem_iUnion₂.1 hmem
    exact Set.disjoint_left.1 (hUB m) hxm hxB
  · rw [Set.disjoint_left]
    intro x hxG hxH
    obtain ⟨n, hxUn, hxNotV⟩ := mem_iUnion.1 hxG
    obtain ⟨m, hxVm, hxNotU⟩ := mem_iUnion.1 hxH
    rcases le_total m n with hmn | hnm
    · exact hxNotV (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hmn),
        subset_closure hxVm⟩)
    · exact hxNotU (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hnm),
        subset_closure hxUn⟩)

private theorem exists_countable_cover_disjoint_closure (D : DiamondData)
    {A B : Set (SpaceOf D)} {KA KB WA : Set I} {α : OmegaOne}
    (hAcl : IsClosed A) (hBcl : IsClosed B) (hAB : Disjoint A B)
    (hAtail : A \ belowOf D α = projOf D ⁻¹' KA \ belowOf D α)
    (hBtail : B \ belowOf D α = projOf D ⁻¹' KB \ belowOf D α)
    (hWAo : IsOpen WA) (hKAWA : KA ⊆ WA) (hWAclKB : Disjoint (closure WA) KB) :
    ∃ U : ℕ → Set (SpaceOf D), (∀ n, IsOpen (U n)) ∧ A ⊆ ⋃ n, U n ∧
      ∀ n, Disjoint (closure (U n)) B := by
  classical
  let EB : Set (SpaceOf D) := B ∩ projOf D ⁻¹' closure WA
  have hEBcl : IsClosed EB := hBcl.inter (isClosed_closure.preimage (continuous_projOf D))
  have hEB_sub : EB ⊆ belowOf D α := by
    intro p ⟨hpB, hpW⟩
    by_contra hnot
    have hm : p ∈ B \ belowOf D α := ⟨hpB, hnot⟩
    rw [hBtail] at hm
    exact Set.disjoint_left.1 hWAclKB hpW hm.1
  have hEBcomp : IsCompact EB :=
    isCompact_of_isClosed_of_countable D hEBcl ((countable_below α).mono hEB_sub)
  have hEB_sep : ∀ y : EB, ∃ k : ℕ, Disjoint (nhdSet D y.val k) A := fun y ↦ by
    have hyA : y.val ∉ A := Set.disjoint_right.1 hAB y.property.1
    obtain ⟨k, _, hk⟩ := (nhds_hasBasis_nhdSet D y.val).mem_iff.1 (hAcl.isOpen_compl.mem_nhds hyA)
    exact ⟨k, Set.disjoint_left.2 fun z hz hzA ↦ hk hz hzA⟩
  choose kB hkB using hEB_sep
  obtain ⟨sB, hsB⟩ := hEBcomp.elim_finite_subcover (fun y : EB ↦ nhdSet D y.val (kB y))
    (fun y ↦ isOpen_nhdSet D y.val (kB y))
    (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_N D y (kB ⟨y, hy⟩)⟩)
  let DB : Set (SpaceOf D) := ⋃ y ∈ sB, nhdSet D y.val (kB y)
  have hDBo : IsOpen DB := isOpen_biUnion fun y _ ↦ isOpen_nhdSet D y.val (kB y)
  have hDBc : IsClosed DB :=
    (Finset.finite_toSet sB).isClosed_biUnion fun y _ ↦ isClosed_nhdSet D y.val (kB y)
  have hDBA : Disjoint DB A := disjoint_iUnion₂_left.2 fun y _ ↦ hkB y
  let Otail : Set (SpaceOf D) := projOf D ⁻¹' WA \ DB
  have hOtail_o : IsOpen Otail := (hWAo.preimage (continuous_projOf D)).sdiff hDBc
  have hOtail_cl : Disjoint (closure Otail) B := by
    have hsub1 : closure Otail ⊆ projOf D ⁻¹' closure WA \ DB := by
      refine closure_minimal (fun p ⟨hpW, hpDB⟩ ↦ ⟨subset_closure hpW, hpDB⟩) ?_
      exact (isClosed_closure.preimage (continuous_projOf D)).sdiff hDBo
    rw [Set.disjoint_left]
    intro p hpCl hpB
    have h1 := hsub1 hpCl
    exact h1.2 (hsB ⟨hpB, h1.1⟩)
  let Asmall : Set (SpaceOf D) := A ∩ belowOf D α
  have hAsmall_c : Asmall.Countable := (countable_below α).mono inter_subset_right
  have hpt : ∀ x : SpaceOf D, x ∈ Asmall → ∃ k : ℕ, Disjoint (nhdSet D x k) B := fun x hx ↦ by
    have hxB : x ∉ B := Set.disjoint_left.1 hAB hx.1
    obtain ⟨k, _, hk⟩ := (nhds_hasBasis_nhdSet D x).mem_iff.1 (hBcl.isOpen_compl.mem_nhds hxB)
    exact ⟨k, Set.disjoint_left.2 fun z hz hzB ↦ hk hz hzB⟩
  let family : Set (Set (SpaceOf D)) :=
    insert Otail
      ((fun x : Asmall ↦ nhdSet D x.val (Classical.choose (hpt x.val x.property))) '' univ)
  have hfam_c : family.Countable := by
    have : Countable Asmall := Set.countable_coe_iff.2 hAsmall_c
    exact (Set.countable_univ.image _).insert Otail
  have hfam_ne : family.Nonempty := ⟨Otail, mem_insert _ _⟩
  obtain ⟨U, hUrange⟩ := hfam_c.exists_eq_range hfam_ne
  refine ⟨U, ?_, ?_, ?_⟩
  · intro n
    have hmem : U n ∈ family := hUrange.symm ▸ mem_range_self n
    rcases mem_insert_iff.1 hmem with hEq | ⟨x, _, hEq⟩
    · rw [hEq]; exact hOtail_o
    · rw [← hEq]; exact isOpen_nhdSet D x.val _
  · intro p hpA
    by_cases hpα : p ∈ belowOf D α
    · let x : Asmall := ⟨p, hpA, hpα⟩
      have hmem : nhdSet D x.val (Classical.choose (hpt x.val x.property)) ∈ range U := by
        rw [← hUrange]
        exact Or.inr ⟨x, mem_univ x, rfl⟩
      obtain ⟨n, hn⟩ := hmem
      exact mem_iUnion.2 ⟨n, hn.symm ▸ mem_N D p _⟩
    · have hm : p ∈ A \ belowOf D α := ⟨hpA, hpα⟩
      rw [hAtail] at hm
      have hpO : p ∈ Otail := ⟨hKAWA hm.1, Set.disjoint_right.1 hDBA hpA⟩
      have hmem : Otail ∈ range U := by rw [← hUrange]; exact mem_insert _ _
      obtain ⟨n, hn⟩ := hmem
      exact mem_iUnion.2 ⟨n, hn.symm ▸ hpO⟩
  · intro n
    have hmem : U n ∈ family := hUrange.symm ▸ mem_range_self n
    rcases mem_insert_iff.1 hmem with hEq | ⟨x, _, hEq⟩
    · rw [hEq]; exact hOtail_cl
    · rw [← hEq, (isClosed_nhdSet D x.val _).closure_eq]
      exact Classical.choose_spec (hpt x.val x.property)

/-- `SpaceOf D` is normal. -/
instance instNormalSpaceSpaceOf (D : DiamondData) : NormalSpace (SpaceOf D) := by
  classical
  refine ⟨fun F₁ F₂ hF₁ hF₂ hdisj ↦ ?_⟩
  obtain ⟨K₁, α₁, hK₁cl, htail₁⟩ := exists_closed_tail D hF₁
  obtain ⟨K₂, α₂, hK₂cl, htail₂⟩ := exists_closed_tail D hF₂
  let α : OmegaOne := max α₁ α₂
  have hF₁_tail : F₁ \ belowOf D α = projOf D ⁻¹' K₁ \ belowOf D α := by
    ext p
    simp only [Set.mem_sdiff]
    refine and_congr_left fun hnot ↦ ?_
    have h1 : p ∉ belowOf D α₁ := fun h ↦ hnot (lt_of_lt_of_le h (le_max_left α₁ α₂))
    have hmem : p ∈ F₁ \ belowOf D α₁ ↔ p ∈ projOf D ⁻¹' K₁ \ belowOf D α₁ := by rw [htail₁]
    simpa [h1] using hmem
  have hF₂_tail : F₂ \ belowOf D α = projOf D ⁻¹' K₂ \ belowOf D α := by
    ext p
    simp only [Set.mem_sdiff]
    refine and_congr_left fun hnot ↦ ?_
    have h2 : p ∉ belowOf D α₂ := fun h ↦ hnot (lt_of_lt_of_le h (le_max_right α₁ α₂))
    have hmem : p ∈ F₂ \ belowOf D α₂ ↔ p ∈ projOf D ⁻¹' K₂ \ belowOf D α₂ := by rw [htail₂]
    simpa [h2] using hmem
  have hKdisj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    let ξ := D.coord.symm t
    let p0 : Point := ⟨max α ξ, ξ, 0, le_max_right α ξ⟩
    let p : SpaceOf D := p0
    have hpNot : p ∉ belowOf D α := not_lt.2 (le_max_left α ξ)
    have hp_proj : projOf D p = t := D.coord.apply_symm_apply t
    have hm1 : p ∈ projOf D ⁻¹' K₁ \ belowOf D α := ⟨by rwa [mem_preimage, hp_proj], hpNot⟩
    rw [← hF₁_tail] at hm1
    have hm2 : p ∈ projOf D ⁻¹' K₂ \ belowOf D α := ⟨by rwa [mem_preimage, hp_proj], hpNot⟩
    rw [← hF₂_tail] at hm2
    exact Set.disjoint_left.1 hdisj hm1.1 hm2.1
  obtain ⟨W₁', W₂', hW₁'o, hW₂'o, hK₁W₁', hK₂W₂', hW'disj⟩ :=
    normal_separation hK₁cl hK₂cl hKdisj
  obtain ⟨W₁, hW₁o, hK₁W₁, hW₁cl⟩ := normal_exists_closure_subset hK₁cl hW₁'o hK₁W₁'
  obtain ⟨W₂, hW₂o, hK₂W₂, hW₂cl⟩ := normal_exists_closure_subset hK₂cl hW₂'o hK₂W₂'
  have hW₁cl_disj : Disjoint (closure W₁) K₂ :=
    (hW'disj.mono_left hW₁cl).mono_right hK₂W₂'
  have hW₂cl_disj : Disjoint (closure W₂) K₁ :=
    (hW'disj.symm.mono_left hW₂cl).mono_right hK₁W₁'
  obtain ⟨U, hUo, hF₁U, hUB⟩ :=
    exists_countable_cover_disjoint_closure D hF₁ hF₂ hdisj hF₁_tail hF₂_tail
      hW₁o hK₁W₁ hW₁cl_disj
  obtain ⟨V, hVo, hF₂V, hVA⟩ :=
    exists_countable_cover_disjoint_closure D hF₂ hF₁ hdisj.symm hF₂_tail hF₁_tail
      hW₂o hK₂W₂ hW₂cl_disj
  exact exists_disjoint_open_of_countable_cover hUo hVo hF₁U hF₂V hUB hVA

/-- `SpaceOf D` is perfectly normal. -/
instance instPerfectlyNormalSpaceSpaceOf (D : DiamondData) : PerfectlyNormalSpace (SpaceOf D) where
  closed_gdelta F hF := by
    obtain ⟨K, α, hKcl, htail⟩ := exists_closed_tail D hF
    obtain ⟨G, hGo, hGK⟩ := isGδ_iff_eq_iInter_nat.1 hKcl.isGδ
    let U₁ : Set (SpaceOf D) := ⋂ n : ℕ, projOf D ⁻¹' G n ∪ belowOf D α
    let U₂ : Set (SpaceOf D) := ⋂ x ∈ Fᶜ ∩ belowOf D α, ({x} : Set (SpaceOf D))ᶜ
    have hU₁ : IsGδ U₁ := IsGδ.iInter_of_isOpen fun n ↦
      ((hGo n).preimage (continuous_projOf D)).union (isOpen_belowOf D α)
    have hU₂ : IsGδ U₂ :=
      IsGδ.biInter_of_isOpen ((countable_below α).mono inter_subset_right) fun _ _ ↦
        isClosed_singleton.isOpen_compl
    have hFeq : F = U₁ ∩ U₂ := by
      ext p
      simp only [U₁, U₂, mem_inter_iff, mem_iInter, mem_union, mem_preimage, mem_compl_iff,
        mem_singleton_iff]
      constructor
      · intro hpF
        refine ⟨fun n ↦ ?_, fun x ⟨hxF, _⟩ hpx ↦ hxF (hpx ▸ hpF)⟩
        by_cases hpα : p ∈ belowOf D α
        · exact Or.inr hpα
        · left
          have hm : p ∈ F \ belowOf D α := ⟨hpF, hpα⟩
          rw [htail] at hm
          exact (hGK.symm ▸ iInter_subset G n) hm.1
      · rintro ⟨h1, h2⟩
        by_cases hpα : p ∈ belowOf D α
        · by_contra hpF
          exact h2 p ⟨hpF, hpα⟩ rfl
        · have hpK : projOf D p ∈ K := by
            rw [hGK]
            refine mem_iInter.2 fun n ↦ ?_
            exact (h1 n).resolve_right hpα
          have hm : p ∈ projOf D ⁻¹' K \ belowOf D α := ⟨hpK, hpα⟩
          rw [← htail] at hm
          exact hm.1
    rw [hFeq]
    exact hU₁.inter hU₂

/-! ### Failure of strong zero-dimensionality -/

/-- The disjoint closed fibres over `0` and `1` cannot be separated by a clopen set. -/
theorem not_clopen_sep_zero_one (D : DiamondData) :
    ¬ ∃ C : Set (SpaceOf D), IsClopen C ∧
      projOf D ⁻¹' {(0 : I)} ⊆ C ∧ Disjoint C (projOf D ⁻¹' {(1 : I)}) := by
  rintro ⟨C, hCclop, h0C, hC1⟩
  obtain ⟨K₁, α₁, hK₁cl, htail₁⟩ := exists_closed_tail D hCclop.isClosed
  obtain ⟨K₂, α₂, hK₂cl, htail₂⟩ := exists_closed_tail D hCclop.isOpen.isClosed_compl
  let α : OmegaOne := max α₁ α₂
  have hpt : ∀ t : I, (t ∈ K₁ ↔ t ∉ K₂) ∧ (t ∈ K₁ ∨ t ∈ K₂) := fun t ↦ by
    let ξ := D.coord.symm t
    let p0 : Point := ⟨max α ξ, ξ, 0, le_max_right α ξ⟩
    let p : SpaceOf D := p0
    have hp_proj : projOf D p = t := D.coord.apply_symm_apply t
    have hpNot₁ : p ∉ belowOf D α₁ :=
      not_lt.2 ((le_max_left α₁ α₂).trans (le_max_left α ξ))
    have hpNot₂ : p ∉ belowOf D α₂ :=
      not_lt.2 ((le_max_right α₁ α₂).trans (le_max_left α ξ))
    have h1 : p ∈ C ↔ t ∈ K₁ := by
      have h : p ∈ C \ belowOf D α₁ ↔ p ∈ projOf D ⁻¹' K₁ \ belowOf D α₁ := by rw [htail₁]
      simpa [hpNot₁, hp_proj] using h
    have h2 : p ∉ C ↔ t ∈ K₂ := by
      have h : p ∈ Cᶜ \ belowOf D α₂ ↔ p ∈ projOf D ⁻¹' K₂ \ belowOf D α₂ := by rw [htail₂]
      simpa [hpNot₂, hp_proj] using h
    constructor
    · rw [← h1, ← h2, not_not]
    · rw [← h1, ← h2]; exact em (p ∈ C)
  have h0K₁ : (0 : I) ∈ K₁ := by
    let ξ := D.coord.symm (0 : I)
    let p0 : Point := ⟨max α ξ, ξ, 0, le_max_right α ξ⟩
    let p : SpaceOf D := p0
    have hp0 : projOf D p = 0 := D.coord.apply_symm_apply 0
    have hpC : p ∈ C := h0C hp0
    have hpNot₁ : p ∉ belowOf D α₁ :=
      not_lt.2 ((le_max_left α₁ α₂).trans (le_max_left α ξ))
    have hm : p ∈ C \ belowOf D α₁ := ⟨hpC, hpNot₁⟩
    rw [htail₁] at hm
    have hpK : projOf D p ∈ K₁ := hm.1
    rwa [hp0] at hpK
  have h1K₂ : (1 : I) ∈ K₂ := by
    let ξ := D.coord.symm (1 : I)
    let p0 : Point := ⟨max α ξ, ξ, 0, le_max_right α ξ⟩
    let p : SpaceOf D := p0
    have hp1 : projOf D p = 1 := D.coord.apply_symm_apply 1
    have hpC : p ∉ C := fun h ↦ Set.disjoint_left.1 hC1 h hp1
    have hpNot₂ : p ∉ belowOf D α₂ :=
      not_lt.2 ((le_max_right α₁ α₂).trans (le_max_left α ξ))
    have hm : p ∈ Cᶜ \ belowOf D α₂ := ⟨hpC, hpNot₂⟩
    rw [htail₂] at hm
    have hpK : projOf D p ∈ K₂ := hm.1
    rwa [hp1] at hpK
  have hK₁o : IsOpen K₁ := by
    have heq : K₁ = K₂ᶜ := by ext t; exact (hpt t).1
    rw [heq]
    exact hK₂cl.isOpen_compl
  have hK₂o : IsOpen K₂ := by
    have heq : K₂ = K₁ᶜ := by
      ext t
      exact ⟨fun h h1 ↦ ((hpt t).1.1 h1) h, fun h ↦ (hpt t).2.resolve_left h⟩
    rw [heq]
    exact hK₁cl.isOpen_compl
  obtain ⟨t, -, ht₁, ht₂⟩ :=
    isPreconnected_univ K₁ K₂ hK₁o hK₂o (fun t _ ↦ (hpt t).2)
      ⟨0, mem_univ 0, h0K₁⟩ ⟨1, mem_univ 1, h1K₂⟩
  exact (hpt t).1.1 ht₁ ht₂

end TopologyByExample.Conj3ScatteredNormalZD
