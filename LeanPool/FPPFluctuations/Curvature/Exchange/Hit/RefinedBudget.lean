/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ThreeGaps
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.OuterMarks
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RowCoordinates
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RowTime
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.EndpointBounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RowForcing
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Incoming
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.CoreIndices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The refined budget after following the four prescribed curves (pl:4821–4824). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set
open scoped BigOperators

/-- After all four caps, apply the channel prescriptions before using the smaller exterior and
gap floors. Only the witness height bound determines the square for this second pass. -/
theorem hit_finish_prescribed_rows {L d : ℕ} {κ : OptionKind}
    (μ : PtNorm 1) (t r ε H M C₂ : ℝ) (pr : LayerProblem) (o : Site)
    (hL : 1 ≤ L) (hr : 0 < r) (htime : ε + (L : ℝ) / r < 1)
    (hM : 1 ≤ M)
    (hspan : ∀ i : Fin 4, (rowLayers L r i : ℝ) * L = rowLength i * r)
    (hstart : ∀ i : Fin 4, (((rowCut L r o i - o.1 : ℤ) * L : ℤ) : ℝ) = rowStart i * r)
    (J : Cls) (W : OptionWalk L d pr.m o.1 κ) (ω aux : Config 1)
    (hy : W.y₀ ∈ pr.grp J)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
    (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (hy₁ : ∀ J, |y₁ J| ≤ M) (hy₂ : ∀ J, |y₂ J| ≤ M) (hy₃ : |y₃| ≤ M) (hy₄ : |y₄| ≤ M)
    (hrows : RowsPrescribed μ t r L d o S H ε box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω)
    (herr : (ε + ε * (M + 1)) + (ε + 2 * ε * (M + 1)) ≤ 1)
    (D A E base c₀ : ℝ)
    (hQ : 0 < scaleR μ r t)
    (hcomp : optionValue μ t L d pr J ω aux W ≤
      ((base + (-(∑ j, S j) + 1) * scaleR μ r t : ℝ) : EReal))
    (l u : Fin 4 → ℕ) (ho₀ : u 0 ≤ l 1) (ho₁ : u 2 ≤ l 3)
    (hcaps : ∀ j, l j < u j ∧
      if j < 2 then HitVisitInterval L (box j) (rowCut L r o j) (rowCut L r o j + rowLayers L r j)
        W.pre (l j) (u j) ∧ segmentReduced μ t ω W.pre (l j) (u j) ≤ (-S j + H) * scaleR μ r t
      else HitVisitInterval L (box j) (rowCut L r o j) (rowCut L r o j + rowLayers L r j)
        W.post (l j) (u j) ∧ segmentReduced μ t ω W.post (l j) (u j) ≤ (-S j + H) * scaleR μ r t)
    (hvisits : ∀ j n, HitOptionPosition.VisitsAt W (box j) n →
      (HitOptionPosition.ofRow j (l j)).index W ≤ n ∧ n < (HitOptionPosition.ofRow j (u j)).index W)
    (hfloor : ∀ j, (-S j - A) * scaleR μ r t ≤ (HitOptionPosition.ofRow j (u j)).cost μ t W ω aux -
        (HitOptionPosition.ofRow j (l j)).cost μ t W ω aux) :
    let O := siteVertex L d o
    let central := fun v : Vertex 1 => |scaledU O r v| ≤ 1 ∧ |scaledY μ t O r v| ≤ D + 2
    let InSq := fun v : Vertex 1 => |scaledU O r v| ≤ 2 ∧ |scaledY μ t O r v| ≤ M + ε
    let cap := (1 + 4 * A + 4 * E) * scaleR μ r t
    ∀ p q : HitOptionPosition,
      p.IsMarked W box central → q.IsMarked W box central →
      (∀ n, hitOptionMark W box central n → p.index W ≤ n ∧ n ≤ q.index W) →
      p.index W ≤ l 0 → (HitOptionPosition.post (u 3)).index W ≤ q.index W →
      (InSq (p.vertex W) → InSq (q.vertex W) →
        -E * scaleR μ r t ≤ pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) + p.cost μ
        t W ω aux - base + c₀ ∧
        -E * scaleR μ r t ≤ HitOptionPosition.totalCost μ t W ω aux - q.cost μ t W ω aux -
          (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) - c₀) →
      (∀ p q : HitOptionPosition, p.InSupport W → p.index W ≤ q.index W → p.NoVisitBetween W box q →
        InSq (p.vertex W) → InSq (q.vertex W) →
        -E * scaleR μ r t ≤ q.cost μ t W ω aux - p.cost μ t W ω aux) →
      (∀ a b : ℕ, a ≤ b → b ≤ W.pre.length →
        (HitOptionPosition.pre a).NoVisitBetween W box (.pre b) →
        InSq (W.pre.getVert a) → InSq (W.pre.getVert b) →
        |scaledU O r (W.pre.getVert b) - scaledU O r (W.pre.getVert a)| ≤ 2 * ε →
        segmentReduced μ t ω W.pre a b ≤ cap →
        |scaledY μ t O r (W.pre.getVert b) - scaledY μ t O r (W.pre.getVert a)| < 1) →
      (∀ b a : ℕ,
        (HitOptionPosition.pre b).NoVisitBetween W box (.post a) →
        InSq (W.pre.getVert b) → InSq (W.post.getVert a) →
        kernelCost μ t ω (W.pre.drop b) + kernelCost μ t (κ.field L t d o.1 ω aux) W.mid +
          kernelCost μ t ω (W.post.take a) ≤ cap →
        (∀ n, b ≤ n → n ≤ W.pre.length → |scaledY μ t O r (W.pre.getVert n)| ≤ C₂) ∧
        (∀ v ∈ W.mid.support, |scaledY μ t O r v| ≤ C₂) ∧
        (∀ n, n ≤ a → |scaledY μ t O r (W.post.getVert n)| ≤ C₂)) →
      (∃ j, IsRowDecomposition μ t r L d o S H ε box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω W
        j (l 0) (u 0) (l 1) (u 1) (l 2) (u 2) (l 3) (u 3)) ∧
      ∀ j a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃,
        IsRowDecomposition μ t r L d o S H ε box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω W
          j a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
        (∀ n, b₁ ≤ n → n ≤ W.pre.length → |scaledY μ t O r (W.pre.getVert n)| ≤ C₂) ∧
        (∀ v ∈ W.mid.support, |scaledY μ t O r v| ≤ C₂) ∧
        (∀ n, n ≤ a₂ → |scaledY μ t O r (W.post.getVert n)| ≤ C₂) := by
  intro O central InSq cap p q hp hq _hext hpOrd hqOrd hExterior hgap hMotion hCore
  have h0 : (0 : Fin 4) < 2 := by decide
  have h1 : (1 : Fin 4) < 2 := by decide
  have h2 : ¬ (2 : Fin 4) < 2 := by decide
  have h3 : ¬ (3 : Fin 4) < 2 := by decide
  obtain ⟨hl₀, c₀'⟩ := hcaps 0
  obtain ⟨hl₁, c₁'⟩ := hcaps 1
  obtain ⟨hl₂, c₂'⟩ := hcaps 2
  obtain ⟨hl₃, c₃'⟩ := hcaps 3
  rw [ite_eq_left h0] at c₀'
  rw [ite_eq_left h1] at c₁'
  rw [ite_eq_right h2] at c₂'
  rw [ite_eq_right h3] at c₃'
  obtain ⟨hp₀, hp₁, hp₂, hp₃⟩ := hrows
  obtain ⟨j₀, h₀⟩ := HitVisitInterval.follows_curve μ t r 1 (S 0) H ε L _ _ _ _ _ _ ω
    hp₀ hQ W.pre c₀'.1 hl₀ c₀'.2
  obtain ⟨j₁, h₁⟩ := HitVisitInterval.follows_curve μ t r (1 / 2) (S 1) H ε L _ _ _ _ _ _ ω
    hp₁ hQ W.pre c₁'.1 hl₁ c₁'.2
  obtain ⟨_, h₂⟩ := HitVisitInterval.follows_curve μ t r (1 / 2) (S 2) H ε L _ _ _ _ _ _ ω
    hp₂ hQ W.post c₂'.1 hl₂ c₂'.2
  obtain ⟨_, h₃⟩ := HitVisitInterval.follows_curve μ t r 1 (S 3) H ε L _ _ _ _ _ _ ω
    hp₃ hQ W.post c₃'.1 hl₃ c₃'.2
  have hl (j : Fin 4) : l j ≤ u j := (hcaps j).1.le
  have hb₀ := h₀.2.1
  have hb₁ := h₁.2.1
  have hb₂ := h₂.2.1
  have hb₃ := h₃.2.1
  have hside (J : Cls) : |sideHeight J| ≤ M := by cases J <;> simpa [sideHeight] using hM
  have hz : |(0 : ℝ)| ≤ M := by simpa only [abs_zero] using zero_le_one.trans hM
  have hu₀ n (ha : l 0 ≤ n) (hb : n ≤ u 0) :=
    hit_row_segment_scaledU μ t r o 0 hL hr (hspan 0) (hstart 0) h₀ ha hb
  have hu₁ n (ha : l 1 ≤ n) (hb : n ≤ u 1) :=
    hit_row_segment_scaledU μ t r o 1 hL hr (hspan 1) (hstart 1) h₁ ha hb
  have hu₂ n (ha : l 2 ≤ n) (hb : n ≤ u 2) :=
    hit_row_segment_scaledU μ t r o 2 hL hr (hspan 2) (hstart 2) h₂ ha hb
  have hu₃ n (ha : l 3 ≤ n) (hb : n ≤ u 3) :=
    hit_row_segment_scaledU μ t r o 3 hL hr (hspan 3) (hstart 3) h₃ ha hb
  have hh₀ n (ha : l 0 ≤ n) (hb : n ≤ u 0) : |scaledY μ t O r (W.pre.getVert n)| ≤ M + ε :=
    hit_row_segment_height (α := 1) hr hL o 0 (hspan 0) (hy₁ _) (hside _) (by norm_num : (0 : ℝ) ≤
    1)
      (by norm_num : (1 : ℝ) * 1 = 1) (by simpa only [one_mul] using h₀) ha hb
  have hh₁ n (ha : l 1 ≤ n) (hb : n ≤ u 1) : |scaledY μ t O r (W.pre.getVert n)| ≤ M + ε :=
    hit_row_segment_height (α := (1 / 2)) hr hL o 1 (hspan 1) (hside _) (hy₂ _) (by norm_num : (0 :
    ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) * (1 / 2) = 1) h₁ ha hb
  have hh₂ n (ha : l 2 ≤ n) (hb : n ≤ u 2) : |scaledY μ t O r (W.post.getVert n)| ≤ M + ε :=
    hit_row_segment_height (α := (1 / 2)) hr hL o 2 (hspan 2) hy₃ hz (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) * (1 / 2) = 1) h₂ ha hb
  have hh₃ n (ha : l 3 ≤ n) (hb : n ≤ u 3) : |scaledY μ t O r (W.post.getVert n)| ≤ M + ε :=
    hit_row_segment_height (α := 1) hr hL o 3 (hspan 3) hz hy₄ (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) * 1 = 1) (by simpa only [one_mul] using h₃) ha hb
  have sq₀ n (ha : l 0 ≤ n) (hb : n ≤ u 0) : InSq (W.pre.getVert n) := by
    refine ⟨abs_le.mpr ?_, hh₀ n ha hb⟩
    have hu := hu₀ n ha hb
    norm_num [rowStart, rowLength] at hu
    exact ⟨hu.1, hu.2.trans (by norm_num)⟩
  have sq₁ n (ha : l 1 ≤ n) (hb : n ≤ u 1) : InSq (W.pre.getVert n) := by
    refine ⟨abs_le.mpr ?_, hh₁ n ha hb⟩
    have hu := hu₁ n ha hb
    norm_num [rowStart, rowLength] at hu
    constructor <;> linarith only [hu.1, hu.2]
  have sq₂ n (ha : l 2 ≤ n) (hb : n ≤ u 2) : InSq (W.post.getVert n) := by
    refine ⟨abs_le.mpr ?_, hh₂ n ha hb⟩
    have hu := hu₂ n ha hb
    norm_num [rowStart, rowLength] at hu
    constructor <;> linarith only [hu.1, hu.2]
  have sq₃ n (ha : l 3 ≤ n) (hb : n ≤ u 3) : InSq (W.post.getVert n) := by
    refine ⟨abs_le.mpr ?_, hh₃ n ha hb⟩
    have hu := hu₃ n ha hb
    norm_num [rowStart, rowLength] at hu
    exact ⟨(by norm_num : (-2 : ℝ) ≤ 1).trans hu.1, hu.2⟩
  have ht₀ := h₀
  have ht₁ := h₁
  have ht₃ := h₃
  obtain ⟨_, _, _, _, _, _, _, _, _, hStart₀, hEnd₀, _, _⟩ := ht₀
  obtain ⟨_, _, _, _, _, _, _, _, _, hStart₁, _, _, _⟩ := ht₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEnd₃, _, _⟩ := ht₃
  have hlo : scaledU O r (W.pre.getVert (l 0)) ≤ -2 + ε := by
    rw [hit_scaledU_add_channelTime r L d o 0 _ hr.ne' (hstart 0)]
    exact add_le_add_right hStart₀ _
  have hhi : 2 - ε ≤ scaledU O r (W.post.getVert (u 3)) := by
    rw [hit_scaledU_add_channelTime r L d o 3 _ hr.ne' (hstart 3)]
    have hh := hEnd₃
    norm_num [rowStart] at hh ⊢
    linarith only [hh]
  have hvall j n (hv : HitOptionPosition.VisitsAt W (box j) n) :
      l 0 ≤ n ∧ n < (HitOptionPosition.post (u 3)).index W := by
    have hh := hvisits j n hv
    have cases4 (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
    rcases cases4 j with rfl | rfl | rfl | rfl
    all_goals simp only [HitOptionPosition.ofRow, ite_eq_left h0, ite_eq_left h1,
      ite_eq_right h2, ite_eq_right h3, HitOptionPosition.index] at hh ⊢
    all_goals omega
  obtain ⟨rfl, rfl⟩ := hit_extremal_positions_eq_outer μ t r D ε o W box hL hr htime _ _
    (hl₀.le.trans hb₀) ((Nat.zero_lt_of_lt hl₀).trans_le hb₀) ((Nat.zero_lt_of_lt hl₃).trans_le hb₃)
    hlo hhi hvall p q hp hq hpOrd hqOrd
  obtain ⟨hPre, hPost⟩ := hExterior (sq₀ _ le_rfl hl₀.le) (sq₃ _ hl₃.le le_rfl)
  rw [(HitOptionPosition.totalCost_sub_cost μ t W ω aux (u 3)).2.2] at hPost
  obtain ⟨no₀, no₁, no₂⟩ := hit_three_joining_gaps_box_free W box l u hb₀ (hl₁.le.trans hb₁) hb₁
    (hl₂.le.trans hb₂) hb₂ (hl₃.le.trans hb₃) hl ho₀ ho₁ hvisits
  have g₀ := hgap (.pre (u 0)) (.pre (l 1)) hb₀ ho₀ no₀ (sq₀ _ hl₀.le le_rfl) (sq₁ _ le_rfl hl₁.le)
  have g₁ := hgap (.pre (u 1)) (.post (l 2)) hb₁ (by simp only [HitOptionPosition.index]; omega) no₁
    (sq₁ _ hl₁.le le_rfl) (sq₂ _ le_rfl hl₂.le)
  have g₂ := hgap (.post (u 2)) (.post (l 3)) hb₂ (Nat.add_le_add_left ho₁ _) no₂
    (sq₂ _ hl₂.le le_rfl) (sq₃ _ le_rfl hl₃.le)
  obtain ⟨hIncomingCost, hCentralCost, _⟩ :=
    hit_three_joining_gaps_caps μ t pr J W ω aux htangent hy l u hl ho₀ ho₁
      S _ A E base c₀ hcomp hfloor hPre hPost g₀ g₁ g₂
  have hgTime := hit_incoming_gap_time r ε L d o _ _ hr
    (hstart 0) (by simpa [rowStart] using hstart 1) hEnd₀
    (hit_row_time_interval μ t r 1 hr hL (hspan 0) h₀ _ hl₀.le le_rfl).2
    (hit_row_time_interval μ t r (1 / 2) hr hL (hspan 1) h₁ _ le_rfl hl₁.le).1
    hStart₁
  have hmotion := hMotion _ _ ho₀ (hl₁.le.trans hb₁) no₀
    (sq₀ _ hl₀.le le_rfl) (sq₁ _ le_rfl hl₁.le) hgTime hIncomingCost
  have heq := hit_incoming_segments_same_curve μ t r ε (M + 1) o hr hL
    (by simpa [rowLength] using hspan 0) (hspan 1)
    box y₁ y₂ _ _ H _ _ ω W.pre j₀ j₁ h₀ h₁
    ((abs_sub _ _).trans (add_le_add (hy₁ _) (by cases clsOf j₀ <;> norm_num [sideHeight])))
    ((abs_sub _ _).trans (add_le_add (hy₂ _) (by cases clsOf j₁ <;> norm_num [sideHeight]))) herr
    hmotion
  subst j₁
  have hdecomp : IsRowDecomposition μ t r L d o S H ε box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω W
      j₀ (l 0) (u 0) (l 1) (u 1) (l 2) (u 2) (l 3) (u 3) :=
    ⟨ho₀, ho₁, h₀, h₁, h₂, h₃⟩
  refine ⟨⟨j₀, hdecomp⟩, ?_⟩
  intro j a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hj
  obtain ⟨hB, hA⟩ := hit_row_decomposition_core_indices_unique μ t r L d o S H ε box y₁ x₁ y₂ x₂
    y₃ z₃ y₄ z₄ ω W hdecomp hj
  rw [← hB, ← hA]
  exact hCore _ _ no₁ (sq₁ _ hl₁.le le_rfl) (sq₂ _ le_rfl hl₂.le) hCentralCost

end FPPCurvature
