/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcLikeApproximation
public import LeanPool.TopologyByExample.Theorems.InverseApproximationLimit

/-!
# Constructing the finite stages of an arc-like inverse sequence

At each stage, a sufficiently fine interval map approximates the previous
one after a newly constructed bonding map. Uniform continuity controls all
finitely many earlier coordinate compositions. New separation radii are
chosen using compactness and the shrinking fibers.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval
open TopologyByExample.InverseApproximation

namespace TopologyByExample.ArcLike

/-- Onto interval maps exist with arbitrarily small fibers. -/
def HasIntervalMaps (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ε > 0, ∃ g : C(X, I), Function.Surjective g ∧ HasSmallFibers g ε

/-- Compact small fibers give a strict positive separation radius for far apart points. -/
theorem HasSmallFibers.exists_separation_radius {X Y : Type*} [MetricSpace X]
    [CompactSpace X] [MetricSpace Y] {g : C(X, Y)} {ε : ℝ} (hsmall : HasSmallFibers g ε) :
    ∃ r > 0, r ≤ 1 / 8 ∧ ∀ x y, ε ≤ dist x y → 2 * r < dist (g x) (g y) := by
  obtain ⟨δ, hδ, hcontrol⟩ := hsmall.exists_uniform_control g.continuous
  refine ⟨min (δ / 4) (1 / 8), by positivity, min_le_right _ _, fun x y hxy ↦ ?_⟩
  have hbound : δ ≤ dist (g x) (g y) := by
    by_contra h
    exact not_lt_of_ge hxy (hcontrol x y (lt_of_not_ge h))
  linarith [min_le_left (δ / 4) ((1 : ℝ) / 8)]

/-- A finite stage stores its current interval map and all earlier coordinate compositions. -/
structure Stage (X : Type*) [MetricSpace X] (n : ℕ) where
  /-- The current onto interval map. -/
  map : C(X, I)
  /-- The current map is onto. -/
  onto : Function.Surjective map
  /-- The fibers shrink with the stage index. -/
  small : HasSmallFibers map (1 / ((n : ℝ) + 1))
  /-- Earlier coordinate compositions, with irrelevant entries after n. -/
  earlier : ℕ → C(I, I)
  /-- The current coordinate composition is the identity. -/
  earlier_self : earlier n = ContinuousMap.id I
  /-- Stored separation radii, with irrelevant entries after n. -/
  radius : ℕ → ℝ
  /-- All stored radii are positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Uniformly small errors keep every eventual coordinate image nondegenerate. -/
  radius_small : ∀ i, radius i ≤ 1 / 8
  /-- The current radius separates points at the current fiber scale. -/
  separates : ∀ x y, 1 / ((n : ℝ) + 1) ≤ dist x y →
    2 * radius n < dist (map x) (map y)

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Arc-like interval maps supply an initial finite stage. -/
theorem exists_initial_stage (hX : HasIntervalMaps X) : Nonempty (Stage X 0) := by
  obtain ⟨g, hg, hsmall⟩ := hX 1 zero_lt_one
  obtain ⟨r, hr, hrsmall, hsep⟩ := hsmall.exists_separation_radius
  exact ⟨{ map := g
           onto := hg
           small := by simpa using hsmall
           earlier := fun _ ↦ ContinuousMap.id I
           earlier_self := rfl
           radius := fun _ ↦ r
           radius_pos := fun _ ↦ hr
           radius_small := fun _ ↦ hrsmall
           separates := by simpa using hsep }⟩

/-- One sufficiently fine interval map simultaneously approximates finitely many compositions. -/
theorem exists_controlled_step (hX : HasIntervalMaps X) (n : ℕ) (P : Stage X n) :
    ∃ (g : C(X, I)) (b : C(I, I)), Function.Surjective g ∧
      HasSmallFibers g (1 / (((n + 1 : ℕ) : ℝ) + 1)) ∧
      ∀ i, i ≤ n → ∀ x, dist (P.earlier i (P.map x)) (P.earlier i (b (g x))) ≤
        P.radius i / 2 / 2 ^ n := by
  classical
  have hpos (i : Fin (n + 1)) : 0 < P.radius i / 2 / 2 ^ n := by
    have := P.radius_pos i
    positivity
  have huc (i : Fin (n + 1)) := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (P.earlier i).continuous)
      (P.radius i / 2 / 2 ^ n) (hpos i)
  choose δ hδ hδcontrol using huc
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ i
  have hηδ (i : Fin (n + 1)) : η ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
  obtain ⟨ε, hε, hfactor⟩ := exists_approximate_interval_factor P.map hη
  let scale : ℝ := 1 / (((n + 1 : ℕ) : ℝ) + 1)
  have hscale : 0 < scale := by dsimp [scale]; positivity
  obtain ⟨g, hg, hsmall⟩ := hX (min ε scale) (lt_min hε hscale)
  obtain ⟨b, hb⟩ := hfactor g hg (fun x y he ↦ (hsmall x y he).trans_le (min_le_left _ _))
  refine ⟨g, b, hg, (fun x y he ↦ (hsmall x y he).trans_le (min_le_right _ _)), ?_⟩
  intro i hi x
  exact (hδcontrol ⟨i, by omega⟩ ((hb x).trans_le (hηδ ⟨i, by omega⟩))).le

/-- Every finite stage extends by an actual bonding map while retaining all earlier coordinates. -/
theorem exists_next_stage (hX : HasIntervalMaps X) (n : ℕ) (P : Stage X n) :
    ∃ (Q : Stage X (n + 1)) (b : C(I, I)),
      (∀ i, i ≤ n → Q.radius i = P.radius i) ∧
      (∀ i, i ≤ n → Q.earlier i = (P.earlier i).comp b) ∧
      (∀ i, i ≤ n → ∀ x, dist (P.earlier i (P.map x)) (Q.earlier i (Q.map x)) ≤
        P.radius i / 2 / 2 ^ n) := by
  classical
  obtain ⟨g, b, hg, hsmall, hstep⟩ := exists_controlled_step hX n P
  obtain ⟨r, hr, hrsmall, hsep⟩ := hsmall.exists_separation_radius
  let Q : Stage X (n + 1) :=
    { map := g, onto := hg, small := hsmall
      earlier := fun i ↦ if i ≤ n then (P.earlier i).comp b else ContinuousMap.id I
      earlier_self := by simp
      radius := Function.update P.radius (n + 1) r
      radius_pos := by
        intro i
        by_cases hi : i = n + 1
        · simp only [hi, Function.update_self]; exact hr
        · simpa only [Function.update_of_ne hi] using P.radius_pos i
      radius_small := by
        intro i
        by_cases hi : i = n + 1
        · simp only [hi, Function.update_self]; exact hrsmall
        · simpa only [Function.update_of_ne hi] using P.radius_small i
      separates := by simpa only [Function.update_self] using hsep }
  refine ⟨Q, b, ?_, ?_, ?_⟩
  · intro i hi
    exact Function.update_of_ne (by omega) _ _
  · intro i hi
    exact ite_eq_left hi
  · intro i hi x
    simpa only [Q, ite_eq_left hi, ContinuousMap.comp_apply] using hstep i hi x

end TopologyByExample.ArcLike
