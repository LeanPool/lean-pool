/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Fast.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import Mathlib.Analysis.Convex.Measure

/-! # Finite nets and distinct supporting lines for fast routes -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace FPPFluctuations.Fast

/-- At scale `r`, the net stays uniformly inside the disk and approximates every enlarged endpoint.
-/
theorem exists_fast_net (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ S : Finset (Pt 1), (∀ x ∈ S, ‖x‖ ≤ 1 - ε) ∧
      ∀ r : ℝ, 0 < r → ∀ x : Pt 1, ‖x‖ ≤ r + 2 →
        ∃ a : S, dist x (r • (a : Pt 1)) ≤ 2 * ε * r + 2 := by
  classical
  have hc : IsCompact (closedBall (0 : Pt 1) (1 - ε)) := isCompact_closedBall _ _
  obtain ⟨S, hS, hf, hcover⟩ := hc.finite_cover_balls hε
  refine ⟨hf.toFinset, fun x hx => mem_closedBall_zero_iff.mp
    (hS (hf.mem_toFinset.mp hx)), ?_⟩
  intro r hr x hx
  let c : ℝ := (1 - ε) / (r + 2)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hrc : r * c ≤ 1 := by
    dsimp [c]
    rw [← mul_div_assoc, div_le_one (by positivity)]
    nlinarith only [hr, hε]
  have hcx : c • x ∈ closedBall (0 : Pt 1) (1 - ε) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    calc
      c * ‖x‖ ≤ c * (r + 2) := mul_le_mul_of_nonneg_left hx hc0
      _ = 1 - ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcover hcx)
  refine ⟨⟨a, hf.mem_toFinset.mpr ha⟩, (dist_triangle x (r • (c • x)) (r • a)).trans ?_⟩
  have h₁ : dist x (r • (c • x)) ≤ ε * r + 2 := by
    have hsub : x - r • (c • x) = (1 - r * c) • x := by rw [sub_smul, one_smul, smul_smul]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hrc)]
    have heq : r * c * (r + 2) = r * (1 - ε) := by
      rw [mul_assoc]
      exact congrArg (r * ·) (div_mul_cancel₀ _ (by positivity))
    calc
      (1 - r * c) * ‖x‖ ≤ (1 - r * c) * (r + 2) :=
        mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hrc)
      _ = ε * r + 2 := by nlinarith only [heq]
  have h₂ : dist (r • (c • x)) (r • a) ≤ r * ε := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_ball.mp hxa).le hr.le
  linarith only [h₁, h₂]

private theorem fast_line_ne_top (x y : Pt 1) : line[ℝ, x, y] ≠ ⊤ := by
  intro h
  have hdir := congrArg AffineSubspace.direction h
  rw [direction_affineSpan, vectorSpan_pair, AffineSubspace.direction_top] at hdir
  have hdim : Module.finrank ℝ (ℝ ∙ (x -ᵥ y)) ≤ 1 := by
    by_cases hxy : x -ᵥ y = 0
    · rw [hxy, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le _
    · rw [finrank_span_singleton hxy]
  rw [hdir, finrank_top, Proofs.Profiles.finrank_pt] at hdim
  omega

private theorem fast_exists_outside_lines {ι : Type} [Finite ι] (a d : ι → Pt 1)
    (x : Pt 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, dist z x < ε ∧ ∀ i, z ∉ line[ℝ, a i, d i] := by
  let H : Set (Pt 1) := ⋃ i, (line[ℝ, a i, d i] : Set (Pt 1))
  have hH : volume H = 0 := measure_iUnion_null fun i =>
    Measure.addHaar_affineSubspace _ _ (fast_line_ne_top (a i) (d i))
  have hne : ¬ball x ε ⊆ H := by
    intro hsub
    have := measure_mono_null hsub hH
    exact (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hε⟩).ne' this
  obtain ⟨z, hz, hzH⟩ := not_subset.mp hne
  exact ⟨z, hz, fun i h => hzH (mem_iUnion.mpr ⟨i, h⟩)⟩

/-- Move each endpoint pair by a small common displacement so its supporting line
is distinct from all the others. -/
theorem exists_fast_route_offsets {ι : Type} [Finite ι] (a d : ι → Pt 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : ι → Pt 1, (∀ i, ‖v i‖ < ε) ∧
      Function.Injective (fun i => line[ℝ, a i + v i, d i + v i]) := by
  classical
  let := Fintype.ofFinite ι
  suffices h : ∀ F : Finset ι, ∃ v : ι → Pt 1, (∀ i ∈ F, ‖v i‖ < ε) ∧
      Set.InjOn (fun i => line[ℝ, a i + v i, d i + v i]) (F : Set ι) by
    obtain ⟨v, hv, hinj⟩ := h Finset.univ
    exact ⟨v, fun i => hv i (Finset.mem_univ _),
      fun _ _ he => hinj (Finset.mem_univ _) (Finset.mem_univ _) he⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨v, hv, hinj⟩ := ih
    obtain ⟨z, hz, hzF⟩ := fast_exists_outside_lines
      (fun j : F => a j + v j) (fun j : F => d j + v j) (a i) hε
    let w := Function.update v i (z - a i)
    have hwi : a i + w i = z := by
      simp only [w, Function.update_self]
      abel
    have hwj (j : ι) (hj : j ∈ F) : w j = v j :=
      Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    have hne (j : ι) (hj : j ∈ F) :
        line[ℝ, a i + w i, d i + w i] ≠ line[ℝ, a j + w j, d j + w j] := by
      intro he
      have hm := left_mem_affineSpan_pair ℝ (a i + w i) (d i + w i)
      rw [he, hwi, hwj j hj] at hm
      exact hzF ⟨j, hj⟩ hm
    refine ⟨w, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [w, Function.update_self, ← dist_eq_norm] using hz
      · exact hwj j hj ▸ hv j hj
    · intro j hj k hk he
      change line[ℝ, a j + w j, d j + w j] = line[ℝ, a k + w k, d k + w k] at he
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · rfl
        · exact (hne _ hk' he).elim
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact (hne _ hj' he.symm).elim
        · rw [hwj j hj', hwj k hk'] at he
          exact hinj hj' hk' he

end FPPFluctuations.Fast
