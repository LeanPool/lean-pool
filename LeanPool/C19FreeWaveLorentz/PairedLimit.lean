/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FreeWaveLorentz.PairedCalibration
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Calibrated mixed limits of angular splittings -/

@[expose] public section

namespace LeanLorentz.PairedPhases

open Filter Topology

variable {dt M X Y : ℝ}

/-- Any gap between the native and upper matter bounds has the same leading
coefficient after normalization by a positive spatial scale. -/
theorem scale_gap (p : PairedPhases dt M X Y) (s z : ℝ)
    (hd : 0 < dt) (hs : 0 < s) (hm : 0 < M)
    (hg : p.nativeGap ≤ z) (hg' : z ≤ (1 + dt ^ 2 * (M + Y)) * p.nativeGap)
    (hy : M + Y ≤ 364)
    (hl : s ^ 3 / 60 - s ^ 4 / 560 ≤ Y - X)
    (hu : Y - X ≤ s ^ 3 / 60 + s ^ 4 / 560)
    (hxy : X < Y) :
    (1 / 60 - s / 560) / (p.clock / dt) ^ 2 ≤ z / s ^ 3 ∧
    z / s ^ 3 ≤ (1 + dt ^ 2 * 364) * ((1 / 60 + s / 560) / (p.clock / dt) ^ 2) := by
  have hc := p.clock_pos hd hm
  have hd' := sq_nonneg (p.clock / dt)
  have he : p.nativeGap / s ^ 3 = ((Y - X) / s ^ 3) / (p.clock / dt) ^ 2 := by
    unfold nativeGap
    field_simp
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right hg (by positivity : 0 ≤ s ^ 3))
    rw [he]
    apply div_le_div_of_nonneg_right _ hd'
    rw [le_div_iff₀ (by positivity : 0 < s ^ 3)]
    linarith only [hl]
  · have htop : z ≤ (1 + dt ^ 2 * 364) * p.nativeGap := by
      apply hg'.trans
      exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg dt)])
        (p.nativeGap_pos hd hm hxy).le
    apply le_trans (div_le_div_of_nonneg_right htop (by positivity : 0 ≤ s ^ 3))
    rw [mul_div_assoc, he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hd'
    rw [div_le_iff₀ (by positivity : 0 < s ^ 3)]
    linarith only [hu]

/-- Both measured branches have the same leading splitting along *every*
simultaneous limit of small steps and long wavelengths. No prescribed
coupling between those two scales is needed. -/
theorem joint_limit {ι : Type*} {l : Filter ι}
    (t s x y : ι → ℝ) (p : ∀ i, PairedPhases (t i) M (x i) (y i))
    (hm : 0 < M) (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i < y i)
    (hy : ∀ i, y i < M / 12) (hY : ∀ i, M + y i ≤ 364)
    (hl : ∀ i, s i ^ 3 / 60 - s i ^ 4 / 560 ≤ y i - x i)
    (hu : ∀ i, y i - x i ≤ s i ^ 3 / 60 + s i ^ 4 / 560)
    (hstep : Tendsto t l (𝓝 0)) (hwave : Tendsto s l (𝓝 0))
    (hc : Tendsto (fun i => ((p i).clock / t i) ^ 2) l (𝓝 M)) :
    Tendsto (fun i => (p i).lightGap / s i ^ 3) l (𝓝 (1 / 60 / M)) ∧
    Tendsto (fun i => (p i).matterGap / s i ^ 3) l (𝓝 (1 / 60 / M)) := by
  have hlo : Tendsto (fun i => (1 / 60 - s i / 560) / ((p i).clock / t i) ^ 2)
      l (𝓝 (1 / 60 / M)) := by
    simpa using! ((tendsto_const_nhds (x := (1 / 60 : ℝ))).sub
      (hwave.div_const 560)).div hc hm.ne'
  have hhi : Tendsto (fun i => (1 + t i ^ 2 * 364) *
      ((1 / 60 + s i / 560) / ((p i).clock / t i) ^ 2)) l (𝓝 (1 / 60 / M)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((hstep.pow 2).mul_const 364)).mul (((tendsto_const_nhds (x := (1 / 60 : ℝ))).add
        (hwave.div_const 560)).div hc hm.ne')
  have aux (z : ι → ℝ) (h : ∀ i, (p i).lightGap ≤ z i ∧ z i ≤ (p i).matterGap) :
      Tendsto (fun i => z i / s i ^ 3) l (𝓝 (1 / 60 / M)) := by
    have bounds (i : ι) := by
      obtain ⟨_, lo, _, hi⟩ := (p i).ordered_gaps (ht i) (hx i) (hxy i) (hy i)
      exact (p i).scale_gap (s i) (z i) (ht i) (hs i) hm (lo.trans (h i).1)
        ((h i).2.trans hi) (hY i) (hl i) (hu i) (hxy i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun i => (bounds i).1) (fun i => (bounds i).2)
  have hlt (i : ι) := ((p i).ordered_gaps (ht i) (hx i) (hxy i) (hy i)).2.2.1.le
  exact ⟨aux _ (fun i => ⟨le_rfl, hlt i⟩), aux _ (fun i => ⟨hlt i, le_rfl⟩)⟩

end LeanLorentz.PairedPhases
