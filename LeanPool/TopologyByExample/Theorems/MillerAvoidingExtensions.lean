/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerStripGraphs
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Extending graphs across gaps while avoiding countably many points

Tietze extension first preserves the height band. A small multiple of the
bounded distance to the closed horizontal set then changes values only in
the gaps. Each forbidden gap point excludes just one scalar parameter, so
an actual choice outside the countable set of bad parameters avoids all
of them while retaining the original graph exactly.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.MillerGraphs

/-- A real open interval contains a point outside every countable set. -/
theorem exists_interval_notMem_countable {S : Set ℝ} (hS : S.Countable)
    {a b : ℝ} (hab : a < b) : ∃ x ∈ Ioo a b, x ∉ S := by
  by_contra h
  push Not at h
  exact (not_le_of_gt hab) (Cardinal.Real.Ioo_countable_iff.mp (hS.mono h))

/-- Bounded distance vanishes on the horizontal closed set and is positive in every gap. -/
def gapWeight (C : Set ℝ) (x : ℝ) : ℝ := Metric.infDist x C / (1 + Metric.infDist x C)

/-- Bounded distance depends continuously on the horizontal coordinate. -/
theorem continuous_gapWeight (C : Set ℝ) : Continuous (gapWeight C) := by
  apply (Metric.continuous_infDist_pt C).div (continuous_const.add (Metric.continuous_infDist_pt C))
  intro x
  change 1 + Metric.infDist x C ≠ 0
  exact ne_of_gt (by have := Metric.infDist_nonneg (x := x) (s := C); linarith)

/-- The gap weight is between zero and one. -/
theorem gapWeight_mem_Icc (C : Set ℝ) (x : ℝ) : gapWeight C x ∈ Icc (0 : ℝ) 1 := by
  have hd := Metric.infDist_nonneg (x := x) (s := C)
  have hden : 0 < 1 + Metric.infDist x C := by linarith
  exact ⟨div_nonneg hd hden.le, (div_le_iff₀ hden).mpr (by linarith)⟩

/-- The gap weight is zero at each retained horizontal coordinate. -/
theorem gapWeight_eq_zero {C : Set ℝ} {x : ℝ} (hx : x ∈ C) : gapWeight C x = 0 := by
  simp [gapWeight, Metric.infDist_zero_of_mem hx]

/-- Outside a nonempty closed set the gap weight is strictly positive. -/
theorem gapWeight_pos {C : Set ℝ} (hC : IsClosed C) (hCne : C.Nonempty)
    {x : ℝ} (hx : x ∉ C) : 0 < gapWeight C x := by
  have hd := (hC.notMem_iff_infDist_pos hCne).mp hx
  exact div_pos hd (by linarith)

/-- Extend a graph exactly, with a slightly enlarged height band and countable avoidance. -/
theorem exists_avoiding_extension {C : Set ℝ} (hC : IsClosed C) (hCne : C.Nonempty)
    (f : C(C, ℝ)) {a b : ℝ} (hab : a < b) (hf : ∀ x, f x ∈ Ioo a b)
    (H : Set (ℝ × ℝ)) (hH : H.Countable)
    (havoid : ∀ p ∈ H, ∀ hp : p.1 ∈ C, f ⟨p.1, hp⟩ ≠ p.2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(ℝ, ℝ), (∀ x : C, g x = f x) ∧
      (∀ x, g x ∈ Ioo (a - δ) (b + δ)) ∧ ∀ p ∈ H, g p.1 ≠ p.2 := by
  obtain ⟨F, hF, hFf⟩ := f.exists_restrict_eq_forall_mem_of_closed hf (nonempty_Ioo.mpr hab) hC
  let bad : ℝ × ℝ → ℝ := fun p ↦ (p.2 - F p.1) / gapWeight C p.1
  obtain ⟨θ, hθ, hθbad⟩ := exists_interval_notMem_countable (hH.image bad)
    (show -δ < δ by linarith)
  let g : C(ℝ, ℝ) :=
    ⟨fun x ↦ F x + θ * gapWeight C x,
      F.continuous.add (continuous_const.mul (continuous_gapWeight C))⟩
  have hext (x : C) : g x = f x := by
    change F x + θ * gapWeight C x = f x
    rw [gapWeight_eq_zero x.property, mul_zero, add_zero]
    exact congrArg (fun h : C(C, ℝ) ↦ h x) hFf
  refine ⟨g, hext, ?_, ?_⟩
  · intro x
    have hw := gapWeight_mem_Icc C x
    have hθabs : |θ| < δ := abs_lt.mpr hθ
    have hp : |θ * gapWeight C x| < δ := by
      rw [abs_mul, abs_of_nonneg hw.1]
      exact (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg θ)).trans_lt (by simpa using hθabs)
    have hb := abs_lt.mp hp
    have hFx := hF x
    change a - δ < F x + θ * gapWeight C x ∧ F x + θ * gapWeight C x < b + δ
    constructor <;> linarith [hb.1, hb.2, hFx.1, hFx.2]
  · intro p hp he
    by_cases hx : p.1 ∈ C
    · apply havoid p hp hx
      exact (hext ⟨p.1, hx⟩).symm.trans he
    · have hw : gapWeight C p.1 ≠ 0 := ne_of_gt (gapWeight_pos hC hCne hx)
      apply hθbad
      refine ⟨p, hp, ?_⟩
      change (p.2 - F p.1) / gapWeight C p.1 = θ
      apply (div_eq_iff hw).mpr
      change F p.1 + θ * gapWeight C p.1 = p.2 at he
      linarith

end TopologyByExample.MillerGraphs
