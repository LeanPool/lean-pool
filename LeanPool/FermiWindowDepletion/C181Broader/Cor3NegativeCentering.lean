/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeAngularAction
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Original-pressure centering for three Minkowski-linked bodies -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Pointwise Topology
namespace C181Broader

/-- A genuine interior point yields an explicit positive closed inball
in the original momentum body after subtracting the point. -/
theorem cor3_actual_centered_body {d : ℕ} {F : Set (PhysicalSpace d)} {b : PhysicalSpace d}
    (hF : IsCompact F) (cF : Convex ℝ F) (hb : b ∈ interior F) :
    IsCompact (physicalTranslate (-b) F) ∧ Convex ℝ (physicalTranslate (-b) F) ∧
      (0 : PhysicalSpace d) ∈ interior (physicalTranslate (-b) F) ∧
      ∃ ρ > 0, Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ physicalTranslate (-b) F := by
  have hC : Convex ℝ (physicalTranslate (-b) F) := cF.translate (-b)
  have hI := (Homeomorph.addLeft (-b)).image_interior F
  have o : (0 : PhysicalSpace d) ∈ interior (physicalTranslate (-b) F) := by
    rw [← show (Homeomorph.addLeft (-b)) '' interior F =
      interior (physicalTranslate (-b) F) from hI]
    exact ⟨b, hb, neg_add_cancel b⟩
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ o
  exact ⟨hF.image (continuous_const.add continuous_id), hC, o, ε / 2, by positivity,
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (ball.trans interior_subset)⟩

/-- The corresponding centered sum is the Minkowski sum of the centered
bodies, so the actual roof inclusion retains the original shape pairing. -/
theorem cor3_actual_translate_minkowski {d : ℕ} (a b : PhysicalSpace d)
    (F G : Set (PhysicalSpace d)) :
    physicalTranslate a F + physicalTranslate b G = physicalTranslate (a + b) (F + G) := by
  ext x
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨f + g, add_mem_add hf hg, by change a + b + (f + g)=a + f + (b + g); abel⟩
  · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
    refine ⟨a + f, ⟨f, hf, rfl⟩, b + g, ⟨g, hg, rfl⟩, ?_⟩
    change a + f + (b + g) = a + b + (f + g)
    abel

/-- The actual native negative pressure is invariant under changing the
momentum center; the spatial aperture A and every finite angular
discount remain unchanged exactly. -/
theorem cor3_actual_angular_pressure_center_momentum {d : ℕ}
    (A F : Set (PhysicalSpace d)) (b : PhysicalSpace d) (R u : ℝ) :
    -Real.log (eq10AngularSeries (physicalTranslate b F) (R • A) (Real.exp (-(u * R)))) / R^(d +
      1) =
    -Real.log (eq10AngularSeries F (R • A) (Real.exp (-(u * R)))) / R^(d + 1) := by
  have hA : physicalTranslate (0 : PhysicalSpace d) A = A := by
    change ((0 : PhysicalSpace d)+·) '' A = A
    simp only [zero_add, image_id']
  rw [← hA, cor3_actual_angular_series_translate, hA]

end C181Broader
