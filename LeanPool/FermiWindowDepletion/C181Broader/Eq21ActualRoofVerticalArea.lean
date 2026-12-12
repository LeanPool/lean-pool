/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofHaarArea
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FieldSimp

/-! # Eq21 Actual Roof Vertical Area -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace C181Broader

/-- Vertical multiplication by a strictly positive factor commutes with
the exact closed hypograph, including the full original boundary. -/
theorem eq21_actual_vertical_stretch_closed_roof {d : ℕ}
    (F : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) {c : ℝ} (hc : 0 < c) :
    eq21ActualVerticalStretch c (eq21ActualClosedRoof F g) =
      eq21ActualClosedRoof F (fun x => c * g x) := by
  let e : ((Fin d → ℝ) × ℝ) ≃ₜ ((Fin d → ℝ) × ℝ) :=
    (Homeomorph.refl (Fin d → ℝ)).prodCongr (Homeomorph.mulLeft₀ c hc.ne')
  let S := {q : (Fin d → ℝ) × ℝ | q.1 ∈ interior F ∧ 0 ≤ q.2 ∧ q.2 ≤ g q.1}
  change e '' closure S = closure {q | q.1 ∈ interior F ∧ 0 ≤ q.2 ∧ q.2 ≤ c * g q.1}
  rw [e.image_closure]
  congr 1
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨y, r⟩, ⟨hy, hr, hyr⟩, he⟩
    change (y, c * r) = (x, t) at he
    cases he
    exact ⟨hy, mul_nonneg hc.le hr, mul_le_mul_of_nonneg_left hyr hc.le⟩
  · rintro ⟨hx, ht, hU⟩
    refine ⟨(x, t / c), ⟨hx, div_nonneg ht hc.le, (div_le_iff₀ hc).2 ?_⟩, ?_⟩
    · exact hU.trans_eq (mul_comm c (g x))
    · change (x, c * (t / c)) = (x, t)
      congr 1
      field_simp

/-- Only the vertical coordinate is stretched in Appendix A.4, so the
actual Haar volume gains the first power of the stretch factor, not its
ambient-dimensional power. -/
theorem eq21_actual_stretched_roof_volume_eq_integral {d : ℕ}
    (F : Set (Fin d → ℝ)) (hF : IsClosed F) (hFc : Convex ℝ F)
    (g : (Fin d → ℝ) → ℝ) (hg : ContinuousOn g (interior F))
    (hgi : Integrable g volume) (hn : ∀ x ∈ interior F, 0 ≤ g x)
    (hz : ∀ x ∉ interior F, g x = 0) {c : ℝ} (hc : 0 < c) :
    volume.real (eq21ActualVerticalStretch c (eq21ActualClosedRoof F g)) =
      c * (∫ x, g x) := by
  rw [eq21_actual_vertical_stretch_closed_roof F g hc,
    eq21_actual_closed_roof_volume_eq_integral F hF hFc (fun x => c * g x)
      (hg.const_mul c) (hgi.const_mul c) (fun x hx => mul_nonneg hc.le (hn x hx))
      (fun x hx => by rw [hz x hx, mul_zero]), integral_const_mul]

end C181Broader
