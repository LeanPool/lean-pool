/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ChooseRows
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Segments
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry

/-! Applying the channel prescription to the chosen dart intervals. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- On a nonempty chosen interval the row floor follows from the channel prescription, with
both incident steps included in the cost. -/
theorem HitVisitInterval.cost_floor (μ : PtNorm 1) (t r α S H ε : ℝ) (L : ℕ) (i : ℤ)
    (ℓ : ℕ) (y : ℤ) {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ)
    (box : Set (Vertex 1)) (ω : Config 1)
    (hpresc : ChannelPrescribes μ t r α S H ε L i ℓ y f b box ω)
    (hQ : 0 < scaleR μ r t) {A : ℝ} (hA : -A ≤ H) (hb : ∀ l, -A ≤ b l - ε)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) {a z : ℕ}
    (hi : HitVisitInterval L box i (i + ℓ) p a z) (hne : a < z) :
    (-S - A) * scaleR μ r t ≤ segmentReduced μ t ω p a z := by
  rcases hi with ⟨he, _⟩ | ⟨_, _, hp, hv, _⟩
  · exact (hne.ne he).elim
  · rw [compact_segmentReduced_eq μ t ω p hne.le]
    exact hit_visit_cost_floor μ t r α S H ε L i ℓ y f b box ω hpresc hQ hA hb _ hp hv

/-- A capped nonempty interval follows one of the prescribed curves at all of its vertices. -/
theorem HitVisitInterval.follows_curve (μ : PtNorm 1) (t r α S H ε : ℝ) (L : ℕ) (i : ℤ)
    (ℓ : ℕ) (y : ℤ) {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ)
    (box : Set (Vertex 1)) (ω : Config 1)
    (hpresc : ChannelPrescribes μ t r α S H ε L i ℓ y f b box ω)
    (hQ : 0 < scaleR μ r t) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a z : ℕ}
    (hi : HitVisitInterval L box i (i + ℓ) p a z) (hne : a < z)
    (hc : segmentReduced μ t ω p a z ≤ (-S + H) * scaleR μ r t) :
    ∃ l, RowSegment μ t r α L i ℓ y S H ε (f l) (b l) box ω p a z := by
  rcases hi with ⟨he, _⟩ | ⟨_, hz, hp, hv, hf, hl, hpre, hpost⟩
  · exact (hne.ne he).elim
  · exact hit_rowSegment_of_visit_segment μ t r α S H ε L i ℓ y f b box ω
      hpresc hQ p hne hz hp hv hf hl hpre hpost hc

end FPPCurvature
