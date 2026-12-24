/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DilationCylinder

/-! # Properness and uniform estimates at every center and scale -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}
variable {φ ψ : X → X} {a δ M : ℝ}

variable {o : X} [LocallyCompactSpace X]

omit [IsManifold I ∞ X] in
theorem compact_ball (o : X) : ∃ b > 0, IsCompact (closedBall o b) := by
  obtain ⟨b,p,h⟩ := (isCompact_singleton (x:=o)).exists_isCompact_cthickening
  exact ⟨b,p,h.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_cthickening (mem_singleton _) _)⟩

theorem Expands.proper (d : Expands V o) (e : SubunitDistance V) : ProperSpace X := by
  obtain ⟨b,p,h⟩ := compact_ball o
  constructor
  intro x r
  let a := max 1 ((r+dist x o)/b)
  have k : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨φ,ψ,g,j,f,w⟩ := d a k
  apply (h.image g.smooth.continuous).of_isClosed_subset isClosed_closedBall
  intro y m
  refine ⟨ψ y, mem_closedBall.mpr ?_, w y⟩
  have u := j.dist_le (inv_pos.mpr k) e y o
  rw [f] at u
  apply u.trans
  rw [inv_mul_le_iff₀ k]
  exact (dist_triangle y x o).trans ((add_le_add_left (mem_closedBall.mp m) _).trans
    ((div_le_iff₀ p).mp (le_max_right _ _)))

/-- The same cylinder estimate at every positive radius and center. -/
def AllScales (V : ι → Field I X) (δ M : ℝ) :=
  ∀ x : X, ∀ R : ℝ, 0 < R → CylinderBound V x R δ M

theorem Expands.all_scales (d : Expands V o) (e : SubunitDistance V)
    (l : LocalEstimate V 0) : ∃ δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales V δ M := by
  obtain ⟨b,p,h⟩ := compact_ball o
  obtain ⟨r,M,δ,s,m,k,j⟩ := l _ h
  refine ⟨δ,M,k,m,?_⟩
  intro x R i
  obtain ⟨a,q,φ,g,y,v,f,w⟩ := d.shrink e x s i p
  have z : 0 < R/a := by positivity
  have u := g.cylinder (δ:=δ) (M:=M) q e z (fun t => (j y v t _ z w).2)
  rwa [f,mul_div_cancel₀ _ q.ne'] at u

end VectorForm
end
end LiYau
