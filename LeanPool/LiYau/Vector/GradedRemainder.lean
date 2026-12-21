/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedVelocity

/-! # Triangular remainder in the endpoint differential -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)} {σ : κ → ℕ}

namespace Graded
variable {m : ℕ} {f : (κ → ℝ) → (κ → ℝ)}
variable {β : Type*} [Fintype β] {w : β → Word ι}
local notation "P" => (β → ℝ)
local notation "J" => 𝓘(ℝ,β → ℝ)

namespace BasisWords
variable (b : BasisWords V w)
include b
variable (d : DegreeOne V (Homeomorph.refl (κ → ℝ)) (anisotropic σ))
include d


omit [Fintype ι] in
theorem change_step (x h : P) (t : ℝ) (i : β) :
    b.change x h t i = ∫ s in (0:ℝ)..t, (h i + b.twist x (b.change x h s) i) := by
  unfold change
  rw [solve_step (b.velocity_triangular d x h)]
  exact zero_add _

omit [Fintype ι] in
theorem change_agree (x h k : P) (n : ℕ)
    (e : ∀ i, degrees w i < n → h i = k i) (i : β) (l : degrees w i < n) (t : ℝ) :
    b.change x h t i = b.change x k t i := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    rw [b.change_step d,b.change_step d,e i l]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [b.twist_triangular d x i (b.change x h s) (b.change x k s) (fun j p =>
      ih (fun r q => e r (by omega)) j (by omega) s)]

/-- The remainder of the coordinate change after subtracting its identity term. -/
def rest (b : BasisWords V w) (x h : P) := b.change x h 1 - h

omit d [Fintype ι] in
theorem rest_smooth : ContDiff ℝ ∞ b.rest.uncurry :=
  (b.change_smooth.comp (f:=fun z : P × P => (z,(1:ℝ))) (by fun_prop)).sub contDiff_snd

omit [Fintype ι] in
theorem rest_apply (x h : P) (i : β) :
    b.rest x h i = ∫ s in (0:ℝ)..1, b.twist x (b.change x h s) i := by
  have g : Continuous (b.change x h) :=
    b.change_smooth.continuous.comp (f:=fun t : ℝ => ((x,h),t)) (by fun_prop)
  have c : Continuous (fun t => b.twist x (b.change x h t) i) :=
    (continuous_apply i).comp (b.twist_smooth.continuous.comp
      (f:=fun t => (x,b.change x h t)) (by fun_prop))
  rw [rest,Pi.sub_apply,b.change_step d,intervalIntegral.integral_add
    intervalIntegrable_const (c.intervalIntegrable _ _)]
  simp

omit [Fintype ι] in
theorem rest_triangular (x : P) : Triangular (degrees w) (b.rest x) := by
  intro i h k e
  rw [b.rest_apply d,b.rest_apply d]
  apply intervalIntegral.integral_congr
  intro t _
  exact b.twist_triangular d x i _ _ (fun j l => b.change_agree d x h k _ e j l t)

end BasisWords

end Graded

end
end LiYau.VectorForm
