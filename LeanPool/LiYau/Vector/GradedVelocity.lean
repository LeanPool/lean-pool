/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedTwist

/-! # The coefficient equation for the differential of the flow -/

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


/-- The velocity consisting of a constant input plus the bilinear bracket correction. -/
def velocity (b : BasisWords V w) (z : P × P) (u : P) := z.2 + b.twist z.1 u

/-- The coordinate change obtained by solving the bracket-corrected flow. -/
def change (b : BasisWords V w) (x h : P) (t : ℝ) :=
  solve (degrees w) b.velocity (x,h) 0 t

omit d [Fintype ι] in
theorem velocity_smooth : ContDiff ℝ ∞ b.velocity.uncurry :=
  (contDiff_snd.comp (f:=fun z : (P × P) × P => z.1) contDiff_fst).add
    (b.twist_smooth.comp (f:=fun z : (P × P) × P => (z.1.1,z.2)) (by fun_prop))

omit d [Fintype ι] in
theorem change_smooth :
    ContDiff ℝ ∞ (fun z : (P × P) × ℝ => b.change z.1.1 z.1.2 z.2) :=
  (solve_smooth (degrees w) b.velocity_smooth).comp
    (f:=fun z : (P × P) × ℝ => (z.1,(0:P),z.2)) (by fun_prop)

omit [Fintype ι] in
theorem velocity_triangular (x h : P) : Triangular (degrees w) (b.velocity (x,h)) := by
  intro i y z e
  simp only [velocity,Pi.add_apply,b.twist_triangular d x i y z e]

omit [Fintype ι] in
theorem change_zero (x h : P) : b.change x h 0 = 0 :=
  solve_zero (b.velocity_triangular d x h) _

omit [Fintype ι] in
theorem change_deriv (x h : P) (t : ℝ) :
    HasDerivAt (b.change x h) (h + b.twist x (b.change x h t)) t :=
  solve_deriv (b.velocity_triangular d x h) b.velocity_smooth _ _

omit [Fintype ι] in
theorem change_scale (x h : P) (a : ℝ) (p : 0 < a) (t : ℝ) :
    let G := anisotropic (degrees w) a p
    G (b.change x h t) = b.change (G x) (G h) t := by
  let G := anisotropic (degrees w) a p
  have e : G ∘ b.change x h = b.change (G x) (G h) := by
    refine triangular_unique (fun _ => b.velocity_triangular d (G x) (G h)) ?_
      (b.change_deriv d _ _) ?_
    · intro s
      have g := G.hasFDerivAt.comp_hasDerivAt s (b.change_deriv d x h s)
      change HasDerivAt (G ∘ b.change x h) (G (h + b.twist x (b.change x h s))) s at g
      rw [map_add,show G (b.twist x _) = _ from b.twist_scale d x _ a p] at g
      exact g
    simp [b.change_zero d]
  exact congrFun e t

end BasisWords

end Graded

end
end LiYau.VectorForm
