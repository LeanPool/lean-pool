/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedDifferential

/-! # The differential of exponential coordinates -/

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
variable (j : ∀ i, 0 < σ i)
include j


omit [Fintype ι] in
theorem candidate (x h : P) (y : Z) (t : ℝ) :
    HasDerivAt (fun s => field V w (b.change x h s) (endpoint V w σ y s x))
      (field V w h (endpoint V w σ y t x) + fderiv ℝ (field V w x) (endpoint V w σ y t x)
        (field V w (b.change x h t) (endpoint V w σ y t x))) t := by
  have g := field_time V w (b.change_deriv d x h t) (endpoint_deriv d j w x y t)
  rw [map_add,Pi.add_apply,b.twist_eval,add_assoc,sub_add_cancel] at g
  exact g

omit [Fintype ι] in
theorem formula (x h : P) (y : Z) (t : ℝ) :
    fderiv ℝ (endpoint V w σ y t) x h =
      field V w (b.change x h t) (endpoint V w σ y t x) := by
  let G (s : ℝ) (z : Z) := field V w h (endpoint V w σ y s x) +
    fderiv ℝ (field V w x) (endpoint V w σ y s x) z
  have c : ContDiff ℝ ∞ (field V w x) :=
    (field_smooth V w).comp (f:=fun z : Z => (x,z)) (by fun_prop)
  have g (s : ℝ) : Triangular σ (G s) := by
    intro i u v e
    unfold G
    rw [Pi.add_apply,Pi.add_apply,triangular_derivative c (field_triangular d j w x) _ i u v e]
  have z : endpoint V w σ y 0 = fun _ => y :=
    funext fun a => solve_zero (field_triangular d j w a) y
  have r := triangular_unique g (u:=fun s => fderiv ℝ (endpoint V w σ y s) x h)
    (v:=fun s => field V w (b.change x h s) (endpoint V w σ y s x))
    (variation d j w x h y) (b.candidate d j x h y) (by simp [z,b.change_zero d])
  exact congrFun r t

omit [Fintype ι] in
theorem projection (y : Z) : ScaledMap b.model V (endpoint V w σ y 1) 1 := by
  have g : ContDiff ℝ ∞ (endpoint V w σ y 1) :=
    (endpoint_smooth V w σ y).comp (f:=fun z : P => ((1:ℝ),z)) (by fun_prop)
  refine ⟨g.contMDiff,fun i x => ?_⟩
  rw [one_smul,mfderiv_eq_fderiv]
  change fderiv ℝ (endpoint V w σ y 1) x (b.inverse x (b.coeff (.leaf i))) = _
  rw [b.formula d j,b.right d,b.recover]
  rfl

end BasisWords

end Graded

end
end LiYau.VectorForm
