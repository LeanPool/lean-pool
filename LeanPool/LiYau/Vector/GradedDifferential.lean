/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedChain

/-! # The parameter derivative solves the variational equation -/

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



theorem triangular_derivative (c : ContDiff ℝ ∞ f) (g : Triangular σ f) (y : Z) :
    Triangular σ (fderiv ℝ f y) := by
  intro i h k e
  have a (v : Z) : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have b (v : Z) : HasDerivAt (fun t : ℝ => f (y + t • v) i) (fderiv ℝ f y v i) 0 :=
    hasDerivAt_pi.mp ((show HasFDerivAt f (fderiv ℝ f y) (y + (0:ℝ) • v) by
      simpa using (c.differentiable (by simp) y).hasFDerivAt).comp_hasDerivAt _ (a v)) i
  have r : (fun t : ℝ => f (y + t • h) i) = fun t : ℝ => f (y + t • k) i :=
    funext fun t => g i _ _ (fun j l => by simp [e j l])
  rw [← (b h).deriv,← (b k).deriv,r]

/-- The time-`t` value obtained by flowing the linear combination of the word fields. -/
def endpoint (V : ι → Field M Z) (w : β → Word ι) (σ : κ → ℕ) (y : Z) (t : ℝ) (x : P) :=
  solve σ (field V w) x y t

omit [Fintype ι] in
theorem endpoint_smooth (V : ι → Field M Z) (w : β → Word ι) (σ : κ → ℕ) (y : Z) :
    ContDiff ℝ ∞ (fun z : ℝ × P => endpoint V w σ y z.1 z.2) :=
  (solve_smooth σ (F:=field V w) (field_smooth V w)).comp
    (f:=fun z : ℝ × P => (z.2,y,z.1)) (by fun_prop)

omit [Fintype ι] in
theorem endpoint_deriv (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (j : ∀ i, 0 < σ i) (w : β → Word ι) (x : P) (y : Z) (t : ℝ) :
    HasDerivAt (fun s => endpoint V w σ y s x)
      (field V w x (endpoint V w σ y t x)) t :=
  solve_deriv (field_triangular d j w x) (field_smooth V w) y t

omit [Fintype ι] in
theorem variation (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (j : ∀ i, 0 < σ i) (w : β → Word ι) (x h : P) (y : Z) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (endpoint V w σ y s) x h)
      (field V w h (endpoint V w σ y t x) + fderiv ℝ (field V w x) (endpoint V w σ y t x)
        (fderiv ℝ (endpoint V w σ y t) x h)) t := by
  have g : ContDiff ℝ ∞ (endpoint V w σ y t) :=
    (endpoint_smooth V w σ y).comp (f:=fun z : P => (t,z)) (by fun_prop)
  have m := mixed (endpoint_smooth V w σ y) x h t
  have e : (fun z => deriv (fun s => endpoint V w σ y s z) t) =
      fun z => field V w z (endpoint V w σ y t z) :=
    funext fun z => (endpoint_deriv d j w z y t).deriv
  rw [← field_chain V w h (g.differentiable (by simp) x),← e]
  exact m

end Graded

end
end LiYau.VectorForm
