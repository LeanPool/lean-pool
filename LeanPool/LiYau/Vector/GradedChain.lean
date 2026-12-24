/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedMixed

/-! # The differential of the bracket evaluation map -/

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



omit [Fintype ι] in
theorem field_total (V : ι → Field M Z) (w : β → Word ι) (x h : P) (y v : Z) :
    fderiv ℝ (Function.uncurry (field V w)) (x,y) (h,v) =
      field V w h y + fderiv ℝ (field V w x) y v := by
  let L : P →L[ℝ] Z :=
    ((LinearMap.proj y).comp (field V w)).toContinuousLinearMap
  have g : DifferentiableAt ℝ (Function.uncurry (field V w)) (x,y) :=
    (field_smooth V w).differentiable (by simp) _
  have j := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (𝕜:=ℝ) y x)
  have k := (hasFDerivAt_const (𝕜:=ℝ) x y).prodMk (hasFDerivAt_id (𝕜:=ℝ) y)
  have l := (g.hasFDerivAt.comp (f:=fun a => (a,y)) x j).fderiv
  have r := (g.hasFDerivAt.comp (f:=fun z => (x,z)) y k).fderiv
  change fderiv ℝ L x = _ at l
  rw [L.hasFDerivAt.fderiv] at l
  change fderiv ℝ (field V w x) y = _ at r
  rw [show (h,v) = (h,(0:Z))+((0:P),v) by simp,map_add,r]
  exact congrArg (· + fderiv ℝ (Function.uncurry (field V w)) (x,y) (0,v))
    (DFunLike.congr_fun l h).symm

omit [Fintype ι] in
theorem field_chain (V : ι → Field M Z) (w : β → Word ι) {x : P} (h : P)
    {g : P → Z} (p : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun z => field V w z (g z)) x h =
      field V w h (g x) + fderiv ℝ (field V w x) (g x) (fderiv ℝ g x h) := by
  have c : DifferentiableAt ℝ (Function.uncurry (field V w)) (x,g x) :=
    (field_smooth V w).differentiable (by simp) _
  have m := c.hasFDerivAt.comp (f:=fun z => (z,g z)) x
    ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk p.hasFDerivAt)
  exact (DFunLike.congr_fun m.fderiv h).trans (field_total V w x h (g x) _)

omit [Fintype ι] in
theorem field_time (V : ι → Field M Z) (w : β → Word ι)
    {x : ℝ → P} {y : ℝ → Z} {t : ℝ} {h : P} {v : Z}
    (p : HasDerivAt x h t) (q : HasDerivAt y v t) :
    HasDerivAt (fun s => field V w (x s) (y s))
      (field V w h (y t) + fderiv ℝ (field V w (x t)) (y t) v) t := by
  have c : DifferentiableAt ℝ (Function.uncurry (field V w)) (x t,y t) :=
    (field_smooth V w).differentiable (by simp) _
  rw [← field_total]
  exact c.hasFDerivAt.comp_hasDerivAt t (p.prodMk q)

end Graded

end
end LiYau.VectorForm
