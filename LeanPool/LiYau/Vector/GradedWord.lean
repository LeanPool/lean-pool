/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedTwo

/-! # Homogeneous scaling of iterated brackets -/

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

/-- The homogeneity law relating a map to the anisotropic dilation at degree `m`. -/
def Order (σ : κ → ℕ) (f : Z → Z) (m : ℕ) :=
  ∀ a : ℝ, ∀ p : 0 < a, ∀ x, anisotropic σ a p (f x) =
    a^m • f (anisotropic σ a p x)

theorem Order.differential (h : Order σ f m) (c : ContDiff ℝ ∞ f)
    (a : ℝ) (p : 0 < a) (x v : Z) :
    anisotropic σ a p (fderiv ℝ f x v) =
      a^m • fderiv ℝ f (anisotropic σ a p x) (anisotropic σ a p v) := by
  let G := anisotropic σ a p
  have e : G ∘ f = fun y => a^m • f (G y) := funext (h a p)
  have g := c.differentiable (by simp)
  have j := congrArg (fun q : Z → Z => fderiv ℝ q x v) e
  change fderiv ℝ (G ∘ f) x v = fderiv ℝ (fun y => a^m • (f ∘ G) y) x v at j
  rw [fderiv_comp _ G.differentiable.differentiableAt (g x),G.hasFDerivAt.fderiv,
    fderiv_fun_const_smul (show DifferentiableAt ℝ (f ∘ G) x from
      (g _).comp x G.differentiable.differentiableAt),
    fderiv_comp _ (g _) G.differentiable.differentiableAt,G.hasFDerivAt.fderiv] at j
  exact j

omit [Fintype ι] in
theorem smooth (V : ι → Field M Z) (w : Word ι) :
    ContDiff ℝ ∞ (coordinateWord V w) :=
  contMDiff_vectorSpace_iff_contDiff.mp (w.eval V).property

omit [Fintype ι] in
theorem order (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (w : Word ι) : Order σ (coordinateWord V w) w.length := by
  induction w with
  | leaf i =>
    intro a p x
    have g : Scales V (anisotropic σ a p) a := (realCoordinates κ).scales (d a p)
    have h := g.push i x
    rw [mfderiv_eq_fderiv,(anisotropic σ a p).hasFDerivAt.fderiv] at h
    rw [Word.length,pow_one]
    exact h
  | bracket u w i j =>
    intro a p x
    rw [coordinate_bracket,coordinate_bracket,map_sub,j.differential (smooth V w),
      i.differential (smooth V u),i a p,j a p,map_smul,map_smul,smul_smul,smul_smul,
      Word.length,pow_add,smul_sub,mul_comm (a^w.length)]

end Graded

end
end LiYau.VectorForm
