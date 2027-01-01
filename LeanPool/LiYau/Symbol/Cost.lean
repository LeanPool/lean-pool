/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.CoordinateBound
public import LeanPool.LiYau.Symbol.Path

/-! # Active branch derivatives for the symbol seminorm -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {φ : X → G}
  {ψ : G → X} {v w : G}
open LiYau.Envelope
variable {y : X} {K T : Set X} {L r : ℝ} {n : ℕ}

omit [IsManifold I ∞ X] in
theorem cost_probe (c : CMDiff ∞ φ) (x y : X) :
    mvfderiv I (fun z => cost φ z y) x = (2:ℝ) • probe (I:=I) φ x (φ x - φ y) := by
  ext u
  let g : X → G := φ - fun _ => φ y
  have b : CMDiff ∞ g := c.sub contMDiff_const
  have t : ContDiff ℝ ∞ (fun z : G => ‖z‖^2) := contDiff_norm_sq ℝ
  change mvfderiv I ((fun z : G => ‖z‖^2) ∘ g) x u = _
  rw [mvfderiv_comp_apply x ((t.contMDiff _).mdifferentiableAt (by simp))
    ((b x).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,fderiv_norm_sq_apply]
  have e : mfderiv I 𝓘(ℝ,G) g x u = mvfderiv I φ x u := by
    change mvfderiv I g x u = _
    unfold g
    rw [mvfderiv_sub ((c x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const,sub_zero]
  rw [e]
  change (2:ℕ) • inner ℝ (φ x - φ y) (mvfderiv I φ x u) = _
  rw [smul_apply,smul_eq_mul,two_smul,two_mul]
  rfl


theorem energy_cost (c : CMDiff ∞ φ) (x y : X) :
    A.pair (fun z => cost φ z y) (fun z => cost φ z y) x =
      4 * A.coordForm φ x (φ x - φ y) (φ x - φ y) := by
  rw [pair,cost_probe c]
  simp only [map_smul,smul_apply,smul_eq_mul]
  change 2 * (2 * A.coordForm φ x (φ x - φ y) (φ x - φ y)) = _
  ring

theorem energy_scaled (c : CMDiff ∞ φ) (f : X → ℝ) (n : ℕ) (r : ℝ) (y x : X) :
    A.pair (scaled φ f n r y) (scaled φ f n r y) x =
      (2*n/r)^2 * A.coordForm φ x (φ x - φ y) (φ x - φ y) := by
  let g := scaled φ f n r y
  let h := fun z => cost φ z y
  have b {u : X → ℝ} (d : CMDiff ∞ u) :
      A.pair u g x = -(n:ℝ)*A.pair u h x / r :=
    (scaled_diff c (A.grad d) f n r x y).trans
      (congrArg (· / r) (branch_diff c (A.grad d) f n x y))
  change A.pair g g x = _
  rw [b (u:=g) (scaled_smooth c f n y r),A.pair_comm g h,b (u:=h) (cost_smooth c y)]
  unfold h
  rw [A.energy_cost c]
  ring

theorem energy_touch (c : CMDiff ∞ φ) (x y : X) (n : ℕ) :
    let g := (n:ℝ) • fun z => cost φ z x
    A.pair g g y = (2*n:ℝ)^2 * A.coordForm φ y (φ x - φ y) (φ x - φ y) := by
  let h := fun z => cost φ z x
  let g := (n:ℝ) • h
  have d : CMDiff ∞ g := contMDiff_const.mul (cost_smooth c x)
  have b {u : X → ℝ} (s : CMDiff ∞ u) :
      A.pair u g y = n*A.pair u h y := by
    change VectorForm.horizontal (A.grad s) ((fun _ => (n:ℝ))*h) y = _
    rw [VectorForm.horizontal_mul _ contMDiff_const (cost_smooth c x)]
    simp [VectorForm.horizontal,grad,mvfderiv_const,pair,h]
  change A.pair g g y = _
  rw [b d,A.pair_comm g h,b (u:=h) (cost_smooth c x)]
  unfold h
  rw [A.energy_cost c,← neg_sub (φ x)]
  simp only [map_neg,LinearMap.neg_apply,neg_neg]
  ring

end DiffusionSymbol
end
end LiYau
