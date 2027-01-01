/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.CaloricLinear

/-! # Degree-one covariance and the sum of squares -/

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

/-- A smooth map carrying each field to a fixed multiple of itself. -/
structure Scales (V : ι → Field I X) (φ : X → X) (a : ℝ) : Prop where
  smooth : ContMDiff I I ∞ φ
  push : ∀ i x, mfderiv I I φ x ((V i).val x) = a • (V i).val (φ x)

omit [Fintype ι] in
theorem Scales.first (j : Scales V φ a) (i : ι) (c : CMDiffAt ∞ f (φ x)) :
    horizontal (V i) (f ∘ φ) x = a * horizontal (V i) f (φ x) := by
  unfold horizontal
  rw [mvfderiv_comp_apply _ (c.mdifferentiableAt (by simp))
    ((j.smooth x).mdifferentiableAt (by simp)),j.push,map_smul,smul_eq_mul]

theorem horizontal_scale (v : Field I X) (a : ℝ) (c : CMDiffAt ∞ f x) :
    horizontal v (fun y => a*f y) x = a * horizontal v f x := by
  change horizontal v ((fun _ => a)*f) x = _
  unfold horizontal
  rw [mvfderiv_mul mdifferentiableAt_const (c.mdifferentiableAt (by simp))]
  simp [mvfderiv_const]

theorem Scales.second (j : Scales V φ a) (c : Joint I u t (φ x)) :
    laplace V 0 (u t ∘ φ) x = a^2 * laplace V 0 (u t) (φ x) := by
  simp only [laplace,Pi.zero_apply,zero_mul,sub_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : horizontal (V i) (u t ∘ φ) =ᶠ[𝓝 x]
      fun y => a * diff (V i) u t (φ y) := by
    filter_upwards [((continuous_const.prodMk j.smooth.continuous).tendsto x).eventually c]
      with y hy
    exact j.first i (hy.comp _ (contMDiffAt_const.prodMk contMDiffAt_id))
  have p := (c.diff (V i)).space
  rw [horizontal_congr _ e]
  change horizontal (V i) (fun y => a * (diff (V i) u t ∘ φ) y) x = _
  rw [horizontal_scale _ _ (p.comp _ (j.smooth x))]
  rw [j.first i p]
  unfold diff
  ring

end VectorForm
end
end LiYau
