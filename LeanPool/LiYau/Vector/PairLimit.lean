/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Clamp
public import LeanPool.LiYau.Vector.Distribution

/-! # A compactly weighted nonlinear L² pairing under graph convergence -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable {α : ι → ℝ} {A χ : X → ℝ} {ψ : ℝ → ℝ} {M : ℝ}


variable [IsFiniteMeasureOnCompacts μ] {u : ℕ → X → ℝ} {w : ℕ → Lp ℝ 2 μ} {z : Lp ℝ 2 μ}

theorem scalar_pair_limit (c : Continuous χ) (k : HasCompactSupport χ)
    (s : Continuous ψ) (b : ∀ t, |ψ t| ≤ M) (d : ∀ n, Continuous (u n))
    (p : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (l : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun n => ∫ x, χ x * ψ (u n x) * w n x ∂μ) atTop
      (𝓝 (∫ x, χ x * ψ (f x) * z x ∂μ)) := by
  have i : MemLp (fun x => |χ x| * M) 2 μ :=
    ((c.memLp_of_hasCompactSupport k).norm.mul_const M)
  have m (n : ℕ) : MemLp (fun x => χ x * ψ (u n x)) 2 μ :=
    (c.mul (s.comp (d n))).memLp_of_hasCompactSupport k.mul_right
  let v := fun n => (m n).toLp _
  have e (n) : ⇑(v n) =ᵐ[μ] fun x => χ x * ψ (u n x) := (m n).coeFn_toLp
  have h (n) : ∀ᵐ x ∂μ, ‖v n x‖ ≤ |χ x| * M := by
    filter_upwards [e n] with x hx
    rw [hx,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (b _) (abs_nonneg _)
  have j : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (χ x * ψ (f x))) := by
    filter_upwards [p,ae_all_iff.mpr e] with x hx hy
    simp_rw [hy]
    exact ((s.tendsto _).comp hx).const_mul _
  obtain ⟨y,r,t⟩ := FormData.dominated_L2 i h j
  rw [← pairing r]
  exact (l.inner (𝕜:=ℝ) t).congr (fun n => pairing (u:=w n) (e n))

theorem scalar_limit (c : Continuous χ) (k : HasCompactSupport χ)
    (s : Continuous ψ) (b : ∀ t, |ψ t| ≤ M) (d : ∀ n, Continuous (u n))
    (p : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, χ x * ψ (u n x) ∂μ) atTop
      (𝓝 (∫ x, χ x * ψ (f x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |χ x| * M)
    (fun n => (c.mul (s.comp (d n))).aestronglyMeasurable)
    ((c.integrable_of_hasCompactSupport k).norm.mul_const M) ?_ ?_
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (b _) (abs_nonneg _)
  filter_upwards [p] with x hx
  exact ((s.tendsto _).comp hx).const_mul _

end VectorForm
end
end LiYau
