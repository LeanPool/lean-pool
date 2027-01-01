/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Direction
public import LeanPool.LiYau.Vector.PairLimit

/-! # Weak chain rule against a compactly supported smooth test -/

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


variable [IsFiniteMeasureOnCompacts μ]

theorem weak_chain (a : Space μ V) (D : Adjoint μ (along V α) A)
    (c : CMDiff ∞ χ) (k : HasCompactSupport χ) (s : ContDiff ℝ ∞ ψ) (z : ψ 0 = 0)
    {N : ℝ} (b : ∀ t, |ψ t| ≤ M) (d : ∀ t, |deriv ψ t| ≤ N) :
    (∫ x, χ x * deriv ψ (read μ V none a x) * direction μ V α a x ∂μ) =
      ∫ x, (A x * χ x - horizontal (along V α) χ x) * ψ (read μ V none a x) ∂μ := by
  obtain ⟨u,m,t⟩ := seq a
  choose f j l e using m
  have r (n) : ⇑(read μ V none (u n)) =ᵐ[μ] f n := e n none
  obtain ⟨w,hw,q⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((read μ V none).continuous.tendsto a).comp t)).exists_seq_tendsto_ae
  have p : ∀ᵐ x ∂μ, Tendsto (fun n => f (w n) x) atTop (𝓝 (read μ V none a x)) := by
    filter_upwards [q,ae_all_iff.mpr r] with x hx hy
    exact hx.congr fun _ => hy _
  have B := scalar_pair_limit c.continuous k (s.continuous_deriv (by simp)) d
    (fun n => (j (w n)).continuous) p
    (((direction μ V α).continuous.tendsto a).comp (t.comp hw.tendsto_atTop))
  have C := scalar_limit ((D.1.mul c.continuous).sub (horizontal_continuous (along V α) c))
    (k.mul_left.sub (compact _ k)) s.continuous b (fun n => (j (w n)).continuous) p
  apply tendsto_nhds_unique_of_eventuallyEq B C
  filter_upwards with n
  refine Eq.trans ?_ (scalar_integral D c (j (w n)) s (l _) z)
  apply integral_congr_ae
  have h (i) : ⇑(read μ V i (u (w n))) =ᵐ[μ] component V (f (w n)) i := e _ i
  filter_upwards [direction_core α h] with x hx
  simp only [Function.comp_apply,hx]

end VectorForm
end
end LiYau
