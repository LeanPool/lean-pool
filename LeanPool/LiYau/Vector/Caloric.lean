/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Mixed
public import LeanPool.LiYau.TemporalCompact

/-! # Classical caloric functions and their time derivatives -/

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

/-- The equation and smoothness hold on a neighborhood of each point, including
the parabolic boundary when D is a closed cylinder. -/
def Caloric (V : ι → Field I X) (A : ι → X → ℝ) (u : ℝ → X → ℝ) (D : Set (ℝ × X)) :=
  ∀ q ∈ D, ∀ᶠ z : ℝ × X in 𝓝 q, ContMDiffAt P S ∞ u.uncurry z ∧
    dt u z.1 z.2 = laplace V A (u z.1) z.2

theorem Caloric.mono (h : Caloric V A u D) (i : T ⊆ D) : Caloric V A u T :=
  fun q j => h q (i j)

theorem Caloric.joint (h : Caloric V A u D) (i : (t, x) ∈ D) : Joint I u t x :=
  (h _ i).mono fun _ hz => hz.1

theorem Caloric.continuous (h : Caloric V A u D) : ContinuousOn u.uncurry D :=
  fun _ i => (h _ i).self_of_nhds.1.continuousAt.continuousWithinAt

theorem Joint.laplace_time [I.Boundaryless] (h : Joint I u t x) (V : ι → Field I X)
    (A : ι → X → ℝ) :
    HasDerivAt (fun s => laplace V A (u s) x) (laplace V A (VectorForm.dt u t) x) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have j : VectorForm.dt (VectorForm.diff (V i) u) t =ᶠ[𝓝 x]
      horizontal (V i) (VectorForm.dt u t) := by
    have e : ∀ᶠ y in 𝓝 x, Joint I u t y :=
      ((continuous_const.prodMk continuous_id).tendsto x).eventually h.eventually_nhds
    filter_upwards [e] with y hy
    exact (hy.exchange (V i)).deriv
  have a := (h.diff (V i)).exchange (V i)
  rw [horizontal_congr (V i) j] at a
  exact a.sub ((h.exchange (V i)).const_mul _)

theorem Caloric.time [I.Boundaryless] (h : Caloric V A u D) :
    Caloric V A (dt u) D := by
  intro q i
  filter_upwards [(h q i).eventually_nhds] with ⟨s,y⟩ hs
  have a : Joint I u s y := hs.mono fun _ hz => hz.1
  refine ⟨a.dt.self_of_nhds,?_⟩
  apply ((a.laplace_time V A).congr_of_eventuallyEq ?_).deriv
  filter_upwards [((continuous_id.prodMk continuous_const).tendsto s).eventually hs] with z hz
  exact hz.2

end VectorForm
end
end LiYau
