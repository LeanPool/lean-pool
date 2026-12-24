/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Mixed
public import LeanPool.LiYau.Symbol.Mixed
public import LeanPool.LiYau.CD.Calculus

/-! # Smoothness and differentiation of the quadratic form along a smooth path -/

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
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless]
open Curvature
variable {J : Set ℝ} {u : ℝ → X → ℝ} {t : ℝ}
local notation "Y" => VectorForm.horizontal

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [I.Boundaryless] [IsManifold I ∞ X] in
theorem joint (o : IsOpen J) (c : Smooth I J u) (j : t ∈ J) (x : X) : Joint I u t x := by
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (o.eventually_mem j)]
    with z hz
  exact c _ hz _

omit [I.Boundaryless] in
theorem pair_smooth (o : IsOpen J) (c : Smooth I J u) :
    Smooth I J (fun t => A.pair (u t) (u t)) := by
  intro t j x
  obtain ⟨V,W,e⟩ := A.mixed x
  let G := fun i (z : ℝ × X) => Y (V i) (u z.1) z.2 * Y (W i) (u z.1) z.2
  have b := joint o c j x
  have m : ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z => ∑ i, G i z) (t,x) :=
    contMDiffAt_finsetSum (f:=G) fun i _ =>
      ((b.diff (V i)).self_of_nhds).mul (b.diff (W i)).self_of_nhds
  apply m.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto (t,x)).eventually e] with z hz
  exact hz _ _

theorem pair_time (o : IsOpen J) (c : Smooth I J u) (j : t ∈ J) (x : X) :
    HasDerivAt (fun s => A.pair (u s) (u s) x) (2 * A.pair (u t) (timeD u t) x) t := by
  obtain ⟨V,W,e⟩ := A.mixed x
  have b := joint o c j x
  have z : 2 * A.pair (u t) (timeD u t) x =
      A.pair (timeD u t) (u t) x + A.pair (u t) (timeD u t) x := by
    rw [two_mul,A.pair_comm (timeD u t)]
  rw [z]
  simp_rw [e.self_of_nhds]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (b.exchange (V i)).mul (b.exchange (W i))

end DiffusionSymbol
end
end LiYau
