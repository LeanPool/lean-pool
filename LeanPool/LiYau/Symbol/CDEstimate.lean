/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.CDWindow
public import LeanPool.LiYau.Symbol.EnergyWindow

/-! # The two-gradient estimate for controlled positive heat flow -/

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
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s
local notation "Y" => VectorForm.horizontal
variable [I.Boundaryless]
open Curvature Curvature.Calculus
variable {u F : ℝ → X → ℝ} {a b t R N c ρ κ : ℝ}
  {Z : DiffusionSymbol I X}
local notation "𝒟" => A.calculus s Z
local notation "g₀" => fun r => log ∘ u r
local notation "Q" => quantity 𝒟 (g₀) a b R c
variable (h : Smooth I (Ioi 0) u) (p : ∀ t > 0, ∀ x, 0 < u t x)
  (e : ∀ t > 0, timeD u t = A.operator s (u t))
include h p e
variable (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD R ρ κ N)
  (n : 0 < N) (v : 0 < c) (l : b = 1 + κ / c) (k : 3 * c = 2 * ρ)
include j cd n v l k
variable [CompleteSpace X] {P : ℝ → X → X → ℝ} (m : A.SubunitDistance)
  (q : SmoothKernel I P)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel P)
  (mass : (∀ t > 0, ∀ x, (∫ y, P t x y ∂μ) = 1) ∨ A.HeatEnergy Z μ u)
  (w : A.Controlled Z u)
include m q K mass w
open FormData.IsDirichlet.Kernel.BG

theorem cd_estimate (i : 0 < t) (x : X) :
    A.pair (log ∘ u t) (log ∘ u t) x + c*t * Z.pair (log ∘ u t) (log ∘ u t) x ≤
      FormData.IsDirichlet.Kernel.BG.coeff b R t * timeD (g₀) t x + errorTerm b N R t := by
  have z : ∀ᶠ a in 𝓝[>] (0:ℝ), quantity 𝒟 (g₀) a b R c t x ≤ loss b N R (t-a) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds i)] with a ha y
    rcases mass with b|b
    · exact cd_window A s h p e j cd n v l k m q K b w ha y x
    exact energy_window A s h p e j cd n v l k m w b ha y x
  have V : Continuous (fun a => quantity 𝒟 (g₀) a b R c t x) := by
    simp only [quantity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,timeWeight]
    fun_prop
  have w : Continuous (fun a => loss b N R (t-a)) := by unfold loss;fun_prop
  have y := le_of_tendsto_of_tendsto (V.continuousWithinAt (x:=0) (s:=Ioi 0))
    (w.continuousWithinAt (x:=0) (s:=Ioi 0)) z
  simp only [quantity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_zero,timeWeight,loss] at y
  change (𝒟).G (log ∘ u t) (log ∘ u t) x + c*t * (𝒟).Z (log ∘ u t) (log ∘ u t) x ≤ _
  unfold FormData.IsDirichlet.Kernel.BG.coeff errorTerm
  field_simp
  apply le_of_mul_le_mul_left _ i
  linarith only [y]

end DiffusionSymbol
end
end LiYau
