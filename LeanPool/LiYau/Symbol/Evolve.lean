/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Heat
public import LeanPool.LiYau.CD.Calculus

/-! # Joint smoothness of the heat evolution of compact data -/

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
variable {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] {μ : Measure X}
variable {p : ℝ → X → X → ℝ} {a t r : ℝ}
open Curvature

/-- Integrate the input function against the heat kernel at the given time. -/
def evolve (μ : Measure X) (p : ℝ → X → X → ℝ) (f : X → ℝ) (t : ℝ) (x : X) :=
  ∫ y, p t x y * f y ∂μ

local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable [BorelSpace X] [IsFiniteMeasureOnCompacts μ] [I.Boundaryless]

theorem evolve_smooth (q : SmoothKernel I p) (c : Continuous f) (k : HasCompactSupport f) :
    Smooth I (Ioi 0) (evolve μ p f) := by
  intro t ht x
  let e := extChartAt P (t,x)
  let U := e.target ∩ (fun z => (e.symm z).1) ⁻¹' Ioi 0
  have o : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have a := (isOpen_extChartAt_target (I:=P) (t,x)).mem_nhds hz.1
    have j : ContinuousAt e.symm z := (continuousOn_extChartAt_symm _).continuousAt a
    exact inter_mem a (j.fst.eventually (isOpen_Ioi.eventually_mem hz.2))
  have m : e (t,x) ∈ U := ⟨mem_extChartAt_target _,by
    simp only [mem_preimage,e,extChartAt_to_inv]
    exact ht⟩
  have b : (evolve μ p f).uncurry =
      fun z => ∫ y in tsupport f, f y • p z.1 z.2 y ∂μ := by
    funext z
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul])]
    simp [evolve,Function.uncurry,mul_comm]
  rw [b,contMDiffAt_iff_source]
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_contDiffAt]
  apply compact_integral_smooth (I:=I) (μ:=μ)
    (g:=fun z y => p (e.symm z).1 (e.symm z).2 y)
    o k.isCompact k.isCompact.measure_lt_top.ne c m
  intro z hz y _
  have j : ContMDiffAt 𝓘(ℝ,ℝ × E) P ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt
      ((isOpen_extChartAt_target (I:=P) (t,x)).mem_nhds hz.1)
  have D : ContMDiffAt (𝓘(ℝ,ℝ × E).prod I) P ∞ (fun w : (ℝ × E) × X => e.symm w.1) (z,y) :=
    j.comp _ contMDiffAt_fst
  exact (q _ hz.2 (e.symm z).2 y).comp (z,y) (D.fst.prodMk (D.snd.prodMk contMDiffAt_snd))

end DiffusionSymbol
end
end LiYau
