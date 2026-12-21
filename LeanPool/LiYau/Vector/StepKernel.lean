/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.StepCD

/-! # Kernel Li–Yau from step two and transverse symmetries -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {α : Type*} [Fintype α] {Z : α → Field I X} {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s

variable [I.Boundaryless] [Nontrivial E] [CompactSpace X]
  [μ.Regular] [μ.IsOpenPosMeasure]
  (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
local notation "dV" => dominant D
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
open Bochner

omit [Fintype α] in
theorem SmoothDensity.step_kernel [Finite α] {p : ℝ → X → X → ℝ}
    (b : ∀ x, StepTwo V x) (z : ∀ x, FullRank (Sum.elim V Z) x)
    (r : Symmetries V A Z) (a : ∀ i, CMDiff ∞ (A i))
    (e : SubunitDistance V) (K : (hV).Kernel p) (q : SmoothRows I p) :
    ∃ C R δ : ℝ, 0 < C ∧ 0 ≤ R ∧ 1 ≤ δ ∧ (hV).HasLY dV p C R δ := by
  let _ := Fintype.ofFinite α
  have m := e.intrinsic D
  have v := fun i => And.intro (a i) (B i)
  obtain ⟨j,R,ρ,κ,y,k,H⟩ := step_cd s b z v r
  let N := 8 * (Fintype.card ι + 1 : ℝ)
  have n : 0 < N := by unfold N; positivity
  let L := (squares V).calculus s (squares Z)
  have u : ∀ x, ∀ t > 0, dt (fun r => p r x) t = L.L (p t x) := by
    intro x t j
    have c : CMDiff ∞ (p t x) := fun y => (q x _ j y).space
    exact (kernel_equation B K q x j).trans (squares_operator s c v).symm
  have g : ∀ f : X → ℝ, CMDiff ∞ f → (hV).localGamma dV f =ᵐ[μ] L.G f f := by
    intro f c
    exact (gamma_smooth D c).trans (Filter.EventuallyEq.of_eq (squares_pair V f f).symm)
  have t := BG.compact_LY (B := L) _ _ K m
    (fun x _ j y => (q x _ j y).self_of_nhds) u g
    j H n y k
  let Q := 1 + 3*κ/(2*ρ)
  have i : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  have l : 0 < BG.A Q N := mul_pos (zero_lt_one.trans_le (BG.delta_one i)) (BG.cost_pos i n)
  exact ⟨BG.A Q N,BG.A Q N * max 0 R,BG.delta Q,l,
    mul_nonneg l.le (le_max_left _ _), BG.delta_one i,t⟩

end
end LiYau.VectorForm
