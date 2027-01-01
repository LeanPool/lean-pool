/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.KernelEquation
public import LeanPool.LiYau.Vector.ClassicalLY
public import LeanPool.LiYau.Form.IntrinsicLY

/-! # From pointwise classical logarithmic bounds to the intrinsic kernel estimate -/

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
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable (K : FormData.IsDirichlet.Kernel (dirichlet μ V (adjointsOf B)) p)
include B K

omit [μ.IsOpenPosMeasure] in
theorem kernel_bound (q : SmoothRows I p) (j : 0 < t) (x : X)
    (b : ∀ y, LogBound V (fun s => p s x) t y δ M) :
    ∀ᵐ y ∂μ, (hV).localGamma dV (fun z => Real.log (p t x z)) y ≤
      δ * (deriv (fun s => p s x y) t / p t x y) + 0 + M/t := by
  have c : CMDiff ∞ (fun z => Real.log (p t x z)) := fun z =>
    (Real.contDiffAt_log.mpr (K.pos _ j x z).ne').contMDiffAt.comp z (q x _ j z).space
  filter_upwards [gamma_smooth D c] with y hy
  rw [hy,add_zero]
  have e := b y
  unfold LogBound at e
  rw [((q x _ j y).time.log (K.pos _ j x y).ne').deriv] at e
  exact (sub_le_iff_le_add'.mp e)

theorem kernel_small [CompactSpace X] (q : SmoothRows I p) (h : LocalEstimate V A) :
    ∃ r M δ : ℝ, 0 < r ∧ 0 < M ∧ 1 ≤ δ ∧
      ∀ t > 0, t ≤ r → ∀ x : X, ∀ᵐ y ∂μ,
        (hV).localGamma dV (fun z => Real.log (p t x z)) y ≤
          δ * (deriv (fun s => p s x y) t / p t x y) + 0 + M/t := by
  obtain ⟨r,M,δ,l,d,k,b⟩ := h _ isCompact_univ
  refine ⟨r^2,M,δ,by positivity,d,k,?_⟩
  intro t j i x
  apply kernel_bound B K q j x
  intro y
  apply initial_face j
  intro R g e
  have z : R ≤ r := by nlinarith
  have a : cyl t y R ⊆ Ioi 0 ×ˢ univ := fun w hw =>
    ⟨lt_of_lt_of_le (sub_pos.mpr e) hw.1.1,mem_univ _⟩
  exact (b y (mem_univ _) t R g z).2 _ ((kernel_caloric B K q x).mono a)
    fun w hw => K.pos _ (a hw).1 _ _

end VectorForm
end
end LiYau
