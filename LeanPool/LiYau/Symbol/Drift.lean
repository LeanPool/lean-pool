/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.OpProduct
public import LeanPool.LiYau.Symbol.Calculus
public import LeanPool.LiYau.Symbol.Comparison

/-! # Removing the logarithmic drift by multiplying by the positive heat solution -/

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
local notation "D" => A.calculus s Z

omit [I.Boundaryless] in
theorem op_translate (c : CMDiff ∞ f) (r : ℝ) :
    A.operator s (fun x => f x + r) = A.operator s f := by
  exact (A.op_add s c (contMDiff_const (c:=r))).trans
    (by rw [Comparison.op_const,add_zero])

omit s [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
    [BorelSpace X] [ν.IsAddHaarMeasure] in
theorem pair_translate (d : CMDiff ∞ f) (r : ℝ) (x : X) :
    A.pair g (fun y => f y + r) x = A.pair g f x := by
  unfold pair
  rw [show (fun y => f y + r) = f + (fun _ => r) from rfl,
    mvfderiv_add ((d x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const,add_zero]

theorem remove_drift (j : 0 < t) (h : Smooth I (Ioi 0) u)
    (e : timeD u t = A.operator s (u t)) (p : 0 < u t x)
    (k : CMDiff ∞ (F t)) {β γ : ℝ} (y : HasDerivAt (fun r => F r x) β t)
    (l : β ≤ (D).drift (log ∘ u t) (F t) x + γ)
    {G : ℝ → ℝ} (a : HasDerivAt G γ t) :
    timeD (fun r z => u r z * (F r z - G r)) t x ≤
      A.operator s (fun z => u t z * (F t z - G t)) x := by
  have b := h.slice (show t ∈ Ioi 0 from j)
  have w : CMDiff ∞ (fun z => F t z - G t) := k.sub contMDiff_const
  have Q : A.pair (log ∘ u t) (F t) x = A.pair (u t) (F t) x / u t x := by
    rw [A.pair_comm,A.pair_comm (u t)]
    exact horizontal_log (A.grad k) (b x) p
  change β ≤ A.operator s (F t) x + 2*A.pair (log ∘ u t) (F t) x + γ at l
  rw [Q] at l
  have r := (timeD_has (h t j x)).fun_mul (y.fun_sub a)
  change deriv (fun s => u s x * (F s x - G s)) t ≤
    A.operator s (u t * (fun z => F t z - G t)) x
  rw [r.deriv,e,A.op_product s b w]
  simp_rw [sub_eq_add_neg, A.op_translate s k,A.pair_translate k]
  have z := mul_le_mul_of_nonneg_left l p.le
  field_simp at z
  linarith

end DiffusionSymbol
end
end LiYau
