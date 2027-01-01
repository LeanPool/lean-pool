/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Quantity

/-! # The weighted two-gradient excess is subcaloric -/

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

theorem drift_bound (i : 0 < a) (m : a ≤ t) (x : X) :
    ∃ β, HasDerivAt (fun r => (Q) r x) β t ∧
      β ≤ (𝒟).drift (log ∘ u t) ((Q) t) x + N/2 * (b+R*(t-a))^2 := by
  have H := log_heat (D:=𝒟) h p e
  rcases m.eq_or_lt with rfl|r
  · have w := (hasDerivAt_id' a).sub_const a
    have r := (((w.pow 2).mul (timeD_has ((𝒟).G_smooth isOpen_Ioi H.1 a i x))).add
      (((w.pow 3).const_mul c).mul (timeD_has ((𝒟).Z_smooth isOpen_Ioi H.1 a i x)))).add
        (((weight_deriv b R (a-a)).comp a (h:=fun z => z-a) w).neg.mul (timeD_has (H.1.time a i x)))
    refine ⟨0,?_,?_⟩
    · simpa [-neg_mul,timeWeight] using! r
    have z : (Q) a = (fun _ => 0) := by
      funext y
      simp [quantity,timeWeight]
    rw [z]
    change 0 ≤ A.operator s (fun _ => 0) x + 2*A.pair _ (fun _ => 0) x + _
    rw [Comparison.op_const]
    rw [show A.pair (log ∘ u a) (fun _ => 0) x = 0 by
      unfold pair
      rw [mvfderiv_const]
      rfl,mul_zero,Pi.zero_apply,zero_add,zero_add]
    positivity
  exact H.bound isOpen_Ioi j cd n v l k (show t ∈ Ioi 0 from i.trans r) r x

theorem subcaloric (i : 0 < a) (m : a ≤ t) (x : X) :
    timeD (fun r y => u r y * ((Q) r y - loss b N R (r-a))) t x ≤
      A.operator s (fun y => u t y * ((Q) t y - loss b N R (t-a))) x := by
  obtain ⟨β,d,w⟩ := drift_bound A s h p e j cd n v l k i m x
  have W := (loss_deriv b N R (t-a)).comp t ((hasDerivAt_id' t).sub_const a)
  rw [mul_one] at W
  have r := i.trans_le m
  exact remove_drift A s r h (e _ r) (p _ r x)
    ((quantity_smooth A s a b R c Z h p e).slice r) d w W

end DiffusionSymbol
end
end LiYau
