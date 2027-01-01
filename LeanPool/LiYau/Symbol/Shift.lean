/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Data

/-! # Positive regularization and uniform bounds on the logarithmic derivatives -/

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

open Curvature Curvature.Calculus
variable {Z : DiffusionSymbol I X} {u : ℝ → X → ℝ} {a b t R N c ρ κ : ℝ}
/-- Add a constant to every value of the time-space function. -/
def shift (u : ℝ → X → ℝ) (ε : ℝ) (r : ℝ) (x : X) := u r x + ε

variable (h : Smooth I (Ioi 0) u) {ε : ℝ}

include h
omit [IsManifold I ∞ X] in
theorem shift_smooth (ε : ℝ) : Smooth I (Ioi 0) (shift u ε) :=
  fun _ j x => (h _ j x).add contMDiffAt_const

omit [IsManifold I ∞ X] in
theorem shift_time (ε : ℝ) (j : 0 < t) :
    timeD (shift u ε) t = timeD u t :=
  funext fun x => ((timeD_has (h t j x)).add_const ε).deriv

theorem shift_controlled (m : ∀ t > 0, ∀ x, 0 ≤ u t x)
    {B : ℝ} (y : ∀ t > 0, ∀ x, |u t x| ≤ B ∧ |timeD u t x| ≤ B)
    (w : ∀ a T : ℝ, 0 < a → a < T → ∃ M : ℝ, ∀ t ∈ Icc a T, ∀ x,
      A.pair (u t) (u t) x ≤ M ∧ Z.pair (u t) (u t) x ≤ M)
    (v : 0 < ε) : A.Controlled Z (shift u ε) := by
  intro a t i j
  obtain ⟨M,p⟩ := w a t i j
  refine ⟨max (B+ε) (max (M/ε^2) (B/ε)),fun r hr x => ?_⟩
  have z := i.trans_le hr.1
  have q (x) : ε ≤ shift u ε r x := le_add_of_nonneg_left (m r z x)
  have g (x) := v.trans_le (q x)
  have C := h.slice (show r ∈ Ioi 0 from z)
  have d := (shift_smooth h ε).slice (show r ∈ Ioi 0 from z)
  have l (D : DiffusionSymbol I X) (b : D.pair (u r) (u r) x ≤ M) :
      |D.pair (log ∘ shift u ε r) (log ∘ shift u ε r) x| ≤ M/ε^2 := by
    rw [abs_of_nonneg (D.pair_nonneg _ _),D.log_energy d g,
      show shift u ε r = (fun y => u r y + ε) from rfl,D.shift_energy C]
    exact div_le_div₀ (le_trans (D.pair_nonneg _ _) b) b (by positivity)
      (pow_le_pow_left₀ v.le (q x) 2)
  obtain ⟨b₁,b₂⟩ := p r hr x
  have L := le_trans (le_max_left (M/ε^2) (B/ε)) (le_max_right (B+ε) _)
  refine ⟨le_trans ?_ (le_max_left _ _),(l A b₁).trans L,(l Z b₂).trans L,
    le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))⟩
  · rw [abs_of_pos (g x)]
    exact add_le_add ((le_abs_self _).trans (y _ z x).1) le_rfl
  change |deriv (fun s => log (shift u ε s x)) r| ≤ _
  rw [((timeD_has (shift_smooth h ε r z x)).log (g x).ne').deriv,
    shift_time h ε z,abs_div,abs_of_pos (g x)]
  exact div_le_div₀ ((abs_nonneg _).trans (y _ z x).2) (y _ z x).2 v (q x)

end DiffusionSymbol
end
end LiYau
