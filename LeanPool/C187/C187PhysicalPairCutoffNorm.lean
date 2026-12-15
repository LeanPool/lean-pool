/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalCutoffResidual
public import LeanPool.C187.C187WeakGraphBilinear
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! A uniform bound and strong-source convergence for the exact discarded pair tail. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187.PassB

private theorem abs_pair_tail_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {V u v : X → ℝ} {K : ℝ}
    (hu : Integrable (fun x => |V x| * u x ^ 2) μ)
    (hv : Integrable (fun x => |V x| * v x ^ 2) μ)
    (huK : (∫ x, |V x| * u x ^ 2 ∂μ) ≤ K)
    (hvK : (∫ x, |V x| * v x ^ 2 ∂μ) ≤ K) (s : Set X) :
    |∫ x in s, V x * u x * v x ∂μ| ≤ K := by
  let M (x : X) := (|V x| * u x ^ 2 + |V x| * v x ^ 2) / 2
  have hM : Integrable M μ := (hu.add hv).div_const 2
  have hM0 (x : X) : 0 ≤ M x := by dsimp [M]; positivity
  have hpt (x : X) : |V x * u x * v x| ≤ M x := by
    rw [abs_mul, abs_mul, mul_assoc]
    have h := mul_le_mul_of_nonneg_left (show |u x| * |v x| ≤ (u x ^ 2 + v x ^ 2) / 2 by
      nlinarith only [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]) (abs_nonneg (V x))
    exact h.trans_eq (by unfold M; ring)
  calc
    _ ≤ ∫ x in s, |V x * u x * v x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x in s, M x ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hM.restrict (ae_of_all _ hpt)
    _ ≤ ∫ x, M x ∂μ := setIntegral_le_integral hM (ae_of_all _ hM0)
    _ ≤ K := by
      have he : (∫ x, M x ∂μ) = ((∫ x, |V x| * u x ^ 2 ∂μ) + ∫ x, |V x| * v x ^ 2 ∂μ) / 2 := by
        rw [show M = (fun x => (|V x| * u x ^ 2 + |V x| * v x ^ 2) / 2) from rfl,
          integral_div, integral_add hu hv]
      rw [he]
      linarith

variable {N M : ℕ}
local notation "G" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M 0 0

attribute [local irreducible] physicalPairCutoffResidual in
/-- The discarded signed pair term is bounded on both unit balls and tends
to zero uniformly in the test unit ball for each fixed source. -/
theorem physical_pair_tail_unit_control {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (g : ℝ) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ n (x y : G), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |g * physicalPairCutoffResidual w n (J x) (J y)| ≤ K) ∧
    ∀ x : G, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y : G, ‖y‖ ≤ 1 →
      |g * physicalPairCutoffResidual w n (J x) (J y)| ≤ ε := by
  have hBounds := exists_graph_unit_abs_pair_bound (ωx := 0) (ωy := 0) hrel
  rcases hBounds with ⟨K, hK, hu⟩
  constructor
  · refine ⟨|g| * K, mul_nonneg (abs_nonneg _) hK, fun n x y hx hy => ?_⟩
    obtain ⟨hxi, hxK⟩ := hu x hx
    obtain ⟨hyi, hyK⟩ := hu y hy
    have hb : |physicalPairCutoffResidual w n (J x) (J y)| ≤ K := by
      unfold physicalPairCutoffResidual
      exact abs_pair_tail_le hxi hyi hxK hyK _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · intro x ε hε
    have hδ : 0 < ε / (|g| + 1) := div_pos hε (by positivity)
    filter_upwards [physicalCutoff_residual_graphUnit hw hrel x hδ] with n hn
    intro y hy
    rw [abs_mul]
    calc
      _ ≤ |g| * (ε / (|g| + 1)) := mul_le_mul_of_nonneg_left (hn y hy).le (abs_nonneg _)
      _ ≤ ε := by
        rw [show |g| * (ε / (|g| + 1)) = ε * (|g| / (|g| + 1)) by ring]
        exact mul_le_of_le_one_right hε.le
          ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one))

end C187.PassB
