/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Flux
public import LeanPool.LiYau.Form.ExteriorHeat

/-! # Exponential volume growth makes the boundary flux vanish -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric
variable {R S T ε : ℝ} {a : F} {v : Lp ℝ 2 μ} {χ : X → ℝ} {U V : Set X}
variable {α C : ℝ} {w : F} {o : X}

include m K in
theorem flux_decay (grow : ∀ r > 0, μ (ball o r) ≤ ENNReal.ofReal (C * exp (α * r)))
    (p : 1 ≤ R) (k : 4 * T * (5 * |α| + 2) ≤ R) (j : ∀ᵐ x ∂μ, x ∉ ball o R → v x = 0)
    (i : ⇑(D.j w) =ᵐ[μ] LiYau.cutoff o (2 * R + 1) 1)
    (hs : 0 < ε) (l : ε ≤ t) (r : t ≤ T) :
    |D.energy (h.heatLift v t) w| ≤ ((2/ε+4)*‖v‖^2 + |C|) * exp (-R) := by
  have ht := hs.trans_le l
  have hT := ht.trans_le r
  have hR : 0 < R := by linarith
  obtain ⟨g,c,e⟩ := K.continuous_version ht v
  have z : ⇑(D.j (h.heatLift v t)) =ᵐ[μ] g := by rw [h.j_heatLift _ ht]; exact e
  let q := (5*|α|+1)*R
  apply (h.flux_cutoff d m o (by positivity : 0 < 2 * R + 1) q i z).trans
  rw [add_mul ((2/ε+4)*‖v‖^2)]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (h.exterior_heat d m K o hR j hs l r e c) (exp_pos q).le).trans
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    unfold q
    linarith only [mul_le_mul_of_nonneg_right k hR.le]
  have b : (μ (ball o (2 * R + 1 + 2))).toReal ≤ |C| * exp (α*(2 * R + 1 + 2)) := by
    have y := (grow _ (by positivity : 0 < 2 * R + 1 + 2)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le))
    exact (ENNReal.toReal_le_toReal (y.trans_lt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr y |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  apply (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [exp_le_exp]
  unfold q
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self α) (by positivity : 0 ≤ 2 * R + 1 + 2),
    mul_le_mul_of_nonneg_left p (abs_nonneg α)]

end
end LiYau.FormData.IsDirichlet
