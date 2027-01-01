/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Correction

/-! # Chain rule for the logarithmic page kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}

theorem log_value (d : ℕ) (h : 0 < t) (b : 0 < factor N same v) (D : ℝ) :
    log (gaussian d t D * factor N same v) =
      -(dim d)/2 * log (4*π*t) + (-D/(4*t)) + log (factor N same v) := by
  rw [gaussian,log_mul (by positivity) b.ne',log_mul (by positivity) (exp_pos _).ne',
    log_rpow (by positivity),log_exp]

theorem factor_cont (N : ℕ) (same : Bool) : Continuous (factor N same) := by
  cases same
  · change Continuous (fun _ : ℝ => 2 / (N : ℝ))
    exact continuous_const
  · change Continuous (fun v : ℝ => 1 - reflect N * exp (-v))
    fun_prop

theorem log_chain (d : ℕ) (same : Bool) {τ B V : ℝ → ℝ} {a b c u : ℝ}
    (p : 2 ≤ N) (h : 0 < τ u) (k : 0 ≤ V u)
    (i : HasDerivAt τ a u) (j : HasDerivAt B b u) (l : HasDerivAt V c u) :
    HasDerivAt (fun z => log (gaussian d (τ z) (B z) * factor N same (V z)))
      (-dim d * a / (2 * τ u) + (B u * a - b * τ u) / (4 * τ u ^ 2)
        + adjust N same (V u) * c) u := by
  have g := ((i.const_mul (4*π)).log (by positivity)).const_mul (-dim d/2)
  have f := (j.neg.div (i.const_mul 4) (by positivity))
  have w := (log_factor p k same).comp u l
  refine ((g.add f).add w).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [i.continuousAt.eventually (lt_mem_nhds h),
      ((factor_cont N same).continuousAt.comp l.continuousAt).eventually
        (lt_mem_nhds (factor_pos p k same))] with z h₁ h₂
    exact log_value _ h₁ h₂ _
  simp only [Pi.neg_apply]
  have := Real.pi_pos
  field_simp
  ring

end
end LiYau.Book
