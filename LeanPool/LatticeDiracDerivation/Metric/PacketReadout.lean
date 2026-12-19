/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMetricDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Metric.MaterialClock

/-! Error transfer for the same material measurements as MaterialClock.
The bounds concern samples. They do not assume that measurement errors
are themselves solutions. -/

@[expose] public section

namespace LeanMetric.LocalTensor
open LeanDirac LeanGauge Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι]

/-- Two coherent packet samples after removing the common rotation.
The two errors can include boundary returns or nonlinear corrections.
All mode weights here are complex material amplitudes. -/
theorem packet_bound (w z : ι → ℂ) (u v L : ℂ) {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hn : (∑ j, w j) + u ≠ 0) :
    ‖readPhase x y (x * ((∑ j, w j) + u)) (y * ((∑ j, z j * w j) + v)) - L‖ ≤
      ((∑ j, ‖z j - L‖ * ‖w j‖) + ‖v‖ + ‖L‖ * ‖u‖) / ‖(∑ j, w j) + u‖ := by
  have eq : readPhase x y (x*((∑ j, w j)+u)) (y*((∑ j, z j*w j)+v)) - L =
      ((∑ j, (z j-L)*w j)+v-L*u) / ((∑ j, w j)+u) := by
    simp only [readPhase,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    field_simp
    ring
  rw [eq,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  apply add_le_add_left
  refine (norm_add_le ..).trans (add_le_add_left ?_ _)
  simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset ι) (fun j => (z j-L)*w j)

/-- Packet convergence allows destructive interference as long as the
total weighted error decays faster than the incident reading. -/
theorem packet_limit {w z : ℕ → ι → ℂ} {u v x y : ℕ → ℂ} {L : ℂ}
    (nz : ∀ᶠ n in atTop, x n ≠ 0 ∧ y n ≠ 0 ∧ (∑ j, w n j) + u n ≠ 0)
    (budget : Tendsto (fun n => ((∑ j, ‖z n j - L‖ * ‖w n j‖) + ‖v n‖ + ‖L‖ * ‖u n‖) /
      ‖(∑ j, w n j) + u n‖) atTop (𝓝 0)) :
    Tendsto (fun n => readPhase (x n) (y n) (x n * ((∑ j, w n j) + u n))
      (y n * ((∑ j, z n j * w n j) + v n))) atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ budget
  filter_upwards [nz] with n h
  exact packet_bound (w n) (z n) (u n) (v n) L h.1 h.2.1 h.2.2

/-- Two nearly identical phase factors can still give a fixed error
near destructive interference. This is a sample-level conditioning test. -/
theorem cancellation {x y ε L : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (he : ε ≠ 0) :
    readPhase x y (x * (1 + (ε - 1))) (y * ((L + ε) * 1 + L * (ε - 1))) = L + 1 := by
  have e : 1+(ε-1) = ε := by ring
  rw [e,readPhase]
  field_simp
  ring

/-- Signed error in the one-step longitudinal recurrence, normalized
by h squared and by the current sample. -/
def discrepancy (r p h : ℝ) (x y : ℂ) : ℂ :=
  (y-rotor h (massB r p)*x) / ((h:ℂ)^2*x)

/-- Exact error transfer, retaining the measured amplitude correction. -/
theorem clock_identity {h : ℝ} (r p : ℝ) {x : ℂ} (y : ℂ) (hx : x ≠ 0) (hh : h ≠ 0) :
    readClock h x y =
      Real.sqrt (r ^ 2 + p ^ 2 - Complex.normSq x - 2 * (discrepancy r p h x y).re) / 19 := by
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  have e : y/x = rotor h (massB r p) + ((h^2:ℝ):ℂ) * discrepancy r p h x y := by
    unfold discrepancy
    push_cast
    field_simp
    ring
  have m : massB r p = r^2+p^2 := by
    simp [massB,loadP,Complex.normSq_ofReal,pow_two]
  unfold readClock
  rw [e,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,m]
  congr 2
  rw [rotor]
  dsimp
  field_simp
  ring

/-- Only the real part of the scaled residual has to vanish. No
uniform lower bound on the step is needed. -/
theorem clock_limit {r p : ℝ} {h : ℕ → ℝ} {x y : ℕ → ℂ}
    (nz : ∀ᶠ n in atTop, x n ≠ 0 ∧ h n ≠ 0)
    (amp : Tendsto (fun n => Complex.normSq (x n)) atTop (𝓝 (p ^ 2)))
    (err : Tendsto (fun n => (discrepancy r p (h n) (x n) (y n)).re) atTop (𝓝 0)) :
    Tendsto (fun n => readClock (h n) (x n) (y n)) atTop (𝓝 (|r| / 19)) := by
  have t := (((tendsto_const_nhds (x:=r^2+p^2)).sub amp).sub (err.const_mul 2)).sqrt.div_const 19
  rw [add_sub_cancel_right,mul_zero,sub_zero,Real.sqrt_sq_eq_abs] at t
  apply t.congr'
  filter_upwards [nz] with n ne
  exact (clock_identity r p (y n) ne.1 ne.2).symm

/-- A perturbation proportional to h squared can bias the recovered
radius by a fixed amount even under arbitrary refinement. -/
theorem quadratic_bias (r p d h : ℝ) (hp : p ≠ 0) (hh : h ≠ 0) :
    let x : ℂ := p
    let y := rotor h (massB r p)*x
    readClock h x (y + (h:ℂ)^2*x*d) = Real.sqrt (r^2-2*d)/19 ∧
    ‖(y+(h:ℂ)^2*x*d)-y‖ = h^2 * |p| * |d| := by
  intro x y
  have hx : x ≠ 0 := by unfold x; exact_mod_cast hp
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  have e : discrepancy r p h x (y+(h:ℂ)^2*x*d) = d := by
    unfold discrepancy y
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 2 hc) hx)]
  rw [clock_identity r p _ hx hh,e,Complex.ofReal_re,add_sub_cancel_left]
  simp [x,Complex.normSq_ofReal,pow_two]

end
end LeanMetric.LocalTensor
