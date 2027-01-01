/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.Core.V37Substrate
public import LeanPool.C19Pauli.Native

/-! The positive charge normalization is a velocity pairing of the actual
V3.7 action. The odd part of the kinetic polynomial extracts its linear
coefficient exactly, without a small-step hypothesis. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac (UniformCell2)
open Complex (I)
open scoped ComplexConjugate

namespace Action

open LeanEinstein.V37Substrate

/-- Put the two transverse amplitudes in the first two components of the native field. -/
def lift2 (q : UniformCell2) : C3
  | 0 => q 0
  | 1 => q 1
  | _ => 0

/-- Vary the velocity along the negative phase direction while keeping the position fixed. -/
def phaseVelocity (p v : UniformCell2) (t : ℝ) : C3 :=
  lift2 (fun j => v j - t * I * p j)

theorem phase_odd (p v : UniformCell2) (t : ℝ) :
    density (phaseVelocity p v t) - density (phaseVelocity p v (-t)) =
      4 * t * (-(∑ j, (v j * conj (p j)).im)) := by
  simp [density, phaseVelocity, lift2, Fin.sum_univ_succ, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

variable {S : Type} [Fintype S] (g : C19Lattice S)
  (p v : S → UniformCell2) (c w : S → C3)

/-- A velocity probe of the Lagrangian at fixed fields, with the sign of
the positive-frequency branch. No modified velocity is evolved. -/
def sample (t : ℝ) : ℝ :=
  action g ⟨fun i => lift2 (p i), c⟩ ⟨fun i => phaseVelocity (p i) (v i) t, w⟩

theorem action_odd (t : ℝ) :
    sample g p v c w t - sample g p v c w (-t) =
      2 * t * ∑ i, (-(∑ j, (v i j * conj (p i j)).im)) := by
  unfold sample action kinetic
  rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, ← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [phase_odd]
  rw [← Finset.mul_sum]
  ring

end Action

open LeanDirac C19Heisenberg

variable {L : ℕ} [NeZero L] (q : PeriodicCubicMomentum L → UniformCell2)

/-- Native packet charge extracted by an exact central difference in velocity. -/
def actionCharge : ℝ :=
  let c : PeriodicCubicSite L → LeanEinstein.V37Substrate.C3 :=
    fun _ j => if j = 2 then (chi0 : ℂ) else 0
  let f := Action.sample (LeanEinstein.V37Substrate.periodicC19Geometry L)
    (periodicPositiveNativePosition L q) (periodicPositiveNativeVelocity L energy q)
    c (fun _ _ => 0)
  ((f 1 - f (-1)) / 2) / Fintype.card (PeriodicCubicSite L)

theorem action_charge_eq : actionCharge q = charge q := by
  unfold actionCharge
  dsimp only
  rw [Action.action_odd, mul_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  unfold charge periodicAveragedNativePositiveCharge
  simp only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, Fintype.expect_eq_sum_div_card,
    Complex.div_natCast_im, Complex.im_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
    neg_div]
  rw [Finset.sum_comm]

/-- The same two signs exhaust the action's phase pairing. -/
theorem exhaust_action (hq : ∃ k, q k ≠ 0) (u : Direction) (hu : u.dot u = 1) :
    periodicAveragedDiracDensity (fun x => projectSpin u 1 (wave q x)) +
      periodicAveragedDiracDensity (fun x => projectSpin u (-1) (wave q x)) =
        actionCharge q := by
  rw [measured_weight, measured_weight, action_charge_eq]
  exact (native_moments q hq u hu).1

/-- The fractions are evaluated in the synthesized field, then divided by
the common V3.7 phase pairing. -/
def share (u : Direction) (r : ℝ) : ℝ :=
  periodicAveragedDiracDensity (fun x => projectSpin u r (wave q x)) / actionCharge q

theorem share_eq (u : Direction) (r : ℝ) :
    share q u r = fraction Finset.univ (modes q) u r := by
  rw [share, measured_weight, action_charge_eq, fraction, native_power, native_filter]

/-- Product of the two spin shares with their common action normalization.
By `measured_eq`, it equals the spin variance for a nonzero periodic preparation
and a unit direction. -/
def measuredVariance (u : Direction) := share q u 1 * share q u (-1)

theorem measured_eq (hq : ∃ k, q k ≠ 0) (u : Direction) (hu : u.dot u = 1) :
    measuredVariance q u = varSpin Finset.univ (modes q) u := by
  rw [measuredVariance, share_eq, share_eq]
  exact (spin_weights Finset.univ (modes q) (by rw [native_power]; exact charge_pos q hq) u hu).2.2

theorem action_sum (hq : ∃ k, q k ≠ 0) :
    1/2 ≤ measuredVariance q (axisDir 0) + measuredVariance q (axisDir 1) +
      measuredVariance q (axisDir 2) := by
  rw [measured_eq q hq _ (axis_unit 0), measured_eq q hq _ (axis_unit 1),
    measured_eq q hq _ (axis_unit 2)]
  exact total_bound Finset.univ (modes q) (by rw [native_power]; exact charge_pos q hq)

end C19Pauli
