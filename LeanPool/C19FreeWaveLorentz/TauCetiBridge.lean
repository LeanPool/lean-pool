/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Adapted from gpartin/LeanLorentzInvariance at commit
96208f419a0e33807d6cb35ea6b1ef8d90a37a3a.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19FreeWaveLorentz.AxialBoost
public import LeanPool.C19FreeWaveLorentz.FreeBoostBand
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.ThreeOne

/-! # Reference boosts in the independent real Lorentzian Spin group

The axis-adapted coordinate order puts the boosted longitudinal spatial coordinate
last among the three spatial components, followed by time. The signed diagonal
SL(2,C) element acts through Tau Ceti's existing Spin(3,1) equivalence and
Hermitian congruence theorem. The reference chart is exact; the corresponding
actual finite-grid native packet retains its original phase error bound.
-/
@[expose] public section

namespace LeanLorentz.TauCetiBridge
noncomputable section
open Matrix TauCeti

/-- The existing native axes act on z, y, x in that order. -/
def coordinates (axis : Fin 3) (a : FourVector) : Fin 4 → ℝ :=
  match axis with
  | 0 => ![a.2 0, a.2 1, a.2 2, a.1]
  | 1 => ![a.2 0, a.2 2, a.2 1, a.1]
  | _ => ![a.2 1, a.2 2, a.2 0, a.1]

/-- The signs are inherited from the native finite-spinor boost. -/
def signedRapidity (axis : Fin 3) (r : ℝ) : ℝ := if axis = 0 then r else -r

private theorem exp_halves (r : ℝ) :
    Real.exp (r / 2) * Real.exp (-r / 2) = 1 := by
  rw [← Real.exp_add, show r / 2 + -r / 2 = 0 by ring, Real.exp_zero]

private theorem exp_half_sq (r : ℝ) : Real.exp (r / 2) ^ 2 = Real.exp r := by
  rw [pow_two, ← Real.exp_add, show r / 2 + r / 2 = r by ring]

private theorem exp_neg_half_sq (r : ℝ) : Real.exp (-r / 2) ^ 2 = Real.exp (-r) := by
  rw [pow_two, ← Real.exp_add, show -r / 2 + -r / 2 = -r by ring]

/-- The independently formalized Spin group's determinant-one half-rapidity lift. -/
def spinMatrix (r : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(Real.exp (r / 2) : ℂ), 0; 0, (Real.exp (-r / 2) : ℂ)], by
    rw [Matrix.det_fin_two]
    change (Real.exp (r / 2) : ℂ) * (Real.exp (-r / 2) : ℂ) - 0 * 0 = 1
    rw [mul_zero, sub_zero]
    exact_mod_cast exp_halves r⟩

/-- A real Lorentzian spin element, obtained via the imported group equivalence. -/
def spinLift (r : ℝ) : spinGroup (realCliffordForm 3 1) :=
  realSpinThreeOneEquivSpecialLinear.symm (spinMatrix r)

/-- Explicit coordinate boost along the last spatial axis, with time last. -/
def axial (r : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v 0, v 1, Real.cosh r * v 2 + Real.sinh r * v 3,
    Real.cosh r * v 3 + Real.sinh r * v 2]

private theorem cosh_add_sinh (r : ℝ) : Real.cosh r + Real.sinh r = Real.exp r := by
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

private theorem cosh_sub_sinh (r : ℝ) : Real.cosh r - Real.sinh r = Real.exp (-r) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- Tau Ceti's actual vector action in the Lorentzian Spin group agrees with an axial boost.
The proof uses the imported Hermitian congruence identity, not an assumed Lorentz transformation. -/
theorem spin_action_eq_axial (r : ℝ) (v : Fin 4 → ℝ) :
    spinLift r • v = axial r v := by
  apply realCliffordThreeOneVectorEquivHermitian.injective
  apply Subtype.ext
  rw [realSpinThreeOneEquivSpecialLinear_action, spinLift,
    realSpinThreeOneEquivSpecialLinear.apply_symm_apply]
  rw [coe_realCliffordThreeOneVectorEquivHermitian_apply,
    coe_realCliffordThreeOneVectorEquivHermitian_apply]
  have hp := exp_half_sq r
  have hm := exp_neg_half_sq r
  have hpm := exp_halves r
  have hplus := cosh_add_sinh r
  have hminus := cosh_sub_sinh r
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [spinMatrix, axial, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      -Complex.ofReal_exp, -Complex.ofReal_sinh, -Complex.ofReal_cosh] <;>
    first
    | (ring; done)
    | linear_combination (v 3 + v 2) * (hp - hplus)
    | linear_combination (v 3 - v 2) * (hm - hminus)
    | linear_combination v 0 * hpm
    | linear_combination v 1 * hpm

private theorem cosh_half (r : ℝ) :
    Real.cosh (r / 2) ^ 2 + Real.sinh (r / 2) ^ 2 = Real.cosh r := by
  rw [← Real.cosh_two_mul, show 2 * (r / 2) = r by ring]

private theorem sinh_half (r : ℝ) :
    2 * Real.cosh (r / 2) * Real.sinh (r / 2) = Real.sinh r := by
  rw [mul_right_comm, ← Real.sinh_two_mul, show 2 * (r / 2) = r by ring]

/-- The exact native reference chart transforms by the independent Spin group, for all axes. -/
theorem native_continuum_boost_eq_tauCeti (axis : Fin 3) (r : ℝ) (a : FourVector) :
    coordinates axis (nativeContinuumBoost axis r a) =
      spinLift (signedRapidity axis r) • coordinates axis a := by
  rw [spin_action_eq_axial]
  funext j
  fin_cases axis <;> fin_cases j <;>
    simp [coordinates, signedRapidity, axial, nativeContinuumBoost,
      LeanDirac.covariantObservableFiniteBoostEnergy,
      LeanDirac.covariantObservableFiniteBoostMomentum, cosh_half, sinh_half,
      Real.cosh_neg, Real.sinh_neg] <;> ring

/-- External coordinate permutation is injective. -/
theorem coordinates_injective (axis : Fin 3) : Function.Injective (coordinates axis) := by
  intro a b h
  apply Prod.ext
  · fin_cases axis <;> simpa [coordinates] using congrFun h 3
  · funext j
    fin_cases axis <;> fin_cases j <;>
      first
      | simpa [coordinates] using congrFun h 0
      | simpa [coordinates] using congrFun h 1
      | simpa [coordinates] using congrFun h 2

/-- The actual selected native wave-vector's continuum shell readout transforms by the imported
Lorentzian vector action. The native finite-grid frequency is not assumed Lorentz invariant. -/
theorem native_observed_shell_tauCeti (branch : PropagatingBranch) (axis : Fin 3)
    (r : ℝ) (k : LeanDirac.LatticeMomentum) :
    coordinates axis (observedMomentum branch (boostedWaveMomentum branch axis r k)) =
      spinLift (signedRapidity axis r) • coordinates axis (observedMomentum branch k) := by
  rw [boosted_wave_momentum_matches_shell, native_continuum_boost_eq_tauCeti]

/-- The native finite-spacing phase error persists with the independently defined group action. -/
theorem native_packet_tauCeti_phase_bound {J : Type*} [Fintype J] {branch : PropagatingBranch}
    (a b : PacketChart J branch) (amplitude : J → ℂ) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (axis : Fin 3) (r : ℝ)
    (hmode : ∀ i, coordinates axis (observedMomentum branch (b.k i)) =
      spinLift (signedRapidity axis r) • coordinates axis (observedMomentum branch (a.k i)))
    (hevent : coordinates axis (observedEvent t' x') =
      spinLift (signedRapidity axis r) • coordinates axis (observedEvent t x)) :
    ‖chartPacket a amplitude t x - chartPacket b amplitude t' x'‖ ≤
      chartError a amplitude t + chartError b amplitude t' := by
  apply boosted_packet_phase_bound a b amplitude t t' x x' axis r
  · intro i
    apply coordinates_injective axis
    rw [native_continuum_boost_eq_tauCeti]
    exact hmode i
  · apply coordinates_injective axis
    rw [native_continuum_boost_eq_tauCeti]
    exact hevent

/-- A native nonzero massive boost connects the exact prepared rest and moving charts at input
and output axial momenta 0 and 1/8, with unit amplitude and genuinely nonzero rapidity. -/
theorem native_nonzero_tauCeti_matter_boost :
    ∃ (r : ℝ) (a b : PacketChart Unit .matter), r ≠ 0 ∧
      a.k () = axialMomentum 0 ∧ b.k () = axialMomentum (1/8) ∧
      coordinates 0 (observedMomentum .matter (b.k ())) =
        spinLift (signedRapidity 0 r) • coordinates 0 (observedMomentum .matter (a.k ())) ∧
      chartPacket a (fun _ => 1) 0 (fun _ => 0) = 1 := by
  obtain ⟨r, a, b, hr, ha, hb, h, hw⟩ := nonzero_boosted_matter_charts
  refine ⟨r, a, b, hr, ha, hb, ?_, hw⟩
  rw [h, native_continuum_boost_eq_tauCeti]

end
end LeanLorentz.TauCetiBridge
