/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The reused stencil moments and axis relabeling incorporate Vilin97's LeanPool PR #1325 revision
e19538f82cda038ad2ec24d4e8ad6874699f0a18.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.VacuumSectorChecks
public import Mathlib.Data.Fin.Tuple.Reflection
import LeanPool.LatticeDiracDerivation.LatticeArtifacts

/-! # Quantitative spatial and temporal defects of the V3.7 vacuum spectrum -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate
open BigOperators

/-- The squared Euclidean length of the lattice wave vector. -/
def momentumNormSq (k : LeanDirac.LatticeMomentum) : ℝ := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2

/-- The exact stencil expressed in the three Cartesian cosines. -/
theorem transport_cartesian (k : LeanDirac.LatticeMomentum) :
    LeanDirac.c19TransportSymbol k =
      48 - 8 * (Real.cos (k 0) + Real.cos (k 1) + Real.cos (k 2) +
        Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 0) * Real.cos (k 2) +
        Real.cos (k 1) * Real.cos (k 2)) := by
  simp only [LeanDirac.c19TransportSymbol, LeanDirac.c19Character,
    LeanDirac.normSq_one_sub_exp_I, LeanDirac.c19PhaseAngle, Fin.sum_univ_ofNat]
  norm_num [LeanDirac.c19Weight, LeanDirac.c19Coord, Real.cos_add, Real.cos_sub, Real.cos_neg]
  ring

/-- An oblique wave vector with the same length as an axial mode at `π`. -/
def obliqueWitness : LeanDirac.LatticeMomentum :=
  ![2 * Real.pi / 3, 2 * Real.pi / 3, Real.pi / 3]

/-- A strict anisotropy witness with both wave vectors in the first
Brillouin cube and with equal Euclidean squared magnitude. -/
theorem finite_spacing_direction_defect :
    momentumNormSq (axialMomentum Real.pi) = momentumNormSq obliqueWitness ∧
    LeanDirac.c19TransportSymbol (axialMomentum Real.pi) = 48 ∧
    LeanDirac.c19TransportSymbol obliqueWitness = 54 := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  refine ⟨?_, ?_, ?_⟩
  · simp [momentumNormSq, axialMomentum, obliqueWitness, Matrix.cons_val_two]
    ring
  · rw [axial_transport_symbol, Real.cos_pi]
    norm_num
  · rw [transport_cartesian]
    norm_num [obliqueWitness, Matrix.cons_val_two, hc, Real.cos_pi_div_three]

/-- The second moment is isotropic and the fourth moment is also isotropic.
This identity controls the angular dependence of the first spatial correction. -/
theorem c19_fourth_moment (k : LeanDirac.LatticeMomentum) :
    (∑ n : LeanDirac.C19Neighbor,
        LeanDirac.c19Weight n * LeanDirac.c19PhaseAngle k n ^ 4) =
      12 * momentumNormSq k ^ 2 :=
  LeanDirac.free_fermion_c19_fourth_phase_moment_isotropic k

/-- Exchanging the first and third axes relabels the corresponding face and edge offsets. -/
private theorem axis_sixth_moment_relabel (r : ℝ) :
    LeanDirac.freeFermionC19SixthPhaseMoment (axialMomentum r) =
      LeanDirac.freeFermionC19SixthPhaseMoment (LeanDirac.freeFermionAxisMomentum r) := by
  let swap : LeanDirac.C19Neighbor → LeanDirac.C19Neighbor :=
    ![4, 5, 2, 3, 0, 1, 14, 16, 15, 17, 10, 12, 11, 13, 6, 8, 7, 9]
  have involutive : Function.Involutive swap := by
    intro n
    fin_cases n <;> rfl
  let relabel : LeanDirac.C19Neighbor ≃ LeanDirac.C19Neighbor :=
    ⟨swap, swap, involutive, involutive⟩
  have coord (n : LeanDirac.C19Neighbor) :
      LeanDirac.c19Coord 2 n = LeanDirac.c19Coord 0 (relabel n) := by
    fin_cases n <;> rfl
  have weight (n : LeanDirac.C19Neighbor) :
      LeanDirac.c19Weight n = LeanDirac.c19Weight (relabel n) := by
    fin_cases n <;> rfl
  unfold LeanDirac.freeFermionC19SixthPhaseMoment
  apply Fintype.sum_equiv relabel
  intro n
  rw [← weight n]
  simp only [LeanDirac.c19PhaseAngle, Fin.sum_univ_three, axialMomentum,
    LeanDirac.freeFermionAxisMomentum, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero, coord]

/-- At equal length, the sixth bond moment does distinguish an axis and
a face diagonal. The shared fourth moment therefore does not imply exact
rotational symmetry. -/
theorem c19_sixth_moment_axis_face (q : ℝ) :
    let axis := axialMomentum (Real.sqrt 2 * q)
    let face : LeanDirac.LatticeMomentum := ![q, q, 0]
    momentumNormSq axis = momentumNormSq face ∧
      (∑ n, LeanDirac.c19Weight n * LeanDirac.c19PhaseAngle axis n ^ 6) = 96 * q ^ 6 ∧
      (∑ n, LeanDirac.c19Weight n * LeanDirac.c19PhaseAngle face n ^ 6) = 144 * q ^ 6 := by
  dsimp only
  have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 2) ^ 6 = 8 := by
    rw [show (Real.sqrt 2) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 by ring, h]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · norm_num [axialMomentum, momentumNormSq, Matrix.cons_val_two, mul_pow, h]
    ring
  · change LeanDirac.freeFermionC19SixthPhaseMoment (axialMomentum (Real.sqrt 2 * q)) = _
    rw [axis_sixth_moment_relabel, LeanDirac.free_fermion_c19_sixth_axis_moment, mul_pow, h6]
    ring
  · have face : (![q, q, 0] : LeanDirac.LatticeMomentum) =
        LeanDirac.freeFermionFaceDiagonalMomentum q := by
      funext axis
      fin_cases axis <;> rfl
    change LeanDirac.freeFermionC19SixthPhaseMoment ![q, q, 0] = _
    rw [face, LeanDirac.free_fermion_c19_sixth_face_diagonal_moment]

/-- The two propagating branches have a common leading coefficient of 12
with a uniform fourth-order error, after subtracting their own rest gaps. -/
theorem propagating_spatial_error (k : LeanDirac.LatticeMomentum) (radius : ℝ)
    (hr : 0 ≤ radius) (hk : ∀ axis, |k axis| ≤ radius) (hsmall : 2 * radius ≤ 1) :
    |(vacuumSquaredFrequencies k).2.1 - chi0 ^ 2 - 12 * momentumNormSq k| ≤ 40 * radius ^ 4 ∧
    |(vacuumSquaredFrequencies k).2.2 - 12 * momentumNormSq k| ≤ 40 * radius ^ 4 := by
  have b := LeanDirac.c19_spatial_remainder_bound k radius hr hk hsmall
  change |LeanDirac.c19TransportSymbol k - 12 * momentumNormSq k| ≤ 40 * radius ^ 4 at b
  exact ⟨by simpa [vacuumSquaredFrequencies] using b, b⟩

/-- The native phase frequency differs from the semidiscrete squared
frequency by a separate time discretization error. -/
theorem centered_frequency_error (dt θ frequencySq : ℝ) (hdt : dt ≠ 0)
    (hθ : |θ| ≤ 1) (hphase : 2 * (1 - Real.cos θ) = dt ^ 2 * frequencySq) :
    |(θ / dt) ^ 2 - frequencySq| ≤ (5 / 48 : ℝ) * θ ^ 4 / dt ^ 2 := by
  have b := LeanDirac.cosine_phase_error_bound θ (|θ|/2) (by positivity)
    (by ring_nf; exact le_rfl) (by linarith)
  have ha : |θ|^4 = θ ^ 4 := by
    calc
      _ = (|θ|^2) ^ 2 := by ring
      _ = _ := by rw [sq_abs]; ring
  have hb : |θ ^ 2 - dt ^ 2 * frequencySq| ≤ (5 / 48 : ℝ) * θ ^ 4 := by
    rw [← hphase, abs_sub_comm]
    calc
      _ ≤ (5 / 3 : ℝ) * (|θ|/2) ^ 4 := b
      _ = (5 / 48 : ℝ) * θ ^ 4 := by rw [div_pow, ha]; ring
  rw [div_pow, show θ ^ 2 / dt ^ 2 - frequencySq =
    (θ ^ 2 - dt ^ 2 * frequencySq) / dt ^ 2 by field_simp, abs_div,
    abs_of_nonneg (sq_nonneg dt)]
  exact div_le_div_of_nonneg_right hb (sq_nonneg dt)

/-- The force coefficient recovered from the centered time dispersion law. -/
def squaredFrequencyOfPhase (dt θ : ℝ) : ℝ := 2 * (1 - Real.cos θ) / dt ^ 2
/-- The square of the measured angular phase rate per unit time. -/
def squaredPhaseRate (dt θ : ℝ) : ℝ := θ ^ 2 / dt ^ 2

/-- The relationship between the derivatives of the measured phase rate
and the force coefficient. It differs from a common rescaling at the
massive rest phase unless the phase itself goes to zero. -/
theorem centered_phase_rate_derivatives (dt θ : ℝ) :
    HasDerivAt (squaredFrequencyOfPhase dt) (2 * Real.sin θ / dt ^ 2) θ ∧
    HasDerivAt (squaredPhaseRate dt) (2 * θ / dt ^ 2) θ := by
  unfold squaredFrequencyOfPhase squaredPhaseRate
  constructor
  · convert (((hasDerivAt_const θ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos θ)).const_mul 2).div_const
        (dt ^ 2) using 1
    simp
  · convert (hasDerivAt_pow 2 θ).div_const (dt ^ 2) using 1
    norm_num

theorem approved_step_massive_rest_phase :
    squaredFrequencyOfPhase (1 / 19) (Real.pi / 3) = chi0 ^ 2 := by
  norm_num [squaredFrequencyOfPhase, Real.cos_pi_div_three, chi0]

/-- The usual invariant for an aligned mode with nonzero timelike spatial
momentum cannot be the energy of any zero-momentum vacuum mode. -/
theorem aligned_rest_shell_obstruction (k : LeanDirac.LatticeMomentum)
    (hpos : 0 < momentumNormSq k) (hsmall : 12 * momentumNormSq k < chi0 ^ 2) :
    ¬ ∃ restEnergySq : ℝ,
      restEnergySq = (vacuumSquaredFrequencies k).1 - 12 * momentumNormSq k ∧
      (restEnergySq = (vacuumSquaredFrequencies (fun _ => 0)).1 ∨
       restEnergySq = (vacuumSquaredFrequencies (fun _ => 0)).2.1 ∨
       restEnergySq = (vacuumSquaredFrequencies (fun _ => 0)).2.2) := by
  rintro ⟨energy, he, ha | ht | hw⟩ <;>
    simp only [vacuumSquaredFrequencies, LeanDirac.c19_transport_symbol_zero, add_zero] at * <;>
    linarith

/-- With a fixed native massive gap and cone, an ordinary simultaneous change
of distance and time units keeping both observed values fixed also keeps the
physical length assigned to one cell fixed. -/
theorem fixed_gap_speed_fix_cell (a a' b b' : ℝ)
    (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hgap : chi0 / b = chi0 / b')
    (hspeed : LeanDirac.c19ContinuumSpeed * a / b =
      LeanDirac.c19ContinuumSpeed * a' / b') : a = a' := by
  have hm : chi0 ≠ 0 := by norm_num [chi0]
  have hc : LeanDirac.c19ContinuumSpeed ≠ 0 := by unfold LeanDirac.c19ContinuumSpeed; positivity
  have ht : b = b' := by
    rw [div_eq_div_iff hb hb'] at hgap
    exact (mul_left_cancel₀ hm hgap).symm
  rw [ht] at hspeed
  exact mul_left_cancel₀ hc ((div_left_inj₀ hb').mp hspeed)

end
end LeanLorentz
