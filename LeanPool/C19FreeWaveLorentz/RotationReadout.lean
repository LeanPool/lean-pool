/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance. The source commit is pinned in the project card.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.FreeWaveDispersion
public import LeanPool.C19FreeWaveLorentz.PacketPhase
public import LeanPool.C19FieldSectors.Stage1.OrbitTools

/-! # Clock and fringe readouts of C19 optical rotation -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open BigOperators LeanEinstein.V37Substrate

/-- Reversing a carrier leaves its exact C19 force symbol unchanged. -/
theorem native_optical_and_matter_pitch_reversal (branch : PropagatingBranch)
    (k : LeanDirac.LatticeMomentum) :
    branchNativeSq branch (fun j => -k j) = branchNativeSq branch k := by
  have hneg (n : LeanDirac.C19Neighbor) :
      LeanDirac.c19PhaseAngle (fun j => -k j) n = -LeanDirac.c19PhaseAngle k n := by
    unfold LeanDirac.c19PhaseAngle
    simp [neg_mul, Finset.sum_neg_distrib]
  simp only [branchNativeSq, LeanDirac.c19TransportSymbol, LeanDirac.c19Character,
    LeanDirac.normSq_one_sub_exp_I, hneg, Real.cos_neg]

/-- The exact centered law gives both opposed carriers the same low-branch phase rate. -/
theorem opposite_native_centered_phase (branch : PropagatingBranch)
    (k : LeanDirac.LatticeMomentum) (dt θ θ' : ℝ)
    (ha : θ ∈ Set.Icc 0 1) (hb : θ' ∈ Set.Icc 0 1)
    (h₁ : 2 * (1 - Real.cos θ) = dt ^ 2 * branchNativeSq branch k)
    (h₂ : 2 * (1 - Real.cos θ') = dt ^ 2 * branchNativeSq branch (fun j => -k j)) :
    θ = θ' := by
  have hband (u : ℝ) (hu : u ∈ Set.Icc 0 1) : u ∈ Set.Icc 0 Real.pi :=
    ⟨hu.1, hu.2.trans (by linarith [Real.pi_gt_three])⟩
  apply Real.strictAntiOn_cos.injOn (hband θ ha) (hband θ' hb)
  rw [native_optical_and_matter_pitch_reversal] at h₂
  linarith only [h₁, h₂]

/-- Two opposed carriers with a shared frequency give a standing intensity pattern.
For nonzero `q` its fringe spacing is `2 * π / |q|`. The shared native phase
for opposite momenta follows from `opposite_native_centered_phase`. -/
theorem counterpropagating_fringe_intensity (q ω t x : ℝ) :
    ‖wavePhase (q / 2 * x - ω * t) + wavePhase (-(q / 2 * x) - ω * t)‖ ^ 2 =
      2 * (1 + Real.cos (q * x)) := by
  set a := q / 2 * x
  rw [sub_eq_add_neg, sub_eq_add_neg (-a), wave_phase_add, wave_phase_add, ← add_mul,
    norm_mul, wave_phase_norm, mul_one]
  have hsum : wavePhase a + wavePhase (-a) =
      (1 - wavePhase (q * x + Real.pi)) * wavePhase (-a) := by
    have hphase : (q * x + Real.pi) + -a = a + Real.pi := by dsimp [a]; ring
    rw [sub_mul, one_mul, ← wave_phase_add, hphase]
    simp only [wave_phase_eq_cos_add_sin_mul_I, Real.cos_add_pi, Real.sin_add_pi,
      Complex.ofReal_neg]
    ring
  rw [hsum, norm_mul, wave_phase_norm, mul_one, ← Complex.normSq_eq_norm_sq]
  unfold wavePhase
  rw [LeanDirac.normSq_one_sub_exp_I, Real.cos_add_pi]
  ring

/-- A signed fringe displacement and the received carrier advance restore the
stationary-reference optical rate, even when the receiver clock ticks at its own rate. -/
theorem clock_fringe_motion_correction
    (q ω clock movingClock duration displacement : ℝ)
    (hclock : clock ≠ 0) (hmoving : movingClock ≠ 0) (htime : duration ≠ 0) :
    let optical := (ω * duration - q * displacement) / (2 * Real.pi)
    let fringes := q * displacement / (2 * Real.pi)
    let receiver := movingClock * duration / (2 * Real.pi)
    let reference := clock * duration / (2 * Real.pi)
    ((optical + fringes) / receiver) * (receiver / reference) = ω / clock := by
  dsimp only
  field_simp [hclock, hmoving, htime, Real.pi_ne_zero]
  ring

/-- The mirrored optical launches yield the same corrected rate from independent
receiver histories. The receiver trajectories need not agree across the two runs. -/
theorem opposite_carriers_fringe_corrected
    (q ω clock duration forwardDisplacement reverseDisplacement : ℝ) :
    let reference := clock * duration / (2 * Real.pi)
    let forward := (ω * duration - q * forwardDisplacement) / (2 * Real.pi)
    let reverse := (ω * duration + q * reverseDisplacement) / (2 * Real.pi)
    (forward + q * forwardDisplacement / (2 * Real.pi)) / reference =
      (reverse - q * reverseDisplacement / (2 * Real.pi)) / reference := by
  dsimp only
  congr 1
  ring

/-- A local identity for the aligned cross-product stencil. The pickup applies the
scalar C19 difference to the product of two field components, then multiplies by
the local conjugate optical component. The two other products remain explicit. -/
theorem aligned_material_receiver_residual (g : C19Lattice S) (state : State S) (i : S) :
    let p := state.psi
    let c := state.chi
    let gy := Stage1Native.scalarC19Laplacian g (fun j => cartesianCross (c j) (p j) 1) i
    let gx := Stage1Native.scalarC19Laplacian g (fun j => cartesianCross (c j) (p j) 0) i
    let basis := Stage1Native.scalarC19Laplacian g (fun j => c j 2 * p j 0) i
    let mix := Stage1Native.scalarC19Laplacian g (fun j => c j 0 * p j 2) i
    let aligned := -(2 / (chi0 : ℂ) ^ 2) * (gx * star (c i 1) - gy * star (c i 0))
    aligned = (2 / (chi0 : ℂ) ^ 2) * basis * star (c i 0) -
        (2 / (chi0 : ℂ) ^ 2) * (mix * star (c i 0) + gx * star (c i 1)) := by
  dsimp only
  have hy : Stage1Native.scalarC19Laplacian g (fun j =>
      cartesianCross (state.chi j) (state.psi j) 1) i =
      Stage1Native.scalarC19Laplacian g (fun j => state.chi j 2 * state.psi j 0) i -
        Stage1Native.scalarC19Laplacian g (fun j => state.chi j 0 * state.psi j 2) i := by
    unfold Stage1Native.scalarC19Laplacian
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [cartesianCross, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  rw [hy]
  ring

/-- A lower difference bound for two centered phases. On the low branch the
time discretization can only enlarge this positive squared-rate difference. -/
theorem low_phase_square_gap_lower (axis face : ℝ)
    (ha : axis ∈ Set.Icc 0 1) (hf : face ∈ Set.Icc 0 1) (hle : axis ≤ face) :
    2 * (Real.cos axis - Real.cos face) ≤ face ^ 2 - axis ^ 2 := by
  let a := (face + axis) / 2
  let b := (face - axis) / 2
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [ha.1, hf.1]
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b ≤ Real.pi := by dsimp [b]; linarith [ha.1, hf.2, Real.pi_gt_three]
  have sine_le (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x :=
    (le_abs_self _).trans (by simpa only [abs_of_nonneg hx] using (Real.abs_sin_le_abs (x := x)))
  have h := mul_le_mul (sine_le a ha0) (sine_le b hb0)
    (Real.sin_nonneg_of_nonneg_of_le_pi hb0 hb1) ha0
  have hcos : 2 * (Real.cos axis - Real.cos face) = 4 * Real.sin a * Real.sin b := by
    conv_lhs =>
      rw [show axis = a - b by dsimp [a, b]; ring,
        show face = a + b by dsimp [a, b]; ring]
    rw [Real.cos_sub, Real.cos_add]
    ring
  rw [hcos]
  dsimp [a, b] at h
  nlinarith only [h]

/-- The signed optical difference in squared cycles per common rest-clock cycle.
The counterpropagating intensity ruler sets a common wavelength in the two preparations. -/
theorem clock_normalized_axis_face_rotation (v r dt axis face clock : ℝ)
    (hr : 0 ≤ r) (hsmall : 2 * r ≤ 1)
    (ha : ∀ j, |axialMomentum (Real.sqrt 2 * v) j| ≤ r)
    (hf : ∀ j, |(![v, v, 0] : LeanDirac.LatticeMomentum) j| ≤ r)
    (hv : v ≠ 0) (hdt : 0 < dt) (hclock : 0 ≤ clock)
    (hrest : 2 * (1 - Real.cos clock) =
      dt ^ 2 * branchNativeSq .matter (axialMomentum 0))
    (haxis : axis ∈ Set.Icc 0 1) (hface : face ∈ Set.Icc 0 1)
    (hla : 2 * (1 - Real.cos axis) =
      dt ^ 2 * branchNativeSq .light (axialMomentum (Real.sqrt 2 * v)))
    (hlf : 2 * (1 - Real.cos face) =
      dt ^ 2 * branchNativeSq .light ![v, v, 0]) :
    let s := 2 * v ^ 2
    let restRate := clock / dt
    let gap := (face / clock) ^ 2 - (axis / clock) ^ 2
    0 < (s ^ 3 / 60 - s ^ 4 / 560) / restRate ^ 2 ∧
      (s ^ 3 / 60 - s ^ 4 / 560) / restRate ^ 2 ≤ gap ∧
      gap ≤ (36 / 25 : ℝ) * (s ^ 3 / 60 + s ^ 4 / 560) / restRate ^ 2 := by
  have hc : 0 < clock := by
    refine lt_of_le_of_ne hclock ?_
    intro zero
    rw [← zero] at hrest
    have hz : axialMomentum 0 = fun _ => 0 := by
      funext j
      fin_cases j <;> rfl
    rw [hz] at hrest
    norm_num [branchNativeSq, branchMassSq, chi0, LeanDirac.c19_transport_symbol_zero] at hrest
    nlinarith only [hrest, sq_pos_of_pos hdt]
  let k := axialMomentum (Real.sqrt 2 * v)
  let f : LeanDirac.LatticeMomentum := ![v, v, 0]
  let s := 2 * v ^ 2
  have hk : momentumNormSq k = s := by
    have h := (c19_sixth_moment_axis_face v).1
    change momentumNormSq k = momentumNormSq f at h
    rw [h]
    norm_num [f, s, momentumNormSq, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hs : 0 < s := by dsimp [s]; positivity
  have hsMax : s ≤ 1 / 4 := by
    have h := ha 2
    change |Real.sqrt 2 * v| ≤ r at h
    have h' := pow_le_pow_left₀ (abs_nonneg _) (show |Real.sqrt 2 * v| ≤ (1 / 2 : ℝ) by
      linarith) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at h'
    norm_num at h'
    exact h'
  have hgap : 0 < s ^ 3 / 60 - s ^ 4 / 560 := by
    rw [show s ^ 3 / 60 - s ^ 4 / 560 = s ^ 3 * (1 / 60 - s / 560) by ring]
    exact mul_pos (by positivity) (by linarith)
  have hband := c19_axis_face_direction_gap v r hr hsmall ha hf
  change momentumNormSq k ^ 3 / 60 - momentumNormSq k ^ 4 / 560 ≤
    LeanDirac.c19TransportSymbol f - LeanDirac.c19TransportSymbol k at hband
  rw [hk] at hband
  have hcos : 2 * (Real.cos axis - Real.cos face) =
      dt ^ 2 * (LeanDirac.c19TransportSymbol f - LeanDirac.c19TransportSymbol k) := by
    dsimp [branchNativeSq, branchMassSq] at hla hlf
    linear_combination hlf - hla
  have horder : axis ≤ face := by
    by_contra! hh
    have hphase (u : ℝ) (hu : u ∈ Set.Icc 0 1) : u ∈ Set.Icc 0 Real.pi :=
      ⟨hu.1, hu.2.trans (by linarith [Real.pi_gt_three])⟩
    have hstrict := Real.strictAntiOn_cos (hphase face hface) (hphase axis haxis) hh
    have hpos := mul_pos (sq_pos_of_pos hdt) (hgap.trans_le hband)
    linarith only [hcos, hstrict, hpos]
  have hlow := low_phase_square_gap_lower axis face haxis hface horder
  have hsquared := centered_equal_wavelength_sharp .light f k r dt face axis hr hf ha hsmall
    (c19_sixth_moment_axis_face v).1.symm hdt hface haxis hlf hla
  have hfNorm : momentumNormSq f = s := (c19_sixth_moment_axis_face v).1.symm.trans hk
  rw [hfNorm] at hsquared
  have hbound₁ : s ^ 3 / 60 - s ^ 4 / 560 ≤ (face / dt) ^ 2 - (axis / dt) ^ 2 := by
    rw [div_pow, div_pow, ← sub_div, le_div_iff₀ (sq_pos_of_pos hdt)]
    nlinarith only [mul_le_mul_of_nonneg_left hband (sq_nonneg dt), hcos, hlow]
  have hbound₂ := (le_abs_self ((face / dt) ^ 2 - (axis / dt) ^ 2)).trans hsquared
  have hconvert : ((face / dt) ^ 2 - (axis / dt) ^ 2) / (clock / dt) ^ 2 =
      (face / clock) ^ 2 - (axis / clock) ^ 2 := by
    field_simp [hdt.ne', hc.ne']
  change 0 < _ / (clock / dt) ^ 2 ∧ _ / (clock / dt) ^ 2 ≤ _ ∧ _ ≤ _
  exact ⟨div_pos hgap (by positivity),
    (div_le_div_of_nonneg_right hbound₁ (sq_nonneg _)).trans_eq hconvert,
    hconvert.symm.trans_le (div_le_div_of_nonneg_right hbound₂ (sq_nonneg _))⟩

end

end LeanLorentz
