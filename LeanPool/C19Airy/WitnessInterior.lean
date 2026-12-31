/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.ApertureChart
public import LeanPool.C19Airy.FiniteBand
public import LeanPool.C19Airy.RootApprox
public import LeanPool.C19Airy.Witness

/-! # Interior phase bounds -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest MeasureTheory Stage1Native.SharedAction UnitAddTorus Set

/-- The Fourier-chart half-width of the aperture plateau in turns. -/
def witnessInner (a : Fin 3) : ℝ := witnessRadius a / (2 * Real.pi)

/-- A Fourier-chart half-width containing the tapered aperture support. -/
def witnessOuter (a : Fin 3) : ℝ :=
  (witnessEdge a + 2 * witnessEdge a ^ 3) / (2 * Real.pi)

/-- The positive detector normalization from the transverse aperture volume. -/
def witnessGain : ℝ := (2 * Real.pi * (witnessScale : ℝ)) / (2 * witnessInner 1 * (2 *
    witnessInner 2))

private theorem phase_pow (φ : ℝ) (n : ℕ) : phase φ ^ n = phase ((n : ℝ) * φ) := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, phase_add]

theorem root_norm (dt : ℝ) (h : StableStep dt) (x : Torus) :
    ‖timeRoot dt (energySq x)‖ = 1 := by
  have hh := (timeRoot_laws dt (energySq x) (rate_nonneg dt h x)).1
  rw [Complex.normSq_eq_norm_sq] at hh
  nlinarith [norm_nonneg (timeRoot dt (energySq x))]

private theorem radius_nonneg (i : Fin 3) : 0 ≤ witnessRadius i := by
  fin_cases i <;> norm_num [witnessRadius, witnessScale]

private theorem inner_angle {u : Fin 3 → ℝ} (hu : u ∈ turnBox witnessInner) (i : Fin 3) :
    |radians u i| ≤ witnessRadius i := by
  have hi : u i ∈ Ioc (-witnessInner i) (witnessInner i) := hu i (mem_univ _)
  have hi' : |u i| ≤ witnessInner i := abs_le.mpr ⟨hi.1.le, hi.2⟩
  rw [radians, abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity)).trans_eq
    (by unfold witnessInner; field_simp)

private theorem inside_plateau {u : Fin 3 → ℝ} (hu : u ∈ turnBox witnessInner) :
    chartAperture witnessRadius witnessEdge (toTorus u) = 1 := by
  change (∏ a : Fin 3, (chartGate (witnessRadius a) (witnessEdge a)
    (axisCharacter a (toTorus u)) : ℂ)) = 1
  apply Finset.prod_eq_one
  intro a _
  rw [axisCharacter_on_lift]
  change ((chartGate (witnessRadius a) (witnessEdge a) (phase (radians u a)) : ℝ) : ℂ) = 1
  rw [chartGate_angle_plateau _ _ _ (witness_aperture_margin a)
    (by fin_cases a <;> norm_num [witnessRadius, witnessScale]) (inner_angle hu a)]
  norm_cast

private theorem cube_difference_of_band {a b r : ℝ}
    (ha : |a| ≤ r) (hb : |b| ≤ r) : |a ^ 3 - b ^ 3| ≤ |a - b| * (3 * r ^ 2) := by
  have ha2 : a ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have hb2 : b ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have hab : a * b ≤ r ^ 2 := by nlinarith only [ha2, hb2, sq_nonneg (a - b)]
  have hq : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith only [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul, abs_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

private theorem cubic_error {z : ℝ} (hz : |z| ≤ witnessRadius 0) :
    |((witnessScale : ℝ) ^ 3 / 3) * (Real.sin z) ^ 3 - ((witnessScale : ℝ) * z) ^ 3 / 3| ≤
        1 / 2 ^ 30 := by
  let b := witnessRadius 0
  have hb : 0 ≤ b := radius_nonneg 0
  have hs : |Real.sin z| ≤ b := Real.abs_sin_le_abs.trans hz
  have hsz : |Real.sin z - z| ≤ b ^ 3 / 6 :=
    (sin_phase_error z).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz 3)
      (by norm_num))
  have hcube := (cube_difference_of_band hs hz).trans
    (mul_le_mul_of_nonneg_right hsz (by positivity : 0 ≤ 3 * b ^ 2))
  rw [show ((witnessScale : ℝ) ^ 3 / 3) * (Real.sin z) ^ 3 - ((witnessScale : ℝ) * z) ^ 3 / 3 =
    ((witnessScale : ℝ) ^ 3 / 3) * ((Real.sin z) ^ 3 - z ^ 3) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (witnessScale : ℝ) ^ 3 / 3)]
  exact (mul_le_mul_of_nonneg_left hcube (by positivity)).trans
    (by norm_num [b, witnessRadius, witnessScale])

private theorem temporal_phase_error {u : Fin 3 → ℝ} (hu : u ∈ turnBox witnessInner)
    (j : Fin 3) :
    |(j.val * witnessStride : ℕ) * parabolicAngle witnessDt u -
        (airyCadence * j.val) * ((witnessScale : ℝ) * radians u 0) ^ 2| ≤ (1 : ℝ) / 2 ^ 30 := by
  have htime' :
      (j.val * witnessStride : ℕ) * (witnessDt * (6 / 19)) =
        (airyCadence * j.val) * (witnessScale : ℝ) ^ 2 := by
    fin_cases j <;> norm_num [witnessDt, witnessStride, witnessScale, airyCadence]
  have hr (a : Fin 3) (ha : a ≠ 0) : (radians u a) ^ 2 ≤ (1 / (witnessScale : ℝ) ^ 2) ^ 2 := by
    apply sq_le_sq.mpr
    simpa [witnessRadius, ha, abs_of_nonneg (by positivity : 0 ≤ 1 / (witnessScale : ℝ) ^ 2)]
      using inner_angle hu a
  have hj : 0 ≤ airyCadence * (j.val : ℝ) := by unfold airyCadence; positivity
  have hT : airyCadence * (j.val : ℝ) ≤ 8192 := by fin_cases j <;> norm_num [airyCadence]
  unfold parabolicAngle
  rw [Fin.sum_univ_three]
  have hre : (↑(j.val * witnessStride) : ℝ) *
      (witnessDt * (6 / 19) * (radians u 0) ^ 2 +
        witnessDt * (6 / 19) * (radians u 1) ^ 2 +
        witnessDt * (6 / 19) * (radians u 2) ^ 2) -
        (airyCadence * j.val) * ((witnessScale : ℝ) * radians u 0) ^ 2 =
      (airyCadence * j.val) * (witnessScale : ℝ) ^ 2 *
        ((radians u 1) ^ 2 + (radians u 2) ^ 2) := by
    calc
      _ = ((j.val * witnessStride : ℕ) * (witnessDt * (6 / 19))) *
          ((radians u 0) ^ 2 + (radians u 1) ^ 2 + (radians u 2) ^ 2) -
          (airyCadence * j.val) * ((witnessScale : ℝ) * radians u 0) ^ 2 := by ring
      _ = _ := by rw [htime']; ring
  rw [hre]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hj (sq_nonneg _))
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
    (add_le_add (hr 1 (by decide)) (hr 2 (by decide)))
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)).trans
      (by norm_num [witnessScale])

/-- The exact native update index of a detector sample. -/
def tick (j : Fin 3) : ℕ := j.val * witnessStride

/-- The common zero-momentum carrier at the detector sample. -/
def rootCarrier (j : Fin 3) : ℂ :=
  timeRoot witnessDt (energySq (toTorus 0)) ^ tick j

theorem carrier_unit (j : Fin 3) : ‖rootCarrier j‖ = 1 := by
  rw [rootCarrier, norm_pow, root_norm witnessDt witness_stable, one_pow]

/-- The exact native Fourier integrand on the chart at the observed site and tick. -/
def nativeIntegrand (j : Fin 3) (i : CubicSite) (u : Fin 3 → ℝ) : ℂ :=
  phase (LeanDirac.latticePhase (radians u) i) *
    (timeRoot witnessDt (energySq (toTorus u)) ^ tick j * witnessPacket (toTorus u))

/-- The carrier times the quadratic Airy reference integrand on the chart. -/
def modelIntegrand (j : Fin 3) (i : CubicSite) (u : Fin 3 → ℝ) : ℂ :=
  rootCarrier j * phase
    ((((witnessScale : ℝ) * radians u 0) ^ 3) / 3 -
      (airyCadence * j.val) * ((witnessScale : ℝ) * radians u 0) ^ 2 +
      (markerCoordinate 0 witnessScale i) * ((witnessScale : ℝ) * radians u 0))

private theorem site_phase {i : CubicSite} (hi : i ∈ witnessScan) (u : Fin 3 → ℝ) :
    LeanDirac.latticePhase (radians u) i =
      markerCoordinate 0 witnessScale i * ((witnessScale : ℝ) * radians u 0) := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
  unfold LeanDirac.latticePhase markerCoordinate
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · simp
    field_simp [witnessScale]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

private theorem root_power_close {u : Fin 3 → ℝ} (hu : u ∈ turnBox witnessInner)
    (j : Fin 3) :
    ‖timeRoot witnessDt (energySq (toTorus u)) ^ tick j -
      rootCarrier j * phase (-((tick j : ℝ) * parabolicAngle witnessDt u))‖ ≤
        (1 : ℝ) / 2 ^ 30 := by
  let r := witnessRadius 0
  have hr : 0 ≤ r := radius_nonneg 0
  have hb (a : Fin 3) : |radians u a| ≤ r :=
    (inner_angle hu a).trans (by fin_cases a <;> norm_num [r, witnessRadius, witnessScale])
  have ht : 0 < witnessDt := witness_stable.1
  have hd : witnessDt ≤ 1 / 25 := by norm_num [witnessDt, witnessScale]
  have hroot := native_parabolic_root _ r ht hd hr u hb
  let Z := timeRoot witnessDt (energySq (toTorus 0))
  let φ := -parabolicAngle witnessDt u
  have hZ : ‖Z * phase φ‖ = 1 := by rw [norm_mul, norm_phase, root_norm _ witness_stable, mul_one]
  have hp := phase_power_error (root_norm witnessDt witness_stable (toTorus u)) hZ (tick j)
  rw [mul_pow, phase_pow] at hp
  change ‖timeRoot witnessDt (energySq (toTorus u)) ^ tick j -
    Z ^ tick j * phase (-((tick j : ℝ) * parabolicAngle witnessDt u))‖ ≤ _
  rw [show -((tick j : ℝ) * parabolicAngle witnessDt u) = (tick j : ℝ) * φ by unfold φ; ring]
  exact hp.trans ((mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg _)).trans
    (by fin_cases j <;> norm_num [tick, witnessStride, velocityBudget, r, witnessDt,
      witnessRadius, witnessScale]))

private theorem phase_reorder (c : ℂ) (a b x : ℝ) :
    c * phase (a - b + x) = phase x * ((c * phase (-b)) * phase a) := by
  simp only [sub_eq_add_neg, phase_add]
  ring

private theorem phase_sandwich_norm (a b : ℝ) (z w : ℂ) :
    ‖phase a * (z * phase b) - phase a * (w * phase b)‖ = ‖z - w‖ := by
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, norm_phase, norm_phase, one_mul, mul_one]

private theorem phase_three_perturbations (b a s t x e : ℝ)
    (hba : |b - a| ≤ e) (hst : |s - t| ≤ e) :
    |(b - s + x) - (a - t + x)| ≤ e + e := by
  rw [show b - s + x - (a - t + x) = (b - a) - (s - t) by ring]
  exact (abs_sub _ _).trans (add_le_add hba hst)

private theorem phase_left_dist (c : ℂ) (hc : ‖c‖ = 1) (b a : ℝ) :
    ‖c * phase b - c * phase a‖ ≤ |b - a| := by
  rw [← mul_sub, norm_mul, hc, one_mul]
  exact phase_lipschitz _ _

private def axialK (u : Fin 3 → ℝ) : ℝ := (witnessScale : ℝ) * radians u 0

private def spatialAngle (i : CubicSite) (u : Fin 3 → ℝ) : ℝ :=
  markerCoordinate 0 witnessScale i * axialK u

private def nativeCubic (u : Fin 3 → ℝ) : ℝ :=
  ((witnessScale : ℝ) ^ 3 / 3) * (Real.sin (radians u 0)) ^ 3

private def β (j : Fin 3) (i : CubicSite) (u : Fin 3 → ℝ) : ℝ :=
  nativeCubic u - (tick j : ℝ) * parabolicAngle witnessDt u + spatialAngle i u

private def α (j : Fin 3) (i : CubicSite) (u : Fin 3 → ℝ) : ℝ :=
  (axialK u) ^ 3 / 3 - (airyCadence * j.val) * (axialK u) ^ 2 + spatialAngle i u

private def U (j : Fin 3) (u : Fin 3 → ℝ) : ℂ :=
  timeRoot witnessDt (energySq (toTorus u)) ^ tick j

private def V (j : Fin 3) (u : Fin 3 → ℝ) : ℂ :=
  rootCarrier j * phase (-((tick j : ℝ) * parabolicAngle witnessDt u))

private theorem model_eq (j : Fin 3) (i : CubicSite) (u : Fin 3 → ℝ) :
    modelIntegrand j i u = rootCarrier j * phase (α j i u) := rfl

private theorem middle_eq (j : Fin 3) (i : CubicSite) (u : Fin 3 → ℝ) :
    rootCarrier j * phase (β j i u) = phase (spatialAngle i u) * (V j u * phase (nativeCubic u)) :=
  phase_reorder (rootCarrier j) (nativeCubic u)
    ((tick j : ℝ) * parabolicAngle witnessDt u) (spatialAngle i u)

private theorem packet_inside_eq {u : Fin 3 → ℝ} (hu : u ∈ turnBox witnessInner) :
    witnessPacket (toTorus u) = phase (nativeCubic u) := by
  have hs : (axisCharacter 0 (toTorus u)).im = Real.sin (radians u 0) := by
    rw [axisCharacter_on_lift]
    unfold phase
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    rfl
  change chartAperture witnessRadius witnessEdge (toTorus u) *
    phase (((witnessScale : ℝ) ^ 3 / 3) * (axisCharacter 0 (toTorus u)).im ^ 3) = _
  rw [inside_plateau hu, one_mul, hs]
  rfl

private theorem native_inside_eq (j : Fin 3) {i : CubicSite} (hi : i ∈ witnessScan)
    {u : Fin 3 → ℝ} (hu : u ∈ turnBox witnessInner) :
    nativeIntegrand j i u = phase (spatialAngle i u) * (U j u * phase (nativeCubic u)) := by
  unfold nativeIntegrand
  rw [site_phase hi, packet_inside_eq hu]
  rfl

private theorem angle_dist (j : Fin 3) (i : CubicSite) {u : Fin 3 → ℝ}
    (hu : u ∈ turnBox witnessInner) : |β j i u - α j i u| ≤ (1 : ℝ) / 2 ^ 30 + 1 / 2 ^ 30 :=
  phase_three_perturbations _ _ _ _ _ _
    (cubic_error (inner_angle hu 0)) (temporal_phase_error hu j)

private theorem native_middle (j : Fin 3) {i : CubicSite} (hi : i ∈ witnessScan)
    {u : Fin 3 → ℝ} (hu : u ∈ turnBox witnessInner) :
    ‖nativeIntegrand j i u - rootCarrier j * phase (β j i u)‖ ≤ (1 : ℝ) / 2 ^ 30 := by
  have hleft := native_inside_eq j hi hu
  have hright := middle_eq j i u
  have hdiff := congrArg₂ (fun z w : ℂ => ‖z - w‖) hleft hright
  have hnorm := phase_sandwich_norm (spatialAngle i u) (nativeCubic u) (U j u) (V j u)
  calc
    _ = ‖U j u - V j u‖ := hdiff.trans hnorm
    _ ≤ _ := root_power_close hu j

private theorem middle_model (j : Fin 3) (i : CubicSite) {u : Fin 3 → ℝ}
    (hu : u ∈ turnBox witnessInner) :
    ‖rootCarrier j * phase (β j i u) - modelIntegrand j i u‖ ≤ (1 : ℝ) / 2 ^ 30 + 1 / 2 ^ 30 := by
  rw [model_eq]
  exact (phase_left_dist _ (carrier_unit j) _ _).trans (angle_dist j i hu)

private theorem add_phase_budgets {u v w : ℂ} (h₁ : ‖u - v‖ ≤ (1 : ℝ) / 2 ^ 30)
    (h₂ : ‖v - w‖ ≤ (1 : ℝ) / 2 ^ 30 + 1 / 2 ^ 30) : ‖u - w‖ ≤ (1 : ℝ) / 2 ^ 28 :=
  (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
    ((add_le_add h₁ h₂).trans (by norm_num))

theorem witness_inside {u : Fin 3 → ℝ} (hu : u ∈ turnBox witnessInner)
    (j : Fin 3) {i : CubicSite} (hi : i ∈ witnessScan) :
    ‖nativeIntegrand j i u - modelIntegrand j i u‖ ≤ (1 : ℝ) / 2 ^ 28 :=
  add_phase_budgets (native_middle j hi hu) (middle_model j i hu)

end
end C19Airy
