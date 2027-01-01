/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Measured

/-! # Spin axes and periodic rest charges -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg

variable {L : ℕ} [NeZero L]

/-- Independent unit phases in the input modes, common to both components of a mode. -/
def rephase (q : PeriodicCubicMomentum L → UniformCell2) (z : PeriodicCubicMomentum L → ℂ)
    (k : PeriodicCubicMomentum L) : UniformCell2 := fun j => z k * q k j

private theorem weight_phase (u : Direction) (r m E x y t : ℝ) (q : UniformCell2)
    (z : ℂ) (hz : Complex.normSq z = 1) :
    nativeWeight u r m E x y t (fun j => z * q j) = nativeWeight u r m E x y t q := by
  have hp : positivePauliSpatial x y t (fun j => z * q j) =
      fun j => z * positivePauliSpatial x y t q j := by
    funext j
    fin_cases j <;> simp [positivePauliSpatial] <;> ring
  unfold nativeWeight
  rw [hp, filter_scale, filter_scale]
  simp [uniformCell2Density, Complex.normSq_mul, hz]

/-- The integrated two-channel response does not see these phases, even if a
packet moves or disperses within the free positive - frequency representation. -/
theorem share_rephase (q : PeriodicCubicMomentum L → UniformCell2)
    (z : PeriodicCubicMomentum L → ℂ) (hz : ∀ k, Complex.normSq (z k) = 1)
    (u : Direction) (r : ℝ) : share (rephase q z) u r = share q u r := by
  have hc : actionCharge (rephase q z) = actionCharge q := by
    rw [action_charge_eq, action_charge_eq]
    unfold charge
    rw [periodic_positive_native_packet_charge, periodic_positive_native_packet_charge]
    simp [uniformCell2Density, rephase, Complex.normSq_mul, hz]
  have hw : raw (rephase q z) u r = raw q u r := by
    unfold raw rephase
    apply Finset.sum_congr rfl
    intro k _
    exact weight_phase u r chi0 (energy k)
      (c19ContinuumSpeed * periodicQuantizedMomentum L k 0)
      (c19ContinuumSpeed * periodicQuantizedMomentum L k 1)
      (c19ContinuumSpeed * periodicQuantizedMomentum L k 2) (q k) (z k) (hz k)
  rw [share, share, hc, measured_weight, measured_weight, hw]

/-- Any sharp axis fixes the full polarization vector. -/
theorem sharp_direction (q : PeriodicCubicMomentum L → UniformCell2)
    (hq : ∃ k, q k ≠ 0) (a : Direction) (ha : a.dot a = 1)
    (h : (reading q a) ^ 2 = 1 / 4) (u : Direction) (hu : u.dot u = 1) :
    reading q u = reading q a * a.dot u := by
  have hp : 0 < power Finset.univ (modes q) := by rw [native_power]; exact charge_pos q hq
  have hd : ∀ v : Direction, v.dot v = 1 → reading q v = v.dot (polarization q) := by
    intro v hv
    rw [reading_eq q hq v hv, mean_dot, polarization_eq q hq]
  have hb : (polarization q).dot (polarization q) ≤ 1 / 4 := by
    rw [polarization_eq q hq]
    exact polarization_bound _ _ hp
  have e := hd a ha
  have he : ((polarization q).x - reading q a * a.x) ^ 2 +
      ((polarization q).y - reading q a * a.y) ^ 2 +
      ((polarization q).z - reading q a * a.z) ^ 2 ≤ 0 := by
    unfold Direction.dot at ha hb e
    linear_combination hb + (reading q a) ^ 2 * ha + 2 * reading q a * e - h
  have zero (x y z : ℝ) (h0 : x ^ 2 + y ^ 2 + z ^ 2 ≤ 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg z]
    have hz : z ^ 2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩
  obtain ⟨hx, hy, hz⟩ := zero _ _ _ he
  rw [hd u hu]
  unfold Direction.dot
  rw [sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_eq_zero.mp hz]
  ring

/-- The spin-half angular law for the integrated fractions, with no click postulate. -/
theorem angular_share (q : PeriodicCubicMomentum L → UniformCell2)
    (hq : ∃ k, q k ≠ 0) (a : Direction) (ha : a.dot a = 1)
    (h : (reading q a) ^ 2 = 1 / 4) (u : Direction) (hu : u.dot u = 1)
    (r : ℝ) (hr : r ^ 2 = 1) :
    share q u r = 1 / 2 + r * (reading q a * a.dot u) := by
  have hp : 0 < power Finset.univ (modes q) := by rw [native_power]; exact charge_pos q hq
  rw [share_eq, spin_fraction _ _ hp u hu r hr, ← reading_eq q hq u hu,
    sharp_direction q hq a ha h u hu]

end C19Pauli
end

noncomputable section
namespace C19Born.Angles
open C19Pauli LeanDirac C19Heisenberg
open Complex (I)

/-- A positive spin eigenstate in the actual two-channel block. -/
def Aligned (a : Direction) (v : UniformCell2) : Prop :=
  ∀ j, block a v j = v j / 2

/-- Sum of the transverse intensities. -/
abbrev size := uniformCell2Density

theorem size_pos {v : UniformCell2} (hv : v ≠ 0) : 0 < uniformCell2Density v := by
  rw [uniformCell2Density, Fin.sum_univ_two]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have h : 0 < Complex.normSq (v j) := Complex.normSq_pos.mpr hj
  fin_cases j
  · exact add_pos_of_pos_of_nonneg h (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) h

/-- The first generator has diagonal entries -1/2,+1/2. -/
def axis (v : UniformCell2) : Direction :=
  ⟨(Complex.normSq (v 1) - Complex.normSq (v 0)) / uniformCell2Density v,
    2 * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) / uniformCell2Density v,
    2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) / uniformCell2Density v⟩

theorem axis_unit_of_input {v : UniformCell2} (hv : v ≠ 0) :
    (axis v).dot (axis v) = 1 := by
  have hn := (size_pos hv).ne'
  unfold Direction.dot axis
  field_simp
  simp only [uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply]
  ring

theorem axis_aligned {v : UniformCell2} (hv : v ≠ 0) : Aligned (axis v) v := by
  have hn := (size_pos hv).ne'
  intro j
  fin_cases j <;> apply Complex.ext <;>
    simp [block, axis, Complex.mul_re, Complex.mul_im] <;> field_simp <;>
    simp only [uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply] <;> ring

/-- The two charts cover the entire sphere, including the exceptional pole.
The analyzer is absent from the construction. -/
theorem realize (a : Direction) (ha : a.dot a = 1) :
    ∃ v : UniformCell2, v ≠ 0 ∧ Aligned a v := by
  unfold Direction.dot at ha
  by_cases hx : 1 + a.x = 0
  · have ex : a.x = -1 := by linarith
    have ey : a.y = 0 := by rw [ex] at ha; nlinarith [sq_nonneg a.z]
    have ez : a.z = 0 := by rw [ex] at ha; nlinarith [sq_nonneg a.y]
    refine ⟨C19Pauli.basis 0, ?_, ?_⟩
    · intro e
      simpa [C19Pauli.basis] using congrFun e 0
    · intro j
      fin_cases j <;> norm_num [C19Pauli.basis, block, ex, ey, ez]
  · let v : UniformCell2 := fun j => if j = 0 then a.z - I * a.y else 1 + (a.x : ℂ)
    refine ⟨v, ?_, ?_⟩
    · intro e
      have ht := congrArg Complex.re (congrFun e 1)
      exact hx (by simpa [v] using ht)
    · intro j
      fin_cases j <;> apply Complex.ext <;>
      norm_num [block, v, Complex.mul_re, Complex.mul_im] <;>
        first | ring1 | nlinarith

end C19Born.Angles
end

noncomputable section
namespace C19Born.Angles
open C19Pauli LeanDirac C19Heisenberg
open Complex (I)

variable (L : ℕ) [NeZero L]

/-- Periodic zero momentum input. -/
def rest (v : UniformCell2) (k : PeriodicCubicMomentum L) : UniformCell2 :=
  if k = 0 then v else 0

omit [NeZero L] in
theorem rest_live {v : UniformCell2} (hv : v ≠ 0) : ∃ k, rest L v k ≠ 0 :=
  ⟨0, by simpa [rest] using hv⟩

/-- The same scale multiplies all directions and both signs. -/
def scaleSq : ℝ := positiveFrequencyScale chi0 (energy (0 : PeriodicCubicMomentum L)) ^ 2

theorem rest_raw (v : UniformCell2) (u : Direction) (r : ℝ) :
    C19Pauli.raw (rest L v) u r = scaleSq L * uniformCell2Density (filter2 u r v) := by
  unfold C19Pauli.raw
  rw [Finset.sum_eq_single 0]
  · have hz : periodicQuantizedMomentum L 0 = 0 := by
      funext j
      simp [periodicQuantizedMomentum]
    simp [hz, rest, nativeWeight, scaleSq, positivePauliSpatial, uniformCell2Density,
      filter2, block, Fin.sum_univ_succ]
  · intro k _ hk
    simp [rest, hk, nativeWeight, positivePauliSpatial, uniformCell2Density,
      filter2, block, Fin.sum_univ_succ]
  · simp

theorem splits {v : UniformCell2} {a : Direction} (e : Aligned a v) :
    filter2 a 1 v = v ∧ filter2 a (-1) v = 0 := by
  constructor <;> funext j <;> simp [filter2, e j] <;> ring

theorem rest_normalization {v : UniformCell2} (hv : v ≠ 0) {a : Direction}
    (ha : a.dot a = 1) (e : Aligned a v) :
    0 < actionCharge (rest L v) ∧
    actionCharge (rest L v) = scaleSq L * uniformCell2Density v ∧
    reading (rest L v) a = 1 / 2 := by
  have hp : 0 < actionCharge (rest L v) := by
    rw [action_charge_eq]
    exact charge_pos _ (rest_live L hv)
  have h := exhaust_action _ (rest_live L hv) a ha
  have hzero : uniformCell2Density 0 = 0 := by simp [uniformCell2Density]
  rw [measured_weight, measured_weight, rest_raw, rest_raw, (splits e).1,
    (splits e).2, hzero, mul_zero, add_zero] at h
  refine ⟨hp, h.symm, ?_⟩
  rw [reading, share, share, measured_weight, measured_weight, rest_raw, rest_raw,
    (splits e).1, (splits e).2, hzero, mul_zero, zero_div, h, div_self hp.ne', sub_zero]

/-- Local transverse power, both cubical copies and the action-normalized
four - component packet give identical weights for this rest state. -/
theorem agreement {v : UniformCell2} (hv : v ≠ 0) (u : Direction) (r : ℝ) (b : Bool) :
    let s := share (rest L v) u r
    cornerShare (rest L v) b u r = s ∧
    uniformCell2Density (filter2 u r v) / uniformCell2Density v = s := by
  have H := rest_normalization L hv (axis_unit_of_input hv) (axis_aligned hv)
  have h : scaleSq L ≠ 0 := by
    intro hz
    have hp := H.1
    rw [H.2.1, hz, zero_mul] at hp
    exact lt_irrefl _ hp
  refine ⟨corner_share_eq _ b u r, ?_⟩
  rw [share, measured_weight, rest_raw, H.2.1, mul_div_mul_left _ _ h]

theorem aligned_share {v : UniformCell2} (hv : v ≠ 0) {a : Direction}
    (ha : a.dot a = 1) (e : Aligned a v) (u : Direction) (hu : u.dot u = 1)
    (r : ℝ) (hr : r ^ 2 = 1) :
    share (rest L v) u r = (1 + r * a.dot u) / 2 := by
  have sharp := (rest_normalization L hv ha e).2.2
  rw [angular_share _ (rest_live L hv) a ha (by rw [sharp]; norm_num) u hu r hr, sharp]
  ring

end C19Born.Angles
end

noncomputable section
namespace C19Born.Angles
open C19Pauli
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate

theorem unique_axis {a : Direction} (ha : a.dot a = 1) {v : UniformCell2}
    (hv : v ≠ 0) (e : Aligned a v) : a = axis v := by
  have hb := axis_unit_of_input hv
  have h := (aligned_share 1 hv ha e a ha 1 (by norm_num)).symm.trans
    (aligned_share 1 hv hb (axis_aligned hv) a ha 1 (by norm_num))
  have same (b : Direction) (hu : b.dot b = 1)
      (hd : (1 + 1 * a.dot a) / 2 = (1 + 1 * b.dot a) / 2) : a = b := by
    unfold Direction.dot at ha hu hd
    have he : (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2 + (a.z - b.z) ^ 2 = 0 := by linarith
    have hx : a.x - b.x = 0 := by nlinarith [sq_nonneg (a.y - b.y), sq_nonneg (a.z - b.z)]
    have hy : a.y - b.y = 0 := by nlinarith [sq_nonneg (a.x - b.x), sq_nonneg (a.z - b.z)]
    have hz : a.z - b.z = 0 := by nlinarith [sq_nonneg (a.x - b.x), sq_nonneg (a.y - b.y)]
    cases a
    cases b
    exact Direction.mk.injEq .. |>.mpr ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_eq_zero.mp hz⟩
  exact same _ hb h

/-- This specification asks for reconstruction and opposite eigenvalues only. -/
def Split (u : Direction) (v p m : UniformCell2) : Prop :=
  (∀ j, p j + m j = v j) ∧ Aligned u p ∧ ∀ j, block u m j = -(m j / 2)

theorem forced {u : Direction} {v p m : UniformCell2} (h : Split u v p m) :
    p = filter2 u 1 v ∧ m = filter2 u (-1) v := by
  have sum (j) : block u v j = p j / 2 - m j / 2 := by
    rw [← h.2.1 j, sub_eq_add_neg, ← h.2.2 j]
    fin_cases j <;> simp [block, ← h.1] <;> ring
  constructor <;> funext j <;> rw [filter2, sum, ← h.1] <;> push_cast <;> ring

private theorem square (u : Direction) (hu : u.dot u = 1) (v : UniformCell2) (j : Fin 2) :
    block u (block u v) j = v j / 4 := by
  rw [block_product]
  fin_cases j <;> simp [block, Direction.cross, hu, mul_comm] <;> ring

theorem unique_split (u : Direction) (hu : u.dot u = 1) (v p m : UniformCell2) :
    Split u v p m ↔ p = filter2 u 1 v ∧ m = filter2 u (-1) v := by
  refine ⟨forced, ?_⟩
  rintro ⟨rfl, rfl⟩
  have lin (r : ℝ) (j : Fin 2) :
      block u (filter2 u r v) j = block u v j / 2 + r * (v j / 4) := by
    rw [← square u hu v j]
    fin_cases j <;> simp [block, filter2] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simp only [filter2]
    push_cast
    ring
  · intro j
    rw [lin, filter2]
    push_cast
    ring
  · intro j
    rw [lin, filter2]
    push_cast
    ring

end C19Born.Angles
end

noncomputable section
namespace C19Born.Angles
open C19Pauli LeanDirac C19Heisenberg
open Complex (I)

/-- Relative angle of two unit axes. -/
def angle (a u : Direction) : ℝ := Real.arccos (a.dot u)

theorem angle_cos {a u : Direction} (ha : a.dot a = 1) (hu : u.dot u = 1) :
    Real.cos (angle a u) = a.dot u := by
  unfold angle
  apply Real.cos_arccos <;> unfold Direction.dot at *
  · nlinarith [sq_nonneg (a.x + u.x), sq_nonneg (a.y + u.y), sq_nonneg (a.z + u.z)]
  · nlinarith [sq_nonneg (a.x - u.x), sq_nonneg (a.y - u.y), sq_nonneg (a.z - u.z)]

variable (L : ℕ) [NeZero L]

/-- Start with the two amplitudes alone. There is no sharp-reading hypothesis. -/
theorem half_angle (v : UniformCell2) (hv : v ≠ 0) (u : Direction) (hu : u.dot u = 1) :
    let θ := angle (axis v) u
    share (rest L v) u 1 = Real.cos (θ / 2) ^ 2 ∧
    share (rest L v) u (-1) = Real.sin (θ / 2) ^ 2 := by
  intro θ
  have ha := axis_unit_of_input hv
  have hc : (axis v).dot u = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, show 2 * (θ / 2) = θ by ring]
    exact (angle_cos ha hu).symm
  have w := aligned_share L hv ha (axis_aligned hv) u hu
  rw [w 1 (by norm_num), w (-1) (by norm_num), hc]
  constructor <;> linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- For every preparation axis one nonzero field works simultaneously for
every analyzer, phase choice, corner copy and output sign. -/
theorem all_axes (a : Direction) (ha : a.dot a = 1) :
    ∃ v : UniformCell2, v ≠ 0 ∧ Aligned a v ∧
      0 < actionCharge (rest L v) ∧
      ∀ (u : Direction), u.dot u = 1 → ∀ (r : ℝ), r ^ 2 = 1 →
      ∀ (b : Bool) (z : PeriodicCubicMomentum L → ℂ), (∀ k, Complex.normSq (z k) = 1) →
        let s := share (rest L v) u r
        cornerShare (rephase (rest L v) z) b u r = s ∧
        uniformCell2Density (filter2 u r v) / uniformCell2Density v = s ∧
        s = (1 + r * a.dot u) / 2 := by
  obtain ⟨v, hv, e⟩ := realize a ha
  refine ⟨v, hv, e, (rest_normalization L hv ha e).1, ?_⟩
  intro u hu r hr b z hz s
  refine ⟨?_, (agreement L hv u r b).2, aligned_share L hv ha e u hu r hr⟩
  rw [corner_share_eq, share_rephase _ _ hz]

/-- The original input is basis 0, aligned with negative cubical X. -/
def analyzer (θ φ : ℝ) : Direction :=
  ⟨-Real.cos θ, Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ⟩

theorem analyzer_unit (θ φ : ℝ) : (analyzer θ φ).dot (analyzer θ φ) = 1 := by
  simp only [analyzer, Direction.dot]
  linear_combination Real.sin_sq_add_cos_sq θ + Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ

theorem original (b : Bool) (θ φ : ℝ) (r : ℝ) (hr : r ^ 2 = 1) :
    cornerShare (prepared L 0) b (analyzer θ φ) r = (1 + r * Real.cos θ) / 2 := by
  let a : Direction := ⟨-1, 0, 0⟩
  have hv : C19Pauli.basis 0 ≠ 0 := by
    intro e
    simpa [C19Pauli.basis] using congrFun e 0
  have he : Aligned a (C19Pauli.basis 0) := by
    intro j
    fin_cases j <;> norm_num [block, a, C19Pauli.basis]
  rw [corner_share_eq]
  change share (rest L (C19Pauli.basis 0)) _ _ = _
  rw [aligned_share L hv (a := a) (by norm_num [a, Direction.dot]) he _ (analyzer_unit θ φ) r hr]
  simp [a, Direction.dot, analyzer]

/-- Same state, same lattice, arbitrary azimuth and either corner embedding. -/
theorem benchmarks (b : Bool) (φ : ℝ) :
    let pair := fun θ => (cornerShare (prepared L 0) b (analyzer θ φ) 1,
      cornerShare (prepared L 0) b (analyzer θ φ) (-1))
    pair 0 = (1, 0) ∧ pair (Real.pi / 3) = (3 / 4, 1 / 4) ∧
    pair (Real.pi / 2) = (1 / 2, 1 / 2) ∧ pair Real.pi = (0, 1) := by
  intro pair
  have hp (θ : ℝ) : pair θ = ((1 + Real.cos θ) / 2, (1 - Real.cos θ) / 2) := by
    unfold pair
    rw [original L b θ φ 1 (by norm_num), original L b θ φ (-1) (by norm_num)]
    simp [sub_eq_add_neg]
  rw [hp, hp, hp, hp]
  norm_num [Real.cos_pi_div_three, Real.cos_pi_div_two, Real.cos_pi]

end C19Born.Angles
end

noncomputable section
namespace C19Born.Angles
open C19Pauli LeanDirac C19Heisenberg
open Complex (I)

variable (L : ℕ) [NeZero L]

/-- Charge on a periodic spin component. -/
def componentCharge (v : UniformCell2) (u : Direction) (r : ℝ) : ℝ :=
  actionCharge (rest L (filter2 u r v))

theorem charge_at_rest (v : UniformCell2) :
    actionCharge (rest L v) =
      energy (0 : PeriodicCubicMomentum L) * uniformCell2Density v := by
  rw [action_charge_eq, charge, periodic_positive_native_packet_charge, Finset.sum_eq_single 0]
  · simp [rest]
  · intro k _ hk
    simp [rest, hk, uniformCell2Density]
  · simp

theorem component_ratio {v : UniformCell2} (hv : v ≠ 0) (u : Direction) (r : ℝ) :
    componentCharge L v u r / actionCharge (rest L v) = share (rest L v) u r := by
  have hp : 0 < energy (0 : PeriodicCubicMomentum L) := shell_pos _
  rw [componentCharge, charge_at_rest, charge_at_rest, mul_div_mul_left _ _ hp.ne']
  exact (agreement L hv u r false).2

/-- No angular hypothesis on v or u beyond a nonzero input and unit analyzer.
The common factor is the charge of the actual input, even at the poles. -/
theorem weights_from_action (v : UniformCell2) (hv : v ≠ 0) (u : Direction) (hu : u.dot u = 1) :
    let θ := angle (axis v) u
    let Q := actionCharge (rest L v)
    let plus := componentCharge L v u 1
    let minus := componentCharge L v u (-1)
    0 < Q ∧ plus + minus = Q ∧
    plus / Q = Real.cos (θ / 2) ^ 2 ∧ minus / Q = Real.sin (θ / 2) ^ 2 ∧
    ∀ b : Bool, cornerShare (rest L v) b u 1 = plus / Q ∧
                cornerShare (rest L v) b u (-1) = minus / Q := by
  intro θ Q plus minus
  have hp : 0 < Q := (rest_normalization L hv (axis_unit_of_input hv) (axis_aligned hv)).1
  have ep : plus / Q = share (rest L v) u 1 := component_ratio L hv u 1
  have em : minus / Q = share (rest L v) u (-1) := component_ratio L hv u (-1)
  have e := half_angle L v hv u hu
  have a : plus / Q = Real.cos (θ / 2) ^ 2 := ep.trans e.1
  have b : minus / Q = Real.sin (θ / 2) ^ 2 := em.trans e.2
  refine ⟨hp, ?_, a, b, ?_⟩
  · have total : (plus + minus) / Q = 1 := by
      rw [add_div, a, b, add_comm]
      exact Real.sin_sq_add_cos_sq _
    exact (div_eq_one_iff_eq hp.ne').mp total
  · intro c
    rw [corner_share_eq, corner_share_eq, ep, em]
    exact ⟨rfl, rfl⟩

end C19Born.Angles
end
