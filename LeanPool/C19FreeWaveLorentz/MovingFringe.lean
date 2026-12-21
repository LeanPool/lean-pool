/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanLorentzInvariance. -/
module

public import LeanPool.C19FreeWaveLorentz.MovingClock
public import LeanPool.C19FreeWaveLorentz.NativePacketEvolution
public import LeanPool.C19FreeWaveLorentz.VacuumSectorChecks

/-! # Recovering a moving interference fringe from a free C19 matter history

The two tones are the rest mode and a signed quarter-turn axial mode.
The evolution is the vacuum tangent. Lattice samples are diagnostics,
and do not represent a localized nonlinear emitter or a transport law.
-/

@[expose] public section

namespace LeanLorentz.MovingFringe
noncomputable section
open LeanDirac Real

/-- One-step phase angle of the rest mode. -/
def rest : ℝ := arccos (1 / 2)

/-- One-step phase angle of the axial quarter-turn mode. -/
def fast : ℝ := arccos (337 / 722)

/-- Excess phase per step relative to the rest mode. -/
def slip : ℝ := fast - rest

theorem slip_range : 0 < slip ∧ slip < π / 2 := by
  unfold slip fast rest
  constructor
  · exact sub_pos.mpr (arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num))
  · exact lt_of_le_of_lt (sub_le_self _ (arccos_nonneg _)) (arccos_lt_pi_div_two.mpr (by norm_num))

/-- Sum of the rest and axial native mode histories. -/
def history (k : ℝ) (n : ℤ) (i : InfiniteCubicSite) : ℂ :=
  nativeModeHistory (axialMomentum 0) rest 1 n i +
    nativeModeHistory (axialMomentum k) fast 1 n i

/-- The clock and moving pattern share one freely evolved field.
The time step is 1/19, and the squared frequencies are 361 and 385. -/
theorem step (k : ℝ) (hk : cos k = 0) (n : ℤ) (i : InfiniteCubicSite) :
    history k (n + 1) i =
    2 * history k n i - history k (n - 1) i -
      (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) * nativeBranchOperator .matter (history k n) i := by
  have h := native_packet_history_step (I := Fin 2) .matter
    ![axialMomentum 0, axialMomentum k] (1/19) ![rest, fast] (fun _ => 1) n i (by
      intro j
      fin_cases j <;>
        norm_num [branchNativeSq, branchMassSq, LeanEinstein.V37Substrate.chi0,
          axial_transport_symbol, rest, fast, hk, Real.cos_arccos])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

/-- Value of the two-tone field at an axial site. -/
def sample (k : ℝ) (n j : ℤ) := history k n ![0, 0, j]

theorem components (k : ℝ) (n j : ℤ) :
    sample k n j = wavePhase (-(n : ℝ) * rest) *
      (1 + wavePhase (k * j - n * slip)) := by
  rw [mul_add, mul_one, ← wave_phase_add]
  simp only [sample, history, nativeModeHistory, nativePlane, latticePhase, axialMomentum,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Int.cast_zero, mul_zero,
      Matrix.cons_val_one, add_zero, Matrix.cons_val, zero_mul, neg_mul, zero_add, one_mul,
      slip, add_right_inj]
  apply congrArg wavePhase
  ring

/-- Squared magnitude of the sampled field. -/
def power (k : ℝ) (n j : ℤ) := ‖sample k n j‖ ^ 2

theorem contrast (k : ℝ) (n j : ℤ) :
    power k n j = 2 + 2 * cos (k * j - n * slip) := by
  unfold power
  rw [components, norm_mul, wave_phase_norm, one_mul, Complex.sq_norm,
      wave_phase_eq_cos_add_sin_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith [Real.sin_sq_add_cos_sq (k*j - n*slip)]

/-- Opposite samples reject the moving tone, including its phase. -/
def clock (k : ℝ) (n : ℤ) := (sample k n 1 + sample k n (-1)) / 2

theorem clock_exact (k : ℝ) (hk : cos k = 0) (n : ℤ) :
    clock k n = wavePhase (-(n : ℝ) * rest) := by
  unfold clock
  rw [components, components]
  simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg_one, sub_eq_add_neg,
    wave_phase_add]
  have cancel : wavePhase (-k) = -wavePhase k := by
    simp [wave_phase_eq_cos_add_sin_mul_I, hk]
  rw [cancel]
  ring

/-- These differences depend only on four intensities on the same layer. -/
def x (k : ℝ) (n : ℤ) := (power k n 0 - power k n 2) / 4

/-- Antisymmetric contrast between the two adjacent sites. -/
def y (k : ℝ) (n : ℤ) := (power k n 1 - power k n (-1)) / 4

theorem quadratures (k : ℝ) (hk : cos k = 0) (n : ℤ) :
    x k n = cos (n * slip) ∧ y k n = sin k * sin (n * slip) := by
  constructor
  · unfold x
    rw [contrast, contrast]
    push_cast
    rw [mul_comm k 2, cos_sub, cos_sub, cos_two_mul, sin_two_mul, hk]
    simp
    ring
  · unfold y
    rw [contrast, contrast]
    push_cast
    rw [mul_one, mul_neg_one, cos_sub, cos_sub, cos_neg, sin_neg]
    ring

/-- A signed comparison of consecutive intensity records, with no trajectory input. -/
def turn (k : ℝ) (n : ℤ) := x k n * y k (n + 1) - y k n * x k (n + 1)

theorem turn_exact (k : ℝ) (hk : cos k = 0) (n : ℤ) :
    turn k n = sin k * sin slip := by
  unfold turn
  rw [(quadratures k hk n).1, (quadratures k hk n).2,
      (quadratures k hk (n+1)).1, (quadratures k hk (n+1)).2]
  conv_rhs => rhs; rw [show slip = ((n+1 : ℤ) : ℝ)*slip - n*slip by push_cast; ring, sin_sub]
  ring

theorem direction (n : ℤ) :
    0 < turn (π / 2) n ∧ turn (-(π / 2)) n < 0 ∧
    clock (π / 2) n = clock (-(π / 2)) n := by
  have hn : cos (-(π/2)) = 0 := by rw [cos_neg, cos_pi_div_two]
  have hs := sin_pos_of_pos_of_lt_pi slip_range.1 (by linarith [slip_range.2, pi_pos])
  rw [clock_exact _ cos_pi_div_two, clock_exact _ hn, turn_exact _ hn,
    turn_exact _ cos_pi_div_two, sin_neg, sin_pi_div_two]
  simp [hs]

/-- Opposite motion has identical intensity at the reference site at all times. -/
theorem blind (n : ℤ) : power (π / 2) n 0 = power (-(π / 2)) n 0 := by
  simp [contrast]

theorem clock_step (k : ℝ) (hk : cos k = 0) (n : ℤ) :
    clock k (n + 1) = clock k n * wavePhase (-rest) := by
  rw [clock_exact _ hk, clock_exact _ hk, ← wave_phase_add]
  congr 1
  push_cast
  ring

/-- The intensity actually leaves the initial maximum. The first layer
strictly past a quarter cycle still lies in the same half cycle. -/
theorem displacement :
    ∃ n : ℤ, 0 < n ∧ power (π / 2) 0 2 < power (π / 2) 0 0 ∧
      power (π / 2) n 0 < power (π / 2) n 2 ∧
      power (π / 2) n (-1) < power (π / 2) n 1 := by
  let n : ℤ := ⌊(π/2)/slip⌋ + 1
  obtain ⟨hp,hu⟩ := slip_range
  have lower : π/2 < n*slip := by
    rw [← div_lt_iff₀ hp]
    simp [n]
  have upper : (n : ℝ)*slip < π := by
    have h := (le_div_iff₀ hp).mp (Int.floor_le ((π/2)/slip))
    unfold n
    push_cast
    linarith
  have hn : (0 : ℝ) < n := pos_of_mul_pos_left (by linarith [pi_pos] : 0 < n*slip) hp.le
  have hc := Real.cos_neg_of_pi_div_two_lt_of_lt lower
    (show (n : ℝ)*slip < π+π/2 by linarith [pi_pos])
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) upper
  have h₀ := (quadratures _ cos_pi_div_two 0).1
  have hx := (quadratures _ cos_pi_div_two n).1
  have hy := (quadratures _ cos_pi_div_two n).2
  simp only [x, y, Int.cast_zero, zero_mul, cos_zero, sin_pi_div_two, one_mul] at h₀ hx hy
  exact ⟨n, by exact_mod_cast hn, by linarith, by linarith, by linarith⟩

/-- A product of two bounded readings tolerates errors at both endpoints. -/
theorem product_error {a b u v ε : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hu : |u - a| ≤ ε) (hv : |v - b| ≤ ε) : |u * v - a * b| ≤ 2 * ε + ε ^ 2 := by
  have he := (abs_nonneg _).trans hu
  have h : |u| ≤ ε+1 := calc
    _ = |u-a+a| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hu ha)
  rw [show u*v-a*b = u*(v-b)+(u-a)*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [mul_le_mul h hv (abs_nonneg _) (by linarith),
    mul_le_mul hu hb (abs_nonneg _) he]

/-- The two consecutive quadratures suffice even with bounded record
errors. The right side must be smaller than sin(slip) to certify sign. -/
theorem turn_error {k : ℝ} (hk : cos k = 0) (n : ℤ) {a b c d ε : ℝ}
    (ha : |a - x k n| ≤ ε) (hb : |b - y k n| ≤ ε)
    (hc : |c - x k (n + 1)| ≤ ε) (hd : |d - y k (n + 1)| ≤ ε) :
    |(a * d - b * c) - sin k * sin slip| ≤ 4 * ε + 2 * ε ^ 2 := by
  have hx (m : ℤ) : |x k m| ≤ 1 := by
    rw [(quadratures k hk m).1]
    exact abs_cos_le_one _
  have hy (m : ℤ) : |y k m| ≤ 1 := by
    rw [(quadratures k hk m).2, abs_mul]
    exact (mul_le_mul (abs_sin_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [← turn_exact k hk n, turn, show a*d-b*c-(x k n*y k (n+1)-y k n*x k (n+1)) =
    (a*d-x k n*y k (n+1))-(b*c-y k n*x k (n+1)) by ring]
  exact (abs_sub _ _).trans ((add_le_add (product_error (hx _) (hy _) ha hd)
    (product_error (hy _) (hx _) hb hc)).trans_eq (by ring))

/-- Opposite intensity differences cancel a common additive offset. -/
def observedTurn (p : ℤ → ℤ → ℝ) (n : ℤ) : ℝ :=
  ((p n 0 - p n 2) / 4) * ((p (n+1) 1 - p (n+1) (-1)) / 4) -
  ((p n 1 - p n (-1)) / 4) * ((p (n+1) 0 - p (n+1) 2) / 4)

/-- A two-layer measurement can certify direction even if the power
baseline changes between layers. No path, phase or velocity is supplied
to the sign test. Only the four indicated sites are used. -/
theorem signed_record (k : ℝ) (hk : k = π / 2 ∨ k = -(π / 2)) (n : ℤ)
    (p : ℤ → ℤ → ℝ) (offset : ℤ → ℝ) (ε : ℝ)
    (noise : ∀ m ∈ [n, n + 1], ∀ j ∈ [(-1 : ℤ), 0, 1, 2],
      |p m j - offset m - power k m j| ≤ 2 * ε)
    (margin : 4 * ε + 2 * ε ^ 2 < sin slip) :
    (0 < observedTurn p n ↔ k = π / 2) ∧ (observedTurn p n < 0 ↔ k = -(π / 2)) := by
  have hc : cos k = 0 := by rcases hk with rfl | rfl <;> simp
  have diff (m : ℤ) (hm : m ∈ [n,n+1]) (i j : ℤ)
      (hi : i ∈ [(-1 : ℤ),0,1,2]) (hj : j ∈ [(-1 : ℤ),0,1,2]) :
      |(p m i-p m j)/4 - (power k m i-power k m j)/4| ≤ ε := by
    have a := abs_le.mp (noise m hm i hi)
    have b := abs_le.mp (noise m hm j hj)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h : |observedTurn p n - sin k * sin slip| ≤ 4*ε+2*ε^2 :=
    turn_error hc n (diff n (by simp) 0 2 (by decide) (by decide))
      (diff n (by simp) 1 (-1) (by decide) (by decide))
      (diff (n+1) (by simp) 0 2 (by decide) (by decide))
      (diff (n+1) (by simp) 1 (-1) (by decide) (by decide))
  have bounds := abs_lt.mp (lt_of_le_of_lt h margin)
  rcases hk with rfl | rfl <;> simp only [sin_neg, sin_pi_div_two] at bounds
  · have pos : 0 < observedTurn p n := by linarith
    simp [pos, not_lt_of_ge pos.le, ne_of_gt (show π/2 > -(π/2) by linarith [pi_pos])]
  · have neg : observedTurn p n < 0 := by linarith
    simp [neg, not_lt_of_ge neg.le, ne_of_lt (show -(π/2) < π/2 by linarith [pi_pos])]

end
end LeanLorentz.MovingFringe
