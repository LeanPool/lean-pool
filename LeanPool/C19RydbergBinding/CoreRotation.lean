/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.QuietFeedback

/-! # Carrier and regulator rotation at the source core -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein
open LeanEinstein.V37WeakSourceBalance
open scoped ComplexConjugate
noncomputable section

open Rydberg.Native in
private theorem scale_stencil (a : ℂ) (f : Profile) (i : CubicSite) :
    stencil (fun j => a * f j) i = a * stencil f i := by
  simp only [scalarC19Laplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem phase_inverse (z : ℂ) (hz : Complex.normSq z = 1) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, hz, Complex.ofReal_one]

open Rydberg.Native in
/-- A single uniform matter phase is a native symmetry of the
two probe rows. The regulator row keeps both area contributions. -/
theorem transverse_phase_covariance (z : ℂ) (hz : Complex.normSq z = 1)
    (p c u v : Profile) (i : CubicSite) :
    matter (fun j => z * p j) c (fun j => z * u j) v i = z * matter p c u v i ∧
      restoring (fun j => z * p j) c (fun j => z * u j) v i = restoring p c u v i := by
  have ha : area (fun j => z * p j) c (fun j => z * u j) v =
      fun j => z * area p c u v j := by
    funext j
    unfold area
    ring
  have hz' : conj z * z = 1 := by rw [mul_comm, phase_inverse z hz]
  constructor
  · simp only [matter, ha, scale_stencil, Complex.normSq_mul, hz, one_mul]
    ring
  · simp only [restoring, ha, scale_stencil, hz, one_mul, map_mul]
    linear_combination -(2 / 361) * conj (p i) * stencil (area p c u v) i * hz'

/-- Remove a prescribed carrier phase from a complex lattice field. -/
def rotateOut (z : ℂ) (n : ℕ) (u : Rydberg.Native.Profile) : Rydberg.Native.Profile :=
  fun i => conj (z ^ n) * u i

/-- One centered phase step for the matter frequency at the source cube. -/
def coreCarrier (s : ℝ) : ℂ :=
  V2.harmonicPhaseStep (1 / 19) (matterRate s 0)

/-- Across the quiet-source frequency range the centered phase
multiplier is Lipschitz in the native on-site rate. -/
theorem centered_carrier_sub_normSq (a b : ℝ)
    (ha : a ∈ Set.Icc 324 363) (hb : b ∈ Set.Icc 324 363) :
    Complex.normSq (V2.harmonicPhaseStep (1 / 19) a - V2.harmonicPhaseStep (1 / 19) b) ≤ (a - b)
      ^ 2 := by
  let phase (q : ℝ) := V2.harmonicPhaseStep (1 / 19) q
  let x := (phase a).re
  let y := (phase b).re
  let u := (phase a).im
  let v := (phase b).im
  have xeq : x = 1 - a / 722 := by dsimp [x, phase, V2.harmonicPhaseStep]; ring
  have yeq : y = 1 - b / 722 := by dsimp [y, phase, V2.harmonicPhaseStep]; ring
  have component (q : ℝ) (hq : q ∈ Set.Icc 324 363) :
      (phase q).re ∈ Set.Icc 0 1 ∧ 1 / 2 ≤ (phase q).im ∧
        (phase q).re ^ 2 + (phase q).im ^ 2 = 1 := by
    have real : (phase q).re = 1 - q / 722 := by dsimp [phase, V2.harmonicPhaseStep]; ring
    have re0 : 0 ≤ (phase q).re := by rw [real]; linarith [hq.2]
    have re1 : (phase q).re ≤ 3 / 4 := by rw [real]; linarith [hq.1]
    have hs : 0 ≤ V2.centeredPhaseRateSq (1 / 19) q := by
      apply mul_nonneg (by linarith [hq.1])
      norm_num
      linarith [hq.2]
    have hn : (phase q).re ^ 2 + (phase q).im ^ 2 = 1 := by
      simpa only [phase, Complex.normSq_apply, pow_two] using
        (V2.harmonic_phase_step_laws (1 / 19) q hs).1
    have im0 : 0 ≤ (phase q).im := by dsimp [phase, V2.harmonicPhaseStep]; positivity
    have him : 1 / 2 ≤ (phase q).im := by
      by_contra! fail
      nlinarith only [hn, mul_nonneg re0 (sub_nonneg.mpr re1),
        mul_nonneg im0 (sub_nonneg.mpr fail.le), re1, fail]
    exact ⟨⟨re0, re1.trans (by norm_num)⟩, him, hn⟩
  obtain ⟨hx, hu, norma⟩ := component a ha
  obtain ⟨hy, hv, normb⟩ := component b hb
  change x ∈ Set.Icc 0 1 at hx
  change y ∈ Set.Icc 0 1 at hy
  change 1 / 2 ≤ u at hu
  change 1 / 2 ≤ v at hv
  change x ^ 2 + u ^ 2 = 1 at norma
  change y ^ 2 + v ^ 2 = 1 at normb
  have difference : (u - v) * (u + v) = (y - x) * (x + y) := by nlinarith only [norma, normb]
  have absDifference : |u - v| * (u + v) = |y - x| * (x + y) := by
    have h := congrArg abs difference
    simpa only [abs_mul, abs_of_nonneg (by linarith : 0 ≤ u + v),
      abs_of_nonneg (add_nonneg hx.1 hy.1)] using h
  have bound : |u - v| ≤ 2 * |y - x| := by
    have lb := mul_le_mul_of_nonneg_left (show 1 ≤ u + v by linarith) (abs_nonneg (u - v))
    have ub := mul_le_mul_of_nonneg_left (show x + y ≤ 2 by linarith [hx.2,
      hy.2]) (abs_nonneg (y - x))
    linarith only [lb, ub, absDifference]
  have squared := pow_le_pow_left₀ (abs_nonneg (u - v)) bound 2
  rw [sq_abs, mul_pow, sq_abs, xeq, yeq] at squared
  change Complex.normSq (phase a - phase b) ≤ _
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  change (x - y) * (x - y) + (u - v) * (u - v) ≤ _
  rw [xeq, yeq]
  nlinarith only [squared, sq_nonneg (a - b)]

theorem core_phase_shift (s : ℝ) :
    2 * (1 - (coreCarrier s).re) = (1 / 19 : ℝ) ^ 2 * matterRate s 0 := by
  change 2 * (1 - (1 - (1 / 19 : ℝ) ^ 2 * matterRate s 0 / 2)) = _
  ring

theorem core_resident_in_rotating_frame (s : ℝ) (n : ℕ)
    (carrierStable : 0 ≤ V2.centeredPhaseRateSq (1 / 19) (matterRate s 0)) :
    rotateOut (coreCarrier s) n (resident s n) 0 = (Real.sqrt (pointPopulation s 0) : ℂ) := by
  have hz : Complex.normSq (coreCarrier s) = 1 :=
    (V2.harmonic_phase_step_laws _ _ carrierStable).1
  have hpow : Complex.normSq ((coreCarrier s) ^ n) = 1 := by rw [map_pow, hz, one_pow]
  have h : conj ((coreCarrier s) ^ n) * (coreCarrier s) ^ n = 1 :=
    (mul_comm _ _).trans (phase_inverse _ hpow)
  change conj ((coreCarrier s) ^ n) * (history s n).psi 0 2 = _
  rw [show (history s n).psi 0 2 =
    (coreCarrier s) ^ n * (Real.sqrt (pointPopulation s 0) : ℂ) by
      simp [history, rotatingLayers, c3ScaleComplex, haloDirection, basis, V2.clockAmplitude,
        coreCarrier, matterRate]]
  rw [← mul_assoc, h, one_mul]

/-- The core coefficient is constant in this frame. Away from it,
the only one-step change of the resident field is its relative
native carrier phase. -/
theorem rotated_resident_drift_bound (s : ℝ) (n : ℕ) (i : CubicSite)
    (carrierStable : 0 ≤ V2.centeredPhaseRateSq (1 / 19) (matterRate s 0))
    (coreRate : matterRate s 0 ∈ Set.Icc 324 363)
    (siteRate : matterRate s i ∈ Set.Icc 324 363)
    (reading : density ((history s n).psi i) = pointPopulation s i) :
    Complex.normSq (rotateOut (coreCarrier s) (n + 1) (resident s (n + 1)) i -
        rotateOut (coreCarrier s) n (resident s n) i) ≤
      (matterRate s i - matterRate s 0) ^ 2 * pointPopulation s i := by
  let z := coreCarrier s
  let a := V2.harmonicPhaseStep (1 / 19) (matterRate s i)
  have unit : Complex.normSq z = 1 := (V2.harmonic_phase_step_laws _ _ carrierStable).1
  have hz : conj z * z = 1 := (mul_comm _ _).trans (phase_inverse _ unit)
  have advance :
      rotateOut z (n + 1) (resident s (n + 1)) i =
        conj z * a * rotateOut z n (resident s n) i := by
    simp only [rotateOut, resident, history, rotatingLayers, c3ScaleComplex, haloDirection, basis,
      ite_true, mul_one, V2.clockAmplitude, pow_succ, map_mul]
    change (conj (z ^ n) * conj z) * (a ^ n * a * (Real.sqrt (pointPopulation s i) : ℂ)) =
      conj z * a * (conj (z ^ n) * (a ^ n * (Real.sqrt (pointPopulation s i) : ℂ)))
    ring
  have hr : Complex.normSq (rotateOut z n (resident s n) i) = pointPopulation s i := by
    unfold rotateOut
    rw [Complex.normSq_mul, Complex.normSq_conj, map_pow, unit, one_pow, one_mul,
      resident_normSq s n i reading]
  change Complex.normSq (rotateOut z (n + 1) (resident s (n + 1)) i -
    rotateOut z n (resident s n) i) ≤ _
  rw [advance, show conj z * a * rotateOut z n (resident s n) i - rotateOut z n (resident s n) i =
      (conj z * a - 1) * rotateOut z n (resident s n) i by ring,
    show conj z * a - 1 = conj z * (a - z) by rw [mul_sub, hz],
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, unit, one_mul, hr]
  exact mul_le_mul_of_nonneg_right
    (centered_carrier_sub_normSq _ _ siteRate coreRate)
    ((Complex.normSq_nonneg _).trans_eq hr)

/-- Lattice-square budget for the change of the resident wave between layers. -/
def weightedResidentDrift (s : ℝ) (n : ℕ) (i : CubicSite) : ℝ :=
  (1 + latticeRadius i) * Complex.normSq
    (rotateOut (coreCarrier s) (n + 1) (resident s (n + 1)) i -
      rotateOut (coreCarrier s) n (resident s n) i)

/-- With the exact core carrier removed, the one-step resident
drift is square-summable with one spatial moment. Its squared
size is bounded by a constant times the seventh power of the
source strength, uniformly in the elapsed native updates. -/
theorem weighted_resident_drift_on_quiet_source :
    ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ) ε, ∀ n : ℕ,
      Summable (weightedResidentDrift s n) ∧ (∑' i, weightedResidentDrift s n i) ≤ K * s ^ 7 := by
  obtain ⟨η, hη, admissible⟩ := quiet_admissible
  obtain ⟨θ, hθ, historyData⟩ := quiet_point_history
  obtain ⟨M, hM, green⟩ := c19_slice_kernel_inverse_distance_bound
  let E := min 1 (min η θ)
  let Q := 38 * M + ((3 * 38 ^ 5 / 19 ^ 8) * M ^ 5 + 2 / 3)
  let A := (2 * Q) ^ 2 * (3 * 38 ^ 5 / 19 ^ 8)
  let tail (i : CubicSite) := (1 + latticeRadius i) * c19SliceKernel i ^ 5
  have tailNonneg (i) : 0 ≤ tail i := by
    unfold tail
    exact mul_nonneg (by linarith [lattice_radius_nonnegative i]) (pow_nonneg (green_nonnegative
      i) _)
  have Apos : 0 ≤ A := by dsimp [A]; positivity
  have hsum : Summable tail := weighted_green_fifth_summable
  refine ⟨E, lt_min zero_lt_one (lt_min hη hθ), A * (∑' i, tail i),
    mul_nonneg Apos (tsum_nonneg tailNonneg), fun s hs n => ?_⟩
  have h1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have ha : s ∈ Set.Icc (0 : ℝ) η :=
    ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hh : s ∈ Set.Icc (0 : ℝ) θ :=
    ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have greenBound (i : CubicSite) : c19SliceKernel i ≤ M := by
    have denominator : 1 ≤ 1 + latticeRadius i := by linarith [lattice_radius_nonnegative i]
    exact (le_abs_self _).trans ((green i).trans (div_le_self hM denominator))
  have hr (i) := (admissible s ha i).1
  have hp (i) := (admissible s ha i).2.1.1
  have rates (i) : matterRate s i ∈ Set.Icc 324 363 := by
    obtain ⟨lo, hi⟩ := hr i
    have low := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) lo 2
    have high := pow_le_pow_left₀ (by linarith : 0 ≤ dentRadius s i) hi 2
    constructor <;> unfold matterRate <;>
      nlinarith only [low, high, hp i, (admissible s ha i).2.1.2]
  have detuning (i) : |matterRate s i - matterRate s 0| ≤ 2 * Q * s := by
    rw [show matterRate s i - matterRate s 0 =
      (matterRate s i - 361) - (matterRate s 0 - 361) by ring]
    have h := (abs_sub _ _).trans (add_le_add
      (uniform_matter_rate s h1 hr hp M hM greenBound i)
      (uniform_matter_rate s h1 hr hp M hM greenBound 0))
    change _ ≤ s * Q + s * Q at h
    linarith
  have drift (i) : weightedResidentDrift s n i ≤ (A * s ^ 7) * tail i := by
    have dispatch := rotated_resident_drift_bound s n i (admissible s ha 0).2.2
      (rates 0) (rates i) ((historyData s hh).2 n i).1
    have radius : 0 ≤ 1 + latticeRadius i := by linarith [lattice_radius_nonnegative i]
    unfold weightedResidentDrift
    by_cases core : i = 0
    · have z : (matterRate s i - matterRate s 0) ^ 2 * pointPopulation s i = 0 := by
        simp [core]
      rw [z] at dispatch
      exact (mul_nonpos_of_nonneg_of_nonpos radius dispatch).trans
        (mul_nonneg (mul_nonneg Apos (pow_nonneg hs.1 _)) (tailNonneg i))
    · have det := pow_le_pow_left₀ (abs_nonneg _) (detuning i) 2
      rw [sq_abs] at det
      have occ := exterior_population_bound s i core hs.1 (by linarith [(hr i).1])
      calc
        _ ≤ (1 + latticeRadius i) * ((2 * Q * s) ^ 2 * (3 * (38 * s * c19SliceKernel i) ^ 5 / 19
          ^ 8)) :=
          mul_le_mul_of_nonneg_left (dispatch.trans
            (mul_le_mul det occ (hp i) (sq_nonneg _))) radius
        _ = _ := by unfold A tail; ring
  have upper := hsum.mul_left (A * s ^ 7)
  have actual := upper.of_nonneg_of_le
    (fun i => mul_nonneg (by linarith [lattice_radius_nonnegative i]) (Complex.normSq_nonneg _))
      drift
  refine ⟨actual, (actual.tsum_le_tsum drift upper).trans_eq ?_⟩
  rw [hsum.tsum_mul_left]
  ring

open Rydberg.Native in
/-- This uses the whole live transverse tangent. The first-order
skew term comes from the temporal phase, while the χ step is the
same reciprocal native row. -/
theorem corotating_native_pair (z : ℂ) (hz : Complex.normSq z = 1) (h : ℝ)
    (p c : Profile) (u v : ℕ → Profile) (n : ℕ) (i : CubicSite)
    (matterStep : u (n + 2) i - 2 * u (n + 1) i + u n i =
      -(h : ℂ) ^ 2 * matter p c (u (n + 1)) (v (n + 1)) i)
    (regulatorStep : v (n + 2) i - 2 * v (n + 1) i + v n i =
      -(h : ℂ) ^ 2 * restoring p c (u (n + 1)) (v (n + 1)) i) :
    let U := fun m => rotateOut z m (u m)
    let P := rotateOut z (n + 1) p
    z * U (n + 2) i - 2 * U (n + 1) i + conj z * U n i =
      -(h : ℂ) ^ 2 * matter P c (U (n + 1)) (v (n + 1)) i ∧
    v (n + 2) i - 2 * v (n + 1) i + v n i =
      -(h : ℂ) ^ 2 * restoring P c (U (n + 1)) (v (n + 1)) i := by
  have unit : Complex.normSq (conj (z ^ (n + 1))) = 1 := by
    rw [Complex.normSq_conj, map_pow, hz, one_pow]
  obtain ⟨hm, hc⟩ := transverse_phase_covariance (conj (z ^ (n + 1))) unit p c
    (u (n + 1)) (v (n + 1)) i
  dsimp only
  constructor
  · unfold rotateOut
    rw [hm]
    have a : z * conj (z ^ (n + 2)) = conj (z ^ (n + 1)) := by
      rw [show n + 2 = (n + 1) + 1 by rfl, pow_succ, map_mul]
      calc
        _ = (z * conj z) * conj (z ^ (n + 1)) := by ring
        _ = _ := by rw [phase_inverse z hz, one_mul]
    have b : conj z * conj (z ^ n) = conj (z ^ (n + 1)) := by rw [pow_succ, map_mul, mul_comm]
    rw [← mul_assoc, a, ← mul_assoc (conj z), b]
    linear_combination conj (z ^ (n + 1)) * matterStep
  · unfold rotateOut
    rwa [hc]

end
end Rydberg.Quiet
