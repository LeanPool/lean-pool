/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.ThreeFourStateParity.Model
public import LeanPool.ThreeFourStateParity.ThreeState.GlobalT5Floor
public import LeanPool.ThreeFourStateParity.FourState.C153Theorem6Original

/-! # Exact bindings to the original fully checked Theorems 5 and 6 -/

@[expose] public section
noncomputable section
open scoped BigOperators lp NNReal Topology unitInterval Matrix.Norms.Operator Kronecker
open Set Filter

namespace C153.JointVenue

/-- The independent statement model is the original checked physical model
with no change to rates, range, initial preparation or nonnegativity. -/
def ThreeModel.toOriginal {q : ℕ} (m : ThreeModel q) : C153.FiniteSampleCH.Model q 1 :=
  ⟨m.rates,m.rates_nonneg,m.rates_support,m.preparation,m.preparation_nonneg,m.preparation_sum⟩

/-- Both model descriptions observe the same exponential at every input. -/
theorem three_sample_matches {q : ℕ} (m : ThreeModel q) (n : ℕ) (z : ℂ) :
    m.sample n z = m.toOriginal.endpoint z n := rfl

/-- The two actual characterizations agree on every Fourier point. -/
theorem three_fourier_matches {q : ℕ} (m : ThreeModel q) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    C153.GlobalT5.physicalFourierSample m.toOriginal n z = m.sample n z :=
  (C153.GlobalT5.physicalFourierSample_eq_endpoint m.toOriginal n hz).trans
    (three_sample_matches m n z).symm

/-- The independent statement uses exactly the same two actual circle sup norms. -/
theorem three_defect_matches {q : ℕ} (m : ThreeModel q) :
    C153.GlobalT5.physicalFourierDefect m.toOriginal = threeDefect m := by
  unfold C153.GlobalT5.physicalFourierDefect threeDefect
  have h (n : ℕ) : C153.GlobalT5.fourierCircleSupNorm
      (fun z => C153.GlobalT5.physicalFourierSample m.toOriginal n z -
        C153.GlobalT5.physicalFourierSample m.toOriginal 1 z ^ n) =
      circleSupNorm (fun z => m.sample n z - m.sample 1 z ^ n) := by
    unfold C153.GlobalT5.fourierCircleSupNorm circleSupNorm
    apply congrArg sSup
    apply Set.image_congr
    intro z hz
    have hzn : ‖z‖ = 1 := hz
    simp only [three_fourier_matches m _ hzn]
  rw [h 2,h 3]

/-- The full printed C153 v0.11 Theorem 5 with its actual negative-parity guard. -/
theorem theorem_five : TheoremFive := by
  intro r hr
  obtain ⟨c,hc,h⟩ := C153.GlobalT5.original_theorem5 r hr
  refine ⟨c,hc, ?_⟩
  intro q hq m hm
  have hp : (C153.GlobalT5.physicalFourierSample m.toOriginal 1 (-1)).re ≤ -r := by
    rwa [three_fourier_matches m 1 (by norm_num)]
  exact (h q hq m.toOriginal hp).trans_eq (three_defect_matches m)

open C153.IntegerSmoothing C153.FastSmoothing C153.SlowParity
open C153.FastDefect C153.SharpWitness

/-- The reference matrix is literally the checked physical Eq. (22) matrix. -/
theorem generator22_matches (s : ℝ≥0) (z : ℂ) :
    generator22 s z = C153.FastDefect.fourStateGenerator s z := rfl

/-- The reference preparation is the same product stationary preparation. -/
theorem preparation22_matches (s : ℝ≥0) (j : Phase) :
    preparation22 s j = C153.FastDefect.jointPreparation s j := rfl

/-- The reference time-one curve is the exact physical curve used throughout. -/
theorem curve22_matches (s : ℝ≥0) (z : ℂ) : curve22 s z = C153.SharpWitness.physicalOne s z := rfl

/-- The two minimum moduli are taken over the full same Fourier circle. -/
theorem gap22_matches (s : ℝ≥0) : gap22 s = C153.SharpWitness.pointGap s := rfl

/-- The scalar convolution recurrence is the same recurrence on summable masses. -/
theorem raw_power_matches (f : Mass) (n : ℕ) (x : ℤ) :
    rawConvolutionPower (fun a => f a) n x = C153.FastDefect.convPower f n x := by
  induction n generalizing x with
  | zero =>
    simp [rawConvolutionPower,C153.FastDefect.convPower,atom_apply]
  | succ n ih =>
    simp [rawConvolutionPower,C153.FastDefect.convPower,conv_apply,ih]

/-- The full discrete TV supremum is unchanged by the transparent display. -/
theorem uniformTV_matches (s : ℝ≥0) :
    uniformTV C153.FastDefect.jointLaw s = C153.FastDefect.E s := by
  unfold uniformTV C153.FastDefect.E
  apply congrArg sSup
  apply congrArg Set.range
  funext n
  rw [tv_eq_tsum_abs]
  simp only [raw_power_matches]

/-- Rate support, exact generator, and one-time stationary preparation
are the checked physical four-state implementation of Eq. (22). -/
theorem physical_model_matches (s : ℝ≥0) (hs : 6 ≤ s) : physicalModel22 s := by
  obtain ⟨hc,hp,hpos,hs',_⟩ :=
    C153.SharpWitness.theorem6_original_preparation (s_pos_of_six hs)
  exact ⟨hc, marked_rates_nonnegative s, marked_rates_self_zero s, marked_rates_sum s,
    fourStateGenerator_eq_rate_marks s, hp, hpos, hs'⟩

/-- At every time, the actual law is normalized and has exactly the printed
one-time-prepared four-state Fourier observation on the entire circle. -/
theorem physical_law_matches (s : ℝ≥0) (hs : 6 ≤ s) (t : ℝ≥0) :
    (∀ k, 0 ≤ C153.FastDefect.jointLaw s t k) ∧
    (∑' k, C153.FastDefect.jointLaw s t k) = 1 ∧
    ∀ z : ℂ, ‖z‖ = 1 → massFourier (C153.FastDefect.jointLaw s t) z = sample22 s t z := by
  have hp := C153.FastDefect.jointLaw_isProbabilityMass (s_pos_of_six hs) t
  refine ⟨hp.1, hp.2, ?_⟩
  intro z hz
  exact C153.FastDefect.jointLaw_fourier_eq22 (s_pos_of_six hs) t hz

/-- Use the exact continuous physical loop and its normalization, not
an unrelated path with the same endpoint values. -/
theorem physical_winding_matches (s : ℝ≥0) (hs : 6 ≤ s) : windsOnce (curve22 s) := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨anglePeriod_pos⟩
  refine ⟨_, C153.SharpWitness.physicalArgumentLoop s hs, ?_, ?_⟩
  · intro t
    have h : slowZ (thetaLap t) = circleLap t := thetaLap_circle_parameter t
    simpa only [curve22_matches, h] using physicalArgumentLoop_normalizes s hs t
  · exact C153.SharpWitness.theorem6_winding hs

/-- The printed original stationary four-state Theorem 6, including both TV
bounds, exact physical law, actual winding and closing positive gap. -/
theorem theorem_six : TheoremSix := by
  refine ⟨C153.FastDefect.jointLaw, ?_, ?_⟩
  · intro s hs
    obtain ⟨h1,_,hg,hU⟩ := C153.SharpWitness.theorem6_original_pointwise hs
    refine ⟨physical_model_matches s hs, physical_law_matches s hs, h1,
      physical_winding_matches s hs, ?_, hg.1, hg.2, ?_⟩
    · exact C153.SharpWitness.pointGap_attained s
    · rwa [uniformTV_matches]
  · obtain ⟨hpar,hgap,hc,hL⟩ := C153.SharpWitness.theorem6_original_asymptotic
    refine ⟨hpar,hgap,hc,?_⟩
    simpa only [uniformTV_matches] using hL

end C153.JointVenue
