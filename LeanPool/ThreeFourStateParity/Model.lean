/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.ThreeFourStateParity.ThreeState.GlobalT5Floor
public import LeanPool.ThreeFourStateParity.FourState.C153Theorem6Original

/-! # C153 v0.11: statement model for the three- and four-state parity pair -/

@[expose] public section
noncomputable section
open scoped BigOperators lp NNReal Topology unitInterval Matrix.Norms.Operator Kronecker
open Set Filter

namespace C153.JointVenue

/-- A physical one-time preparation and nonnegative marked rates of range one. -/
abbrev ThreeModel (q : ℕ) := C153.FiniteSampleCH.Model q 1

/-- The full escape column, counting marked events even when the phase is unchanged. -/
abbrev ThreeModel.exit {q : ℕ} (m : ThreeModel q) (j : Fin q) : ℝ := m.exitRate j

/-- The actual range-one tilted generator, with the escape column on its diagonal. -/
abbrev ThreeModel.tilted {q : ℕ} (m : ThreeModel q) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  C153.FiniteSampleCH.Model.tilted m z

/-- Time-n Fourier observation of the same physically prepared rate model. -/
abbrev ThreeModel.sample {q : ℕ} (m : ThreeModel q) (n : ℕ) (z : ℂ) : ℂ := m.endpoint z n

/-- Supremum of the pointwise norm over the whole Fourier circle. -/
abbrev circleSupNorm (f : ℂ → ℂ) : ℝ := C153.GlobalT5.fourierCircleSupNorm f

/-- The larger of the full-circle second and third sample defects. -/
def threeDefect {q : ℕ} (m : ThreeModel q) : ℝ :=
  max (circleSupNorm (fun z => m.sample 2 z - m.sample 1 z ^ 2))
    (circleSupNorm (fun z => m.sample 3 z - m.sample 1 z ^ 3))

/-- The exact uniform negative-parity floor of Theorem 5, Eq. (19). -/
def TheoremFive : Prop :=
  ∀ r : ℝ, r ∈ Ioc (0:ℝ) 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), q ≤ 3 → ∀ m : ThreeModel q,
      (m.sample 1 (-1)).re ≤ -r → c ≤ threeDefect m

/-- The slow and fast bits label all four hidden phases. -/
abbrev Phase := Bool × Bool

/-- The genuine absolutely summable real masses on integer displacement. -/
abbrev Mass := C153.IntegerSmoothing.Mass

/-- The slow marked factor S(z) in Eq. (22). -/
abbrev slow22 (z : ℂ) : Matrix Bool Bool ℂ := C153.SlowParity.slowGenerator Real.pi z

/-- The fast marked factor A_s(z) in Eq. (22). -/
abbrev fast22 (s : ℝ≥0) (z : ℂ) : Matrix Bool Bool ℂ :=
  C153.FastSmoothing.fastGenerator (s : ℝ) ((s ^ 3 : ℝ≥0) : ℝ) z

/-- The literal four-phase Kronecker-sum generator in Eq. (22). -/
abbrev generator22 (s : ℝ≥0) (z : ℂ) : Matrix Phase Phase ℂ :=
  C153.FastDefect.fourStateGenerator s z

/-- Probability of the observed bit under a Bernoulli parameter. -/
abbrev bitProbability (p : ℝ) (b : Bool) : ℝ := C153.FastSmoothing.bitWeight p b

/-- The stationary fast probability of the true bit, in the paper's phase order. -/
abbrev fastProbability22 (s : ℝ≥0) : ℝ := C153.FastDefect.familyP s

/-- Uniform slow bit times the stationary fast bit, prepared once. -/
abbrev preparation22 (s : ℝ≥0) (j : Phase) : ℝ := C153.FastDefect.jointPreparation s j

/-- Sum the resulting four-phase vector after applying a matrix to the preparation. -/
abbrev observe22 (s : ℝ≥0) (A : Matrix Phase Phase ℂ) : ℂ :=
  C153.FastDefect.jointObserve (fastProbability22 s) A

/-- The physical four-state observation at actual nonnegative real time t. -/
def sample22 (s t : ℝ≥0) (z : ℂ) : ℂ :=
  observe22 s (NormedSpace.exp (((t : ℝ) : ℂ) • generator22 s z))

/-- The actual manuscript curve p₁,ₛ. -/
abbrev curve22 (s : ℝ≥0) (z : ℂ) : ℂ := C153.SharpWitness.physicalOne s z

/-- The mark-zero slow transition leaves the fast bit unchanged. -/
abbrev rateZero22 (i j : Phase) : ℝ := C153.SharpWitness.rateMarkZero i j

/-- The other slow transition and each fast transition carry mark one. -/
abbrev rateOne22 (s : ℝ≥0) (i j : Phase) : ℝ := C153.SharpWitness.rateMarkOne s i j

/-- The escape rate of a printed four-state source phase. -/
abbrev escape22 (s : ℝ≥0) (j : Phase) : ℝ := C153.SharpWitness.escapeRate s j

/-- The exact four-state Markov rate and stationary preparation conditions. -/
def physicalModel22 (s : ℝ≥0) : Prop :=
  Fintype.card Phase = 4 ∧
  (∀ i j, 0 ≤ rateZero22 i j ∧ 0 ≤ rateOne22 s i j) ∧
  (∀ j, rateZero22 j j = 0 ∧ rateOne22 s j j = 0) ∧
  (∀ j, (∑ i, (rateZero22 i j + rateOne22 s i j)) = escape22 s j) ∧
  (∀ z i j, generator22 s z i j =
    if i = j then -(escape22 s j : ℂ) else (rateZero22 i j : ℂ) + (rateOne22 s i j : ℂ) * z) ∧
  (∑ j, preparation22 s j) = 1 ∧ (∀ j, 0 < preparation22 s j) ∧
  (generator22 s 1).mulVec (fun j => (preparation22 s j : ℂ)) = 0

/-- The Fourier transform of an actual absolutely summable displacement law. -/
def massFourier (f : Mass) (z : ℂ) : ℂ :=
  ∑' k : ℤ, (f k : ℂ) * z ^ k

/-- The printed E(s): supremum of actual total variation over integer n ≥ 2. -/
abbrev uniformTV (μ : ℝ≥0 → ℝ≥0 → Mass) (s : ℝ≥0) : ℝ := C153.FastDefect.uniformTV μ s

/-- Minimum modulus over the entire Fourier circle. -/
abbrev gap22 (s : ℝ≥0) : ℝ := C153.SharpWitness.pointGap s

/-- One counterclockwise circuit starting and ending at the parity point. -/
def circleLap (t : unitInterval) : ℂ :=
  Complex.exp (((2 * Real.pi * (t : ℝ) - Real.pi : ℝ) : ℂ) * Complex.I)

/-- Positivity of the ordinary angular period. -/
theorem anglePeriod_pos : 0 < (2 * Real.pi : ℝ) := mul_pos (by norm_num) Real.pi_pos

/-- Winding one of the actual normalized curve, with the entire underlying path fixed. -/
def windsOnce (p : ℂ → ℂ) : Prop :=
  letI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨anglePeriod_pos⟩
  ∃ (a : Real.Angle) (l : Path a a),
    (∀ t : unitInterval, (AddCircle.homeomorphCircle' (l t) : ℂ) =
      p (circleLap t) / (‖p (circleLap t)‖ : ℂ)) ∧
    AddCircle.windingNumber (.of (.mk l)) = 1

/-- The exact original Theorem 6 with the stationary Eq. (22) model,
the actual sampled law, normalized winding and bounds (20)–(21).
The independent optional Poisson parity adjustment is not included. -/
def TheoremSix : Prop :=
  ∃ μ : ℝ≥0 → ℝ≥0 → Mass,
    (∀ s : ℝ≥0, 6 ≤ s →
      physicalModel22 s ∧
      (∀ t : ℝ≥0, (∀ k, 0 ≤ μ s t k) ∧ (∑' k, μ s t k) = 1 ∧
        ∀ z : ℂ, ‖z‖ = 1 → massFourier (μ s t) z = sample22 s t z) ∧
      curve22 s 1 = 1 ∧ windsOnce (curve22 s) ∧
      (∃ z : Circle, gap22 s = ‖curve22 s z‖ ∧ ∀ v : Circle, gap22 s ≤ ‖curve22 s v‖) ∧
      0 < gap22 s ∧ gap22 s ≤ 2 * Real.exp (-(s : ℝ) / 2) ∧
      uniformTV μ s ≤ (5 * Real.pi / 16 + 15 / 32) / (s : ℝ) +
        24 * Real.exp Real.pi / ((1 + Real.pi / 2) * (s : ℝ) ^ 2)) ∧
    Tendsto (fun s : ℝ≥0 => curve22 s (-1)) atTop (𝓝 (-(Real.exp (-Real.pi) : ℂ))) ∧
    Tendsto gap22 atTop (𝓝 0) ∧
    0 < (1 - Real.exp (-2 * Real.pi)) / (64 * Real.exp 1) ∧
    (1 - Real.exp (-2 * Real.pi)) / (64 * Real.exp 1) ≤
      liminf (fun s : ℝ≥0 => (s : ℝ) * uniformTV μ s) atTop

end C153.JointVenue
