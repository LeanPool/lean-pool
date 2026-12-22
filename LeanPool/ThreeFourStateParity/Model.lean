/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-! # C153 v0.11: independent statement model for the three- and four-state parity pair -/

@[expose] public section
noncomputable section
open scoped BigOperators lp NNReal Topology unitInterval Matrix.Norms.Operator Kronecker
open Set Filter

namespace C153.JointVenue

/-- A physical one-time preparation and nonnegative marked rates of range one. -/
structure ThreeModel (q : ℕ) where
  /-- The mark rate at the given destination and source phases. -/
  rates : Fin q → Fin q → ℤ → ℝ
  rates_nonneg : ∀ i j k, 0 ≤ rates i j k
  rates_support : ∀ i j k, k < -1 ∨ 1 < k → rates i j k = 0
  /-- The fixed initial probability of each hidden phase. -/
  preparation : Fin q → ℝ
  preparation_nonneg : ∀ j, 0 ≤ preparation j
  preparation_sum : ∑ j, preparation j = 1

/-- The full escape column, counting marked events even when the phase is unchanged. -/
def ThreeModel.exit {q : ℕ} (m : ThreeModel q) (j : Fin q) : ℝ :=
  ∑ i, ∑ k ∈ Finset.Icc (-1 : ℤ) 1, m.rates i j k

/-- The actual range-one tilted generator, with the escape column on its diagonal. -/
def ThreeModel.tilted {q : ℕ} (m : ThreeModel q) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => (∑ k ∈ Finset.Icc (-1 : ℤ) 1, (m.rates i j k : ℂ) * z ^ k) -
    if i = j then (m.exit j : ℂ) else 0

/-- Time-n Fourier observation of the same physically prepared rate model. -/
def ThreeModel.sample {q : ℕ} (m : ThreeModel q) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, (NormedSpace.exp (n • m.tilted z)) i j * (m.preparation j : ℂ)

/-- Supremum of the pointwise norm over the whole Fourier circle. -/
def circleSupNorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' {z : ℂ | ‖z‖ = 1})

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
abbrev Mass := ℓ¹(ℤ, ℝ)

/-- The slow marked factor S(z) in Eq. (22). -/
def slow22 (z : ℂ) : Matrix Bool Bool ℂ :=
  fun i j => if j then
    if i then -(Real.pi : ℂ) else (Real.pi : ℂ)
  else if i then (Real.pi : ℂ) * z else -(Real.pi : ℂ)

/-- The fast marked factor A_s(z) in Eq. (22). -/
def fast22 (s : ℝ≥0) (z : ℂ) : Matrix Bool Bool ℂ :=
  fun i j => if j then
    if i then -(((s ^ 3 : ℝ≥0) : ℝ) : ℂ) else (((s ^ 3 : ℝ≥0) : ℝ) : ℂ) * z
  else if i then ((s : ℝ) : ℂ) * z else -((s : ℝ) : ℂ)

/-- The literal four-phase Kronecker-sum generator in Eq. (22). -/
def generator22 (s : ℝ≥0) (z : ℂ) : Matrix Phase Phase ℂ :=
  slow22 z ⊗ₖ (1 : Matrix Bool Bool ℂ) + (1 : Matrix Bool Bool ℂ) ⊗ₖ fast22 s z

/-- Probability of the observed bit under a Bernoulli parameter. -/
def bitProbability (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- The stationary fast probability of the true bit, in the paper's phase order. -/
def fastProbability22 (s : ℝ≥0) : ℝ := (s : ℝ) / ((s : ℝ) + ((s ^ 3 : ℝ≥0) : ℝ))

/-- Uniform slow bit times the stationary fast bit, prepared once. -/
def preparation22 (s : ℝ≥0) (j : Phase) : ℝ :=
  bitProbability (1/2) j.1 * bitProbability (fastProbability22 s) j.2

/-- Sum the resulting four-phase vector after applying a matrix to the preparation. -/
def observe22 (s : ℝ≥0) (A : Matrix Phase Phase ℂ) : ℂ :=
  ∑ j : Phase, (preparation22 s j : ℂ) * ∑ i : Phase, A i j

/-- The physical four-state observation at actual nonnegative real time t. -/
def sample22 (s t : ℝ≥0) (z : ℂ) : ℂ :=
  observe22 s (NormedSpace.exp (((t : ℝ) : ℂ) • generator22 s z))

/-- The actual manuscript curve p₁,ₛ. -/
def curve22 (s : ℝ≥0) (z : ℂ) : ℂ :=
  observe22 s (NormedSpace.exp (generator22 s z))

/-- The mark-zero slow transition leaves the fast bit unchanged. -/
def rateZero22 (i j : Phase) : ℝ :=
  if i.1 = false ∧ j.1 = true ∧ i.2 = j.2 then Real.pi else 0

/-- The other slow transition and each fast transition carry mark one. -/
def rateOne22 (s : ℝ≥0) (i j : Phase) : ℝ :=
  (if i.1 = true ∧ j.1 = false ∧ i.2 = j.2 then Real.pi else 0) +
  (if i.1 = j.1 ∧ i.2 ≠ j.2 then
    if j.2 then ((s ^ 3 : ℝ≥0) : ℝ) else (s : ℝ) else 0)

/-- The escape rate of a printed four-state source phase. -/
def escape22 (s : ℝ≥0) (j : Phase) : ℝ :=
  Real.pi + if j.2 then ((s ^ 3 : ℝ≥0) : ℝ) else (s : ℝ)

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

/-- Discrete convolution powers with point mass at zero as the unit. -/
def rawConvolutionPower (f : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n+1 => fun x => ∑' a : ℤ, rawConvolutionPower f n a * f (x-a)

/-- The printed E(s): supremum of actual total variation over integer n ≥ 2. -/
def uniformTV (μ : ℝ≥0 → ℝ≥0 → Mass) (s : ℝ≥0) : ℝ :=
  sSup (Set.range fun n : {k : ℕ // 2 ≤ k} =>
    (∑' x : ℤ, |μ s (n.val : ℝ≥0) x - rawConvolutionPower (fun a => μ s 1 a) n.val x|) / 2)

/-- Minimum modulus over the entire Fourier circle. -/
def gap22 (s : ℝ≥0) : ℝ := sInf (Set.range fun z : Circle => ‖curve22 s z‖)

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
