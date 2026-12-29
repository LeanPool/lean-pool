/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowGain.Window
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Costs
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Fallback
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Pointwise
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Sequence
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! The two-regime obstruction to small errors on a slope interval
(power.tex, lines 494–500 and 539–569). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

private theorem pow_obstruct_large_energy {c w m E : ℝ} (hc : c ≤ 1) (hc₀ : 0 ≤ c)
    (hw : 0 ≤ w) (hm : 1 ≤ m) (hE : Real.sqrt w ≤ E) : c * w / m ≤ E ^ 2 := by
  calc
    c * w / m ≤ c * w := div_le_self (mul_nonneg hc₀ hw) hm
    _ ≤ w := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hw
    _ = (Real.sqrt w) ^ 2 := (Real.sq_sqrt hw).symm
    _ ≤ E ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2

/-- The statement assumed as `h_pow_pin_gain_of_contactBound_of_predictableCopy` in
`pow_obstruction_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowPinGainOfContactBoundOfPredictableCopyInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ a : ℝ) (_hκ : 0 < κ)
      (_ha : (0 < a ∧ a < 1) ∨ a = 200)
      (_hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∀ h : ℝ, 1 ≤ h →
            (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
              ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
      (_hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
        ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P),
      ∃ eta c : ℝ, 0 < eta ∧ eta ≤ κ ∧ 0 < c ∧
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
        (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
        ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w lam H : ℕ → ℝ) (i j y₀ : ℕ → ℤ),
        Tendsto (fun n => w n / n) atTop (𝓝 0) →
        Tendsto (fun n => H n / w n) atTop (𝓝 0) →
        (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
          |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧
          |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
          w n / 100 ≤ (j n : ℝ) - i n ∧ |(y₀ n : ℝ) - n * t n| ≤ w n / 8 ∧
          (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ eta ∧
          10 ≤ H n ∧ PowSlowWindow n (t n) (w n) μ) →
        (∀ᶠ n in atTop,
          let D := fun ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (i n) (y₀ n)
            ω).toReal -
            (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (j n) (y₀ n) ω).toReal
          (3 / 4 : ℝ≥0∞) ≤ P {ω | |D ω| ≤ H n - 3}) →
        ∀ᶠ n in atTop,
          let m := (powMovement a movementParameter n : ℤ)
          let cost := fun k y ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) k y
            ω).toReal
          (∫ ω, powHuber (H n) (cost (i n - m) (y₀ n - m) ω - cost (j n) (y₀ n) ω) ∂P) ≥
            (∫ ω, powHuber (H n) (cost (i n) (y₀ n) ω - cost (j n) (y₀ n) ω) ∂P) + c

/-- The statement assumed as `h_pow_pin_sup_of_atom_lt_half` in
`pow_obstruction_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowPinSupOfAtomLtHalfInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ : ℝ) (_hκ : 0 < κ),
      ∃ C : ℝ, 0 < C ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∀ t w lam : ℝ, |t| ≤ 3 / 2 →
        (n : ℝ) ^ c₀ ≤ w → w ≤ n / 4 →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ →
        (Real.log n) ^ (-4 : ℝ) ≤ lam → lam ≤ κ →
        powErrorScale μ n t w ≤ Real.sqrt w →
        ∀ k : ℤ, |(k : ℝ)| ≤ w / 8 →
        ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
          (∫ ω, V ω ∂P) ≤ C * powErrorScale μ n t w ∧
          (∀ᵐ ω ∂P, ∀ a : ℤ, |(a : ℝ) - n * t| ≤ w / 8 →
            |(powPinCost μ n t (deriv (slopeCost μ) t) lam k a ω).toReal| ≤ V ω)

/-- The statement assumed as `h_isC1HolderOnCircle_of_atom_lt_half` in
`pow_obstruction_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev IsC1HolderOnCircleOfAtomLtHalfInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε)

/-- The statement assumed as `hcontact` in
`pow_obstruction_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowObstructionOfContactBoundOfPredictableCopyOfInputsHcontact
    (P : Measure (Config 1)) (μ : PtNorm 1) (κ a : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))

/-- The statement assumed as `hcopy` in
`pow_obstruction_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowObstructionOfContactBoundOfPredictableCopyOfInputsHcopy
    (P : Measure (Config 1)) : Prop :=
    ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P

/-- The conclusion of `pow_obstruction_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowObstructionOfContactBoundOfPredictableCopyOfInputsConclusion
    (μ : PtNorm 1) (κ a : ℝ) : Prop :=
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
      (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
      ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w : ℕ → ℝ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧ PowSlowWindow n (t n) (w n) μ) →
      ∀ᶠ n in atTop,
        c * w n / (powMovement a movementParameter n : ℝ) ≤ powErrorScale μ n (t n) (w n) ^ 2

private theorem pow_obstruction_of_contactBound_of_predictableCopy_of_inputs_core_part1
    (_h_isC1HolderOnCircle_of_atom_lt_half : IsC1HolderOnCircleOfAtomLtHalfInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (_hexp : ∃ (b : ℝ), (0 : ℝ) < b ∧ Integrable (fun (x : ℝ≥0) ↦ Real.exp (b * (↑x : ℝ))) F)
    (_hatom : (F : Set ℝ≥0 → ℝ≥0∞) {minWeight F} < (1 / 2 : ℝ≥0∞)) (P : Measure (Config (1 : ℕ)))
    [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ))
    (_hμ : IsTimeConstant P μ) (κ a : ℝ) (_hκ : (0 : ℝ) < κ) (eta g : ℝ) (_heta : (0 : ℝ) < eta)
    (_hetaκ : eta ≤ κ) (_hg : (0 : ℝ) < g) (m₀ : ℕ) (_hm₀ : (1 : ℕ) ≤ m₀)
    (_hgain : ∀ (movementParameter : Option ℕ), (match movementParameter with
        | none => (0 : ℝ) < a ∧ a < (1 : ℝ)
        | some m => a = (200 : ℝ) ∧ m₀ ≤ m) → ∀ (c₀ : ℝ), (0 : ℝ) < c₀ → ∀ (t w lam H : ℕ → ℝ) (i
            j y₀ : ℕ → ℤ), Tendsto (fun (n : ℕ) ↦ w n / (↑n : ℝ)) atTop (𝓝 (0 : ℝ)) → Tendsto (fun
            (n : ℕ) ↦ H n / w n) atTop (𝓝 (0 : ℝ)) → (∀ᶠ (n : ℕ) in atTop, |t n| ≤ (3 / 2 : ℝ) ∧
            (↑n : ℝ) ^ c₀ ≤ w n ∧ |deriv (slopeCost μ) (t n)| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) :
            Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ)) - (4 : ℝ) * κ ∧ |(↑(i n) : ℝ)| ≤ w n / (8 : ℝ) ∧
            |(↑(j n) : ℝ)| ≤ w n / (8 : ℝ) ∧ w n / (100 : ℝ) ≤ (↑(j n) : ℝ) - (↑(i n) : ℝ) ∧
            |(↑(y₀ n) : ℝ) - (↑n : ℝ) * t n| ≤ w n / (8 : ℝ) ∧ Real.log (↑n : ℝ) ^ (-4 : ℝ) ≤ lam
            n ∧ lam n ≤ eta ∧ (10 : ℝ) ≤ H n ∧ PowSlowWindow n (t n) (w n) μ) → (∀ᶠ (n : ℕ) in
            atTop,
        have D := fun (ω : Config (1 : ℕ)) ↦ (powPinCost μ n (t n) (deriv (slopeCost μ) (t n))
            (lam n) (i n) (y₀ n) ω).toReal - (powPinCost μ n (t n) (deriv (slopeCost μ) (t n))
            (lam n) (j n) (y₀ n) ω).toReal;
        (3 / 4 : ℝ≥0∞) ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ)
        | |D ω| ≤ H n - (3 : ℝ)}) → ∀ᶠ (n : ℕ) in atTop,
        have m := (↑(powMovement a movementParameter n) : ℤ);
        have cost := fun (k y : ℤ) (ω : Config (1 : ℕ)) ↦ (powPinCost μ n (t n) (deriv (slopeCost
            μ) (t n)) (lam n) k y ω).toReal;
        ∫ (ω : Config (1 : ℕ)), powHuber (H n) (cost (i n - m) (y₀ n - m) ω - cost (j n) (y₀ n) ω)
        ∂P ≥ ∫ (ω : Config (1 : ℕ)), powHuber (H n) (cost (i n) (y₀ n) ω - cost (j n) (y₀ n) ω) ∂P
        + g) (C : ℝ) (_hC : (0 : ℝ) < C) (_hC1 : IsC1HolderOnCircle μ (1 / 4 : ℝ))
    (_hdiff : Differentiable ℝ (slopeCost μ)) :
    let d : ℝ := min eta √g
    ∀ (_hd : (0 : ℝ) < d),
    let K : ℝ := (16 : ℝ) * C + (1 : ℝ)
    ∀ (_hK : (0 : ℝ) < K) (movementParameter : Option ℕ)
      (_hconstant : match movementParameter with
          | none => (0 : ℝ) < a ∧ a < (1 : ℝ)
          | some m => a = (200 : ℝ) ∧ m₀ ≤ m) (c₀ : ℝ) (_hc₀ : (0 : ℝ) < c₀) (t : ℕ → ℝ)
      (w : ℕ → ℝ) (_hw : Tendsto (fun (n : ℕ) ↦ w n / (↑n : ℝ)) atTop (𝓝 (0 : ℝ)))
      (_hdata : ∀ᶠ (n : ℕ) in atTop, |t n| ≤ (3 / 2 : ℝ) ∧ (↑n : ℝ) ^ c₀ ≤ w n ∧ |deriv (slopeCost
          μ) (t n)| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ)) - (4
          : ℝ) * κ ∧ PowSlowWindow n (t n) (w n) μ),
    let b₀ : ℝ := min c₀ (9 / 10 : ℝ)
    ∀ (_hb₀ : (0 : ℝ) < b₀) (_hwidth : ∀ᶠ (n : ℕ) in atTop, (↑n : ℝ) ^ b₀ ≤ w n)
      (_hgap : (4 : ℝ) * κ ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 :
          ℝ))) (w₁ : ℕ → ℝ) (lam₁ : ℕ → ℝ) (H₁ : ℕ → ℝ) (i₁ : ℕ → ℤ)
      (_hp₁ : deriv (slopeCost μ) (0 : ℝ) = (0 : ℝ))
      (_hw₁ : Tendsto (fun (n : ℕ) ↦ w₁ n / (↑n : ℝ)) atTop (𝓝 (0 : ℝ)))
      (_hH₁ : Tendsto (fun (n : ℕ) ↦ H₁ n / w₁ n) atTop (𝓝 (0 : ℝ)))
      (_hdata₁ : ∀ᶠ (n : ℕ) in atTop, (↑n : ℝ) ^ min c₀ (9 / 10 : ℝ) ≤ w₁ n ∧ |(↑(i₁ n) : ℝ)| ≤ w₁
          n / (8 : ℝ) ∧ w₁ n / (100 : ℝ) ≤ -(↑(i₁ n) : ℝ) ∧ (0 : ℝ) ≤ w₁ n ∧ Real.log (↑n : ℝ) ^
          (-4 : ℝ) ≤ lam₁ n ∧ lam₁ n ≤ eta ∧ (10 : ℝ) ≤ H₁ n ∧ PowSlowWindow n (0 : ℝ) (w₁ n) μ)
      (_hmass₁ : ∀ᶠ (n : ℕ) in atTop, (3 / 4 : ℝ≥0∞) ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω :
          Config (1 : ℕ) | |(powPinCost μ n (0 : ℝ) (deriv (slopeCost μ) (0 : ℝ)) (lam₁ n) (i₁ n)
          (0 : ℤ) ω).toReal - (powPinCost μ n (0 : ℝ) (deriv (slopeCost μ) (0 : ℝ)) (lam₁ n) (0 :
          ℤ) (0 : ℤ) ω).toReal| ≤ H₁ n - (3 : ℝ)}),
    let m : ℕ → ℕ := fun (n : ℕ) ↦ powMovement a movementParameter n
    let E : ℕ → ℝ := fun (n : ℕ) ↦ powErrorScale μ n (t n) (w n)
    let S : ℕ → Prop := fun (n : ℕ) ↦ E n ≤ √(w n)
    let H : ℕ → ℝ := fun (n : ℕ) ↦ K * min (E n) √(w n)
    let lam : ℕ → ℝ := fun (n : ℕ) ↦ d / (↑(m n) : ℝ)
    let start : ℕ → ℕ → ℤ := fun (n r : ℕ) ↦ powObstructStart (w n) (m n) r
    let pin : ℕ → ℕ → ℤ := fun (n q : ℕ) ↦ powObstructLeft ((↑n : ℝ) * t n) (w n) + (↑q : ℤ)
    let cost : ℕ → ℤ → ℤ → Config (1 : ℕ) → ℝ := fun (n : ℕ) (k y : ℤ) (ω : Config (1 : ℕ)) ↦
        (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) k y ω).toReal
    let N : ℕ → ℕ := fun (n : ℕ) ↦ powObstructSteps (w n) (m n)
    let R : ℕ → ℕ := fun (n : ℕ) ↦ powObstructPins (w n)
    ∀
      (_hmove : ∀ᶠ (n : ℕ) in atTop, (1 : ℕ) ≤ powMovement a movementParameter n ∧ (400 : ℝ) *
          (↑(powMovement a movementParameter n) : ℝ) ≤ (↑n : ℝ) ^ c₀)
      (_hlam : ∀ᶠ (n : ℕ) in atTop, Real.log (↑n : ℝ) ^ (-4 : ℝ) ≤ d / (↑(powMovement a
          movementParameter n) : ℝ) ∧ (0 : ℝ) ≤ d / (↑(powMovement a movementParameter n) : ℝ) ∧ d
          / (↑(powMovement a movementParameter n) : ℝ) ≤ eta)
      (_hsize : ∀ᶠ (n : ℕ) in atTop, ((1 : ℕ) ≤ m n ∧ (400 : ℝ) * (↑(m n) : ℝ) ≤ w n) ∧ (0 : ℝ) < w
          n ∧ w n ≤ (↑n : ℝ) / (4 : ℝ)) (B : ℝ) (_hB : (0 : ℝ) < B)
      (_hE : ∀ (n : ℕ), (1 : ℕ) ≤ n → ∀ (t w : ℝ), |t| ≤ (3 / 2 : ℝ) → (0 : ℝ) ≤ w → w ≤ (↑n : ℝ) /
          (4 : ℝ) → DifferentiableAt ℝ (slopeCost μ) t → B * (↑n : ℝ) ^ (1 / 10 : ℝ) ≤
          powErrorScale μ n t w) (_hEt : Tendsto E atTop atTop) (_hwtop : Tendsto w atTop atTop)
      (_hH : Tendsto (fun (n : ℕ) ↦ K * min (E n) √(w n) / w n) atTop (𝓝 (0 : ℝ)))
      (_hheight : ∀ᶠ (n : ℕ) in atTop, (10 : ℝ) ≤ H n)
      (_hint : ∀ᶠ (n : ℕ) in atTop, (∀ (k y : ℤ), Integrable (cost n k y) P) ∧ ∀ᵐ (ω : Config (1 :
          ℕ)) ∂P, ∀ (k y : ℤ), ∃ (z : ℝ), powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n)
          k y ω = (↑z : EReal)) (n₀ : ℕ)
      (_hsup : ∀ (n : ℕ), n₀ ≤ n → ∀ (t w lam : ℝ), |t| ≤ (3 / 2 : ℝ) → (↑n : ℝ) ^ c₀ ≤ w → w ≤ (↑n
          : ℝ) / (4 : ℝ) → |deriv (slopeCost μ) t| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ)
          → ℝ) (pt2 (0 : ℝ) (1 : ℝ)) - (4 : ℝ) * κ → Real.log (↑n : ℝ) ^ (-4 : ℝ) ≤ lam → lam ≤ κ
          → powErrorScale μ n t w ≤ √w → ∀ (k : ℤ), |(↑k : ℝ)| ≤ w / (8 : ℝ) → ∃ (V : Config (1 :
          ℕ) → ℝ), Integrable V P ∧ (∀ᵐ (ω : Config (1 : ℕ)) ∂P, (0 : ℝ) ≤ V ω) ∧ ∫ (ω : Config (1
          : ℕ)), V ω ∂P ≤ C * powErrorScale μ n t w ∧ ∀ᵐ (ω : Config (1 : ℕ)) ∂P, ∀ (a : ℤ), |(↑a
          : ℝ) - (↑n : ℝ) * t| ≤ w / (8 : ℝ) → |(powPinCost μ n t (deriv (slopeCost μ) t) lam k a
          ω).toReal| ≤ V ω)
      (_henvelope : ∀ᶠ (n : ℕ) in atTop, S n → ∀ (k : ℤ), |(↑k : ℝ)| ≤ w n / (8 : ℝ) → ∃ (V :
          Config (1 : ℕ) → ℝ), Integrable V P ∧ (∀ᵐ (ω : Config (1 : ℕ)) ∂P, (0 : ℝ) ≤ V ω) ∧ ∫ (ω
          : Config (1 : ℕ)), V ω ∂P ≤ C * E n ∧ ∀ᵐ (ω : Config (1 : ℕ)) ∂P, ∀ (y : ℤ), |(↑y : ℝ) -
          (↑n : ℝ) * t n| ≤ w n / (8 : ℝ) → |cost n k y ω| ≤ V ω)
      (_hpin : ∀ (n : ℕ) {q : ℕ}, (400 : ℝ) * (↑(m n) : ℝ) ≤ w n → q < R n → |(↑(pin n q) : ℝ) -
          (↑n : ℝ) * t n| ≤ w n / (8 : ℝ))
      (_hmass : ∀ᶠ (n : ℕ) in atTop, S n → ∀ r < N n, ∀ q < R n, (3 / 4 : ℝ≥0∞) ≤ (P : Set (Config
          (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | |cost n (start n r) (pin n q) ω - cost n (0 : ℤ)
          (pin n q) ω| ≤ H n - (3 : ℝ)}),
    let Good : ℕ → ℕ × ℕ → Prop := fun (n : ℕ) (rq : ℕ × ℕ) ↦
        let i := start n rq.1;
        let y := pin n rq.2;
        ∫ (ω : Config (1 : ℕ)), powHuber (H n) (cost n i y ω - cost n (0 : ℤ) y ω) ∂P + g ≤ ∫ (ω :
        Config (1 : ℕ)), powHuber (H n) (cost n (i - (↑(m n) : ℤ)) (y - (↑(m n) : ℤ)) ω - cost n
        (0 : ℤ) y ω) ∂P
    let Valid : ℕ → ℕ × ℕ → Prop := fun (n : ℕ) (rq : ℕ × ℕ) ↦ S n → rq.1 < N n ∧ rq.2 < R n
    ∀ (rq : ℕ → ℕ × ℕ) (_hrq : ∀ᶠ (n : ℕ) in atTop, Valid n (rq n)),
    let T : ℕ → ℝ := fun (n : ℕ) ↦ if S n then t n else (0 : ℝ)
    let W : ℕ → ℝ := fun (n : ℕ) ↦ if S n then w n else w₁ n
    let L : ℕ → ℝ := fun (n : ℕ) ↦ if S n then lam n else lam₁ n
    let J : ℕ → ℝ := fun (n : ℕ) ↦ if S n then H n else H₁ n
    let I : ℕ → ℤ := fun (n : ℕ) ↦ if S n then start n (rq n).1 else i₁ n
    let Y : ℕ → ℤ := fun (n : ℕ) ↦ if S n then pin n (rq n).2 else (0 : ℤ)
    ∀ (_hW : Tendsto (fun (n : ℕ) ↦ W n / (↑n : ℝ)) atTop (𝓝 (0 : ℝ)))
      (_hJ : Tendsto (fun (n : ℕ) ↦ J n / W n) atTop (𝓝 (0 : ℝ)))
      (_hest : (∀ᶠ (n : ℕ) in atTop, |T n| ≤ (3 / 2 : ℝ) ∧ (↑n : ℝ) ^ b₀ ≤ W n ∧ |deriv (slopeCost
          μ) (T n)| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ)) - (4
          : ℝ) * κ ∧ |(↑(I n) : ℝ)| ≤ W n / (8 : ℝ) ∧ |(↑(0 : ℤ) : ℝ)| ≤ W n / (8 : ℝ) ∧ W n /
          (100 : ℝ) ≤ (↑(0 : ℤ) : ℝ) - (↑(I n) : ℝ) ∧ |(↑(Y n) : ℝ) - (↑n : ℝ) * T n| ≤ W n / (8 :
          ℝ) ∧ Real.log (↑n : ℝ) ^ (-4 : ℝ) ≤ L n ∧ L n ≤ eta ∧ (10 : ℝ) ≤ J n ∧ PowSlowWindow n
          (T n) (W n) μ) → (∀ᶠ (n : ℕ) in atTop,
          have D := fun (ω : Config (1 : ℕ)) ↦ (powPinCost μ n (T n) (deriv (slopeCost μ) (T n))
              (L n) (I n) (Y n) ω).toReal - (powPinCost μ n (T n) (deriv (slopeCost μ) (T n)) (L
              n) (0 : ℤ) (Y n) ω).toReal;
          (3 / 4 : ℝ≥0∞) ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | |D ω| ≤ J n -
          (3 : ℝ)}) → ∀ᶠ (n : ℕ) in atTop,
          have m := (↑(powMovement a movementParameter n) : ℤ);
          have cost := fun (k y : ℤ) (ω : Config (1 : ℕ)) ↦ (powPinCost μ n (T n) (deriv
              (slopeCost μ) (T n)) (L n) k y ω).toReal;
          ∫ (ω : Config (1 : ℕ)), powHuber (J n) (cost (I n - m) (Y n - m) ω - cost (0 : ℤ) (Y n)
          ω) ∂P ≥ ∫ (ω : Config (1 : ℕ)), powHuber (J n) (cost (I n) (Y n) ω - cost (0 : ℤ) (Y n)
          ω) ∂P + g),
    ∀ᶠ (n : ℕ) in atTop, S n → Good n (rq n) := by
  intro d hd K hK movementParameter hconstant c₀ hc₀ t w hw hdata b₀ hb₀ hwidth hgap w₁ lam₁ H₁ i₁
    hp₁ hw₁ hH₁ hdata₁ hmass₁ m E S H lam start pin cost N R hmove hlam hsize B hB hE hEt hwtop hH
      hheight hint n₀ hsup henvelope hpin hmass Good Valid rq hrq T W L J I Y hW hJ hest
  have h := hest (by
    filter_upwards [hdata, hwidth, hsize, hlam, hheight, hrq, hdata₁]
      with n hn hbw ⟨⟨hm, hmw⟩, hwp, _⟩ hl hh hvalid hf
    by_cases hs : S n
    · obtain ⟨hr, hq⟩ := hvalid hs
      obtain ⟨hik, hsep⟩ := pow_obstruct_start_bounds hm hmw hr.le
      simpa only [T, W, L, J, I, Y, ite_eq_left hs, Int.cast_zero, abs_zero, zero_sub] using
        (show |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ b₀ ≤ w n ∧
          |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧
          |(start n (rq n).1 : ℝ)| ≤ w n / 8 ∧ 0 ≤ w n / 8 ∧
          w n / 100 ≤ -(start n (rq n).1 : ℝ) ∧ |(pin n (rq n).2 : ℝ) - n * t n| ≤ w n / 8 ∧
          (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ eta ∧ 10 ≤ H n ∧ PowSlowWindow n (t n) (w
            n) μ
          from ⟨hn.1, hbw, hn.2.2.1, hik, by positivity, hsep, hpin n hmw hq,
            hl.1, hl.2.2, hh, hn.2.2.2⟩)
    · obtain ⟨hwf, hif, hsep, hw₀, hlf, hlamEta, hHf, hslow⟩ := hf
      simp only [T, W, L, J, I, Y, ite_eq_right hs, Int.cast_zero, abs_zero, zero_sub, mul_zero,
        sub_zero, hp₁]
      exact ⟨by norm_num, hwf, sub_nonneg.mpr hgap, hif, by positivity,
        hsep, by positivity, hlf, hlamEta, hHf, hslow⟩) (by
    filter_upwards [hmass, hmass₁, hrq] with n hm hmf hr
    by_cases hs : S n
    · obtain ⟨h₁, h₂⟩ := hr hs
      simpa only [T, W, L, J, I, Y, ite_eq_left hs] using hm hs (rq n).1 h₁ (rq n).2 h₂
    · simpa only [T, W, L, J, I, Y, ite_eq_right hs] using hmf)
  filter_upwards [h] with n hn hs
  simpa only [Good, T, W, L, J, I, Y, ite_eq_left hs] using hn

/-- The proof of `pow_obstruction_of_contactBound_of_predictableCopy_of_inputs`, stated with names
for its long hypotheses and its conclusion. -/
private theorem pow_obstruction_of_contactBound_of_predictableCopy_of_inputs_core
    (h_pow_pin_gain_of_contactBound_of_predictableCopy :
      PowPinGainOfContactBoundOfPredictableCopyInput)
    (h_pow_pin_sup_of_atom_lt_half : PowPinSupOfAtomLtHalfInput)
    (h_isC1HolderOnCircle_of_atom_lt_half : IsC1HolderOnCircleOfAtomLtHalfInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ a : ℝ) (hκ : 0 < κ)
    (ha : (0 < a ∧ a < 1) ∨ a = 200)
    (hcontact : PowObstructionOfContactBoundOfPredictableCopyOfInputsHcontact P μ κ a)
    (hcopy : PowObstructionOfContactBoundOfPredictableCopyOfInputsHcopy P) :
    PowObstructionOfContactBoundOfPredictableCopyOfInputsConclusion μ κ a := by
  unfold PowObstructionOfContactBoundOfPredictableCopyOfInputsConclusion
  classical
  obtain ⟨eta, g, heta, hetaκ, hg, m₀, hm₀, hgain⟩ :=
    h_pow_pin_gain_of_contactBound_of_predictableCopy F hexp hatom P hP μ hμ κ a hκ ha hcontact
      hcopy
  obtain ⟨C, hC, hsup⟩ := h_pow_pin_sup_of_atom_lt_half F hexp hatom P hP μ hμ κ hκ
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
        norm_num)
  have hdiff := regDouble_chart_differentiable μ hC1
  let d := min eta (Real.sqrt g)
  have hd : 0 < d := lt_min heta (Real.sqrt_pos.mpr hg)
  have hdg : d ^ 2 / 2 ≤ g / 2 := by
    have hh := pow_le_pow_left₀ hd.le (min_le_right eta (Real.sqrt g)) 2
    rw [Real.sq_sqrt hg.le] at hh
    linarith only [hh]
  let K := 16 * C + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let c := min 1 (g / (1408 * K * C))
  have hc : 0 < c := lt_min one_pos (div_pos hg (by positivity))
  refine ⟨c, hc, m₀, hm₀, fun movementParameter hconstant c₀ hc₀ t w hw hdata => ?_⟩
  let b₀ := min c₀ (9 / 10)
  have hb₀ : 0 < b₀ := lt_min hc₀ (by norm_num)
  have hwidth : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ b₀ ≤ w n := by
    filter_upwards [hdata, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁) (min_le_left ..)).trans hn.2.1
  have hgap : 4 * κ ≤ μ.val (pt2 0 1) := by
    obtain ⟨n, hn⟩ := hdata.exists
    linarith only [hn.2.2.1, abs_nonneg (deriv (slopeCost μ) (t n))]
  obtain ⟨w₁, lam₁, H₁, i₁, hp₁, hw₁, hH₁, hdata₁, hmass₁⟩ :=
    pow_obstruct_fallback F hexp hatom P hP μ hμ hC1 hκ heta hetaκ hgap (min_le_right c₀ (9 / 10))
  let m n := powMovement a movementParameter n
  let E n := powErrorScale μ n (t n) (w n)
  let S n := E n ≤ Real.sqrt (w n)
  let H n := K * min (E n) (Real.sqrt (w n))
  let lam n := d / (m n : ℝ)
  let start n r := powObstructStart (w n) (m n) r
  let pin n (q : ℕ) := powObstructLeft (n * t n) (w n) + (q : ℤ)
  let cost n k y ω := (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) k y ω).toReal
  let N n := powObstructSteps (w n) (m n)
  let R n := powObstructPins (w n)
  have hmove := pow_gain_eventually_movement_le (a := a) hc₀ movementParameter (by
    intro m hm
    rw [hm] at hconstant
    exact hm₀.trans hconstant.2)
  have hlam :=
    pow_obstruct_eventually_pin_slope hd (min_le_left eta (Real.sqrt g)) movementParameter
      (hmove.mono fun _ hn => hn.1)
  have hsize : ∀ᶠ n : ℕ in atTop, (1 ≤ m n ∧ 400 * (m n : ℝ) ≤ w n) ∧ 0 < w n ∧ w n ≤ n / 4 := by
    filter_upwards [hmove, hdata, hw.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 /
      4))]
      with n hmov hn hsmall
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.2.2.2.1; omega)
    have hm₁ : (1 : ℝ) ≤ m n := by exact_mod_cast hmov.1
    have hwm : 400 * (m n : ℝ) ≤ w n := hmov.2.trans hn.2.1
    exact ⟨⟨hmov.1, hwm⟩, by linarith only [hwm, hm₁],
      by linarith only [(div_le_iff₀ hn₀).mp hsmall]⟩
  obtain ⟨B, hB, hE⟩ := powTree_error_scale_ge μ
  have hEt : Tendsto E atTop atTop := by
    have ht := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hB
    apply tendsto_atTop_mono' _ _ ht
    filter_upwards [hdata, hsize] with n hn hs
    exact hE n (by have := hn.2.2.2.1; omega) (t n) (w n) hn.1 hs.2.1.le hs.2.2 (hdiff _)
  have hwtop : Tendsto w atTop atTop := tendsto_atTop_mono' _ hwidth
    ((tendsto_rpow_atTop hb₀).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hH := pow_obstruct_sqrt_ratio hK.le hwtop (hEt.eventually_ge_atTop 0)
  have hheight : ∀ᶠ n in atTop, 10 ≤ H n := by
    filter_upwards [hEt.eventually_ge_atTop (10 / K),
      (Real.tendsto_sqrt_atTop.comp hwtop).eventually_ge_atTop (10 / K)] with n h₁ h₂
    exact (div_le_iff₀' hK).mp (le_min h₁ h₂)
  have hint : ∀ᶠ n in atTop, (∀ k y, Integrable (cost n k y) P) ∧
      ∀ᵐ ω ∂P, ∀ k y : ℤ, ∃ z : ℝ,
        powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) k y ω = z := by
    filter_upwards [hdata, hlam] with n hn ⟨_, hl₀, hl₁⟩
    apply pow_obstruct_pin_integrable_and_finite F hexp (zero_atom_lt_bondCriticalProb_of_minWeight
      hatom) P hP μ hμ hκ hn.2.2.2.1
    rw [abs_of_nonneg hl₀]
    linarith only [hn.2.2.1, hl₁.trans hetaκ, hκ]
  obtain ⟨n₀, _, hsup⟩ := hsup c₀ hc₀
  have henvelope : ∀ᶠ n in atTop, S n →
      ∀ k : ℤ, |(k : ℝ)| ≤ w n / 8 →
        ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
          (∫ ω, V ω ∂P) ≤ C * E n ∧
          (∀ᵐ ω ∂P, ∀ y : ℤ, |(y : ℝ) - n * t n| ≤ w n / 8 → |cost n k y ω| ≤ V ω) := by
    filter_upwards [hdata, hsize, hlam, eventually_ge_atTop n₀] with n hn hs hl hlarge hS
    exact hsup n hlarge (t n) (w n) (lam n) hn.1 hn.2.1 hs.2.2 hn.2.2.1 hl.1
      (hl.2.2.trans hetaκ) hS
  have hpin (n : ℕ) {q : ℕ} (hmw : 400 * (m n : ℝ) ≤ w n) (hq : q < R n) :
      |(pin n q : ℝ) - n * t n| ≤ w n / 8 := by
    let l := powObstructLeft (n * t n) (w n)
    exact pow_obstruct_pin_bounds (n * t n) hmw
      (show l - (m n : ℤ) ≤ l + (q : ℤ) by omega)
      (show l + (q : ℤ) < l + (R n : ℤ) by omega)
  have hmass : ∀ᶠ n in atTop, S n → ∀ r < N n, ∀ q < R n,
      (3 / 4 : ℝ≥0∞) ≤ P {ω | |cost n (start n r) (pin n q) ω -
        cost n 0 (pin n q) ω| ≤ H n - 3} := by
    filter_upwards [henvelope, hsize, hheight, hint, hEt.eventually_ge_atTop 0]
      with n henv ⟨⟨hm, hmw⟩, hwpos, _⟩ hHn ⟨hi, _⟩ hE₀ hs r hr q hq
    have hk := (pow_obstruct_start_bounds hm hmw hr.le).1
    have hy := hpin n hmw hq
    obtain ⟨V, hVi, hV₀, hVμ, hV⟩ := henv hs (start n r) hk
    obtain ⟨W, hWi, hW₀, hWμ, hW⟩ := henv hs 0 (by rw [Int.cast_zero, abs_zero]; positivity)
    refine pow_obstruct_lag_mass P ((hi (start n r) (pin n q)).sub (hi 0 (pin n q))).aemeasurable
      (hVi.add hWi) ?_ ?_ hHn ?_
    · filter_upwards [hV₀, hW₀] with ω hv hw
      exact add_nonneg hv hw
    · filter_upwards [hV, hW] with ω hV hW
      exact (abs_sub _ _).trans (add_le_add (hV _ hy) (hW _ hy))
    · change (∫ ω, V ω + W ω ∂P) ≤ _
      rw [integral_add hVi hWi]
      have hHe : H n = K * E n := by simp only [H, min_eq_left hs]
      have hKmul := mul_nonneg (show 0 ≤ K - 16 * C by dsimp [K]; linarith) hE₀
      nlinarith only [hVμ, hWμ, hHe, hKmul, hHn]
  let Good n (rq : ℕ × ℕ) :=
    let i := start n rq.1
    let y := pin n rq.2
    (∫ ω, powHuber (H n) (cost n i y ω - cost n 0 y ω) ∂P) + g ≤
      ∫ ω, powHuber (H n) (cost n (i - (m n : ℤ)) (y - (m n : ℤ)) ω - cost n 0 y ω) ∂P
  let Valid n (rq : ℕ × ℕ) := S n → rq.1 < N n ∧ rq.2 < R n
  have hGood : ∀ᶠ n in atTop, ∀ rq, Valid n rq → S n → Good n rq := by
    apply pow_obstruct_eventually_all_of_selection
    · filter_upwards [hsize] with n ⟨⟨hm, hmw⟩, hwp, _⟩
      have hm₁ : (1 : ℝ) ≤ m n := by exact_mod_cast hm
      have hn := (div_pos hwp (by positivity : 0 < 128 * (m n : ℝ))).trans_le
        (pow_obstruct_steps_lower hm hmw)
      have hr := (div_pos hwp (by norm_num : (0 : ℝ) < 32)).trans_le
        (pow_obstruct_pins_lower (show 32 ≤ w n by linarith only [hmw, hm₁]))
      exact ⟨(0, 0), fun _ => ⟨by exact_mod_cast hn, by exact_mod_cast hr⟩⟩
    · intro rq hrq
      let T n := if S n then t n else 0
      let W n := if S n then w n else w₁ n
      let L n := if S n then lam n else lam₁ n
      let J n := if S n then H n else H₁ n
      let I n := if S n then start n (rq n).1 else i₁ n
      let Y n := if S n then pin n (rq n).2 else 0
      have hW : Tendsto (fun n => W n / n) atTop (𝓝 0) := by
        apply (hw.if' (p := S) hw₁).congr
        intro n
        by_cases hh : S n
        · simp only [W, ite_eq_left hh]
        · simp only [W, ite_eq_right hh]
      have hJ : Tendsto (fun n => J n / W n) atTop (𝓝 0) := by
        apply (hH.if' (p := S) hH₁).congr
        intro n
        by_cases hh : S n
        · simp only [J, W, ite_eq_left hh, H]
        · simp only [J, W, ite_eq_right hh]
      have hest := hgain movementParameter hconstant b₀ hb₀ T W L J I (fun _ => 0) Y hW hJ
      exact pow_obstruction_of_contactBound_of_predictableCopy_of_inputs_core_part1
        h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ κ a hκ eta g heta hetaκ hg m₀
        hm₀ hgain C hC hC1 hdiff hd hK movementParameter hconstant c₀ hc₀ t w hw hdata hb₀ hwidth
        hgap w₁ lam₁ H₁ i₁ hp₁ hw₁ hH₁ hdata₁ hmass₁ hmove hlam hsize B hB hE hEt hwtop hH hheight
        hint n₀ hsup henvelope hpin hmass rq hrq hW hJ hest
  filter_upwards [hsize, hdata, hlam, hheight, hint, henvelope, hGood, hEt.eventually_ge_atTop 0]
    with n ⟨⟨hm, hmw⟩, hwp, _⟩ hdata hlam hh ⟨hi, hfin⟩ hs hGain hE₀
  have hm₀ : 0 < (m n : ℝ) := by exact_mod_cast hm
  by_cases hS : S n
  · have hlamMove : lam n * (m n : ℝ) ≤ d := by
      change d / (m n : ℝ) * (m n : ℝ) ≤ d
      rw [div_mul_cancel₀ _ hm₀.ne']
    have h := pow_obstruct_pointwise hdata.2.2.2.1 hm hmw (by linarith only [hh])
      hC.le hE₀ hlam.2.1 hlamMove hdg hi hfin (hs hS) (fun r hr q hq => hGain (r, q) (fun _ => ⟨hr,
        hq⟩) hS)
    have hHe : H n = K * E n := by simp only [H, min_eq_left hS]
    rw [hHe] at h
    change c * w n / (m n : ℝ) ≤ (E n) ^ 2
    have hp : 0 < 1408 * K * C := by positivity
    have h₁ := (le_div_iff₀ hp).mp (min_le_right (1 : ℝ) (g / (1408 * K * C)))
    apply (div_le_iff₀ hm₀).mpr
    apply le_of_mul_le_mul_right _ hp
    have h₂ := mul_le_mul_of_nonneg_right h₁ hwp.le
    nlinarith only [h, h₂]
  · exact pow_obstruct_large_energy (min_le_left _ _) hc.le hwp.le
      (by exact_mod_cast hm) (le_of_not_ge hS)

theorem pow_obstruction_of_contactBound_of_predictableCopy_of_inputs
    (h_pow_pin_gain_of_contactBound_of_predictableCopy : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ a : ℝ) (_hκ : 0 < κ)
      (_ha : (0 < a ∧ a < 1) ∨ a = 200)
      (_hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∀ h : ℝ, 1 ≤ h →
            (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
              ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
      (_hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
        ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P),
      ∃ eta c : ℝ, 0 < eta ∧ eta ≤ κ ∧ 0 < c ∧
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
        (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
        ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w lam H : ℕ → ℝ) (i j y₀ : ℕ → ℤ),
        Tendsto (fun n => w n / n) atTop (𝓝 0) →
        Tendsto (fun n => H n / w n) atTop (𝓝 0) →
        (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
          |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧
          |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
          w n / 100 ≤ (j n : ℝ) - i n ∧ |(y₀ n : ℝ) - n * t n| ≤ w n / 8 ∧
          (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ eta ∧
          10 ≤ H n ∧ PowSlowWindow n (t n) (w n) μ) →
        (∀ᶠ n in atTop,
          let D := fun ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (i n) (y₀ n)
            ω).toReal -
            (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (j n) (y₀ n) ω).toReal
          (3 / 4 : ℝ≥0∞) ≤ P {ω | |D ω| ≤ H n - 3}) →
        ∀ᶠ n in atTop,
          let m := (powMovement a movementParameter n : ℤ)
          let cost := fun k y ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) k y
            ω).toReal
          (∫ ω, powHuber (H n) (cost (i n - m) (y₀ n - m) ω - cost (j n) (y₀ n) ω) ∂P) ≥
            (∫ ω, powHuber (H n) (cost (i n) (y₀ n) ω - cost (j n) (y₀ n) ω) ∂P) + c)
    (h_pow_pin_sup_of_atom_lt_half : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ : ℝ) (_hκ : 0 < κ),
      ∃ C : ℝ, 0 < C ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∀ t w lam : ℝ, |t| ≤ 3 / 2 →
        (n : ℝ) ^ c₀ ≤ w → w ≤ n / 4 →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ →
        (Real.log n) ^ (-4 : ℝ) ≤ lam → lam ≤ κ →
        powErrorScale μ n t w ≤ Real.sqrt w →
        ∀ k : ℤ, |(k : ℝ)| ≤ w / 8 →
        ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
          (∫ ω, V ω ∂P) ≤ C * powErrorScale μ n t w ∧
          (∀ᵐ ω ∂P, ∀ a : ℤ, |(a : ℝ) - n * t| ≤ w / 8 →
            |(powPinCost μ n t (deriv (slopeCost μ) t) lam k a ω).toReal| ≤ V ω))
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ a : ℝ) (hκ : 0 < κ)
    (ha : (0 < a ∧ a < 1) ∨ a = 200)
    (hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
    (hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P)
    :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
      (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
      ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w : ℕ → ℝ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧ PowSlowWindow n (t n) (w n) μ) →
      ∀ᶠ n in atTop,
        c * w n / (powMovement a movementParameter n : ℝ) ≤ powErrorScale μ n (t n) (w n) ^ 2 :=
  pow_obstruction_of_contactBound_of_predictableCopy_of_inputs_core
    h_pow_pin_gain_of_contactBound_of_predictableCopy h_pow_pin_sup_of_atom_lt_half
    h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ κ a hκ ha hcontact hcopy

end FPPLattice
