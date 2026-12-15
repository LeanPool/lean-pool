/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.IntWindow
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import Mathlib.Algebra.Order.Round

/-! Local variance tests and the upper envelope comparison (pl:2128–2147, 2201–2217). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Local variance tests under (U), given the INT engine and the window estimates. -/
theorem int_local_variance_tests_of_useful_of_inputs
    (h_int_local_variance_tests_of_inputs :
      ∀ {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
      (_h_int_measure_windowed_cheap_crossing : ∀
        (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
        (h : ℚ) (_hh : 0 < h) (η : ℝ) (_hη : 0 < η)
        (_hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)),
        ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ j in atTop,
          let m := intDuration h (n j)
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          ∃ hw : 0 < w, ∀ a i v : ℤ,
            |v - i - round ((m : ℝ) * t j)| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ (t j) (symmSecant μ (t j) (w / n j)) w hw
              a (a + m) (intSpace (t j) w hw a i) R (-(η / 4) * q) {i} {v})
      )
      (_h_int_measure_windowed_caps : ∀
        (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (K : ℝ) (_hK : 1 ≤ K),
        ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
          ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
            ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
            envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
            let q := scaleR μ n t
            let w := q ^ 2
            let b := symmSecant μ t (w / n)
            ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
              D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
              (|intSpace t w hw (a + m) v - s| ≤ 1 →
                ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
                  {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
              (|intSpace t w hw a u - s| ≤ 1 →
                ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
                  {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4}))
      )
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (_hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
        envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
          j))
      (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
      (h : ℚ) (_hh : 0 < h) (η : ℝ) (_hη : 0 < η)
      (_hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η))
      (M : ℝ) (_hM : 0 < M),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∃ R p : ℝ, 0 < R ∧ 0 < p ∧
          ∀ᶠ j in atTop, ∀ a i : ℤ,
            let N := L * n j
            let Q := envelopeB μ (1 / 10) 1 N (t j)
            ∃ w : ℝ, ∃ hw : 0 < w,
              (N : ℝ) * secondDiff μ (t j) (w / N) = Q ∧
              ENNReal.ofReal p ≤ P (intLocalTest μ (t j)
                (symmSecant μ (t j) (w / N)) Q w M R hw a (a + N) i))
    (h_cheap_crossing :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
      (h : ℚ) (_hh : 0 < h) (η : ℝ) (_hη : 0 < η)
      (_hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)),
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ j in atTop,
            let m := intDuration h (n j)
            let q := scaleR μ (n j) (t j)
            let w := q ^ 2
            ∃ hw : 0 < w, ∀ a i v : ℤ,
              |v - i - round ((m : ℝ) * t j)| ≤ 1 →
              ENNReal.ofReal p ≤ P (intWindowLinks μ (t j) (symmSecant μ (t j) (w / n j)) w hw
                a (a + m) (intSpace (t j) w hw a i) R (-(η / 4) * q) {i} {v}))
    (h_caps :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K : ℝ) (_hK : 1 ≤ K),
      ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
            ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
              ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
              envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
              let q := scaleR μ n t
              let w := q ^ 2
              let b := symmSecant μ t (w / n)
              ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
                D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
                (|intSpace t w hw (a + m) v - s| ≤ 1 →
                  ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
                    {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
                (|intSpace t w hw a u - s| ≤ 1 →
                  ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
                    {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4})))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j))
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
    (h : ℚ) (hh : 0 < h) (η : ℝ) (hη : 0 < η)
    (hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η))
    (M : ℝ) (hM : 0 < M) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧
        ∀ᶠ j in atTop, ∀ a i : ℤ,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          ∃ w : ℝ, ∃ hw : 0 < w,
            (N : ℝ) * secondDiff μ (t j) (w / N) = Q ∧
            ENNReal.ofReal p ≤ P (intLocalTest μ (t j)
              (symmSecant μ (t j) (w / N)) Q w M R hw a (a + N) i) := by
  exact h_int_local_variance_tests_of_inputs (Adm := @UsefulLaw)
    h_cheap_crossing h_caps
    F hexp hU P hP μ hμ n t hn ht hplateau hnear h hh η hη hcheap M hM

/-- The upper envelope comparison under (U), given the INT engine and its inputs. -/
theorem int_envelope_le_scaleR_of_useful_of_inputs
    (h_int_envelope_le_scaleR_of_inputs :
      ∀ {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
      (_h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half :
        ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
          (_hρ' : ρ < 1 / 2),
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x)))
      (_h_secondDiff_le_rpow_of_atom_lt_half :
        ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
            secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
      (_h_int_cheap_subseq_of_envelope_le :
        ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K)
          (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
          (_hcmp : ∀ᶠ j in atTop,
            envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)),
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧
            ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η))
      (_h_int_measure_good_cuts :
        ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
          (_hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
            envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n
              j) (t j))
          (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)),
          ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
            ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
              ∀ᶠ j in atTop,
                let N := L * n j
                let Q := envelopeB μ (1 / 10) 1 N (t j)
                let w := scWidth μ N (t j) Q
                ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
                  P (intGoodCuts μ (t j) (symmSecant μ (t j) (w / N)) Q w M A hw N k))
      (_h_int_local_variance_tests :
        ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
          (_hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
            envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n
              j) (t j))
          (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
          (h : ℚ) (_hh : 0 < h) (η : ℝ) (_hη : 0 < η)
          (_hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η))
          (M : ℝ) (_hM : 0 < M),
          ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
            ∃ R p : ℝ, 0 < R ∧ 0 < p ∧
              ∀ᶠ j in atTop, ∀ a i : ℤ,
                let N := L * n j
                let Q := envelopeB μ (1 / 10) 1 N (t j)
                ∃ w : ℝ, ∃ hw : 0 < w,
                  (N : ℝ) * secondDiff μ (t j) (w / N) = Q ∧
                  ENNReal.ofReal p ≤ P (intLocalTest μ (t j)
                    (symmSecant μ (t j) (w / N)) Q w M R hw a (a + N) i))
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
        envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t)
    (h_tail :
      ∀ (F : Measure ℝ≥0)
         [IsProbabilityMeasure F]
         (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
         (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
         (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
         (_hρ' : ρ < 1 / 2),
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x)))
    (h_secondDiff :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
         (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
         (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
         (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
         (_hε' : ε < 1 / 2),
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
            secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_cheap_subseq :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (_hcmp : ∀ᶠ j in atTop,
        envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧
            ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η))
    (h_good_cuts :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (_hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
        envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
          j))
      (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)),
      ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
            ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
              ∀ᶠ j in atTop,
                let N := L * n j
                let Q := envelopeB μ (1 / 10) 1 N (t j)
                let w := scWidth μ N (t j) Q
                ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
                  P (intGoodCuts μ (t j) (symmSecant μ (t j) (w / N)) Q w M A hw N k))
    (h_local_tests :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (_hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
        envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
          j))
      (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
      (h : ℚ) (_hh : 0 < h) (η : ℝ) (_hη : 0 < η)
      (_hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η))
      (M : ℝ) (_hM : 0 < M),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
            ∃ R p : ℝ, 0 < R ∧ 0 < p ∧
              ∀ᶠ j in atTop, ∀ a i : ℤ,
                let N := L * n j
                let Q := envelopeB μ (1 / 10) 1 N (t j)
                ∃ w : ℝ, ∃ hw : 0 < w,
                  (N : ℝ) * secondDiff μ (t j) (w / N) = Q ∧
                  ENNReal.ofReal p ≤ P (intLocalTest μ (t j)
                    (symmSecant μ (t j) (w / N)) Q w M R hw a (a + N) i))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤
        C * scaleR μ s t := by
  exact h_int_envelope_le_scaleR_of_inputs (Adm := @UsefulLaw)
    h_tail h_secondDiff h_cheap_subseq h_good_cuts h_local_tests
    F hexp hU P hP μ hμ

end FPPCurvature
