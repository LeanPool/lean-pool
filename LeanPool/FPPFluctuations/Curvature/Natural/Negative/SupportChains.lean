/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.IntChain.Event
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Support
import LeanPool.FPPFluctuations.Curvature.Natural.Inputs.Upper
import LeanPool.FPPFluctuations.Lattice.IntChain
import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete
import LeanPool.FPPFluctuations.Lattice.IntLimitGeom
import LeanPool.FPPFluctuations.Lattice.IntSupport
import LeanPool.FPPFluctuations.Lattice.IntSupportJoin

/-! Supporting slopes and low-cost chains under (U). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Conditional (U)-twin of `FPPLattice.int_support_point_connection`
(`Lattice/IntSupportJoin/Finishing.lean`).
-/
theorem int_support_point_connection_of_useful_of_inputs
    (h_int_free_connect_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1
              n t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (h : {h : ℚ // 0 < h}) (E : intEpiSpace)
    (hE : E ∈ (L h : Measure intEpiSpace).support)
    (x y z : ℝ) (hreach : intEpiReach E x y z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℚ, 0 < τ ∧ ∃ p : ℝ, 0 < p ∧
      ∀ᶠ j in atTop, ∀ a i : ℤ,
        let m := intDuration (h.val + 2 * τ) (n j)
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let b := symmSecant μ (t j) (w / n j)
        let u := vtx a i
        let v := vtx (a + m) (i + round ((m : ℝ) * t j + (y - x) * w))
        ENNReal.ofReal p ≤ P {ω | intFreeCost μ (t j) b q (hq j) ω u v ≤ z + ε} := by
  exact int_support_point_connection_of_inputs (Adm := @UsefulLaw)
    @h_int_free_connect_of_useful (fun F _ P _ => int_limit_epi_symmetries F P)
    (fun F _ P _ => int_tendsto_translated_strip_law F P) F hexp
    hU P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim h E hE x y z hreach ε hε

/-- Conditional (U)-twin of `FPPLattice.int_limit_supporting_slope`
(`Lattice/IntSupport/Finishing.lean`).
-/
theorem int_limit_supporting_slope_of_useful_of_inputs
    (h_int_free_connect_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1
              n t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_limit_point_upper_tail_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (K : ℝ) (_hK : 1 ≤ K)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
        (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
        (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))),
        ∃ C : ℝ, 0 < C ∧ ∀ h : {h : ℚ // 0 < h}, ∀ d : ℝ, |d| ≤ (h.val : ℝ) →
          ∀ u : ℝ, 1 ≤ u →
            1 - ENNReal.ofReal (Real.exp (-u)) ≤
              (L h : Measure intEpiSpace)
                {E | intEpiReach E 0 d ((h.val : ℝ) +
                  C * u ^ 2 * (intTimeFactor (h.val : ℝ) + Real.sqrt |d|))})
    (h_int_pair_tail_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤
            q ^ 2 →
          ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          ∀ v : ℝ, 1 ≤ v →
            P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
                Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (hneg : intNoNegative P μ n t)
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) :
    ∃ γ : ℝ, |γ| ≤ 1 ∧ ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z := by
  exact int_limit_supporting_slope_of_inputs (Adm := @UsefulLaw)
    (@int_support_point_connection_of_useful_of_inputs h_int_free_connect_of_useful)
    @h_int_limit_point_upper_tail_of_useful @h_int_pair_tail_of_useful F hexp hU P hP μ hμ K hK n t
    hn ht hq hcmp hneg L Ldisc hmap hlim

/-- Conditional (U)-twin of `FPPLattice.int_discrete_low_cost_chains`
(`Lattice/IntChainDiscrete/Finishing.lean`).
-/
theorem int_discrete_low_cost_chains_of_useful_of_inputs
    (h_int_pair_tail_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤
            q ^ 2 →
          ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          ∀ v : ℝ, 1 ≤ v →
            P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
                Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_int_cell_deficit_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (h_int_strip_compare_on_window_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
        (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
        (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
        Tendsto (fun j =>
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let hw := sq_pos_of_pos (hq j)
          let b := a j + (m j : ℤ)
          P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
            |intSpace (t j) w hw b v| ≤ B ∧
            (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
              stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (γ : ℝ) (hγ : |γ| ≤ 1) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Even k →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ l in atTop,
        let q := scaleR μ (n l) (t l)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq l)
        let b := symmSecant μ (t l) (w / n l)
        ENNReal.ofReal (3 / 4 : ℝ) ≤ P {ω |
          ∃ (u : Fin (k + 1) → ℤ) (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
            let x := fun i : Fin (k + 1) => intSpace (t l) w hw ((i : ℕ) * n l) (u i)
            u 0 = 0 ∧ u (Fin.last k) = round ((k : ℝ) * n l * t l) ∧
            a 0 = 0 ∧ intEpiChainInCells a x ∧ intVariation a ≤ D * k ∧
            (∀ i, |z i| ≤ B ∧ intEpiReach
              (intGridEpi μ (t l) b q w (hq l) hw ((i : ℕ) * n l)
                (((i : ℕ) + 1) * n l) ω)
              (x i.castSucc) (x i.succ) (z i + γ * (x i.succ - x i.castSucc))) ∧
            ∑ i : Fin k, z i ≤ A * Real.sqrt k} := by
  exact int_discrete_low_cost_chains_of_inputs (Adm := @UsefulLaw)
    @assumptionW_input_of_useful @h_int_pair_tail_of_useful @h_int_cell_deficit_of_useful
    @h_int_strip_compare_on_window_of_useful F hexp hU P hP μ hμ n t hn ht hq K hK hcmp γ hγ

/-- Conditional (U)-twin of `FPPLattice.int_limit_low_cost_chains`
(`Lattice/IntChain/Finishing.lean`).
-/
theorem int_limit_low_cost_chains_of_useful_of_inputs
    (h_int_pair_tail_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤
            q ^ 2 →
          ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          ∀ v : ℝ, 1 ≤ v →
            P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
                Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_int_cell_deficit_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (h_int_strip_compare_on_window_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
        (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
        (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
        Tendsto (fun j =>
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let hw := sq_pos_of_pos (hq j)
          let b := a j + (m j : ℤ)
          P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
            |intSpace (t j) w hw b v| ≤ B ∧
            (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
              stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L)) (γ : ℝ) (hγ : |γ| ≤ 1)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Even k →
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        Measure.pi (fun _ : Fin k => (L : Measure intEpiSpace)) (intEpiChainEvent k γ A D) := by
  exact int_limit_low_cost_chains_of_inputs (Adm := @UsefulLaw)
    (@int_discrete_low_cost_chains_of_useful_of_inputs h_int_pair_tail_of_useful
      h_int_cell_deficit_of_useful h_int_strip_compare_on_window_of_useful)
    (fun F _ P _ => int_tendsto_translated_strip_law F P) @int_gridEpi_joint_law F hexp hU P hP μ hμ
    K hK n t hn ht hq
    hcmp L Ldisc hmap hlim γ hγ hsupport

end FPPCurvature
