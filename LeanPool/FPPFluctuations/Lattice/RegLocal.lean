/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegLocal.Defs
public import LeanPool.FPPFluctuations.Lattice.RegLocal.Point
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.RegLocal.Connection
import LeanPool.FPPFluctuations.Lattice.RegLocal.Norm
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The uniform local test and the strict cheap-witness bound

The exceptions consist of one initial connection, a terminal connection per endpoint cell,
and one prescribed pair per endpoint cell. The mesh is half-open and the rounded anchors are
defined for every integer cell index.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private noncomputable def regLocalPairTest (μ : PtNorm 1) (t q C v : ℝ) (m : ℕ)
    (x y : Vertex 1) : Set (Config 1) :=
  {ω | let r := ((y.1 : ℝ) - (x.1 : ℝ)) / m
    0 < r ∧ r ≤ 10 ∧ |(y.2 0 : ℝ) - (x.2 0 : ℝ)| ≤ 2 * m * r ∧
    C * v ^ 2 * (r ^ (1 / 10 : ℝ) + Real.sqrt (|regTransverse t x y| / q ^ 2)) * q <
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)|}

private theorem regLocal_exception_bound (P : Measure (Config 1)) (S : Finset (ℤ × ℤ))
    (E : Set (Config 1)) (F G : ℤ × ℤ → Set (Config 1))
    {C v : ℝ} (hC : 0 ≤ C)
    (hE : P E ≤ ENNReal.ofReal (C * Real.exp (-v)))
    (hF : ∀ i ∈ S, P (F i) ≤ ENNReal.ofReal (C * Real.exp (-v)))
    (hG : ∀ i ∈ S, P (G i) ≤ ENNReal.ofReal (Real.exp (-v))) :
    P (E ∪ ⋃ i ∈ S, F i ∪ G i) ≤
      ENNReal.ofReal ((C + (S.card : ℝ) * (C + 1)) * Real.exp (-v)) := by
  have hs : P (⋃ i ∈ S, F i ∪ G i) ≤
      ∑ _i ∈ S, (ENNReal.ofReal (C * Real.exp (-v)) + ENNReal.ofReal (Real.exp (-v))) := by
    refine (measure_biUnion_finset_le S _).trans (Finset.sum_le_sum ?_)
    intro i hi
    exact (measure_union_le _ _).trans (add_le_add (hF i hi) (hG i hi))
  refine (measure_union_le _ _).trans ((add_le_add hE hs).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C * Real.exp (-v))
    (Real.exp_nonneg _), Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

private theorem regLocal_error_size {D C K r z : ℝ} (hD : 1 ≤ D)
    (hC : 0 < C) (hK : 0 < K) (hr : 0 < r) (hr' : r ≤ 4) (hz : z ≤ D + 2) :
    let v := D ^ (1 / 10 : ℝ)
    C * v ^ 2 * (r ^ (1 / 10 : ℝ) + Real.sqrt z) + 2 * K * v ^ 2 ≤
      (6 * C + 2 * K) * D ^ (7 / 10 : ℝ) := by
  intro v
  have hD₀ : 0 < D := by linarith
  have hs : Real.sqrt z ≤ 2 * Real.sqrt D := by
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hD₀.le]
    linarith
  have hp : r ^ (1 / 10 : ℝ) ≤ 4 := by
    refine (Real.rpow_le_rpow hr.le hr' (by norm_num)).trans ?_
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
        (show (1 / 10 : ℝ) ≤ 1 by norm_num))
  have hs₁ : 1 ≤ Real.sqrt D := (Real.sqrt_le_sqrt hD).trans_eq' Real.sqrt_one
  have hv : v ^ 2 * Real.sqrt D = D ^ (7 / 10 : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast (D ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hD₀.le, Real.sqrt_eq_rpow,
      ← Real.rpow_add hD₀]
    norm_num
  have ha : r ^ (1 / 10 : ℝ) + Real.sqrt z ≤ 6 * Real.sqrt D := by linarith
  rw [← hv]
  calc _ ≤ C * v ^ 2 * (6 * Real.sqrt D) + 2 * K * v ^ 2 * Real.sqrt D := by
          exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
            (le_mul_of_one_le_right (by positivity) hs₁)
    _ = _ := by ring

private theorem regLocal_large_D {K B : ℝ} (hB : 0 < B) :
    ∃ D₀ : ℝ, 16 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      K * D ^ (7 / 10 : ℝ) ≤ D ^ (4 / 5 : ℝ) / 2 ∧
      21 * D ^ (4 / 5 : ℝ) ≤ B * D ∧ D ≤ Real.exp (D ^ (1 / 10 : ℝ) / 2) := by
  have hpow := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have hdecay := (isLittleO_rpow_exp_pos_mul_atTop 10
    (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto hpow
  have hlim := hdecay.eventuallyLE
  have hpow' := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((hpow.eventually_ge_atTop (2 * K)).and
      ((hpow'.eventually_ge_atTop (21 / B)).and hlim))
  refine ⟨max 16 M, le_max_left _ _, fun D hD => ?_⟩
  have hDpos : 0 < D := by linarith [le_max_left 16 M]
  obtain ⟨h₁, h₂, h₃⟩ := hM D ((le_max_right _ _).trans hD)
  have ha : D ^ (7 / 10 : ℝ) * D ^ (1 / 10 : ℝ) = D ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add hDpos]
    norm_num
  have hb : D ^ (4 / 5 : ℝ) * D ^ (1 / 5 : ℝ) = D := by
    rw [← Real.rpow_add hDpos]
    norm_num
  have he : (D ^ (1 / 10 : ℝ)) ^ (10 : ℝ) = D := by
    rw [← Real.rpow_mul hDpos.le]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hDpos.le (7 / 10 : ℝ))
    rw [ha] at this
    linarith
  · have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hB).1 h₂)
      (Real.rpow_nonneg hDpos.le (4 / 5 : ℝ))
    calc 21 * D ^ (4 / 5 : ℝ) ≤ D ^ (4 / 5 : ℝ) * (D ^ (1 / 5 : ℝ) * B) := by linarith only [this]
      _ = _ := by rw [← mul_assoc, hb, mul_comm]
  · change ‖(D ^ (1 / 10 : ℝ)) ^ (10 : ℝ)‖ ≤ ‖Real.exp (1 / 2 * D ^ (1 / 10 : ℝ))‖ at h₃
    rw [he, Real.norm_of_nonneg hDpos.le, Real.norm_of_nonneg (Real.exp_nonneg _),
      one_div, ← div_eq_inv_mul] at h₃
    exact h₃

private theorem regLocal_anchor_span {μ : PtNorm 1} {t D w : ℝ} {m : ℕ}
    (hw' : w ≤ 1 / 4) (hD : 1 ≤ D) {a b x y : Vertex 1}
    (hr : |(y.1 : ℝ) - (x.1 : ℝ)| ≤ m)
    (hx : |((x.1 : ℝ) - (a.1 : ℝ)) - m| ≤ w * m)
    (hy : |((b.1 : ℝ) - (y.1 : ℝ)) - m| ≤ w * m)
    (hax : |regTransverse t a x| ≤ w * scaleR μ m t ^ 2)
    (hyb : |regTransverse t y b| ≤ w * scaleR μ m t ^ 2)
    (hxy : |regTransverse t x y| ≤ (D + 1) * scaleR μ m t ^ 2) :
    (m : ℝ) / 2 ≤ (b.1 : ℝ) - (a.1 : ℝ) ∧ (b.1 : ℝ) - (a.1 : ℝ) ≤ 4 * (m : ℝ) ∧
    |regTransverse t a b| ≤ (D + 2) * scaleR μ m t ^ 2 ∧
    (D * scaleR μ m t ^ 2 ≤ |regTransverse t x y| →
      D / 2 * scaleR μ m t ^ 2 ≤ |regTransverse t a b|) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hwM := mul_le_mul_of_nonneg_right hw' hm
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  refine ⟨by linarith, by linarith, ?_, fun hfar => ?_⟩
  · have h₁ := abs_add_le (regTransverse t a x) (regTransverse t x b)
    have h₂ := abs_add_le (regTransverse t x y) (regTransverse t y b)
    rw [← regLocal_transverse_add t a x b] at h₁
    rw [← regLocal_transverse_add t x y b] at h₂
    have hwQ := mul_le_mul_of_nonneg_right hw' (sq_nonneg (scaleR μ m t))
    linarith only [h₁, h₂, hax, hyb, hxy, hwQ, sq_nonneg (scaleR μ m t)]
  · have hd := mul_le_mul_of_nonneg_right hD (sq_nonneg (scaleR μ m t))
    have hsplit : regTransverse t x y =
        regTransverse t a b - regTransverse t a x - regTransverse t y b := by
      rw [regLocal_transverse_add t a x b, regLocal_transverse_add t x y b]
      ring
    have h := abs_add_le (regTransverse t a b - regTransverse t a x) (-regTransverse t y b)
    rw [← sub_eq_add_neg, abs_neg] at h
    have h' := abs_add_le (regTransverse t a b) (-regTransverse t a x)
    rw [← sub_eq_add_neg, abs_neg] at h'
    have hwQ := mul_le_mul_of_nonneg_right hw' (sq_nonneg (scaleR μ m t))
    rw [hsplit] at hfar
    linarith only [hfar, h, h', hax, hyb, hwQ, hd]

private theorem regLocal_triangle (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    (u x y v : Vertex 1) :
    (passageTime ω u v : ℝ) - regLinear μ t b u v ≤
      ((passageTime ω u x : ℝ) - regLinear μ t b u x) +
      ((passageTime ω x y : ℝ) - regLinear μ t b x y) +
      ((passageTime ω y v : ℝ) - regLinear μ t b y v) := by
  have h₁ : (passageTime ω u v : ℝ) ≤ (passageTime ω u x : ℝ) + (passageTime ω x v : ℝ) := by
    exact_mod_cast passageTime_triangle ω u x v
  have h₂ : (passageTime ω x v : ℝ) ≤ (passageTime ω x y : ℝ) + (passageTime ω y v : ℝ) := by
    exact_mod_cast passageTime_triangle ω x y v
  rw [regLocal_linear_add μ t b u x v, regLocal_linear_add μ t b x y v]
  linarith

private theorem reg_local_cutoff {D U G H : ℝ}
    (hDpos : 0 < D) (hU : 0 < U) (hG : 0 < G) (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * (D + 2) * ε ≤ U ∧ 2 * (D + 2) * ε ≤ 1 ∧ H * ε ≤ G := by
  let ε := min (U / (2 * (D + 2))) (min (1 / (2 * (D + 2))) (G / H))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεU : 2 * (D + 2) * ε ≤ U := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hε₁ : 2 * (D + 2) * ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hεG : H * ε ≤ G := by
    rw [mul_comm]
    exact (le_div_iff₀ hH).1 ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨ε, hε, hεU, hε₁, hεG⟩

/-- The statement assumed as `h_reg_scaleR_bounds_wide_chart` in
`reg_measure_local_test_le_of_atom_lt_half_of_inputs`. -/
private abbrev RegScaleRBoundsWideChartInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ)

/-- The statement assumed as `h_reg_passageTime_scaleR_bounds_wide_chart` in
`reg_measure_local_test_le_of_atom_lt_half_of_inputs`. -/
private abbrev RegPassageTimeScaleRBoundsWideChartInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
      AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
      (∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * scaleR μ n t <
            |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      ENNReal.ofReal c ≤
        P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
            n * slopeCost μ t - c * scaleR μ n t}

/-- The statement assumed as `h_reg_tangent_connection_of_atom_lt_half` in
`reg_measure_local_test_le_of_atom_lt_half_of_inputs`. -/
private abbrev RegTangentConnectionOfAtomLtHalfInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let q := scaleR μ m t
          P {ω | ∃ y : Vertex 1,
            |((y.1 : ℝ) - (x.1 : ℝ)) - a * (m : ℝ)| ≤ θ * a * m ∧
            |regTransverse t x y| ≤ θ * a * q ^ 2 ∧
            C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
              (passageTime ω x y : ℝ) - regLinear μ t (deriv (slopeCost μ) t) x y} ≤
          ENNReal.ofReal (C * Real.exp (-v))

/-- The statement assumed as `h_reg_tangent_and_scale_powers_of_atom_lt_half` in
`reg_measure_local_test_le_of_atom_lt_half_of_inputs`. -/
private abbrev RegTangentAndScalePowersOfAtomLtHalfInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ P₀ β₀ β₁ c C u₀ : ℝ,
      1 < p₀ ∧ p₀ ≤ P₀ ∧ 0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 1 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          let b := deriv (slopeCost μ) t
          c * secondDiff μ t u ≤ regTangent μ t b u ∧
          regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
          regTangent μ t b (-u) ≤ 2 * secondDiff μ t u) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ P₀ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t)

/-- The conclusion of `reg_measure_local_test_le_of_atom_lt_half_of_inputs`. -/
private abbrev RegMeasureLocalTestLeOfAtomLtHalfOfInputsConclusion
    (P : Measure (Config 1)) (μ : PtNorm 1) : Prop :=
    ∃ θ A c α D₀ : ℝ, 0 < θ ∧ 0 < A ∧ 0 < c ∧ 0 < α ∧ 1 ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ c₀ : ℤ × ℤ,
          let a := D ^ (4 / 5 : ℝ)
          let q := scaleR μ m t
          let b := deriv (slopeCost μ) t
          P {ω | ∃ x y : Vertex 1, regInCell m μ t θ c₀ x ∧
            |(y.1 : ℝ) - (x.1 : ℝ)| ≤ m ∧
            |regTransverse t x y| ≤ (D + 1) * q ^ 2 ∧
            let cost := (passageTime ω x y : ℝ) - regLinear μ t b x y
            (cost < -(a / 2) * q ∨
              ((D * q ^ 2 ≤ |regTransverse t x y| ∨ (y.1 : ℝ) - (x.1 : ℝ) = -(m : ℝ)) ∧
                cost < 20 * a * q))} ≤
            ENNReal.ofReal (A * Real.exp (-(c * D ^ α)))

/-- The proof of `reg_measure_local_test_le_of_atom_lt_half_of_inputs`, stated with names for its
long hypotheses and its conclusion. -/
private theorem reg_measure_local_test_le_of_atom_lt_half_of_inputs_core
    (h_reg_scaleR_bounds_wide_chart : RegScaleRBoundsWideChartInput)
    (h_reg_passageTime_scaleR_bounds_wide_chart : RegPassageTimeScaleRBoundsWideChartInput)
    (h_reg_tangent_connection_of_atom_lt_half : RegTangentConnectionOfAtomLtHalfInput)
    (h_reg_tangent_and_scale_powers_of_atom_lt_half : RegTangentAndScalePowersOfAtomLtHalfInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    RegMeasureLocalTestLeOfAtomLtHalfOfInputsConclusion P μ := by
  unfold RegMeasureLocalTestLeOfAtomLtHalfOfInputsConclusion
  obtain ⟨c, C, ξ, hc, _, hξ, _, hscale⟩ := h_reg_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  obtain ⟨Cp, hCp, hpoint⟩ := reg_measure_point_test_of_atom_lt_half_of_inputs
    h_reg_scaleR_bounds_wide_chart h_reg_passageTime_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  obtain ⟨w, K, hw, hw', hK, hconn₀⟩ :=
    h_reg_tangent_connection_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨Nc, hNc, hconn⟩ := hconn₀ 1 one_pos le_rfl
  obtain ⟨p, _, _, _, k, _, U, hp, _, _, _, _, hk, _, hU, htangent⟩ :=
    h_reg_tangent_and_scale_powers_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨G, hG, hslope⟩ := regLocal_slope_lower F P hP μ hμ
  let J := μ.val (pt2 0 1)
  have hJ : 0 ≤ J := apply_nonneg _ _
  let θ := w / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨B, hB, hcards⟩ := regLocal_card_cells hθ
  obtain ⟨D₀, hD₀, hlarge⟩ := regLocal_large_D
    (K := 6 * Cp + 2 * K) (show 0 < k ^ 2 / 16 by positivity)
  refine ⟨θ, K + B * (K + 1), 1 / 2, 1 / 10, D₀, hθ, by positivity, by norm_num,
    by norm_num, by linarith, fun D hD => ?_⟩
  have hD₁₆ : 16 ≤ D := hD₀.trans hD
  have hD₁ : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  let a := D ^ (4 / 5 : ℝ)
  let v := D ^ (1 / 10 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hDpos _
  have hv : 1 ≤ v := Real.one_le_rpow hD₁ (by norm_num)
  let H := J * (D + 1) + 20 * a
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨ε, hε, hεU, hε₁, hεG⟩ := reg_local_cutoff hDpos hU hG hH
  have hsc (t : ℝ) (ht : |t| ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
      c * (m : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ m t ∧ scaleR μ m t ≤ C * (m : ℝ) ^ (1 / 2 - ξ : ℝ) :=
    (hscale t (ht.trans (by norm_num)) 1 m le_rfl (by exact_mod_cast hm)).2.2
  obtain ⟨Ns, hNs, hsmall⟩ := regLocal_scale_eventually μ hc hξ hsc (B := 2 / w) hε
  let N := max Ns (max Nc ⌈2 / w⌉₊)
  refine ⟨N, hNs.trans (le_max_left _ _), ?_⟩
  intro m hm t ht c₀ a' q b
  have hmS : Ns ≤ m := (le_max_left _ _).trans hm
  have hmC' : Nc ≤ m := by dsimp [N] at hm; omega
  have hmW : 2 / w ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈2 / w⌉₊ ≤ m by dsimp [N] at hm; omega))
  have hm₂ : 2 ≤ m := hNs.trans hmS
  have hmr : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hq, hqW, hqM, hqM'⟩ := hsmall m hmS t ht
  change 0 < q at hq
  have hwq : q ^ 2 * θ + 1 ≤ w * q ^ 2 := by
    have hh := (div_le_iff₀ hw).1 hqW
    dsimp [θ]
    nlinarith only [hh]
  have hwm : (m : ℝ) * θ + 1 ≤ w * m := by
    have hh := (div_le_iff₀ hw).1 hmW
    dsimp [θ]
    nlinarith only [hh]
  -- The connection estimate at lag one covers the entire cell at each end.
  let u := regLocalAnchor m μ t θ (-(m : ℝ)) c₀
  let V := regLocalAnchor m μ t θ (m : ℝ)
  let L := K * v ^ 2 * q
  let E := regLocalForward μ t b w q L m u
  let F' := fun d => regLocalBackward μ t b w q L m (V d)
  let G' := fun d => regLocalPairTest μ t q Cp v m u (V d)
  let S := regLocalCells θ D c₀
  have hE (x : Vertex 1) : P (regLocalForward μ t b w q L m x) ≤
      ENNReal.ofReal (K * Real.exp (-v)) := by
    simpa [regLocalForward, b, q, L, one_mul, Real.one_rpow, mul_assoc] using
      hconn m hmC' t ht x v hv
  have hF (d : ℤ × ℤ) (_hd : d ∈ S) : P (F' d) ≤ ENNReal.ofReal (K * Real.exp (-v)) := by
    change P (regLocalBackward μ t b w q L m (V d)) ≤ _
    rw [regLocal_measure_backward hP]
    exact hE _
  have hG' (d : ℤ × ℤ) (_hd : d ∈ S) : P (G' d) ≤ ENNReal.ofReal (Real.exp (-v)) := by
    let r := (((V d).1 : ℝ) - (u.1 : ℝ)) / m
    by_cases h : 0 < r ∧ r ≤ 10 ∧ |((V d).2 0 : ℝ) - (u.2 0 : ℝ)| ≤ 2 * m * r
    · exact (measure_mono (s := G' d) (fun _ hω => hω.2.2.2)).trans
        (hpoint m hm₂ t ht u (V d) h.1 h.2.1 h.2.2 v hv)
    · have he : G' d = ∅ := by
        ext ω
        exact ⟨fun hω => (h ⟨hω.1, hω.2.1, hω.2.2.1⟩).elim, fun hω => hω.elim⟩
      simp [he]
  refine (measure_mono (t := E ∪ ⋃ d ∈ S, F' d ∪ G' d) ?_).trans
    ((regLocal_exception_bound P S E F' G' hK.le (hE u) hF hG').trans ?_)
  · rintro ω ⟨x, y, hx, hr, htrans, hcost⟩
    by_contra hb
    let d : ℤ × ℤ := (⌊(y.1 : ℝ) / (m * θ)⌋, ⌊regTransverse t 0 y / (q ^ 2 * θ)⌋)
    have hy : regInCell m μ t θ d y := regLocal_mem_floor_cell m μ t θ y hmr hq hθ
    have hd := regLocal_mem_cells hmr hq hθ hx hy hr htrans
    have hbE : ω ∉ E := fun he => hb (Or.inl he)
    have hbF : ω ∉ F' d := fun hf => hb (Or.inr (mem_iUnion₂.2 ⟨d, hd, Or.inl hf⟩))
    have hbG : ω ∉ G' d := fun hg => hb (Or.inr (mem_iUnion₂.2 ⟨d, hd, Or.inr hg⟩))
    obtain ⟨hux₀, hux₁⟩ := regLocal_anchor_close m μ t θ (-(m : ℝ)) c₀ x hx
    obtain ⟨hyv₀, hyv₁⟩ := regLocal_anchor_close m μ t θ m d y hy
    have hux : |((x.1 : ℝ) - (u.1 : ℝ)) - m| ≤ w * m := by
      simpa only [sub_eq_add_neg] using hux₀.trans hwm
    have hyv : |(((V d).1 : ℝ) - (y.1 : ℝ)) - m| ≤ w * m := by
      convert hyv₀.trans hwm using 1
      rw [← abs_neg]
      congr 1
      ring
    have huxT := hux₁.trans hwq
    have hyvT : |regTransverse t y (V d)| ≤ w * q ^ 2 := by
      have he : regTransverse t y (V d) = -regTransverse t (V d) y := by
        unfold regTransverse
        ring
      rw [he, abs_neg]
      exact hyv₁.trans hwq
    have hlx : (passageTime ω u x : ℝ) - regLinear μ t b u x ≤ L :=
      le_of_not_gt fun h => hbE ⟨x, hux, huxT, h⟩
    have hly : (passageTime ω y (V d) : ℝ) - regLinear μ t b y (V d) ≤ L :=
      le_of_not_gt fun h => hbF ⟨y, hyv, hyvT, h⟩
    obtain ⟨hn₀, hn₁, hz, hzfar⟩ := regLocal_anchor_span hw' hD₁ hr hux hyv huxT hyvT htrans
    let n : ℝ := ((V d).1 : ℝ) - (u.1 : ℝ)
    let z := regTransverse t u (V d)
    let r := n / m
    have hn : 0 < n := by dsimp [n]; linarith
    have hr₀ : 0 < r := div_pos hn hmr
    have hr₄ : r ≤ 4 := (div_le_iff₀ hmr).2 hn₁
    have hmq : (D + 2) * q ^ 2 ≤ (D + 2) * ε * (m : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hqM (by linarith)
    have hsl : |((V d).2 0 : ℝ) - (u.2 0 : ℝ)| ≤ 2 * m * r := by
      have ht' := abs_le.mp ht
      have htn := mul_le_mul_of_nonneg_right ht hn.le
      have he : ((V d).2 0 : ℝ) - (u.2 0 : ℝ) = z + t * n := by dsimp [z, n, regTransverse]; ring
      rw [he, show 2 * (m : ℝ) * r = 2 * n by dsimp [r]; field_simp]
      have hsmall' := mul_le_mul_of_nonneg_right hε₁ hmr.le
      have htri := abs_add_le z (t * n)
      rw [abs_mul, abs_of_pos hn] at htri
      linarith only [htri, htn, hz, hmq, hsmall', hn₀]
    have hzu : |z| / n ≤ U := by
      apply (div_le_iff₀ hn).2
      have hsmall' := mul_le_mul_of_nonneg_right hεU hmr.le
      have hUn := mul_le_mul_of_nonneg_left hn₀ hU.le
      linarith only [hz, hmq, hsmall', hUn]
    have htest : |(passageTime ω u (V d) : ℝ) - μ.val (point (V d) - point u)| ≤
        Cp * v ^ 2 * (r ^ (1 / 10 : ℝ) + Real.sqrt (|z| / q ^ 2)) * q :=
      le_of_not_gt fun h => hbG ⟨hr₀, hr₄.trans (by norm_num), hsl, h⟩
    have hz' : |z| / q ^ 2 ≤ D + 2 := (div_le_iff₀ (by positivity : 0 < q ^ 2)).2 hz
    obtain ⟨hsmallD, hlargeD, _⟩ := hlarge D hD
    have herr := regLocal_error_size hD₁ hCp hK hr₀ hr₄ hz'
    have htotal : (Cp * v ^ 2 * (r ^ (1 / 10 : ℝ) + Real.sqrt (|z| / q ^ 2)) + 2 * K * v ^ 2) * q
        ≤ a / 2 * q := mul_le_mul_of_nonneg_right (herr.trans hsmallD) hq.le
    obtain ⟨htan, hpow, _⟩ := htangent t ht
    obtain ⟨hnorm, hnormfar⟩ := regLocal_reducedNorm_bounds μ hmr hk hp.le hD₁₆
      (fun s hs hsu => ⟨(htan s hs hsu).1, (htan s hs hsu).2.2.1⟩)
      (fun s z hs hsz hzu => (hpow s z hs hsz hzu).1) u (V d) hn₀ hn₁ hzu
    have htri := regLocal_triangle μ t b ω u x y (V d)
    have hdev := (abs_le.mp htest).1
    -- Subtract the same linear charge along each leg of the triangle inequality.
    have hlower : μ.val (point (V d) - point u) - regLinear μ t b u (V d) - a / 2 * q ≤
        (passageTime ω x y : ℝ) - regLinear μ t b x y := by
      dsimp [L] at hlx hly
      rw [add_mul] at htotal
      linarith only [htri, hlx, hly, hdev, htotal]
    rcases hcost with hbad | ⟨hgeom, hbad⟩
    · linarith only [hbad, hlower, hnorm]
    · rcases hgeom with hfar | hback
      · have hfar' := hnormfar (hzfar hfar)
        have hlargeD' := mul_le_mul_of_nonneg_right hlargeD hq.le
        linarith only [hbad, hlower, hfar', hlargeD', mul_nonneg ha.le hq.le]
      · have hbnd := regLocal_deriv_bound μ t
        have hJ' : |b| ≤ J := hbnd
        have hprod : b * regTransverse t x y ≤ J * ((D + 1) * q ^ 2) := by
          calc _ ≤ |b * regTransverse t x y| := le_abs_self _
            _ ≤ _ := by rw [abs_mul]; gcongr
        have hGM := mul_le_mul_of_nonneg_right hεG hmr.le
        have hbb := mul_le_mul_of_nonneg_left hqM (show 0 ≤ J * (D + 1) by positivity)
        have hqq := mul_le_mul_of_nonneg_left hqM' (show 0 ≤ 20 * a by positivity)
        have hsl' := mul_le_mul_of_nonneg_right (hslope t) hmr.le
        have hpt := NNReal.coe_nonneg (passageTime ω x y)
        rw [regLocal_linear_eq, hback] at hbad
        dsimp [H] at hGM
        nlinarith only [hbad, hprod, hGM, hbb, hqq, hsl', hpt]
  · apply ENNReal.ofReal_le_ofReal
    obtain ⟨_, _, hExp⟩ := hlarge D hD
    have hcard := hcards hD₁ c₀
    have he : Real.exp (-v) = Real.exp (-(v / 2)) * Real.exp (-(v / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (K + (S.card : ℝ) * (K + 1)) * Real.exp (-v) ≤
        (K + B * (K + 1)) * D * Real.exp (-v) := by
          have hK' := le_mul_of_one_le_right hK.le hD₁
          have hcard' := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ K + 1)
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hK', hcard']) (Real.exp_nonneg _)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg (-(v / 2)))
        change D * Real.exp (-(v / 2)) ≤ Real.exp (v / 2) * Real.exp (-(v / 2)) at h
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
        have hh := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-(v / 2)))
        rw [one_mul] at hh
        rw [he, mul_assoc (K + B * (K + 1)), ← mul_assoc D]
        change _ ≤ (K + B * (K + 1)) * Real.exp (-(1 / 2 * v))
        rw [show (1 : ℝ) / 2 * v = v / 2 by ring]
        exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- The uniform local test in the half-open mesh, conditional on the published
wide-chart, connection, and tangent-power estimates. -/
theorem reg_measure_local_test_le_of_atom_lt_half_of_inputs
    (h_reg_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_reg_passageTime_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
      AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
      (∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * scaleR μ n t <
            |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      ENNReal.ofReal c ≤
        P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
            n * slopeCost μ t - c * scaleR μ n t})
    (h_reg_tangent_connection_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let q := scaleR μ m t
          P {ω | ∃ y : Vertex 1,
            |((y.1 : ℝ) - (x.1 : ℝ)) - a * (m : ℝ)| ≤ θ * a * m ∧
            |regTransverse t x y| ≤ θ * a * q ^ 2 ∧
            C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
              (passageTime ω x y : ℝ) - regLinear μ t (deriv (slopeCost μ) t) x y} ≤
          ENNReal.ofReal (C * Real.exp (-v)))
    (h_reg_tangent_and_scale_powers_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ P₀ β₀ β₁ c C u₀ : ℝ,
      1 < p₀ ∧ p₀ ≤ P₀ ∧ 0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 1 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          let b := deriv (slopeCost μ) t
          c * secondDiff μ t u ≤ regTangent μ t b u ∧
          regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
          regTangent μ t b (-u) ≤ 2 * secondDiff μ t u) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ P₀ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ A c α D₀ : ℝ, 0 < θ ∧ 0 < A ∧ 0 < c ∧ 0 < α ∧ 1 ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ c₀ : ℤ × ℤ,
          let a := D ^ (4 / 5 : ℝ)
          let q := scaleR μ m t
          let b := deriv (slopeCost μ) t
          P {ω | ∃ x y : Vertex 1, regInCell m μ t θ c₀ x ∧
            |(y.1 : ℝ) - (x.1 : ℝ)| ≤ m ∧
            |regTransverse t x y| ≤ (D + 1) * q ^ 2 ∧
            let cost := (passageTime ω x y : ℝ) - regLinear μ t b x y
            (cost < -(a / 2) * q ∨
              ((D * q ^ 2 ≤ |regTransverse t x y| ∨ (y.1 : ℝ) - (x.1 : ℝ) = -(m : ℝ)) ∧
                cost < 20 * a * q))} ≤
            ENNReal.ofReal (A * Real.exp (-(c * D ^ α))) :=
  reg_measure_local_test_le_of_atom_lt_half_of_inputs_core h_reg_scaleR_bounds_wide_chart
    h_reg_passageTime_scaleR_bounds_wide_chart h_reg_tangent_connection_of_atom_lt_half
    h_reg_tangent_and_scale_powers_of_atom_lt_half F hexp hatom P hP μ hμ

/-- The same probability bound for strict finite-edge witnesses, including laws with atoms. -/
theorem reg_measure_cheap_witness_le_of_atom_lt_half_of_inputs
    (h_reg_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_reg_passageTime_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
      AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
      (∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * scaleR μ n t <
            |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      ENNReal.ofReal c ≤
        P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
            n * slopeCost μ t - c * scaleR μ n t})
    (h_reg_tangent_connection_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let q := scaleR μ m t
          P {ω | ∃ y : Vertex 1,
            |((y.1 : ℝ) - (x.1 : ℝ)) - a * (m : ℝ)| ≤ θ * a * m ∧
            |regTransverse t x y| ≤ θ * a * q ^ 2 ∧
            C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
              (passageTime ω x y : ℝ) - regLinear μ t (deriv (slopeCost μ) t) x y} ≤
          ENNReal.ofReal (C * Real.exp (-v)))
    (h_reg_tangent_and_scale_powers_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ P₀ β₀ β₁ c C u₀ : ℝ,
      1 < p₀ ∧ p₀ ≤ P₀ ∧ 0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 1 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          let b := deriv (slopeCost μ) t
          c * secondDiff μ t u ≤ regTangent μ t b u ∧
          regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
          regTangent μ t b (-u) ≤ 2 * secondDiff μ t u) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ P₀ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ A c α D₀ : ℝ, 0 < θ ∧ 0 < A ∧ 0 < c ∧ 0 < α ∧ 1 ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ c₀ : ℤ × ℤ,
          P (witnessEvent (regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m c₀)) ≤
            ENNReal.ofReal (A * Real.exp (-(c * D ^ α))) := by
  obtain ⟨θ, A, c, α, D₀, hθ, hA, hc, hα, hD₀, hlocal⟩ :=
    reg_measure_local_test_le_of_atom_lt_half_of_inputs h_reg_scaleR_bounds_wide_chart
      h_reg_passageTime_scaleR_bounds_wide_chart h_reg_tangent_connection_of_atom_lt_half
      h_reg_tangent_and_scale_powers_of_atom_lt_half F hexp hatom P hP μ hμ
  refine ⟨θ, A, c, α, D₀, hθ, hA, hc, hα, hD₀, fun D hD => ?_⟩
  obtain ⟨N, hN, h⟩ := hlocal D hD
  refine ⟨N, hN, fun m hm t ht c₀ => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq := (Provider.scaleR_spec μ hm' t).1
  have hD' : 0 ≤ D := by linarith
  exact (measure_mono (regCheapWitnesses_subset_localTest μ t _ θ D m c₀ hD' hq.le)).trans
    (h m hm t ht c₀)

end FPPLattice
