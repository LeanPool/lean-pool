/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPaths
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.RegDirection.Chords
import LeanPool.FPPFluctuations.Lattice.RegDirection.Cutoff
import LeanPool.FPPFluctuations.Lattice.RegDirection.Localization
import LeanPool.FPPFluctuations.Lattice.RegDirection.Target
import LeanPool.FPPFluctuations.Lattice.StripCompare.LocalTests

/-!
# Direction of every long chord of every free geodesic

The finite-box free tests and radius control in `regularity.tex:428` give one
exceptional event simultaneously for every self-avoiding minimizing walk.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance.Infra.FPP

private theorem reg_direction_pair_le {M n : ℕ} {t : ℝ} {a b : Vertex 1}
    (ha : ‖point a‖ ≤ (M : ℝ) * n) (hb : ‖point b‖ ≤ (M : ℝ) * n) :
    ‖point b - point a‖ ≤ (2 * (M : ℝ)) * ‖point (regTarget n t) - point (0 : Vertex 1)‖ := by
  calc
    _ ≤ ‖point b‖ + ‖point a‖ := norm_sub_le _ _
    _ ≤ (2 * (M : ℝ)) * n := by linarith only [ha, hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left (reg_direction_target_norm_ge n t) (by positivity)

private theorem reg_direction_measure_union {P : Measure (Config 1)} {E G H : Set (Config 1)}
    (hsub : H ⊆ E ∪ G) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hE : P E ≤ ENNReal.ofReal r) (hG : P G ≤ ENNReal.ofReal s) :
    P H ≤ ENNReal.ofReal (r + s) :=
  (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hE hG).trans_eq (ENNReal.ofReal_add hr hs).symm))

/-- The all-path direction bound in `regularity.tex:428`, using the published INT-7 interface. -/
theorem reg_measure_geodesic_direction_failure_le_of_inputs
    (h_int_scaleR_growth_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 →
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ (μ : PtNorm 1), IsTimeConstant P μ →
          IsC1HolderOnCircle μ (1 / 2) ∧
            ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
              c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ K : ℝ, 0 < K ∧ ∃ D : ℕ, 1 ≤ D ∧
      ∀ ε : ℝ, 0 < ε → ∀ p : ℝ, 0 < p → ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 6 ≤ N ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
        P {ω | ∃ w : (latticeGraph 1).Walk 0 (regTarget n t),
          w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
          ((∃ x ∈ w.support, K * n < ‖point x‖) ∨
            ∃ j k : ℕ, j ≤ k ∧ k ≤ w.length ∧
              let z := point (w.getVert k) - point (w.getVert j)
              Real.log n ^ D ≤ ‖z‖ ∧
              ε < ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖)} ≤
          ENNReal.ofReal (A * (n : ℝ) ^ (-p)) := by
  have hC := (h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ).1
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨M, B, c, hM, hB, hc, hloc⟩ := exists_reg_measure_geodesic_radius_failure_le F hW
  obtain ⟨K, hK, htests⟩ := measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le F hW
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiam : (1 : ℝ) ≤ 2 * M := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [hm]
  refine ⟨M, hM', 4, by decide, fun ε hε p _ => ?_⟩
  obtain ⟨T, hT, hdir⟩ := exists_reg_geodesic_chord_direction μ hS hC hK hdiam
    (show 0 < ε / 2 by positivity)
  have hevent := reg_direction_eventually_cutoff M (p := p) hc hT
  have hnlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / ε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevent.and hnlarge)
  let A := B + (2 * (M : ℝ) + 1) ^ 4
  refine ⟨A, by dsimp [A]; positivity, max N 6, le_max_right _ _, ?_⟩
  intro t ht n hn
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 6).trans ((le_max_right N 6).trans hn)
  have hn₀ : 0 < n := Nat.zero_lt_one.trans_le hn₁
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
  obtain ⟨⟨hTR, hRn, hprob, hexptail⟩, hnε⟩ := hN n ((le_max_left N 6).trans hn)
  let y := regTarget n t
  let R := Real.log n ^ (4 : ℕ)
  let S := stripCompareBox 0 (M * n)
  let E : Set (Config 1) := {ω | ∃ w : (latticeGraph 1).Walk 0 y,
    w.IsPath ∧ walkCost ω w = passageTime ω 0 y ∧
      ∃ x ∈ w.support, (M : ℝ) * n < ‖point x‖}
  let G : Set (Config 1) := {ω | ∃ a ∈ S, ∃ b ∈ S,
    K * (max R ‖point b - point a‖) ^ (3 / 4 : ℝ) <
      |(passageTime ω a b : ℝ) - μ.val (point b - point a)|}
  have hE : P E ≤ ENNReal.ofReal (B * (n : ℝ) ^ (-p)) :=
    (hloc P hP t ht n hn₁).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexptail hB.le))
  have hG : P G ≤ ENNReal.ofReal ((2 * (M : ℝ) + 1) ^ 4 * (n : ℝ) ^ (-p)) :=
    (htests P hP μ hμ R (hT.trans hTR) S).trans (ENNReal.ofReal_le_ofReal hprob)
  rw [show A * (n : ℝ) ^ (-p) =
    B * (n : ℝ) ^ (-p) + (2 * (M : ℝ) + 1) ^ 4 * (n : ℝ) ^ (-p) by rw [← add_mul]]
  refine reg_direction_measure_union ?_ (by positivity) (by positivity) hE hG
  rintro ω ⟨w, hwPath, hwCost, hbad⟩
  by_cases hω : ω ∈ E
  · exact Or.inl hω
  right
  by_contra hgood
  have hrad (x : Vertex 1) (hx : x ∈ w.support) : ‖point x‖ ≤ (M : ℝ) * n :=
    le_of_not_gt fun h => hω ⟨w, hwPath, hwCost, x, hx, h⟩
  obtain hradBad | ⟨j, k, hjk, _, hlen, hang⟩ := hbad
  · exact hω ⟨w, hwPath, hwCost, hradBad⟩
  have hmem {x : Vertex 1} (hx : x ∈ w.support) : x ∈ S := by
    apply stripCompare_mem_box
    rw [point_zero, sub_zero, Nat.cast_mul]
    exact hrad x hx
  have hfit (a : Vertex 1) (ha : a ∈ w.support) (b : Vertex 1) (hb : b ∈ w.support) :
      |(passageTime ω a b : ℝ) - μ.val (point b - point a)| ≤
        K * (max R ‖point b - point a‖) ^ (3 / 4 : ℝ) :=
    le_of_not_gt fun h => hgood ⟨a, hmem ha, b, hmem hb, h⟩
  have hsep := reg_direction_target_norm_ge n t
  have hchord := hdir R hTR ω w (hn'.trans_le hsep)
    (hRn.trans (div_le_div_of_nonneg_right hsep (by norm_num))) hwCost
    (fun a ha b hb => reg_direction_pair_le (t := t) (hrad a ha) (hrad b hb)) hfit j k hjk hlen
  have hround := reg_direction_target_rounding n hn₀ t
  have hnε' : 1 / (n : ℝ) ≤ ε / 2 := by
    have hh := (div_le_iff₀ hε).1 hnε
    apply (div_le_iff₀ hn').2
    calc
      1 = 2 / 2 := by norm_num
      _ ≤ ((n : ℝ) * ε) / 2 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = ε / 2 * n := by ring
  have hang' := add_le_add hchord (hround.trans hnε')
  rw [add_halves] at hang'
  exact (not_lt_of_ge ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans hang')) hang

end FPPLattice
