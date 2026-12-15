/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Probability bounds for long free geodesics and for prescribed strip connections. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- Uniform localization of a free geodesic between two prescribed strip faces. -/
theorem exists_measure_no_short_geodesic_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (L : ℝ) :
    ∃ (M : ℕ) (D c : ℝ), 0 < M ∧ 0 < D ∧ 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ (n : ℕ) (a i z : ℤ), |(z : ℝ) - i| ≤ L * n →
        P {ω | ¬ ∃ p : (latticeGraph 1).Walk (vtx a i) (vtx (a + n) z),
          walkCost ω p = passageTime ω (vtx a i) (vtx (a + n) z) ∧ p.length ≤ M * n} ≤
          ENNReal.ofReal (D * Real.exp (-(c * n))) := by
  obtain ⟨a₀, b, B, ha₀, hb, hB, hlong⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨A, d, hA, hd, hcost⟩ := measure_walkCost_gt_le F hW.1
  let M := ⌈(A * (1 + L) + 1) / a₀⌉₊ + 1
  have hM : A * (1 + L) + 1 ≤ a₀ * M := by
    have h := (Nat.le_ceil ((A * (1 + L) + 1) / a₀)).trans
      (show (⌈(A * (1 + L) + 1) / a₀⌉₊ : ℝ) ≤ M by dsimp [M]; exact_mod_cast Nat.le_succ _)
    linarith only [(div_le_iff₀ ha₀).mp h]
  let c := min b d
  refine ⟨M, A + B, c, by dsimp [M]; omega, add_pos hA hB, lt_min hb hd, ?_⟩
  intro P _ hP n a i z hs
  let x := vtx a i
  let y := vtx (a + n) z
  obtain ⟨q, hqPath, hqLen⟩ := exists_isPath_length_eq_l1Dist x y
  let E : Set (Config 1) := {ω | A * q.length + n < (walkCost ω q : ℝ)}
  let G : Set (Config 1) := {ω | ∃ (v : Vertex 1) (p : (latticeGraph 1).Walk x v),
    p.IsPath ∧ M * n ≤ p.length ∧ (walkCost ω p : ℝ) ≤ a₀ * p.length}
  have hE : P E ≤ ENNReal.ofReal (A * Real.exp (-(c * n))) := by
    refine (hcost P hP q hqPath.isTrail n (Nat.cast_nonneg _)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr A * Real.exp ?_
    apply neg_le_neg
    calc
      c * n ≤ d * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ d * (q.length + n) := by gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hG : P G ≤ ENNReal.ofReal (B * Real.exp (-(c * n))) := by
    refine (hlong P hP x (M * n)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr B * Real.exp ?_
    apply neg_le_neg
    calc
      c * n ≤ b * n := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ ≤ b * ((M * n : ℕ) : ℝ) := by
        gcongr
        exact Nat.le_mul_of_pos_left n (by dsimp [M]; omega)
  have hsub : {ω | ¬ ∃ p : (latticeGraph 1).Walk x y,
      walkCost ω p = passageTime ω x y ∧ p.length ≤ M * n} ≤ᵐ[P] E ∪ G := by
    filter_upwards [CurvatureVariance.ae_exists_isPath_walkCost_eq_passageTime le_rfl F hW.2 P hP]
      with ω hω hbad
    by_contra hgood
    rw [Set.mem_union, not_or] at hgood
    obtain ⟨p, hp, hpCost⟩ := hω x y
    have hlonger : M * n < p.length := lt_of_not_ge fun h => hbad ⟨p, hpCost, h⟩
    have hcmp : (walkCost ω p : ℝ) ≤ walkCost ω q := by
      exact_mod_cast hpCost ▸ CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω q
    have hqUpper : (walkCost ω q : ℝ) ≤ A * q.length + n := le_of_not_gt hgood.1
    have hqLength : (q.length : ℝ) ≤ (1 + L) * n := by
      rw [hqLen]
      exact stripCompare_l1Dist_faces hs
    have hpay : (walkCost ω p : ℝ) ≤ a₀ * p.length := by
      calc
        _ ≤ A * q.length + n := hcmp.trans hqUpper
        _ ≤ (A * (1 + L) + 1) * n := by
          nlinarith only [mul_le_mul_of_nonneg_left hqLength hA.le]
        _ ≤ a₀ * ((M * n : ℕ) : ℝ) := by
          push_cast
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hlonger.le) ha₀.le
    exact hgood.2 ⟨y, p, hp, hlonger.le, hpay⟩
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hE hG).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul])))

/-- With an exponentially small exception every candidate endpoint in a finite set within distance
`R` of a fixed vertex can be reached in the strip at cost at most a constant times `R`. -/
theorem exists_measure_stripTime_gt_of_mem_finset_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) :
    ∃ A B c : ℝ, 0 < A ∧ 0 < B ∧ 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ (a b : ℤ), a + 2 ≤ b → ∀ (x : Vertex 1), InStrip a b x →
      ∀ (R : ℝ), 1 ≤ R → ∀ S : Finset (Vertex 1),
        P {ω | ∃ y ∈ S, InStrip a b y ∧ ‖point y - point x‖ ≤ R ∧
            ENNReal.ofReal (A * R) < stripTime a b ω x y} ≤
          ENNReal.ofReal ((S.card : ℝ) * B * Real.exp (-(c * R))) := by
  obtain ⟨B, c, hB, hc, hcost⟩ := measure_walkCost_gt_le F hW.1
  let A := 4 * B + 1
  refine ⟨A, B, c, by dsimp [A]; positivity, hB, hc, ?_⟩
  intro P _ hP a b hab x hx R hR S
  let E (y : Vertex 1) := {ω | InStrip a b y ∧ ‖point y - point x‖ ≤ R ∧
    ENNReal.ofReal (A * R) < stripTime a b ω x y}
  have hE (y : Vertex 1) : P (E y) ≤ ENNReal.ofReal (B * Real.exp (-(c * R))) := by
    by_cases hy : InStrip a b y ∧ ‖point y - point x‖ ≤ R
    · obtain ⟨q, hstrip, hpath, hlen⟩ := exists_isStripWalk_isPath_length_le hab hx hy.1
      have hlen' : (q.length : ℝ) ≤ 4 * R := by
        have hcast : (q.length : ℝ) ≤ (l1Norm (y - x) : ℝ) + 2 := by exact_mod_cast hlen
        linarith only [hcast, stripCompare_l1Norm_le x y, hy.2, hR]
      have hsub : E y ⊆ {ω | B * q.length + R < (walkCost ω q : ℝ)} := by
        intro ω hω
        have hh := hω.2.2.trans_le (stripTime_le_walkCost a b ω q hstrip)
        change B * q.length + R < (walkCost ω q : ℝ)
        apply lt_of_not_ge
        intro hbad
        apply not_lt_of_ge _ hh
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        dsimp [A]
        nlinarith only [hbad, mul_le_mul_of_nonneg_left hlen' hB.le]
      refine (measure_mono hsub).trans ((hcost P hP q hpath.isTrail R (by linarith)).trans
        (ENNReal.ofReal_le_ofReal ?_))
      gcongr B * Real.exp ?_
      apply neg_le_neg
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hc.le
    · have h : E y = ∅ := by
        ext ω
        exact ⟨fun h => (hy ⟨h.1, h.2.1⟩).elim, False.elim⟩
      simp [h]
  have hsub : {ω | ∃ y ∈ S, InStrip a b y ∧ ‖point y - point x‖ ≤ R ∧
      ENNReal.ofReal (A * R) < stripTime a b ω x y} ⊆ ⋃ y ∈ S, E y := by
    rintro ω ⟨y, hy, hω⟩
    exact mem_iUnion₂.mpr ⟨y, hy, hω⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ y ∈ S, ENNReal.ofReal (B * Real.exp (-(c * R))) := Finset.sum_le_sum fun y _ => hE y
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
      positivity),
        mul_assoc]

end FPPLattice

end
