/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJCollectionAuxTail
public import Mathlib.Algebra.BigOperators.Ring.List

/-! # Adding the deterministic and cut-excess corrections to the collection bound -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccessJCollectionAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Correction in the collection bound for chains anchored at `a` with length budget `L`. -/
noncomputable def correction (π : RoadPair P g n) (ap : AccessParams) (cS : ℝ)
    (a : ℝ × ℝ) (L : ℝ) (x : World π.U (Bool × ℤ)) : ℝ≥0∞ :=
  (6 * radius L + 1 : ℕ) * ENNReal.ofReal cS +
    2 * ∑ d ∈ AccessJIidAux.neighbors ap.K 0,
      ((6 * radius L + 1 : ℕ) + tails (excess π ap (origin a + d)) (6 * radius L) x)

theorem sum_swap {α β M : Type*} [AddCommMonoid M] (l : List α) (s : Finset β) (G : α → β → M) :
    (l.map fun z => ∑ d ∈ s, G z d).sum = ∑ d ∈ s, (l.map fun z => G z d).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons z l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem field_chain_le (π : RoadPair P g n) (ap : AccessParams) (cS : ℝ)
    (hS : 0 < ap.S) (a : ℝ × ℝ) (L : ℝ) (c : ℤ × ℤ) (x : World π.U (Bool × ℤ))
    (hx : ∀ z, cutExcess π ap z x ≠ ⊤) (l : List (ℤ × ℤ)) (hl : Chain ap.S c a L l) :
    (l.map fun z => AccessJIidAux.field π ap cS z x).sum ≤
      (l.map fun z => ENNReal.ofReal (accessField π ap.S ap.rObs z x)).sum +
        correction π ap cS a L x := by
  classical
  have hlen : (l.length : ℝ≥0∞) ≤ (6 * radius L + 1 : ℕ) := by
    exact_mod_cast (chain_budget hS hl).2
  have hcut (d : ℤ × ℤ) : (l.map fun z => cutExcess π ap (z + d) x).sum ≤
      (6 * radius L + 1 : ℕ) + tails (excess π ap (origin a + d)) (6 * radius L) x := by
    have hh := sum_chain_le (excess π ap (origin a + d)) x hS hl
    have he (z : ℤ × ℤ) :
        (excess π ap (origin a + d) (z - origin a) x : ℝ≥0∞) = cutExcess π ap (z + d) x := by
      dsimp only [excess]
      rw [show z - origin a + (origin a + d) = z + d by abel, ENNReal.coe_toNNReal (hx _)]
    simpa only [he] using hh
  have heq : (fun z => AccessJIidAux.field π ap cS z x) =
      (fun z => ENNReal.ofReal (accessField π ap.S ap.rObs z x) + ENNReal.ofReal cS +
        2 * ∑ d ∈ AccessJIidAux.neighbors ap.K 0, cutExcess π ap (z + d) x) := by
    funext z
    unfold AccessJIidAux.field
    rw [AccessJIidAux.sum_neighbors]
  rw [heq]
  rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, sum_swap]
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
  change _ + (l.length : ℝ≥0∞) * ENNReal.ofReal cS +
    2 * ∑ d ∈ AccessJIidAux.neighbors ap.K 0, (l.map fun z => cutExcess π ap (z + d) x).sum ≤ _
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add (mul_le_mul hlen le_rfl zero_le zero_le)
    (mul_le_mul le_rfl (Finset.sum_le_sum fun d _ => hcut d) zero_le zero_le))

theorem measurable_correction (π : RoadPair P g n) (ap : AccessParams) (cS : ℝ)
    (a : ℝ × ℝ) (L : ℝ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (correction π ap cS a L) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  exact measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun d _ =>
    measurable_const.add (measurable_tails π ap (origin a + d) (6 * radius L))))

/-- Integrating the correction preserves the linear dependence on the side length. -/
theorem correction_bound (π : RoadPair P g n) (ap : AccessParams) (cS : ℝ) (hcS : 0 ≤ cS)
    (D : ℝ) (hD : 0 ≤ D)
    (ht : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ d R, ∫⁻ x, tails (excess π ap d) R x ∂(worldLaw P π.U (Bool × ℤ)) ≤
        ENNReal.ofReal (D * ((R : ℝ) + 1))) (a : ℝ × ℝ) (L : ℝ) (hL : 0 ≤ L) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∫⁻ x, correction π ap cS a L x ∂(worldLaw P π.U (Bool × ℤ)) ≤
      ENNReal.ofReal ((13 * (cS + 2 * (AccessJIidAux.neighbors ap.K 0).card * (1 + D))) * (L + 1))
        := by
  classical
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  let B : ℝ := ((6 * radius L + 1 : ℕ) : ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBc : (6 * radius L + 1 : ℕ) = ENNReal.ofReal B := by
    simp only [B, ENNReal.ofReal_natCast]
  have hb (d : ℤ × ℤ) :
      ∫⁻ x, (6 * radius L + 1 : ℕ) + tails (excess π ap (origin a + d)) (6 * radius L) x
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal ((1 + D) * B) := by
    rw [lintegral_add_left measurable_const, lintegral_const]
    simp only [measure_univ, mul_one]
    have hh := ht (origin a + d) (6 * radius L)
    have he : ((6 * radius L : ℕ) : ℝ) + 1 = B := by dsimp only [B]; push_cast; ring
    rw [he] at hh
    refine (add_le_add le_rfl hh).trans_eq ?_
    rw [hBc, ← ENNReal.ofReal_add hB (mul_nonneg hD hB)]
    congr 1
    ring
  unfold correction
  rw [lintegral_add_left measurable_const, lintegral_const_mul' 2 _ (by norm_num),
    lintegral_finsetSum (f := fun d x => (6 * radius L + 1 : ℕ) +
        tails (excess π ap (origin a + d)) (6 * radius L) x) (AccessJIidAux.neighbors ap.K 0)
      (fun d _ => (measurable_const.add
        (measurable_tails π ap (origin a + d) (6 * radius L)) :
        Measurable (fun x => (6 * radius L + 1 : ℕ) +
          tails (excess π ap (origin a + d)) (6 * radius L) x))), lintegral_const]
  simp only [measure_univ, mul_one]
  calc
    _ ≤ (6 * radius L + 1 : ℕ) * ENNReal.ofReal cS +
        2 * ∑ d ∈ AccessJIidAux.neighbors ap.K 0, ENNReal.ofReal ((1 + D) * B) :=
      add_le_add le_rfl (mul_le_mul le_rfl (Finset.sum_le_sum fun d _ => hb d) zero_le zero_le)
    _ = ENNReal.ofReal ((cS + 2 * (AccessJIidAux.neighbors ap.K 0).card * (1 + D)) * B) := by
      rw [Finset.sum_const, nsmul_eq_mul, hBc]
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (AccessJIidAux.neighbors ap.K 0).card)]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (mul_nonneg hB hcS) (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left (budget_real hL)
        (show 0 ≤ cS + 2 * (AccessJIidAux.neighbors ap.K 0).card * (1 + D) by positivity)
      dsimp only [B]
      nlinarith only [hh]

end AhlbergHoffman.Strict.Improvement.AccessJCollectionAux
