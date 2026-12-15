/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxyPath
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FloorMeanTendsto
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace

/-! Long-path comparison for the capped passage cost. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ComparisonPathLongAux

lemma endpoint_contact {μ : PlaneNorm} (f : FlatFace μ) {e : Plane}
    (he : e = f.a ∨ e = f.b) : f.h e = 1 := by
  have hm : e ∈ segment ℝ f.a f.b := by
    rcases he with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  rw [← f.contact_eq] at hm
  exact hm.2

lemma l1_cast (z : ℤ × ℤ) :
    ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  simp [Nat.cast_natAbs]

lemma rounding_l1 {z : ℤ × ℤ} {x : Plane} (hz : ‖toPlane z - x‖ ≤ 1) :
    latticeL1 (z - latticeFloor x) ≤ 4 := by
  have h0 := (Convex.abs_apply_le_norm (toPlane z - x) 0).trans hz
  have h1 := (Convex.abs_apply_le_norm (toPlane z - x) 1).trans hz
  have hf0 := Int.floor_le (x 0)
  have hf1 := Int.floor_le (x 1)
  have hg0 := Int.lt_floor_add_one (x 0)
  have hg1 := Int.lt_floor_add_one (x 1)
  simp only [latticeL1, planeL1, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, latticeFloor,
    toPlane, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at *
  have ha := abs_add_le ((z.1 : ℝ) - x 0) (x 0 - (⌊x 0⌋ : ℝ))
  have hb := abs_add_le ((z.2 : ℝ) - x 1) (x 1 - (⌊x 1⌋ : ℝ))
  have hfa : |(⌊x 0⌋ : ℝ) - x 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hfb : |(⌊x 1⌋ : ℝ) - x 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [sub_add_sub_cancel, abs_sub_comm (x 0), abs_sub_comm (x 1)] at ha hb
  linarith only [ha, hb, h0, h1, hfa, hfb]

lemma length_bound {z : ℤ × ℤ} {e : Plane} {t : ℝ} (ht : 1 ≤ t)
    (hz : ‖toPlane z - t • e‖ ≤ 1) :
    ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) ≤ (2 * ‖e‖ + 2) * t := by
  have hn : ‖toPlane z‖ ≤ t * ‖e‖ + 1 := by
    calc ‖toPlane z‖ ≤ ‖toPlane z - t • e‖ + ‖t • e‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + t * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; gcongr
      _ = t * ‖e‖ + 1 := by ring
  have h0 := Convex.abs_apply_le_norm (toPlane z) 0
  have h1 := Convex.abs_apply_le_norm (toPlane z) 1
  simp only [toPlane, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  change |(z.1 : ℝ)| ≤ ‖toPlane z‖ at h0
  change |(z.2 : ℝ)| ≤ ‖toPlane z‖ at h1
  rw [l1_cast]
  nlinarith only [h0, h1, hn, ht]

lemma norm_toPlane_le_l1 (z : ℤ × ℤ) :
    ‖toPlane z‖ ≤ ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := by
  rw [l1_cast]
  have hsq : ‖toPlane z‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    rw [Convex.norm_sq_eq]
    simp only [toPlane, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hsq]
  nlinarith only [sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ),
    mul_nonneg (abs_nonneg (z.1 : ℝ)) (abs_nonneg (z.2 : ℝ))]

lemma boundedMinimum_mono (ω : Config) (z : ℤ × ℤ) {L M : ℕ} (hLM : L ≤ M) :
    boundedMinimum ω 0 z M ≤ boundedMinimum ω 0 z L := by
  refine le_iInf₂ fun γ hγ => ?_
  exact boundedMinimum_le_walkCost ω ⟨hγ.1, hγ.2.trans hLM⟩

lemma minimum_finite (ω : Config) (z : ℤ × ℤ) {K : ℕ} (hK : 1 ≤ K) :
    boundedMinimum ω 0 z (K * (z.1.natAbs + z.2.natAbs)) ≠ ⊤ := by
  have hne : (boundedPaths 0 z (K * (z.1.natAbs + z.2.natAbs))).Nonempty :=
    boundedPaths_nonempty (by
      simpa using (Nat.le_mul_of_pos_left (z.1.natAbs + z.2.natAbs) (by omega : 0 < K)))
  obtain ⟨γ, hγ, -, hv⟩ := exists_boundedMinimizer (ω := ω) hne
  rw [hv]
  exact ENNReal.coe_ne_top

/-- Increasing the length cap preserves the proxy's L¹ bound, up to a factor two. -/
lemma integral_abs_mono {P : Measure Config} [IsProbabilityMeasure P]
    {z : ℤ × ℤ} {K J : ℕ} (hK : 1 ≤ K) (hKJ : K ≤ J)
    (hi : Integrable (fun ω => (boundedMinimum ω 0 z (K * (z.1.natAbs + z.2.natAbs))).toReal) P)
    (hT : Integrable (fun ω => (passageTime ω 0 z : ℝ)) P) :
    Integrable (fun ω => (boundedMinimum ω 0 z (J * (z.1.natAbs + z.2.natAbs))).toReal) P ∧
    (∫ ω, |(boundedMinimum ω 0 z (J * (z.1.natAbs + z.2.natAbs))).toReal - (meanPassage P
      z).toReal| ∂P) ≤
      2 * ∫ ω, |(boundedMinimum ω 0 z (K * (z.1.natAbs + z.2.natAbs))).toReal - (meanPassage P
        z).toReal| ∂P := by
  let X := fun ω => (boundedMinimum ω 0 z (J * (z.1.natAbs + z.2.natAbs))).toReal
  let Y := fun ω => (boundedMinimum ω 0 z (K * (z.1.natAbs + z.2.natAbs))).toReal
  let g := (meanPassage P z).toReal
  have hXY : ∀ ω, X ω ≤ Y ω := fun ω => ENNReal.toReal_mono (minimum_finite ω z hK)
    (boundedMinimum_mono ω z (Nat.mul_le_mul_right _ hKJ))
  have hiX : Integrable X P := by
    refine hi.mono'
      (ProxyPath.measurable_boundedMinimum 0 z _).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hXY ω
  have hg : g ≤ ∫ ω, X ω ∂P := by
    rw [show g = ∫ ω, (passageTime ω 0 z : ℝ) ∂P from FloorMeanAux.meanPassage_toReal z]
    apply integral_mono hT hiX
    intro ω
    exact_mod_cast ENNReal.toReal_mono (minimum_finite ω z (hK.trans hKJ))
      (CappedMinimumPassage.passageTime_le_boundedMinimum ω 0 z _)
  refine ⟨hiX, ?_⟩
  have hb : ∀ ω, |X ω - g| ≤ 2 * |Y ω - g| + (g - X ω) := by
    intro ω
    have h := hXY ω
    have ha := le_abs_self (Y ω - g)
    have hpos := abs_nonneg (Y ω - g)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint := integral_mono (hiX.sub (integrable_const g)).abs
    (((hi.sub (integrable_const g)).abs.const_mul 2).add ((integrable_const g).sub hiX)) hb
  change (∫ ω, |X ω - g| ∂P) ≤ ∫ ω, 2 * |Y ω - g| + (g - X ω) ∂P at hint
  rw [integral_add, integral_const_mul, integral_sub, integral_const] at hint
  · simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
    change g ≤ ∫ ω, X ω ∂P at hg
    exact (show (∫ ω, |X ω - g| ∂P) ≤ 2 * ∫ ω, |Y ω - g| ∂P by linarith only [hint, hg])
  · exact integrable_const g
  · exact hiX
  · exact (hi.sub (integrable_const g)).abs.const_mul 2
  · exact (integrable_const g).sub hiX

end AhlbergHoffman.Strict.Improvement.ComparisonPathLongAux
