/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowBlockMarkProb
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowMarksIndependent
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowRecordedTravel
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowBlockDiscrepancy
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparsePath
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Basic facts for concentration estimates along rows. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.RowConcentrationAux

variable {Ω ι : Type*} [MeasurableSpace Ω] {β : ι → Type*}
  [∀ j, MeasurableSpace (β j)] {ξ : ∀ j, Ω → β j} {P : Measure Ω}

lemma measurable_column (hξm : ∀ j, Measurable (ξ j))
    {loc : ι → ℝ × ℝ} {l σ d : ℝ} {W : ℤ → ℤ → Ω → ℝ}
    (hW : ∀ i k : ℤ,
      @Measurable Ω ℝ
        (⨆ j ∈ {j : ι | max (|(loc j).1 - (i : ℝ) * d|) (|(loc j).2 - (k : ℝ) * σ|) ≤ l},
          MeasurableSpace.comap (ξ j) inferInstance) inferInstance (W i k)) (i k : ℤ) :
    Measurable (W i k) :=
  (hW i k).mono (iSup_le fun j => iSup_le fun _ => (hξm j).comap_le) le_rfl

lemma independent_columns (hξm : ∀ j, Measurable (ξ j)) (hξ : iIndepFun ξ P)
    {loc : ι → ℝ × ℝ} {l σ d d₀ : ℝ} (hd₀ : 0 < d₀) (hdd : d₀ ≤ d)
    {W : ℤ → ℤ → Ω → ℝ}
    (hW : ∀ i k : ℤ,
      @Measurable Ω ℝ
        (⨆ j ∈ {j : ι | max (|(loc j).1 - (i : ℝ) * d|) (|(loc j).2 - (k : ℝ) * σ|) ≤ l},
          MeasurableSpace.comap (ξ j) inferInstance) inferInstance (W i k))
    {c : ℕ} (hc : 2 * l < (c : ℝ) * d₀) (k i i' : ℤ) (hii : (c : ℤ) ≤ |i - i'|) :
    IndepFun (W i k) (W i' k) P := by
  let S (i : ℤ) := {j : ι | max (|(loc j).1 - (i : ℝ) * d|) (|(loc j).2 - (k : ℝ) * σ|) ≤ l}
  have hdis : Disjoint (S i) (S i') := by
    rw [Set.disjoint_left]
    intro j hj hj'
    change max _ _ ≤ l at hj hj'
    have hx := (abs_le.1 (max_le_iff.1 hj).1)
    have hx' := (abs_le.1 (max_le_iff.1 hj').1)
    have hgap : (c : ℝ) ≤ |(i : ℝ) - i'| := by exact_mod_cast hii
    have hab : |(i : ℝ) - i'| * d ≤ 2 * l := by
      rw [← abs_of_pos (lt_of_lt_of_le hd₀ hdd), ← abs_mul]
      apply abs_le.2
      constructor <;> nlinarith only [hx.1, hx.2, hx'.1, hx'.2]
    have hmul := mul_le_mul_of_nonneg_right hgap (lt_of_lt_of_le hd₀ hdd).le
    have hcdd := mul_le_mul_of_nonneg_left hdd (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    linarith only [hc, hab, hmul, hcdd]
  have hind := indep_iSup_of_disjoint (fun j => (hξm j).comap_le)
    ((iIndepFun_iff_iIndep (fun j => inferInstance) ξ P).1 hξ) hdis
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s u hs hu
  exact (Indep_iff _ _ _).1 hind _ _ ((hW i k) hs) ((hW i' k) hu)

lemma mean_abs_le [IsProbabilityMeasure P] {W : ℤ → ℤ → Ω → ℝ} {B m : ℝ}
    (hbd : ∀ i k ω, |W i k ω| ≤ B)
    (q : ℕ+) (hmean : ∀ k a : ℤ,
      (∑ i ∈ Finset.Ico a (a + (q : ℕ)), ∫ ω, W i k ω ∂P) = (q : ℝ) * m) :
    |m| ≤ B := by
  have hi : ∀ i k, |∫ ω, W i k ω ∂P| ≤ B := by
    intro i k
    calc _ ≤ ∫ ω, |W i k ω| ∂P := abs_integral_le_integral_abs
         _ ≤ ∫ _ : Ω, B ∂P := integral_mono_of_nonneg
           (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
           (ae_of_all _ (hbd i k))
         _ = B := by simp
  have hs := (Finset.abs_sum_le_sum_abs (s := Finset.Ico (0 : ℤ) (0 + (q : ℕ))))
    (f := fun i => ∫ ω, W i 0 ω ∂P)
  have ht : (∑ i ∈ Finset.Ico (0 : ℤ) (0 + (q : ℕ)), |∫ ω, W i 0 ω ∂P|) ≤ (q : ℝ) * B := by
    calc _ ≤ ∑ _i ∈ Finset.Ico (0 : ℤ) (0 + (q : ℕ)), B := Finset.sum_le_sum fun i _ => hi i 0
         _ = (q : ℝ) * B := by simp
  rw [hmean, abs_mul, abs_of_pos (show (0 : ℝ) < q from Nat.cast_pos.2 q.pos)] at hs
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < q from Nat.cast_pos.2 q.pos)).1 (hs.trans ht)

end AhlbergHoffman.Strict.Improvement.RowConcentrationAux
