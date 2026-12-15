/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowConcentrationAuxBasic

/-! Concentration estimates for rows in a road field. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.RowConcentrationAux

/-- Supremum of the marked-point count over lists with total travel at most `R`. -/
noncomputable def sparseMax {Ω : Type*} (A : ℤ × ℤ → Set Ω) (R : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (L : List (ℤ × ℤ))
    (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) L ((0, 0) :: L)).sum ≤
      (R : ℤ)),
    ∑ z ∈ L.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω

lemma count_eq_sum {Ω : Type*} (A : ℤ × ℤ → Set Ω) (ω : Ω)
    (L : List (ℤ × ℤ)) (hL : L.Nodup) :
    open scoped Classical in
    ENNReal.ofReal ((L.filter fun z => decide (ω ∈ A z)).length : ℝ) =
      ∑ z ∈ L.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω := by
  classical
  induction L with
  | nil => simp
  | cons z L ih =>
    have hz := (List.nodup_cons.1 hL).1
    have ht := (List.nodup_cons.1 hL).2
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hz)]
    by_cases h : ω ∈ A z
    · simp [h, Nat.cast_add, ENNReal.ofReal_add, ih ht, Set.indicator_of_mem, add_comm]
    · simp [h, ih ht, Set.indicator_of_notMem]

lemma recorded_count_le {Ω : Type*} (A : ℤ × ℤ → Set Ω) (ω : Ω)
    (b N : ℕ) (hb : 0 < b) (k : ℕ → ℤ) (δ : ℝ) (R : ℕ)
    (hvar : ((|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) : ℝ) ≤ δ * N)
    (hR : ((N / b : ℕ) : ℝ) + δ * N ≤ R) :
    open scoped Classical in
    ENNReal.ofReal (((List.range (N / b)).filter fun v : ℕ => decide (ω ∈ A ((v : ℤ),
      k (v * b)))).length : ℝ) ≤
      sparseMax A R ω := by
  classical
  obtain ⟨hnd, htravel⟩ := row_recorded_travel b N hb k δ hvar
  let L := (List.range (N / b)).map fun v : ℕ => ((v : ℤ), k (v * b))
  have hc : ENNReal.ofReal (((List.range (N / b)).filter fun v : ℕ => decide (ω ∈ A ((v : ℤ),
    k (v * b)))).length : ℝ) =
      ∑ z ∈ L.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω := by
    rw [← count_eq_sum A ω L hnd]
    simp only [L, List.filter_map, List.length_map]
    rfl
  rw [hc]
  apply le_iSup_of_le L
  apply le_iSup_of_le (show (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|)
      L ((0, 0) :: L)).sum ≤ (R : ℤ) from by exact_mod_cast htravel.trans hR)
  exact le_rfl

lemma budget_bound (b N : ℕ) (hb : 0 < b) {δ : ℝ} (hδ : δ ≤ 1 / (b : ℝ)) :
    ((N / b : ℕ) : ℝ) + δ * N ≤ (2 * (N / b) + 1 : ℕ) := by
  have hrem : (N : ℝ) < ((N / b : ℕ) : ℝ) * b + b := by
    exact_mod_cast (show N < N / b * b + b from Nat.lt_div_mul_add hb)
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hδN := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hdiv : (1 / (b : ℝ)) * N ≤ ((N / b : ℕ) : ℝ) + 1 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hbR]
    nlinarith only [hrem.le]
  push_cast
  linarith only [hδN, hdiv]

lemma budget_size (b N : ℕ) (hb : 0 < b) (hN : b ≤ N) :
    ((2 * (N / b) + 1 : ℕ) : ℝ) + 1 ≤ 4 * N / (b : ℝ) := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hDb : ((N / b : ℕ) : ℝ) * b ≤ N := by exact_mod_cast Nat.div_mul_le_self N b
  have hNb : (b : ℝ) ≤ N := by exact_mod_cast hN
  rw [le_div_iff₀ hbR]
  push_cast
  nlinarith only [hDb, hNb]

lemma expectation_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℤ → ℤ → Ω → ℝ) (B t m δ η C p : ℝ)
    (hB : 0 ≤ B) (ht : 0 ≤ t) (hm : |m| ≤ B) (hbd : ∀ i k ω, |W i k ω| ≤ B)
    (b N R : ℕ) (hb : 0 < b) (hR : ((N / b : ℕ) : ℝ) + δ * N ≤ R)
    (hsp : ∫⁻ ω, sparseMax (fun z => {ω | t < |(∑ i ∈ Finset.Ico (z.1 * (b : ℤ))
      (z.1 * (b : ℤ) + b), W i z.2 ω) / (b : ℝ) - m|}) R ω ∂P ≤
      ENNReal.ofReal (C * ((R : ℝ) + 1) * Real.sqrt p)) :
    ∫⁻ ω, ⨆ (k : ℕ → ℤ) (O : Finset ℕ)
      (_ : O ⊆ Finset.range N ∧
        ((|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) : ℝ) ≤ δ * N ∧
        (O.card : ℝ) ≤ η * N),
      ENNReal.ofReal |∑ i ∈ Finset.range N \ O, (W (i : ℤ) (k i) ω - m)| ∂P ≤
      ENNReal.ofReal (t * N + 2 * B * ((b : ℝ) * δ * N + b + η * N)) +
        ENNReal.ofReal (2 * B * b) * ENNReal.ofReal (C * ((R : ℝ) + 1) * Real.sqrt p) := by
  classical
  let A : ℤ × ℤ → Set Ω := fun z => {ω | t < |(∑ i ∈ Finset.Ico (z.1 * (b : ℤ))
    (z.1 * (b : ℤ) + b), W i z.2 ω) / (b : ℝ) - m|}
  let a := t * N + 2 * B * ((b : ℝ) * δ * N + b + η * N)
  let c := 2 * B * b
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal a + ENNReal.ofReal c * sparseMax A R ω ∂P := by
          apply lintegral_mono
          intro ω
          refine iSup_le fun k => iSup_le fun O => iSup_le fun h => ?_
          have hdisc := row_block_discrepancy B t m δ η hB ht hm b N hb
            (fun i k => W i k ω) (fun i k => hbd i k ω) k O h.1 h.2.1 h.2.2
          have hcount := recorded_count_le A ω b N hb k δ R h.2.1 hR
          have hc : 0 ≤ c := by dsimp [c]; positivity
          calc _ ≤ ENNReal.ofReal (a + c *
                (((List.range (N / b)).filter fun v : ℕ => decide (ω ∈ A ((v : ℤ),
                  k (v * b)))).length : ℝ)) := by
                  apply ENNReal.ofReal_le_ofReal
                  simp only [a, c, A, Set.mem_ofPred_eq]
                  linarith only [hdisc]
               _ ≤ ENNReal.ofReal a + ENNReal.ofReal (c *
                (((List.range (N / b)).filter fun v : ℕ => decide (ω ∈ A ((v : ℤ),
                  k (v * b)))).length : ℝ)) :=
                  ENNReal.ofReal_add_le
               _ = ENNReal.ofReal a + ENNReal.ofReal c * ENNReal.ofReal
                (((List.range (N / b)).filter fun v : ℕ => decide (ω ∈ A ((v : ℤ),
                  k (v * b)))).length : ℝ) := by
                  rw [ENNReal.ofReal_mul hc]
               _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hcount _)
       _ = ENNReal.ofReal a + ENNReal.ofReal c * ∫⁻ ω, sparseMax A R ω ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp only [lintegral_const, measure_univ, mul_one]
       _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hsp _)

end AhlbergHoffman.Strict.Improvement.RowConcentrationAux
