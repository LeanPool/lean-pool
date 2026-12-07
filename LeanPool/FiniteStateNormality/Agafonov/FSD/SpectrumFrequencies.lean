/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumAverages
public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumCycleCounts
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import LeanPool.FiniteStateNormality.Agafonov.RealNormality

/-!
# Sliding frequencies of the rational spectrum sequence

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
The distribution of any finite sliding window is a mixture of the fair law
and the all-zero word. At rate one this gives Borel normality.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology
open scoped BigOperators

private theorem sum_complete_cycles (f : ℕ → ℝ) (c m : ℕ) (d : ℝ)
    (h : ∀ t < m, |∑ j ∈ Finset.range c, f (t * c + j)| ≤ d) :
    |∑ i ∈ Finset.range (m * c), f i| ≤ m * d := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h₀ := ih (fun t ht => h t (by omega))
      have h₁ := h m (by omega)
      rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_succ, add_mul, one_mul]
      exact (abs_add_le _ _).trans (add_le_add h₀ h₁)

private theorem sum_partial_cycle (f : ℕ → ℝ) (c l : ℕ) (hc : 0 < c) (d : ℝ)
    (h : ∀ t, (t + 1) * c ≤ l → |∑ j ∈ Finset.range c, f (t * c + j)| ≤ d)
    (hf : ∀ i, |f i| ≤ 1) :
    |∑ i ∈ Finset.range l, f i| ≤ (l / c : ℕ) * d + c := by
  let q := l / c
  let t := l % c
  have h₀ : q * c + t = l := by
    simpa only [Nat.mul_comm q c, Nat.add_comm] using Nat.mod_add_div l c
  have h₁ : t < c := Nat.mod_lt _ hc
  have h₂ : ∀ j < q, (j + 1) * c ≤ l := by
    intro j hj
    have hp := Nat.mul_le_mul_right c (show j + 1 ≤ q by omega)
    omega
  conv_lhs => rw [← h₀, Finset.sum_range_add]
  refine (abs_add_le _ _).trans (add_le_add (sum_complete_cycles f c q d
    (fun j hj => h j (h₂ j hj))) ?_)
  calc
    _ ≤ ∑ i ∈ Finset.range t, |f (q * c + i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => hf _)
    _ ≤ (c : ℝ) := by simpa using (Nat.cast_le.mpr h₁.le : (t : ℝ) ≤ c)

private noncomputable def mixMass (r : ℚ) {k : ℕ} (w : Fin k → Fin 2) : ℝ :=
  (r : ℝ) * ((2 : ℝ) ^ k)⁻¹ + (1 - (r : ℝ)) * (if w = (fun _ => 0) then 1 else 0)

private theorem mixMass_mem {k : ℕ} (r : ℚ) (hr : 0 ≤ r) (h₁ : r ≤ 1)
    (w : Fin k → Fin 2) : 0 ≤ mixMass r w ∧ mixMass r w ≤ 1 := by
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have h₁R : (r : ℝ) ≤ 1 := by exact_mod_cast h₁
  have h : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hm := mul_le_mul_of_nonneg_left h hrR
  have hn : 0 ≤ (r : ℝ) * ((2 : ℝ) ^ k)⁻¹ := mul_nonneg hrR (by positivity)
  unfold mixMass
  split <;> simp only [mul_one, mul_zero, add_zero] <;> constructor <;> linarith

private theorem stage_hit_error {k : ℕ} (r : ℚ) (hr : 0 ≤ r) (h₁ : r ≤ 1)
    (w : Fin k → Fin 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ l ≤ 2 ^ m,
      |∑ i ∈ Finset.range l, (spectrumHit r w (spectrumStageStart m + i) - mixMass r w)| ≤
        δ * (2 : ℝ) ^ m := by
  have hB : Tendsto (fun m => (spectrumWidth m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp spectrumWidth_tendsto
  have hB' : Tendsto (fun m => (2 * (k : ℝ) + 1) / spectrumWidth m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB
  have htail := spectrumCycleLength_relative_tendsto r hr h₁
  have hδ₂ : 0 < δ / 2 := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hB'.eventually (Iio_mem_nhds hδ₂))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htail.eventually (Iio_mem_nhds hδ₂))
  refine ⟨max M₀ M₁, fun m hm l hl => ?_⟩
  let C := spectrumCycleLength r m
  let R := (2 : ℝ) ^ spectrumDataWidth r m
  let f i := spectrumHit r w (spectrumStageStart m + i) - mixMass r w
  let d := (2 * (k : ℝ) + 1) * R
  have hc : 0 < C := Nat.mul_pos (spectrumWidth_pos _) (by positivity)
  have hC : (C : ℝ) = (spectrumWidth m : ℝ) * R := by
    simp [C, R, spectrumCycleLength]
  have hBpos : 0 < (spectrumWidth m : ℝ) := by exact_mod_cast spectrumWidth_pos m
  have hbound : d ≤ δ / 2 * C := by
    have he : (2 * (k : ℝ) + 1) / spectrumWidth m < δ / 2 :=
      hM₀ m ((le_max_left _ _).trans hm)
    have he' := (div_lt_iff₀ hBpos).mp he
    rw [hC, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he'.le (by dsimp [R]; positivity)
  have htail' : (C : ℝ) ≤ δ / 2 * (2 : ℝ) ^ m := by
    have he : (C : ℝ) / 2 ^ m < δ / 2 := hM₁ m ((le_max_right _ _).trans hm)
    exact ((div_lt_iff₀ (by positivity)).mp he).le
  have hf (i : ℕ) : |f i| ≤ 1 := by
    have hlo := spectrumHit_nonneg r w (spectrumStageStart m + i)
    have hhi := spectrumHit_le_one r w (spectrumStageStart m + i)
    have hmix := mixMass_mem r hr h₁ w
    dsimp only [f]
    rw [abs_le]
    constructor <;> linarith [hmix.1, hmix.2]
  have hcycle (t : ℕ) (ht : (t + 1) * C ≤ l) :
      |∑ j ∈ Finset.range C, f (t * C + j)| ≤ d := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact spectrum_cycle_error r hr h₁ m t w (ht.trans hl)
  have hsum := sum_partial_cycle f C l hc d hcycle hf
  have hq : ((l / C : ℕ) : ℝ) * C ≤ (2 : ℝ) ^ m := by
    exact_mod_cast ((Nat.div_mul_le_self l C).trans hl)
  calc
    _ ≤ ((l / C : ℕ) : ℝ) * d + C := hsum
    _ ≤ (δ / 2) * (2 : ℝ) ^ m + (δ / 2) * (2 : ℝ) ^ m := by
      apply add_le_add _ htail'
      calc
        _ ≤ ((l / C : ℕ) : ℝ) * (δ / 2 * C) :=
          mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
        _ = δ / 2 * (((l / C : ℕ) : ℝ) * C) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ₂.le
    _ = _ := by ring

private theorem wordCount_eq_sum_spectrumHit {k : ℕ} (r : ℚ) (w : Fin k → Fin 2) (n : ℕ) :
    (wordCount (fun i => encodeBit (rationalSpectrumSequence r i)) (List.ofFn w) n : ℝ) =
      ∑ i ∈ Finset.range n, spectrumHit r w i := by
  induction n with
  | zero => simp [wordCount]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [wordCount, List.range_succ, List.countP_append, Nat.cast_add]
      congr 1
      simp only [spectrumHit, List.countP_cons, List.countP_nil, List.length_ofFn,
        prefixList, List.ofFn_injective.eq_iff, Fin.val_cast, decide_eq_true_eq]
      split <;> norm_num [*]

/-- All sliding cylinder masses converge to the fair/zero mixture. -/
theorem spectrumFrequencies_tendsto (r : ℚ) (hr : 0 ≤ r) (h₁ : r ≤ 1)
    (k : ℕ) (w : Fin k → Fin 2) :
    Tendsto (fun n => empiricalLaw (fun i => encodeBit (rationalSpectrumSequence r i)) n k w) atTop
      (𝓝 ((r : ℝ) * ((2 : ℝ) ^ k)⁻¹ + (1 - (r : ℝ)) * (if w = (fun _ => 0) then 1 else 0))) := by
  let p := mixMass r w
  change Tendsto _ _ (𝓝 p)
  have h := tendsto_spectrum_stage_averages (fun i => spectrumHit r w i - p)
    (stage_hit_error r hr h₁ w)
  have ht := h.add (tendsto_const_nhds (x := p))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  change (∑ i ∈ Finset.range n, (spectrumHit r w i - p)) / (n : ℝ) + p = _
  simp only [empiricalLaw, wordCount_eq_sum_spectrumHit, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- At rate one, each sliding word has its uniform frequency. -/
theorem spectrumNormal_holds : spectrumNormalStatement := by
  unfold spectrumNormalStatement
  apply (isNormal_iff_blockFrequency_tendsto (by decide : 0 < 2)).mpr
  intro v
  let w : Fin v.length → Fin 2 := fun i => v[i]
  have hw : List.ofFn w = v := by simp [w]
  have h := spectrumFrequencies_tendsto 1 (by norm_num) le_rfl v.length w
  simpa only [empiricalLaw, hw, wordCount_fin_eq_blockCount, Rat.cast_one, one_mul,
    sub_self, zero_mul, add_zero, Nat.cast_ofNat] using h

end Agafonov.FSD
