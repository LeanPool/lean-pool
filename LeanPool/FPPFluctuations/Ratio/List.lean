/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Ratio.Core.Cells

/-! Compact minima for closed-cell lists and coercivity of the crossing problem. -/

@[expose] public section

noncomputable section

open Set MeasureTheory FPPFluctuations.Arr

namespace FPPFluctuations.Ratio

/-- Step fields along a partition with `n` equal steps. -/
abbrev RatioSteps (n : ℕ) := Fin n → FieldMap

/-- A list of crossing coordinates, including the two endpoints. -/
abbrev RatioCrossings (n : ℕ) := Fin (n + 1) → ℝ

/-- The normalized error on a pair of cells. -/
def ratioError {n : ℕ} (B : ℝ) (f : RatioSteps n) (i : Fin n) (j k : ℤ) : ℝ :=
  ratioCellSup (f i) (1 / n) (Real.sqrt (B / n)) j k / B

theorem measurable_ratioError {n : ℕ} (B : ℝ) (i : Fin n) (j k : ℤ) :
    Measurable (fun f : RatioSteps n => ratioError B f i j k) :=
  (((continuous_ratioCellSup _ _ _ _).comp (continuous_apply i)).div_const _).measurable

theorem ratioError_nonneg {n : ℕ} {B : ℝ} (hB : 0 < B) (f : RatioSteps n)
    (i : Fin n) (j k : ℤ) : 0 ≤ ratioError B f i j k :=
  div_nonneg (ratioCellSup_nonneg _ _ (Real.sqrt_nonneg _) _ _) hB.le

/-- The cost along a list of crossing positions. -/
def ratioCost {n : ℕ} (f : RatioSteps n) (z : RatioCrossings n) : ℝ :=
  ∑ i : Fin n, f i (z i.castSucc, z i.succ)

theorem continuous_ratioCost {n : ℕ} :
    Continuous (fun q : RatioSteps n × RatioCrossings n => ratioCost q.1 q.2) := by
  unfold ratioCost
  apply continuous_finsetSum
  intro i _
  exact continuous_eval.comp
    (((continuous_apply i).comp continuous_fst).prodMk
      (((continuous_apply i.castSucc).comp continuous_snd).prodMk
        ((continuous_apply i.succ).comp continuous_snd)))

/-- The crossings with zero endpoints. -/
def ratioLoops (n : ℕ) : Set (RatioCrossings n) :=
  {z | z 0 = 0 ∧ z (Fin.last n) = 0}

/-- Replace the endpoints by zero. -/
def ratioClose {n : ℕ} {𝕜 : Type*} [Zero 𝕜] (z : Fin (n + 1) → 𝕜) :
    Fin (n + 1) → 𝕜 := fun a => if a = 0 ∨ a = Fin.last n then 0 else z a

theorem ratioClose_mem {n : ℕ} (z : RatioCrossings n) : ratioClose z ∈ ratioLoops n := by
  simp [ratioClose, ratioLoops]

theorem ratioClose_eq {n : ℕ} {z : RatioCrossings n} (hz : z ∈ ratioLoops n) :
    ratioClose z = z := by
  funext a
  rcases eq_or_ne a 0 with rfl | ha
  · simp [ratioClose, hz.1]
  rcases eq_or_ne a (Fin.last n) with rfl | hb
  · simp [ratioClose, hz.2]
  simp [ratioClose, ha, hb]

theorem continuous_ratioClose {n : ℕ} :
    Continuous (ratioClose : RatioCrossings n → RatioCrossings n) := by
  apply continuous_pi
  intro a
  by_cases ha : a = 0 ∨ a = Fin.last n
  · simpa only [ratioClose, ite_eq_left ha] using (continuous_const (y := (0 : ℝ)))
  · simpa only [ratioClose, ite_eq_right ha] using (continuous_apply a : Continuous (fun z :
    RatioCrossings n => z a))

/-- The rational crossing infimum for the cost between zero endpoints. -/
def ratioValue {n : ℕ} (f : RatioSteps n) : ℝ :=
  ⨅ q : (Fin (n + 1) → ℚ), ratioCost f (ratioClose fun a => (q a : ℝ))

theorem measurable_ratioValue {n : ℕ} : Measurable (ratioValue : RatioSteps n → ℝ) := by
  unfold ratioValue
  apply Measurable.iInf
  intro q
  let z : RatioCrossings n := ratioClose fun a => (q a : ℝ)
  exact ((continuous_ratioCost (n := n)).comp
    (continuous_id.prodMk (continuous_const (y := z)))).measurable

theorem ratioValue_eq_of_min {n : ℕ} {f : RatioSteps n} {v : ℝ}
    (hlower : ∀ z ∈ ratioLoops n, v ≤ ratioCost f z)
    (hatt : ∃ z ∈ ratioLoops n, ratioCost f z = v) : ratioValue f = v := by
  have hb : BddBelow (range fun q : Fin (n + 1) → ℚ =>
      ratioCost f (ratioClose fun a => (q a : ℝ))) :=
    ⟨v, by rintro _ ⟨q, rfl⟩; exact hlower _ (ratioClose_mem _)⟩
  apply le_antisymm _ (le_ciInf fun q => hlower _ (ratioClose_mem _))
  obtain ⟨z, hz, rfl⟩ := hatt
  have hd : DenseRange (fun q : Fin (n + 1) → ℚ => fun a => (q a : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have hc : Continuous (fun z : RatioCrossings n => ratioCost f (ratioClose z)) :=
    continuous_ratioCost.comp (continuous_const.prodMk continuous_ratioClose)
  have hh : ∀ u : RatioCrossings n, ratioValue f ≤ ratioCost f (ratioClose u) :=
    fun u => hd.induction_on u (isClosed_le continuous_const hc) fun q => ciInf_le hb q
  change ratioValue f ≤ ratioCost f z
  simpa only [ratioClose_eq hz] using hh z

/-- Jump-square energy of a cell list. -/
def ratioEnergy {n : ℕ} (j : Fin (n + 1) → ℤ) : ℝ :=
  ∑ i : Fin n, (((j i.succ : ℤ) : ℝ) - (j i.castSucc : ℝ)) ^ 2

theorem ratioEnergy_nonneg {n : ℕ} (j : Fin (n + 1) → ℤ) :
    0 ≤ ratioEnergy j := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem abs_label_le_ratioEnergy {n : ℕ} (j : Fin (n + 1) → ℤ) (hj : j 0 = 0)
    (a : Fin (n + 1)) : |(j a : ℝ)| ≤ (a.val : ℝ) * ratioEnergy j := by
  induction a using Fin.induction with
  | zero => simp [hj]
  | succ i ih =>
    let d : ℤ := j i.succ - j i.castSucc
    have hd : |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
      have hh : |d| ≤ d ^ 2 := by
        by_cases hd : d = 0
        · simp [hd]
        have hp : 0 < |d| := abs_pos.mpr hd
        have hnat : 0 ≤ |d| - 1 := by omega
        clear hp hd
        have hh := mul_nonneg (abs_nonneg d) hnat
        rw [← sq_abs d]
        nlinarith only [hh]
      exact_mod_cast hh
    have hterm : (d : ℝ) ^ 2 ≤ ratioEnergy j := by
      simpa only [d, Int.cast_sub, ratioEnergy] using
        (Finset.single_le_sum (f := fun a : Fin n =>
          ((j a.succ : ℝ) - (j a.castSucc : ℝ)) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i))
    have hadd : (j i.succ : ℝ) = (j i.castSucc : ℝ) + (d : ℝ) := by
      simp only [d, Int.cast_sub]
      ring
    rw [hadd, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le ..).trans (add_le_add ih (hd.trans hterm))

theorem ratioCost_lower {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B) (f : RatioSteps n)
    (j : Fin (n + 1) → ℤ) (z : RatioCrossings n)
    (hz : ∀ a, z a ∈ ratioCell (Real.sqrt (B / n)) (j a)) :
    ratioEnergy j / 4 - n / 2 - (∑ i, ratioError B f i (j i.castSucc) (j i.succ)) ≤
      ratioCost f z / B := by
  have hterm (i : Fin n) :
      (((j i.succ : ℝ) - (j i.castSucc : ℝ)) ^ 2 / 4 - 1 / 2) -
        ratioError B f i (j i.castSucc) (j i.succ) ≤ f i (z i.castSucc, z i.succ) / B := by
    have h := ratio_kinetic_cell_lower hn hB (hz i.castSucc) (hz i.succ)
    have hc := neg_abs_le (f i (z i.castSucc, z i.succ) - kin (1 / (n : ℝ)) (z i.castSucc) (z
      i.succ))
    have ha := abs_sub_kin_le_ratioCellSup (f i) (1 / (n : ℝ)) (hz i.castSucc) (hz i.succ)
    unfold ratioError
    apply (le_div_iff₀ hB).mpr
    rw [sub_mul, div_mul_cancel₀ _ hB.ne']
    linarith only [h, hc, ha]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  simpa only [ratioCost, ratioEnergy, mul_one] using hh

end FPPFluctuations.Ratio
