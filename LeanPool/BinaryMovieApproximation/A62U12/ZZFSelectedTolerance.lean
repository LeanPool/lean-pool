/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZESelectedCounter

/-! Quantified scale selection for the integrated threshold loss of the
reference counter. This is deliberately not TV of a stationary W-movie. -/

@[expose] public section
noncomputable section
namespace A62U12.Accuracy
open MeasureTheory Set Filter Real
open scoped NNReal
open A62U12.Physical
private theorem emeas (n : ℕ) (f : ℝ → ℕ → ℕ → ℝ) (h : ∀ x y, Measurable (fun t => f t x y)) :
    Measurable (fun t : ℝ => E n t.toNNReal (f t)) := by
  unfold E pairMean
  apply Measurable.tsum; intro x; apply Measurable.mul
  · unfold pm; fun_prop
  · apply Measurable.tsum; intro y; apply Measurable.mul
    · unfold pm; fun_prop
    · exact h x y
theorem chosen_meas (B J : ℕ) (D : Finset ℝ) (z : ℝ) :
    Measurable (fun t : ℝ => chosen B J D t.toNNReal z) := by
  have surv (i : ℕ) : Measurable (fun t : ℝ => survive B J D t.toNNReal i) := by
    apply Finset.measurable_fun_prod; intro j _; exact emeas _ _ (fun _ _ => measurable_const)
  have miss (i : ℕ) : Measurable (fun t : ℝ => missed B J D t.toNNReal z i) := by
    apply emeas; intro x y
    let r := readR B i x y
    by_cases g : gate D (width J i) r
    · simp [r] at g; simp [g,bit]
    · simp only [r] at g
      simp only [g,not_false_eq_true,true_and,bit]
      apply Measurable.ite _ measurable_const measurable_const
      have mh : Measurable (fun t : ℝ => (t.toNNReal:ℝ)) := by fun_prop
      exact ((measurableSet_le mh (measurable_const (a:=z))).inter
        (measurableSet_le (measurable_const (a:=z+0)) (measurable_const (a:=r)))).union
        ((measurableSet_le (measurable_const (a:=z)) mh).inter
        (measurableSet_le (measurable_const (a:=r)) (measurable_const (a:=z-0))))
  exact (Finset.measurable_fun_sum _ (fun i _ => (surv i).mul (miss i))).add
    ((surv J).mul (crossing_meas ..))
/-- Time-weighted integrated loss of the adaptive choice at threshold `z`. -/
def selectedLoss (B J : ℕ) (D : Finset ℝ) (z : ℝ) := ∫ t :
    ℝ in Ioi 0, wt t*chosen B J D t.toNNReal z
theorem selected_loss (B J : ℕ) (D : Finset ℝ) (z : ℝ) (hz : z ∈ D) :
    selectedLoss B J D z ≤ layers B J z := by
  let f (i : ℕ) (t : ℝ) := wt t*crossing (B*4^i) (4^i) t.toNNReal z (width J i)
  let g (t : ℝ) := wt t*crossing (B*4^J) (4^J) t.toNNReal z 0
  let F (t : ℝ) := (∑ i ∈ Finset.range J, f i t)+g t
  have hi i : IntegrableOn (f i) (Ioi 0) := error_integrable ..
  have hs := integrable_finsetSum (Finset.range J) (fun i _ => hi i)
  have hg : IntegrableOn g (Ioi 0) := error_integrable ..
  have hiF : IntegrableOn F (Ioi 0) := hs.add hg
  have bound (t : ℝ) (ht : 0≤t) : wt t*chosen B J D t.toNNReal z ≤ F t := by
    have b := mul_le_mul_of_nonneg_left (chosen_bound B J D t.toNNReal z hz) (wt_bounds ht).1
    simpa only [F,f,g,mul_add,Finset.mul_sum] using b
  have low (t : ℝ) (ht : 0≤t) : 0≤wt t*chosen B J D t.toNNReal z := by
    apply mul_nonneg (wt_bounds ht).1
    exact add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (live_range ..).1
      (bounded_E _ _ (fun _ _ => bit_range _)).1)) (mul_nonneg (live_range ..).1
        (crossing_range ..).1)
  have hm := (show Measurable wt by unfold wt; fun_prop).mul (chosen_meas B J D z)
  have hj : IntegrableOn (fun t : ℝ => wt t*chosen B J D t.toNNReal z) (Ioi 0) := by
    apply hiF.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    change ‖wt t*chosen B J D t.toNNReal z‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (low _ ht.out.le)]
    exact bound _ ht.out.le
  have e := integral_mono_ae hj hiF (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact bound _ ht.out.le)
  calc
    _ ≤ _ := e
    _ = _ := by unfold F; rw [integral_add hs hg,integral_finsetSum _ (fun i _ => hi i)]; rfl

theorem thresholds_accuracy (J : ℕ) {B : ℕ} (hB : 2 ^ (4 * J) ≤ B) (D : Finset ℝ) :
    ∑ z ∈ D, selectedLoss B J D z ≤ (D.card:ℝ)*2861*d J := by
  have h := Finset.sum_le_sum (s:=D) (fun z hz => (selected_loss B J D z hz).trans
    (schedule_accuracy J hB z))
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using h

/-- At depth J chosen from tolerance of the integrated threshold observable,
the inverse mesh is within a factor two of what this explicit bound needs. -/
theorem tolerance_depth (D : Finset ℝ) (C ε : ℝ) (hC : (D.card : ℝ) * 2861 ≤ C)
    (he : 0 < ε) (ec : ε ≤ C) :
    ∃ J : ℕ, (∀ B : ℕ, 2^(4*J)≤B → ∑ z ∈ D, selectedLoss B J D z ≤ ε) ∧
       (2:ℝ)^J ≤ 2*C/ε := by
  obtain ⟨k,lk,hk⟩ := exists_nat_pow_near (x:=C/ε) (y:=(2:ℝ))
    ((one_le_div he).mpr ec) (by norm_num)
  refine ⟨k+1,?_,?_⟩
  · intro B hB
    apply (thresholds_accuracy (k+1) hB D).trans
    apply (mul_le_mul_of_nonneg_right hC (d_pos _).le).trans
    unfold d; simp only [one_div,inv_pow,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    have c := (div_lt_iff₀ he).mp hk; linarith only [c]
  · rw [pow_succ]
    calc
      _ ≤ (C/ε)*2 := mul_le_mul_of_nonneg_right lk (by norm_num)
      _ = _ := by ring
end A62U12.Accuracy
