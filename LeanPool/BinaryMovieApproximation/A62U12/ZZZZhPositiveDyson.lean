/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZgKilledMovie

/-! Positive ordered-simplex integrals in the actual gap variable, including
the initial and terminal limits. Connect nonnegative movie weights to the
Bochner-valued Duhamel expansion without a change-of-coordinates premise. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow A62U12.Palm A62U12.Physical Matrix
  NormedSpace Filter
open scoped ENNReal NNReal Matrix.Norms.Operator Topology
variable {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W]
/-- All entries of the matrix are nonnegative. -/
def positiveM (K : Mat Y) := ∀ i j,0≤K i j
omit [DecidableEq Y] in
theorem nonneg_compose {B C : Mat Y} (hb : positiveM B) (hc : positiveM C) : positiveM (B*C) := by
  intro i j;exact Finset.sum_nonneg (fun k _ => mul_nonneg (hb i k) (hc k j))
theorem cap_gap_step (S : Mat Y) (G : W → Mat Y) (n : ℕ) (t : ℝ) (Ψ : Mat Y →L[ℝ] ℝ) :
    Ψ (partialP S (∑ w,G w) (n+1) t)=Ψ (propM S t)+
    ∫ d in 0..t,∑ w,Ψ (propM S d*G w*partialP S (∑ w,G w) n (t-d)) := by
  let B := partialP S (∑ w,G w) n
  let g (d : ℝ) := propM S d*(∑ w,G w)*B (t-d)
  have hB : Continuous B := partial_cont ..
  have cont : Continuous g := ((continuous_prop S).mul continuous_const).mul (hB.comp
    (continuous_const.sub continuous_id))
  rw [partialP,map_add];congr 1
  have rev := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t) g t
  simp only [sub_zero,sub_self] at rev
  change Ψ (∫ x in 0..t,propM S (t-x)*(∑ w,G w)*B x)=_
  rw [show (∫ x in 0..t,propM S (t-x)*(∑ w,G w)*B x) = ∫ x in 0..t,g x by simpa [g] using rev]
  calc
    Ψ (∫ x in 0..t, g x) = (∫ x in 0..t, Ψ (g x)) :=
      (Ψ.intervalIntegral_comp_comm (cont.intervalIntegrable (μ := volume) 0 t)).symm
    _ = _ := by simp only [g, Finset.mul_sum, Finset.sum_mul, map_sum, B]
theorem simplex_semigroup (S : Mat Y) (G : W → Mat Y)
    (hS : ∀ t, 0 ≤ t → positiveM (propM S t)) (hG : ∀ w, positiveM (G w)) (n : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (Ψ : Mat Y →L[ℝ] ℝ) (hΨ : ∀ K, positiveM K → 0 ≤ Ψ K) :
    0 ≤ Ψ (partialP S (∑ w, G w) (n + 1) t) ∧
      positiveSimplex n t (fun ls r => ENNReal.ofReal (Ψ (stratumM S G r ls))) =
        ENNReal.ofReal (Ψ (partialP S (∑ w, G w) (n + 1) t)) := by
  induction n generalizing t Ψ with
  | zero => simpa [partialP, conv, positiveSimplex, stratumM] using hΨ _ (hS t ht)
  | succ n ih =>
    let B := partialP S (∑ w, G w) (n + 1)
    let F (d : ℝ) (w : W) := Ψ (propM S d * G w * B (t - d))
    have fn (d : ℝ) (hd : d ∈ Icc 0 t) (w : W) :
      0 ≤ F d w ∧
        positiveSimplex n (t - d)
            (fun ls r => ENNReal.ofReal (Ψ (stratumM S G r ((d, w) :: ls)))) =
          ENNReal.ofReal (F d w) :=
      ih (t - d) (sub_nonneg.mpr hd.2)
        (Ψ.comp (ContinuousLinearMap.mul ℝ _ (propM S d * G w)))
        (fun K h => hΨ _ (nonneg_compose (nonneg_compose (hS d hd.1) (hG w)) h))
    let g (d : ℝ) := ∑ w, F d w
    have gc : Continuous g := by
      apply continuous_finsetSum; intro w _
      exact
        Ψ.continuous.comp
          (((continuous_prop S).mul continuous_const).mul
            ((partial_cont ..).comp (continuous_const.sub continuous_id)))
    have gn (d : ℝ) (hd : d ∈ Icc 0 t) : 0 ≤ g d := Finset.sum_nonneg fun w _ => (fn d hd w).1
    rw [cap_gap_step]
    change
      0 ≤ Ψ (propM S t) + (∫ d in 0..t, g d) ∧
        _ = ENNReal.ofReal (Ψ (propM S t) + (∫ d in 0..t, g d))
    have ni : 0 ≤ ∫ d in 0..t, g d :=
      intervalIntegral.integral_nonneg ht (fun x hx => gn x hx)
    refine ⟨add_nonneg (hΨ _ (hS t ht)) ni, ?_⟩
    rw [positiveSimplex, ENNReal.ofReal_add (hΨ _ (hS t ht)) ni,
      intervalIntegral.integral_of_le ht,
      ofReal_integral_eq_lintegral_ofReal (gc.intervalIntegrable 0 t).1]
    · apply congrArg₂ (· + ·) rfl; apply setLIntegral_congr_fun measurableSet_Ioc; intro d hd
      have hh : d ∈ Icc 0 t := ⟨hd.1.le, hd.2⟩
      dsimp only [g]
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => (fn d hh w).1)];
      exact Finset.sum_congr rfl (fun w _ => (fn d hh w).2)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with x
        hx
      exact gn x ⟨hx.1.le, hx.2⟩
theorem simplex_monotone (t : ℝ) (F : List (ℝ × W) → ℝ → ℝ≥0∞) :
    Monotone (fun n => positiveSimplex n t F) := by
  apply monotone_nat_of_le_succ; intro n
  induction n generalizing F t with
  | zero => exact le_add_right le_rfl
  | succ n ih =>
    rw [positiveSimplex, positiveSimplex]; apply add_le_add_right
    apply lintegral_mono; intro d; exact Finset.sum_le_sum (fun w _ => ih _ _)
theorem unrestricted_simplex (S : Mat Y) (G : W → Mat Y)
    (hS : ∀ t, 0 ≤ t → positiveM (propM S t)) (hG : ∀ w, positiveM (G w)) (t : ℝ) (ht : 0 ≤ t)
    (Ψ : Mat Y →L[ℝ] ℝ) (hΨ : ∀ K, positiveM K → 0 ≤ Ψ K) :
    (⨆ n, positiveSimplex n t (fun ls r => ENNReal.ofReal (Ψ (stratumM S G r ls)))) =
      ENNReal.ofReal (Ψ (exp (t • (S + ∑ w, G w)))) := by
  apply iSup_eq_of_tendsto (simplex_monotone ..)
  simp_rw [fun n => (simplex_semigroup S G hS hG n t ht Ψ hΨ).2]
  exact
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Ψ.continuous.continuousAt.tendsto.comp
        ((all_orders S (∑ w, G w) t ht).comp (tendsto_add_atTop_nat 1)))
end A62U12.Path
