/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzztDeterministicHorizon
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZhPositiveDyson

/-! Supports the binary-movie formalization, beginning with `positive_route_test`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped ENNReal
variable {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W]
theorem positive_route_test (S : Mat Y) (G : W → Mat Y) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (Ψ :
    Mat Y →L[ℝ] ℝ)
    (hΨ : ∀ ls r, 0 ≤ Ψ (stratumM S G r ls)) :
    0≤Ψ (partialP S (∑ w,G w) (n+1) t) ∧
    positiveSimplex n t (fun ls r => ENNReal.ofReal (Ψ (stratumM S G r ls)))=
      ENNReal.ofReal (Ψ (partialP S (∑ w,G w) (n+1) t)) := by
  induction n generalizing t Ψ with
  | zero =>
    simpa [partialP,conv,positiveSimplex,stratumM] using hΨ [] t
  | succ n ih =>
    let B := partialP S (∑ w,G w) (n+1)
    let F (d : ℝ) (w : W) := Ψ (propM S d*G w*B (t-d))
    have fn (d : ℝ) (hd : d∈Icc 0 t) (w : W) : 0≤F d w ∧
        positiveSimplex n (t-d) (fun ls r => ENNReal.ofReal (Ψ (stratumM S G r
          ((d,w)::ls))))=ENNReal.ofReal (F d w) :=
      ih (t-d) (sub_nonneg.mpr hd.2) (Ψ.comp (ContinuousLinearMap.mul ℝ _ (propM S d*G w)))
        (fun ls r => hΨ ((d,w)::ls) r)
    let g (d : ℝ) := ∑ w,F d w
    have gc : Continuous g := by
      apply continuous_finsetSum;intro w _
      exact Ψ.continuous.comp (((continuous_prop S).mul continuous_const).mul
        ((partial_cont ..).comp (continuous_const.sub continuous_id)))
    have gn (d : ℝ) (hd : d∈Icc 0 t) : 0≤g d := Finset.sum_nonneg fun w _ => (fn d hd w).1
    rw [cap_gap_step]
    change 0≤Ψ (propM S t)+(∫ d in 0..t,g d) ∧ _=ENNReal.ofReal (Ψ (propM S t)+(∫ d in 0..t,g d))
    have ni : 0≤∫ d in 0..t,g d := intervalIntegral.integral_nonneg ht (fun x hx => gn x hx)
    refine ⟨add_nonneg (hΨ [] t) ni,?_⟩
    rw [positiveSimplex,ENNReal.ofReal_add (show 0≤Ψ (propM S t) from hΨ
      [] t) ni,intervalIntegral.integral_of_le ht,
      ofReal_integral_eq_lintegral_ofReal (gc.intervalIntegrable 0 t).1]
    · apply congrArg₂ (·+·) rfl;apply setLIntegral_congr_fun measurableSet_Ioc;intro d hd
      have hh : d∈Icc 0 t := ⟨hd.1.le,hd.2⟩
      dsimp only [g]
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ =>
        (fn d hh w).1)];exact Finset.sum_congr rfl (fun w _ => (fn d hh w).2)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with x hx
      exact gn x ⟨hx.1.le, hx.2⟩
theorem exhausted_positive_test (S : Mat Y) (G : W → Mat Y) (t : ℝ) (ht : 0 ≤ t) (Ψ : Mat Y →L[ℝ] ℝ)
    (pos : ∀ ls r, 0 ≤ Ψ (stratumM S G r ls)) :
    (⨆ n,positiveSimplex n t (fun ls r => ENNReal.ofReal (Ψ (stratumM S G r ls))))=
      ENNReal.ofReal (Ψ (propM (S+∑ j,G j) t)) := by
  apply iSup_eq_of_tendsto (simplex_monotone ..)
  simp_rw [fun n => (positive_route_test S G n t ht Ψ pos).2]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Ψ.continuous.continuousAt.tendsto.comp
    ((all_orders S (∑ j,G j) t ht).comp (tendsto_add_atTop_nat 1)))
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
theorem unroll_launch (k : Fin 3) (ls : List (ℝ × X)) (r : ℝ) :
    launchTest C (terminalJet k) (stratumM (stillGen C) (jumpJet C) r ls)=
    ∑ i,C.π i*(horizonD C 0 r i ls*horizonS C r i ls^k.val) := by
  rw [launch_apply,ordinaryJet];apply Finset.sum_congr rfl;intro i _;congr 1
  simpa [polyAt] using scored_route C 0 r ls k i
/-- Nonnegative all-strata (Lebesgue) integral, not a truncation at fixed jump count. -/
def wholeFisher (t : ℝ) : ℝ≥0∞ := ⨆ n,positiveSimplex n t fun ls r =>
  ENNReal.ofReal (∑ i,C.π i*((deriv (fun θ => horizonD C θ r i ls) 0)^2/horizonD C 0 r i ls))
omit [DecidableEq X] in
theorem whole_fisher_exact (t : ℝ) (ht : 0 ≤ t) :
    wholeFisher C t=ENNReal.ofReal (t*∑ i,C.π i*localEnergy C i) := by
  classical
  have val (ls : List (ℝ×X)) (r : ℝ) :
      (∑ i,C.π i*((deriv (fun θ => horizonD C θ r i ls) 0)^2/horizonD C 0 r i ls))=
      launchTest C (terminalJet 2) (stratumM (stillGen C) (jumpJet C) r ls) := by
    rw [unroll_launch];apply Finset.sum_congr rfl;intro i _;congr 1;rw [(horizon_deriv ..).deriv]
    by_cases h : horizonD C 0 r i ls=0
    · simp [h]
    · change _=horizonD C 0 r i ls*horizonS C r i ls^2
      field_simp
  have pos (ls : List (ℝ×X)) (r : ℝ) : 0≤launchTest C (terminalJet 2) (stratumM (stillGen C)
    (jumpJet C) r ls) := by
    rw [←val];exact Finset.sum_nonneg fun i _ => mul_nonneg (C.positive i).le
      (div_nonneg (sq_nonneg _) (horizon_density_nonnegative C 0 (by norm_num) ..))
  simp only [wholeFisher,val,exhausted_positive_test _ _ t ht _ pos]
  exact congrArg ENNReal.ofReal (stationary_horizon_square C t)
omit [DecidableEq X] in
theorem whole_mass (θ t : ℝ) (h : |θ| < 1) (ht : 0 ≤ t) :
    (⨆ n, positiveSimplex n t fun ls r => ENNReal.ofReal (∑ i, C.π i * horizonD C θ r i ls)) =
      1 := by
  classical
  let D := asTilt C θ h
  have val (ls : List (ℝ × X)) (r : ℝ) :
    (∑ i, C.π i * horizonD C θ r i ls) =
      launchTest D (terminalJet 0) (stratumM (stillGen D) (jumpJet D) r ls) :=
    by rw [unroll_launch]; simp [D, tilt_density]; rfl
  have pos (ls : List (ℝ × X)) (r : ℝ) :
    0 ≤ launchTest D (terminalJet 0) (stratumM (stillGen D) (jumpJet D) r ls) := by
    rw [← val];
    exact
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (C.positive i).le (horizon_density_nonnegative C θ h ..)
  simp only [val, exhausted_positive_test _ _ t ht _ pos]
  exact (congrArg ENNReal.ofReal (stationary_horizon_mass D t)).trans ENNReal.ofReal_one
omit [DecidableEq X] in
theorem whole_fisher_entropy (t : ℝ) (ht : 0 ≤ t) : 2*(wholeFisher C t).toReal≤t*dissipation C := by
  classical
  have en : 0≤∑ i,C.π i*localEnergy C i := Finset.sum_nonneg fun i _ => mul_nonneg (C.positive i).le
    (Finset.sum_nonneg fun j _ => mul_nonneg (C.nonneg i j) (sq_nonneg _))
  rw [whole_fisher_exact C t ht,ENNReal.toReal_ofReal (mul_nonneg ht en)]
  obtain ⟨I,h,bound⟩ := deterministic_horizon_entropy C t ht
  rwa [←tendsto_nhds_unique h (deterministic_horizon_fisher C t ht)]
end A62U12.Ideal
