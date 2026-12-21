/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.MixtureClosure
public import LeanPool.BinaryMovieApproximation.U12B197.RestrictProject

/-! Genuine unnormalized entropy price controls every compact
continuous variational test. The tests pass through joint weak
limits before any regularity of the limiting RN derivative is known. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory U12B197
noncomputable section




open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Bounded continuous test obtained by exponentiating the original test minus one. -/
def expTestShift (g : ℝ≥0∞ →ᵇ ℝ) : ℝ≥0∞→ᵇℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s=>Real.exp (g s-1),
    Real.continuous_exp.comp (g.continuous.sub continuous_const)⟩

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Difference of the linear test integral under the first measure and the exponential test
integral under the second. -/
def d0Test (A B : FiniteMeasure ℝ≥0∞) (g : ℝ≥0∞ →ᵇ ℝ) : ℝ :=
  (∫ s,g s ∂(A:Measure ℝ≥0∞))-(∫ s,expTestShift g s ∂(B:Measure ℝ≥0∞))

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem d0_young {p : ℝ} (p0 : 0 ≤ p) (c : ℝ) :
    p*c-Real.exp (c-1)≤p*Real.log p := by
  rcases p0.eq_or_lt with eq|pp
  · subst p
    simp only [zero_mul,zero_sub]
    exact neg_nonpos.mpr (Real.exp_pos _).le
  have e := Real.exp_pos (c-1)
  have T := Real.log_le_sub_one_of_pos (div_pos e pp)
  rw [Real.log_div e.ne' pp.ne',Real.log_exp] at T
  have N : p*(Real.exp (c-1)/p-1)=Real.exp (c-1)-p := by
    field_simp
  have L := mul_le_mul_of_nonneg_left T pp.le
  rw [N] at L
  linarith

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem d0Test_le_logEntropy (A B : FiniteMeasure ℝ≥0∞)
    (fin : finiteLLR (A : Measure ℝ≥0∞) (B : Measure ℝ≥0∞)) (g : ℝ≥0∞ →ᵇ ℝ) :
    d0Test A B g≤logEntropy (A:Measure ℝ≥0∞) (B:Measure ℝ≥0∞) := by
  let μ : Measure ℝ≥0∞ := A
  let ν : Measure ℝ≥0∞ := B
  let p (s : ℝ≥0∞) := (μ.rnDeriv ν s).toReal
  have hf : Integrable (fun s=>p s*g s) ν :=
    (integrable_rnDeriv_smul_iff fin.1).mpr (test_integrable A g)
  have hb : Integrable (fun s=>p s*Real.log
    (p s)) ν := (integrable_rnDeriv_mul_log_iff fin.1).mpr fin.2
  have hg : Integrable (fun s=>Real.exp (g s-1)) ν := test_integrable B (expTestShift g)
  have d := integral_mono (hf.sub hg) hb (fun s=>d0_young ENNReal.toReal_nonneg (g s))
  change (∫ s,p s*g s-Real.exp (g s-1) ∂ν)≤∫ s,p s*Real.log (p s) ∂ν at d
  rw [integral_sub hf hg] at d
  have h : (∫ s,p s*g s ∂ν)=∫ s,g s ∂μ := integral_toReal_rnDeriv_mul fin.1
  have b : (∫ s,p s*Real.log (p s) ∂ν)=logEntropy μ ν := integral_rnDeriv_mul_log fin.1
  rw [h,b] at d
  exact d

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem d0Test_weak_tendsto {A B : ℕ → FiniteMeasure ℝ≥0∞} {Al Bl : FiniteMeasure ℝ≥0∞}
    (a : Tendsto A atTop (𝓝 Al)) (b : Tendsto B atTop (𝓝 Bl)) (g : ℝ≥0∞ →ᵇ ℝ) :
    Tendsto (fun n=>d0Test (A n) (B n) g) atTop (𝓝 (d0Test Al Bl g)) :=
  (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp a g).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp b (expTestShift g))

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem d0Tests_pass_budget {A B : ℕ → FiniteMeasure ℝ≥0∞} {Al Bl : FiniteMeasure ℝ≥0∞} {S : ℕ → ℝ}
    {b : ℝ}
    (aa : Tendsto A atTop (𝓝 Al)) (bb : Tendsto B atTop (𝓝 Bl)) (bud : Tendsto S atTop (𝓝 b))
    (fin : ∀ᶠ n in atTop, finiteLLR (A n : Measure ℝ≥0∞) (B n : Measure ℝ≥0∞) ∧
      logEntropy (A n : Measure ℝ≥0∞) (B n : Measure ℝ≥0∞) ≤ S n) :
    ∀ g : ℝ≥0∞→ᵇℝ,d0Test Al Bl g≤b := by
  intro g
  apply le_of_tendsto_of_tendsto (d0Test_weak_tendsto aa bb g) bud
  exact fin.mono (fun n hn=>(d0Test_le_logEntropy (A n) (B n) hn.1 g).trans hn.2)

end
end U12B223
