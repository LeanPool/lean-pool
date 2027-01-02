/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from the MIT-licensed upstream bridge:
https://github.com/gpartin/LeanFeynmanKacDerivation/blob/5bd567e6c142bdd0eca911b4f7ce247c3cb2244d/LeanFeynmanKacDerivation/TauCetiBridge.lean

Upstream MIT copyright and permission notice (retained from LICENSE):

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import LeanPool.C19FeynmanKac.NativeBridge
public import LeanPool.C19FeynmanKac.Controls
public import LeanPool.C19FeynmanKac.Survival
public import Mathlib.Basic.NNReal.Defs
public import TauCeti.Analysis.Matrix.Exponential.Uniformization

/-! # Independent matrix uniformization and Poisson expectation as the native path endpoint -/

@[expose] public section

open Matrix LeanDirac MeasureTheory
open scoped Matrix.Norms.Operator

namespace C19FeynmanKac
noncomputable section

/-- The actual native transition matrix equals Tau Ceti's independent uniformization
of the action-derived generator, including coincident destinations and static killing. -/
theorem transition_eq_tauUniformized (L : ℕ) (V : Site L → ℝ)
    {rate : ℝ} (hrate : rate ≠ 0) :
    transition L V rate = (generator L V).uniformized rate := by
  rw [Matrix.uniformized_def, generator_eq_uniformized L V hrate,
    smul_smul, inv_mul_cancel₀ hrate, one_smul]
  abel

/-- In the original native transverse force, the free generator is exactly the
rate times the independent uniformized matrix minus identity. -/
theorem native_force_eq_tauUniformized (L : ℕ) [NeZero L] {rate : ℝ}
    (hrate : rate ≠ 0) (f : Site L → ℝ) (x : Site L) :
    (C19SpeedLimit.transverseForce (periodicC19Geometry L) (fun y => (f y : ℂ)) x).re =
      -361 * f x + 38 * ((rate • ((generator L (fun _ => 0)).uniformized rate - 1)) *ᵥ f) x := by
  rw [← transition_eq_tauUniformized L (fun _ => 0) hrate,
    ← generator_eq_uniformized L (fun _ => 0) hrate, native_force_eq_free_generator]

/-- The independently formalized matrix uniformization gives the exact native
imaginary-time exponential as its series in the actual native transition. -/
theorem native_tauUniformized_matrix (L : ℕ) [NeZero L] (V : Site L → ℝ)
    {rate : ℝ} (hrate : rate ≠ 0) (t : ℝ) :
    HasSum (fun n : ℕ => (Real.exp (-(rate * t)) * (rate * t)^n / n.factorial) •
      (transition L V rate)^n) (NormedSpace.exp (t • generator L V)) := by
  rw [transition_eq_tauUniformized L V hrate]
  exact Matrix.hasSum_uniformized_pow (generator L V) hrate t

/-- Transport the accepted native terminal payoff along the exact transition
identification. The independent matrix uniformization is checked above. -/
theorem native_tauUniformized_path (L : ℕ) [NeZero L] (V f : Site L → ℝ)
    {rate : ℝ} (hrate : rate ≠ 0) (t : ℝ) (x : Site L) :
    HasSum (fun n : ℕ => (Real.exp (-(rate * t)) * (rate * t)^n / n.factorial) *
      pathPayoff ((generator L V).uniformized rate) f n x)
      ((NormedSpace.exp (t • generator L V) *ᵥ f) x) := by
  rw [← transition_eq_tauUniformized L V hrate]
  simpa only [poissonWeight, mul_comm t rate, mul_div_assoc] using
    periodic_feynman_kac_path L V f hrate t x

/-- A nonnegative sub-stochastic matrix bounds each signed path payoff by
any uniform absolute bound on its terminal data. -/
private theorem pathPayoff_abs_le {X : Type*} [Fintype X]
    (P : Matrix X X ℝ) (f : X → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c) (n : ℕ) (x : X) :
    |pathPayoff P f n x| ≤ c := by
  classical
  refine abs_le.mpr ⟨?_, pathPayoff_le_constant P f hP hs hc
    (fun y => (abs_le.mp (hf y)).2) n x⟩
  have hneg (y : X) : (-f) y ≤ c := by
    change -f y ≤ c
    linarith [(abs_le.mp (hf y)).1]
  have h := pathPayoff_le_constant P (-f) hP hs hc hneg n x
  rw [pathPayoff_eq_power, Matrix.mulVec_neg, Pi.neg_apply] at h
  rw [pathPayoff_eq_power]
  linarith

/-- For a nonnegative static killing potential and an admissible trial rate,
the signed path payoff is integrable under the independently defined Mathlib
Poisson measure. This rules out a vacuous totalized integral. -/
theorem native_tauPoisson_integrable (L : ℕ) [NeZero L] (V f : Site L → ℝ)
    {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x) (hV : ∀ x, 24 / 19 + V x ≤ rate) (x : Site L) :
    Integrable (fun n => pathPayoff ((generator L V).uniformized rate) f n x)
      (ProbabilityTheory.poissonMeasure ⟨rate * t, mul_nonneg hrate.le ht⟩) := by
  let c := ∑ y : Site L, |f y|
  have hc : 0 ≤ c := Finset.sum_nonneg fun y _ => abs_nonneg (f y)
  have hf (y : Site L) : |f y| ≤ c :=
    Finset.single_le_sum (fun z _ => abs_nonneg (f z)) (Finset.mem_univ y)
  have hP : ∀ x y, 0 ≤ (generator L V).uniformized rate x y := by
    rw [← transition_eq_tauUniformized L V hrate.ne']
    exact transition_nonneg L V hrate hV
  have hrow : ∀ x, ∑ y, (generator L V).uniformized rate x y ≤ 1 := by
    intro y
    rw [← transition_eq_tauUniformized L V hrate.ne', transition_row_sum]
    linarith [div_nonneg (hV0 y) hrate.le]
  let s : NNReal := ⟨rate * t, mul_nonneg hrate.le ht⟩
  change Integrable (fun n => pathPayoff ((generator L V).uniformized rate) f n x)
    (ProbabilityTheory.poissonMeasure s)
  apply ProbabilityTheory.integrable_poissonMeasure_iff.mpr
  have hh := (ProbabilityTheory.hasSum_one_poissonMeasure s).summable.mul_right c
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hh
  · positivity
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.norm_eq_abs]
    exact pathPayoff_abs_le _ f hP hrow hc hf n x

/-- Exact finite-lattice Feynman--Kac in external-library terms: the native
imaginary-time field equals the expectation of its terminal payoff under the
Mathlib Poisson law with the independently implemented Tau Ceti transition.
No equality to these imported objects is assumed. -/
theorem native_tauPoisson_expectation (L : ℕ) [NeZero L] (V f : Site L → ℝ)
    {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) (x : Site L) :
    ((NormedSpace.exp (t • generator L V) *ᵥ f) x) =
      ∫ n, pathPayoff ((generator L V).uniformized rate) f n x
        ∂ProbabilityTheory.poissonMeasure ⟨rate * t, mul_nonneg hrate.le ht⟩ := by
  let s : NNReal := ⟨rate * t, mul_nonneg hrate.le ht⟩
  change _ = ∫ n, pathPayoff ((generator L V).uniformized rate) f n x
    ∂ProbabilityTheory.poissonMeasure s
  rw [ProbabilityTheory.integral_poissonMeasure]
  exact (native_tauUniformized_path L V f hrate.ne' t x).tsum_eq.symm

/-- Nonzero static killing is visible in the independent transition on a
nondegenerate period-five lattice. The loss per trial is exactly one third. -/
theorem tauUniformized_nonzero_killing (x : Site 5) :
    (∀ y, 0 ≤ (generator 5 (fun _ => 1)).uniformized 3 x y) ∧
      (∑ y, (generator 5 (fun _ => 1)).uniformized 3 x y) = 2 / 3 := by
  rw [← transition_eq_tauUniformized 5 (fun _ => 1) (by norm_num : (3 : ℝ) ≠ 0)]
  exact nonzero_killing_control x

/-- For unit terminal data, trial survival on the independent killed
transition is (2/3)^n, including every native trial length. -/
theorem tauUniformized_killed_trial_survival (n : ℕ) (x : Site 5) :
    pathPayoff ((generator 5 (fun _ => 1)).uniformized 3) (fun _ => 1) n x =
      (2 / 3 : ℝ)^n := by
  rw [← transition_eq_tauUniformized 5 (fun _ => 1) (by norm_num : (3 : ℝ) ≠ 0)]
  simpa only [show (1 - (1 : ℝ) / 3) = 2 / 3 by norm_num] using
    constant_potential_path_survival 5 1 3 n x

/-- At imaginary time one, the exact external Poisson expectation for the
nonzero unit killing potential is exp(-1), strictly between zero and one. -/
theorem tauPoisson_nonzero_killing_expectation (x : Site 5) :
    (∫ n, pathPayoff ((generator 5 (fun _ => 1)).uniformized 3) (fun _ => 1) n x
      ∂ProbabilityTheory.poissonMeasure 3) = Real.exp (-1) := by
  rw [ProbabilityTheory.integral_poissonMeasure]
  simp_rw [tauUniformized_killed_trial_survival, smul_eq_mul]
  have hh := (ProbabilityTheory.hasSum_one_poissonMeasure (2 : NNReal)).mul_left (Real.exp (-1))
  rw [mul_one] at hh
  rw [← hh.tsum_eq]
  apply tsum_congr
  intro n
  simp only [NNReal.coe_ofNat]
  change Real.exp (-3) * (3 : ℝ) ^ n / n.factorial * (2 / 3 : ℝ) ^ n =
    Real.exp (-1) * (Real.exp (-2) * (2 : ℝ) ^ n / n.factorial)
  have hexp : Real.exp (-1) * Real.exp (-2) = Real.exp (-3) := by
    rw [← Real.exp_add]
    norm_num
  have hpow : (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = 2 ^ n := by
    rw [← mul_pow]
    norm_num
  calc
    _ = Real.exp (-3) * ((3 : ℝ) ^ n * (2 / 3 : ℝ) ^ n) / n.factorial := by ring
    _ = _ := by rw [hpow, ← hexp]; ring

end
end C19FeynmanKac
