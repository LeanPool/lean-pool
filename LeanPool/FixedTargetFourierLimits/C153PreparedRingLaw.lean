/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153PreparedRing
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The exact integer-time displacement law of the prepared autonomous ring. -/

@[expose] public section

noncomputable section

namespace C153.PreparedRing

open C153.FiniteSampleCH C153.PhysicalTimeK C153.NoisyTargetPMF
open C153.EndpointFourierJoin C153.PMFFourierRecursion MeasureTheory
open scoped BigOperators

/-- The mean count of rate-`q` ring advances at integer time `n`. -/
def clockRate (q n : ℕ) : NNReal :=
  ⟨(n : ℝ) * q, by positivity⟩

/-- The mean count of either visible noise channel at integer time `n`. -/
def noiseRate (D : ℝ) (hD : 0 ≤ D) (n : ℕ) : NNReal :=
  ⟨(n : ℝ) * D, mul_nonneg (Nat.cast_nonneg n) hD⟩

/-- Independent Poisson counts of ring advances and both noise types,
observed as the total number of wraps plus the signed noise displacement. -/
def independentCountLaw {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 ≤ D) (n : ℕ) : PMF ℤ :=
  let p := poissonPMF (noiseRate D hD n)
  (poissonPMF (clockRate q n)).bind (fun k : ℕ =>
    p.bind (fun a : ℕ =>
      p.map (fun b : ℕ => (wraps (center hq) k : ℤ) + (a : ℤ) - (b : ℤ))))

private theorem pmfFourier_ext {p r : PMF ℤ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → pmfFourier p z = pmfFourier r z) : p = r := by
  let f : ℤ → ℝ := Int.cast
  have hf : Measurable f := measurable_of_countable f
  have hchar (a : PMF ℤ) (t : ℝ) :
      charFun (a.toMeasure.map f) t = pmfFourier a (Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop), pmfFourier]
    congr 1
    funext x
    rw [← Complex.exp_intCast_mul]
    congr 1
    simp only [f, Complex.ofReal_intCast]
    ring
  have heq : p.toMeasure.map f = r.toMeasure.map f := by
    apply Measure.ext_of_charFun
    funext t
    rw [hchar, hchar]
    apply h
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  ext x
  have hsingle : f ⁻¹' ({f x} : Set ℝ) = {x} := by
    ext y
    simp [f]
  have hc := congrArg (fun μ : Measure ℝ => μ {f x}) heq
  rw [Measure.map_apply hf (measurableSet_singleton _),
    Measure.map_apply hf (measurableSet_singleton _), hsingle,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hc
  exact hc

private theorem char_exp_one {q : ℕ} (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix (Fin q) (Fin q) ℂ)) =
      Complex.exp c • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

private theorem clockPoisson_integral {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 ≤ D)
    (n : ℕ) (z : ℂ) :
    (∫ k : ℕ, z ^ wraps (center hq) k ∂(poissonPMF (clockRate q n)).toMeasure) =
        Complex.exp (-(clockRate q n : ℂ)) *
          visible (NormedSpace.exp ((clockRate q n : ℂ) • ringMatrix hq z))
            (fun b => ((model hq D hD).preparation b : ℂ)) := by
  rw [poissonPMF, Measure.toPMF_toMeasure, ProbabilityTheory.integral_poissonMeasure,
    visible_exp_series, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [smul_pow, visible_smul, visible_ringMatrix_pow]
  change ((Real.exp (-(clockRate q n : ℝ)) * (clockRate q n : ℝ) ^ k /
      (k.factorial : ℝ) : ℝ) : ℂ) * z ^ wraps (center hq) k = _
  push_cast
  ring

private theorem endpoint_ring_fourier {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 ≤ D)
    (n : ℕ) (z : ℂ) :
    (model hq D hD).endpoint z n =
      (∫ k : ℕ, z ^ wraps (center hq) k ∂(poissonPMF (clockRate q n)).toMeasure) *
        Complex.exp ((noiseRate D hD n : ℂ) * (z - 1)) *
        Complex.exp ((noiseRate D hD n : ℂ) * (z⁻¹ - 1)) := by
  let R := ringMatrix hq z
  let C : ℂ := (clockRate q n : ℂ)
  let N : ℂ := (noiseRate D hD n : ℂ)
  let B : ℂ := N * (z - 1) + N * (z⁻¹ - 1) - C
  have hc : C = (n : ℂ) * (q : ℂ) := by
    dsimp only [C, clockRate]
    change (((n : ℝ) * (q : ℝ) : ℝ) : ℂ) = _
    push_cast
    rfl
  have hn : N = (n : ℂ) * (D : ℂ) := by
    dsimp only [N, noiseRate]
    change (((n : ℝ) * D : ℝ) : ℂ) = _
    push_cast
    rfl
  have htilt : n • (model hq D hD).tilted z = C • R + B • 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℂ n, model_tilted, hc]
    dsimp only [R, B]
    rw [hn, hc]
    simp only [smul_add, smul_sub, smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute (C • R) (B • (1 : Matrix (Fin q) (Fin q) ℂ)) :=
    ((Commute.one_right R).smul_left C).smul_right B
  unfold Model.endpoint
  rw [htilt, Matrix.exp_add_of_commute _ _ hcomm, char_exp_one,
    Matrix.mul_smul, Matrix.mul_one, visible_smul, clockPoisson_integral hq D hD]
  change Complex.exp B * _ =
    Complex.exp (-C) * _ * Complex.exp (N * (z - 1)) * Complex.exp (N * (z⁻¹ - 1))
  rw [show B = -C + N * (z - 1) + N * (z⁻¹ - 1) by dsimp [B]; ring,
    Complex.exp_add, Complex.exp_add]
  ring

private theorem independentCountLaw_fourier {q : ℕ} (hq : 0 < q) (D : ℝ)
    (hD : 0 ≤ D) (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    pmfFourier (independentCountLaw hq D hD n) z =
      (∫ k : ℕ, z ^ wraps (center hq) k ∂(poissonPMF (clockRate q n)).toMeasure) *
        Complex.exp ((noiseRate D hD n : ℂ) * (z - 1)) *
        Complex.exp ((noiseRate D hD n : ℂ) * (z⁻¹ - 1)) := by
  let p := poissonPMF (clockRate q n)
  let r := noiseRate D hD n
  let f : ℕ → PMF ℤ := fun k => (poissonPMF r).bind (fun a : ℕ =>
    (poissonPMF r).map (fun b : ℕ => (wraps (center hq) k : ℤ) + (a : ℤ) - (b : ℤ)))
  have h₁ : Integrable (fun x : ℤ => z ^ x) (p.bind f).toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (by intro x; simp [norm_zpow, hz])
  have h₂ : Integrable (fun k : ℕ => z ^ wraps (center hq) k) p.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (by intro k; simp [norm_pow, hz])
  have h₃ (k : ℕ) :
      (∫ x : ℤ, z ^ x ∂(f k).toMeasure) =
        z ^ wraps (center hq) k * Complex.exp ((r : ℂ) * (z - 1)) *
          Complex.exp ((r : ℂ) * (z⁻¹ - 1)) :=
    poisson_difference_fourier r z hz (wraps (center hq) k)
  change (∫ x : ℤ, z ^ x ∂(p.bind f).toMeasure) = _
  rw [pmf_bind_integral p f (fun x : ℤ => z ^ x) h₁]
  simp_rw [h₃]
  rw [PMF.integral_eq_tsum p _ h₂, ← tsum_mul_right, ← tsum_mul_right]
  apply tsum_congr
  intro k
  simp only [Complex.real_smul]
  ring

/-- Equation (13), as equality of actual displacement probability mass
functions. The left side is the existing physical-time law of the exact
literal range-one model; the right side uses three independent Poisson counts. -/
theorem physicalTimeLaw_eq_independentCountLaw {q : ℕ} (hq : 0 < q) (D : ℝ)
    (hD : 0 ≤ D) (n : ℕ) :
    physicalTimeLaw (model hq D hD) n = independentCountLaw hq D hD n := by
  apply pmfFourier_ext
  intro z hz
  rw [physicalTimeLaw_fourier _ _ z hz, endpoint_ring_fourier hq D hD n,
    independentCountLaw_fourier hq D hD n z hz]


end C153.PreparedRing
