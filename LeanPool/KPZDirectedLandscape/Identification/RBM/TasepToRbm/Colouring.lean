/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.BlockDynamics
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Poisson colouring of the attempts (packet PK4d, step T1)

The host's TASEP law over a time `h` applies a Poisson(`N h`) number of independent uniform
labels. `attemptWordLaw N h` is the law of that word of labels. `iIndepFun_attemptCount` is the
colouring theorem: the numbers of attempts of the `N` particles are independent, and each is
Poisson(`h`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory KPZDirectedLandscape
open scoped NNReal ENNReal BigOperators

namespace KPZIdentification.RBM.TasepToRbm

/-- Words of labels carry the discrete σ-algebra. -/
scoped instance attemptWordMeasurableSpace (N : ℕ) : MeasurableSpace (List (Fin N)) := ⊤

instance attemptWord_discrete (N : ℕ) : DiscreteMeasurableSpace (List (Fin N)) :=
  ⟨fun _ => trivial⟩

/-- The law of the word of attempts in a time interval of length `h`: a Poisson(`N h`) number of
independent uniform labels. -/
noncomputable def attemptWordLaw (N : ℕ) [Nonempty (Fin N)] (h : ℝ≥0) : Measure (List (Fin N)) :=
  Measure.sum fun k : ℕ => poissonMeasure ((N : ℝ≥0) * h) {k} •
    (Measure.pi fun _ : Fin k => TASEP.attemptLabelMeasure N).map List.ofFn

variable {N : ℕ} [Nonempty (Fin N)]

/-- One block of attempts realizes the host's TASEP law. -/
theorem law_eq_map_attemptWordLaw (h : ℝ≥0) (y : TASEP.Config N) :
    TASEP.law h y = (attemptWordLaw N h).map fun L => L.foldl TASEP.attempt y := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr inferInstance
  rw [TASEP.law, dite_eq_left hN, attemptWordLaw,
    Measure.map_sum Measurable.of_discrete.aemeasurable]
  congr 1
  funext k
  rw [Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

instance isProbabilityMeasure_attemptWordLaw (h : ℝ≥0) :
    IsProbabilityMeasure (attemptWordLaw N h) := by
  have y : TASEP.Config N := ⟨fun i => -(i : ℤ), fun i j hij => by
    have : (i : ℤ) < j := by exact_mod_cast hij
    simpa using this⟩
  have h1 := TASEP.law_isProbabilityMeasure h y
  rw [law_eq_map_attemptWordLaw] at h1
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mp h1

omit [Nonempty (Fin N)] in
private theorem prod_ofFn_eq (z : Fin N → ℂ) {k : ℕ} (a : Fin k → Fin N) :
    ∏ n : Fin N, z n ^ attemptCount n (List.ofFn a) = ∏ j, z (a j) := by
  have h (L : List (Fin N)) : ∏ n : Fin N, z n ^ attemptCount n L = (L.map z).prod := by
    induction L with
    | nil => simp [attemptCount]
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, ← ih]
      simp only [attemptCount, List.countP_cons, pow_add, Finset.prod_mul_distrib, mul_comm (z i)]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro n _ hn
        have : i.val ≠ n.val := fun h => hn (Fin.ext h.symm)
        simp [this]
      · simp
  rw [h, List.map_ofFn, List.prod_ofFn]
  rfl

/-- The joint generating function of the attempt counts at points of the closed unit disc. -/
private theorem integral_prod_pow_attemptCount (h : ℝ≥0) (z : Fin N → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) :
    ∫ L, ∏ n : Fin N, z n ^ attemptCount n L ∂attemptWordLaw N h =
      ∏ n, Complex.exp (h * (z n - 1)) := by
  have hN : (N : ℂ) ≠ 0 := by
    exact_mod_cast (Fin.pos_iff_nonempty.mpr (inferInstance : Nonempty (Fin N))).ne'
  have hint : Integrable (fun L => ∏ n : Fin N, z n ^ attemptCount n L) (attemptWordLaw N h) := by
    refine Integrable.of_bound (C := 1) Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun L => ?_)
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun n _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz n)
  have hsum := hasSum_integral_measure (by exact hint)
  have hterm (k : ℕ) : ∫ L, ∏ n : Fin N, z n ^ attemptCount n L
        ∂(poissonMeasure ((N : ℝ≥0) * h) {k} •
          (Measure.pi fun _ : Fin k => TASEP.attemptLabelMeasure N).map List.ofFn) =
      Complex.exp (-(N * h)) * ((h * ∑ n, z n) ^ k / (k.factorial : ℂ)) := by
    rw [integral_smul_measure, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    simp_rw [prod_ofFn_eq]
    have hzi : Integrable z (TASEP.attemptLabelMeasure N) :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ hz)
    rw [integral_fintype_prod_eq_pow, integral_fintype hzi, ← measureReal_def,
      poissonMeasure_real_singleton, Fintype.card_fin]
    simp only [measureReal_def, TASEP.attemptLabelMeasure,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
    push_cast
    rw [← Finset.mul_sum, mul_pow, mul_pow, mul_pow, inv_pow]
    field_simp
  have hexp : HasSum (fun k : ℕ => Complex.exp (-(N * h)) *
      ((h * ∑ n, z n) ^ k / (k.factorial : ℂ)))
      (Complex.exp (-(N * h)) * Complex.exp (h * ∑ n, z n)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (h * ∑ n, z n : ℂ)
    rw [← Complex.exp_eq_exp_ℂ] at this
    exact this.mul_left _
  simp_rw [hterm] at hsum
  rw [attemptWordLaw, hsum.unique hexp, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem charFun_attemptCount (h : ℝ≥0) (n : Fin N) (t : ℝ) :
    charFun ((attemptWordLaw N h).map fun L => (attemptCount n L : ℝ)) t =
      Complex.exp (h * (Complex.exp (t * Complex.I) - 1)) := by
  have h1 := integral_prod_pow_attemptCount h
    (fun m => if m = n then Complex.exp (t * Complex.I) else 1) (fun m => by
      split_ifs
      · rw [Complex.norm_exp_ofReal_mul_I]
      · simp)
  rw [charFun_apply, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  convert h1 using 1
  · congr 1
    funext L
    rw [Finset.prod_eq_single n (fun m _ hm => by simp [hm]) (by simp)]
    simp only [ite_true, ← Complex.exp_nat_mul, Real.inner_apply]
    push_cast
    ring_nf
  · rw [Finset.prod_eq_single n (fun m _ hm => by simp [hm]) (by simp)]
    simp

/-- Each particle attempts a Poisson(`h`) number of jumps. -/
theorem hasLaw_attemptCount (h : ℝ≥0) (n : Fin N) :
    HasLaw (fun L => attemptCount n L) (poissonMeasure h) (attemptWordLaw N h) := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_cast_poissonMeasure]
  exact charFun_attemptCount h n t

/-- **Poisson colouring**: the attempt counts of the particles are independent. -/
theorem iIndepFun_attemptCount (h : ℝ≥0) :
    iIndepFun (fun (n : Fin N) (L : List (Fin N)) => (attemptCount n L : ℝ))
      (attemptWordLaw N h) := by
  rw [iIndepFun_iff_charFun_pi fun _ => Measurable.of_discrete.aemeasurable]
  intro t
  simp_rw [charFun_attemptCount]
  rw [← integral_prod_pow_attemptCount h (fun n => Complex.exp (t n * Complex.I))
    (fun n => (Complex.norm_exp_ofReal_mul_I _).le), charFun_apply,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  congr 1
  funext L
  simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, PiLp.inner_apply, Real.inner_apply]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by ring

end KPZIdentification.RBM.TasepToRbm

end
