/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.ExpWalk
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# First-step analysis of the exponential walk

For bounded measurable payoffs, the expectation of `f(τ, B_τ) 1_{τ < m + 1}` from `x` equals
`f(0, x)` if `x ≥ X₀(1)`, and otherwise `∫_0^∞ e^{−s} E_{x−s}[…]` for the shifted data
(Markov property at the first step).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace KPZIdentification.RBM.Formula

theorem measurable_rbmHitPayoff (m : ℕ) :
    ∀ (X0 : ℕ → ℝ) (f : ℕ → ℝ → ℝ), (∀ j, Measurable (f j)) →
      Measurable (fun p : ℝ × (Fin m → ℝ) => rbmHitPayoff X0 f p.1 p.2) := by
  induction m with
  | zero =>
    intro X0 f _
    simp only [rbmHitPayoff_zero]
    exact measurable_const
  | succ m ih =>
    intro X0 f hf
    have hrw : (fun p : ℝ × (Fin (m + 1) → ℝ) => rbmHitPayoff X0 f p.1 p.2) =
        fun p => if X0 1 ≤ p.1 then f 0 p.1 else rbmHitPayoff (fun i => X0 (i + 1))
          (fun j => f (j + 1)) (p.1 - p.2 0) (Fin.tail p.2) := by
      ext p
      conv_lhs => rw [← Fin.cons_self_tail p.2, rbmHitPayoff_cons]
    rw [hrw]
    have htail : Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) => (p.1 - p.2 0, Fin.tail p.2)) := by
      refine (measurable_fst.sub
        ((measurable_pi_apply (X := fun _ : Fin (m + 1) => ℝ) 0).comp measurable_snd)).prodMk ?_
      exact measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply (X := fun _ : Fin (m + 1) => ℝ) i.succ).comp measurable_snd
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      ((hf 0).comp measurable_fst) ((ih _ _ fun j => hf (j + 1)).comp htail)

theorem abs_rbmHitPayoff_le {X0 : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {m : ℕ} {M : ℝ}
    (hb : ∀ j < m, ∀ y, |f j y| ≤ M) (hM : 0 ≤ M) (x : ℝ) (ω : Fin m → ℝ) :
    |rbmHitPayoff X0 f x ω| ≤ M := by
  unfold rbmHitPayoff
  split_ifs with h
  · exact hb _ h _
  · simpa using hM

theorem integrable_rbmHitPayoff {X0 : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {m : ℕ} {M : ℝ}
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j < m, ∀ y, |f j y| ≤ M) (hM : 0 ≤ M) (x : ℝ) :
    Integrable (fun ω => rbmHitPayoff X0 f x ω) (rbmExpSteps m) :=
  Integrable.of_bound
    ((measurable_rbmHitPayoff m X0 f hf).comp (measurable_const.prodMk measurable_id)
      |>.aestronglyMeasurable) M
    (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using abs_rbmHitPayoff_le hb hM x ω)

/-- Integration against `Exp[1]` as a Lebesgue integral on `[0, ∞)`. -/
theorem integral_expMeasure_one (g : ℝ → ℝ) :
    ∫ s, g s ∂expMeasure 1 = ∫ s in Ici 0, Real.exp (-s) * g s := by
  change ∫ s, g s ∂(volume.withDensity fun x => ENNReal.ofReal (exponentialPDFReal 1 x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_exponentialPDFReal 1).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_indicator
    measurableSet_Ici]
  congr 1
  ext s
  rw [← exponentialPDF]
  simp only [exponentialPDF_eq, one_mul, smul_eq_mul, indicator, mem_Ici]
  split_ifs with h
  · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · simp

/-- First-step analysis of the stopped payoff (Markov property at time one). -/
theorem integral_rbmHitPayoff_succ (X0 : ℕ → ℝ) (f : ℕ → ℝ → ℝ) {m : ℕ} {M : ℝ}
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j < m + 1, ∀ y, |f j y| ≤ M) (hM : 0 ≤ M) (x : ℝ) :
    ∫ ω, rbmHitPayoff X0 f x ω ∂rbmExpSteps (m + 1) =
      if X0 1 ≤ x then f 0 x
      else ∫ s in Ici 0, Real.exp (-s) *
        ∫ ω, rbmHitPayoff (fun i => X0 (i + 1)) (fun j => f (j + 1)) (x - s) ω
          ∂rbmExpSteps m := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => expMeasure 1) 0).symm
  have hsplit : ∫ ω, rbmHitPayoff X0 f x ω ∂rbmExpSteps (m + 1) =
      ∫ p : ℝ × (Fin m → ℝ), rbmHitPayoff X0 f x (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)
        ∂((expMeasure 1).prod (rbmExpSteps m)) := by
    rw [rbmExpSteps, ← hmp.integral_comp']
    congr 1
    ext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero']
  rw [hsplit]
  simp_rw [rbmHitPayoff_cons]
  by_cases h0 : X0 1 ≤ x
  · simp only [h0, ite_true]
    simp
  · simp only [h0, ite_false]
    have hmeas := (measurable_rbmHitPayoff m (fun i => X0 (i + 1)) (fun j => f (j + 1))
      fun j => hf (j + 1)).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd :
        Measurable fun p : ℝ × (Fin m → ℝ) => (x - p.1, p.2))
    have hint : Integrable (fun p : ℝ × (Fin m → ℝ) => rbmHitPayoff (fun i => X0 (i + 1))
        (fun j => f (j + 1)) (x - p.1) p.2) ((expMeasure 1).prod (rbmExpSteps m)) :=
      Integrable.of_bound hmeas.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun p => by
          simpa [Real.norm_eq_abs] using
            abs_rbmHitPayoff_le (fun j hj => hb (j + 1) (by omega)) hM (x - p.1) p.2)
    rw [integral_prod _ hint, integral_expMeasure_one]

end KPZIdentification.RBM.Formula

end
