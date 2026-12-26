/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import TauCeti.Probability.Moments.Determinacy
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Tactic.FunProp
public import LeanPool.LogConcaveMoments.Defs

/-! A nonnegative function on the half-line is determined by its moments of order near zero. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real MeasureTheory Set ProbabilityTheory Filter Topology

/-- Local equality of exponential moments determines the measure.
This interval formulation uses Tau Ceti's moment-generating function theorem. -/
theorem law_unique {m1 m2 : Measure ℝ} [IsFiniteMeasure m2] {δ : ℝ}
    (hδ : 0 < δ) (h1 : ∀ s ∈ Ioo (-δ) δ, Integrable (fun x => exp (s * x)) m1)
    (h : ∀ s ∈ Ioo (-δ) δ, ∫ x, exp (s * x) ∂m1 = ∫ x, exp (s * x) ∂m2) : m1 = m2 := by
  have neighborhood : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  apply TauCeti.Measure.ext_of_mgf
  · have subset : Ioo (-δ) δ ⊆ interior (integrableExpSet id m1) :=
      interior_maximal (fun s hs => h1 s hs) isOpen_Ioo
    exact subset ⟨neg_lt_zero.mpr hδ, hδ⟩
  · filter_upwards [neighborhood] with s hs
    exact h s hs

theorem mellin_unique {g1 g2 : ℝ → ℝ} (p1 : ∀ x > 0, 0 ≤ g1 x) (p2 : ∀ x > 0, 0 ≤ g2 x)
    {δ : ℝ} (hδ : 0 < δ) (h1 : ∀ s ∈ Ioo (-δ) δ, IntegrableOn (fun x => x ^ s * g1 x) (Ioi 0))
    (h2 : ∀ s ∈ Ioo (-δ) δ, IntegrableOn (fun x => x ^ s * g2 x) (Ioi 0))
    (h : ∀ s ∈ Ioo (-δ) δ, ∫ x in Ioi 0, x ^ s * g1 x = ∫ x in Ioi 0, x ^ s * g2 x) :
    g1 =ᵐ[volume.restrict (Ioi 0)] g2 := by
  have z : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  -- facts for a single function
  have base : ∀ g : ℝ → ℝ, (∀ x > 0, 0 ≤ g x) →
      (∀ s ∈ Ioo (-δ) δ, IntegrableOn (fun x => x ^ s * g x) (Ioi 0)) →
      IntegrableOn g (Ioi 0) := by
    intro g _ hi
    simpa using hi 0 z
  set ν : (ℝ → ℝ) → Measure ℝ := fun g =>
    (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (g x) with hν
  have fin : ∀ g, IntegrableOn g (Ioi 0) → IsFiniteMeasure (ν g) := fun g hg =>
    isFiniteMeasure_withDensity_ofReal hg.2
  have e : ∀ g : ℝ → ℝ, (∀ x > 0, 0 ≤ g x) → ∀ s : ℝ, ∀ x ∈ Ioi (0 : ℝ),
      (ENNReal.ofReal (g x)).toReal • exp (s * log x) = x ^ s * g x := by
    intro g hg s x hx
    rw [ENNReal.toReal_ofReal (hg x hx), rpow_def_of_pos hx, smul_eq_mul, mul_comm, mul_comm s]
  have int : ∀ g, (∀ x > 0, 0 ≤ g x) →
      (∀ s ∈ Ioo (-δ) δ, IntegrableOn (fun x => x ^ s * g x) (Ioi 0)) → ∀ s ∈ Ioo (-δ) δ,
      Integrable (fun x => exp (s * x)) ((ν g).map log) := by
    intro g hg hi s hs
    rw [integrable_map_measure (by fun_prop) (by fun_prop),
      integrable_withDensity_iff_integrable_smul₀' (base g hg hi).1.aemeasurable.ennreal_ofReal
        (by simp)]
    exact (integrableOn_congr_fun (fun x hx => e g hg s x hx) measurableSet_Ioi).2 (hi s hs)
  have val : ∀ g, (∀ x > 0, 0 ≤ g x) →
      (∀ s ∈ Ioo (-δ) δ, IntegrableOn (fun x => x ^ s * g x) (Ioi 0)) → ∀ s : ℝ,
      ∫ x, exp (s * x) ∂((ν g).map log) = ∫ x in Ioi 0, x ^ s * g x := by
    intro g hg hi s
    rw [integral_map (by fun_prop) (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul₀ (base g hg hi).1.aemeasurable.ennreal_ofReal
        (by simp)]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => e g hg s x hx
  have := fin g2 (base g2 p2 h2)
  have key : (ν g1).map log = (ν g2).map log :=
    law_unique hδ (int g1 p1 h1) fun s hs => by
      rw [val g1 p1 h1, val g2 p2 h2, h s hs]
  have back : ∀ g, ((ν g).map log).map exp = ν g := by
    intro g
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have : exp ∘ log =ᵐ[ν g] id := by
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      exact exp_log hx
    rw [Measure.map_congr this, Measure.map_id]
  have key2 : ν g1 = ν g2 := by rw [← back g1, key, back g2]
  have key3 := (withDensity_eq_iff_of_sigmaFinite (base g1 p1 h1).1.aemeasurable.ennreal_ofReal
    (base g2 p2 h2).1.aemeasurable.ennreal_ofReal).1 key2
  filter_upwards [key3, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  exact (ENNReal.ofReal_eq_ofReal_iff (p1 x hx0) (p2 x hx0)).1 hx

end LogConcaveMoments
