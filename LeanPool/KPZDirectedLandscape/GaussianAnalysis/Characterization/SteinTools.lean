/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.SteinTools.SatisfiesCompactSteinIdentity
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Characterization.Stein
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.IntegrationByParts.DirectionalAux
public import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic

/-! # Stein tools -/

@[expose] public section

/-! # Compact Gaussian Stein tests

Cutoff and finite-measure adapters for Z `rem:Stein-operators` and
`eq:global-Gaussian-Stein`, using the bounded-C1 characterization of BI A9.
-/

open MeasureTheory ProbabilityTheory
open NNReal ENNReal

namespace GaussianAnalysis

/-- Compact C1 tests imply BI A9's bounded-C1 Stein identity, using only a
first moment. For Z `rem:Stein-operators`, a bounded nonnegative compact
weight preserves the first moment of the Gaussian coordinate; the
one-corner identity supplies the displayed tests. For a positive-mass
weighted law apply this to its normalization; zero mass is handled below. -/
theorem satisfies_stein_identity_of_compact_tests_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0) (hX : Integrable X P)
    (hcompact : satisfies_compact_stein_identity X m v P) :
    satisfies_stein_identity X m v P := by
  intro f hf
  obtain ⟨hf1, B, hB⟩ := hf
  obtain ⟨C, hC, χ, hχ⟩ := exists_gaussian_cutoffs_aux
  let c (n : ℕ) := χ (n + 1)
  have hc (n : ℕ) := hχ (n + 1) (by omega)
  have hn (n : ℕ) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le
    n)
  have hs (n : ℕ) : HasCompactSupport (c n) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -(2 * ((n + 1 : ℕ) : ℝ)))
      (b := 2 * ((n + 1 : ℕ) : ℝ)))
    intro x hx
    apply (hc n).2.2.2.1
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact le_trans (by linarith) (neg_le_abs x)
    · exact le_trans hx.le (le_abs_self x)
  have hc1 (n : ℕ) : ContDiff ℝ 1 (c n) := (hc n).1.of_le (by norm_num)
  have hd (n : ℕ) (x : ℝ) : deriv (fun y => c n y * f y) x =
      deriv (c n) x * f x + c n x * deriv f x :=
    ((hc1 n).differentiable one_ne_zero x).hasDerivAt.mul
      (hf1.differentiable one_ne_zero x).hasDerivAt |>.deriv
  -- Apply the compact identity to the cutoff times the bounded test.
  have hi (n : ℕ) := hcompact (fun x => c n x * f x)
    ((hc1 n).mul hf1) ((hs n).mul_right)
  have hev (x : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, c n x = 1 ∧ deriv (c n) x = 0 := by
    have ht : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop |x|)] with n hx
    exact ⟨(hc n).2.2.1 x hx, (hc n).2.2.2.2.2 x (Or.inl hx)⟩
  have hguards := integrable_stein_terms_provider m hX ⟨hf1, B, hB⟩
  refine ⟨hguards.1, hguards.2, ?_⟩
  -- The first moment dominates the centered products uniformly.
  have hlimL : Filter.Tendsto
      (fun n => ∫ ω, (X ω - m) * (c n (X ω) * f (X ω)) ∂P)
      Filter.atTop (nhds (∫ ω, (X ω - m) * f (X ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun ω => ‖(X ω - m) * f (X ω)‖)
      (fun n => (hi n).1.aestronglyMeasurable) hguards.1.norm
    · intro n
      exact Filter.Eventually.of_forall (fun ω => by
        rw [show (X ω - m) * (c n (X ω) * f (X ω)) =
          c n (X ω) * ((X ω - m) * f (X ω)) by ring, norm_mul,
          Real.norm_eq_abs (c n (X ω)), abs_of_nonneg ((hc n).2.1 _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) ((hc n).2.1 _).2)
    · apply Filter.Eventually.of_forall
      intro ω
      apply tendsto_const_nhds.congr'
      filter_upwards [hev (X ω)] with n h
      rw [h.1, one_mul]
  -- The product-rule derivative is uniformly bounded and eventually equals f'.
  have hlimD : Filter.Tendsto
      (fun n => ∫ ω, deriv (fun y => c n y * f y) (X ω) ∂P)
      Filter.atTop (nhds (∫ ω, deriv f (X ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C * B + B)
      (fun n => (hi n).2.1.aestronglyMeasurable) (integrable_const _)
    · intro n
      exact Filter.Eventually.of_forall (fun ω => by
        rw [hd]
        have hdc : ‖deriv (c n) (X ω)‖ ≤ C := by
          rw [Real.norm_eq_abs]
          exact ((hc n).2.2.2.2.1 _).trans
            ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hn n))).2
              (le_mul_of_one_le_right hC.le (hn n)))
        have hcb : ‖c n (X ω)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg ((hc n).2.1 _).1]
          exact ((hc n).2.1 _).2
        exact (norm_add_le _ _).trans (add_le_add
          (by rw [norm_mul]; exact mul_le_mul hdc (hB _).1 (norm_nonneg _) hC.le)
          (by
            rw [norm_mul]
            exact (mul_le_mul hcb (hB _).2 (norm_nonneg _) (by norm_num)).trans_eq (one_mul B))))
    · apply Filter.Eventually.of_forall
      intro ω
      apply tendsto_const_nhds.congr'
      filter_upwards [hev (X ω)] with n h
      rw [hd, h.1, h.2, zero_mul, one_mul, zero_add]
  exact tendsto_nhds_unique hlimL ((hlimD.const_mul (v : ℝ)).congr
    (fun n => (hi n).2.2.symm))

/-- Compact Gaussian Stein tests characterize an arbitrary finite measure
with a first moment, including the zero measure and zero variance. In Z
`rem:Stein-operators`, compact nonnegative weights yield such measures and
the Gaussian identity; the result feeds the compact product-test argument.
BI A9 supplies the characterization after the cutoff adapter above. -/
theorem eq_smul_gaussianReal_of_compact_stein_provider
    (ν : Measure ℝ) [IsFiniteMeasure ν] (m : ℝ) (v : ℝ≥0)
    (hFirst : Integrable (fun x : ℝ => x) ν)
    (hcompact : satisfies_compact_stein_identity id m v ν) :
    ν = ν Set.univ • gaussianReal m v := by
  -- Zero weighted mass gives the zero measure directly.
  by_cases hν : ν = 0
  · simp [hν]
  have hmass : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 hν
  have hfinite : ν Set.univ ≠ ∞ := measure_ne_top ν Set.univ
  let P := (ν Set.univ)⁻¹ • ν
  have hscale : (ν Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hmass
  have hP : IsProbabilityMeasure P := by
    constructor
    simp only [P, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hmass hfinite
  -- Normalize both guarded integrals by the same finite scalar.
  have hFirstP : Integrable (fun x : ℝ => x) P := hFirst.smul_measure hscale
  have hcompactP : satisfies_compact_stein_identity id m v P := by
    intro f hf hs
    obtain ⟨hL, hD, heq⟩ := hcompact f hf hs
    refine ⟨hL.smul_measure hscale, hD.smul_measure hscale, ?_⟩
    simp only [P, integral_smul_measure, smul_eq_mul]
    rw [heq]
    ring
  -- BI A9 identifies the normalized law; restore the original mass.
  have hlaw := (hasLaw_gaussianReal_iff_stein_provider id m v).2
    ⟨hFirstP, satisfies_stein_identity_of_compact_tests_provider P id m v hFirstP hcompactP⟩
  have heqP : P = gaussianReal m v := by
    simpa only [Measure.map_id] using hlaw.map_eq
  calc
    ν = ν Set.univ • P := by
      dsimp [P]
      rw [smul_smul, ENNReal.mul_inv_cancel hmass hfinite, one_smul]
    _ = ν Set.univ • gaussianReal m v := by rw [heqP]

end GaussianAnalysis
