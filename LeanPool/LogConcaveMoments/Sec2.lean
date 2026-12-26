/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Log-convexity of a signed exponential integral whose weight changes sign once. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open MeasureTheory ProbabilityTheory Set Real

variable {X : ℝ → ℝ} {μ ν : Measure ℝ}

lemma integrable_abs_mul_exp (hμi : ∀ s : ℝ, -1 < s → Integrable (fun x => exp (s * X x)) μ)
    {s : ℝ} (hs : -1 < s) : Integrable (fun x => |X x| * exp (s * X x)) μ := by
  have hint : s ∈ interior (integrableExpSet X μ) :=
    mem_interior.2 ⟨Ioi (-1), fun t ht => hμi t ht, isOpen_Ioi, hs⟩
  simpa using integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hint 1

/-- The combined measure `|X| (μ + ν)`. -/
noncomputable def comb (X : ℝ → ℝ) (μ ν : Measure ℝ) : Measure ℝ :=
  (μ + ν).withDensity fun x => ENNReal.ofReal |X x|

lemma integral_comb (hX : Measurable X) (g : ℝ → ℝ)
    (h1 : Integrable (fun x => |X x| * g x) μ) (h2 : Integrable (fun x => |X x| * g x) ν) :
    ∫ x, g x ∂(comb X μ ν) = ∫ x, |X x| * g x ∂μ + ∫ x, |X x| * g x ∂ν := by
  rw [comb, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  exact integral_add_measure h1 h2

lemma integrable_comb (hX : Measurable X) (g : ℝ → ℝ)
    (h1 : Integrable (fun x => |X x| * g x) μ) (h2 : Integrable (fun x => |X x| * g x) ν) :
    Integrable g (comb X μ ν) := by
  rw [comb, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  exact h1.add_measure h2

theorem convexOn_log_signed [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hX : Measurable X)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ X x) (hν : ∀ᵐ x ∂ν, X x ≤ 0) (C : ℝ)
    (hμi : ∀ s : ℝ, -1 < s → Integrable (fun x => exp (s * X x)) μ)
    (hνi : ∀ s : ℝ, -1 < s → Integrable (fun x => exp (s * X x)) ν)
    (hF : ∀ s : ℝ, 0 ≤ s → 0 < C + mgf X μ s - mgf X ν s)
    (hpos : 0 < ∫ x, X x ∂μ)
    (h0 : (∫ x, X x ∂μ - ∫ x, X x ∂ν) ^ 2 ≤
      (C + μ.real univ - ν.real univ) * (∫ x, X x ^ 2 ∂μ - ∫ x, X x ^ 2 ∂ν)) :
    ConvexOn ℝ (Ici 0) fun s => log (C + mgf X μ s - mgf X ν s) := by
  set m := comb X μ ν with hm
  have iμ := fun s hs => integrable_abs_mul_exp hμi (s := s) hs
  have iν := fun s hs => integrable_abs_mul_exp hνi (s := s) hs
  have mi : ∀ s : ℝ, -1 < s → Integrable (fun x => exp (s * X x)) m := fun s hs =>
    integrable_comb hX _ (iμ s hs) (iν s hs)
  have intm : ∀ s : ℝ, -1 < s → s ∈ interior (integrableExpSet X m) := fun s hs =>
    mem_interior.2 ⟨Ioi (-1), fun t ht => mi t ht, isOpen_Ioi, hs⟩
  have intμ : ∀ s : ℝ, -1 < s → s ∈ interior (integrableExpSet X μ) := fun s hs =>
    mem_interior.2 ⟨Ioi (-1), fun t ht => hμi t ht, isOpen_Ioi, hs⟩
  have intν : ∀ s : ℝ, -1 < s → s ∈ interior (integrableExpSet X ν) := fun s hs =>
    mem_interior.2 ⟨Ioi (-1), fun t ht => hνi t ht, isOpen_Ioi, hs⟩
  have Pval : ∀ s : ℝ, -1 < s →
      mgf X m s = ∫ x, X x * exp (s * X x) ∂μ - ∫ x, X x * exp (s * X x) ∂ν := by
    intro s hs
    rw [mgf, integral_comb hX _ (iμ s hs) (iν s hs), sub_eq_add_neg, ← integral_neg]
    congr 1
    · exact integral_congr_ae (hμ.mono fun x hx => by simp only [abs_of_nonneg hx])
    · exact integral_congr_ae (hν.mono fun x hx => by simp only [abs_of_nonpos hx]; ring)
  have dF : ∀ s : ℝ, -1 < s →
      HasDerivAt (fun s => C + mgf X μ s - mgf X ν s) (mgf X m s) s := by
    intro s hs
    rw [Pval s hs]
    exact ((hasDerivAt_mgf (intμ s hs)).const_add C).sub (hasDerivAt_mgf (intν s hs))
  have hm0 : m ≠ 0 := by
    intro h
    have h1 := Pval 0 (by norm_num)
    rw [h, mgf_zero_measure] at h1
    have h2 : ∫ x, X x ∂ν ≤ 0 := integral_nonpos_of_ae hν
    simp at h1
    linarith
  have Ppos : ∀ s : ℝ, -1 < s → 0 < mgf X m s := fun s hs => mgf_pos' hm0 (mi s hs)
  set Q : ℝ → ℝ := fun s => ∫ x, X x * exp (s * X x) ∂m with hQ
  have dP : ∀ s : ℝ, -1 < s → HasDerivAt (mgf X m) (Q s) s := fun s hs => hasDerivAt_mgf (intm s hs)
  -- the ratio `Q / P` is nondecreasing
  have rmono : MonotoneOn (deriv (cgf X m)) (Ioi (-1)) := by
    have an : AnalyticOnNhd ℝ (deriv (cgf X m)) (Ioi (-1)) := by
      intro s hs
      exact (analyticAt_cgf (intm s hs)).deriv
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) an.continuousOn
      (an.differentiableOn.mono interior_subset) ?_
    intro s hs
    rw [interior_Ioi] at hs
    have := iteratedDeriv_two_cgf_eq_integral (intm s hs)
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [this]
    exact div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le) (Ppos s
        hs).le
  have rval : ∀ s : ℝ, -1 < s → deriv (cgf X m) s = Q s / mgf X m s := fun s hs =>
    deriv_cgf (intm s hs)
  have Q0 : Q 0 = ∫ x, X x ^ 2 ∂μ - ∫ x, X x ^ 2 ∂ν := by
    have sqi : ∀ {κ : Measure ℝ}, (0 : ℝ) ∈ interior (integrableExpSet X κ) →
        Integrable (fun x => |X x| * (X x * exp (0 * X x))) κ := by
      intro κ hκ
      have := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hκ 2
      refine this.mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      simp [sq]
    simp only [hQ]
    rw [integral_comb hX _ (sqi (intμ 0 (by norm_num))) (sqi (intν 0 (by norm_num))),
      sub_eq_add_neg, ← integral_neg]
    congr 1
    · exact integral_congr_ae (hμ.mono fun x hx => by simp only [abs_of_nonneg hx]; simp; ring)
    · exact integral_congr_ae (hν.mono fun x hx => by simp only [abs_of_nonpos hx]; simp; ring)
  have P0 : mgf X m 0 = ∫ x, X x ∂μ - ∫ x, X x ∂ν := by simpa using Pval 0 (by norm_num)
  have F0 := hF 0 le_rfl
  have start : mgf X m 0 ≤ deriv (cgf X m) 0 * (C + mgf X μ 0 - mgf X ν 0) := by
    have hp := Ppos 0 (by norm_num)
    rw [rval 0 (by norm_num), div_mul_eq_mul_div, le_div_iff₀ hp, Q0, ← sq, P0]
    simp only [mgf_zero']
    linarith [h0]
  have main : ∀ s : ℝ, 0 ≤ s →
      mgf X m s ≤ deriv (cgf X m) s * (C + mgf X μ s - mgf X ν s) := by
    intro s hs
    set ρ := deriv (cgf X m) s with hρ
    have hanti : AntitoneOn (fun x => mgf X m x - ρ * (C + mgf X μ x - mgf X ν x)) (Icc 0 s) := by
      have hd : ∀ x ∈ Icc 0 s, HasDerivAt (fun x => mgf X m x - ρ * (C + mgf X μ x - mgf X ν x))
          (Q x - ρ * mgf X m x) x := fun x hx =>
        (dP x (by linarith [hx.1])).sub ((dF x (by linarith [hx.1])).const_mul ρ)
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      have h1 : -1 < x := by linarith [hx'.1]
      have h2 : deriv (cgf X m) x ≤ ρ := rmono h1 (show -1 < s by linarith) hx'.2
      rw [rval x h1, div_le_iff₀ (Ppos x h1)] at h2
      linarith
    have h1 := hanti (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hs
    have h2 : deriv (cgf X m) 0 ≤ ρ := rmono (show (-1 : ℝ) < 0 by norm_num) (show -1
        < s by linarith) hs
    have h3 := mul_le_mul_of_nonneg_right h2 F0.le
    simp only at h1
    linarith
  have dL : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => log (C + mgf X μ s - mgf X ν s))
      (mgf X m s / (C + mgf X μ s - mgf X ν s)) s := fun s hs =>
    (dF s (by linarith)).log (hF s hs).ne'
  have hmono : MonotoneOn (fun s => mgf X m s / (C + mgf X μ s - mgf X ν s)) (Ici 0) := by
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun s => mgf X m s / (C + mgf X μ s - mgf X ν s))
        ((Q x * (C + mgf X μ x - mgf X ν x) - mgf X m x * mgf X m x) /
          (C + mgf X μ x - mgf X ν x) ^ 2) x := fun x hx => by
      have hx : (0 : ℝ) ≤ x := hx
      exact (dP x (by linarith)).div (dF x (by linarith)) (hF x hx).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : (0 : ℝ) ≤ x := interior_subset hx
    rw [(hd x hx').deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have h1 := main x hx'
    have hp := Ppos x (by linarith)
    rw [rval x (by linarith), div_mul_eq_mul_div, le_div_iff₀ hp] at h1
    linarith
  refine MonotoneOn.convexOn_of_deriv (convex_Ici _)
    (fun x hx => (dL x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dL x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(dL x (interior_subset hx)).deriv, (dL y (interior_subset hy)).deriv]
  exact hmono (interior_subset hx) (interior_subset hy) hxy

end LogConcaveMoments
