/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.HerbstConcentrationAuxBasic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Herbst argument for a bounded variable (helper for `herbst_concentration`)

For a bounded measurable `G` on a probability space, `Z(l) = E e^{lG}` is differentiable and
positive,
and `H = log Z` satisfies `H(0) = 0`, `H'(0) = E G`.  The exponential entropy inequality becomes
`l H'(l) - H(l) ≤ (V/2) l² e^{(lM)₊}`; integrating it (`HerbstConcentrationAuxBasic`) gives the
one-sided cumulant bounds `H(l) - l E G ≤ 2 V l²` for `0 < l`, `l M ≤ 1`, and
`H(-l) + l E G ≤ 2 V l²` for `0 < l`; Chernoff's inequality then bounds both tails by
`exp (-l t + 2 V l²)`, and the choice `l = t / (4 (V + M t))` gives the constant `C = 8`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter

namespace AhlbergHoffman.Strict.Improvement.HerbstAux

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {G : Ω → ℝ}

/-- A bounded measurable variable has integrable exponentials. -/
theorem integrable_exp_mul (hG : Measurable G) {B : ℝ} (hB : ∀ᵐ ω ∂Q, |G ω| ≤ B) (l : ℝ) :
    Integrable (fun ω => Real.exp (l * G ω)) Q := by
  refine Integrable.of_bound (C := Real.exp (|l| * B)) ?_ ?_
  · exact (Real.measurable_exp.comp (hG.const_mul l)).aestronglyMeasurable
  · filter_upwards [hB] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    calc l * G ω ≤ |l * G ω| := le_abs_self _
      _ = |l| * |G ω| := abs_mul _ _
      _ ≤ |l| * B := mul_le_mul_of_nonneg_left hω (abs_nonneg l)

/-- All exponentials `e^{lG}` are integrable. -/
abbrev ExpIntegrable (Q : Measure Ω) (G : Ω → ℝ) : Prop :=
  ∀ l : ℝ, Integrable (fun ω => Real.exp (l * G ω)) Q

omit [IsProbabilityMeasure Q] in
theorem hasDerivAt_mgf_all (hint : ExpIntegrable Q G) (l : ℝ) :
    HasDerivAt (mgf G Q) (∫ ω, G ω * Real.exp (l * G ω) ∂Q) l := by
  apply hasDerivAt_mgf
  have : integrableExpSet G Q = univ := by
    ext l; simp [integrableExpSet, hint l]
  simp [this]

theorem hasDerivAt_cgf_all (hint : ExpIntegrable Q G) (l : ℝ) :
    HasDerivAt (cgf G Q) ((∫ ω, G ω * Real.exp (l * G ω) ∂Q) / mgf G Q l) l :=
  (hasDerivAt_mgf_all hint l).log (mgf_pos (hint l)).ne'

theorem differentiable_cgf (hint : ExpIntegrable Q G) : Differentiable ℝ (cgf G Q) :=
  fun l => (hasDerivAt_cgf_all hint l).differentiableAt

theorem deriv_cgf_zero (hint : ExpIntegrable Q G) : deriv (cgf G Q) 0 = ∫ ω, G ω ∂Q := by
  rw [(hasDerivAt_cgf_all hint 0).deriv]
  simp

/-- The entropy inequality as a differential inequality for the cumulant generating function. -/
theorem ode_ineq (hint : ExpIntegrable Q G) {V M : ℝ}
    (hEnt : ∀ l : ℝ,
        l * (∫ ω, G ω * Real.exp (l * G ω) ∂Q) -
            (∫ ω, Real.exp (l * G ω) ∂Q) * Real.log (∫ ω, Real.exp (l * G ω) ∂Q) ≤
          l ^ 2 / 2 * Real.exp (max (l * M) 0) * V * ∫ ω, Real.exp (l * G ω) ∂Q) (s : ℝ) :
    s * deriv (cgf G Q) s - cgf G Q s ≤ s ^ 2 / 2 * Real.exp (max (s * M) 0) * V := by
  have hZ : 0 < mgf G Q s := mgf_pos (hint s)
  rw [(hasDerivAt_cgf_all hint s).deriv]
  have h := hEnt s
  have h' : s * (∫ ω, G ω * Real.exp (s * G ω) ∂Q) - mgf G Q s * Real.log (mgf G Q s) ≤
      s ^ 2 / 2 * Real.exp (max (s * M) 0) * V * mgf G Q s := h
  have : s * ((∫ ω, G ω * Real.exp (s * G ω) ∂Q) / mgf G Q s) - cgf G Q s =
      (s * (∫ ω, G ω * Real.exp (s * G ω) ∂Q) - mgf G Q s * Real.log (mgf G Q s)) /
        mgf G Q s := by
    unfold cgf
    field_simp
  rw [this, div_le_iff₀ hZ]
  exact h'

theorem cgf_upper (hint : ExpIntegrable Q G) {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hEnt : ∀ l : ℝ,
        l * (∫ ω, G ω * Real.exp (l * G ω) ∂Q) -
            (∫ ω, Real.exp (l * G ω) ∂Q) * Real.log (∫ ω, Real.exp (l * G ω) ∂Q) ≤
          l ^ 2 / 2 * Real.exp (max (l * M) 0) * V * ∫ ω, Real.exp (l * G ω) ∂Q)
    {l : ℝ} (hl : 0 < l) (hlM : l * M ≤ 1) :
    cgf G Q l ≤ l * ∫ ω, G ω ∂Q + 2 * V * l ^ 2 := by
  have h0 : cgf G Q 0 = 0 := by simp [cgf_zero]
  have key := herbst_ode_pos (differentiable_cgf hint) h0 hl (κ := 2 * V) (by
    intro s hs
    have h1 := ode_ineq hint hEnt s
    have hsM : s * M ≤ 1 := by nlinarith [hs.2, hM]
    have hsM0 : 0 ≤ s * M := mul_nonneg hs.1.le hM
    rw [max_eq_left hsM0] at h1
    have he : Real.exp (s * M) ≤ 4 := by
      calc Real.exp (s * M) ≤ Real.exp 1 := Real.exp_le_exp.2 hsM
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s) hV) (sub_nonneg.2 he)])
  rw [deriv_cgf_zero hint] at key
  exact key

theorem cgf_lower (hint : ExpIntegrable Q G) {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hEnt : ∀ l : ℝ,
        l * (∫ ω, G ω * Real.exp (l * G ω) ∂Q) -
            (∫ ω, Real.exp (l * G ω) ∂Q) * Real.log (∫ ω, Real.exp (l * G ω) ∂Q) ≤
          l ^ 2 / 2 * Real.exp (max (l * M) 0) * V * ∫ ω, Real.exp (l * G ω) ∂Q)
    {l : ℝ} (hl : 0 < l) :
    cgf G Q (-l) ≤ -l * ∫ ω, G ω ∂Q + 2 * V * l ^ 2 := by
  have h0 : cgf G Q 0 = 0 := by simp [cgf_zero]
  have key := herbst_ode_neg (differentiable_cgf hint) h0 hl (κ := 2 * V) (by
    intro s hs
    have h1 := ode_ineq hint hEnt s
    have hsM0 : s * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.2.le hM
    rw [max_eq_right hsM0, Real.exp_zero] at h1
    nlinarith [mul_nonneg (sq_nonneg s) hV])
  rw [deriv_cgf_zero hint] at key
  exact key

omit [IsProbabilityMeasure Q] in
theorem mgf_centered (l c : ℝ) :
    mgf (fun ω => G ω - c) Q l = Real.exp (-l * c) * mgf G Q l := by
  unfold mgf
  rw [← integral_const_mul]
  congr 1
  funext ω
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

omit [IsProbabilityMeasure Q] in
theorem integrable_centered (hint : ExpIntegrable Q G) (c l : ℝ) :
    Integrable (fun ω => Real.exp (l * (G ω - c))) Q := by
  have : (fun ω => Real.exp (l * (G ω - c))) =
      fun ω => Real.exp (-l * c) * Real.exp (l * G ω) := by
    funext ω
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [this]
  exact (hint l).const_mul _

theorem tail_upper (hint : ExpIntegrable Q G) {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hEnt : ∀ l : ℝ,
        l * (∫ ω, G ω * Real.exp (l * G ω) ∂Q) -
            (∫ ω, Real.exp (l * G ω) ∂Q) * Real.log (∫ ω, Real.exp (l * G ω) ∂Q) ≤
          l ^ 2 / 2 * Real.exp (max (l * M) 0) * V * ∫ ω, Real.exp (l * G ω) ∂Q)
    {l : ℝ} (hl : 0 < l) (hlM : l * M ≤ 1) (t : ℝ) :
    Q.real {ω | t ≤ G ω - ∫ ω', G ω' ∂Q} ≤ Real.exp (-(l * t) + 2 * V * l ^ 2) := by
  set c := ∫ ω', G ω' ∂Q with hc
  have h1 := measure_ge_le_exp_mul_mgf (μ := Q) (X := fun ω => G ω - c) t hl.le
    (integrable_centered hint c l)
  rw [mgf_centered] at h1
  refine h1.trans ?_
  have h2 := cgf_upper hint hV hM hEnt hl hlM
  have h3 : mgf G Q l = Real.exp (cgf G Q l) := (exp_cgf (hint l)).symm
  rw [h3, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

theorem tail_lower (hint : ExpIntegrable Q G) {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hEnt : ∀ l : ℝ,
        l * (∫ ω, G ω * Real.exp (l * G ω) ∂Q) -
            (∫ ω, Real.exp (l * G ω) ∂Q) * Real.log (∫ ω, Real.exp (l * G ω) ∂Q) ≤
          l ^ 2 / 2 * Real.exp (max (l * M) 0) * V * ∫ ω, Real.exp (l * G ω) ∂Q)
    {l : ℝ} (hl : 0 < l) (t : ℝ) :
    Q.real {ω | G ω - ∫ ω', G ω' ∂Q ≤ -t} ≤ Real.exp (-(l * t) + 2 * V * l ^ 2) := by
  set c := ∫ ω', G ω' ∂Q with hc
  have h1 := measure_le_le_exp_mul_mgf (μ := Q) (X := fun ω => G ω - c) (-t) (t := -l)
    (by linarith) (integrable_centered hint c (-l))
  rw [mgf_centered] at h1
  refine h1.trans ?_
  have h2 := cgf_lower hint hV hM hEnt hl
  have h3 : mgf G Q (-l) = Real.exp (cgf G Q (-l)) := (exp_cgf (hint (-l))).symm
  rw [h3, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

/-- Two-sided tail bound with a free parameter `l`. -/
theorem two_sided_tail (hint : ExpIntegrable Q G) {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hEnt : ∀ l : ℝ,
        l * (∫ ω, G ω * Real.exp (l * G ω) ∂Q) -
            (∫ ω, Real.exp (l * G ω) ∂Q) * Real.log (∫ ω, Real.exp (l * G ω) ∂Q) ≤
          l ^ 2 / 2 * Real.exp (max (l * M) 0) * V * ∫ ω, Real.exp (l * G ω) ∂Q)
    {l : ℝ} (hl : 0 < l) (hlM : l * M ≤ 1) (t : ℝ) :
    Q {ω | t < |G ω - ∫ ω', G ω' ∂Q|} ≤
      ENNReal.ofReal (2 * Real.exp (-(l * t) + 2 * V * l ^ 2)) := by
  have hsub : {ω | t < |G ω - ∫ ω', G ω' ∂Q|} ⊆
      {ω | t ≤ G ω - ∫ ω', G ω' ∂Q} ∪ {ω | G ω - ∫ ω', G ω' ∂Q ≤ -t} := by
    intro ω hω
    simp only [mem_ofPred_eq, lt_abs] at hω
    rcases hω with h | h
    · exact Or.inl h.le
    · right
      simp only [mem_ofPred_eq]
      linarith
  have hx : 0 ≤ Real.exp (-(l * t) + 2 * V * l ^ 2) := (Real.exp_pos _).le
  have hU := tail_upper hint hV hM hEnt hl hlM t
  have hL := tail_lower hint hV hM hEnt hl t
  have hU' : Q {ω | t ≤ G ω - ∫ ω', G ω' ∂Q} ≤
      ENNReal.ofReal (Real.exp (-(l * t) + 2 * V * l ^ 2)) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hx).2 hU
  have hL' : Q {ω | G ω - ∫ ω', G ω' ∂Q ≤ -t} ≤
      ENNReal.ofReal (Real.exp (-(l * t) + 2 * V * l ^ 2)) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hx).2 hL
  calc Q {ω | t < |G ω - ∫ ω', G ω' ∂Q|}
      ≤ Q ({ω | t ≤ G ω - ∫ ω', G ω' ∂Q} ∪ {ω | G ω - ∫ ω', G ω' ∂Q ≤ -t}) :=
        measure_mono hsub
    _ ≤ Q {ω | t ≤ G ω - ∫ ω', G ω' ∂Q} + Q {ω | G ω - ∫ ω', G ω' ∂Q ≤ -t} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(l * t) + 2 * V * l ^ 2)) +
          ENNReal.ofReal (Real.exp (-(l * t) + 2 * V * l ^ 2)) := add_le_add hU' hL'
    _ = ENNReal.ofReal (2 * Real.exp (-(l * t) + 2 * V * l ^ 2)) := by
        rw [← ENNReal.ofReal_add hx hx]
        congr 1
        ring

/-- The concentration bound with the constant `8`. -/
theorem herbst_concentration_eight (hint : ExpIntegrable Q G) {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hEnt : ∀ l : ℝ,
        l * (∫ ω, G ω * Real.exp (l * G ω) ∂Q) -
            (∫ ω, Real.exp (l * G ω) ∂Q) * Real.log (∫ ω, Real.exp (l * G ω) ∂Q) ≤
          l ^ 2 / 2 * Real.exp (max (l * M) 0) * V * ∫ ω, Real.exp (l * G ω) ∂Q)
    {t : ℝ} (ht : 0 < t) :
    Q {ω | t < |G ω - ∫ ω', G ω' ∂Q|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (8 * (V + M * t))))) := by
  have hMt : 0 ≤ M * t := mul_nonneg hM ht.le
  rcases (add_nonneg hV hMt).eq_or_lt with hW | hW
  · -- `V + M t = 0`: the right-hand side is `2`
    rw [← hW]
    simp only [mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
    calc Q {ω | t < |G ω - ∫ ω', G ω' ∂Q|} ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  · set W := V + M * t with hWdef
    set l := t / (4 * W) with hl
    have hl0 : 0 < l := by positivity
    have hlW : l * (4 * W) = t := by rw [hl]; field_simp
    have hlM : l * M ≤ 1 := by
      have h1 : l * M = (M * t) / (4 * W) := by rw [hl]; field_simp
      rw [h1, div_le_one (by positivity)]
      linarith [hMt, hV, hWdef]
    refine (two_sided_tail hint hV hM hEnt hl0 hlM t).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hexp : -(l * t) + 2 * V * l ^ 2 ≤ -(t ^ 2 / (8 * W)) := by
      have e1 : t ^ 2 / (8 * W) = l * t / 2 := by rw [hl]; field_simp; ring
      have hVW : V ≤ W := by rw [hWdef]; linarith
      have h2 : V * l ≤ W * l := mul_le_mul_of_nonneg_right hVW hl0.le
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_right h2 hl0.le]
    have := Real.exp_le_exp.2 hexp
    linarith

end AhlbergHoffman.Strict.Improvement.HerbstAux
