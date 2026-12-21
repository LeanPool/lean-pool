/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.AiryLine
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.AiryProfile
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryVertical
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp

/-!
# The limiting hitting functional on a list of sites

`klHitLim t x u L v` is the limit of the hitting expectation of NQR (2.2) for the sites
`L = [(a₀, b₀), (a₁, b₁), …]` (time `a_i`, barrier `−b_i`, increasing times), started from `v` at
time `a₀`: the payoff `S_{−t,x−a₀}(v − u)` if `v ≥ −b₀`, and otherwise the heat flow up to the next
site. It is bounded by `C min(1, e^{λv})` for every `λ` (`exists_klHitLim_le`).
-/

public section

open Filter MeasureTheory Set

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.LimitKernel

/-- The heat kernel `e^{−ρ²/4r}/√(4πr)`. -/
@[expose] noncomputable def klHeat (r ρ : ℝ) : ℝ :=
  Real.exp (-ρ ^ 2 / (4 * r)) / Real.sqrt (4 * Real.pi * r)

/-- The limiting hitting functional, by recursion on the sites. -/
@[expose] noncomputable def klHitLim (t : Ioi (0 : ℝ)) (x u : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [p], v => if -p.2 ≤ v then nqrAiryProfile t (x - p.1) (v - u) else 0
  | p :: q :: L, v => if -p.2 ≤ v then nqrAiryProfile t (x - p.1) (v - u)
      else ∫ y, klHeat (q.1 - p.1) (v - y) * klHitLim t x u (q :: L) y

/-- The weight `min(1, e^{λv})`. -/
@[expose] noncomputable def klWeight (lam v : ℝ) : ℝ := min 1 (Real.exp (lam * v))

theorem klWeight_pos (lam v : ℝ) : 0 < klWeight lam v := lt_min one_pos (Real.exp_pos _)

theorem klWeight_le_one (lam v : ℝ) : klWeight lam v ≤ 1 := min_le_left _ _

theorem klWeight_le_exp (lam v : ℝ) : klWeight lam v ≤ Real.exp (lam * v) := min_le_right _ _

theorem continuous_klWeight (lam : ℝ) : Continuous (klWeight lam) := by
  unfold klWeight
  fun_prop

theorem klWeight_le_mul {lam : ℝ} (hlam : 0 ≤ lam) (v y : ℝ) :
    klWeight lam y ≤ Real.exp (lam * |v - y|) * klWeight lam v := by
  have h1 : 1 ≤ Real.exp (lam * |v - y|) := Real.one_le_exp (by positivity)
  rcases min_choice 1 (Real.exp (lam * v)) with h | h
  · rw [klWeight, klWeight, h, mul_one]
    exact (min_le_left _ _).trans h1
  · rw [klWeight, klWeight, h, ← Real.exp_add]
    refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_left (neg_le_abs (v - y)) hlam
    linarith

/-- The weight is bounded below on half-lines `[−b, ∞)`. -/
theorem klWeight_lower {lam : ℝ} (hlam : 0 ≤ lam) {b v : ℝ} (hv : -b ≤ v) :
    klWeight lam (-b) ≤ klWeight lam v := by
  unfold klWeight
  gcongr

theorem integrable_exp_neg_abs_sub (v : ℝ) : Integrable fun y : ℝ => Real.exp (-|v - y|) := by
  have h0 : Integrable fun y : ℝ => Real.exp (-|y|) := by
    refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_mul_inv,
      inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
    rw [sq_abs] at this
    linarith [abs_nonneg y]
  exact h0.comp_sub_left v

/-- The constant `∫ e^{−|y|} dy`. -/
@[expose] noncomputable def klMass : ℝ := ∫ y : ℝ, Real.exp (-|y|)

theorem klMass_nonneg : 0 ≤ klMass := integral_nonneg fun _ => (Real.exp_pos _).le

theorem integral_exp_neg_abs_sub (v : ℝ) : ∫ y : ℝ, Real.exp (-|v - y|) = klMass :=
  integral_sub_left_eq_self (fun y => Real.exp (-|y|)) volume v

/-- Pointwise bound behind all weighted convolutions. -/
theorem kl_conv_pointwise {lam C D k g v y : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hk : |k| ≤ C * Real.exp (-(lam + 1) * |v - y|)) (hg : |g| ≤ D * klWeight lam y) :
    ‖k * g‖ ≤ C * D * klWeight lam v * Real.exp (-|v - y|) := by
  rw [Real.norm_eq_abs, abs_mul]
  have hw := klWeight_le_mul hlam v y
  calc |k| * |g| ≤ (C * Real.exp (-(lam + 1) * |v - y|)) *
        (D * (Real.exp (lam * |v - y|) * klWeight lam v)) := by
        refine mul_le_mul hk (hg.trans (mul_le_mul_of_nonneg_left hw hD)) (abs_nonneg _)
          (by positivity)
    _ = C * D * klWeight lam v *
        (Real.exp (-(lam + 1) * |v - y|) * Real.exp (lam * |v - y|)) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Weighted convolution bound. -/
theorem kl_conv_le {lam C D v : ℝ} {k g : ℝ → ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hk : ∀ y, |k y| ≤ C * Real.exp (-(lam + 1) * |v - y|))
    (hg : ∀ y, |g y| ≤ D * klWeight lam y) :
    |∫ y, k y * g y| ≤ C * D * klMass * klWeight lam v := by
  have h := norm_integral_le_of_norm_le
    ((integrable_exp_neg_abs_sub v).const_mul (C * D * klWeight lam v))
    (Eventually.of_forall fun y => kl_conv_pointwise hlam hC hD (hk y) (hg y))
  rw [integral_const_mul, integral_exp_neg_abs_sub, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

theorem klHeat_nonneg (r ρ : ℝ) : 0 ≤ klHeat r ρ := by unfold klHeat; positivity

theorem continuous_klHeat (r : ℝ) : Continuous (klHeat r) := by
  unfold klHeat
  fun_prop

theorem klHeat_le {r : ℝ} (hr : 0 < r) (lam ρ : ℝ) :
    klHeat r ρ ≤ Real.exp (r * lam ^ 2) / Real.sqrt (4 * Real.pi * r) *
      Real.exp (-lam * |ρ|) := by
  unfold klHeat
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  gcongr
  have h : r * lam ^ 2 + -lam * |ρ| - -ρ ^ 2 / (4 * r) = (|ρ| - 2 * r * lam) ^ 2 / (4 * r) := by
    rw [← sq_abs ρ]
    field_simp
    ring
  have : 0 ≤ (|ρ| - 2 * r * lam) ^ 2 / (4 * r) := by positivity
  linarith

/-- The Airy profile decays exponentially to the right, with every large rate. -/
theorem exists_nqrAiryProfile_le (t : Ioi (0 : ℝ)) {x c : ℝ} (hc : 0 < c)
    (hcx : 0 < t.val * c + x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |nqrAiryProfile t x u| ≤ C * Real.exp (-c * u) := by
  obtain ⟨C, hC, hb⟩ := KPZFixedPoint.norm_airyKernel_le_of_pos t x c hc hcx
  refine ⟨C, hC, fun u => ?_⟩
  have h := nqrAiryOp_eq_airyKernel t x u 0
  rw [nqrAiryOp, sub_zero] at h
  rw [h, ← Real.norm_eq_abs]
  refine (hb _ _).trans_eq ?_
  congr 2
  ring

theorem exists_klProfile_hit_le (t : Ioi (0 : ℝ)) (x u b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, -b ≤ v → |nqrAiryProfile t x (v - u)| ≤ C * klWeight lam v := by
  have ht : 0 < t.val := t.property
  set c : ℝ := (|x| + 1) / t.val with hcdef
  have hc : 0 < c := by positivity
  have hcx : 0 < t.val * c + x := by
    rw [hcdef, mul_div_cancel₀ _ ht.ne']
    linarith [neg_abs_le x]
  obtain ⟨C, hC, hb⟩ := exists_nqrAiryProfile_le t hc hcx
  have hw := klWeight_pos lam (-b)
  refine ⟨C * Real.exp (c * (b + u)) / klWeight lam (-b), by positivity, fun v hv => ?_⟩
  refine (hb _).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  have h1 : Real.exp (-c * (v - u)) ≤ Real.exp (c * (b + u)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hv hc.le
    linarith
  have h2 := klWeight_lower hlam hv
  gcongr

theorem measurable_klHitLim (t : Ioi (0 : ℝ)) (x u : ℝ) :
    ∀ L : List (ℝ × ℝ), Measurable (klHitLim t x u L)
  | [] => by
    have : klHitLim t x u [] = fun _ => 0 := by funext v; simp only [klHitLim]
    rw [this]
    exact measurable_const
  | [p] => by
    have : klHitLim t x u [p] =
        fun v => if -p.2 ≤ v then nqrAiryProfile t (x - p.1) (v - u) else 0 := by
      funext v; simp only [klHitLim]
    rw [this]
    exact Measurable.ite measurableSet_Ici
      ((continuous_nqrAiryProfile t _).measurable.comp (by fun_prop)) measurable_const
  | p :: q :: L => by
    have ih := measurable_klHitLim t x u (q :: L)
    have : klHitLim t x u (p :: q :: L) = fun v => if -p.2 ≤ v then
        nqrAiryProfile t (x - p.1) (v - u)
        else ∫ y, klHeat (q.1 - p.1) (v - y) * klHitLim t x u (q :: L) y := by
      funext v; simp only [klHitLim]
    rw [this]
    refine Measurable.ite measurableSet_Ici
      ((continuous_nqrAiryProfile t _).measurable.comp (by fun_prop)) ?_
    have hm : Measurable fun p' : ℝ × ℝ =>
        klHeat (q.1 - p.1) (p'.1 - p'.2) * klHitLim t x u (q :: L) p'.2 :=
      ((continuous_klHeat _).measurable.comp (by fun_prop)).mul (ih.comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem exists_klHitLim_le (t : Ioi (0 : ℝ)) (x u : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ L : List (ℝ × ℝ), L.Pairwise (fun p q => p.1 < q.1) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |klHitLim t x u L v| ≤ C * klWeight lam v
  | [], _ => ⟨0, le_rfl, fun v => by simp [klHitLim]⟩
  | [p], _ => by
    obtain ⟨C, hC, hb⟩ := exists_klProfile_hit_le t (x - p.1) u p.2 hlam
    refine ⟨C, hC, fun v => ?_⟩
    simp only [klHitLim]
    split_ifs with h
    · exact hb v h
    · rw [abs_zero]
      exact mul_nonneg hC (klWeight_pos _ _).le
  | p :: q :: L, hL => by
    obtain ⟨hp, hL'⟩ := List.pairwise_cons.mp hL
    have hr : 0 < q.1 - p.1 := sub_pos.mpr (hp q List.mem_cons_self)
    obtain ⟨D, hD, ih⟩ := exists_klHitLim_le t x u hlam (q :: L) hL'
    obtain ⟨C, hC, hb⟩ := exists_klProfile_hit_le t (x - p.1) u p.2 hlam
    set E := Real.exp ((q.1 - p.1) * (lam + 1) ^ 2) / Real.sqrt (4 * Real.pi * (q.1 - p.1))
    have hE : 0 ≤ E := by positivity
    have hm := klMass_nonneg
    refine ⟨C + E * D * klMass, by positivity, fun v => ?_⟩
    have hw := (klWeight_pos lam v).le
    simp only [klHitLim]
    split_ifs with h
    · refine (hb v h).trans ?_
      have : 0 ≤ E * D * klMass * klWeight lam v := by positivity
      linarith
    · refine (kl_conv_le (v := v) hlam hE hD (fun y => ?_) ih).trans ?_
      · rw [abs_of_nonneg (klHeat_nonneg _ _)]
        exact klHeat_le hr _ _
      · have : 0 ≤ C * klWeight lam v := by positivity
        linarith

end KPZIdentification.RBM.KernelLimit

end
