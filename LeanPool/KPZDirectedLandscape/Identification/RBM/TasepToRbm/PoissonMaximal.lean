/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Analysis.Complex.Exponential

/-!
# Exponential maximal inequality for Poisson walks (packet PK4d, step T3)

For independent Poisson(`h`) steps, Doob's inequality for `exp (θ (S_j − j h))` bounds the
probability that the centred walk exceeds `a √κ` somewhere in its first `κ` steps. This replaces
tightness in the functional limit theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal BigOperators

namespace KPZIdentification.RBM.TasepToRbm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private theorem hasSum_exp_poisson (h : ℝ≥0) (θ : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-h) * h ^ n / (n.factorial : ℝ) * Real.exp (θ * n))
      (Real.exp (h * (Real.exp θ - 1))) := by
  have h1 := (NormedSpace.expSeries_div_hasSum_exp ((h : ℝ) * Real.exp θ)).mul_left
    (Real.exp (-h))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h1
  convert! h1 using 1
  · funext n
    rw [mul_pow, ← Real.exp_natCast_mul, mul_comm θ]
    ring
  · congr 1
    ring

private theorem integrable_exp_of_hasLaw_poisson {X : Ω → ℕ} {h : ℝ≥0}
    (hX : HasLaw X (poissonMeasure h) P) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * X ω)) P ∧
      ∫ ω, Real.exp (θ * X ω) ∂P = Real.exp (h * (Real.exp θ - 1)) := by
  have hi : Integrable (fun n : ℕ => Real.exp (θ * n)) (poissonMeasure h) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, Real.abs_exp] using (hasSum_exp_poisson h θ).summable
  constructor
  · rw [← hX.map_eq] at hi
    exact hi.comp_aemeasurable hX.aemeasurable
  · have h1 : ∫ ω, Real.exp (θ * X ω) ∂P = ∫ n : ℕ, Real.exp (θ * n) ∂poissonMeasure h := by
      rw [← hX.map_eq, integral_map hX.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    rw [h1, integral_poissonMeasure]
    simpa only [smul_eq_mul] using (hasSum_exp_poisson h θ).tsum_eq

variable [IsProbabilityMeasure P]

/-- One-sided exponential maximal inequality. -/
private theorem measure_exists_le_centered_sum {X : ℕ → Ω → ℕ} {h : ℝ≥0}
    (hm : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (poissonMeasure h) P)
    (hind : iIndepFun X P) (θ c : ℝ) (κ : ℕ) :
    P {ω | ∃ j ≤ κ, c ≤ θ * ((∑ i ∈ range j, (X i ω : ℝ)) - h * j)} ≤
      ENNReal.ofReal (Real.exp (κ * (h * (Real.exp θ - 1 - θ)) - c)) := by
  set g : ℝ := h * (Real.exp θ - 1 - θ) with hg
  have hg0 : 0 ≤ g := mul_nonneg h.coe_nonneg (by linarith [Real.add_one_le_exp θ])
  let Y : ℕ → Ω → ℝ := fun i ω => Real.exp (θ * X i ω - θ * h)
  have hYm (i : ℕ) : Measurable (Y i) := by
    have : Measurable fun ω => (X i ω : ℝ) := measurable_from_nat.comp (hm i)
    fun_prop
  have hYind : iIndepFun Y P := hind.comp (fun _ n => Real.exp (θ * n - θ * h))
    (fun _ => Measurable.of_discrete)
  have hYi (i : ℕ) : Integrable (Y i) P ∧ ∫ ω, Y i ω ∂P = Real.exp g := by
    have h1 := integrable_exp_of_hasLaw_poisson (hX i) θ
    have h2 : Y i = fun ω => Real.exp (θ * X i ω) * Real.exp (-(θ * h)) := by
      funext ω
      rw [← Real.exp_add]
      rfl
    rw [h2]
    refine ⟨h1.1.mul_const _, ?_⟩
    rw [integral_mul_const, h1.2, ← Real.exp_add, hg]
    congr 1
    ring
  let 𝒢 : Filtration ℕ mΩ := Filtration.natural Y fun i => (hYm i).stronglyMeasurable
  -- The walk started one step late, so that it is adapted to the natural filtration.
  let E : ℕ → Ω → ℝ := fun j ω => ∏ i ∈ range (j + 1), Y i ω
  have hEad : StronglyAdapted 𝒢 E := by
    intro j
    refine Finset.stronglyMeasurable_fun_prod _ fun i hi => ?_
    exact ((Filtration.stronglyAdapted_natural fun i => (hYm i).stronglyMeasurable) i).mono
      (𝒢.mono (by have := mem_range.mp hi; omega))
  have hEint (j : ℕ) : Integrable (E j) P ∧ ∫ ω, E j ω ∂P = Real.exp ((j + 1 : ℕ) * g) := by
    induction j with
    | zero => simpa [E] using hYi 0
    | succ j ih =>
      have hi : IndepFun (E j) (Y (j + 1)) P := by
        have := hYind.indepFun_finsetProd_of_notMem hYm (s := range (j + 1)) (i := j + 1)
          (by simp)
        convert! this using 1
        funext ω
        simp [E]
      have he : E (j + 1) = fun ω => E j ω * Y (j + 1) ω := by
        funext ω
        exact prod_range_succ _ _
      rw [he]
      refine ⟨hi.integrable_mul ih.1 (hYi _).1, ?_⟩
      rw [hi.integral_fun_mul_eq_mul_integral ih.1.aestronglyMeasurable
        (hYi _).1.aestronglyMeasurable, ih.2, (hYi _).2, ← Real.exp_add]
      push_cast
      ring_nf
  have hE0 (j : ℕ) (ω : Ω) : 0 ≤ E j ω := prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hsub : Submartingale E 𝒢 P := by
    refine submartingale_nat hEad (fun j => (hEint j).1) fun j => ?_
    have he : E (j + 1) = E j * Y (j + 1) := by
      funext ω
      exact prod_range_succ _ _
    have h1 : P[E (j + 1) | 𝒢 j] =ᵐ[P] E j * P[Y (j + 1) | 𝒢 j] := by
      have := (hEint (j + 1)).1
      rw [he] at this ⊢
      exact condExp_mul_of_stronglyMeasurable_left (hEad j) this (hYi _).1
    have h2 := hYind.condExp_natural_ae_eq_of_lt (fun i => (hYm i).stronglyMeasurable)
      (Nat.lt_succ_self j)
    filter_upwards [h1, h2] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, (hYi _).2]
    exact le_mul_of_one_le_right (hE0 j ω) (Real.one_le_exp hg0)
  have hEexp (j : ℕ) (ω : Ω) :
      E j ω = Real.exp (θ * ((∑ i ∈ range (j + 1), (X i ω : ℝ)) - h * (j + 1 : ℕ))) := by
    simp only [E, Y]
    rw [← Real.exp_sum, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    congr 1
    ring
  by_cases hc : c ≤ 0
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by have : 0 ≤ (κ : ℝ) * g := by positivity
                              linarith)
  push Not at hc
  cases κ with
  | zero =>
    have : {ω | ∃ j ≤ 0, c ≤ θ * ((∑ i ∈ range j, (X i ω : ℝ)) - h * j)} = ∅ := by
      ext ω
      simpa using hc
    rw [this, measure_empty]
    exact zero_le
  | succ κ =>
    let ε : ℝ≥0 := ⟨Real.exp c, (Real.exp_pos c).le⟩
    have hmax := maximal_ineq hsub (fun j ω => hE0 j ω) (ε := ε) κ
    have hle : ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤
        (range (κ + 1)).sup' nonempty_range_add_one fun k => E k ω}, E κ ω ∂P) ≤
        ENNReal.ofReal (Real.exp ((κ + 1 : ℕ) * g)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← (hEint κ).2]
      exact setIntegral_le_integral (hEint κ).1 (Eventually.of_forall (hE0 κ))
    have hsubset : {ω | ∃ j ≤ κ + 1, c ≤ θ * ((∑ i ∈ range j, (X i ω : ℝ)) - h * j)} ⊆
        {ω | (ε : ℝ) ≤ (range (κ + 1)).sup' nonempty_range_add_one fun k => E k ω} := by
      rintro ω ⟨j, hj, hcj⟩
      cases j with
      | zero =>
        simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero, sub_zero] at hcj
        exact absurd hcj (not_le.mpr hc)
      | succ j =>
        have hj' : j ∈ range (κ + 1) := mem_range.mpr (by omega)
        refine le_trans ?_ (le_sup' (fun k => E k ω) hj')
        rw [hEexp]
        exact Real.exp_le_exp.mpr hcj
    refine (measure_mono hsubset).trans ?_
    have hε : (ε : ℝ≥0∞) = ENNReal.ofReal (Real.exp c) := by
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.exp_pos c).le]
      rfl
    have h3 := hmax.trans hle
    rw [hε] at h3
    rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos c),
      ENNReal.le_div_iff_mul_le (Or.inl (by simpa using Real.exp_pos c))
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3

/-- Two-sided maximal inequality on the diffusive scale: for `h > 0` and `κ` large, the centred
Poisson(`h`) walk exceeds `a √κ` within `κ` steps with probability at most
`2 exp (−a² / (4 h))`. -/
theorem measure_exists_le_abs_poisson_walk {X : ℕ → Ω → ℕ} {h : ℝ≥0} (hh : 0 < h)
    (hm : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (poissonMeasure h) P)
    (hind : iIndepFun X P) {a : ℝ} (ha : 0 < a) {κ : ℕ} (hκ : 0 < κ)
    (hκa : a / (2 * h) ≤ Real.sqrt κ) :
    P {ω | ∃ j ≤ κ, a * Real.sqrt κ ≤ |(∑ i ∈ range j, (X i ω : ℝ)) - h * j|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (4 * h)))) := by
  have hh' : (0 : ℝ) < h := hh
  have hq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by exact_mod_cast hκ)
  have hq2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt κ.cast_nonneg
  set q := Real.sqrt κ with hqdef
  let ϑ : ℝ := a / (2 * h)
  have hϑ : 0 < ϑ := by positivity
  have hside (σ : ℝ) (hσ : |σ| = 1) :
      P {ω | ∃ j ≤ κ, ϑ * a ≤ (σ * ϑ / q) * ((∑ i ∈ range j, (X i ω : ℝ)) - h * j)} ≤
        ENNReal.ofReal (Real.exp (-(a ^ 2 / (4 * h)))) := by
    refine (measure_exists_le_centered_sum hm hX hind _ _ κ).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have habs : |σ * ϑ / q| = ϑ / q := by
      rw [abs_div, abs_mul, hσ, one_mul, abs_of_pos hϑ, abs_of_pos hq]
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := σ * ϑ / q)
      (by rw [habs]; exact (div_le_one hq).mpr hκa)
    have h2 := (le_abs_self _).trans h1
    rw [← sq_abs, habs] at h2
    have h3 : (κ : ℝ) * (h * (Real.exp (σ * ϑ / q) - 1 - σ * ϑ / q)) ≤ h * ϑ ^ 2 := by
      calc _ ≤ (κ : ℝ) * (h * (ϑ / q) ^ 2) := by gcongr
        _ = _ := by rw [← hq2]; field_simp
    have h4 : (h : ℝ) * ϑ ^ 2 - ϑ * a = -(a ^ 2 / (4 * h)) := by
      simp only [ϑ]
      field_simp
      ring
    linarith
  have hcover : {ω | ∃ j ≤ κ, a * q ≤ |(∑ i ∈ range j, (X i ω : ℝ)) - h * j|} ⊆
      {ω | ∃ j ≤ κ, ϑ * a ≤ (1 * ϑ / q) * ((∑ i ∈ range j, (X i ω : ℝ)) - h * j)} ∪
        {ω | ∃ j ≤ κ, ϑ * a ≤ (-1 * ϑ / q) * ((∑ i ∈ range j, (X i ω : ℝ)) - h * j)} := by
    rintro ω ⟨j, hj, hω⟩
    have hpos : 0 < ϑ / q := by positivity
    have heq : ϑ * a = ϑ / q * (a * q) := by field_simp
    rcases le_abs.mp hω with hω | hω
    · refine Or.inl ⟨j, hj, ?_⟩
      rw [one_mul, heq]
      exact mul_le_mul_of_nonneg_left hω hpos.le
    · refine Or.inr ⟨j, hj, ?_⟩
      rw [heq]
      calc _ ≤ ϑ / q * -((∑ i ∈ range j, (X i ω : ℝ)) - h * j) :=
            mul_le_mul_of_nonneg_left hω hpos.le
        _ = _ := by ring
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add (hside 1 abs_one) (hside (-1) (by simp))

end KPZIdentification.RBM.TasepToRbm

end
