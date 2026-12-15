/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Abstract.Compact
import LeanPool.FPPFluctuations.Arr.Abstract.Tight.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Attainment and composition of weak limits of field arrays

The exponential moments and Borel–Cantelli bound the error from the kinetic
cost by a linear function of the crossing coordinate outside a compact set.
The quadratic kinetic cost then gives a minimizing crossing. The uniform
prelimit error bound transfers simultaneously over all endpoints in each box.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace FPPFluctuations.Arr

private noncomputable def arrUnitError (p : TimePair) (a b : ℝ) (ζ : FieldArray) : ℝ :=
  ⨆ (x : Icc a (a + 1)) (y : Icc b (b + 1)), |ζ p (x, y) - kin p.dur x y|

private theorem arr_continuous_eval (p : TimePair) (xy : ℝ × ℝ) :
    Continuous fun ζ : FieldArray => ζ p xy :=
  (continuous_eval_const xy).comp (continuous_apply p)

private theorem arrUnitError_specs (p : TimePair) (a b : ℝ) :
    Continuous (arrUnitError p a b) ∧
    ∀ ζ x y, x ∈ Icc a (a + 1) → y ∈ Icc b (b + 1) →
      |ζ p (x, y) - kin p.dur x y| ≤ arrUnitError p a b ζ := by
  let S := Icc a (a + 1) ×ˢ Icc b (b + 1)
  let f (ζ : FieldArray) (xy : ℝ × ℝ) := |ζ p xy - kin p.dur xy.1 xy.2|
  have hf : Continuous ↿f := by
    refine (((continuous_apply p).comp continuous_fst).eval continuous_snd |>.sub ?_).abs
    exact ((continuous_snd.snd.sub continuous_snd.fst).pow 2).div_const _
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have he (ζ : FieldArray) : arrUnitError p a b ζ = sSup (f ζ '' S) := by
    let g (xy : Icc a (a + 1) × Icc b (b + 1)) := f ζ (xy.1, xy.2)
    have hr : range g = f ζ '' S := by
      ext w
      constructor
      · rintro ⟨⟨x, y⟩, rfl⟩
        exact ⟨(x, y), ⟨x.property, y.property⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    have hg : BddAbove (range g) := hr ▸
      hS.bddAbove_image (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    change (⨆ x, ⨆ y, g (x, y)) = _
    rw [← ciSup_prod hg, iSup, hr]
  have hc : arrUnitError p a b = fun ζ => sSup (f ζ '' S) := funext he
  refine ⟨hc ▸ hS.continuous_sSup hf, ?_⟩
  intro ζ x y hx hy
  rw [he]
  exact le_csSup (hS.bddAbove_image (hf.comp (continuous_const.prodMk continuous_id)).continuousOn)
    ⟨(x, y), ⟨hx, hy⟩, rfl⟩

private theorem arrUnitError_ae_eventually {μ : Measure FieldArray} (p : TimePair) (C : ℝ)
    (hm : ∀ a b, ∫⁻ ζ, ENNReal.ofReal (Real.exp (arrUnitError p a b ζ)) ∂μ ≤ ENNReal.ofReal C)
    (a b : ℕ → ℝ) :
    ∀ᵐ ζ ∂μ, ∀ᶠ n : ℕ in atTop, arrUnitError p (a n) (b n) ζ ≤ n := by
  let E (n : ℕ) := {ζ | (n : ℝ) < arrUnitError p (a n) (b n) ζ}
  have hE (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (C * Real.exp (-(n : ℝ))) := by
    let f (ζ : FieldArray) := ENNReal.ofReal (Real.exp (arrUnitError p (a n) (b n) ζ))
    have hf : Measurable f :=
      (arrUnitError_specs p (a n) (b n)).1.rexp.measurable.ennreal_ofReal
    calc
      _ ≤ μ {ζ | ENNReal.ofReal (Real.exp n) ≤ f ζ} :=
        measure_mono (s := E n) fun ζ hζ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hζ.le)
      _ ≤ (∫⁻ ζ, f ζ ∂μ) / ENNReal.ofReal (Real.exp n) :=
        meas_ge_le_lintegral_div hf.aemeasurable (by positivity) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C / ENNReal.ofReal (Real.exp n) := by
        gcongr
        exact hm (a n) (b n)
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv, Real.exp_neg]
  have hs := (Real.summable_exp_neg_nat.mul_left C).tsum_ofReal_ne_top
  have hfin : (∑' n, μ (E n)) ≠ ∞ := ((tsum_le_tsum hE).trans_lt hs.lt_top).ne
  simpa only [E, mem_ofPred_eq, not_lt] using ae_eventually_notMem hfin

private theorem arr_ae_linear_error {μ : Measure FieldArray}
    (hm : ∀ p : TimePair, ∃ C : ℝ, ∀ a b,
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (arrUnitError p a b ζ)) ∂μ ≤ ENNReal.ofReal C) :
    ∀ᵐ ζ ∂μ, ∀ (p : TimePair) (x : ℝ), ∀ᶠ z : ℝ in cocompact ℝ,
      |ζ p (x, z) - kin p.dur x z| ≤ |z| ∧ |ζ p (z, x) - kin p.dur z x| ≤ |z| := by
  have hcells : ∀ᵐ ζ ∂μ, ∀ (p : TimePair) (j : ℤ),
      ∀ᶠ n : ℕ in atTop,
        arrUnitError p j n ζ ≤ n ∧ arrUnitError p j (-n - 1) ζ ≤ n ∧
        arrUnitError p n j ζ ≤ n ∧ arrUnitError p (-n - 1) j ζ ≤ n := by
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro j
    obtain ⟨C, hC⟩ := hm p
    filter_upwards [arrUnitError_ae_eventually p C hC (fun _ => j) (fun n => n),
      arrUnitError_ae_eventually p C hC (fun _ => j) (fun n => -n - 1),
      arrUnitError_ae_eventually p C hC (fun n => n) (fun _ => j),
      arrUnitError_ae_eventually p C hC (fun n => -n - 1) (fun _ => j)] with ζ h₁ h₂ h₃ h₄
    filter_upwards [h₁, h₂, h₃, h₄] with n hn₁ hn₂ hn₃ hn₄
    exact ⟨hn₁, hn₂, hn₃, hn₄⟩
  filter_upwards [hcells] with ζ hζ p x
  let j : ℤ := ⌊x⌋
  have hx : x ∈ Icc (j : ℝ) (j + 1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hζ p j)
  apply Metric.mem_cocompact_of_closedBall_compl_subset 0
  refine ⟨N, fun z hz => ?_⟩
  have hz' : (N : ℝ) < |z| := by
    simpa only [mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] using hz
  let n : ℕ := ⌊|z|⌋₊
  have hn : (n : ℝ) ≤ |z| := Nat.floor_le (abs_nonneg _)
  have hn' : |z| < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnN : N ≤ n := Nat.le_floor hz'.le
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hN n hnN
  rcases le_total 0 z with h | h
  · have hm : z ∈ Icc (n : ℝ) (n + 1) := by
      rw [abs_of_nonneg h] at hn hn'
      exact ⟨hn, hn'.le⟩
    exact ⟨((arrUnitError_specs p j n).2 ζ x z hx hm).trans (h₁.trans hn),
      ((arrUnitError_specs p n j).2 ζ z x hm hx).trans (h₃.trans hn)⟩
  · have hm : z ∈ Icc (-(n : ℝ) - 1) (-(n : ℝ) - 1 + 1) := by
      rw [abs_of_nonpos h] at hn hn'
      exact ⟨by linarith only [hn'], by linarith only [hn]⟩
    exact ⟨((arrUnitError_specs p j (-n - 1)).2 ζ x z hx hm).trans (h₂.trans hn),
      ((arrUnitError_specs p (-n - 1) j).2 ζ z x hm hx).trans (h₄.trans hn)⟩

private theorem arr_kin_linear_lower {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    2 * |y - x| - 2 * r ≤ kin r x y := by
  rw [kin, le_div_iff₀ (mul_pos two_pos hr)]
  nlinarith only [sq_nonneg (|y - x| - 2 * r), sq_abs (y - x)]

private theorem arr_exists_min_crossing (ζ : FieldArray) (p q : TimePair) (x y : ℝ)
    (hp : ∀ᶠ z in cocompact ℝ, |ζ p (x, z) - kin p.dur x z| ≤ |z|)
    (hq : ∀ᶠ z in cocompact ℝ, |ζ q (z, y) - kin q.dur z y| ≤ |z|) :
    ∃ z, ∀ w, ζ p (x, z) + ζ q (z, y) ≤ ζ p (x, w) + ζ q (w, y) := by
  let f (z : ℝ) := ζ p (x, z) + ζ q (z, y)
  have hf : Continuous f := ((ζ p).continuous.comp
    (continuous_const.prodMk continuous_id)).add
    ((ζ q).continuous.comp (continuous_id.prodMk continuous_const))
  apply hf.exists_forall_le' 0
  have hfar : ∀ᶠ z : ℝ in cocompact ℝ,
      f 0 + 2 * |x| + 2 * |y| + 2 * (p.dur : ℝ) + 2 * (q.dur : ℝ) ≤ |z| := by
    apply Metric.mem_cocompact_of_closedBall_compl_subset 0
    refine ⟨f 0 + 2 * |x| + 2 * |y| + 2 * (p.dur : ℝ) + 2 * (q.dur : ℝ), fun z hz => ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hz
    exact hz.le
  filter_upwards [hp, hq, hfar] with z hzp hzq hz
  have hp' := arr_kin_linear_lower (Rat.cast_pos.mpr p.dur_pos) x z
  have hq' := arr_kin_linear_lower (Rat.cast_pos.mpr q.dur_pos) z y
  have hx := abs_sub_le z x 0
  have hy := abs_sub_le z y 0
  rw [sub_zero, sub_zero] at hx hy
  rw [abs_sub_comm z y] at hy
  dsimp only [f] at hz ⊢
  linarith only [hp', hq', hx, hy, hz, abs_nonneg z, (abs_le.mp hzp).1, (abs_le.mp hzq).1]

private theorem arr_infOver_ge_lower_bound {K c : ℝ} (hK : 0 ≤ K) (F G : FieldMap) (x y : ℝ)
    (hc : ∀ z, c ≤ F (x, z) + G (z, y)) : c ≤ infOver K F G x y := by
  have : Nonempty (Icc (-K) K) := ⟨⟨0, neg_nonpos.mpr hK, hK⟩⟩
  exact le_ciInf fun z => hc z

/-- (comp) in the limit (l.284): the exact prelimit upper bound (`hup`), the prelimit truncation of
the crossing (`hlow`, from `tube`), and coercivity from the limit cell moments (`hmom`, R1-04). -/
theorem ae_isComposable_of_tendsto {ν : ℕ → ProbabilityMeasure FieldArray}
    {μ : ProbabilityMeasure FieldArray} (hν : Tendsto ν atTop (𝓝 μ))
    (hup : ∀ (p q : TimePair) (h : p.v = q.u), ∀ᶠ k in atTop,
      (ν k : Measure FieldArray)
        {ζ | ∀ x y z : ℝ, ζ (p.join q h) (x, y) ≤ ζ p (x, z) + ζ q (z, y)} = 1)
    (hlow : ∀ (p q : TimePair) (h : p.v = q.u) (N η ε : ℝ), 0 < η → 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ k in atTop, (ν k : Measure FieldArray)
        {ζ | ∃ x y : ℝ, |x| ≤ N ∧ |y| ≤ N ∧ ζ (p.join q h) (x, y) + η < infOver K (ζ p) (ζ q) x y} ≤
          ENNReal.ofReal ε)
    (hmom : ∀ p : TimePair, ∃ C : ℝ, ∀ x₀ y₀ : ℝ,
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (⨆ (x : Set.Icc x₀ (x₀ + 1)) (y : Set.Icc y₀ (y₀ + 1)),
        |ζ p ((x : ℝ), (y : ℝ)) - kin p.dur x y|)) ∂(μ : Measure FieldArray) ≤ ENNReal.ofReal C) :
    ∀ᵐ ζ ∂(μ : Measure FieldArray), IsComposable ζ := by
  have hu : ∀ᵐ ζ ∂(μ : Measure FieldArray), ∀ (p q : TimePair) (h : p.v = q.u) (x y z : ℝ),
      ζ (p.join q h) (x, y) ≤ ζ p (x, z) + ζ q (z, y) := by
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro h
    let F := {ζ : FieldArray | ∀ x y z : ℝ, ζ (p.join q h) (x, y) ≤ ζ p (x, z) + ζ q (z, y)}
    have hF : IsClosed F := by
      have he : F = ⋂ (x : ℝ) (y : ℝ) (z : ℝ),
          {ζ | ζ (p.join q h) (x, y) ≤ ζ p (x, z) + ζ q (z, y)} := by
        ext ζ
        simp only [F, mem_ofPred_eq, mem_iInter]
      rw [he]
      exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
        isClosed_le (arr_continuous_eval _ _) ((arr_continuous_eval _ _).add (arr_continuous_eval _
        _))
    exact (mem_ae_iff_prob_eq_one hF.measurableSet).mpr
      (measure_eq_one_of_tendsto_of_isClosed hν hF (hup p q h))
  have hl : ∀ᵐ ζ ∂(μ : Measure FieldArray), ∀ (p q : TimePair) (h : p.v = q.u) (N m : ℕ),
      ¬ ∃ x y : ℝ, |x| ≤ N ∧ |y| ≤ N ∧
        ∀ z, ζ (p.join q h) (x, y) + 1 / (m + 1 : ℝ) ≤ ζ p (x, z) + ζ q (z, y) := by
    simp only [ae_all_iff]
    intro p q h N m
    let η : ℝ := 1 / (2 * (m + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    rw [ae_iff]
    simp only [not_not]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : 0 < (ε : ℝ) := hε
    obtain ⟨K, hK, hpre⟩ := hlow p q h N η ε hη hε'
    let G := {ζ : FieldArray | ∃ x y : ℝ, |x| ≤ N ∧ |y| ≤ N ∧
      ζ (p.join q h) (x, y) + η < infOver K (ζ p) (ζ q) x y}
    have hG : IsOpen G := by
      have he : G = ⋃ (x : ℝ) (y : ℝ) (_ : |x| ≤ N) (_ : |y| ≤ N),
          {ζ | ζ (p.join q h) (x, y) + η < infOver K (ζ p) (ζ q) x y} := by
        ext ζ
        simp only [G, mem_iUnion, mem_ofPred_eq]
        exact ⟨fun ⟨x, y, hx, hy, hxy⟩ => ⟨x, y, hx, hy, hxy⟩,
          fun ⟨x, y, hx, hy, hxy⟩ => ⟨x, y, hx, hy, hxy⟩⟩
      rw [he]
      refine isOpen_iUnion fun x => isOpen_iUnion fun y => isOpen_iUnion fun _ =>
        isOpen_iUnion fun _ => isOpen_lt ((arr_continuous_eval _ _).add continuous_const) ?_
      exact (continuous_infOver hK).comp
        (show Continuous (fun ζ : FieldArray => (ζ p, ζ q, (x, y))) from
          (continuous_apply p).prodMk ((continuous_apply q).prodMk continuous_const))
    simp only [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine (measure_mono (t := G) ?_).trans (measure_le_of_tendsto_of_isOpen hν hG hpre)
    rintro ζ ⟨x, y, hx, hy, hz⟩
    refine ⟨x, y, hx, hy, lt_of_lt_of_le ?_ (arr_infOver_ge_lower_bound hK _ _ x y hz)⟩
    apply add_lt_add_right
    dsimp [η]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) m])
  filter_upwards [hu, hl, arr_ae_linear_error hmom] with ζ hU hL hCo
  intro p q h x y
  refine ⟨hU p q h x y, ?_⟩
  obtain ⟨z, hz⟩ := arr_exists_min_crossing ζ p q x y
    ((hCo p x).mono fun _ hz => hz.1) ((hCo q y).mono fun _ hz => hz.2)
  refine ⟨z, le_antisymm (hU p q h x y z) ?_⟩
  by_contra! hgap
  obtain ⟨N, hN⟩ := exists_nat_ge (max |x| |y|)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgap)
  exact hL p q h N m ⟨x, y, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN,
    fun w => ((lt_sub_iff_add_lt'.mp hm).le).trans (hz w)⟩

end FPPFluctuations.Arr
