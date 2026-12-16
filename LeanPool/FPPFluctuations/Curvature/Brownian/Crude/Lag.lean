/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Integrated positive parts for the lag comparison (pl:3049–3053). -/

public section

open MeasureTheory Set Filter

namespace FPPCurvature

private theorem crude_ramp_integral (z b : ℝ) :
    IntegrableOn (fun c : ℝ => max (z - c) 0) (Ioi b) ∧
    (∫ c in Ioi b, max (z - c) 0) = max (z - b) 0 ^ 2 / 2 := by
  let a := max b z
  have hba : b ≤ a := le_max_left _ _
  have hI : Ioc b a ⊆ Ioi b := fun _ h => h.1
  have hzero : ∀ c ∈ Ioi b \ Ioc b a, max (z - c) 0 = 0 := by
    intro c hc
    exact max_eq_right (sub_nonpos.mpr ((le_max_right b z).trans (le_of_not_ge
      (fun h => hc.2 ⟨hc.1, h⟩))))
  have heq : ∀ c ∈ Ioc b a, max (z - c) 0 = z - c := by
    intro c hc
    by_cases hz : b ≤ z
    · exact max_eq_left (sub_nonneg.mpr (hc.2.trans_eq (max_eq_right hz)))
    · exact False.elim (hc.1.not_ge (hc.2.trans_eq (max_eq_left (le_of_not_ge hz))))
  have hi : IntervalIntegrable (fun c : ℝ => z - c) volume b a :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hpiece : IntegrableOn (fun c : ℝ => max (z - c) 0) (Ioc b a) :=
    (hi.1).congr_fun (fun c hc => (heq c hc).symm) measurableSet_Ioc
  have hins : (Ioc b a) ∪ (Ioi b \ Ioc b a) = Ioi b := union_sdiff_cancel hI
  refine ⟨?_, ?_⟩
  · rw [← hins]
    exact hpiece.union ((integrableOn_zero).congr_fun (fun c hc => (hzero c hc).symm)
      (measurableSet_Ioi.diff measurableSet_Ioc))
  · rw [← hins, integral_union_eq_left_of_forall (measurableSet_Ioi.diff measurableSet_Ioc) hzero]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hba,
      show (∫ c in b..a, z - c) = (∫ _c in b..a, z) - ∫ c in b..a, c from
        intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable b
          a),
      intervalIntegral.integral_const, integral_id]
    by_cases hz : b ≤ z
    · simp only [a, max_eq_right hz, max_eq_left (sub_nonneg.mpr hz), smul_eq_mul]
      ring
    · simp [a, max_eq_left (le_of_not_ge hz), max_eq_right (sub_nonpos.mpr (le_of_not_ge hz))]

/-- The expected positive-part ramp to the right of a lag threshold. -/
theorem crude_integral_expected_ramp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hX₂ : Integrable (fun ω => X ω ^ 2) P) (b : ℝ) :
    IntegrableOn (fun c => ∫ ω, max (X ω - c) 0 ∂P) (Ioi b) ∧
    (∫ c in Ioi b, ∫ ω, max (X ω - c) 0 ∂P) =
      ∫ ω, max (X ω - b) 0 ^ 2 / 2 ∂P := by
  let R (p : Ω × ℝ) := max (X p.1 - p.2) 0
  have hm : Measurable R := ((hX.comp measurable_fst).sub measurable_snd).max measurable_const
  have hs : Integrable (fun ω => max (X ω - b) 0 ^ 2 / 2) P := by
    refine ((hX₂.add (integrable_const (b ^ 2))).const_mul 2).mono'
      (((hX.sub_const b).max measurable_const).pow_const 2 |>.div_const _).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change max (X ω - b) 0 ^ 2 / 2 ≤ 2 * (X ω ^ 2 + b ^ 2)
    rcases le_or_gt 0 (X ω - b) with h | h
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg (X ω + b), sq_nonneg (X ω), sq_nonneg b]
    · rw [max_eq_right h.le]
      have hnon := add_nonneg (sq_nonneg (X ω)) (sq_nonneg b)
      norm_num
      positivity
  have hR : Integrable R (P.prod (volume.restrict (Ioi b))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun ω => (crude_ramp_integral (X ω) b).1
    · convert hs using 1
      funext ω
      simpa only [R, Real.norm_eq_abs, abs_of_nonneg (le_max_right (_ : ℝ) 0)] using
        (crude_ramp_integral (X ω) b).2
  refine ⟨hR.integral_prod_right, ?_⟩
  rw [← integral_prod_symm R hR, integral_prod R hR]
  exact integral_congr_ae (Eventually.of_forall fun ω => (crude_ramp_integral (X ω) b).2)

private theorem crude_integral_expected_left_ramp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hX₂ : Integrable (fun ω => X ω ^ 2) P) (b : ℝ) :
    IntegrableOn (fun c => ∫ ω, max (c - X ω) 0 ∂P) (Iic (-b)) ∧
    (∫ c in Iic (-b), ∫ ω, max (c - X ω) 0 ∂P) =
      ∫ ω, max (-X ω - b) 0 ^ 2 / 2 ∂P := by
  let R (c : ℝ) := ∫ ω, max (-X ω - c) 0 ∂P
  obtain ⟨hR, hi⟩ := crude_integral_expected_ramp hX.neg
    (by simpa only [Pi.neg_apply, neg_sq] using hX₂) b
  have he : R ∘ (fun c => -c) = fun c => ∫ ω, max (c - X ω) 0 ∂P := by
    funext c
    simp only [Function.comp_apply, R, sub_eq_add_neg, neg_neg, add_comm]
  refine ⟨?_, ?_⟩
  · rw [← he, IntegrableOn, ← restrict_Iio_eq_restrict_Iic (μ := volume), ← IntegrableOn]
    have hpre : (fun c : ℝ => -c) ⁻¹' Ioi b = Iio (-b) := by
      ext c
      change b < -c ↔ c < -b
      constructor <;> intro h <;> linarith
    rw [← hpre]
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hR
  · rw [← he]
    change (∫ c in Iic (-b), R (-c)) = _
    rw [integral_comp_neg_Iic, neg_neg]
    exact hi

private theorem crude_integrable_ramp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    Integrable (fun ω => max (X ω - c) 0) P ∧
    Integrable (fun ω => max (c - X ω) 0) P := by
  exact ⟨(hX.sub (integrable_const c)).sup (integrable_const 0),
    ((integrable_const c).sub hX).sup (integrable_const 0)⟩

/-- Both pointwise ramp formulas for the difference between expected minima. -/
theorem crude_lag_eq_ramps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A A' B : Ω → ℝ}
    (hA : Integrable A P) (hA' : Integrable A' P) (hB : Integrable B P)
    (hmean : ∫ ω, A' ω ∂P = ∫ ω, A ω ∂P) (c : ℝ) :
    let V := (∫ ω, min (A ω) (B ω + c) ∂P) - ∫ ω, min (A' ω) (B ω + c) ∂P
    V = (∫ ω, max (A' ω - B ω - c) 0 - max (A ω - B ω - c) 0 ∂P) ∧
    V = (∫ ω, max (c - (A' ω - B ω)) 0 - max (c - (A ω - B ω)) 0 ∂P) := by
  have hr := crude_integrable_ramp (hA.sub hB) c
  have hr' := crude_integrable_ramp (hA'.sub hB) c
  simp only [Pi.sub_apply] at hr hr'
  have hb : Integrable (fun ω => B ω + c) P := hB.fun_add (integrable_const c)
  have he₁ (x y : ℝ) : min x (y + c) = x - max (x - y - c) 0 := by
    rcases le_or_gt x (y + c) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [min_eq_right h.le, max_eq_left (by linarith)]
      ring
  have he₂ (x y : ℝ) : min x (y + c) = y + c - max (c - (x - y)) 0 := by
    rcases le_or_gt x (y + c) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h.le, max_eq_right (by linarith), sub_zero]
  dsimp only
  constructor
  · simp_rw [he₁]
    rw [integral_sub hA hr.1, integral_sub hA' hr'.1, integral_sub hr'.1 hr.1, hmean]
    ring
  · simp_rw [he₂]
    rw [integral_sub hb hr.2, integral_sub hb hr'.2, integral_sub hr'.2 hr.2]
    ring

/-- The expected lag difference is absolutely integrable. Its signed integral is half the
difference of second moments of the two gaps. -/
theorem crude_integral_lag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A A' B : Ω → ℝ}
    (hA : Integrable A P) (hA' : Integrable A' P) (hB : Integrable B P)
    (hmean : ∫ ω, A' ω ∂P = ∫ ω, A ω ∂P)
    (hΔ : Measurable (A - B)) (hΔ' : Measurable (A' - B))
    (hΔ₂ : Integrable (fun ω => (A ω - B ω) ^ 2) P)
    (hΔ'₂ : Integrable (fun ω => (A' ω - B ω) ^ 2) P) :
    let V := fun c : ℝ => (∫ ω, min (A ω) (B ω + c) ∂P) - ∫ ω, min (A' ω) (B ω + c) ∂P
    Integrable V ∧
      (∫ c, V c) = ((∫ ω, (A' ω - B ω) ^ 2 ∂P) - ∫ ω, (A ω - B ω) ^ 2 ∂P) / 2 := by
  dsimp only
  let V := fun c : ℝ => (∫ ω, min (A ω) (B ω + c) ∂P) - ∫ ω, min (A' ω) (B ω + c) ∂P
  obtain ⟨hp, he⟩ := crude_integral_expected_ramp hΔ hΔ₂ 0
  obtain ⟨hp', he'⟩ := crude_integral_expected_ramp hΔ' hΔ'₂ 0
  obtain ⟨hn, hf⟩ := crude_integral_expected_left_ramp hΔ hΔ₂ 0
  obtain ⟨hn', hf'⟩ := crude_integral_expected_left_ramp hΔ' hΔ'₂ 0
  simp only [neg_zero, Pi.sub_apply] at hp hp' he he' hn hn' hf hf'
  have hpos (c : ℝ) : V c = (∫ ω, max (A' ω - B ω - c) 0 ∂P) -
      ∫ ω, max (A ω - B ω - c) 0 ∂P :=
    (crude_lag_eq_ramps hA hA' hB hmean c).1.trans
      (integral_sub (crude_integrable_ramp (hA'.sub hB) c).1
        (crude_integrable_ramp (hA.sub hB) c).1)
  have hneg (c : ℝ) : V c = (∫ ω, max (c - (A' ω - B ω)) 0 ∂P) -
      ∫ ω, max (c - (A ω - B ω)) 0 ∂P :=
    (crude_lag_eq_ramps hA hA' hB hmean c).2.trans
      (integral_sub (crude_integrable_ramp (hA'.sub hB) c).2
        (crude_integrable_ramp (hA.sub hB) c).2)
  have hiPos : IntegrableOn V (Ioi 0) :=
    (hp'.sub hp).congr_fun (fun c _ => (hpos c).symm) measurableSet_Ioi
  have hiNeg : IntegrableOn V (Iic 0) :=
    (hn'.sub hn).congr_fun (fun c _ => (hneg c).symm) measurableSet_Iic
  have hu : Ioi (0 : ℝ) ∪ Iic 0 = univ := Ioi_union_Iic
  refine ⟨by simpa only [hu, integrableOn_univ] using hiPos.union hiNeg, ?_⟩
  change (∫ c, V c) = _
  have hdisjoint : Disjoint (Ioi (0 : ℝ)) (Iic 0) :=
    disjoint_left.mpr fun _ hp hn => not_le_of_gt hp hn
  rw [← setIntegral_univ, ← hu,
    setIntegral_union hdisjoint measurableSet_Iic hiPos hiNeg,
    setIntegral_congr_fun measurableSet_Ioi (fun c _ => hpos c), integral_sub hp' hp,
    setIntegral_congr_fun measurableSet_Iic (fun c _ => hneg c), integral_sub hn' hn,
    he', he, hf', hf]
  have hcombine (X : Ω → ℝ) (hX : Measurable X) (hi : Integrable (fun ω => X ω ^ 2) P) :
      (∫ ω, max (X ω - 0) 0 ^ 2 / 2 ∂P) + (∫ ω, max (-X ω - 0) 0 ^ 2 / 2 ∂P) =
        (∫ ω, X ω ^ 2 ∂P) / 2 := by
    have himax (Y : Ω → ℝ) (hY : Measurable Y) (hY₂ : Integrable (fun ω => Y ω ^ 2) P) :
        Integrable (fun ω => max (Y ω - 0) 0 ^ 2 / 2) P := by
      have hmeas : Measurable (fun ω => max (Y ω - 0) 0 ^ 2 / 2) :=
        (((hY.sub_const 0).max measurable_const).pow_const (2 : ℕ)).div_const 2
      refine hY₂.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sub_zero]
      rcases le_or_gt 0 (Y ω) with h | h
      · rw [max_eq_left h]
        linarith only [sq_nonneg (Y ω)]
      · rw [max_eq_right h.le]
        simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using sq_nonneg (Y ω)
    have hminus : Integrable (fun ω => max (-X ω - 0) 0 ^ 2 / 2) P :=
      himax (-X) hX.neg (by simpa only [Pi.neg_apply, neg_sq] using hi)
    rw [← integral_add (himax X hX hi) hminus, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [sub_zero]
    rcases le_or_gt 0 (X ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le)]
      ring
  have h₀ := hcombine (A - B) hΔ hΔ₂
  have hd := hcombine (A' - B) hΔ' hΔ'₂
  simp only [Pi.sub_apply] at h₀ hd
  linarith only [h₀, hd]

private theorem crude_ramp_sq_le_rpow {z b r : ℝ} (hb : 0 < b) (hr : 2 ≤ r) :
    max (z - b) 0 ^ 2 / 2 ≤ b ^ (2 - r) * |z| ^ r := by
  rcases le_or_gt z b with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    norm_num
    positivity
  have hz : 0 < z := hb.trans h
  rw [max_eq_left (sub_nonneg.mpr h.le), abs_of_pos hz]
  have hpow : b ^ (r - 2) ≤ z ^ (r - 2) :=
    Real.rpow_le_rpow hb.le h.le (sub_nonneg.mpr hr)
  calc
    (z - b) ^ 2 / 2 ≤ z ^ 2 := by
      nlinarith only [sq_nonneg z, mul_nonneg hb.le (sub_nonneg.mpr h.le)]
    _ ≤ b ^ (2 - r) * z ^ r := by
      rw [show 2 - r = -(r - 2) by ring, Real.rpow_neg hb.le, inv_mul_eq_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hb _)]
      calc
        _ ≤ z ^ 2 * z ^ (r - 2) := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        _ = z ^ r := by rw [← Real.rpow_natCast, ← Real.rpow_add hz]; congr 1; norm_num

/-- Truncating the lag at absolute value b is controlled by moments of the two gaps. -/
theorem crude_integral_abs_lag_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A A' B : Ω → ℝ}
    (hA : Integrable A P) (hA' : Integrable A' P) (hB : Integrable B P)
    (hmean : ∫ ω, A' ω ∂P = ∫ ω, A ω ∂P)
    (hΔ : Measurable (A - B)) (hΔ' : Measurable (A' - B))
    (hΔ₂ : Integrable (fun ω => (A ω - B ω) ^ 2) P)
    (hΔ'₂ : Integrable (fun ω => (A' ω - B ω) ^ 2) P)
    {r b : ℝ} (hr : 2 ≤ r) (hb : 0 < b)
    (hi : Integrable (fun ω => |A ω - B ω| ^ r) P)
    (hi' : Integrable (fun ω => |A' ω - B ω| ^ r) P) :
    let V := fun c : ℝ => (∫ ω, min (A ω) (B ω + c) ∂P) - ∫ ω, min (A' ω) (B ω + c) ∂P
    IntegrableOn (fun c => |V c|) {c | b < |c|} ∧
      (∫ c in {c | b < |c|}, |V c|) ≤ 2 * b ^ (2 - r) *
        ((∫ ω, |A ω - B ω| ^ r ∂P) + ∫ ω, |A' ω - B ω| ^ r ∂P) := by
  dsimp only
  let V := fun c : ℝ => (∫ ω, min (A ω) (B ω + c) ∂P) - ∫ ω, min (A' ω) (B ω + c) ∂P
  have hV : Integrable (fun c => |V c|) :=
    (crude_integral_lag hA hA' hB hmean hΔ hΔ' hΔ₂ hΔ'₂).1.abs
  refine ⟨hV.integrableOn, ?_⟩
  have hpos := crude_integral_expected_ramp hΔ hΔ₂ b
  have hpos' := crude_integral_expected_ramp hΔ' hΔ'₂ b
  have hneg := crude_integral_expected_left_ramp hΔ hΔ₂ b
  have hneg' := crude_integral_expected_left_ramp hΔ' hΔ'₂ b
  simp only [Pi.sub_apply] at hpos hpos' hneg hneg'
  have hbound {R S : ℝ → Ω → ℝ} {a : ℝ → ℝ} {E : Set ℝ}
      (hR : IntegrableOn (fun c => ∫ ω, R c ω ∂P) E)
      (hS : IntegrableOn (fun c => ∫ ω, S c ω ∂P) E)
      (hR₀ : ∀ c ω, 0 ≤ R c ω) (hS₀ : ∀ c ω, 0 ≤ S c ω)
      (ha : ∀ c, a c = (∫ ω, R c ω ∂P) - ∫ ω, S c ω ∂P)
      (hai : IntegrableOn (fun c => |a c|) E) :
      (∫ c in E, |a c|) ≤ (∫ c in E, ∫ ω, R c ω ∂P) + ∫ c in E, ∫ ω, S c ω ∂P := by
    rw [← integral_add hR hS]
    refine integral_mono hai (hR.add hS) fun c => ?_
    rw [ha]
    exact (abs_sub _ _).trans_eq
      (congrArg₂ (· + ·) (abs_of_nonneg (integral_nonneg (hR₀ c)))
        (abs_of_nonneg (integral_nonneg (hS₀ c))))
  have hright := hbound hpos'.1 hpos.1 (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _)
    (fun c => (crude_lag_eq_ramps hA hA' hB hmean c).1.trans
      (integral_sub (by simpa only [Pi.sub_apply] using (crude_integrable_ramp (hA'.sub hB) c).1)
        (by simpa only [Pi.sub_apply] using (crude_integrable_ramp (hA.sub hB) c).1)))
        hV.integrableOn
  have hleft := hbound hneg'.1 hneg.1 (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _)
    (fun c => (crude_lag_eq_ramps hA hA' hB hmean c).2.trans
      (integral_sub (by simpa only [Pi.sub_apply] using (crude_integrable_ramp (hA'.sub hB) c).2)
        (by simpa only [Pi.sub_apply] using (crude_integrable_ramp (hA.sub hB) c).2)))
        hV.integrableOn
  have hs : {c : ℝ | b < |c|} = Ioi b ∪ Iio (-b) := by
    ext c
    change b < |c| ↔ b < c ∨ c < -b
    rw [lt_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hd : Disjoint (Ioi b) (Iio (-b)) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      (show b < -b from (mem_Ioi.mp h₁).trans (mem_Iio.mp h₂)).not_ge (by linarith)
  change (∫ c in {c | b < |c|}, |V c|) ≤ _
  rw [hs, setIntegral_union hd measurableSet_Iio hV.integrableOn hV.integrableOn,
    ← integral_Iic_eq_integral_Iio]
  rw [hpos'.2, hpos.2] at hright
  rw [hneg'.2, hneg.2] at hleft
  have hm (X : Ω → ℝ) (hX : Measurable X) (hXr : Integrable (fun ω => |X ω| ^ r) P) :
      (∫ ω, max (X ω - b) 0 ^ 2 / 2 ∂P) ≤ b ^ (2 - r) * ∫ ω, |X ω| ^ r ∂P := by
    have hm : Measurable (fun ω => max (X ω - b) 0 ^ 2 / 2) :=
      (((hX.sub_const b).max measurable_const).pow_const (2 : ℕ)).div_const 2
    have hdom := hXr.const_mul (b ^ (2 - r))
    have hle (ω : Ω) : max (X ω - b) 0 ^ 2 / 2 ≤ b ^ (2 - r) * |X ω| ^ r :=
      crude_ramp_sq_le_rpow hb hr
    rw [← integral_const_mul]
    refine integral_mono (hdom.mono' hm.aestronglyMeasurable ?_) hdom hle
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle ω
  have hd₁ := hm (A - B) hΔ hi
  have hd₂ := hm (A' - B) hΔ' hi'
  have hd₃ := hm (-(A - B)) hΔ.neg (by simpa only [Pi.neg_apply, Pi.sub_apply, abs_neg] using hi)
  have hd₄ := hm (-(A' - B)) hΔ'.neg (by simpa only [Pi.neg_apply, Pi.sub_apply, abs_neg] using hi')
  simp only [Pi.neg_apply, Pi.sub_apply, abs_neg] at hd₁ hd₂ hd₃ hd₄
  linarith only [hright, hleft, hd₁, hd₂, hd₃, hd₄]

end FPPCurvature
