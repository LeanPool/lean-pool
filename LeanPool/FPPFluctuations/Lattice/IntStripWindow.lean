/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.IntPowerScale
import LeanPool.FPPFluctuations.Lattice.ScRegDet.Holder
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simultaneous strip comparison on intrinsic windows

The strip comparison in `intrinsic.tex`, lines 176–180, applies to each pair of
endpoints at its actual chord slope. The comparison is uniform over bounded
windows of transverse coordinates, including when both faces move with the
reference length.
-/

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem intStripWindow_growth (μ : PtNorm 1) {C : ℝ} (hC : 0 < C)
    (hsecond : ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - 1 / 4)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      c * s ^ (1 / 6 : ℝ) ≤ scaleR μ s t := by
  obtain ⟨c, hc, h⟩ :=
    int_scaleR_growth_ge_of_secondDiff_le μ (p := (3 : ℝ) / 2 - 1 / 4)
      (by norm_num) hC zero_lt_one (fun t ht => hsecond t (ht.trans (by norm_num)))
  have he : (((3 : ℝ) / 2 - 1 / 4) - 1) / (2 * (3 / 2 - 1 / 4) - 1) = 1 / 6 := by
    norm_num
  rw [he] at h
  exact ⟨c, hc, h⟩

/-- The sub-square-root upper bound makes the transverse width sublinear. -/
private theorem intStripWindow_width_ratio (n : ℕ → ℕ) (q : ℕ → ℝ)
    (hn : Tendsto (fun j => (n j : ℝ)) atTop atTop) (hq : ∀ j, 0 < q j)
    {C ξ : ℝ} (hξ : 0 < ξ)
    (hbound : ∀ᶠ j in atTop, q j ≤ C * (n j : ℝ) ^ ((1 : ℝ) / 2 - ξ)) :
    Tendsto (fun j => q j ^ 2 / (n j : ℝ)) atTop (𝓝 0) := by
  have hp := (tendsto_rpow_neg_atTop (show 0 < 2 * ξ by positivity)).comp hn
  have hlim : Tendsto (fun j => C ^ 2 * (n j : ℝ) ^ (-(2 * ξ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hp.const_mul (C ^ 2)
  refine tendsto_const_nhds.squeeze' hlim
    (.of_forall fun j => div_nonneg (sq_nonneg _) (Nat.cast_nonneg (n j))) ?_
  filter_upwards [hbound, hn.eventually_ge_atTop 1] with j hupper hn₁
  have hn₀ : (0 : ℝ) < n j := zero_lt_one.trans_le hn₁
  apply (div_le_iff₀ hn₀).2
  calc
    q j ^ 2 ≤ (C * (n j : ℝ) ^ ((1 : ℝ) / 2 - ξ)) ^ 2 :=
      pow_le_pow_left₀ (hq j).le hupper 2
    _ = C ^ 2 * (n j : ℝ) ^ (1 - 2 * ξ) := by
      rw [mul_pow, sq ((n j : ℝ) ^ ((1 : ℝ) / 2 - ξ)), ← Real.rpow_add hn₀]
      congr 2
      ring
    _ = C ^ 2 * (n j : ℝ) ^ (-(2 * ξ)) * (n j : ℝ) := by
      have hpow : (n j : ℝ) ^ (-(2 * ξ)) * (n j : ℝ) =
          (n j : ℝ) ^ (1 - 2 * ξ) := by
        calc
          _ = (n j : ℝ) ^ (-(2 * ξ)) * (n j : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hn₀, show -(2 * ξ) + 1 = 1 - 2 * ξ by ring]
      rw [mul_assoc, hpow]

private theorem intStripWindow_eventually_log_budget (n m : ℕ → ℕ) (q : ℕ → ℝ)
    (hm : Tendsto (fun j => (m j : ℝ)) atTop atTop)
    {β c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε)
    (hupper : ∀ᶠ j in atTop, (m j : ℝ) ≤ β * n j)
    (hlower : ∀ᶠ j in atTop, c * (n j : ℝ) ^ (1 / 6 : ℝ) ≤ q j) :
    ∀ᶠ j in atTop, C * Real.log (m j) ^ C ≤ ε * q j := by
  let K := max 1 β ^ (1 / 6 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left ..)) _
  have hsmall : 0 < ε * c / (C * K) := by positivity
  have hsmallO := isLittleO_log_rpow_rpow_atTop C (show (0 : ℝ) < 1 / 6 by norm_num)
  have hlog := hm.eventually (hsmallO.bound hsmall)
  filter_upwards [hlog, hupper, hlower, hm.eventually_ge_atTop 1] with j hlogj hu hl hm₁
  have hm₀ : 0 ≤ (m j : ℝ) := Nat.cast_nonneg _
  have hn₀ : 0 ≤ (n j : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hm₁) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hm₀ _)] at hlogj
  have hpow : (m j : ℝ) ^ (1 / 6 : ℝ) ≤ K * (n j : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.mul_rpow (le_trans zero_le_one (le_max_left ..)) hn₀]
    exact Real.rpow_le_rpow hm₀
      (hu.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hn₀)) (by norm_num)
  calc
    C * Real.log (m j) ^ C ≤ C * (ε * c / (C * K) * (m j : ℝ) ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogj hC.le
    _ ≤ C * (ε * c / (C * K) * (K * (n j : ℝ) ^ (1 / 6 : ℝ))) := by gcongr
    _ = ε * (c * (n j : ℝ) ^ (1 / 6 : ℝ)) := by field_simp
    _ ≤ ε * q j := mul_le_mul_of_nonneg_left hl hε.le

private theorem intStripWindow_height {t w B : ℝ} {a u : ℤ} (hw : 0 < w)
    (hu : |intSpace t w hw a u| ≤ B) : |(u : ℝ) - t * a| ≤ B * w := by
  change |((u : ℝ) - t * a) / w| ≤ B at hu
  rw [abs_div, abs_of_pos hw] at hu
  exact (div_le_iff₀ hw).1 hu

private theorem intStripWindow_chord {t w B α : ℝ} {a u v : ℤ} {m : ℕ}
    (hw : 0 < w) (hB : 0 < B) (hα : 0 < α) (ht : |t| ≤ 1)
    (hwm : α * w ≤ m) (hu : |intSpace t w hw a u| ≤ B)
    (hv : |intSpace t w hw (a + (m : ℤ)) v| ≤ B) :
    |(v : ℝ) - u| ≤ (1 + 2 * B / α) * m := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hvm := intStripWindow_height hw hv
  rw [Int.cast_add, Int.cast_natCast] at hvm
  have hum := intStripWindow_height hw hu
  have hdiff : |((v : ℝ) - t * ((a : ℝ) + m)) - ((u : ℝ) - t * a)| ≤ 2 * B * w :=
    calc
      _ ≤ |(v : ℝ) - t * ((a : ℝ) + m)| + |(u : ℝ) - t * a| := abs_sub _ _
      _ ≤ 2 * B * w := by linarith only [hvm, hum]
  have hmul : |t * (m : ℝ)| ≤ m := by
    rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_of_le_one_left hm ht
  have hw' : w ≤ (m : ℝ) / α := (le_div_iff₀ hα).2 (by simpa only [mul_comm] using hwm)
  calc
    |(v : ℝ) - u| =
        |(((v : ℝ) - t * ((a : ℝ) + m)) - ((u : ℝ) - t * a)) + t * m| := by
      congr 1
      ring
    _ ≤ 2 * B * w + m := (abs_add_le ..).trans (add_le_add hdiff hmul)
    _ ≤ 2 * B * ((m : ℝ) / α) + m :=
      add_le_add (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 2 * B)) le_rfl
    _ = (1 + 2 * B / α) * m := by ring

private noncomputable def intStripWindowHeights (x : ℝ) (r : ℕ) : Finset ℤ :=
  Finset.Icc (⌊x⌋ - (r : ℤ)) (⌊x⌋ + (r : ℤ))

private theorem intStripWindow_mem_heights {x R : ℝ} {i : ℤ} {r : ℕ}
    (hi : |(i : ℝ) - x| ≤ R) (hr : R + 1 ≤ r) : i ∈ intStripWindowHeights x r := by
  obtain ⟨hl, hu⟩ := abs_le.1 hi
  have hfloor := Int.floor_le x
  have hfloor' := Int.lt_floor_add_one x
  apply Finset.mem_Icc.2
  constructor
  · have h : (⌊x⌋ : ℝ) - (r : ℝ) ≤ i := by linarith only [hl, hr, hfloor]
    exact_mod_cast h
  · have h : (i : ℝ) ≤ (⌊x⌋ : ℝ) + (r : ℝ) := by linarith only [hu, hr, hfloor']
    exact_mod_cast h

private theorem intStripWindow_card_heights (x : ℝ) (r : ℕ) :
    (intStripWindowHeights x r).card = 2 * r + 1 := by
  rw [intStripWindowHeights, Int.card_Icc]
  omega

private theorem intStripWindow_measurable (a b : ℤ) (t w B δ : ℝ) (hw : 0 < w) :
    MeasurableSet {ω | ∃ u v : ℤ, |intSpace t w hw a u| ≤ B ∧
      |intSpace t w hw b v| ≤ B ∧
      (passageTime ω (vtx a u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal δ <
        stripTime a b ω (vtx a u) (vtx b v)} := by
  classical
  rw [show {ω | ∃ u v : ℤ, |intSpace t w hw a u| ≤ B ∧
      |intSpace t w hw b v| ≤ B ∧
      (passageTime ω (vtx a u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal δ <
        stripTime a b ω (vtx a u) (vtx b v)} =
      ⋃ u : ℤ, ⋃ v : ℤ, {ω | |intSpace t w hw a u| ≤ B ∧
        |intSpace t w hw b v| ≤ B ∧
        (passageTime ω (vtx a u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal δ <
          stripTime a b ω (vtx a u) (vtx b v)} by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_
  by_cases hu : |intSpace t w hw a u| ≤ B
  · by_cases hv : |intSpace t w hw b v| ≤ B
    · simp only [hu, hv, true_and]
      exact measurableSet_lt ((measurable_passageTime _ _).coe_nnreal_ennreal.add_const _)
        (measurable_stripTime _ _ _ _)
    · simp [hv]
  · simp [hu]

/-- Comparison on a pair of finite transverse windows at a fixed strip length. -/
private theorem intStripWindow_measure_le (P : Measure (Config 1))
    (a : ℤ) (m k : ℕ) (t w B δ p : ℝ) (hw : 0 < w) (hm : 1 ≤ m)
    (hr : B * w + 1 ≤ (k : ℝ) * m) (hp : 0 ≤ p)
    (hpair : ∀ u v : ℤ, |intSpace t w hw a u| ≤ B →
      |intSpace t w hw (a + (m : ℤ)) v| ≤ B →
      P {ω | (passageTime ω (vtx a u) (vtx (a + (m : ℤ)) v) : ℝ≥0∞) +
        ENNReal.ofReal δ < stripTime a (a + (m : ℤ)) ω (vtx a u) (vtx (a + (m : ℤ)) v)}
        ≤ ENNReal.ofReal p) :
    P {ω | ∃ u v : ℤ, |intSpace t w hw a u| ≤ B ∧
      |intSpace t w hw (a + (m : ℤ)) v| ≤ B ∧
      (passageTime ω (vtx a u) (vtx (a + (m : ℤ)) v) : ℝ≥0∞) + ENNReal.ofReal δ <
        stripTime a (a + (m : ℤ)) ω (vtx a u) (vtx (a + (m : ℤ)) v)} ≤
      ENNReal.ofReal (((2 * (k : ℝ) + 1) * m) ^ 2 * p) := by
  let b := a + (m : ℤ)
  let S := (intStripWindowHeights (t * a) (k * m)).product
    (intStripWindowHeights (t * b) (k * m))
  let E (z : ℤ × ℤ) : Set (Config 1) :=
    {ω | |intSpace t w hw a z.1| ≤ B ∧ |intSpace t w hw b z.2| ≤ B ∧
      (passageTime ω (vtx a z.1) (vtx b z.2) : ℝ≥0∞) + ENNReal.ofReal δ <
        stripTime a b ω (vtx a z.1) (vtx b z.2)}
  have hcover : {ω | ∃ u v : ℤ, ω ∈ E (u, v)} ⊆ ⋃ z ∈ S, E z := by
    have hr' : B * w + 1 ≤ ((k * m : ℕ) : ℝ) := by simpa only [Nat.cast_mul] using hr
    rintro ω ⟨u, v, hu, hv, hcost⟩
    refine mem_iUnion.2 ⟨(u, v), mem_iUnion.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩,
      ⟨hu, hv, hcost⟩⟩⟩
    · exact intStripWindow_mem_heights (intStripWindow_height hw hu) hr'
    · exact intStripWindow_mem_heights (intStripWindow_height hw hv) hr'
  have hE (z : ℤ × ℤ) : P (E z) ≤ ENNReal.ofReal p := by
    by_cases hu : |intSpace t w hw a z.1| ≤ B
    · by_cases hv : |intSpace t w hw b z.2| ≤ B
      · exact (measure_mono (s := E z) (fun _ hz => hz.2.2)).trans (hpair z.1 z.2 hu hv)
      · simp [E, hv]
    · simp [E, hu]
  have hcard : (S.card : ℝ) ≤ ((2 * (k : ℝ) + 1) * m) ^ 2 := by
    dsimp only [S]
    rw [Finset.product_eq_sprod, Finset.card_product, intStripWindow_card_heights,
      intStripWindow_card_heights,
      Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_two, Nat.cast_one, ← sq]
    apply pow_le_pow_left₀ (by positivity) _ 2
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [hm']
  change P {ω | ∃ u v : ℤ, ω ∈ E (u, v)} ≤ _
  calc
    _ ≤ P (⋃ z ∈ S, E z) := measure_mono hcover
    _ ≤ ∑ z ∈ S, P (E z) := measure_biUnion_finset_le S E
    _ ≤ ∑ _z ∈ S, ENNReal.ofReal p := Finset.sum_le_sum fun z _ => hE z
    _ = ENNReal.ofReal ((S.card : ℝ) * p) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hp)

public section

/-- Uniform strip-versus-free comparison over any fixed pair of intrinsic
windows, conditional on the second-difference and envelope power bounds. -/
theorem int_strip_compare_on_window_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_secondDiff_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ)
        (_hε : 0 < ε) (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_pow_scaleB_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
            envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (hα : 0 < α)
    (hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    Tendsto (fun j =>
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      let hw := sq_pos_of_pos (hq j)
      let b := a j + (m j : ℤ)
      P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
        |intSpace (t j) w hw b v| ≤ B ∧
        (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
          stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0) := by
  let q (j : ℕ) := scaleR μ (n j) (t j)
  let w (j : ℕ) := q j ^ 2
  have hw (j : ℕ) : 0 < w j := sq_pos_of_pos (hq j)
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ (hm.mono fun _ h => h.1)
    exact (tendsto_id.const_mul_atTop hα).comp hnR
  have hn₁ := hnR.eventually_ge_atTop 1
  obtain ⟨A, hA, hsecond⟩ :=
    h_secondDiff_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)
  obtain ⟨c, hc, hgrowth⟩ := intStripWindow_growth μ hA hsecond
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    have h := isC1HolderOnCircle_of_secondDiff_le_rpow μ
      (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ)
      (show 1 < (3 : ℝ) / 2 - 1 / 4 by norm_num)
      (by norm_num) hsecond
    convert h using 1
    norm_num
  obtain ⟨D, ξ, _, hξ, _, henvelope⟩ :=
    h_pow_scaleB_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ
  have hupper : ∀ᶠ j in atTop, q j ≤ D * (n j : ℝ) ^ ((1 : ℝ) / 2 - ξ) := by
    filter_upwards [hn₁] with j hj
    calc
      q j = scaleRA μ 1 (n j) (t j) := (scaleRA_one μ _ _).symm
      _ ≤ envelopeB μ (1 / 10) 1 (n j) (t j) :=
        scaleRA_le_envelopeB μ (by norm_num) zero_lt_one hj (t j)
      _ ≤ _ := henvelope (t j) (ht j) _ hj
  have hratio := intStripWindow_width_ratio n q hnR hq hξ hupper
  have hwidth : ∀ᶠ j in atTop, w j ≤ (n j : ℝ) := by
    filter_upwards [(tendsto_order.1 hratio).2 1 zero_lt_one, hn₁] with j hj hjn
    exact (div_le_one (zero_lt_one.trans_le hjn)).1 hj.le
  let L := 1 + 2 * B / α
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨C, hC, hcompare⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
    F (h_assumptionW F hexp hatom) P hP μ hμ
    (h_strictConvex F hexp hatom P hP μ hμ)
    (by norm_num) (by norm_num) hC1 L hL
  obtain ⟨Cp, hCp, hpair⟩ := hcompare 3
  have hlog : ∀ᶠ j in atTop, C * Real.log (m j) ^ C ≤ ε * q j :=
    intStripWindow_eventually_log_budget n m q hmR hc hC hε
      (hm.mono fun _ hj => hj.2) (hn₁.mono fun j hj => hgrowth (t j) (ht j) _ hj)
  obtain ⟨k, hk⟩ := exists_nat_gt (B / α + 1)
  let K := (2 * (k : ℝ) + 1) ^ 2 * Cp
  have htend : Tendsto (fun j => ENNReal.ofReal (K * (m j : ℝ) ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)).comp hmR
    have h' : Tendsto (fun j => K * (m j : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using h.const_mul K
    exact ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp h'
  refine tendsto_const_nhds.squeeze' htend (Eventually.of_forall fun _ => bot_le) ?_
  have hm₂ : ∀ᶠ j in atTop, 2 ≤ m j := (hmR.eventually_ge_atTop 2).mono fun _ hj => by
    exact_mod_cast hj
  filter_upwards [hm, hwidth, hlog, hm₂] with j hlen hjw hjlog hjm
  have hwm : α * w j ≤ (m j : ℝ) := (mul_le_mul_of_nonneg_left hjw hα.le).trans hlen.1
  have hjm₁ : 1 ≤ m j := by omega
  have hm₁ : (1 : ℝ) ≤ m j := by exact_mod_cast hjm₁
  have hrad : B * w j + 1 ≤ (k : ℝ) * m j := by
    have hw' := (le_div_iff₀ hα).2 (by simpa only [mul_comm] using hwm)
    calc
      B * w j + 1 ≤ B * ((m j : ℝ) / α) + m j :=
        add_le_add (mul_le_mul_of_nonneg_left hw' hB.le) hm₁
      _ = (B / α + 1) * m j := by ring
      _ ≤ (k : ℝ) * m j := mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _)
  have hbound := intStripWindow_measure_le P (a j) (m j) k (t j) (w j) B (ε * q j)
    (Cp * (m j : ℝ) ^ (-(3 : ℝ))) (hw j) hjm₁ hrad (by positivity) (fun u v hu hv => by
      refine (measure_mono ?_).trans (hpair (m j) hjm (a j) u v ?_)
      · intro ω hω
        exact (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hjlog)).trans_lt hω
      · exact intStripWindow_chord (hw j) hB hα (ht j) hwm hu hv)
  have hm₀ : (0 : ℝ) < m j := zero_lt_one.trans_le hm₁
  calc
    _ ≤ ENNReal.ofReal (((2 * (k : ℝ) + 1) * m j) ^ 2 *
        (Cp * (m j : ℝ) ^ (-(3 : ℝ)))) := hbound
    _ = ENNReal.ofReal (K * (m j : ℝ) ^ (-(1 : ℝ))) := by
      congr 1
      have hpow : (m j : ℝ) ^ (2 : ℕ) * (m j : ℝ) ^ (-(3 : ℝ)) =
          (m j : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hm₀]
        norm_num
      rw [mul_pow, mul_mul_mul_comm, hpow]

end

end FPPLattice
