/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.RegSoft.Comparison
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real

/-!
# Simultaneous strip connections into a face window

The free connection bound already tests every endpoint in the window. Only
the free-to-strip transfer needs a union bound over the individual heights.
-/

public section

open MeasureTheory CurvatureVariance Filter Set
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPLattice

theorem reg_soft_connection_errors (A H K g δ e p : ℝ)
    (hA : 0 < A) (hH : 0 < H) (_hK : 0 < K) (hg : 0 < g) (hδ : 0 < δ)
    (he : 0 < e) (hp : 0 < p) :
    ∃ N : ℕ, ∀ s r : ℕ, N ≤ r → 2 ≤ r → r ≤ s →
      A * Real.log (r : ℝ) ^ A ≤ e * (g * (s : ℝ) ^ (1 / 4 : ℝ)) ∧
      (4 * K + 2) * (r : ℝ) * (H * (r : ℝ) ^ (-(2 : ℝ))) ≤ p ∧
      (1 / 2 : ℝ) ≤ δ * (g * (s : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
  have hlog := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 4)).def
    (show 0 < e * g / A by positivity)
  have hgrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
    (eventually_ge_atTop (max 1 (1 / (δ * g ^ 2))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (hlog.and (hgrow.and
      (eventually_ge_atTop ((4 * K + 2) * H / p)))))
  refine ⟨N, fun s r hr hr₂ hrs => ?_⟩
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hsR : (r : ℝ) ≤ s := by exact_mod_cast hrs
  obtain ⟨hlog', hgrow', hdecay⟩ := hN r hr
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg r) hsR (by norm_num : (0 : ℝ) ≤ 1 / 4)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hrR) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) _)] at hlog'
  constructor
  · have hh := mul_le_mul_of_nonneg_left hlog' hA.le
    rw [← mul_assoc, mul_div_cancel₀ _ hA.ne'] at hh
    exact hh.trans (by rw [mul_assoc]; gcongr)
  constructor
  · rw [Real.rpow_neg (Nat.cast_nonneg r), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    have hrp : 0 < (r : ℝ) := zero_lt_one.trans_le hrR
    have hh := (div_le_iff₀ hp).mp hdecay
    calc
      _ = (4 * K + 2) * H / (r : ℝ) := by field_simp; norm_num
      _ ≤ p := (div_le_iff₀ hrp).mpr (by linarith only [hh])
  · let Q := (s : ℝ) ^ (1 / 4 : ℝ)
    have hQ : 1 ≤ Q := (le_max_left _ _).trans (hgrow'.trans hpow)
    have hQ' : 1 / (δ * g ^ 2) ≤ Q := (le_max_right _ _).trans (hgrow'.trans hpow)
    have h₁ := (div_le_iff₀ (show 0 < δ * g ^ 2 by positivity)).mp hQ'
    have h₂ := mul_le_mul_of_nonneg_left hQ (show 0 ≤ Q * (δ * g ^ 2) by positivity)
    change 1 / 2 ≤ δ * (g * Q) ^ 2
    nlinarith only [h₁, h₂]

theorem reg_soft_strip_window_measure_forward
    (P : Measure (Config 1))
    (μ : PtNorm 1) (t b : ℝ) {s r : ℕ} (a : ℤ) (x₀ : ℤ) (h q θ δ V E A H K p : ℝ)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 4) (hδ : 0 < δ)
    (hr : 2 ≤ r) (ht : |t| ≤ 1)
    (hrlo : δ * (s : ℝ) ≤ 2 * r) (hrhi : (r : ℝ) ≤ δ * s)
    (hrnear : δ * (s : ℝ) - r ≤ θ * δ * s)
    (hW : q ^ 2 ≤ K * s) (hK : 0 < K) (hround : (1 / 2 : ℝ) ≤ θ / 2 * δ * q ^ 2)
    (hx₀ : |regOffset t h a x₀| ≤ 1 / 2) (hA : 0 < A) (hH : 0 < H)
    (hlog : A * Real.log (r : ℝ) ^ A ≤ E * q)
    (hdecay : (4 * K + 2) * (r : ℝ) * (H * (r : ℝ) ^ (-(2 : ℝ))) ≤ p)
    (hfree : P {ω | ∃ y : Vertex 1,
      |((y.1 : ℝ) - ((vtx a x₀).1 : ℝ)) - δ * (s : ℝ)| ≤ θ * δ * s ∧
      |regTransverse t (vtx a x₀) y| ≤ θ * δ * q ^ 2 ∧
      V * q < (passageTime ω (vtx a x₀) y : ℝ) - regLinear μ t b (vtx a x₀) y}
      ≤ ENNReal.ofReal p)
    (hstrip : ∀ l i z : ℤ, |(z : ℝ) - i| ≤ (3 + 2 * K) * (r : ℝ) →
      P {ω | (passageTime ω (vtx l i) (vtx (l + r) z) : ℝ≥0∞) +
        ENNReal.ofReal (A * Real.log (r : ℝ) ^ A) <
        stripTime l (l + r) ω (vtx l i) (vtx (l + r) z)} ≤
        ENNReal.ofReal (H * (r : ℝ) ^ (-(2 : ℝ)))) :
    P {ω | ∃ z : ℤ, |regOffset t h (a + r) z| ≤ θ / 2 * δ * q ^ 2 ∧
      (V + E) * q < (regStripCost μ t b a (a + r) x₀ z ω).toReal}
      ≤ ENNReal.ofReal (p + p) := by
  let w := θ / 2 * δ * q ^ 2
  let mid := t * ((a : ℝ) + (r : ℝ)) + h
  let J := Finset.Icc ⌊mid - w⌋ ⌊mid + w⌋
  let Aerr := A * Real.log (r : ℝ) ^ A
  let B (z : ℤ) := {ω | (passageTime ω (vtx a x₀) (vtx (a + r) z) : ℝ≥0∞) +
    ENNReal.ofReal Aerr < stripTime a (a + r) ω (vtx a x₀) (vtx (a + r) z)}
  let Bad := {ω | ∃ y : Vertex 1,
      |((y.1 : ℝ) - ((vtx a x₀).1 : ℝ)) - δ * (s : ℝ)| ≤ θ * δ * s ∧
      |regTransverse t (vtx a x₀) y| ≤ θ * δ * q ^ 2 ∧
      V * q < (passageTime ω (vtx a x₀) y : ℝ) - regLinear μ t b (vtx a x₀) y}
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwR : w ≤ K * (r : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hW (show 0 ≤ θ / 2 * δ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hrlo (show 0 ≤ θ / 2 * K by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith) (show 0 ≤ K * (r : ℝ) by
      positivity)
    dsimp [w]
    linarith only [h₁, h₂, h₃, show θ / 2 * δ * (K * (s : ℝ)) = θ / 2 * K * (δ * s) by ring]
  have hJ (z : ℤ) (hz : z ∈ J) : |(z : ℝ) - mid| ≤ w + 1 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hz
    have h₁ : (⌊mid - w⌋ : ℝ) ≤ z := by exact_mod_cast hl
    have h₂ : (z : ℝ) ≤ ⌊mid + w⌋ := by exact_mod_cast hu
    exact abs_le.mpr ⟨by linarith only [h₁, Int.lt_floor_add_one (mid - w)],
      by linarith only [h₂, Int.floor_le (mid + w)]⟩
  have hcard : (J.card : ℝ) ≤ (4 * K + 2) * (r : ℝ) := by
    have h := regLow_card_floor_interval (mid - w) (2 * w) (by positivity)
    rw [show mid - w + 2 * w = mid + w by ring] at h
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    change (J.card : ℝ) ≤ _ at h
    linarith only [h, hwR, hrR, mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) r)]
  have hslope (z : ℤ) (hz : z ∈ J) : |(z : ℝ) - x₀| ≤ (3 + 2 * K) * (r : ℝ) := by
    have heq : (z : ℝ) - x₀ = ((z : ℝ) - mid) + (t * r - regOffset t h a x₀) := by
      dsimp [mid, regOffset]
      ring
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have h₃ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) r)
    rw [heq]
    refine (abs_add_le ..).trans ?_
    have h₄ := abs_sub_le (t * (r : ℝ)) 0 (regOffset t h a x₀)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] at h₄
    nlinarith only [hJ z hz, h₄, hx₀, hwR, hrR, h₃,
      mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) r)]
  have hB : P (⋃ z ∈ J, B z) ≤ ENNReal.ofReal p := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun z hz => hstrip a x₀ z (hslope z hz))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
      positivity)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hdecay)
  have hsub : {ω | ∃ z : ℤ, |regOffset t h (a + r) z| ≤ w ∧
      (V + E) * q < (regStripCost μ t b a (a + r) x₀ z ω).toReal} ⊆ Bad ∪ (⋃ z ∈ J, B z) := by
    rintro ω ⟨z, hz, hcost⟩
    by_cases hzbad : ω ∈ B z
    · have heq : regOffset t h (a + r) z = (z : ℝ) - mid := by
        dsimp [regOffset, mid]
        push_cast
        ring
      rw [heq, abs_le] at hz
      have hzJ : z ∈ J := Finset.mem_Icc.mpr
        ⟨Int.floor_le_iff.mpr (by linarith only [hz.1]), Int.le_floor.mpr (by linarith only [hz.2])⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨z, hzJ, hzbad⟩)
    · apply Or.inl
      have har : a ≤ a + (r : ℤ) := by omega
      have ha : 2 ≤ |a + (r : ℤ) - a| := by
        rw [add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast hr
      have hcap : (stripTime a (a + r) ω (vtx a x₀) (vtx (a + r) z)).toReal ≤
          (passageTime ω (vtx a x₀) (vtx (a + r) z) : ℝ) + Aerr := by
        have hle : stripTime a (a + r) ω (vtx a x₀) (vtx (a + r) z) ≤
            (passageTime ω (vtx a x₀) (vtx (a + r) z) : ℝ≥0∞) + ENNReal.ofReal Aerr :=
          le_of_not_gt hzbad
        have ht₁ := ENNReal.coe_ne_top (r := passageTime ω (vtx a x₀) (vtx (a + r) z))
        have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht₁, ENNReal.ofReal_ne_top⟩) hle
        have hnon : 0 ≤ Aerr := by
          exact mul_nonneg hA.le (Real.rpow_nonneg (Real.log_nonneg
            (by exact_mod_cast (show 1 ≤ r by omega))) _)
        rwa [ENNReal.toReal_add ht₁ ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
          ENNReal.toReal_ofReal hnon] at hh
      refine ⟨vtx (a + r) z, ?_, ?_, ?_⟩
      · change |((a + (r : ℤ) : ℤ) : ℝ) - (a : ℝ) - δ * s| ≤ _
        push_cast
        rw [add_sub_cancel_left, abs_of_nonpos (sub_nonpos.mpr hrhi)]
        linarith only [hrnear]
      · have heq : regTransverse t (vtx a x₀) (vtx (a + r) z) =
            regOffset t h (a + r) z - regOffset t h a x₀ := by
          simp only [regTransverse, regOffset, vtx]
          ring
        rw [heq]
        exact (abs_sub_le _ 0 _).trans (by
          rw [sub_zero, zero_sub, abs_neg]
          dsimp [w] at hz
          linarith only [hz, hx₀, hround])
      · rw [regStripCost_eq_coe μ t b ha, min_eq_left har, max_eq_right har, regForwardCharge,
          ite_eq_left har, EReal.toReal_coe] at hcost
        dsimp [Aerr] at hcap
        linarith only [hcost, hcap, hlog]
  have hp : 0 ≤ p := (by positivity : 0 ≤ (4 * K + 2) * (r : ℝ) *
    (H * (r : ℝ) ^ (-(2 : ℝ)))).trans hdecay
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add hp hp]
  exact add_le_add hfree hB

theorem reg_soft_strip_window_measure_neg (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b h w B : ℝ) {a a' : ℤ} (ha : a < a') (hw : 2 ≤ a' - a) (x₀ : ℤ) :
    P {ω | ∃ z : ℤ, |regOffset t (-h) (-a') z| ≤ w ∧
      B < (regStripCost μ t b (-a) (-a') (-x₀) z ω).toReal} =
    P {ω | ∃ z : ℤ, |regOffset t h a' z| ≤ w ∧
      B < (regStripCost μ t b a a' x₀ z ω).toReal} := by
  let S := {f : Vertex 1 × Vertex 1 → ℝ≥0∞ | ∃ z : ℤ, |regOffset t h a' z| ≤ w ∧
    B < (f (vtx a x₀, vtx a' z)).toReal - regLinear μ t b (vtx a x₀) (vtx a' z)}
  have hmS : MeasurableSet S := by
    rw [show S = ⋃ z : ℤ, {f : Vertex 1 × Vertex 1 → ℝ≥0∞ |
      |regOffset t h a' z| ≤ w ∧ B < (f (vtx a x₀, vtx a' z)).toReal -
        regLinear μ t b (vtx a x₀) (vtx a' z)} by
      ext f
      simp only [S, mem_ofPred_eq, mem_iUnion]]
    exact MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply _).ennreal_toReal.sub_const _))
  have hpos : 2 ≤ |a' - a| := by rwa [abs_of_nonneg (sub_nonneg.mpr ha.le)]
  have hneg : 2 ≤ |-a' - -a| := by rw [abs_of_nonpos (by omega)]; omega
  have hoff (z : ℤ) : |regOffset t (-h) (-a') (-z)| = |regOffset t h a' z| := by
    rw [show regOffset t (-h) (-a') (-z) = -regOffset t h a' z by
      simp only [regOffset, Int.cast_neg]; ring, abs_neg]
  have hlin (z : ℤ) :
      regLinear μ t b (vtx (-a') (-z)) (vtx (-a) (-x₀)) =
      regLinear μ t b (vtx a x₀) (vtx a' z) := by
    simp only [regLinear_vtx, Int.cast_neg]
    ring
  have he₁ : {ω | ∃ z : ℤ, |regOffset t (-h) (-a') z| ≤ w ∧
      B < (regStripCost μ t b (-a) (-a') (-x₀) z ω).toReal} =
      (fun ω (uv : Vertex 1 × Vertex 1) => stripTime (-a') (-a) ω (-uv.1) (-uv.2)) ⁻¹' S := by
    ext ω
    have hu (z : ℤ) :
        (regStripCost μ t b (-a) (-a') (-x₀) (-z) ω).toReal =
          (stripTime (-a') (-a) ω (-(vtx a x₀)) (-(vtx a' z))).toReal -
            regLinear μ t b (vtx a x₀) (vtx a' z) := by
      rw [regStripCost_eq_coe μ t b hneg, EReal.toReal_coe, regForwardCharge,
        min_eq_right (by omega), max_eq_left (by omega), ite_eq_right (by omega), hlin]
      rfl
    change (∃ z : ℤ, _ ∧ _) ↔ ∃ z : ℤ, _ ∧ _
    constructor
    · rintro ⟨z, hz, hc⟩
      rcases neg_surjective z with ⟨y, rfl⟩
      exact ⟨y, hoff y ▸ hz, hu y ▸ hc⟩
    · rintro ⟨z, hz, hc⟩
      exact ⟨-z, (hoff z).symm ▸ hz, (hu z).symm ▸ hc⟩
  have he₂ : {ω | ∃ z : ℤ, |regOffset t h a' z| ≤ w ∧
      B < (regStripCost μ t b a a' x₀ z ω).toReal} =
      (fun ω (uv : Vertex 1 × Vertex 1) => stripTime a a' ω uv.1 uv.2) ⁻¹' S := by
    ext ω
    change (∃ z : ℤ, _ ∧ _) ↔ ∃ z : ℤ, _ ∧ _
    simp only [regStripCost_eq_coe μ t b hpos, EReal.toReal_coe, regForwardCharge,
      min_eq_left ha.le, max_eq_right ha.le, ite_eq_left ha.le]
  rw [he₁, he₂]
  exact (identDistrib_stripTime_neg F P hP a a').measure_mem_eq hmS

end FPPLattice

end
