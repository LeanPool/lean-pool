/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Lattice.PowRate.Events
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Contact.Iter.Imp
import LeanPool.FPPFluctuations.Curvature.Contact.Rate.Basic
import LeanPool.FPPFluctuations.Curvature.Contact.Tilt.Heavy
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.CorSavings.Rounding
import LeanPool.FPPFluctuations.Lattice.CorSavings.Secants
import LeanPool.FPPFluctuations.Lattice.CorSavings.Thinning
import LeanPool.FPPFluctuations.Lattice.PowRate.Budget
import LeanPool.FPPFluctuations.Lattice.PowRate.ChangeMeasure
import LeanPool.FPPFluctuations.Lattice.PowRate.Family
import LeanPool.FPPFluctuations.Lattice.PowRate.Repeat
import LeanPool.FPPFluctuations.Lattice.PowTube
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Improved rate and contact bounds for useful laws

The proof of pl:1780–1795 uses a heavy geodesic with local shape tests,
a deterministic thin cover, and a thinning estimate for the lower-deviation rate.
The shape and secant estimates adapt the proofs in `Lattice/PowRate`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem allC_local_threshold (A B : ℝ) (_hA : 0 < A) (_hB : 0 < B) :
    ∀ᶠ s : ℝ in atTop, 2 ≤ s ∧
      B * (2 * Real.sqrt s) * Real.log (6 * s) +
        A * (2 * s ^ (5 / 8 : ℝ) + s ^ (1 / 4 : ℝ)) ≤ s ^ (3 / 4 : ℝ) := by
  have h₁ := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h₂ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have h₃ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)
  have h₄ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have ht := (((h₁.const_mul (2 * B)).add (h₂.const_mul (2 * B * Real.log 6))).add
    (h₃.const_mul (2 * A))).add (h₄.const_mul A)
  simp only [mul_zero, add_zero] at ht
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hlim
  have hs₀ : 0 < s := by linarith
  refine ⟨hs, ?_⟩
  rw [← one_mul (s ^ (3 / 4 : ℝ)), ← div_le_iff₀ (Real.rpow_pos_of_pos hs₀ _)]
  have he (a : ℝ) : s ^ a / s ^ (3 / 4 : ℝ) = s ^ (a - 3 / 4) :=
    (Real.rpow_sub hs₀ a (3 / 4)).symm
  rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hs₀.ne', Real.sqrt_eq_rpow]
  have hh : (B * (2 * s ^ (1 / 2 : ℝ)) * (Real.log 6 + Real.log s) +
      A * (2 * s ^ (5 / 8 : ℝ) + s ^ (1 / 4 : ℝ))) / s ^ (3 / 4 : ℝ) =
      2 * B * (Real.log s / s ^ (1 / 4 : ℝ)) +
        2 * B * Real.log 6 * s ^ (-(1 / 4) : ℝ) +
        2 * A * s ^ (-(1 / 8) : ℝ) + A * s ^ (-(1 / 2) : ℝ) := by
    simp only [mul_add, add_div]
    rw [show B * (2 * s ^ (1 / 2 : ℝ)) * Real.log 6 =
          (2 * B * Real.log 6) * s ^ (1 / 2 : ℝ) by ring,
      show B * (2 * s ^ (1 / 2 : ℝ)) * Real.log s =
          (2 * B * Real.log s) * s ^ (1 / 2 : ℝ) by ring,
      show A * (2 * s ^ (5 / 8 : ℝ)) = (2 * A) * s ^ (5 / 8 : ℝ) by ring]
    simp only [mul_div_assoc, he]
    norm_num
    simp only [div_eq_mul_inv, ← Real.rpow_neg hs₀.le]
    ring
  simpa only [hh, one_mul] using hlim.le

private theorem allC_shape_bad_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ᶠ s : ℝ in atTop, ∀ S : Finset (Vertex 1),
      P {ω | ¬powRateShape μ S s ω} ≤
        ENNReal.ofReal ((S.card : ℝ) ^ 2 * Real.exp (-(s ^ (1 / 4 : ℝ)))) := by
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨B, hB, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  filter_upwards [allC_local_threshold A B hA hB] with s hs S
  let Bad (x y : Vertex 1) :=
    {ω : Config 1 | ‖point y - point x‖ ≤ 4 * s ∧ s ^ (3 / 4 : ℝ) <
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)|}
  have hs₀ : 0 < s := by linarith only [hs.1]
  have hs₁ : 1 ≤ s := by linarith only [hs.1]
  have hpair (x y : Vertex 1) : P (Bad x y) ≤ ENNReal.ofReal (Real.exp (-(s ^ (1 / 4 : ℝ)))) := by
    by_cases hxy : x = y
    · subst y
      have hbad : Bad x x = ∅ := by
        ext ω
        simp only [Bad, mem_ofPred_eq, sub_self, map_zero, passageTime_self,
          NNReal.coe_zero, abs_zero, mem_empty_iff_false]
        exact iff_false_intro fun h => (not_lt_of_ge (Real.rpow_nonneg hs₀.le _)) h.2
      simp [hbad]
    let d := ‖point y - point x‖
    let V := s ^ (1 / 4 : ℝ)
    have hV : 1 ≤ V := Real.one_le_rpow hs₁ (by norm_num)
    have hcon := hconc P hP x y hxy V hV
    obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ x y hxy
    refine (measure_mono ?_).trans hcon
    intro ω hω
    change d ≤ 4 * s ∧ _ at hω
    change A * (Real.sqrt (d * V) + V) < _
    have h4 : Real.sqrt (4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num)
    have hsqrt : Real.sqrt d ≤ 2 * Real.sqrt s := by
      refine (Real.sqrt_le_sqrt hω.1).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    have hsqrt' : Real.sqrt (d * V) ≤ 2 * s ^ (5 / 8 : ℝ) := by
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hω.1 (by positivity))).trans_eq ?_
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [h4, Real.sqrt_eq_rpow, show s * V = s ^ (5 / 4 : ℝ) by
        dsimp only [V]; nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs₀]; norm_num,
        ← Real.rpow_mul hs₀.le]
      norm_num
    have hlog : Real.log (2 + d) ≤ Real.log (6 * s) :=
      Real.log_le_log (by dsimp [d]; positivity) (by linarith only [hω.1, hs₁])
    have hmean' : |(∫ ξ, (passageTime ξ x y : ℝ) ∂P) - μ.val (point y - point x)| ≤
        B * (2 * Real.sqrt s) * Real.log (6 * s) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hB.le) hlog
        (Real.log_nonneg (by dsimp [d]; linarith only [norm_nonneg (point y - point x)] : 1 ≤
          2 + d)) (by positivity)
      linarith only [hh, hhi]
    have htri := abs_sub_le (passageTime ω x y : ℝ)
      (∫ ξ, (passageTime ξ x y : ℝ) ∂P) (μ.val (point y - point x))
    have ht := mul_le_mul_of_nonneg_left (add_le_add_right hsqrt' V) hA.le
    exact lt_of_not_ge (fun hh => (not_lt_of_ge (by
      linarith only [htri, hmean', ht, hs.2, hh] : _ ≤ s ^ (3 / 4 : ℝ))) hω.2)
  have hsub : {ω | ¬powRateShape μ S s ω} ⊆ ⋃ xy ∈ S ×ˢ S, Bad xy.1 xy.2 := by
    intro ω hω
    change ¬powRateShape μ S s ω at hω
    simp only [powRateShape, not_forall, not_le, exists_prop] at hω
    obtain ⟨x, hx, y, hy, hxy, herr⟩ := hω
    exact mem_iUnion₂.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy, herr⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _xy ∈ S ×ˢ S, ENNReal.ofReal (Real.exp (-(s ^ (1 / 4 : ℝ)))) :=
      Finset.sum_le_sum fun xy _ => hpair xy.1 xy.2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        positivity)]
      simp [Finset.card_product, pow_two]

private theorem allC_box_shape_eventual (C : ℝ) (hC : 0 < C) :
    ∀ᶠ s : ℝ in atTop,
      ((stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊).card : ℝ) ^ 2 *
        Real.exp (-(s ^ (1 / 4 : ℝ))) ≤ 1 / 4 := by
  let D := (2 * C + 3) ^ (4 : ℕ)
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 80 1 zero_lt_one).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))).const_mul D
  simp only [Function.comp_apply, neg_mul, one_mul, mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with s hs hlim
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hcard : ((stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊).card : ℝ) ≤
      (2 * (⌈C * s ^ (5 : ℕ)⌉₊ : ℕ) + 1 : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast stripCompare_card_box_le 0 ⌈C * s ^ (5 : ℕ)⌉₊
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ C * s ^ (5 : ℕ) by positivity)).le
  have hpow : 1 ≤ s ^ (5 : ℕ) := one_le_pow₀ hs
  have hside : 2 * (⌈C * s ^ (5 : ℕ)⌉₊ : ℕ) + 1 ≤ (2 * C + 3) * s ^ (5 : ℕ) := by
    linarith only [hceil, hpow, show (2 * C + 3) * s ^ (5 : ℕ) =
      2 * (C * s ^ (5 : ℕ)) + 3 * s ^ (5 : ℕ) by ring]
  have he : (s ^ (1 / 4 : ℝ)) ^ (80 : ℝ) = s ^ (20 : ℕ) := by
    rw [← Real.rpow_mul hs₀, ← Real.rpow_natCast]
    norm_num
  have hcard' : ((stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊).card : ℝ) ^ 2 ≤ D * s ^ (20 : ℕ) := by
    refine (pow_le_pow_left₀ (by positivity) (hcard.trans
      (pow_le_pow_left₀ (by positivity) hside 2)) 2).trans_eq ?_
    dsimp only [D]
    ring
  exact (mul_le_mul_of_nonneg_right hcard' (Real.exp_nonneg _)).trans (by
    rw [he] at hlim
    simpa only [mul_assoc] using hlim.le)

/-- The initial event of the landed `powRate_exists_initial_event`
(`Lattice/PowRate/Events.lean:239`)
under (U), at integer `s` and probability `1/4`: CA-TILT's heavy near-geodesic (probability `≥ 1/2`
at `n = s⁵`) intersected with the shape event (failure `≤ 1/4`). -/
theorem powRate_initial_event_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (v : ℝ≥0) (θ C : ℝ), minWeight F < v ∧ 0 < θ ∧ 0 < C ∧
      ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s → ∀ w : Vertex 1,
        (s : ℝ) ^ (5 : ℕ) / 4 ≤ ‖point w‖ → ‖point w‖ ≤ 4 * (s : ℝ) ^ (5 : ℕ) →
        (4 : ℝ≥0∞)⁻¹ ≤
          P (powRateGeodesics μ (stripCompareBox 0 ⌈C * (s : ℝ) ^ (5 : ℕ)⌉₊) s w v
            (C * (s : ℝ) ^ (5 : ℕ)) (θ * (s : ℝ) ^ (5 : ℕ))
            (μ.val (point w) + ((s : ℝ) ^ (5 : ℕ)) ^ (3 / 5 : ℝ))) := by
  obtain ⟨v, hv, _, C, θ, hC, hθ, N₀, hheavy⟩ := exists_heavy_geodesic_of_useful F hU
  have hpow : Tendsto (fun s : ℕ => s ^ (5 : ℕ)) atTop atTop :=
    tendsto_pow_atTop (by decide)
  have hshapeNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((allC_shape_bad_le F hU.assumptionW P hP μ hμ).and (allC_box_shape_eventual C hC))
  have he := (hpow.eventually_ge_atTop N₀).and hshapeNat
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp he
  refine ⟨v, θ, C, hv, hθ, hC, s₁, ?_⟩
  intro s hs w hw₁ hw₂
  obtain ⟨hn, hshape, hbox⟩ := hs₁ s hs
  have hpaths := hheavy P hP μ hμ (s ^ 5) hn w
  simp only [Nat.cast_pow] at hpaths
  let S := stripCompareBox 0 ⌈C * (s : ℝ) ^ (5 : ℕ)⌉₊
  let N := (s : ℝ) ^ (5 : ℕ)
  let τ := μ.val (point w) + N ^ (3 / 5 : ℝ)
  let G := powRateGeodesics μ S s w v (C * N) (θ * N) τ
  let D := {ω | ¬powRateShape μ S s ω}
  have hquarter : ENNReal.ofReal ((4 : ℝ)⁻¹) = (4 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hD : P D ≤ (4 : ℝ≥0∞)⁻¹ := by
    rw [← hquarter, ← one_div]
    exact (hshape S).trans (ENNReal.ofReal_le_ofReal hbox)
  have hle : (2 : ℝ≥0∞)⁻¹ ≤ P G + (4 : ℝ≥0∞)⁻¹ := by
    refine (hpaths hw₁ hw₂).trans ((measure_mono ?_).trans
      ((measure_union_le G D).trans (add_le_add_right hD _)))
    intro ω hω
    by_cases h : powRateShape μ S s ω
    · exact Or.inl ⟨h, hω⟩
    · exact Or.inr h
  change (4 : ℝ≥0∞)⁻¹ ≤ P G
  apply ENNReal.le_of_add_le_add_right (by simp : (4 : ℝ≥0∞)⁻¹ ≠ ⊤)
  have hsum : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← hquarter, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (4 : ℝ)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact hsum.trans_le hle

private theorem allC_find_cover {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (family : Finset ι) (E : ι → Set Ω)
    {B : ℝ} (hcard : (family.card : ℝ) ≤ Real.exp B)
    (hmass : (4 : ℝ≥0∞)⁻¹ ≤ P (⋃ A ∈ family, E A)) :
    ∃ A ∈ family, ENNReal.ofReal (Real.exp (-(B + Real.log 4))) ≤ P (E A) := by
  classical
  have hnonempty : family.Nonempty := by
    by_contra! h
    simp [h] at hmass
  have hquarter : (1 / 4 : ℝ) ≤ P.real (⋃ A ∈ family, E A) := by
    have hh := ENNReal.toReal_mono (measure_ne_top P _) hmass
    norm_num [measureReal_def] at hh ⊢
    exact hh
  by_contra! h
  have hlt : ∑ A ∈ family, P.real (E A) <
      ∑ _A ∈ family, Real.exp (-(B + Real.log 4)) := by
    apply Finset.sum_lt_sum_of_nonempty hnonempty
    intro A hA
    simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr (h A hA)
  have he : Real.exp B * Real.exp (-(B + Real.log 4)) = 1 / 4 := by
    rw [← Real.exp_add, show B + -(B + Real.log 4) = -Real.log 4 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hsum : ∑ _A ∈ family, Real.exp (-(B + Real.log 4)) ≤ 1 / 4 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← he]
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
  exact (not_lt_of_ge (hquarter.trans (measureReal_biUnion_finset_le family E)))
    (hlt.trans_le hsum)

private theorem allC_secants
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hdir : ∀ γ K : ℝ, 0 < γ → 0 < K →
      ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
        μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K)) :
    ∀ K : ℝ, 0 < K → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      ∀ k : ℤ, |k| ≤ 1 → ∀ v : {z : Vertex 1 // z ≠ 0},
      ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 1 / (s : ℝ) →
        let u := corRate P μ k v r
        let w := corRate P μ k v t
        0 ≤ u ∧ u ≤ w ∧ w < ⊤ ∧ w ≤ u + (((Real.log s) ^ (-K) * (t - r) : ℝ) : EReal) := by
  obtain ⟨aMax, _, haMax, _, hproperties⟩ := corRate_properties_of_useful F hU P hP μ hμ
  obtain ⟨v, θ, C₀, hv, hθ, hC₀, sPaths, hpaths⟩ :=
    powRate_initial_event_of_useful F hU P hP μ hμ
  obtain ⟨L, _, hround⟩ := corSavings_exists_rounded_block F hU.exp_moment P hP μ hμ
  let u := (minWeight F + v) / 2
  have hv' : (minWeight F : ℝ) < (v : ℝ) := NNReal.coe_lt_coe.mpr hv
  have hu₁ : minWeight F < u := by
    apply NNReal.coe_lt_coe.mp
    change (minWeight F : ℝ) < ((minWeight F : ℝ) + v) / 2
    linarith
  have hu₂ : u < v := by
    apply NNReal.coe_lt_coe.mp
    change ((minWeight F : ℝ) + v) / 2 < (v : ℝ)
    linarith
  let p := F.real (Iic u)
  have hp : 0 < p := reg_measure_Iic_pos_of_minWeight_lt F hu₁
  let κ := ((v : ℝ) - u) * θ * p / 4
  have hκ : 0 < κ := by
    have := sub_pos.mpr (NNReal.coe_lt_coe.mpr hu₂)
    dsimp [κ]
    positivity
  intro K hK
  let J := K + 5
  let M := 2 * J + 3
  have hJ : K + 4 ≤ J := by dsimp [J]; linarith
  have hM : 2 * J + 2 ≤ M := by dsimp [M]; linarith
  have hM₀ : 0 < M := by dsimp [M, J]; linarith
  obtain ⟨sTube, hsTube, htube⟩ :=
    pow_walk_straight_in_tube_of_log_direction μ hC1 hdir M hM₀
  obtain ⟨D, hD, sCover, _, hcover⟩ := powRate_exists_cover_family μ hC₀ hM₀
  let C := D + 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hbudget := powRate_eventual_budget (N := 0) (L := L) hK hJ hM hθ hp hκ haMax hC
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hbudget.and (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨sEvents, hsEvents⟩ := eventually_atTop.mp he
  let s₀ := max (max sTube sCover) (max sPaths sEvents)
  refine ⟨s₀, hsTube.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro s hs k hk z r t hr hrt ht
  have hsTube' : sTube ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hsCover' : sCover ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have hsPaths' : sPaths ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsEvents' : sEvents ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  obtain ⟨⟨hs₂, hn8, _, hα, hα₁, htrial, herr, hcost, ha, hwindow, hprice⟩, hlog⟩ :=
    hsEvents s hsEvents'
  let n : ℕ+ := ⟨s ^ 5, pow_pos (by exact_mod_cast (show (0 : ℝ) < s by linarith)) _⟩
  let N := (s : ℝ) ^ (5 : ℕ)
  have hn : (n.val : ℝ) = N := by exact Nat.cast_pow s 5
  have hs₀ : 0 < (s : ℝ) := by linarith
  have hN : 0 < N := by dsimp [N]; positivity
  have hn8' : 8 ≤ n.val := by exact_mod_cast hn8.trans_eq hn.symm
  obtain ⟨w, hw₁, hw₂, hwcost, hwclose⟩ := hround k hk z n hn8'
  rw [hn] at hw₁ hw₂
  let τ := μ.val (point w) + N ^ (3 / 5 : ℝ)
  let G := powRateGeodesics μ (stripCompareBox 0 ⌈C₀ * N⌉₊) s w v (C₀ * N) (θ * N) τ
  let E (A : Finset (Edge 1)) := corSavingsPaths w v (C₀ * N) (θ * N) τ (↑A)
  obtain ⟨family, hcount, hsize, hfamily⟩ :=
    hcover s hsCover'
  have hsub : G ⊆ ⋃ A ∈ family, E A := by
    rintro ω ⟨hshape, γ, hpath, hgeo, hlen, hheavy, hcost⟩
    obtain ⟨A, hA, hin⟩ := hfamily ω (htube s hsTube' ω)
      hshape w γ hgeo hlen
    exact mem_iUnion₂.mpr ⟨A, hA, γ, hpath, hlen, hheavy, hcost, hin⟩
  obtain ⟨A, hA, hmass⟩ := allC_find_cover P family E hcount
    ((hpaths s hsPaths' w hw₁ hw₂).trans (measure_mono hsub))
  let B := C * (N / s) * Real.log s
  have hmass' : ENNReal.ofReal (Real.exp (-B)) ≤ P (E A) := by
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))).trans hmass
    have hscale : N / (s : ℝ) = (s : ℝ) ^ (4 : ℕ) := by dsimp [N]; field_simp
    have hl₄ : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hh : 1 ≤ N / s * Real.log s := by
      rw [hscale]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hlog
    dsimp only [B, C]
    rw [add_mul, add_mul, mul_assoc]
    linarith only [hh, hl₄]
  let αr := Real.log s ^ J / (s : ℝ)
  let α : Icc (0 : ℝ≥0) 1 := ⟨⟨αr, hα.le⟩, ⟨bot_le, by exact_mod_cast hα₁⟩⟩
  let H := κ * αr * N
  have hsave : 2 * H ≤ ((v : ℝ) - u) * (θ * N * ((α.val : ℝ) * p) / 2) := by
    apply le_of_eq
    change 2 * (κ * αr * N) = ((v : ℝ) - u) * (θ * N * (αr * p) / 2)
    dsimp only [κ]
    ring
  have hthin := corSavings_thin_given_cover F P hP A α w v u hu₂.le
    (length := C₀ * N) (cost := τ) (H := 2 * H) (by exact mul_pos hα hp) htrial hsave
  have hprob : ENNReal.ofReal (Real.exp (-(B + Real.log 2))) ≤
      corThinLaw F A α (corFreeEvent 0 w (τ - 2 * H)) := by
    have hhalf : ENNReal.ofReal (Real.exp (-Real.log 2)) = (2 : ℝ≥0∞)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_inv_of_pos]
      · norm_num
      · norm_num
    rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), hhalf]
    exact (mul_le_mul' hmass' le_rfl).trans hthin
  let B' := 2 * (B + Real.log 2) + (A.card : ℝ) * αr ^ 2
  have hbase := powRate_undo_min_thinning F P hP A α _ (corFreeEvent_measurable 0 w _) hprob
  have hblock : ENNReal.ofReal (Real.exp (-B')) ≤ P (corFreeEvent 0 w (μ.val (point w) - H)) :=
    hbase.trans (measure_mono (corFreeEvent_mono _ _ (by dsimp only [τ]; linarith only [herr])))
  have hbudget' : μ.val (point w) + L + H / 2 ≤
      (n.val : ℝ) / (corRadius k z.val : ℝ) * μ.val (point z.val) + H := by
    linarith only [hwcost, hcost]
  have ha' : H / (2 * (n.val : ℝ)) < aMax := by rwa [hn]
  have hlim := ((hproperties k hk z).1 _ ha').2.2
  have hrate := powRate_limit_of_block hP μ k z n w hbudget' hblock hwclose hlim
  rw [hn] at hrate
  have hfin : ∀ b < aMax, corRate P μ k z b < ⊤ := fun _ hb => ((hproperties k hk z).1 _ hb).2.1
  have hsize' : (A.card : ℝ) ≤ C * N * (s : ℝ) / Real.log s ^ M := by
    rw [mul_div_assoc]
    exact (hsize A hA).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hN.le) (by positivity))
  have hprice' : (B' + Real.log 2) / N ≤ Real.log s ^ (-K) * (H / (2 * N) / 2) := by
    have hh := mul_le_mul_of_nonneg_right hsize' (sq_nonneg αr)
    refine le_trans (div_le_div_of_nonneg_right ?_ hN.le) hprice
    exact add_le_add (add_le_add le_rfl hh) le_rfl
  have hrate' : corRate P μ k z (H / (2 * N)) ≤
      ((Real.log s ^ (-K) * (H / (2 * N) / 2) : ℝ) : EReal) :=
    hrate.trans (EReal.coe_le_coe_iff.mpr hprice')
  exact corSavings_secants_of_endpoint P μ k z hfin (hproperties k hk z).2.2.1
    ha (Real.rpow_nonneg (by linarith) _) hr hrt (ht.trans hwindow) hrate'

/-- `f:allC`, first assertion: `R_K` for every `K` (pl:1780–1795). -/
theorem rateFlat_of_useful_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
        P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_direction_le_log_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ γ K : ℝ, 0 < γ → 0 < K →
          ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
            μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 0 < K) :
    RateFlat P μ K := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
        (by norm_num) (by norm_num)).2.1
  obtain ⟨s₀, _, hsecants⟩ :=
    allC_secants F hU P hP μ hμ hC1 (h_direction_le_log_of_useful F hU P hP μ hμ) K hK
  exact ⟨s₀, fun s hs k hk z x y hx hxy hy => (hsecants s hs k hk z x y hx hxy hy).2.2⟩

/-- `f:allC`, second assertion: `cts_a` for every `a > 0` (pl:1780–1782, pl:1795). -/
theorem contactBound_of_useful_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
        P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_direction_le_log_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ γ K : ℝ, 0 < γ → 0 < K →
          ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
            μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (a : ℝ) (ha : 0 < a) :
    ContactBound P μ a := by
  exact contactBound_of_rateFlat F hU P hP μ hμ (a + 1) a ha (by linarith)
    (rateFlat_of_useful_of_inputs h_secondDiff_le_rpow_and_isC1HolderOnCircle
      h_direction_le_log_of_useful F hU P hP μ hμ (a + 1) (by linarith))

end FPPCurvature
