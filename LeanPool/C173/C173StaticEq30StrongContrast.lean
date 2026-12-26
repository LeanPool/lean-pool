/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30CenteredDonor
public import LeanPool.C173.C173StaticEq30ScalarFirstOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strong L² identification of the literal graph-normalized static
density contrast with its fourth harmonic-centered coefficient. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators Topology

namespace C173.StaticEq30

open Call38 (Site pairStiffness)

/-- The unscaled normalized fourth coefficient in the physical scalar y. -/
def nativeCenteredFourth (α κ T y : ℝ) : ℝ :=
  fourthRawContrast α κ T y - fourthContrastMean α κ T

/-- The physical centered polynomial belongs to L² under the actual
shared harmonic readout law. -/
theorem nativeCenteredFourth_memLp (α κ T : ℝ) :
    MemLp (nativeCenteredFourth α κ T) 2 (gaussianReal 0 (Real.toNNReal (16 * T/α))) := by
  let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
  let b := initialCovA α κ T
  let d := doubledEdgeWeight α κ T
  let m (y : ℝ) := y/16
  have h₂ : MemLp (fun y : ℝ ↦ y ^ 2) 2 Q := by
    have hh := (memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (16 * T/α))
      4 (by norm_num)).norm_rpow_div (q := 2) (Or.inr (by norm_num)) ENNReal.ofNat_ne_top
    have hcast : (4 : ℝ≥0∞) / 2 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
    rw [hcast, ENNReal.toReal_ofNat] at hh
    have he : (fun y : ℝ ↦ ‖id y‖^(2 : ℝ)) = fun y ↦ y ^ 2 := by
      funext y
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast, id_eq,
        Real.norm_eq_abs, sq_abs]
    rw [he] at hh
    exact hh
  have h₄ : MemLp (fun y : ℝ ↦ y ^ 4) 2 Q := by
    have hh := (memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (16 * T/α))
      8 (by norm_num)).norm_rpow_div (q := 4) (Or.inr (by norm_num)) ENNReal.ofNat_ne_top
    have hcast : (8 : ℝ≥0∞) / 4 = 2 := by
      rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
        ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
    rw [hcast, ENNReal.toReal_ofNat] at hh
    have he : (fun y : ℝ ↦ ‖id y‖^(4 : ℝ)) = fun y ↦ y ^ 4 := by
      funext y
      rw [← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_natCast, id_eq, Real.norm_eq_abs]
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
    rw [he] at hh
    exact hh
  have hm₂ : MemLp (fun y ↦ m y ^ 2) 2 Q := by
    simpa only [m, div_pow, div_eq_mul_inv, mul_pow, inv_pow, mul_comm] using h₂.const_mul
      ((16 : ℝ) ^ 2)⁻¹
  have hm₄ : MemLp (fun y ↦ m y ^ 4) 2 Q := by
    simpa only [m, div_pow, div_eq_mul_inv, mul_pow, inv_pow, mul_comm] using h₄.const_mul
      ((16 : ℝ) ^ 4)⁻¹
  change MemLp (fun y ↦ (192 * (24 : ℝ) ^ 4)/(24 * (4 * T) ^ 4) *
    (b ^ 6 * (m y) ^ 4 + 6 * b ^ 5 * d * (m y) ^ 2 + 3 * b ^ 4 * d ^ 2) - fourthContrastMean
      α κ T) 2 Q
  exact (((hm₄.const_mul (b ^ 6)).add (hm₂.const_mul (6 * b ^ 5 * d))).add
    (memLp_const (3 * b ^ 4 * d ^ 2))).const_mul _ |>.sub (memLp_const _)

private theorem norm_smul {Q : Measure ℝ} (a : ℝ) (f : ℝ → ℝ) :
    eLpNorm (a • f) 2 Q = ENNReal.ofReal |a| * eLpNorm f 2 Q := by
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]

private theorem power_five_le_coupling {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ 1) : u ^ 5 ≤ u := by
  rw [show u ^ 5 = u * u ^ 4 by ring]
  exact mul_le_of_le_one_right hu (pow_le_one₀ hu hU)

private theorem donor_spatial_near_one {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      |1-fourthSpatialDonor .rook α κ T u| ≤ u * C := by
  obtain ⟨E, _, hE⟩ := gibbsDenominator_taylor_error .rook hα hκ hT
  let M := initialActionMean .rook α κ T
  have hM : 0 ≤ M := by
    apply integral_nonneg
    intro x
    unfold Call36.staticQuartic
    positivity
  refine ⟨M + E.toReal, by positivity, ?_⟩
  intro u hu hU
  let D := gibbsDenominator .rook α κ T u
  let d := fourthSpatialDonor .rook α κ T u
  have hb := actual_gibbs_denominator_bounds .rook hα hκ hT hu
  change 1-u * M ≤ D ∧ D ≤ 1 at hb
  have h₁ : |1-D| ≤ u * M := by
    rw [abs_of_nonneg (sub_nonneg.2 hb.2)]
    linarith only [hb.1]
  have h₂ : |D-d| ≤ u * E.toReal := by
    have h := hE u hu
    change ‖D-d‖ ≤ _ at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (power_five_le_coupling hu hU) ENNReal.toReal_nonneg)
  calc
    _ = |(1-D) + (D-d)| := by congr 1; ring
    _ ≤ |1-D|+|D-d| := abs_add_le _ _
    _ ≤ u * M + u * E.toReal := add_le_add h₁ h₂
    _ = _ := by ring

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The actual graph-normalized density difference, scaled by the fourth
right-coupling power, approaches its checked centered Wick coefficient
at linear rate in L². No formal normalized coefficients or L² hypotheses
are supplied. -/
theorem native_normalized_static_contrast_l2_error {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
      let rR (y : ℝ) := (∫ x, Real.exp (-u * Call36.staticQuartic T x)
        ∂scalarKernel .rook α κ T y) / gibbsDenominator .rook α κ T u
      let rS (y : ℝ) := (∫ x, Real.exp (-u * Call36.staticQuartic T x)
        ∂scalarKernel .shrikhande α κ T y) / gibbsDenominator .shrikhande α κ T u
      let f := fun y ↦ (u ^ 4)⁻¹ * (rR y-rS y)-nativeCenteredFourth α κ T y
      MemLp f 2 Q ∧ eLpNorm f 2 Q ≤ ENNReal.ofReal (C * u) := by
  let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
  let F := nativeCenteredFourth α κ T
  let h0 := fourthContrastMean α κ T
  let L := eLpNorm F 2 Q
  have hL : L < ∞ := (nativeCenteredFourth_memLp α κ T).eLpNorm_lt_top
  have eQ_R : observedReference .rook α κ T = Q := observedReference_eq_gaussian .rook hα hκ hT
  have eQ_S : observedReference .shrikhande α κ T = Q := observedReference_eq_gaussian
    .shrikhande hα hκ hT
  obtain ⟨δR, hδR, ER, hER, hR⟩ := normalized_static_quotient_taylor_error .rook hα hκ hT
  obtain ⟨δS, hδS, ES, hES, hS⟩ := normalized_static_quotient_taylor_error .shrikhande hα hκ hT
  obtain ⟨δD, hδD, hD⟩ := static_gibbs_donor_chart .rook hα hκ hT
  obtain ⟨δJ, hδJ, hJ⟩ := native_centered_donor_quotient hα hκ hT R S hiR hiS hH
  obtain ⟨δA, CA, hδA, hCA, hA⟩ :=
    normalized_scalar_quotient_first_order .shrikhande hα hκ hT 2 (by decide)
  obtain ⟨CB, hCB, hB⟩ := donor_spatial_near_one hα hκ hT
  let δ := min δR (min δS (min δD (min δJ (min δA 1))))
  let C := ER.toReal + ES.toReal + 2 * (CB * L.toReal+|h0| * (ES.toReal + CA))
  have hδ : 0 < δ := lt_min hδR (lt_min hδS (lt_min hδD (lt_min hδJ (lt_min hδA (by norm_num)))))
  refine ⟨δ, C, hδ, by positivity, ?_⟩
  intro u hu hsmall
  have hb0 : u ≤ δR := hsmall.trans (min_le_left _ _)
  have hb1 : u ≤ min δS (min δD (min δJ (min δA 1))) := hsmall.trans (min_le_right _ _)
  have hbS := hb1.trans (min_le_left _ _)
  have hb2 := hb1.trans (min_le_right _ _)
  have hbD := hb2.trans (min_le_left _ _)
  have hb3 := hb2.trans (min_le_right _ _)
  have hbJ := hb3.trans (min_le_left _ _)
  have hb4 := hb3.trans (min_le_right _ _)
  have hbA := hb4.trans (min_le_left _ _)
  have hbU := hb4.trans (min_le_right _ _)
  let rR : ℝ → ℝ := fun y ↦ (∫ x, Real.exp (-u * Call36.staticQuartic T x)
    ∂scalarKernel .rook α κ T y) / gibbsDenominator .rook α κ T u
  let rS : ℝ → ℝ := fun y ↦ (∫ x, Real.exp (-u * Call36.staticQuartic T x)
    ∂scalarKernel .shrikhande α κ T y) / gibbsDenominator .shrikhande α κ T u
  let dR := fourthSpatialDonor .rook α κ T u
  let dS := fourthSpatialDonor .shrikhande α κ T u
  let jR := fun y ↦ fourthObservedDonor .rook α κ T u y/dR
  let jS := fun y ↦ fourthObservedDonor .shrikhande α κ T u y/dS
  let W : ℝ → ℝ := fun _ ↦ 1
  let v := (u ^ 4)⁻¹
  have hv : 0 ≤ v := by positivity
  have hR' : eLpNorm (rR-jR) 2 Q ≤ ENNReal.ofReal (u ^ 5) * ER := by
    rw [← eQ_R]
    exact (hR u hu.le hb0).2
  have hS' : eLpNorm (rS-jS) 2 Q ≤ ENNReal.ofReal (u ^ 5) * ES := by
    rw [← eQ_S]
    exact (hS u hu.le hbS).2
  have hA' : eLpNorm (rS-W) 2 Q ≤ ENNReal.ofReal (CA * u) := by
    rw [← eQ_S]
    convert (hA u hu.le hbA).2 using 1
  have hInv : 0 ≤ dR⁻¹ ∧ dR⁻¹ ≤ 2 := by
    have hd : 1/2 ≤ dR := (hD u hu.le hbD).2
    have hp : 0 < dR := (by norm_num : (0 : ℝ) < 1/2).trans_le hd
    exact ⟨inv_nonneg.2 hp.le, by
      simpa using (inv_le_inv₀ hp (by norm_num : (0 : ℝ) < 1/2)).2 hd⟩
  have hInnerS : eLpNorm (W-jS) 2 Q ≤ ENNReal.ofReal (u * (ES.toReal + CA)) := by
    have hei : W-jS = -(rS-W) + (rS-jS) := by
      funext y
      change 1-jS y = -(rS y-1) + (rS y-jS y)
      ring
    rw [hei]
    calc
      _ ≤ eLpNorm (-(rS-W)) 2 Q + eLpNorm (rS-jS) 2 Q := eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (CA * u) + ENNReal.ofReal (u ^ 5) * ES := by
        rw [eLpNorm_neg]
        exact add_le_add hA' hS'
      _ ≤ ENNReal.ofReal (CA * u) + ENNReal.ofReal u * ES :=
        add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (power_five_le_coupling
          hu.le hbU)) le_rfl)
      _ = _ := by
        rw [← ENNReal.ofReal_toReal hES.ne, ← ENNReal.ofReal_mul hu.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1
        ring
  have hcenter : eLpNorm (dR⁻¹ • ((1-dR) • F + h0 • (W-jS))) 2 Q ≤
      ENNReal.ofReal (u * (2 * (CB * L.toReal+|h0| * (ES.toReal + CA)))) := by
    rw [norm_smul, abs_of_nonneg hInv.1]
    calc
      _ ≤ ENNReal.ofReal 2 *
          (eLpNorm ((1-dR) • F) 2 Q + eLpNorm (h0 • (W-jS)) 2 Q) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hInv.2) (eLpNorm_add_le (by norm_num))
      _ ≤ ENNReal.ofReal 2 *
          (ENNReal.ofReal (u * CB) * L + ENNReal.ofReal |h0| * ENNReal.ofReal (u *
            (ES.toReal + CA))) := by
        rw [norm_smul, norm_smul]
        exact mul_le_mul' le_rfl (add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (hB u hu.le hbU)) le_rfl)
          (mul_le_mul' le_rfl hInnerS))
      _ = _ := by
        rw [← ENNReal.ofReal_toReal hL.ne, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (abs_nonneg h0), ← ENNReal.ofReal_add (by positivity) (by
            positivity),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1
        ring
  have hv_mul : v * u ^ 5 = u := by
    unfold v
    field_simp [hu.ne']
  have hscaled : eLpNorm (v • ((rR-jR)-(rS-jS))) 2 Q ≤
      ENNReal.ofReal (u * (ER.toReal + ES.toReal)) := by
    rw [norm_smul, abs_of_nonneg hv]
    calc
      _ ≤ ENNReal.ofReal v *
          (ENNReal.ofReal (u ^ 5) * ER + ENNReal.ofReal (u ^ 5) * ES) :=
        mul_le_mul' le_rfl ((eLpNorm_sub_le (by norm_num)).trans (add_le_add hR' hS'))
      _ = _ := by
        rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hv, hv_mul,
          ← ENNReal.ofReal_toReal hER.ne, ← ENNReal.ofReal_toReal hES.ne,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ←
            ENNReal.ofReal_mul hu.le]
        simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have identity : (fun y ↦ v * (rR y-rS y)-F y) =ᵐ[Q]
      v • ((rR-jR)-(rS-jS)) + dR⁻¹ • ((1-dR) • F + h0 • (W-jS)) := by
    filter_upwards [hJ u hu.le hbJ] with y hy
    change jR y-jS y-u ^ 4 * F y = (u ^ 4/dR) * ((1-dR) * F y + (1-jS y) * h0) at hy
    change v * (rR y-rS y)-F y = v * ((rR y-jR y)-(rS y-jS y))+
      dR⁻¹ * ((1-dR) * F y + h0 * (1-jS y))
    have he := congrArg (fun x : ℝ ↦ v * x) hy
    change v * (jR y-jS y-u ^ 4 * F y) = v * ((u ^ 4/dR) * ((1-dR) * F y + (1-jS y) * h0)) at he
    have hv₁ : v * u ^ 4 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hu.ne')
    rw [show v * (jR y-jS y-u ^ 4 * F y) = v * (jR y-jS y)-(v * u ^ 4) * F y by ring,
      show v * ((u ^ 4/dR) * ((1-dR) * F y + (1-jS y) * h0)) =
        (v * u ^ 4) * (dR⁻¹ * ((1-dR) * F y + (1-jS y) * h0)) by rw [div_eq_mul_inv]; ring,
      hv₁] at he
    nlinarith only [he]
  have herr : eLpNorm (fun y ↦ v * (rR y-rS y)-F y) 2 Q ≤ ENNReal.ofReal (C * u) := by
    rw [eLpNorm_congr_ae identity]
    calc
      _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans (add_le_add hscaled hcenter)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold C
        ring
  have hErr : MemLp (fun y ↦ v * (rR y-rS y)-F y) 2 Q := by
    rw [memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)]
    exact herr.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hErr, herr⟩

end C173.StaticEq30
