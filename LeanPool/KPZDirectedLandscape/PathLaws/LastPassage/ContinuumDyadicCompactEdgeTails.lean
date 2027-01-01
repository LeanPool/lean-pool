/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicSkewIncrementTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetSpatialIncrements

/-! # Continuum dyadic compact edge tails -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs

/-- Lean derives the normalized shear estimate used in DOV `P:mod-land`:
the cubic cutoff bounds the shear displacement by the two-thirds power of
the time distance. -/
theorem shear_cutoff (q r τ : ℝ) (hq : 0 ≤ q) (hr : 0 < r)
    (hqr : q * r ≤ 1) (hτ : 0 ≤ τ) (hcut : τ ≤ r ^ 3) :
    q * τ ≤ τ ^ ((2 : ℝ) / 3) := by
  let u := τ ^ ((1 : ℝ) / 3)
  have hu : 0 ≤ u := Real.rpow_nonneg hτ _
  have hu3 : u ^ 3 = τ := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hτ]
    norm_num
  have hu2 : u ^ 2 = τ ^ ((2 : ℝ) / 3) := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hτ]
    congr 1
    norm_num
  have hur : u ≤ r := (pow_le_pow_iff_left₀ hu hr.le (by norm_num : (3 : ℕ) ≠ 0)).mp (hu3 ▸ hcut)
  have hqu : q * u ≤ 1 := (mul_le_mul_of_nonneg_left hur hq).trans hqr
  calc
    q * τ = (q * u) * u ^ 2 := by rw [← hu3]; ring
    _ ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right hqu (sq_nonneg u)
    _ = τ ^ ((2 : ℝ) / 3) := by rw [one_mul, hu2]

/-- Lean derives this duration-chart arithmetic identity for the time-coordinate
step of DOV `P:mod-land`: changing only the start time makes the maximum
endpoint time difference equal to that change. -/
theorem duration_chart_time_edge (t d t' d' : ℝ) (hD : d = d') :
    max |t - t'| |(t + d) - (t' + d')| = |t - t'| := by
  subst d'
  have h : (t + d) - (t' + d) = t - t' := by ring
  rw [h, max_self]

/-- Lean derives this duration-chart arithmetic identity for the duration-coordinate
step of DOV `P:mod-land`: changing only the duration makes the maximum
endpoint time difference equal to that change. -/
theorem duration_chart_duration_edge (t d t' d' : ℝ) (hT : t = t') :
    max |t - t'| |(t + d) - (t' + d')| = |d - d'| := by
  subst t'
  have h : (t + d) - (t + d') = d - d' := by ring
  rw [sub_self, abs_zero, h, max_eq_right (abs_nonneg _)]

/-- DOV `P:mod-land`: `dyadic_airySheet_spatial_increment_tail` and
`dyadicLandscape_skew_increment_tail` give the two compact edge bounds. -/
theorem dyadic_compact_coordinate_tails
    (L : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw L σ) (hc : IsDyadicSheetCompositionLaw σ)
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hterm : ∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (hGaussian : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (t s m : ℝ), 0 < s → 0 < m →
      L.toMeasure.real {F | m * Real.sqrt s <
        |(F 0 t + t^2) - (F 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a*m^2))
    (hunit : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
      σ.toMeasure.real {q | m < |q (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (hexcess : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        let ν := (σ.toMeasure.map (continuumLandscapeScaleSheet a ha)).prod
          (σ.toMeasure.map (continuumLandscapeScaleSheet b hb))
        (∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain) ∧
        ∀ m : ℝ, 0 < m →
          ν.real {q | m * min (a ^ ((1 : ℝ) / 3)) (b ^ ((1 : ℝ) / 3)) <
            airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
            c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      (∀ (I : DyadicInterval) (x y x' y' m : ℝ), 0 < m →
        P.toMeasure.real {f | m * Real.sqrt (max |x-x'| |y-y'|) <
          |dyadicStationary f I (x,y) - dyadicStationary f I (x',y')|} ≤
            C * Real.exp (-D * m^2)) ∧
      (∀ (I J : DyadicInterval) (x y b ε m : ℝ), 2 ≤ b → 0 < ε → 0 < m →
        |x| ≤ b → |y| ≤ b →
        ε ≤ I.val.2.val - I.val.1.val → ε ≤ J.val.2.val - J.val.1.val →
        let τ := max |I.val.1.val-J.val.1.val| |I.val.2.val-J.val.2.val|
        τ ≤ (ε/(2*b))^3 →
        P.toMeasure.real {f | m * τ^((1:ℝ)/3) <
          |dyadicStationary f I (x,y)-dyadicStationary f J (x,y)|} ≤
              C * Real.exp (-D * m^((3:ℝ)/2))) := by
  obtain ⟨Cs, Ds, hCs, hDs, hspatial⟩ :=
    dyadic_airySheet_spatial_increment_tail L σ hσ hreflect hGaussian P hP
  obtain ⟨Ct, Dt, hCt, hDt, hskew⟩ :=
    dyadicLandscape_skew_increment_tail L σ hσ hc hdiag hterm hreflect
      hGaussian hunit hexcess P hP
  -- Choose constants uniformly, including the probability-one bound for small m.
  let D := min Ds (Dt / 9)
  let C := max (max Cs (2 * Ct)) (Real.exp D)
  have hC : 0 < C := hCs.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hD : 0 < D := lt_min hDs (by positivity)
  have hDle : D ≤ Ds := min_le_left _ _
  refine ⟨C, D, hC, hD, ?_, ?_⟩
  · intro I x y x' y' m hm
    -- The stationary centering is exactly the centering in the spatial tail.
    have hs := hspatial I x y x' y' m hm
    have hcoef : Cs * Real.exp (-Ds * m^2) ≤ C * Real.exp (-D * m^2) := by
      exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hDle) (sq_nonneg m)))
        (Real.exp_pos _).le hC.le
    simpa [dyadicStationary, add_apply, ContinuousMap.coe_mk] using hs.trans hcoef
  · intro I J x y b ε m hb hε hm hx hy hI hJ τ hcut
    by_cases hτ : τ = 0
    · -- At zero time distance, both slab endpoints agree and the event is empty.
      have hstart : I.val.1.val = J.val.1.val := by
        apply sub_eq_zero.mp
        apply abs_eq_zero.mp
        exact le_antisymm ((le_max_left _ _).trans_eq hτ) (abs_nonneg _)
      have hend : I.val.2.val = J.val.2.val := by
        apply sub_eq_zero.mp
        apply abs_eq_zero.mp
        exact le_antisymm ((le_max_right _ _).trans_eq hτ) (abs_nonneg _)
      have hIJ : I = J := by
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext <;> assumption
      subst J
      simp only [hτ, Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0), mul_zero,
        sub_self, abs_zero, lt_self_iff_false, Set.ofPred_false, measureReal_empty]
      exact mul_nonneg hC.le (Real.exp_pos _).le
    · -- For small m, absorb the probability bound one into the prefactor.
      by_cases hsmall : m ≤ 1
      · have hp : m ^ ((3:ℝ)/2) ≤ 1 := Real.rpow_le_one hm.le hsmall (by norm_num)
        have he : 1 ≤ C * Real.exp (-D * m ^ ((3:ℝ)/2)) := by
          calc
            1 = Real.exp D * Real.exp (-D) := by rw [← Real.exp_add]; simp
            _ ≤ C * Real.exp (-D * m ^ ((3:ℝ)/2)) := by
              apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
                (Real.exp_pos _).le hC.le
              nlinarith
        exact measureReal_le_one.trans he
      · have hmone : 1 ≤ m := le_of_not_ge hsmall
        have hτpos : 0 < τ := lt_of_le_of_ne (le_max_iff.mpr (Or.inl (abs_nonneg _))) (Ne.symm hτ)
        -- The affine line through the second slab's endpoints gives χ = |c| τ.
        let c := (y-x)/(J.val.2.val-J.val.1.val)
        let a := x-c*J.val.1.val
        let xhat := a+c*I.val.1.val
        let yhat := a+c*I.val.2.val
        let χ := max |x-xhat| |y-yhat|
        have hxline : a+c*J.val.1.val=x := by dsimp [a]; ring
        have hyline : a+c*J.val.2.val=y := by
          dsimp [a,c]
          have hd : J.val.2.val-J.val.1.val ≠ 0 := ne_of_gt (sub_pos.mpr J.property)
          field_simp
          ring
        have herrors : χ = |c| * τ := by
          dsimp [χ,xhat,yhat,τ]
          rw [show x-(a+c*I.val.1.val)=c*(J.val.1.val-I.val.1.val) by rw [← hxline]; ring,
              show y-(a+c*I.val.2.val)=c*(J.val.2.val-I.val.2.val) by rw [← hyline]; ring,
              abs_mul, abs_mul]
          rw [← mul_max_of_nonneg _ _ (abs_nonneg c)]
          rw [abs_sub_comm J.val.1.val I.val.1.val, abs_sub_comm J.val.2.val I.val.2.val]
        -- This is the normalized first inequality in DOV `P:mod-land`.
        have hq : |c| * (ε/(2*b)) ≤ 1 := by
          dsimp [c]
          have hden : 0 < J.val.2.val-J.val.1.val := sub_pos.mpr J.property
          have hxy : |y - x| ≤ 2 * b := by
            obtain ⟨hlx, hux⟩ := abs_le.mp hx
            obtain ⟨hly, huy⟩ := abs_le.mp hy
            exact (abs_sub_le_iff).2 ⟨by linarith, by linarith⟩
          rw [abs_div, abs_of_pos hden]
          rw [div_mul_div_comm]
          apply (div_le_one (mul_pos hden (by positivity : 0 < 2*b))).2
          nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hε.le,
            mul_nonneg (sub_nonneg.mpr hJ) (show 0 ≤ 2*b by positivity)]
        have hchi : χ ≤ τ^((2:ℝ)/3) := by
          rw [herrors]
          exact shear_cutoff |c| (ε/(2*b)) τ (abs_nonneg c)
            (div_pos hε (by positivity)) hq hτpos.le hcut
        have hsqrt : Real.sqrt χ ≤ τ^((1:ℝ)/3) := by
          rw [Real.sqrt_eq_rpow]
          have := Real.rpow_le_rpow (show 0 ≤ χ by exact le_trans (abs_nonneg _) (le_max_left _ _))
            hchi (by norm_num : (0:ℝ) ≤ (1:ℝ)/2)
          convert this using 1; rw [← Real.rpow_mul hτpos.le]; norm_num
        -- The requested strict event lies inside the skew-tail event.
        have hincl : {f | m * τ^((1:ℝ)/3) < |dyadicStationary f I (x,y)-dyadicStationary f J (x,y)|}
          ⊆
            {f | (m/3) * τ^((1:ℝ)/3) + (m/3) * Real.sqrt χ <
              |dyadicStationary f I (x,y)-dyadicStationary f J (x,y)|} := by
          intro f hf
          have hthreshold : (m/3) * τ^((1:ℝ)/3) + (m/3) * Real.sqrt χ ≤ m * τ^((1:ℝ)/3) := by
            nlinarith [Real.rpow_nonneg hτpos.le ((1:ℝ)/3), hsqrt]
          exact hthreshold.trans_lt hf
        have hlarge := hskew I J x y x y (m/3) (m/3) (by positivity) (by positivity)
        have hmeasure := measureReal_mono (μ := P.toMeasure) hincl (measure_ne_top _ _)
        have hsk := hmeasure.trans hlarge
        -- Compare both skew rates with the common stretched-exponential rate.
        have hmPow : 0 ≤ m ^ ((3:ℝ)/2) := Real.rpow_nonneg hm.le _
        have hthree : (3:ℝ) ^ ((3:ℝ)/2) ≤ 9 := by
          calc
            (3:ℝ) ^ ((3:ℝ)/2) ≤ (3:ℝ) ^ (2:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 9 := by norm_num
        have hrate1 : D * m ^ ((3:ℝ)/2) ≤ Dt * (m/3)^((3:ℝ)/2) := by
          have hpow : m ^ ((3:ℝ)/2) / 9 ≤ (m/3)^((3:ℝ)/2) := by
            rw [Real.div_rpow hm.le (by norm_num : (0:ℝ) ≤ 3)]
            exact div_le_div_of_nonneg_left hmPow (Real.rpow_pos_of_pos (by norm_num) _) hthree
          have hDtime : D ≤ Dt / 9 := min_le_right _ _
          nlinarith [mul_nonneg (sub_nonneg.mpr hDtime) hmPow,
            mul_nonneg (sub_nonneg.mpr hpow) hDt.le]
        have hm2 : m ^ ((3:ℝ)/2) ≤ m^2 := by
          have h := Real.rpow_le_rpow_of_exponent_le hmone (show (3:ℝ)/2 ≤ 2 by norm_num)
          simpa using h
        have hrate2 : D * m ^ ((3:ℝ)/2) ≤ Dt * (m/3)^2 := by
          have hDtime : D ≤ Dt / 9 := min_le_right _ _
          nlinarith [mul_nonneg (sub_nonneg.mpr hDtime) hmPow,
            mul_nonneg (sub_nonneg.mpr hm2) hDt.le]
        have he1 : Real.exp (-Dt * (m/3)^((3:ℝ)/2)) ≤ Real.exp (-D*m^((3:ℝ)/2)) := by
          simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg hrate1)
        have he2 : Real.exp (-Dt * (m/3)^2) ≤ Real.exp (-D*m^((3:ℝ)/2)) := by
          simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg hrate2)
        have hfactor : 2*Ct ≤ C := (le_max_right _ _).trans (le_max_left _ _)
        have hfinal : Ct * Real.exp (-Dt * (m/3)^((3:ℝ)/2)) +
            Ct * Real.exp (-Dt * (m/3)^2) ≤ C * Real.exp (-D*m^((3:ℝ)/2)) := by
          calc
            _ ≤ Ct * Real.exp (-D*m^((3:ℝ)/2)) +
                Ct * Real.exp (-D*m^((3:ℝ)/2)) :=
              add_le_add (mul_le_mul_of_nonneg_left he1 hCt.le)
                (mul_le_mul_of_nonneg_left he2 hCt.le)
            _ = (2*Ct) * Real.exp (-D*m^((3:ℝ)/2)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
        exact hsk.trans hfinal

end PathLaws.DL
