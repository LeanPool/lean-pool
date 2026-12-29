/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deduction of the planar response formula and its reference coefficient (pl:3522–3545). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private def goalSampleEquiv : PairSample ≃ᵐ (RSample × RSample) where
  toFun x := (sampleOf false x, sampleOf true x)
  invFun x c := if c.1 then x.2 c.2 else x.1 c.2
  left_inv x := by
    funext c
    obtain ⟨b, c⟩ := c
    cases b <;> rfl
  right_inv x := rfl
  measurable_toFun :=
    (Measurable.of_eval fun c => measurable_pi_apply (false, c)).prodMk
      (Measurable.of_eval fun c => measurable_pi_apply (true, c))
  measurable_invFun := by
    apply Measurable.of_eval
    rintro ⟨b, c⟩
    cases b
    · exact (measurable_pi_apply c).comp measurable_fst
    · exact (measurable_pi_apply c).comp measurable_snd

/-- Independence of the two samples (pl:3542). -/
theorem integral_pairLaw_mul (F : Measure ℝ≥0) [IsProbabilityMeasure F] (f g : RSample → ℝ) :
    ∫ x, f (sampleOf false x) * g (sampleOf true x) ∂pairLaw F =
      (∫ ω, f ω ∂sampleLaw F) * ∫ ω, g ω ∂sampleLaw F := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let e := goalSampleEquiv
  have he : MeasurePreserving e (pairLaw F) ((sampleLaw F).prod (sampleLaw F)) :=
    measurePreserving_sampleOf F
  exact (he.integral_comp' (fun z => f z.1 * g z.2)).trans (integral_prod_mul f g)

private theorem goal_siteY_nonneg (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (ω : RSample) (o : Site) : 0 ≤ siteY μ t L d pr ω o := by
  unfold siteY
  split <;> norm_num

/-- The absolute signed site contribution is bounded by the site mass (pl:3459–3473). -/
theorem abs_siteX_le_siteLambda (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ)
    (hbL : 0 ≤ bL) (ω : RSample) (o : Site) :
    |siteX μ t L d n pr bL ω o| ≤ siteLambda μ t L d n pr bL ω o := by
  unfold siteLambda siteXabs siteX
  have hd : 0 ≤ (d : ℝ)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hd]
  exact (mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs (by linarith only [hbL])) hd).trans
    (le_add_of_nonneg_right (goal_siteY_nonneg μ t L d pr ω o))

/-- The site indicator is nonnegative and bounded by the site mass (pl:3464–3473). -/
theorem siteY_nonneg_le_siteLambda (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample) (o : Site) :
    0 ≤ siteY μ t L d pr ω o ∧ siteY μ t L d pr ω o ≤ siteLambda μ t L d n pr bL ω o := by
  refine ⟨goal_siteY_nonneg μ t L d pr ω o, ?_⟩
  unfold siteLambda siteXabs
  exact le_add_of_nonneg_left (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg_of_forall (by linarith only [hbL]) fun _ => abs_nonneg _))

private theorem goal_scale_atTop : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop :=
  (tendsto_pow_atTop (n := 20) (by decide)).comp tendsto_natCast_atTop_atTop

private theorem goal_respLayers_pos (ζ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < respLayers ζ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold respLayers
  exact Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos (pow_pos hk' _) _) (pow_pos hk' _))

/-- The reference problem meets the data conditions of the response contracts (pl:3531). -/
theorem refProblem_data_of_inputs
    (h_resp_units_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
            1 ≤ respShift μ k t ∧
            (respShift μ k t : ℝ) ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) * scaleW μ ((k : ℝ) ^ 20)
              t ∧
            c * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ scaleW μ ((k : ℝ) ^ 20) t ∧
            scaleR μ ((k : ℝ) ^ 19) t ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((k : ℝ) ^
              20) t ∧
            |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ μ.val (pt2 0 1) - c)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      (refProblem μ t (h₀ / 100) k).q = respTilt μ k t 0 ∧
      respLayers (h₀ / 100) k ≤ (refProblem μ t (h₀ / 100) k).m ∧
      (refProblem μ t (h₀ / 100) k).m < 2 * respLayers (h₀ / 100) k ∧
      (∀ J, ((refProblem μ t (h₀ / 100) k).grp J).Nonempty) ∧
      (∀ J, ∀ y ∈ (refProblem μ t (h₀ / 100) k).grp J,
        |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) ∧
      (∀ y ∈ (refProblem μ t (h₀ / 100) k).grp .A, ∀ y' ∈ (refProblem μ t (h₀ / 100) k).grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) ∧
      (∀ J, ∀ y ∈ (refProblem μ t (h₀ / 100) k).grp J, 0 ≤ (refProblem μ t (h₀ / 100) k).price J y)
        ∧
      (∀ J, ∃ y ∈ (refProblem μ t (h₀ / 100) k).grp J, (refProblem μ t (h₀ / 100) k).price J y =
        0) := by
  obtain ⟨c, _, hc, _, ku, hu⟩ := h_resp_units_of_useful F hU P hP μ hμ
  let a := h₀ / 20000
  have ha : 0 < a := by dsimp [a]; positivity
  have hpow := (tendsto_rpow_atTop ha).comp goal_scale_atTop
  have hw := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp goal_scale_atTop
  obtain ⟨ka, hka⟩ := tendsto_atTop_atTop.mp hpow 2
  obtain ⟨kw, hkw⟩ := tendsto_atTop_atTop.mp hw (2 / c)
  refine ⟨max 1 (max ku (max ka kw)), fun k hk t ht => ?_⟩
  simp only [max_le_iff] at hk
  let n : ℝ := (k : ℝ) ^ 20
  let W := scaleW μ n t
  have hn : 0 < n := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact pow_pos hk' _
  have h₂ : 2 ≤ n ^ a := hka k hk.2.2.1
  have hW : 2 ≤ W := by
    have h : c * n ^ (1 / 2 : ℝ) ≤ W := (hu k hk.2.1 t ht).2.2.1
    have hkw' : 2 / c ≤ n ^ (1 / 2 : ℝ) := hkw k hk.2.2.2
    rw [div_le_iff₀ hc, mul_comm] at hkw'
    exact hkw'.trans h
  have hfloor₀ : (0 : ℝ) ≤ (⌊W⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by linarith only [hW] : 0 ≤ W)
  have hhalf : W / 2 ≤ (⌊W⌋ : ℤ) :=
    le_of_lt (by linarith only [Int.lt_floor_add_one W, hW])
  have hwin : W ≤ n ^ a * W := by
    exact le_mul_of_one_le_left (by linarith only [hW]) (by linarith only [h₂])
  have hsep : n ^ (-a) * W ≤ (⌊W⌋ : ℤ) := by
    rw [Real.rpow_neg hn.le]
    calc
      (n ^ a)⁻¹ * W ≤ 2⁻¹ * W :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) h₂) (by linarith only [hW])
      _ = W / 2 := by ring
      _ ≤ _ := hhalf
  refine ⟨by simp [refProblem, respTilt], le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change respLayers (h₀ / 100) k < 2 * respLayers (h₀ / 100) k
    have hm := goal_respLayers_pos (h₀ / 100) hk.1
    omega
  · intro J
    cases J <;> exact Finset.singleton_nonempty _
  · intro J y hy
    cases J
    · have hy' : y = 0 := Finset.mem_singleton.mp hy
      subst y
      simpa only [Int.cast_zero, abs_zero] using (show 0 ≤ n ^ a * W by
        linarith only [hW, hwin])
    · have hy' : y = ⌊W⌋ := Finset.mem_singleton.mp hy
      subst y
      simpa only [abs_of_nonneg hfloor₀] using (Int.floor_le W).trans hwin
  · intro y hy y' hy'
    have hya : y = 0 := Finset.mem_singleton.mp hy
    have hyb : y' = ⌊W⌋ := Finset.mem_singleton.mp hy'
    subst y y'
    simpa only [Int.cast_zero, sub_zero] using hsep
  · exact fun _ _ _ => le_rfl
  · intro J
    cases J
    · exact ⟨0, Finset.mem_singleton_self _, rfl⟩
    · exact ⟨⌊W⌋, Finset.mem_singleton_self _, rfl⟩

private theorem goal_normalize_price (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    ∃ a : ℝ, (∀ y ∈ I, 0 ≤ f y - a) ∧ (∃ y ∈ I, f y - a = 0) := by
  obtain ⟨y, hy, hmin⟩ := I.exists_min_image f hI
  exact ⟨f y, fun z hz => sub_nonneg.mpr (hmin z hz), y, hy, sub_self _⟩

private theorem goal_weighted_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Λ H : Ω → ℝ} (hi : Integrable Λ P) (hX : Measurable X) (hH : Measurable H)
    (hdom : ∀ ω, |X ω| ≤ Λ ω) (hb : ∀ ω, |H ω| ≤ 1) :
    Integrable (fun ω => X ω * H ω) P ∧
      |∫ ω, X ω * H ω ∂P| ≤ ∫ ω, Λ ω ∂P := by
  have h : ∀ ω, ‖X ω * H ω‖ ≤ Λ ω := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb ω)).trans (hdom ω)
  have hi' := hi.mono' (hX.mul hH).aestronglyMeasurable (ae_of_all _ h)
  exact ⟨hi', (by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hi'.norm hi h))⟩

private theorem goal_exchange_factor (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (S T : Finset Site) (X Y Xr Yr : Site → RSample → ℝ)
    (hX : ∀ o ∈ S, Integrable (X o) (sampleLaw F))
    (hY : ∀ o ∈ S, Integrable (Y o) (sampleLaw F))
    (hXr : ∀ o ∈ T, Integrable (Xr o) (sampleLaw F))
    (hYr : ∀ o ∈ T, Integrable (Yr o) (sampleLaw F)) :
    (∑ o ∈ S, ∑ r ∈ T, ∫ z,
        (X o (sampleOf false z) * Yr r (sampleOf true z) -
          Y o (sampleOf false z) * Xr r (sampleOf true z)) ∂pairLaw F) =
      (∑ o ∈ S, ∫ ω, X o ω ∂sampleLaw F) * (∑ r ∈ T, ∫ ω, Yr r ω ∂sampleLaw F) -
      (∑ o ∈ S, ∫ ω, Y o ω ∂sampleLaw F) * (∑ r ∈ T, ∫ ω, Xr r ω ∂sampleLaw F) := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  have hprod {f g : RSample → ℝ} (hf : Integrable f (sampleLaw F))
      (hg : Integrable g (sampleLaw F)) :
      Integrable (fun z => f (sampleOf false z) * g (sampleOf true z)) (pairLaw F) :=
    (measurePreserving_sampleOf F).integrable_comp_of_integrable (hf.mul_prod hg)
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := T) (t := S)]
  apply Finset.sum_congr rfl
  intro o ho
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_sub (hprod (hX o ho) (hYr r hr)) (hprod (hY o ho) (hXr r hr)),
    integral_pairLaw_mul, integral_pairLaw_mul]

private theorem goal_response_error {R I X Y Xr Yr n θ cX cY cE CX CY CE CM : ℝ}
    (hn : 1 ≤ n) (hcX : θ ≤ cX) (hcY : 2 * θ ≤ cY) (hcE : θ ≤ cE)
    (hCX : 0 ≤ CX) (hCY : 0 ≤ CY) (hCE : 0 ≤ CE) (hCM : 0 ≤ CM)
    (hX : |R - X| ≤ CX * n ^ (-cX)) (hY : |I - Y| ≤ CY * n ^ (-cY))
    (hYr : |1 - Yr| ≤ CY * n ^ (-cY)) (hE : |X * Yr - Y * Xr| ≤ CE * n ^ (-cE))
    (hm : |X| ≤ CM * n ^ θ) (hmr : |Xr| ≤ CM * n ^ θ) :
    |R - Xr * I| ≤ (CX + CE + 2 * CM * CY) * n ^ (-θ) := by
  have hrad {c C : ℝ} (hc : θ ≤ c) (hC : 0 ≤ C) :
      C * n ^ (-c) ≤ C * n ^ (-θ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hc)) hC
  have hprod (u v : ℝ) (hu : |u| ≤ CM * n ^ θ) (hv : |v| ≤ CY * n ^ (-cY)) :
      |u * v| ≤ CM * CY * n ^ (-θ) := by
    rw [abs_mul]
    calc
      |u| * |v| ≤ (CM * n ^ θ) * (CY * n ^ (-cY)) :=
        mul_le_mul hu hv (abs_nonneg _) (mul_nonneg hCM (Real.rpow_nonneg (by linarith only [hn])
          _))
      _ = CM * CY * n ^ (θ - cY) := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith only [hn])]
        ring
      _ ≤ CM * CY * n ^ (-θ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hcY])) (mul_nonneg hCM hCY)
  have h₁ := hX.trans (hrad hcX hCX)
  have h₂ := hE.trans (hrad hcE hCE)
  have h₃ := hprod X (1 - Yr) hm hYr
  have h₄ := hprod Xr (Y - I) hmr (by rwa [abs_sub_comm])
  rw [show R - Xr * I = ((R - X + (X * Yr - Y * Xr)) + X * (1 - Yr)) + Xr * (Y - I) by ring]
  calc
    _ ≤ (|R - X| + |X * Yr - Y * Xr|) + |X * (1 - Yr)| + |Xr * (Y - I)| :=
      (abs_add_le ..).trans (add_le_add_left
        ((abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)) _)
    _ ≤ _ := by linarith only [h₁, h₂, h₃, h₄]

private theorem goal_groupValue_shift (L m : ℕ) (q : ℝ) (I : Finset ℤ) (hI : I.Nonempty)
    (f : ℤ → ℝ) (s : ℤ) (a : ℝ) (ω : Config 1) :
    groupValue L m q I (fun y => f y + a) s ω = groupValue L m q I f s ω + a :=
  groupMin_add_const I hI f _ a

private theorem goal_lagWindow_nonneg (μ : PtNorm 1) (t B : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ lagWindow μ t B (k ^ 20) (k ^ 19) := by
  have hlog : 0 ≤ Real.log (↑(k ^ 20) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k ^ 20 from Nat.one_le_pow _ _ hk))
  exact mul_nonneg (Real.rpow_nonneg hlog _) (Real.sSup_nonneg fun _ hr => hr.1.le)

private theorem goal_response_thresholds {hX hY hM hE : ℝ}
    (hhX : 0 < hX) (hhY : 0 < hY) (hhM : 0 < hM) (hhE : 0 < hE) :
    let h := min (1 / 10000) (min hX (min hY (min hM hE)))
    0 < h / 2 ∧ h / 2 < 1 / 10000 ∧ h / 2 < hX ∧ h / 2 < hY ∧ h / 2 < hM ∧
      h / 2 < hE := by
  intro h
  have hh : 0 < h := by dsimp [h]; positivity
  have hsmall : h / 2 < h := by linarith only [hh]
  have hle : h ≤ 1 / 10000 ∧ h ≤ hX ∧ h ≤ hY ∧ h ≤ hM ∧ h ≤ hE := by
    exact ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)),
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))⟩
  exact ⟨by positivity, hsmall.trans_le hle.1, hsmall.trans_le hle.2.1,
    hsmall.trans_le hle.2.2.1, hsmall.trans_le hle.2.2.2.1, hsmall.trans_le hle.2.2.2.2⟩

private theorem goal_response_exponents {cX cY cE : ℝ}
    (hcX : 0 < cX) (hcY : 0 < cY) (hcE : 0 < cE) :
    let c := min cX (min cY cE)
    let θ := c / 4
    0 < θ ∧ θ ≤ cX ∧ 2 * θ ≤ cY ∧ θ ≤ cE := by
  intro c θ
  have hc : 0 < c := by dsimp [c]; positivity
  exact ⟨by dsimp [θ]; positivity,
    (show θ ≤ c by dsimp [θ]; linarith only [hc]).trans (min_le_left ..),
    (show 2 * θ ≤ c by dsimp [θ]; linarith only [hc]).trans
      ((min_le_right ..).trans (min_le_left ..)),
    (show θ ≤ c by dsimp [θ]; linarith only [hc]).trans
      ((min_le_right ..).trans (min_le_right ..))⟩

private theorem goal_lipschitz_sub {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (d : ℝ) :
    LipschitzWith 1 (fun u => φ (u - d)) := by
  refine LipschitzWith.of_dist_le_mul fun s r => ?_
  simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hφ.dist_le_mul (s - d) (r - d)

private theorem goal_levelGap_measurable (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) :
    Measurable (levelGap μ t L pr) :=
  (measurable_levelMin μ t L pr .A).ereal_toReal.sub
    (measurable_levelMin μ t L pr .B).ereal_toReal

private theorem goal_shifted_mean (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t Q : ℝ) (L m : ℕ) (pr : LayerProblem)
    (IA IB : Finset ℤ) (hIA : IA.Nonempty) (hIB : IB.Nonempty) (gA gB : ℤ → ℝ)
    (aA aB : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hgap : ∀ᵐ ω ∂P, levelGap μ t L pr ω =
      groupValue L m pr.q IA gA 0 ω - groupValue L m pr.q IB gB 0 ω) :
    (∫ ω, φ ((groupValue L m pr.q IA (fun y => gA y + aA) 0 ω -
      groupValue L m pr.q IB (fun y => gB y + aB) 0 ω) / Q) ∂P) =
      ∫ ω, φ (levelGap μ t L pr (primaryField ω) / Q - (aB - aA) / Q) ∂sampleLaw F := by
  let H₀ (ω : Config 1) := φ (levelGap μ t L pr ω / Q - (aB - aA) / Q)
  have hH₀ : Measurable H₀ :=
    hφ.comp (((goal_levelGap_measurable μ t L pr).div_const _).sub_const _)
  have hPrimary := measurePreserving_primaryField F hP
  change _ = ∫ ω, H₀ (primaryField ω) ∂sampleLaw F
  rw [show (∫ ω, H₀ (primaryField ω) ∂sampleLaw F) = ∫ ω, H₀ ω ∂P from
    hPrimary.map_eq ▸ (integral_map hPrimary.measurable.aemeasurable
      hH₀.aestronglyMeasurable).symm]
  apply integral_congr_ae
  filter_upwards [hgap] with ω hω
  dsimp only [H₀]
  rw [hω, goal_groupValue_shift L m pr.q IA hIA gA 0 aA ω,
    goal_groupValue_shift L m pr.q IB hIB gB 0 aB ω]
  congr 1
  rw [← sub_div]
  congr 1
  ring

section

variable
    (h_ae_levelMin_eq :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
          (μ : PtNorm 1) (hμ : IsTimeConstant P μ),
          ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
            pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
            ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
                arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
              (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
                continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤)
                ∧
              (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
                ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
              (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
                ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
                  pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)))
    (h_measurable_siteX : ∀ (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ) (o :
    Site),
    Measurable (fun ω : RSample => siteX μ t L d n pr bL ω o) ∧
      Measurable (fun ω : RSample => siteXabs μ t L d n pr bL ω o))
    (h_measurable_siteY : ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site),
    Measurable (fun ω : RSample => siteY μ t L d pr ω o))
    (h_groupValue_crude_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
          (ζ a : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) (ha : 0 < a),
          (∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
            ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
            ∀ I : Finset ℤ, I.Nonempty →
            (∀ y ∈ I, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
            ∀ f : ℤ → ℝ, (∀ y ∈ I, 0 ≤ f y) → (∃ y ∈ I, f y = 0) → ∀ s : ℤ, s = 0 ∨ s = respShift μ
            k t →
              Integrable (fun ω => |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r) P ∧
              ∫ ω, |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r ∂P ≤
                (C * ((m : ℝ) * (k : ℝ) ^ 19)) ^ r) ∧
          (∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
            ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
            ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
            (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
            ∀ fA fB : ℤ → ℝ, (∀ y ∈ IA, 0 ≤ fA y) → (∃ y ∈ IA, fA y = 0) →
            (∀ y ∈ IB, 0 ≤ fB y) → (∃ y ∈ IB, fB y = 0) →
            let q := respTilt μ k t x
            let L := k ^ 19
            IntegrableOn (fun c => |(∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0
            ω + c) ∂P) -
                (∫ ω, min (groupValue L m q IA fA (respShift μ k t) ω) (groupValue L m q IB fB 0 ω +
                c) ∂P)|) {c | ((k : ℝ) ^ 20) ^ (4 : ℝ) / 2 < |c|} ∧
            ∫ c in {c | ((k : ℝ) ^ 20) ^ (4 : ℝ) / 2 < |c|},
                |(∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
                  (∫ ω, min (groupValue L m q IA fA (respShift μ k t) ω) (groupValue L m q IB fB 0 ω
                  + c) ∂P)| ≤
              C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_resp_units_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ),
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
            1 ≤ respShift μ k t ∧
            (respShift μ k t : ℝ) ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) * scaleW μ ((k : ℝ) ^ 20)
            t ∧
            c * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ scaleW μ ((k : ℝ) ^ 20) t ∧
            scaleR μ ((k : ℝ) ^ 19) t ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((k : ℝ) ^
            20) t ∧
            |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ μ.val (pt2 0 1) - c)

variable (F : Measure ℝ≥0) [hProbabilityF : IsProbabilityMeasure F]
  (hU : UsefulLaw F) (P : Measure (Config 1)) [hProbabilityP : IsProbabilityMeasure P]
  (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)

variable
    (hsumX :
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1
        → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t)
        →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
        |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q (scaleR μ ((k : ℝ) ^ 20) t)
        (pr.grp .A) (pr.grp .B)
            (pr.price .A) (pr.price .B) φ -
          ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ ω, siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o * φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t)
            ∂sampleLaw F| ≤
          C * ((k : ℝ) ^ 20) ^ (-c₁))
    (hsumY :
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1
        → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t)
        →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
        |(∫ ω, φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw
        F) -
          ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ ω, siteY μ t (k ^ 19) (respShift μ k t) pr ω o * φ (levelGap μ t (k ^ 19) pr
            (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
          C * ((k : ℝ) ^ 20) ^ (-c₁))
    (hmass :
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
        |x| ≤ 1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t)
        →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t
          B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k
            ^ 19)) ω o ∂sampleLaw F ≤
          C * ((k : ℝ) ^ 20) ^ ε)
    (hexch :
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1
        → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t)
        →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
        |∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∑ o' ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∫ x, φ (levelGap μ t (k ^ 19) pr (primaryField (sampleOf false x)) / scaleR μ ((k : ℝ) ^
          20) t) *
            (siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
            (sampleOf false x) o *
                siteY μ t (k ^ 19) (respShift μ k t) (refProblem μ t (h₀ / 100) k) (sampleOf true x)
                o' -
              siteY μ t (k ^ 19) (respShift μ k t) pr (sampleOf false x) o *
                siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) (refProblem μ t (h₀ / 100) k)
                (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (sampleOf true x) o') ∂pairLaw F| ≤
          C * ((k : ℝ) ^ 20) ^ (-c₂))

include h_ae_levelMin_eq h_measurable_siteX h_measurable_siteY h_groupValue_crude_of_useful
  h_resp_units_of_useful hProbabilityF hU hProbabilityP hP hμ hsumX hsumY hmass hexch

/-- Deduction of (R) from the sum, mass and exchange contracts at pl:3522–3545,
with the remaining input theorems supplied explicitly. -/
theorem response_formula_of_inputs_of_inputs :
    ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ IA, ∀ y' ∈ IB,
        ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
          (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
        κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
            groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
              scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
        C * ((k : ℝ) ^ 20) ^ (-θ) := by
  classical
  obtain ⟨hX, hhX, getX⟩ := hsumX
  obtain ⟨hY, hhY, getY⟩ := hsumY
  obtain ⟨hM, hhM, getM⟩ := hmass
  obtain ⟨hE, hhE, getE⟩ := hexch
  let h := min (1 / 10000) (min hX (min hY (min hM hE)))
  let h₀ := h / 2
  obtain ⟨hh₀, hh₀', hhX₀, hhY₀, hhM₀, hhE₀⟩ :
      0 < h₀ ∧ h₀ < 1 / 10000 ∧ h₀ < hX ∧ h₀ < hY ∧ h₀ < hM ∧ h₀ < hE :=
    goal_response_thresholds hhX hhY hhM hhE
  obtain ⟨BX, getX⟩ := getX h₀ hh₀ hhX₀
  obtain ⟨BY, getY⟩ := getY h₀ hh₀ hhY₀
  obtain ⟨BM, getM⟩ := getM h₀ hh₀ hhM₀
  obtain ⟨BE, getE⟩ := getE h₀ hh₀ hhE₀
  let B₀ := max 1 (max BX (max BY (max BM BE)))
  have hb : 1 ≤ B₀ ∧ BX ≤ B₀ ∧ BY ≤ B₀ ∧ BM ≤ B₀ ∧ BE ≤ B₀ := by
    have hself : B₀ ≤ B₀ := le_rfl
    simpa only [B₀, max_le_iff] using hself
  obtain ⟨cX, CX, hcX, hCX, kX, sumX⟩ := getX B₀ hb.2.1
  obtain ⟨cY, CY, hcY, hCY, kY, sumY⟩ := getY B₀ hb.2.2.1
  obtain ⟨cE, CE, hcE, hCE, kE, exch⟩ := getE B₀ hb.2.2.2.2
  let c := min cX (min cY cE)
  let θ := c / 4
  obtain ⟨hθ, hθX, hθY, hθE⟩ := goal_response_exponents hcX hcY hcE
  obtain ⟨CM, hCM, kM, mass⟩ := getM B₀ hb.2.2.2.1 θ hθ
  let ζ := h₀ / 100
  let a := h₀ / 20000
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζ' : ζ < 1 / 100 := by dsimp [ζ]; linarith only [hh₀']
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨_, _, _, _, kU, units⟩ := h_resp_units_of_useful F hU P hP μ hμ
  obtain ⟨kR, refData⟩ :=
    refProblem_data_of_inputs h_resp_units_of_useful F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨kA, attain⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨_, _, kC, crude⟩ :=
    (h_groupValue_crude_of_useful F hU P hP μ hμ ζ a hζ hζ' ha).1 1 le_rfl
  refine ⟨ζ, a, θ, CX + CE + 2 * CM * CY, hζ, hζ', ha, hθ, by positivity,
    max 1 (max kU (max kR (max kA (max kC (max kX (max kY (max kE kM))))))), ?_⟩
  intro k hk t ht
  simp only [max_le_iff] at hk
  obtain ⟨hk₁, hkU, hkR, hkA, hkC, hkX, hkY, hkE, hkM⟩ := hk
  let d := respShift μ k t
  let L : ℕ := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let Q := scaleR μ n t
  let b := lagWindow μ t B₀ (k ^ 20) L
  let κ := responseCoeff F μ t h₀ B₀ k
  refine ⟨(units k hkU t ht).1, κ, ?_⟩
  intro m hm hm' x hx IA IB hIA hIB hwin hsep fA fB φ hφ lip
  obtain ⟨aA, hnA, hzA⟩ := goal_normalize_price IA hIA fA
  obtain ⟨aB, hnB, hzB⟩ := goal_normalize_price IB hIB fB
  let gA (y : ℤ) := fA y - aA
  let gB (y : ℤ) := fB y - aB
  let ψ (s : ℝ) := φ (s - (aB - aA) / Q)
  have hψ (s : ℝ) : |ψ s| ≤ 1 := hφ _
  have lipψ : LipschitzWith 1 ψ := goal_lipschitz_sub lip _
  let pr : LayerProblem :=
    ⟨m, respTilt μ k t x, (fun J => match J with | .A => IA | .B => IB),
      (fun J => match J with | .A => gA | .B => gB)⟩
  have hne (J : Cls) : (pr.grp J).Nonempty := by
    cases J
    · exact hIA
    · exact hIB
  have hw (J : Cls) (y : ℤ) (hy : y ∈ pr.grp J) : |(y : ℝ)| ≤ n ^ a * scaleW μ n t := by
    apply hwin y
    cases J
    · exact Finset.mem_union_left IB hy
    · exact Finset.mem_union_right IA hy
  have hp (J : Cls) (y : ℤ) (hy : y ∈ pr.grp J) : 0 ≤ pr.price J y := by
    cases J
    · exact hnA y hy
    · exact hnB y hy
  have hz (J : Cls) : ∃ y ∈ pr.grp J, pr.price J y = 0 := by
    cases J
    · exact hzA
    · exact hzB
  have hnorm (J : Cls) (s : ℤ) (hs : s = 0 ∨ s = d) :
      Integrable (groupValue L m pr.q (pr.grp J) (pr.price J) s) P := by
    have hi := (crude k hkC t ht m hm hm' x hx _ (hne J) (hw J) _ (hp J) (hz J) s hs).1
    rw [← integrable_norm_iff (measurable_groupValue L m pr.q (pr.grp J) (pr.price J)
    s).aestronglyMeasurable]
    simpa only [Real.rpow_one, Real.norm_eq_abs] using hi
  have hfA : (fun y => gA y + aA) = fA := funext fun y => sub_add_cancel _ _
  have hfB : (fun y => gB y + aB) = fB := funext fun y => sub_add_cancel _ _
  have hresp := responseFunctional_add_prices P L m d pr.q Q IA IB hIA hIB gA gB φ aA aB
    (hnorm .A 0 (Or.inl rfl)) (hnorm .A d (Or.inr rfl)) (hnorm .B 0 (Or.inl rfl))
  rw [hfA, hfB] at hresp
  let G (J : Cls) := groupValue L m pr.q (pr.grp J) (pr.price J) 0
  let H₀ (ω : Config 1) := ψ (levelGap μ t L pr ω / Q)
  let H (ω : RSample) := H₀ (primaryField ω)
  have hH₀ : Measurable H₀ :=
    lipψ.continuous.measurable.comp ((goal_levelGap_measurable μ t L pr).div_const _)
  have hPrimary := measurePreserving_primaryField F hP
  have hH : Measurable H := hH₀.comp hPrimary.measurable
  have hHb : ∀ ω, |H ω| ≤ 1 := fun _ => hψ _
  have hgap : ∀ᵐ ω ∂P, levelGap μ t L pr ω = G .A ω - G .B ω := by
    have hm₁ : 1 ≤ pr.m := (goal_respLayers_pos ζ hk₁).trans_le hm
    filter_upwards [attain k hkA t ht x hx pr rfl hm₁ hne] with ω hω
    unfold levelGap
    rw [hω.2.2.2 .A, hω.2.2.2 .B, EReal.toReal_coe, EReal.toReal_coe]
    change (G .A ω - _) - (G .B ω - _) = _
    ring
  have hmean := goal_shifted_mean F P hP μ t Q L m pr IA IB hIA hIB gA gB aA aB φ
    lip.continuous.measurable hgap
  rw [hfA, hfB] at hmean
  let r := refProblem μ t ζ k
  obtain ⟨hrq, hrm, hrm', hrne, hrw, hrsep, hrp, hrz⟩ := refData k hkR t ht
  have hx₀ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hmP := mass k hkM t ht x hx pr rfl hm hm' hne hw hsep hp hz
  have hmR := mass k hkM t ht 0 hx₀ r hrq hrm hrm' hrne hrw hrsep hrp hrz
  let S := siteSet h₀ (k ^ 20) L d m
  let T := siteSet h₀ (k ^ 20) L d (respLayers ζ k)
  let X (o : Site) (ω : RSample) := siteX μ t L d (k ^ 20) pr b ω o * H ω
  let Y (o : Site) (ω : RSample) := siteY μ t L d pr ω o * H ω
  let Xr (o : Site) (ω : RSample) := siteX μ t L d (k ^ 20) r b ω o
  let Yr (o : Site) (ω : RSample) := siteY μ t L d r ω o
  let sx := ∑ o ∈ S, ∫ ω, X o ω ∂sampleLaw F
  let sy := ∑ o ∈ S, ∫ ω, Y o ω ∂sampleLaw F
  let sr := ∑ o ∈ T, ∫ ω, Yr o ω ∂sampleLaw F
  have hb₀ : 0 ≤ b := goal_lagWindow_nonneg μ t B₀ hk₁
  have hiX (o : Site) (ho : o ∈ S) :
      Integrable (X o) (sampleLaw F) ∧ |∫ ω, X o ω ∂sampleLaw F| ≤
        ∫ ω, siteLambda μ t L d (k ^ 20) pr b ω o ∂sampleLaw F :=
    goal_weighted_integrable (hmP.1 o ho) (h_measurable_siteX μ t L d (k ^ 20) pr b o).1 hH
      (fun ω => abs_siteX_le_siteLambda μ t L d (k ^ 20) pr b hb₀ ω o) hHb
  have hiY (o : Site) (ho : o ∈ S) : Integrable (Y o) (sampleLaw F) := by
    refine (goal_weighted_integrable (hmP.1 o ho) (h_measurable_siteY μ t L d pr o) hH ?_ hHb).1
    intro ω
    obtain ⟨h₁, h₂⟩ := siteY_nonneg_le_siteLambda μ t L d (k ^ 20) pr b hb₀ ω o
    rwa [abs_of_nonneg h₁]
  have hiXr (o : Site) (ho : o ∈ T) :
      Integrable (Xr o) (sampleLaw F) ∧ |∫ ω, Xr o ω ∂sampleLaw F| ≤
        ∫ ω, siteLambda μ t L d (k ^ 20) r b ω o ∂sampleLaw F := by
    simpa only [mul_one] using goal_weighted_integrable (hmR.1 o ho)
      (h_measurable_siteX μ t L d (k ^ 20) r b o).1 (measurable_const (a := (1 : ℝ)))
      (fun ω => abs_siteX_le_siteLambda μ t L d (k ^ 20) r b hb₀ ω o)
      (fun _ => by rw [abs_one])
  have hiYr (o : Site) (ho : o ∈ T) : Integrable (Yr o) (sampleLaw F) := by
    refine (hmR.1 o ho).mono' (h_measurable_siteY μ t L d r o).aestronglyMeasurable ?_
    apply ae_of_all
    intro ω
    obtain ⟨h₁, h₂⟩ := siteY_nonneg_le_siteLambda μ t L d (k ^ 20) r b hb₀ ω o
    rwa [Real.norm_eq_abs, abs_of_nonneg h₁]
  have hmassX : |sx| ≤ CM * n ^ θ :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o ho => (hiX o ho).2)).trans hmP.2
  have hmassR : |κ| ≤ CM * n ^ θ :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o ho => (hiXr o ho).2)).trans
    hmR.2
  have heX : |responseFunctional P L m d pr.q Q IA IB gA gB ψ - sx| ≤ CX * n ^ (-cX) :=
    sumX k hkX t ht x hx pr rfl hm hm' hne hw hsep hp hz ψ hψ lipψ
  have heY : |(∫ ω, H ω ∂sampleLaw F) - sy| ≤ CY * n ^ (-cY) :=
    sumY k hkY t ht x hx pr rfl hm hm' hne hw hsep hp hz ψ hψ lipψ
  have heYr : |1 - sr| ≤ CY * n ^ (-cY) := by
    let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
    simpa only [sr, T, Yr, r, refProblem, n, L, d, mul_one, integral_const, probReal_univ,
      smul_eq_mul, one_mul] using
      sumY k hkY t ht 0 hx₀ r hrq hrm hrm' hrne hrw hrsep hrp hrz (fun _ => 1)
        (fun _ => by rw [abs_one]) ((LipschitzWith.const (1 : ℝ)).weaken zero_le_one)
  have hfactor := goal_exchange_factor F S T X Y Xr Yr (fun o ho => (hiX o ho).1)
    hiY (fun o ho => (hiXr o ho).1) hiYr
  have heE : |sx * sr - sy * κ| ≤ CE * n ^ (-cE) := by
    change |(∑ o ∈ S, ∫ ω, X o ω ∂sampleLaw F) * (∑ o ∈ T, ∫ ω, Yr o ω ∂sampleLaw F) -
      (∑ o ∈ S, ∫ ω, Y o ω ∂sampleLaw F) * (∑ o ∈ T, ∫ ω, Xr o ω ∂sampleLaw F)| ≤ _
    rw [← hfactor]
    have he := exch k hkE t ht x hx pr rfl hm hm' hne hw hsep hp hz ψ hψ lipψ
    refine le_trans (le_of_eq (congrArg abs ?_)) he
    apply Finset.sum_congr rfl
    intro o _
    apply Finset.sum_congr rfl
    intro o' _
    apply integral_congr_ae
    filter_upwards with ω
    dsimp only [X, Y, Xr, Yr, H, H₀]
    ring
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  rw [hresp, hmean]
  exact goal_response_error hn hθX hθY hθE hCX.le hCY.le hCE.le hCM.le heX heY heYr heE hmassX
    hmassR

end

end FPPCurvature
