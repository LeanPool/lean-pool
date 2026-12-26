/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.HeightProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integration over the common height

A single vertical contour bounds all the free and first-hit factors. At a positive
anchor the hit inequality gives an extra exponential weight. Together with the
finite Gaussian moments this bounds each of the three middle-height products.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem domain_airy_uniform (r : TASEP.Positive) (T d : ℝ)
    (hd : 0 < d) (hgap : 1 ≤ r.val * d - T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x| ≤ T → ∀ z v,
      ‖airyKernel r x z v‖ ≤ C * Real.exp (d * (z - v)) := by
  let G (t : ℝ) := Real.exp (-(t ^ 2))
  let B := Real.exp (r.val * d ^ 3 / 3 + T * d ^ 2) / (2 * Real.pi)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG : Integrable G := by
    simpa only [neg_one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one)
  refine ⟨B * ∫ t, G t, mul_nonneg hB (integral_nonneg fun _ => (Real.exp_pos _).le),
    fun x hx z v => ?_⟩
  have hdecay : 1 ≤ r.val * d + x := by linarith [(abs_le.mp hx).1]
  have hdecay' : 0 < r.val * d + x := zero_lt_one.trans_le hdecay
  rw [airyKernel, integral_mqrAiryIntegrand_eq_vertical r x z v d hd hdecay']
  calc
    _ ≤ ‖∫ t, mqrVerticalIntegrand r x z v d t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t, ‖mqrVerticalIntegrand r x z v d t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (B * Real.exp (d * (z - v))) * G t := by
      apply integral_mono (integrable_mqrVerticalIntegrand r x z v d hdecay').norm
        (hG.const_mul _)
      intro t
      dsimp only
      rw [norm_mqrVerticalIntegrand]
      apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
      · dsimp [B]
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        apply div_le_div_of_nonneg_right _ Real.two_pi_pos.le
        apply Real.exp_le_exp.mpr
        have hxd := mul_le_mul_of_nonneg_right ((abs_le.mp hx).2) (sq_nonneg d)
        linarith only [hxd]
      · apply Real.exp_le_exp.mpr
        have ht := mul_le_mul_of_nonneg_right hdecay (sq_nonneg t)
        linarith only [ht]
    _ = _ := by rw [integral_const_mul]; ring

private theorem domain_gridMoment_bound (J : Finset ℝ) (i : J) (b R : ℝ) (n : ℕ)
    (hR : 0 ≤ R) (hJ : J.card ≤ n) (hpos : ∀ j : J, |j.val| ≤ R) :
    (∫ w, Real.exp (b * gridBrownian J w i) ∂gridGaussian J) ≤
      Real.exp (R * b ^ 2 * n) := by
  classical
  let f (j : J) (s : ℝ) :=
    if 0 < (i : ℝ) * j ∧ |(j : ℝ)| ≤ |(i : ℝ)| then Real.exp (b * s) else 1
  have hf (w : J → ℝ) :
      Real.exp (b * gridBrownian J w i) = ∏ j, f j (w j) := by
    rw [gridBrownian, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [f]
    split_ifs <;> simp
  have hvariance (j : J) : (gridIncrementVariance J j : ℝ) ≤ 2 * R := by
    unfold gridIncrementVariance
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have hzero : (0 : ℝ) ≤ (insert (0 : ℝ)
        ((J.filter fun y => 0 < (j : ℝ) * y ∧ |y| < |(j : ℝ)|).image abs)).max'
          (Finset.insert_nonempty _ _) :=
      Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    linarith [hpos j]
  have hfactor (j : J) :
      (∫ s, f j s ∂gaussianReal 0 (gridIncrementVariance J j)) ≤ Real.exp (R * b ^ 2) := by
    dsimp only [f]
    split_ifs
    · change mgf (fun s : ℝ => s) (gaussianReal 0 (gridIncrementVariance J j)) b ≤ _
      simp only [mgf_fun_id_gaussianReal, zero_mul, zero_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right (hvariance j) (sq_nonneg b)
      linarith only [hh]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact Real.one_le_exp_iff.mpr (mul_nonneg hR (sq_nonneg b))
  simp_rw [hf, gridGaussian]
  rw [integral_fintype_prod_eq_prod f]
  calc
    _ ≤ ∏ _j : J, Real.exp (R * b ^ 2) :=
      Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun s => by
        dsimp only [f]
        split_ifs <;> positivity) fun j _ => hfactor j
    _ = Real.exp (R * b ^ 2 * J.card) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_natCast_mul, mul_comm]
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ) (mul_nonneg hR (sq_nonneg b)))

private noncomputable def domainHitExponent (d z : ℝ) : ℝ := if z ≤ 0 then d * z else -(2 * d) * z

private theorem domain_hit_bound (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x z v d C R M : ℝ) (n : ℕ) (hd : 0 < d) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hn : h.sites.card ≤ n)
    (hh : ∀ i : h.sites, |i.val| ≤ R ∧ h.height i ≤ M)
    (hAiry : ∀ (i : h.sites) Z V, ‖airyKernel r (x - sideDistance left i) Z V‖ ≤
      C * Real.exp (d * (Z - V))) :
    ‖hittingAiryKernel h left r x z v‖ ≤
      (n * (C * Real.exp (3 * d * max M 0 + R * ((2 * d) ^ 2) * n))) *
        Real.exp (domainHitExponent d z - d * v) := by
  let b := if z ≤ 0 then d else -(2 * d)
  let D := 3 * d * max M 0
  let E := R * (2 * d) ^ 2 * n
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb : b ^ 2 ≤ (2 * d) ^ 2 := by
    dsimp only [b]
    split_ifs <;> nlinarith only [sq_nonneg d]
  have hmoment (i : h.sites) :
      (∫ w, Real.exp (b * gridBrownian h.sites w i) ∂gridGaussian h.sites) ≤ Real.exp E := by
    refine (domain_gridMoment_bound h.sites i b R n hR hn (fun j => (hh j).1)).trans ?_
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hR) (Nat.cast_nonneg n))
  have hs (i : h.sites) :
      ‖∫ w, hittingAiryIntegrand h left r x z v i w ∂gridGaussian h.sites‖ ≤
        (C * Real.exp (D + E)) * Real.exp (domainHitExponent d z - d * v) := by
    let B := C * Real.exp (D + domainHitExponent d z - d * v)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    calc
      _ ≤ ∫ w, ‖hittingAiryIntegrand h left r x z v i w‖ ∂gridGaussian h.sites :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ w, B * Real.exp (b * gridBrownian h.sites w i) ∂gridGaussian h.sites := by
        apply integral_mono (integrable_mqr_hittingAiryIntegrand h left r x z v i).norm
          ((integrable_mqrGridMoment h.sites i b).const_mul B)
        intro w
        dsimp only
        rw [mqrHittingAiryIntegrand_if]
        by_cases hit : mqrHitAt h left i z w
        · rw [ite_eq_left hit]
          refine (hAiry i _ _).trans ?_
          dsimp only [B]
          rw [mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
          by_cases hz : z ≤ 0
          · simp only [domainHitExponent, b, ite_eq_left hz]
            linarith only [hD]
          · simp only [domainHitExponent, b, ite_eq_right hz]
            have hbarrier := mul_le_mul_of_nonneg_left
              (hit.2.1.trans ((hh i).2.trans (le_max_left M 0))) (show 0 ≤ 3 * d by positivity)
            dsimp only [D]
            linarith only [hbarrier]
        · rw [ite_eq_right hit, norm_zero]
          positivity
      _ ≤ B * Real.exp E := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hmoment i) hB
      _ = _ := by
        dsimp only [B]
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  unfold hittingAiryKernel
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hs i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [mul_assoc (n : ℝ)]
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
  positivity

private theorem domain_anchor_integrable (d : ℝ) (hd : 0 < d) :
    Integrable (fun z : ℝ => Real.exp (-d * |z|)) := by
  have h₀ : IntegrableOn (fun z : ℝ => Real.exp (-d * |z|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hd 0).congr_fun (fun z hz => ?_) measurableSet_Iic
    rw [abs_of_nonpos hz, neg_mul_neg]
  have h₁ : IntegrableOn (fun z : ℝ => Real.exp (-d * |z|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).congr_fun
      (fun z hz => ?_) measurableSet_Ioi
    rw [abs_of_nonneg (le_of_lt hz)]
  simpa only [Iic_union_Ioi, integrableOn_univ] using h₀.union h₁

/-- A common vertical line and integrable anchor weight for all bounded finite wedges. -/
theorem exists_mqrHeightIntegrand_envelope {m : ℕ} (n : ℕ) (R M : ℝ)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ Integrable (fun z : ℝ => Real.exp (-d * |z|)) ∧
      ∀ h : FiniteWedge, h.sites.card ≤ n →
        (∀ i : h.sites, |i.val| ≤ R ∧ h.height i ≤ M) →
        ∀ u v z, ‖mqrHeightIntegrand h r ξ u v z‖ ≤
          (C * Real.exp (-d * (u.2 + v.2))) * Real.exp (-d * |z|) := by
  let R₀ := max R 0
  let X := ∑ i, |ξ i|
  let T := X + R₀
  let d := (T + 1) / r.val
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hX (i : Fin m) : |ξ i| ≤ X :=
    Finset.single_le_sum (f := fun j => |ξ j|) (fun j _ => abs_nonneg (ξ j)) (Finset.mem_univ i)
  have hT : 0 ≤ T := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hR₀
  have hd : 0 < d := div_pos (by linarith only [hT]) r.property
  have hgap : 1 ≤ r.val * d - T := by
    dsimp only [d]
    rw [mul_div_cancel₀ _ r.property.ne']
    linarith
  obtain ⟨C, hC, hAiry⟩ := domain_airy_uniform r T d hd hgap
  let H := n * (C * Real.exp (3 * d * max M 0 + R₀ * (2 * d) ^ 2 * n))
  let A := max C H
  have hA : 0 ≤ A := hC.trans (le_max_left _ _)
  refine ⟨d, 3 * A ^ 2, by positivity, by positivity, domain_anchor_integrable d hd,
    fun h hn hh u v z => ?_⟩
  have hb (x : ℝ) (hx : |x| ≤ X) (left : Bool) (i : h.sites) :
      |x - sideDistance left i| ≤ T := by
    have hs : |sideDistance left i| = |i.val| := by
      cases left <;> simp [sideDistance]
    exact (abs_sub _ _).trans (add_le_add hx (hs ▸ ((hh i).1.trans (le_max_left R 0))))
  have hit (x v : ℝ) (hx : |x| ≤ X) (left : Bool) :
      ‖hittingAiryKernel h left r x z v‖ ≤ A * Real.exp (domainHitExponent d z - d * v) :=
    (domain_hit_bound h left r x z v d C R₀ M n hd hC hR₀ hn
      (fun i => ⟨(hh i).1.trans (le_max_left R 0), (hh i).2⟩)
      (fun i => hAiry _ (hb x hx left i))).trans
      (mul_le_mul_of_nonneg_right (le_max_right C H) (Real.exp_pos _).le)
  have free (x v : ℝ) (hx : |x| ≤ X) :
      ‖airyKernel r x z v‖ ≤ A * Real.exp (d * z - d * v) := by
    rw [← mul_sub]
    exact (hAiry x (hx.trans (le_add_of_nonneg_right hR₀)) z v).trans
      (mul_le_mul_of_nonneg_right (le_max_left C H) (Real.exp_pos _).le)
  have he₁ : domainHitExponent d z + d * z ≤ -d * |z| := by
    by_cases hz : z ≤ 0
    · rw [domainHitExponent, ite_eq_left hz, abs_of_nonpos hz]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hd.le hz]
    · rw [domainHitExponent, ite_eq_right hz, abs_of_nonneg (le_of_not_ge hz)]
      ring_nf
      exact le_rfl
  have he₂ : domainHitExponent d z + domainHitExponent d z ≤ -d * |z| := by
    by_cases hz : z ≤ 0
    · rw [domainHitExponent, ite_eq_left hz, abs_of_nonpos hz]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hd.le hz]
    · have hp := le_of_not_ge hz
      rw [domainHitExponent, ite_eq_right hz, abs_of_nonneg hp]
      nlinarith only [mul_nonneg hd.le hp]
  let F := (A ^ 2 * Real.exp (-d * (u.2 + v.2))) * Real.exp (-d * |z|)
  have hp (g₁ g₂ s t : ℝ) (hg₁ : ‖g₁‖ ≤ A * Real.exp (s - d * u.2))
      (hg₂ : ‖g₂‖ ≤ A * Real.exp (t - d * v.2)) (hst : s + t ≤ -d * |z|) :
      ‖g₁ * g₂‖ ≤ F := by
    rw [norm_mul]
    refine (mul_le_mul hg₁ hg₂ (norm_nonneg _) (by positivity)).trans ?_
    rw [show A * Real.exp (s - d * u.2) * (A * Real.exp (t - d * v.2)) =
      A ^ 2 * (Real.exp (-d * (u.2 + v.2)) * Real.exp (s + t)) by
        rw [← Real.exp_add]
        rw [show -d * (u.2 + v.2) + (s + t) = (s - d * u.2) + (t - d * v.2) by ring,
          Real.exp_add]
        ring]
    dsimp only [F]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst) (by positivity)
  have hu : |-ξ u.1| ≤ X := by simpa only [abs_neg] using hX u.1
  have hv := hX v.1
  have h₁ := hp _ _ _ _ (hit _ _ hu true) (free _ _ hv) he₁
  have h₂ := hp _ _ _ _ (free _ _ hu) (hit _ _ hv false) (by rwa [add_comm])
  have h₃ := hp _ _ _ _ (hit _ _ hu true) (hit _ _ hv false) he₂
  unfold mqrHeightIntegrand
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
    |>.trans_eq ?_
  dsimp only [F]
  ring

private theorem domain_bothHitSite_integrable (h : FiniteWedge) (r : TASEP.Positive)
    (x y u v : ℝ) (i j : h.sites) :
    Integrable (fun z =>
      (∫ w, hittingAiryIntegrand h true r x z u i w ∂gridGaussian h.sites) *
      (∫ w, hittingAiryIntegrand h false r y z v j w ∂gridGaussian h.sites)) := by
  let W := h.sites → ℝ
  let μ := gridGaussian h.sites
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gridGaussian h.sites))
  let L (p : ℝ × W) := hittingAiryIntegrand h true r x p.1 u i p.2
  let R (p : ℝ × W) := hittingAiryIntegrand h false r y p.1 v j p.2
  let F (p : ℝ × W × W) := L (p.1, p.2.1) * R (p.1, p.2.2)
  obtain ⟨d, hd, hc⟩ := exists_mqrAiryPositiveLine r (y - sideDistance false j)
  obtain ⟨C, hC, hAiry⟩ := norm_airyKernel_le_of_pos r _ d hd hc
  let G (p : (ℝ × W) × W) :=
    F (MeasurableEquiv.prodAssoc p)
  have hL : Measurable L := measurable_mqrHittingAiryIntegrand h true r x u i
  have hR : Measurable R := measurable_mqrHittingAiryIntegrand h false r y v j
  have hG : Measurable G :=
    (hL.comp measurable_fst).mul (hR.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))
  have hInt : Integrable G ((volume.prod μ).prod μ) := by
    refine (((integrable_mqrWeightedHitSite h true r x u d hd.le i).norm.mul_prod
      (integrable_mqrGridMoment h.sites j d)).const_mul (C * Real.exp (-(d * v)))).mono'
      hG.aestronglyMeasurable (Eventually.of_forall fun ⟨⟨z, w⟩, w'⟩ => ?_)
    change ‖L (z, w) * R (z, w')‖ ≤
      (C * Real.exp (-(d * v))) *
        (‖Real.exp (d * z) * L (z, w)‖ * Real.exp (d * gridBrownian h.sites w' j))
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hright : ‖R (z, w')‖ ≤ C * Real.exp (d * (z + gridBrownian h.sites w' j - v)) := by
      dsimp only [R]
      rw [mqrHittingAiryIntegrand_if]
      split_ifs
      · exact hAiry _ _
      · rw [norm_zero]
        positivity
    refine (mul_le_mul_of_nonneg_left hright (norm_nonneg _)).trans_eq ?_
    rw [show d * (z + gridBrownian h.sites w' j - v) =
      -(d * v) + (d * z + d * gridBrownian h.sites w' j) by ring, Real.exp_add, Real.exp_add]
    ring
  have hF : Integrable F (volume.prod (μ.prod μ)) :=
    ((measurePreserving_prodAssoc volume μ μ).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mp hInt
  let : SFinite (μ.prod μ) := Measure.prod.instSFinite
  refine hF.integral_prod_left.congr (Eventually.of_forall fun z => ?_)
  change (∫ p, L (z, p.1) * R (z, p.2) ∂μ.prod μ) = _
  have hLz := integrable_mqr_hittingAiryIntegrand h true r x z u i
  have hRz := integrable_mqr_hittingAiryIntegrand h false r y z v j
  rw [integral_prod _ (hLz.mul_prod hRz)]
  simp only [integral_const_mul]
  exact (integral_mul_const _ _)

theorem integrable_mqr_heightIntegrand {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    Integrable (mqrHeightIntegrand h r ξ u v) := by
  have hLeft := integrable_reflectedAiryProduct h true r (-ξ u.1) (ξ v.1) u.2 v.2
  have hRight := integrable_reflectedAiryProduct h false r (ξ v.1) (-ξ u.1) v.2 u.2
  have hBoth : Integrable (fun z =>
      hittingAiryKernel h true r (-ξ u.1) z u.2 * hittingAiryKernel h false r (ξ v.1) z v.2) := by
    simp only [hittingAiryKernel, Finset.sum_mul, Finset.mul_sum]
    apply integrable_finsetSum
    intro j _
    apply integrable_finsetSum
    intro i _
    exact domain_bothHitSite_integrable h r (-ξ u.1) (ξ v.1) u.2 v.2 i j
  have hRight' : Integrable (fun z =>
      airyKernel r (-ξ u.1) z u.2 * hittingAiryKernel h false r (ξ v.1) z v.2) := by
    simpa only [mul_comm] using hRight
  exact (hLeft.add hRight').sub hBoth

end KPZDirectedLandscape.KPZFixedPoint
