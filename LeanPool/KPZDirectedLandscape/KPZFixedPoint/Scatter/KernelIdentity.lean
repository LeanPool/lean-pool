/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.AiryContours
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.TerminalWeights

/-! The free and stopped Airy factors give the three finite-grid terms of the extended kernel. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
local instance (J : Finset ℝ) : IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

open Classical in
private def scatterSampleHit (h : FiniteWedge) (left : Bool) (i : h.sites)
    (z : ℝ) (Y : h.sites → ℝ) : Prop :=
  0 ≤ sideDistance left i ∧ z + Y i ≤ h.height i ∧
    ∀ j : h.sites, 0 ≤ sideDistance left j → sideDistance left j < sideDistance left i →
      h.height j < z + Y j

open Classical in
private noncomputable def scatterSampleFactor (h : FiniteWedge) (left : Bool) (i : h.sites)
    (r : TASEP.Positive) (x z v a : ℝ) (Y : h.sites → ℝ) : ℂ :=
  if scatterSampleHit h left i z Y then
    scatterAiryFactor r (x - sideDistance left i) (z + Y i) v a else 0

open Classical in
private theorem measurable_scatterSampleFactor {Ω : Type*} [MeasurableSpace Ω]
    (h : FiniteWedge) (left : Bool) (i : h.sites) (r : TASEP.Positive) (x z v : ℝ)
    {A : Ω → ℝ} {Y : Ω → h.sites → ℝ} (hA : Measurable A) (hY : Measurable Y) :
    Measurable (fun p => scatterSampleFactor h left i r x z v (A p) (Y p)) := by
  let V (j : h.sites) (p : Ω) := z + Y p j
  have hV (j : h.sites) : Measurable (V j) := measurable_const.add
    ((measurable_pi_apply j).comp hY)
  let S (j : h.sites) : Set Ω := {p | 0 ≤ sideDistance left j →
    sideDistance left j < sideDistance left i → h.height j < V j p}
  have hS (j : h.sites) : MeasurableSet (S j) := by
    by_cases hj : 0 ≤ sideDistance left j ∧ sideDistance left j < sideDistance left i
    · simpa only [S, hj.1, hj.2, true_implies] using
        measurableSet_lt (measurable_const (a := h.height j)) (hV j)
    · have he : S j = univ := by
        ext p
        simp only [S, mem_ofPred_eq, mem_univ, iff_true]
        exact fun h₁ h₂ => (hj ⟨h₁, h₂⟩).elim
      exact he ▸ MeasurableSet.univ
  have hb : MeasurableSet {p | scatterSampleHit h left i z (Y p)} := by
    have he : {p | scatterSampleHit h left i z (Y p)} =
        {p | 0 ≤ sideDistance left i} ∩ ({p | V i p ≤ h.height i} ∩ ⋂ j, S j) := by
      ext p
      simp [scatterSampleHit, S, V]
    rw [he]
    exact (measurableSet_le (measurable_const (a := (0 : ℝ)))
      (measurable_const (a := sideDistance left i))).inter
      ((measurableSet_le (hV i) measurable_const).inter (MeasurableSet.iInter hS))
  unfold scatterSampleFactor
  apply Measurable.piecewise hb _ measurable_const
  unfold scatterAiryFactor
  dsimp only
  have hw := continuous_scatterContour_complex.measurable.comp hA
  have hv := Complex.continuous_ofReal.measurable.comp (hV i)
  exact ((Complex.continuous_exp.measurable.comp
    ((((measurable_const.mul (hw.pow_const _)).div_const _).add
      (measurable_const.mul (hw.pow_const _))).add
      ((hv.sub measurable_const).mul hw))).mul
    (continuous_scatterTangent.measurable.comp hA)).div_const _

open Classical in
private theorem norm_scatterSampleFactor_le (h : FiniteWedge) (left : Bool) (i : h.sites)
    (r : TASEP.Positive) (x z v a : ℝ) (Y : h.sites → ℝ) :
    ‖scatterSampleFactor h left i r x z v a Y‖ ≤
      ‖scatterAiryFactor r (x - sideDistance left i) (h.height i) v a‖ := by
  unfold scatterSampleFactor
  split_ifs with hi
  · exact norm_scatterAiryFactor_mono_height r _ v a hi.2.1
  · rw [norm_zero]
    exact norm_nonneg _

open Classical in
private theorem integrable_scatterSample_prod {Ω : Type*} [MeasurableSpace Ω]
    (g : Measure Ω) [IsProbabilityMeasure g]
    (h : FiniteWedge) (left : Bool) (i : h.sites) (r : TASEP.Positive) (x z v : ℝ)
    {Y : Ω → h.sites → ℝ} (hY : Measurable Y) :
    Integrable (fun p : ℝ × Ω => scatterSampleFactor h left i r x z v p.1 (Y p.2))
      (volume.prod g) := by
  refine ((integrable_scatterAiryFactor r (x - sideDistance left i) (h.height i) v).norm.comp_fst
    g).mono' (measurable_scatterSampleFactor h left i r x z v measurable_fst
      (hY.comp measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  exact norm_scatterSampleFactor_le h left i r x z v p.1 (Y p.2)

open Classical in
private theorem integral_scatterSample_map (h : FiniteWedge) (left : Bool) (i : h.sites)
    (r : TASEP.Positive) (x z v a : ℝ) :
    (∫ w, scatterSampleFactor h left i r x z v a
      (fun j => gridBrownian (wedgeGrid h) w (scatterSite h j)) ∂gridGaussian (wedgeGrid h)) =
    ∫ w, scatterSampleFactor h left i r x z v a
      (fun j => gridBrownian h.sites w j) ∂gridGaussian h.sites := by
  let f := scatterSampleFactor h left i r x z v a
  let F (w : wedgeGrid h → ℝ) (j : h.sites) := gridBrownian (wedgeGrid h) w (scatterSite h j)
  let G (w : h.sites → ℝ) (j : h.sites) := gridBrownian h.sites w j
  have hf : Measurable f := measurable_scatterSampleFactor h left i r x z v
    measurable_const measurable_id
  have hF : Measurable F := Measurable.of_eval fun j =>
    (measurable_pi_apply (scatterSite h j)).comp (measurable_scatterGridPath (wedgeGrid h))
  have hG : Measurable G := measurable_scatterGridPath h.sites
  change (∫ w, f (F w) ∂gridGaussian (wedgeGrid h)) = ∫ w, f (G w) ∂gridGaussian h.sites
  rw [← integral_map hF.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hG.aemeasurable hf.aestronglyMeasurable, scatterGridPath_restrict_map,
    scatterGridPath_map]

open Classical in
private noncomputable def scatterHitFactor (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x z v a : ℝ) : ℂ :=
  scatterAiryFactor r x 0 v a *
    ∫ w, scatterTerminalHit h left (scatterContour a) z w ∂gridGaussian (wedgeGrid h)

open Classical in
private theorem scatterHitFactor_eq_sum (h : FiniteWedge) (left : Bool) (r : TASEP.Positive)
    (x z v a : ℝ) :
    scatterHitFactor h left r x z v a =
      ∑ i : h.sites, ∫ w, scatterSampleFactor h left i r x z v a
        (fun j => gridBrownian h.sites w j) ∂gridGaussian h.sites := by
  let lam := (scatterContour a : ℂ)
  let t := scatterTerminalSite h left
  let g := gridGaussian (wedgeGrid h)
  let S := scatterAiryFactor r x 0 v a
  let A (i : h.sites) : Set (wedgeGrid h → ℝ) := {w | scatterFirstHit h left i z w}
  have hA (i : h.sites) : MeasurableSet (A i) :=
    measurableSet_scatterFirstHit h left i measurable_const measurable_id
  have hterm (i : h.sites) :
      Integrable (fun w => if scatterFirstHit h left i z w then scatterWeightAt t lam z w else 0) g
        :=
    (integrable_scatterWeightAt t lam z).indicator (hA i)
  unfold scatterHitFactor scatterTerminalHit
  simp_rw [scatterSideHit_if_eq_sum]
  rw [integral_finsetSum _ (fun i _ => hterm i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_scatterWeightAt_firstHit, ← integral_const_mul, ← integral_scatterSample_map]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  change S * (if scatterFirstHit h left i z w then scatterWeightAt (scatterSite h i) lam z w else 0)
    =
    (if scatterFirstHit h left i z w then scatterAiryFactor r (x - sideDistance left i)
      (z + gridBrownian (wedgeGrid h) w (scatterSite h i)) v a else 0)
  split_ifs with hi
  · unfold S scatterWeightAt lam
    rw [show |((scatterSite h i : wedgeGrid h) : ℝ)| = sideDistance left i from
      abs_eq_scatterSideDistance left i hi.1]
    exact scatterAiryFactor_mul_weight ..
  · exact mul_zero _

open Classical in
private theorem integrable_scatterHitFactor (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x z v : ℝ) : Integrable (scatterHitFactor h left r x z v) := by
  rw [show scatterHitFactor h left r x z v = _ from funext (scatterHitFactor_eq_sum h left r x z v)]
  apply integrable_finsetSum
  intro i _
  exact (integrable_scatterSample_prod (gridGaussian h.sites) h left i r x z v
    (measurable_scatterGridPath h.sites)).integral_prod_left

open Classical in
private theorem integral_scatterHitFactor_eq_kernel (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x z v : ℝ) :
    (∫ a, scatterHitFactor h left r x z v a) = (hittingAiryKernel h left r x z v : ℂ) := by
  simp_rw [scatterHitFactor_eq_sum]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_scatterSample_prod (gridGaussian h.sites) h left i r x z v
      (measurable_scatterGridPath h.sites)).integral_prod_left)]
  unfold hittingAiryKernel
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_integral_swap (integrable_scatterSample_prod (gridGaussian h.sites) h left i r x z v
    (measurable_scatterGridPath h.sites)), ← integral_complex_ofReal]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  unfold scatterSampleFactor hittingAiryIntegrand scatterSampleHit
  dsimp only
  by_cases hh : 0 ≤ sideDistance left i ∧ z + gridBrownian h.sites w i ≤ h.height i ∧
      ∀ j : h.sites, 0 ≤ sideDistance left j → sideDistance left j < sideDistance left i →
        h.height j < z + gridBrownian h.sites w j
  · simp only [ite_eq_left hh, integral_scatterAiryFactor_eq_kernel]
  · simp only [ite_eq_right hh, integral_zero, Complex.ofReal_zero]

open Classical in
private theorem integrable_scatterTerminalProduct (h : FiniteWedge) (lh rh : Bool)
    (lam mu : ℂ) (z : ℝ) :
    let L (w : wedgeGrid h → ℝ) := if lh then scatterTerminalHit h true lam z w
      else scatterWeightAt (scatterTerminalSite h true) lam z w
    let R (w : wedgeGrid h → ℝ) := if rh then scatterTerminalHit h false mu z w
      else scatterWeightAt (scatterTerminalSite h false) mu z w
    Integrable (fun w => L w * R w) (gridGaussian (wedgeGrid h)) := by
  intro L R
  let c := scatterTerminalCoeff h lam mu
  let d := (lam.re + mu.re) * z - wedgeRadius h * ((lam ^ 2).re + (mu ^ 2).re)
  have hL : Measurable L := by
    cases lh
    · exact measurable_scatterWeightAt ..
    · exact measurable_scatterTerminalHit ..
  have hR : Measurable R := by
    cases rh
    · exact measurable_scatterWeightAt ..
    · exact measurable_scatterTerminalHit ..
  refine ((integrable_scatterGaussianExp c).const_mul (Real.exp d)).mono'
    (hL.mul hR).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have he : ‖scatterWeight h lam mu z w‖ = Real.exp d * scatterGaussianExp c w := by
    rw [norm_scatterWeight_eq, Real.exp_add]
    rfl
  rw [← he, scatterWeight_eq_terminal_mul]
  dsimp only [L, R]
  unfold scatterTerminalHit
  split_ifs <;> simp only [zero_mul, mul_zero, norm_zero, norm_nonneg, le_refl]

open Classical in
private theorem scatterGaussian_threeTerms (h : FiniteWedge) (r : TASEP.Positive)
    (x y z u v a b : ℝ) :
    (scatterAiryFactor r x 0 u a * scatterAiryFactor r y 0 v b) *
        (∫ w, wedgeTransformIntegrand h (scatterContour a) (scatterContour b) z w
          ∂gridGaussian (wedgeGrid h)) =
      scatterHitFactor h true r x z u a * scatterAiryFactor r y z v b +
      scatterAiryFactor r x z u a * scatterHitFactor h false r y z v b -
      scatterHitFactor h true r x z u a * scatterHitFactor h false r y z v b := by
  let l := scatterContour a
  let m := scatterContour b
  let g := gridGaussian (wedgeGrid h)
  let L := scatterTerminalHit h true l z
  let R := scatterTerminalHit h false m z
  let F := scatterWeightAt (scatterTerminalSite h true) l z
  let G := scatterWeightAt (scatterTerminalSite h false) m z
  have he (w : wedgeGrid h → ℝ) : wedgeTransformIntegrand h l m z w =
      L w * G w + F w * R w - L w * R w := by
    rw [scatterTransform_eq_if, scatterWeight_eq_terminal_mul]
    exact scatterHit_inclusion_exclusion h z w (F w) (G w)
  change (scatterAiryFactor r x 0 u a * scatterAiryFactor r y 0 v b) *
    (∫ w, wedgeTransformIntegrand h l m z w ∂g) = _
  simp_rw [he]
  have hLG : Integrable (fun w => L w * G w) g := integrable_scatterTerminalProduct h true false l m
    z
  have hFR : Integrable (fun w => F w * R w) g := integrable_scatterTerminalProduct h false true l m
    z
  have hLR : Integrable (fun w => L w * R w) g := integrable_scatterTerminalProduct h true true l m
    z
  rw [integral_sub (f := fun w => L w * G w + F w * R w) (hLG.add hFR) hLR,
    integral_add hLG hFR]
  have h₁ : (∫ w, L w * G w ∂g) = (∫ w, L w ∂g) * ∫ w, G w ∂g :=
    integral_scatterTerminal_mul h true false l m z
  have h₂ : (∫ w, F w * R w ∂g) = (∫ w, F w ∂g) * ∫ w, R w ∂g :=
    integral_scatterTerminal_mul h false true l m z
  have h₃ : (∫ w, L w * R w ∂g) = (∫ w, L w ∂g) * ∫ w, R w ∂g :=
    integral_scatterTerminal_mul h true true l m z
  rw [h₁, h₂, h₃]
  have hF : (∫ w, F w ∂g) = Complex.exp ((l : ℂ) * z) := integral_scatterWeightAt ..
  have hG : (∫ w, G w ∂g) = Complex.exp ((m : ℂ) * z) := integral_scatterWeightAt ..
  rw [hF, hG]
  have hf : scatterAiryFactor r x 0 u a * Complex.exp ((l : ℂ) * z) =
      scatterAiryFactor r x z u a := by
    simpa only [Complex.ofReal_zero, zero_mul, sub_zero, l] using
      scatterAiryFactor_mul_weight r x z u 0 a
  have hg : scatterAiryFactor r y 0 v b * Complex.exp ((m : ℂ) * z) =
      scatterAiryFactor r y z v b := by
    simpa only [Complex.ofReal_zero, zero_mul, sub_zero, m] using
      scatterAiryFactor_mul_weight r y z v 0 b
  rw [← hf, ← hg]
  change _ = (scatterAiryFactor r x 0 u a * ∫ w, L w ∂g) *
      (scatterAiryFactor r y 0 v b * Complex.exp ((m : ℂ) * z)) +
    (scatterAiryFactor r x 0 u a * Complex.exp ((l : ℂ) * z)) *
      (scatterAiryFactor r y 0 v b * ∫ w, R w ∂g) -
    (scatterAiryFactor r x 0 u a * ∫ w, L w ∂g) *
      (scatterAiryFactor r y 0 v b * ∫ w, R w ∂g)
  ring

open Classical in
private noncomputable def scatterHeightContour {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (a : ℝ × ℝ) (z : ℝ) : ℂ :=
  scatterPhase r ξ u v a.1 a.2 *
    ∫ w, wedgeTransformIntegrand h (scatterContour a.1) (scatterContour a.2) z w
      ∂gridGaussian (wedgeGrid h)

open Classical in
private theorem integral_scatterHeightContour_eq {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (z : ℝ) :
    (∫ a, scatterHeightContour h r ξ u v a z ∂volume.prod volume) =
      (mqrHeightIntegrand h r ξ u v z : ℂ) := by
  let x := -ξ u.1
  let y := ξ v.1
  let L := scatterHitFactor h true r x z u.2
  let R := scatterHitFactor h false r y z v.2
  let F := scatterAiryFactor r x z u.2
  let G := scatterAiryFactor r y z v.2
  have he (a : ℝ × ℝ) : scatterHeightContour h r ξ u v a z =
      L a.1 * G a.2 + F a.1 * R a.2 - L a.1 * R a.2 :=
    scatterGaussian_threeTerms h r x y z u.2 v.2 a.1 a.2
  simp_rw [he]
  have hL : Integrable L := integrable_scatterHitFactor h true r x z u.2
  have hR : Integrable R := integrable_scatterHitFactor h false r y z v.2
  have hF : Integrable F := integrable_scatterAiryFactor r x z u.2
  have hG : Integrable G := integrable_scatterAiryFactor r y z v.2
  rw [integral_sub (f := fun a : ℝ × ℝ => L a.1 * G a.2 + F a.1 * R a.2)
      ((hL.mul_prod hG).add (hF.mul_prod hR)) (hL.mul_prod hR),
    integral_add (hL.mul_prod hG) (hF.mul_prod hR)]
  simp only [integral_prod_mul, L, R, F, G, integral_scatterHitFactor_eq_kernel,
    integral_scatterAiryFactor_eq_kernel, mqrHeightIntegrand, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub, x, y]

open Classical in
private theorem integrable_scatterHeightContour {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    Integrable (Function.uncurry (scatterHeightContour h r ξ u v))
      ((volume.prod volume).prod (volume : Measure ℝ)) := by
  let g := gridGaussian (wedgeGrid h)
  let f (p : ((ℝ × ℝ) × ℝ) × (wedgeGrid h → ℝ)) :=
    scatterPhase r ξ u v p.1.1.1 p.1.1.2 *
      wedgeTransformIntegrand h (scatterContour p.1.1.1) (scatterContour p.1.1.2) p.1.2 p.2
  have hp := measurePreserving_prodAssoc (volume.prod volume : Measure (ℝ × ℝ)) (volume : Measure ℝ)
    g
  have hi : Integrable f (((volume.prod volume).prod volume).prod g) :=
    (hp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
      (integrable_scatterBeforeTransform h r ξ u v)
  have he (p : (ℝ × ℝ) × ℝ) :
      (∫ w, f (p, w) ∂g) = Function.uncurry (scatterHeightContour h r ξ u v) p := by
    exact integral_const_mul (scatterPhase r ξ u v p.1.1 p.1.2)
      (fun w => wedgeTransformIntegrand h (scatterContour p.1.1) (scatterContour p.1.2) p.2 w)
  simpa only [he] using hi.integral_prod_left

open Classical in
/-- Finite-grid comparison with the scattering kernel, with identical ordered heat subtraction. -/
theorem mqrExtendedKernel_eq_wedgeScatterKernel {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    mqrExtendedKernel h r ξ hξ = wedgeScatterKernel h r ξ hξ := by
  funext u v
  have hi := integrable_scatterHeightContour h r ξ u v
  have he (a : ℝ × ℝ) : (∫ z, scatterHeightContour h r ξ u v a z) =
      wedgeScatterIntegrand h r ξ u v a.1 a.2 := by
    unfold scatterHeightContour
    rw [integral_const_mul, wedgeScatterIntegrand_eq_phase]
    rfl
  have hcontour :
      (∫ a, ∫ b, wedgeScatterIntegrand h r ξ u v a b) =
        ∫ z, (mqrHeightIntegrand h r ξ u v z : ℂ) := by
    calc
      _ = ∫ a : ℝ × ℝ, wedgeScatterIntegrand h r ξ u v a.1 a.2 ∂volume.prod volume :=
        (integral_prod _ (integrable_wedgeScatter_prod h r ξ u v)).symm
      _ = ∫ a : ℝ × ℝ, ∫ z, scatterHeightContour h r ξ u v a z ∂volume ∂volume.prod volume :=
        integral_congr_ae (Eventually.of_forall fun a => (he a).symm)
      _ = ∫ z, ∫ a : ℝ × ℝ, scatterHeightContour h r ξ u v a z ∂volume.prod volume :=
        integral_integral_swap hi
      _ = _ := integral_congr_ae (Eventually.of_forall (integral_scatterHeightContour_eq h r ξ u v))
  have hheight : Integrable (fun z => (mqrHeightIntegrand h r ξ u v z : ℂ)) :=
    hi.integral_prod_right.congr (Eventually.of_forall (integral_scatterHeightContour_eq h r ξ u v))
  unfold mqrExtendedKernel wedgeScatterKernel
  rw [hcontour]
  exact congrArg (fun z : ℝ => z - orderedHeat ξ hξ u.1 v.1 u.2 v.2) (integral_re hheight)

end KPZDirectedLandscape.KPZFixedPoint
