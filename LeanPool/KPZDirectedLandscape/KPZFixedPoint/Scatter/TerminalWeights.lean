/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.SplitHit
public import LeanPool.KPZDirectedLandscape.Brownian.Grid.Gaussian
import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.GridLaw
import LeanPool.KPZDirectedLandscape.Brownian.Grid.Restriction
import Mathlib.Probability.Independence.Integration

/-! The complex Gaussian weight has mean one on each unused terminal segment. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
local instance (J : Finset ℝ) : IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

open Classical in
private theorem scatterGridVariance_eq (J : Finset ℝ) (i : J) :
    gridIncrementVariance J i = Brownian.gridIncrementVariance 2 0 J i := by
  let d := Brownian.gridPredecessorDistance 0 J i
  have hp : (insert (0 : ℝ)
      ((J.filter fun y => 0 < (i : ℝ) * y ∧ |y| < |(i : ℝ)|).image abs)).max'
      (Finset.insert_nonempty _ _) = d := by
    unfold d Brownian.gridPredecessorDistance
    simp only [sub_zero, gt_iff_lt, mul_comm]
  have hv : (Brownian.gridIncrementVariance 2 0 J i : ℝ) = 2 * (|(i : ℝ)| - d) := by
    change (2 : ℝ) * (|(i : ℝ) - 0| - d) = 2 * (|(i : ℝ)| - d)
    rw [sub_zero]
  unfold gridIncrementVariance
  rw [hp, ← hv, Real.toNNReal_coe]

open Classical in
theorem scatterGridGaussian_eq (J : Finset ℝ) :
    gridGaussian J = Brownian.gridGaussian 2 0 J := by
  simp only [gridGaussian, Brownian.gridGaussian, scatterGridVariance_eq]

open Classical in
theorem scatterGridHeights_eq (J : Finset ℝ) (w : J → ℝ) :
    (fun i => gridBrownian J w i) = Brownian.gridHeights 0 0 0 J w := by
  funext i
  simp only [Brownian.gridHeights, Brownian.gridBrownian, zero_add, sub_zero, mul_zero,
    add_zero, gridBrownian, gt_iff_lt, mul_comm]

open Classical in
theorem measurable_scatterGridPath (J : Finset ℝ) :
    Measurable (fun (w : J → ℝ) i => gridBrownian J w i) := by
  simp_rw [scatterGridHeights_eq]
  exact Brownian.measurable_gridHeights 0 0 0 J

open Classical in
theorem scatterGridPath_map (J : Finset ℝ) :
    (gridGaussian J).map (fun (w : J → ℝ) i => gridBrownian J w i) =
      Brownian.gridLaw 2 0 0 J := by
  simp only [scatterGridGaussian_eq, scatterGridHeights_eq, Brownian.gridLaw]

open Classical in
/-- Restricting the sampled heights of the extended grid gives the original grid law. -/
theorem scatterGridPath_restrict_map (h : FiniteWedge) :
    (gridGaussian (wedgeGrid h)).map
      (fun (w : wedgeGrid h → ℝ) (i : h.sites) =>
        gridBrownian (wedgeGrid h) w (scatterSite h i)) = Brownian.gridLaw 2 0 0 h.sites := by
  have hs : h.sites ⊆ wedgeGrid h := fun _ hx => by simp [wedgeGrid, hx]
  have hr : Measurable (fun w : wedgeGrid h → ℝ => fun i : h.sites => w (scatterSite h i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (scatterSite h i)
  exact (Measure.map_map hr (measurable_scatterGridPath (wedgeGrid h))).symm.trans <| by
    rw [scatterGridPath_map]
    exact Brownian.gridLaw_restrict 2 0 0 hs

open Classical in
private theorem scatterGridHeight_hasLaw (J : Finset ℝ) (i : J) :
    HasLaw (fun w => gridBrownian J w i) (gaussianReal 0 (2 * Real.toNNReal |(i : ℝ)|))
      (gridGaussian J) := by
  obtain ⟨W, hW, _⟩ := Brownian.existsUnique_is_two_sided_brownian 2 0
  have hinc := Brownian.hasLaw_increment hW 0 (i : ℝ)
  have he : (fun f : C(ℝ, ℝ) => f i - f 0) =ᵐ[(W : Measure C(ℝ, ℝ))]
      fun f => f i := by
    filter_upwards [hW.1] with f hf
    rw [hf, sub_zero]
  have hl := hinc.congr he.symm
  have hpath := (Brownian.is_two_sided_brownian_iff_gridLaw 2 0 W).mp hW J
  have hE : Measurable (fun (f : C(ℝ, ℝ)) (j : J) => f j) :=
    Measurable.of_eval fun j => ContinuousMap.measurable_eval (j : ℝ)
  refine ⟨((measurable_pi_apply i).comp (measurable_scatterGridPath J)).aemeasurable, ?_⟩
  change (gridGaussian J).map ((fun b : J → ℝ => b i) ∘
    (fun w j => gridBrownian J w j)) = _
  rw [← Measure.map_map (measurable_pi_apply i) (measurable_scatterGridPath J),
    scatterGridPath_map, ← hpath, Measure.map_map (measurable_pi_apply i) hE]
  simpa only [zero_mul, sub_zero, Function.comp_def] using hl.map_eq

open Classical in
/-- The normalized complex weight at an arbitrary grid site. -/
noncomputable def scatterWeightAt {J : Finset ℝ} (i : J) (lam : ℂ) (z : ℝ) (w : J → ℝ) : ℂ :=
  Complex.exp (lam * (↑(z + gridBrownian J w i) : ℂ) - (↑|(i : ℝ)| : ℂ) * lam ^ 2)

open Classical in
theorem measurable_scatterWeightAt {J : Finset ℝ} (i : J) (lam : ℂ) (z : ℝ) :
    Measurable (scatterWeightAt i lam z) := by
  unfold scatterWeightAt
  exact Complex.continuous_exp.measurable.comp
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_scatterGridHeight measurable_const measurable_id i))).sub measurable_const)

open Classical in
private theorem norm_scatterWeightAt {J : Finset ℝ} (i : J) (lam : ℂ) (z : ℝ) (w : J → ℝ) :
    ‖scatterWeightAt i lam z w‖ =
      Real.exp (lam.re * z - |(i : ℝ)| * (lam ^ 2).re) *
        scatterGaussianExp (fun j => lam.re * scatterCell i j) w := by
  unfold scatterWeightAt scatterGaussianExp
  simp only [Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul, mul_add, scatterGridBrownian_eq_sum,
    Finset.mul_sum, ← mul_assoc, ← Real.exp_add]
  congr 1
  ring

open Classical in
theorem integrable_scatterWeightAt {J : Finset ℝ} (i : J) (lam : ℂ) (z : ℝ) :
    Integrable (scatterWeightAt i lam z) (gridGaussian J) :=
  ((integrable_scatterGaussianExp (fun j => lam.re * scatterCell i j)).const_mul
    (Real.exp (lam.re * z - |(i : ℝ)| * (lam ^ 2).re))).mono'
    (measurable_scatterWeightAt i lam z).aestronglyMeasurable
    (Eventually.of_forall fun w => (norm_scatterWeightAt i lam z w).le)

open Classical in
theorem integral_scatterWeightAt {J : Finset ℝ} (i : J) (lam : ℂ) (z : ℝ) :
    (∫ w, scatterWeightAt i lam z w ∂gridGaussian J) = Complex.exp (lam * z) := by
  let d := |(i : ℝ)|
  let W (w : J → ℝ) := gridBrownian J w i
  have hlaw : HasLaw W (gaussianReal 0 (2 * Real.toNNReal d)) (gridGaussian J) :=
    scatterGridHeight_hasLaw J i
  have hmgf : complexMGF W (gridGaussian J) lam = Complex.exp ((d : ℂ) * lam ^ 2) := by
    rw [complexMGF_gaussianReal hlaw]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ (abs_nonneg _)]
    ring
  have he (w : J → ℝ) : scatterWeightAt i lam z w =
      Complex.exp (lam * z - (d : ℂ) * lam ^ 2) * Complex.exp (lam * W w) := by
    rw [← Complex.exp_add]
    unfold scatterWeightAt
    push_cast
    congr 1
    dsimp [d, W]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change Complex.exp (lam * z - (d : ℂ) * lam ^ 2) * complexMGF W _ lam = _
  rw [hmgf, ← Complex.exp_add, sub_add_cancel]

open Classical in
/-- Independent functions of disjoint coordinate sets of the frozen Gaussian grid. -/
theorem scatterIndepFun_of_disjoint {J : Finset ℝ} (S T : Finset J) (hd : Disjoint S T)
    {f g : (J → ℝ) → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hS : ∀ w w', (∀ j ∈ S, w j = w' j) → f w = f w')
    (hT : ∀ w w', (∀ j ∈ T, w j = w' j) → g w = g w') :
    IndepFun f g (gridGaussian J) := by
  let fill (U : Finset J) (u : U → ℝ) (j : J) := if hj : j ∈ U then u ⟨j, hj⟩ else 0
  have hm (U : Finset J) : Measurable (fill U) := by
    apply Measurable.of_eval
    intro j
    unfold fill
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have hi : iIndepFun (fun (j : J) (w : J → ℝ) => w j) (gridGaussian J) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hind := hi.indepFun_finset S T hd (fun j => measurable_pi_apply j)
  apply (hind.comp (hf.comp (hm S)) (hg.comp (hm T))).congr
  · exact Eventually.of_forall fun w => hS _ _ fun j hj => by simp [fill, hj]
  · exact Eventually.of_forall fun w => hT _ _ fun j hj => by simp [fill, hj]

open Classical in
/-- The point on the chosen side at the common terminal radius. -/
noncomputable def scatterTerminalSite (h : FiniteWedge) (left : Bool) : wedgeGrid h :=
  if left then scatterLeft h else scatterRight h

open Classical in
theorem scatterRadius_nonneg (h : FiniteWedge) : 0 ≤ wedgeRadius h := by
  unfold wedgeRadius
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

open Classical in
theorem abs_scatterSite_le_radius (h : FiniteWedge) (i : h.sites) : |(i : ℝ)| ≤ wedgeRadius h := by
  unfold wedgeRadius
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs i.property))

open Classical in
theorem scatterTerminalSite_distance (h : FiniteWedge) (left : Bool) :
    sideDistance left (scatterTerminalSite h left) = wedgeRadius h := by
  cases left <;> simp [scatterTerminalSite, scatterLeft, scatterRight, sideDistance]

open Classical in
theorem abs_eq_scatterSideDistance (left : Bool) (x : ℝ) (hx : 0 ≤ sideDistance left x) :
    |x| = sideDistance left x := by
  cases left
  · exact abs_of_nonneg hx
  · exact abs_of_nonpos (neg_nonneg.mp hx)

open Classical in
theorem scatterWeight_eq_terminal_mul (h : FiniteWedge) (lam mu : ℂ) (z : ℝ)
    (w : wedgeGrid h → ℝ) :
    scatterWeight h lam mu z w =
      scatterWeightAt (scatterTerminalSite h true) lam z w *
        scatterWeightAt (scatterTerminalSite h false) mu z w := by
  unfold scatterWeight scatterWeightAt scatterTerminalSite
  simp only [Bool.false_eq_true, ite_false, ite_true, scatterLeft, scatterRight,
    abs_neg, abs_of_nonneg (scatterRadius_nonneg h)]
  rw [← Complex.exp_add]
  congr 1
  ring

open Classical in
private noncomputable def scatterWeightTail {J : Finset ℝ} (i t : J) (lam : ℂ) (w : J → ℝ) : ℂ :=
  Complex.exp (lam * (↑(gridBrownian J w t - gridBrownian J w i) : ℂ) -
    (↑(|(t : ℝ)| - |(i : ℝ)|) : ℂ) * lam ^ 2)

open Classical in
private theorem measurable_scatterWeightTail {J : Finset ℝ} (i t : J) (lam : ℂ) :
    Measurable (scatterWeightTail i t lam) := by
  unfold scatterWeightTail
  exact Complex.continuous_exp.measurable.comp
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (((measurable_pi_apply t).comp (measurable_scatterGridPath J)).sub
        ((measurable_pi_apply i).comp (measurable_scatterGridPath J))))).sub measurable_const)

open Classical in
private theorem scatterWeightAt_mul_tail {J : Finset ℝ} (i t : J) (lam : ℂ) (z : ℝ)
    (w : J → ℝ) : scatterWeightAt i lam z w * scatterWeightTail i t lam w =
      scatterWeightAt t lam z w := by
  unfold scatterWeightAt scatterWeightTail
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

open Classical in
private theorem scatterGridBrownian_sub_prefix {J : Finset ℝ} (left : Bool) (i t : J)
    (hi : 0 ≤ sideDistance left i) (hit : sideDistance left i ≤ sideDistance left t) (w : J → ℝ) :
    gridBrownian J w t - gridBrownian J w i =
      ∑ j : J, if sideDistance left i < sideDistance left j ∧
        sideDistance left j ≤ sideDistance left t then w j else 0 := by
  unfold gridBrownian
  simp_rw [scatterCell_condition left _ _ hi, scatterCell_condition left _ _ (hi.trans hit)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < sideDistance left j
  · by_cases hji : sideDistance left j ≤ sideDistance left i
    · have hjt := hji.trans hit
      simp [hj, hji, hjt, hji.not_gt]
    · have hh := lt_of_not_ge hji
      simp [hj, hji, hh]
  · have hh : ¬ sideDistance left i < sideDistance left j :=
      fun h => hj (hi.trans_lt h)
    simp [hj, hh]

open Classical in
/-- Integrating the endpoint weight on a first-hit event stops the weight at that hit. -/
theorem integral_scatterWeightAt_firstHit (h : FiniteWedge) (left : Bool) (i : h.sites)
    (lam : ℂ) (z : ℝ) :
    (∫ w, (if scatterFirstHit h left i z w then
        scatterWeightAt (scatterTerminalSite h left) lam z w else 0)
      ∂gridGaussian (wedgeGrid h)) =
    ∫ w, (if scatterFirstHit h left i z w then scatterWeightAt (scatterSite h i) lam z w else 0)
      ∂gridGaussian (wedgeGrid h) := by
  let J := wedgeGrid h
  let j := scatterSite h i
  let t := scatterTerminalSite h left
  let g := gridGaussian J
  by_cases hi : 0 ≤ sideDistance left i
  · have hij : 0 ≤ sideDistance left j := hi
    have hjt : sideDistance left j ≤ sideDistance left t := by
      rw [scatterTerminalSite_distance, ← abs_eq_scatterSideDistance left _ hij]
      exact abs_scatterSite_le_radius h i
    let S := Finset.univ.filter fun k : J =>
      0 < sideDistance left k ∧ sideDistance left k ≤ sideDistance left j
    let T := Finset.univ.filter fun k : J =>
      sideDistance left j < sideDistance left k ∧ sideDistance left k ≤ sideDistance left t
    let F (w : J → ℝ) := if scatterFirstHit h left i z w then scatterWeightAt j lam z w else 0
    let G := scatterWeightTail j t lam
    let U := scatterWeightAt j lam z
    have hd : Disjoint S T := Finset.disjoint_left.mpr fun k hk hk' =>
      (Finset.mem_filter.mp hk).2.2.not_gt (Finset.mem_filter.mp hk').2.1
    have hF : Measurable F := (measurable_scatterWeightAt j lam z).piecewise
      (measurableSet_scatterFirstHit h left i measurable_const measurable_id) measurable_const
    have hU : Measurable U := measurable_scatterWeightAt j lam z
    have hG : Measurable G := measurable_scatterWeightTail j t lam
    have hS (w w' : J → ℝ) (hw : ∀ k ∈ S, w k = w' k) :
        ∀ k : J, 0 < sideDistance left k → sideDistance left k ≤ sideDistance left j →
          w k = w' k := fun k h₁ h₂ => hw k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩)
    have hUeq (w w' : J → ℝ) (hw : ∀ k ∈ S, w k = w' k) : U w = U w' := by
      unfold U scatterWeightAt
      rw [scatterGridBrownian_congr_prefix left j j hij le_rfl (hS w w' hw)]
    have hFeq (w w' : J → ℝ) (hw : ∀ k ∈ S, w k = w' k) : F w = F w' := by
      change (if scatterFirstHit h left i z w then U w else 0) =
        (if scatterFirstHit h left i z w' then U w' else 0)
      rw [propext (scatterFirstHit_congr_prefix h left i z (hS w w' hw)), hUeq w w' hw]
    have hGeq (w w' : J → ℝ) (hw : ∀ k ∈ T, w k = w' k) : G w = G w' := by
      unfold G scatterWeightTail
      rw [scatterGridBrownian_sub_prefix left j t hij hjt, scatterGridBrownian_sub_prefix left j t
        hij hjt]
      congr 4
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · exact hw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      · rfl
    have hind := scatterIndepFun_of_disjoint S T hd hU hG hUeq hGeq
    have he := hind.integral_fun_mul_eq_mul_integral hU.aestronglyMeasurable hG.aestronglyMeasurable
    change (∫ w, scatterWeightAt j lam z w * scatterWeightTail j t lam w ∂g) =
      (∫ w, scatterWeightAt j lam z w ∂g) * ∫ w, G w ∂g at he
    simp_rw [scatterWeightAt_mul_tail] at he
    change (∫ w, scatterWeightAt t lam z w ∂gridGaussian J) =
      (∫ w, scatterWeightAt j lam z w ∂gridGaussian J) * ∫ w, G w ∂g at he
    rw [integral_scatterWeightAt, integral_scatterWeightAt] at he
    have hmean : (∫ w, G w ∂g) = 1 := by
      exact mul_left_cancel₀ (Complex.exp_ne_zero (lam * z)) (he.symm.trans (mul_one _).symm)
    have hind' := scatterIndepFun_of_disjoint S T hd hF hG hFeq hGeq
    have hprod := hind'.integral_fun_mul_eq_mul_integral hF.aestronglyMeasurable
      hG.aestronglyMeasurable
    rw [hmean, mul_one] at hprod
    refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans hprod
    change (if scatterFirstHit h left i z w then scatterWeightAt t lam z w else 0) = F w * G w
    unfold F G
    split_ifs <;> simp [scatterWeightAt_mul_tail]
  · simp [scatterFirstHit, hi]

open Classical in
/-- The terminal weight restricted to paths with a hit on one side. -/
noncomputable def scatterTerminalHit (h : FiniteWedge) (left : Bool) (lam : ℂ) (z : ℝ)
    (w : wedgeGrid h → ℝ) : ℂ :=
  if scatterSideHit h left z w then scatterWeightAt (scatterTerminalSite h left) lam z w else 0

open Classical in
theorem measurable_scatterTerminalHit (h : FiniteWedge) (left : Bool) (lam : ℂ) (z : ℝ) :
    Measurable (scatterTerminalHit h left lam z) := by
  unfold scatterTerminalHit
  simp_rw [scatterSideHit_if_eq_sum]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_scatterWeightAt (scatterTerminalSite h left) lam z).piecewise
      (measurableSet_scatterFirstHit h left i measurable_const measurable_id) measurable_const

open Classical in
/-- On each closed half-grid, both the free and the hit weight depend only on the increments
on the open half-line. The common value at zero is the prescribed anchor. -/
private theorem scatterTerminal_congr (h : FiniteWedge) (left hit : Bool) (lam : ℂ) (z : ℝ)
    (w w' : wedgeGrid h → ℝ)
    (hw : ∀ j : wedgeGrid h, 0 < sideDistance left j → w j = w' j) :
    (if hit then scatterTerminalHit h left lam z w
      else scatterWeightAt (scatterTerminalSite h left) lam z w) =
    (if hit then scatterTerminalHit h left lam z w'
      else scatterWeightAt (scatterTerminalSite h left) lam z w') := by
  let t := scatterTerminalSite h left
  have ht : 0 ≤ sideDistance left t := by
    rw [scatterTerminalSite_distance]
    exact scatterRadius_nonneg h
  have hweight : scatterWeightAt t lam z w = scatterWeightAt t lam z w' := by
    unfold scatterWeightAt
    rw [scatterGridBrownian_congr_prefix left t t ht le_rfl (fun j hj _ => hw j hj)]
  have he (i : h.sites) (hi : 0 ≤ sideDistance left i) :
      gridBrownian (wedgeGrid h) w (scatterSite h i) =
        gridBrownian (wedgeGrid h) w' (scatterSite h i) := by
    have hbound : sideDistance left (scatterSite h i) ≤ sideDistance left t := by
      change sideDistance left i ≤ sideDistance left (scatterTerminalSite h left)
      rw [← abs_eq_scatterSideDistance left _ hi, scatterTerminalSite_distance]
      exact abs_scatterSite_le_radius h i
    exact scatterGridBrownian_congr_prefix left t (scatterSite h i) hi hbound
      (fun j hj _ => hw j hj)
  have hh : scatterSideHit h left z w ↔ scatterSideHit h left z w' := by
    constructor
    · rintro ⟨i, hi, hbar⟩
      exact ⟨i, hi, he i hi ▸ hbar⟩
    · rintro ⟨i, hi, hbar⟩
      exact ⟨i, hi, (he i hi).symm ▸ hbar⟩
  change _ = (if hit then scatterTerminalHit h left lam z w' else scatterWeightAt t lam z w')
  cases hit
  · exact hweight
  · change scatterTerminalHit h left lam z w = scatterTerminalHit h left lam z w'
    unfold scatterTerminalHit
    rw [propext hh]
    exact if_congr Iff.rfl hweight rfl

open Classical in
/-- At fixed anchor, left and right terminal factors are independent. -/
theorem integral_scatterTerminal_mul (h : FiniteWedge) (lh rh : Bool) (lam mu : ℂ) (z : ℝ) :
    let L (w : wedgeGrid h → ℝ) := if lh then scatterTerminalHit h true lam z w
      else scatterWeightAt (scatterTerminalSite h true) lam z w
    let R (w : wedgeGrid h → ℝ) := if rh then scatterTerminalHit h false mu z w
      else scatterWeightAt (scatterTerminalSite h false) mu z w
    (∫ w, L w * R w ∂gridGaussian (wedgeGrid h)) =
      (∫ w, L w ∂gridGaussian (wedgeGrid h)) * ∫ w, R w ∂gridGaussian (wedgeGrid h) := by
  intro L R
  let S := Finset.univ.filter fun k : wedgeGrid h => 0 < sideDistance true k
  let T := Finset.univ.filter fun k : wedgeGrid h => 0 < sideDistance false k
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun k hs ht => by
    have h₁ := (Finset.mem_filter.mp hs).2
    have h₂ := (Finset.mem_filter.mp ht).2
    simp only [sideDistance, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
    linarith
  have hL : Measurable L := by
    dsimp only [L]
    cases lh
    · exact measurable_scatterWeightAt ..
    · exact measurable_scatterTerminalHit ..
  have hR : Measurable R := by
    dsimp only [R]
    cases rh
    · exact measurable_scatterWeightAt ..
    · exact measurable_scatterTerminalHit ..
  exact (scatterIndepFun_of_disjoint S T hd hL hR
    (fun w w' hw => scatterTerminal_congr h true lh lam z w w' fun j hj =>
      hw j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    (fun w w' hw => scatterTerminal_congr h false rh mu z w w' fun j hj =>
      hw j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))).integral_fun_mul_eq_mul_integral
      hL.aestronglyMeasurable hR.aestronglyMeasurable

end KPZDirectedLandscape.KPZFixedPoint
