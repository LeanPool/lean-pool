/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierAppend
public import LeanPool.BeurlingHelson.FourierReverseGates

/-! # Smoothed masks, gates and paths -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierSmoothGate
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierReverseGates
open FourierSmoothFloor FourierSmoothSelfCharge WeakVarianceCore WeakMeasureCore
open scoped BigOperators
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
variable {τ : Type*} [Fintype τ]

/-- The pointwise regularization `(w x + δ) / (1 + δ)` of a mask. -/
def smoothBase (w : ℝ → ℝ) (δ : ℝ) : ℝ→ℝ := fun x=>regularize δ (w x)

/-- The lower bound `δ / (1 + δ)` of a regularized nonnegative mask. -/
def smoothEps (δ : ℝ) : ℝ := δ/(1+δ)

theorem smoothEps_pos (δ : ℝ) (hd : 0 < δ) : 0<smoothEps δ := by
  unfold smoothEps
  positivity

theorem smoothEps_le_one (δ : ℝ) (hd : 0 < δ) : smoothEps δ≤1 := by
  unfold smoothEps
  exact (div_le_one (by positivity : 0<1+δ)).mpr (by linarith)

theorem smoothBase_bound (w : ℝ → ℝ) (δ : ℝ) (hw : unitBound w) (hd : 0 < δ) :
    unitBound (smoothBase w δ) := fun x=>⟨(reg_pos δ _ hd (hw x).1).le,reg_le_one δ _ hd (hw x).2⟩

theorem smoothBase_measurable (w : ℝ → ℝ) (δ : ℝ) (hw : Measurable w) :
    Measurable (smoothBase w δ) := (hw.add measurable_const).div_const _

theorem smoothBase_lower (w : ℝ → ℝ) (δ : ℝ) (hw : unitBound w) (hd : 0 < δ) (x : ℝ) :
    smoothEps δ≤smoothBase w δ x := by
  unfold smoothEps smoothBase regularize
  exact div_le_div_of_nonneg_right (by linarith [(hw x).1]) (by positivity)

theorem smoothBase_zero (w : ℝ → ℝ) (δ : ℝ) (hd : 0 < δ) (h0 : w 0 = 1) :
    smoothBase w δ 0=1 := by
  unfold smoothBase regularize
  rw [h0]
  exact div_self (by positivity)

/-- The `t`-th power of the regularized mask. -/
def smoothPow (w : ℝ → ℝ) (δ t : ℝ) : ℝ→ℝ := fun x=>smoothBase w δ x ^ t

theorem floorPow_smooth (w : ℝ → ℝ) (δ e t : ℝ) (hw : unitBound w) (hd : 0 < δ)
    (he : e ≤ smoothEps δ) : floorPow (smoothBase w δ) e t=smoothPow w δ t := by
  funext x
  unfold floorPow smoothPow
  rw [max_eq_left (he.trans (smoothBase_lower w δ hw hd x))]

/-- The smoothed gate kernel built from `U`, a product-minus-difference defect of `w`, and a partner
factor from `z`. -/
def smoothGate (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool) : ℝ×ℝ→ℝ :=
  fun xy=>diffProxy U xy*(pairProd (smoothPow w δ r) xy-diffProxy (smoothPow w δ r) xy)*
    (if b then diffProxy (smoothPow z δ s) xy else pairProd (smoothPow z δ s) xy)

theorem reverseGate_smooth (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hw : unitBound w) (hz : unitBound z) (hd : 0 < δ) :
    reverseGateKernel U (smoothBase w δ) (smoothBase z δ) (smoothEps δ) r s b=
      smoothGate U w z δ r s b := by
  have he := mul_le_mul_of_nonneg_right (smoothEps_le_one δ hd) (smoothEps_pos δ hd).le
  rw [one_mul] at he
  funext xy
  unfold reverseGateKernel gateKernelWith smoothGate
  rw [floorPow_smooth w δ _ r hw hd le_rfl,floorPow_smooth w δ _ r hw hd he,
    floorPow_smooth z δ _ s hz hd le_rfl,floorPow_smooth z δ _ s hz hd he]

theorem smoothGate_measurable (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hw : unitBound w) (hz : unitBound z) (hd : 0 < δ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Measurable (smoothGate U w z δ r s b) := by
  rw [←reverseGate_smooth U w z δ r s b hw hz hd]
  exact reverseGateKernel_measurable _ _ _ _ _ _ _ hUm
    (smoothBase_measurable w δ hwm) (smoothBase_measurable z δ hzm) hr hs

theorem smoothGate_dominated (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hd : 0 < δ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (xy : ℝ × ℝ) :
    |smoothGate U w z δ r s b xy|≤smoothResidual δ (w xy.1) (w xy.2) (w (difference xy)) := by
  let C := if b then diffProxy (smoothPow z δ s) xy else pairProd (smoothPow z δ s) xy
  have hzP : unitBound (smoothPow z δ s) := by
    rw [←floorPow_smooth z δ (smoothEps δ) s hz hd le_rfl]
    exact floorPow_bounds _ _ _ (smoothBase_bound z δ hz hd) (smoothEps_pos δ hd).le
        (smoothEps_le_one δ hd) hs
  have hC : |C|≤1 := by
    unfold C
    cases b
    · exact unitBound_abs _ (pairProd_bounds _ hzP) xy
    · exact unitBound_abs _ (diffProxy_bounds _ hzP) xy
  have hB := unitBound_abs _ (diffProxy_bounds U hU) xy
  have hA : |pairProd (smoothPow w δ r) xy-diffProxy (smoothPow w δ r) xy|≤
      smoothResidual δ (w xy.1) (w xy.2) (w (difference xy)) := by
    unfold smoothResidual
    apply le_csSup
    · use 1
      rintro _ ⟨t,ht,rfl⟩
      exact (smoothFloorError_bounds _ _ _ _ _ hd (hw _).1 (hw _).2 (hw _).1 (hw _).2 (hw _).1
          (hw _).2 ht.1).2
    · exact ⟨r,⟨hr,hr1⟩,rfl⟩
  change |diffProxy U xy*(pairProd (smoothPow w δ r) xy-diffProxy (smoothPow w δ r) xy)*C|≤_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |diffProxy U xy| *|pairProd (smoothPow w δ r) xy-diffProxy (smoothPow w δ r) xy| *1 :=
      mul_le_mul_of_nonneg_left hC (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := mul_one _
    _ ≤ |pairProd (smoothPow w δ r) xy-diffProxy (smoothPow w δ r) xy| := by
      simpa using mul_le_mul_of_nonneg_right hB
          (abs_nonneg (pairProd (smoothPow w δ r) xy-diffProxy (smoothPow w δ r) xy))
    _ ≤ _ := hA

theorem smoothMesh_transfer (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ) (δ M r s : ℝ) (b : Bool)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z) (hd : 0 < δ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hTest : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U w z δ (meshPoint _ i) (meshPoint _ j) b)‖ ≤ 1 / 100) :
    ‖pairTest ν θ t (smoothGate U w z δ r s b)‖≤2/100 := by
  rw [←reverseGate_smooth U w z δ r s b hw hz hd]
  apply all_reverse_mesh_gate_transfer ν θ t U (smoothBase w δ) (smoothBase z δ) _ M r s b hM hν
      hθm hθ hUm
    (smoothBase_measurable w δ hwm) (smoothBase_measurable z δ hzm) hU
    (smoothBase_bound w δ hw hd) (smoothBase_bound z δ hz hd) (smoothEps_pos δ hd)
        (smoothEps_le_one δ hd) hr0 hr1 hs0 hs1
  intro i j
  rw [reverseGate_smooth U w z δ _ _ b hw hz hd]
  exact hTest i j

/-- The path from the constant one through powers of the regularized mask (`t ≤ 1`), then linearly
to `w`. -/
def smoothPath (w : ℝ → ℝ) (δ t : ℝ) (x : ℝ) : ℝ :=
  if t≤1 then smoothPow w δ t x else (2-t)*smoothBase w δ x+(t-1)*w x

theorem smoothPath_properties (w : ℝ → ℝ) (δ t : ℝ)
    (hw : unitBound w) (hd : 0 < δ) (ht : 0 ≤ t) (ht2 : t ≤ 2) (x : ℝ) :
    w x≤smoothPath w δ t x ∧ smoothPath w δ t x≤1 ∧
      |smoothPath w δ t x-smoothPow w δ (min t 1) x|≤δ := by
  have hv0 := reg_pos δ (w x) hd (hw x).1
  have hv1 := reg_le_one δ (w x) hd (hw x).2
  have hvw := le_reg δ (w x) hd (hw x).2
  change 0<smoothBase w δ x at hv0
  change smoothBase w δ x≤1 at hv1
  change w x≤smoothBase w δ x at hvw
  have hdiff : smoothBase w δ x-w x≤δ := by
    unfold smoothBase regularize
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ (by positivity : 0<1+δ)).mpr
    nlinarith [mul_nonneg (hw x).1 hd.le,sq_nonneg δ]
  by_cases ht1 : t≤1
  · rw [smoothPath,ite_eq_left ht1,min_eq_left ht1]
    refine ⟨?_,Real.rpow_le_one hv0.le hv1 ht,by simp [hd.le]⟩
    unfold smoothPow
    have he := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 ht1
    rw [Real.rpow_one] at he
    exact hvw.trans he
  · have ht1' : 1≤t := le_of_not_ge ht1
    rw [smoothPath,ite_eq_right ht1,min_eq_right ht1']
    unfold smoothPow
    rw [Real.rpow_one]
    have hdiff2 : 0≤(2-t)*(smoothBase w δ x-w x) :=
        mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr hvw)
    have hdiff3 : 0≤(t-1)*(smoothBase w δ x-w x) :=
        mul_nonneg (sub_nonneg.mpr ht1') (sub_nonneg.mpr hvw)
    have hdiff4 : (t-1)*(smoothBase w δ x-w x)≤δ := by
      exact (mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr ht1')).trans
        (by nlinarith [mul_le_mul_of_nonneg_right (show t-1≤1 by linarith) hd.le])
    refine ⟨by nlinarith only [hdiff2],by nlinarith only [hdiff3,hv1],?_⟩
    rw [show (2-t)*smoothBase w δ x+(t-1)*w x-smoothBase w δ x=
      -((t-1)*(smoothBase w δ x-w x)) by ring,abs_neg,abs_of_nonneg hdiff3]
    exact hdiff4

theorem smoothPath_bounds (w : ℝ → ℝ) (δ t : ℝ) (hw : unitBound w) (hd : 0 < δ)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) : unitBound (smoothPath w δ t) := fun x=>
  ⟨(hw x).1.trans (smoothPath_properties w δ t hw hd ht ht2 x).1,
   (smoothPath_properties w δ t hw hd ht ht2 x).2.1⟩

theorem smoothPow_measurable (w : ℝ → ℝ) (δ t : ℝ) (hwm : Measurable w)
    (hw : unitBound w) (hd : 0 < δ) (ht : 0 ≤ t) : Measurable (smoothPow w δ t) := by
  rw [←floorPow_smooth w δ (smoothEps δ) t hw hd le_rfl]
  exact floorPow_measurable _ _ _ (smoothBase_measurable w δ hwm) ht

theorem smoothPath_measurable (w : ℝ → ℝ) (δ t : ℝ) (hwm : Measurable w)
    (hw : unitBound w) (hd : 0 < δ) (ht : 0 ≤ t) : Measurable (smoothPath w δ t) := by
  by_cases h : t≤1
  · have he : smoothPath w δ t=smoothPow w δ t := by
      funext x
      exact ite_eq_left h
    rw [he]
    exact smoothPow_measurable w δ t hwm hw hd ht
  · have he : smoothPath w δ t=fun x => (2-t)*smoothBase w δ x+(t-1)*w x := by
      funext x
      exact ite_eq_right h
    rw [he]
    exact (measurable_const.mul (smoothBase_measurable w δ hwm)).add (measurable_const.mul hwm)

theorem smoothPath_continuous_time (w : ℝ → ℝ) (δ : ℝ) (hw : unitBound w) (hd : 0 < δ) (x : ℝ) :
    Continuous (fun t=>smoothPath w δ t x) := by
  have he : (fun t=>smoothPath w δ t x)=fun t=>
      (smoothBase w δ x)^(min t 1)+max (t-1) 0*(w x-smoothBase w δ x) := by
    funext t
    by_cases ht : t≤1
    · rw [smoothPath,ite_eq_left ht,min_eq_left ht,max_eq_right
          (sub_nonpos.mpr ht),zero_mul,add_zero]
      rfl
    · rw [smoothPath,ite_eq_right ht,min_eq_right (le_of_not_ge ht),
        Real.rpow_one,max_eq_left (sub_nonneg.mpr (le_of_not_ge ht))]
      ring
  rw [he]
  exact ((Real.continuous_const_rpow (reg_pos δ (w x) hd (hw x).1).ne').comp
    (continuous_id.min continuous_const)).add
    (((continuous_id.sub continuous_const).max continuous_const).mul continuous_const)

theorem smoothPow_bounds (w : ℝ → ℝ) (δ t : ℝ) (hw : unitBound w) (hd : 0 < δ) (ht : 0 ≤ t) :
    unitBound (smoothPow w δ t) := by
  rw [←floorPow_smooth w δ (smoothEps δ) t hw hd le_rfl]
  exact floorPow_bounds _ _ _ (smoothBase_bound w δ hw hd) (smoothEps_pos δ hd).le
      (smoothEps_le_one δ hd) ht

theorem smoothFullSquare_continuous (θ : ℝ → ℂ) (U w z : ℝ → ℝ) (δ t : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z) (hd : 0 < δ) :
    ContinuousOn (fun rs : ℝ×ℝ => maskedFourier ν θ
      (fun x => (U x*smoothPath w δ rs.1 x*smoothPath z δ rs.2 x:ℝ)) t)
      (Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (0:ℝ) 2) := by
  unfold maskedFourier
  apply continuousOn_of_dominated (bound:=fun _ => (1:ℝ))
  · intro rs hrs
    exact ((hθm.mul (χ_measurable t)).mul (Complex.measurable_ofReal.comp
      ((hUm.mul (smoothPath_measurable w δ rs.1 hwm hw hd hrs.1.1)).mul
        (smoothPath_measurable z δ rs.2 hzm hz hd hrs.2.1)))).aestronglyMeasurable
  · intro rs hrs
    have hb := unitBound_mul _ _ (unitBound_mul _ _ hU
      (smoothPath_bounds w δ rs.1 hw hd hrs.1.1 hrs.1.2))
      (smoothPath_bounds z δ rs.2 hz hd hrs.2.1 hrs.2.2)
    exact Filter.Eventually.of_forall (fun x => by
      change ‖θ x*χ t x*((U x*smoothPath w δ rs.1 x*smoothPath z δ rs.2 x:ℝ):ℂ)‖≤1
      rw [norm_mul,norm_mul,χ_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      simpa using mul_le_mul (hθ x) (unitBound_abs _ hb x) (abs_nonneg _) (by norm_num : (0:ℝ)≤1))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun x =>
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul ((smoothPath_continuous_time w δ hw hd x).comp continuous_fst)).mul
          ((smoothPath_continuous_time z δ hz hd x).comp continuous_snd)))).continuousOn)

theorem smoothFullSquare_from_mesh_of_comparison (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ)
    (p : τ → ℝ) (shift : τ → ℝ) (δ M r s : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p shift y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hweak : mweak ν p (fun t => χ (shift t)) (1 / 1000))
    (hd : 0 < δ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hseam : 2 * M * δ ≤ 1 / 50)
    (hcmp : ‖pairTest ν θ t (fun xy => U (difference xy) *
      smoothPow w δ (min r 1) (difference xy) *
        smoothPow z δ (min s 1) (difference xy)) - 1‖ ≤ 1 / 1000)
    (hTest1 : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U w z δ (meshPoint _ i) (meshPoint _ j) false)‖ ≤ 1 / 100)
    (hTest2 : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U z w δ (meshPoint _ i) (meshPoint _ j) true)‖ ≤ 1 / 100) :
    9/10 < ‖maskedFourier ν θ (fun x=>(U x*smoothPath w δ r x*smoothPath z δ s x:ℝ)) t‖ := by
  have hr' : 0≤min r 1 := le_min hr0 (by norm_num)
  have hs' : 0≤min s 1 := le_min hs0 (by norm_num)
  let e := smoothEps δ
  have he2 : e*e≤e := by
    dsimp [e]
    simpa using mul_le_mul_of_nonneg_right (smoothEps_le_one δ hd) (smoothEps_pos δ hd).le
  have h1 := smoothMesh_transfer ν θ t U w z δ M (min r 1) (min s 1) false
    hM hν hθm hθ hUm hwm hzm hU hw hz hd hr' (min_le_right _ _) hs' (min_le_right _ _) hTest1
  have h2 := smoothMesh_transfer ν θ t U z w δ M (min s 1) (min r 1) true
    hM hν hθm hθ hUm hzm hwm hU hz hw hd hs' (min_le_right _ _) hr' (min_le_right _ _) hTest2
  have h1' : ‖pairTest ν θ t (fun xy => diffProxy U xy *
      (pairProd (floorPow (smoothBase w δ) e (min r 1)) xy-diffProxy
          (floorPow (smoothBase w δ) (e*e) (min r 1)) xy) *
      pairProd (floorPow (smoothBase z δ) e (min s 1)) xy)‖≤2/100 := by
    rw [floorPow_smooth w δ e _ hw hd le_rfl,floorPow_smooth w δ _ _ hw hd he2,
      floorPow_smooth z δ e _ hz hd le_rfl]
    exact h1
  have h2' : ‖pairTest ν θ t
      (fun xy => diffProxy U xy*diffProxy (floorPow (smoothBase w δ) (e*e) (min r 1)) xy*
      (pairProd (floorPow (smoothBase z δ) e (min s 1)) xy-diffProxy
          (floorPow (smoothBase z δ) (e*e) (min s 1)) xy))‖≤2/100 := by
    rw [floorPow_smooth w δ _ _ hw hd he2,floorPow_smooth z δ e _ hz hd le_rfl,
        floorPow_smooth z δ _ _ hz hd he2]
    have hh : smoothGate U z w δ (min s 1) (min r 1) true =
        fun xy => diffProxy U xy * diffProxy (smoothPow w δ (min r 1)) xy *
          (pairProd (smoothPow z δ (min s 1)) xy-diffProxy (smoothPow z δ (min s 1)) xy) := by
      funext xy
      unfold smoothGate
      simp only [ite_true]
      ring
    rwa [hh] at h2
  have hcmp' : ‖pairTest ν θ t
      (fun xy=>U (difference xy)*floorPow (smoothBase w δ) (e*e) (min r 1) (difference xy)*
      floorPow (smoothBase z δ) (e*e) (min s 1) (difference xy))-1‖≤1/1000 := by
    rw [floorPow_smooth w δ _ _ hw hd he2,floorPow_smooth z δ _ _ hz hd he2]
    exact hcmp
  have hgood := reverse_floor_goodness_of_comparison ν θ t U (smoothBase w δ) (smoothBase z δ)
    p shift e (min r 1) (min s 1) (2/100) (2/100) (1/1000) (1/1000) hθm hθ hUm
      (smoothBase_measurable w δ hwm) (smoothBase_measurable z δ hzm) hU
      (smoothBase_bound w δ hw hd) (smoothBase_bound z δ hz hd) hUmean hp hp1 hweak
      (smoothEps_pos δ hd).le (smoothEps_le_one δ hd) hr' hs' h1' h2' hcmp'
  rw [floorPow_smooth w δ e _ hw hd le_rfl,floorPow_smooth z δ e _ hz hd le_rfl] at hgood
  let v : ℝ→ℝ := fun x=>U x*smoothPow w δ (min r 1) x*smoothPow z δ (min s 1) x
  let V : ℝ→ℝ := fun x=>U x*smoothPath w δ r x*smoothPath z δ s x
  have hv : unitBound v :=
      unitBound_mul _ _ (unitBound_mul _ _ hU (smoothPow_bounds w δ _ hw hd hr'))
    (smoothPow_bounds z δ _ hz hd hs')
  have hV : unitBound V :=
      unitBound_mul _ _ (unitBound_mul _ _ hU (smoothPath_bounds w δ r hw hd hr0 hr2))
    (smoothPath_bounds z δ s hz hd hs0 hs2)
  have hvm : Measurable v := (hUm.mul (smoothPow_measurable w δ _ hwm hw hd hr')).mul
    (smoothPow_measurable z δ _ hzm hz hd hs')
  have hVm : Measurable V := (hUm.mul (smoothPath_measurable w δ r hwm hw hd hr0)).mul
    (smoothPath_measurable z δ s hzm hz hd hs0)
  have hpoint (x : ℝ) : |V x-v x|≤2*δ := by
    unfold V v
    have h := unit_product_distance (U x) (smoothPath w δ r x) (smoothPath z δ s x)
      (smoothPow w δ (min r 1) x) (smoothPow z δ (min s 1) x)
      (hU x) (smoothPath_bounds w δ r hw hd hr0 hr2 x)
      (smoothPath_bounds z δ s hz hd hs0 hs2 x)
      (smoothPow_bounds w δ _ hw hd hr' x) (smoothPow_bounds z δ _ hz hd hs' x)
    exact h.trans (by linarith [(smoothPath_properties w δ r hw hd hr0 hr2 x).2.2,
      (smoothPath_properties z δ s hz hd hs0 hs2 x).2.2])
  have hdiff := fourier_mask_uniform_difference ν θ t V v M (2*δ) hν (by positivity) hθm hθ hVm hvm
      hV hv hpoint
  change |‖maskedFourier ν θ (fun x => (v x:ℂ)) t‖^2-1|≤_ at hgood
  have hn := abs_le.mp hgood
  have hstart : 94/100 < ‖maskedFourier ν θ (fun x => (v x:ℂ)) t‖ := by
    by_contra hh
    push Not at hh
    nlinarith [norm_nonneg (maskedFourier ν θ (fun x => (v x:ℂ)) t)]
  have hD : ‖maskedFourier ν θ (fun x => (V x:ℂ)) t -
      maskedFourier ν θ (fun x => (v x:ℂ)) t‖≤1/50 := hdiff.trans (by linarith)
  have htri := norm_sub_norm_le (maskedFourier ν θ (fun x => (v x:ℂ)) t)
    (maskedFourier ν θ (fun x => (V x:ℂ)) t)
  rw [norm_sub_rev] at htri
  change 9/10 < ‖maskedFourier ν θ (fun x => (V x:ℂ)) t‖
  linarith

theorem smoothFullSquare_from_mesh (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ)
    (p : τ → ℝ) (shift : τ → ℝ) (δ M r s : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p shift y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hweak : mweak ν p (fun t => χ (shift t)) (1 / 1000))
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hz0 : z 0 = 1)
    (hd : 0 < δ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hseam : 2 * M * δ ≤ 1 / 50)
    (hTest1 : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U w z δ (meshPoint _ i) (meshPoint _ j) false)‖ ≤ 1 / 100)
    (hTest2 : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U z w δ (meshPoint _ i) (meshPoint _ j) true)‖ ≤ 1 / 100) :
    9/10 < ‖maskedFourier ν θ (fun x=>(U x*smoothPath w δ r x*smoothPath z δ s x:ℝ)) t‖ := by
  refine smoothFullSquare_from_mesh_of_comparison ν θ t U w z p shift δ M r s
    hM hν hθm hθ hUm hwm hzm hU hw hz hUmean hp hp1 hweak hd hr0 hr2 hs0 hs2 hseam
    ?_ hTest1 hTest2
  have hr' : 0 ≤ min r 1 := le_min hr0 zero_le_one
  have hs' : 0 ≤ min s 1 := le_min hs0 zero_le_one
  let comparison : ℝ → ℝ := fun y => U y * smoothPow w δ (min r 1) y * smoothPow z δ (min s 1) y
  have comparison_measurable : Measurable comparison :=
    (hUm.mul (smoothPow_measurable w δ _ hwm hw hd hr')).mul
      (smoothPow_measurable z δ _ hzm hz hd hs')
  have comparison_bound : unitBound comparison :=
    unitBound_mul _ _ (unitBound_mul _ _ hU (smoothPow_bounds w δ _ hw hd hr'))
      (smoothPow_bounds z δ _ hz hd hs')
  have comparison_zero : comparison 0 = 1 := by
    simp [comparison, smoothPow, hU0, smoothBase_zero w δ hd hw0, smoothBase_zero z δ hd hz0]
  change ‖pairTest ν θ t (fun xy => comparison (difference xy)) - 1‖ ≤ _
  rw [pairTest_comparison ν θ t comparison hθm hθ hunit comparison_measurable
    (unitBound_abs _ comparison_bound) comparison_zero, sub_self, norm_zero]
  norm_num

end FourierSmoothGate


end
end FourierBank
