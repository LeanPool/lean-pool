/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierMeasureSelfCharge
public import LeanPool.BeurlingHelson.EntropyScalar

/-! # Entropy gap and level promotion for measures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierMeasureEntropy
open MeasureTheory FourierMeasureSelfCharge FourierEntropyScalar FourierWeightedResidual
open scoped BigOperators
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

private theorem realInt (f : X → ℝ) (C : ℝ) (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hb x))

theorem relative_contrast (R : X × X → ℝ) (a b : X → ℝ) (M low high : ℝ)
    (hRM : Measurable R) (ham : Measurable a) (hbm : Measurable b)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hM : 0 < M) (hμ : μ.real Set.univ ≤ M)
    (hself : rootNovelty μ R a ≤ low) (hnew : high ≤ rootNovelty μ R b) :
    (high-4*low)/(2*M)≤∫ x,cutAbove a b x ∂μ := by
  have h := relative_novelty μ R a b M hRM ham hbm hR hR1 ha ha1 hb hb1 hμ
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h,hself,hnew]

theorem relative_gap_parametric (R : X × X → ℝ) (a b : X → ℝ) (M low high : ℝ)
    (hRM : Measurable R) (ham : Measurable a) (hbm : Measurable b)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hM : 0 < M) (hμ : μ.real Set.univ ≤ M)
    (hself : rootNovelty μ R a ≤ low) (hnew : high ≤ rootNovelty μ R b) :
    (high-4*low)/(50*M)≤∫ x,rootGap (a x) (b x) ∂μ := by
  let c := cutAbove a b
  have hcM : Measurable c := cutAbove_measurable a b ham hbm
  have hcI : Integrable (fun x => c x/25) μ := by
    apply realInt μ _ 1 (hcM.div_const _)
    intro x
    have h0 : 0≤c x := (cutAbove_bounds a b hb x).1
    have h1 : c x≤1 := (cutAbove_bounds a b hb x).2.trans (hb1 x)
    rw [abs_of_nonneg (div_nonneg h0 (by norm_num))]
    linarith
  have hgM : Measurable (fun x => rootGap (a x) (b x)) := by
    unfold rootGap
    exact (Real.continuous_sqrt.measurable.comp
        (((ham.pow_const 2).add (hbm.pow_const 2)).div_const 2)).sub
      ((ham.add hbm).div_const 2)
  have hgI : Integrable (fun x => rootGap (a x) (b x)) μ := by
    apply realInt μ _ 1 hgM
    intro x
    have hg0 := sqrt_jensen_pair_nonneg (a x) (b x) (ha x) (hb x)
    unfold rootGap
    rw [abs_of_nonneg hg0]
    have hn : (a x)^2≤1 := by nlinarith [ha x,ha1 x]
    have hm : (b x)^2≤1 := by nlinarith [hb x,hb1 x]
    have hs : Real.sqrt (((a x)^2+(b x)^2)/2)≤1 := by
      simpa using Real.sqrt_le_sqrt (show ((a x)^2+(b x)^2)/2≤1 by linarith)
    linarith [ha x,hb x]
  have hgap := integral_mono hcI hgI (gap_cut_point a b ha hb)
  have he : (∫ x,c x/25 ∂μ)=(∫ x,c x ∂μ)/25 := by
    simp [div_eq_mul_inv,integral_mul_const]
  change (∫ x,c x/25 ∂μ)≤_ at hgap
  rw [he] at hgap
  have hcharge := relative_contrast μ R a b M low high hRM ham hbm hR hR1 ha ha1 hb hb1 hM hμ hself
      hnew
  have hscaled := div_le_div_of_nonneg_right hcharge (by norm_num : (0:ℝ)≤25)
  have heq : (high-4*low)/(50*M) = ((high-4*low)/(2*M))/25 := by field_simp; ring
  rw [heq]
  exact hscaled.trans hgap

theorem level_promotion_parametric (p : τ → ℝ) (w : τ → X → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hdiag : ∑ t, p t ^ 2 ≤ 1 / 20)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hgap : ∀ i j, i ≠ j → C ≤ ∫ x, rootGap (Real.sqrt (w i x)) (Real.sqrt (w j x)) ∂μ) :
    (19/20:ℝ)*C≤potential μ (avgMask p w)-∑ t,p t*potential μ (w t) := by
  classical
  let q : τ×τ→ℝ := fun st => p st.1*p st.2
  let G : τ×τ→ℝ := fun st => ∫ x,rootGap (Real.sqrt (w st.1 x)) (Real.sqrt (w st.2 x)) ∂μ
  have hq : ∀ st,0≤q st := fun st => mul_nonneg (hp _) (hp _)
  have hq1 : ∑ st,q st=1 := by
    simp only [q,Fintype.sum_prod_type,←Finset.mul_sum,hp1,mul_one]
  have hG (st : τ×τ) : 0≤G st :=
    integral_nonneg (fun x => sqrt_jensen_pair_nonneg _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hn (st : τ×τ) : (if st.1=st.2 then 0 else q st*C)≤q st*G st := by
    split_ifs with hs
    · exact mul_nonneg (hq st) (hG st)
    · exact mul_le_mul_of_nonneg_left (hgap st.1 st.2 hs) (hq st)
  have hsum : (∑ st : τ×τ,if st.1=st.2 then 0 else q st*C)≤∑ st,q st*G st :=
    Finset.sum_le_sum (fun st _ => hn st)
  have hmass : (∑ st : τ×τ,if st.1=st.2 then q st else 0)=∑ t,p t^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [q,pow_two]
  have hcomp : (∑ st : τ×τ,if st.1=st.2 then 0 else q st)=1-∑ t,p t^2 := by
    rw [←hq1,←hmass,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro st _
    split_ifs <;> ring
  have he : (∑ st : τ×τ,if st.1=st.2 then 0 else q st*C)=(1-∑ t,p t^2)*C := by
    rw [←hcomp,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro st _
    split_ifs <;> ring
  rw [he] at hsum
  have hJ := potential_pair_jensen μ p w hp hp1 hwm hw hw1
  change (∑ st,q st*G st)≤_ at hJ
  exact (mul_le_mul_of_nonneg_right (show (19/20:ℝ)≤1-∑ t,p t^2 by linarith) hC).trans
      (hsum.trans hJ)

theorem m14_level_promotion [LinearOrder τ] (p : τ → ℝ) (w : τ → X → ℝ)
    (R : τ → X × X → ℝ) (M : ℝ) (hM : 0 < M) (hμ : μ.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hdiag : ∑ t, p t ^ 2 ≤ 1 / 20)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hRm : ∀ t, Measurable (R t)) (hR : ∀ t xy, 0 ≤ R t xy) (hR1 : ∀ t xy, R t xy ≤ 1)
    (hself : ∀ t, rootNovelty μ (R t) (fun x => Real.sqrt (w t x)) ≤ 1 / 10000)
    (hnew : ∀ i j, i < j → 1 / 1000 ≤ rootNovelty μ (R i) (fun x => Real.sqrt (w j x))) :
    1/(100000*M)≤potential μ (avgMask p w)-∑ t,p t*potential μ (w t) := by
  have hPair (i j : τ) (hij : i<j) :
      3/(250000*M)≤∫ x,rootGap (Real.sqrt (w i x)) (Real.sqrt (w j x)) ∂μ := by
    have h := relative_gap_parametric μ (R i) (fun x => Real.sqrt (w i x))
      (fun x => Real.sqrt (w j x)) M (1/10000) (1/1000)
      (hRm i) (Real.continuous_sqrt.measurable.comp (hwm i))
      (Real.continuous_sqrt.measurable.comp (hwm j)) (hR i) (hR1 i)
      (fun _ => Real.sqrt_nonneg _) (fun x => by simpa using Real.sqrt_le_sqrt (hw1 i x))
      (fun _ => Real.sqrt_nonneg _) (fun x => by simpa using Real.sqrt_le_sqrt (hw1 j x))
      hM hμ (hself i) (hnew i j hij)
    have he : (1/1000-4*(1/10000:ℝ))/(50*M)=3/(250000*M) := by field_simp; norm_num
    rw [he] at h
    exact h
  have hGap (i j : τ) (hij : i≠j) :
      3/(250000*M)≤∫ x,rootGap (Real.sqrt (w i x)) (Real.sqrt (w j x)) ∂μ := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hPair i j h
    · have he : (fun x => rootGap (Real.sqrt (w i x)) (Real.sqrt (w j x))) =
          fun x => rootGap (Real.sqrt (w j x)) (Real.sqrt (w i x)) := by
        funext x
        unfold rootGap
        rw [add_comm ((Real.sqrt (w i x))^2),add_comm (Real.sqrt (w i x))]
      rw [he]
      exact hPair j i h
  have hh := level_promotion_parametric μ p w (3/(250000*M)) (by positivity) hp hp1 hdiag hwm hw
      hw1 hGap
  refine le_trans ?_ hh
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp; norm_num

/-- The value `b x` where `2 a x < b x` and `ε ≤ b x`, and zero elsewhere. -/
def cutTail (a b : X → ℝ) (ε : ℝ) (x : X) : ℝ :=
  if 2*a x<b x ∧ ε≤b x then b x else 0

theorem cutTail_measurable (a b : X → ℝ) (ε : ℝ) (ham : Measurable a) (hbm : Measurable b) :
    Measurable (cutTail a b ε) := by
  unfold cutTail
  exact Measurable.ite ((measurableSet_lt (measurable_const.mul ham) hbm).inter
    (measurableSet_le measurable_const hbm)) hbm measurable_const

omit [MeasurableSpace X] in
theorem cutTail_bounds (a b : X → ℝ) (ε : ℝ) (hb : ∀ x, 0 ≤ b x) (x : X) :
    0≤cutTail a b ε x ∧ cutTail a b ε x≤b x := by
  unfold cutTail
  split_ifs
  · exact ⟨hb x,le_rfl⟩
  · exact ⟨le_rfl,hb x⟩

omit [MeasurableSpace X] in
theorem cutTail_loss (a b : X → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (x : X) :
    cutAbove a b x≤cutTail a b ε x+ε := by
  unfold cutAbove cutTail
  by_cases h : 2*a x<b x
  · by_cases h' : ε≤b x
    · simp [h,h',hε]
    · simp [h,h',le_of_not_ge h']
  · simp [h,hε]

theorem tail_measure_loss (a b : X → ℝ) (ε M : ℝ)
    (hε : 0 ≤ ε) (hμ : μ.real Set.univ ≤ M)
    (ham : Measurable a) (hbm : Measurable b)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) :
    (∫ x,cutAbove a b x ∂μ)≤(∫ x,cutTail a b ε x ∂μ)+M*ε := by
  have hI : Integrable (cutAbove a b) μ := by
    apply realInt μ _ 1 (cutAbove_measurable a b ham hbm)
    intro x
    have h := cutAbove_bounds a b hb x
    rw [abs_of_nonneg h.1]
    exact h.2.trans (hb1 x)
  have hJ : Integrable (cutTail a b ε) μ := by
    apply realInt μ _ 1 (cutTail_measurable a b ε ham hbm)
    intro x
    have h := cutTail_bounds a b ε hb x
    rw [abs_of_nonneg h.1]
    exact h.2.trans (hb1 x)
  calc
    _ ≤ ∫ x,cutTail a b ε x+ε ∂μ :=
        integral_mono hI (hJ.add (integrable_const _)) (cutTail_loss a b ε hε)
    _ = (∫ x,cutTail a b ε x ∂μ)+μ.real Set.univ*ε := by
      rw [integral_add hJ (integrable_const _),integral_const,smul_eq_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hμ hε]

theorem macro_tail_mass (R : X × X → ℝ) (a b : X → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hμ : μ.real Set.univ ≤ M)
    (hRM : Measurable R) (ham : Measurable a) (hbm : Measurable b)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hparent : rootNovelty μ R a ≤ 1 / 1000) (hchild : 1 / 125 ≤ rootNovelty μ R b) :
    1/(1000*M)≤∫ x,cutTail a b ((1/100000:ℝ)/M^2) x ∂μ := by
  have hMp : 0<M := by linarith
  let ε := (1/100000:ℝ)/M^2
  have hε : 0≤ε := by dsimp [ε]; positivity
  have hrel := relative_contrast μ R a b M (1/1000) (1/125) hRM ham hbm hR hR1
    ha ha1 hb hb1 hMp hμ hparent hchild
  have he : (1/125-4*(1/1000:ℝ))/(2*M)=1/(500*M) := by field_simp; norm_num
  rw [he] at hrel
  have h := tail_measure_loss μ a b ε M hε hμ ham hbm hb hb1
  have he' : M*ε=1/(100000*M) := by dsimp [ε]; field_simp
  rw [he'] at h
  change 1/(1000*M)≤∫ x,cutTail a b ε x ∂μ
  have hc : 1/(1000*M)≤1/(500*M)-1/(100000*M) := by
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp; norm_num
  linarith

/-- The integral `∫ ‖m x‖^p ∂μ`. -/
def powerPotential (p : ℝ) (m : X → ℂ) : ℝ := ∫ x, ‖m x‖^p ∂μ

theorem powerPotential_bounds (p M : ℝ) (m : X → ℂ) (hp : 0 ≤ p) (hμ : μ.real Set.univ ≤ M)
    (hmm : Measurable m) (hm : ∀ x, ‖m x‖ ≤ 1) :
    0≤powerPotential μ p m ∧ powerPotential μ p m≤M := by
  have hI : Integrable (fun x => ‖m x‖^p) μ := by
    apply realInt μ _ 1 ((Real.continuous_rpow_const hp).measurable.comp hmm.norm)
    intro x
    change |‖m x‖^p|≤1
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one (norm_nonneg _) (hm x) hp
  refine ⟨integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _),?_⟩
  unfold powerPotential
  exact (integral_mono hI (integrable_const (1:ℝ))
    (fun x => Real.rpow_le_one (norm_nonneg _) (hm x) hp)).trans (by simpa using hμ)

theorem macro_point_lower (M : ℝ) (hM : 1 ≤ M) (m z : ℂ) :
    (Real.exp (-12)/(32*Real.log (2*M))) *
        (if 2*‖m‖<‖z‖ ∧ (1/100000:ℝ)/M^2≤‖z‖ then ‖z‖ else 0) ≤
      (if ‖m‖≤‖z‖/2 ∧ 0<‖z‖ then (1+1/Real.log (4*M)-1)*‖z‖^(1+1/Real.log (4*M))/16 else 0) := by
  have hMp : 0<M := by linarith
  have hp := macro_power_exponent M hM
  by_cases h : 2*‖m‖<‖z‖ ∧ (1/100000:ℝ)/M^2≤‖z‖
  · have h' : ‖m‖≤‖z‖/2 ∧ 0<‖z‖ :=
        ⟨by linarith [h.1],(by positivity : 0<(1/100000:ℝ)/M^2).trans_le h.2⟩
    rw [ite_eq_left h,ite_eq_left h']
    calc
      _ = Real.exp (-12)*‖z‖/(32*Real.log (2*M)) := by ring
      _ ≤ _ := macro_relative_gain_scalar M ‖z‖ hM h.2
  · rw [ite_eq_right h,mul_zero]
    split_ifs
    · have hn : 0≤1+1/Real.log (4*M)-1 := by linarith [hp.1]
      exact div_nonneg (mul_nonneg hn (Real.rpow_nonneg (norm_nonneg _) _)) (by norm_num)
    · exact le_rfl

theorem macro_power_gain (p : τ → ℝ) (m : X → ℂ) (z : τ → X → ℂ) (R : X × X → ℝ) (M : ℝ)
    (hM : 1 ≤ M) (hμ : μ.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hbar : ∀ x, (∑ t, (p t : ℂ) * z t x) = m x)
    (hmm : Measurable m) (hzm : ∀ t, Measurable (z t))
    (hm : ∀ x, ‖m x‖ ≤ 1) (hz : ∀ t x, ‖z t x‖ ≤ 1)
    (hRM : Measurable R) (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hparent : rootNovelty μ R (fun x => ‖m x‖) ≤ 1 / 1000)
    (hchild : ∀ t, 1 / 125 ≤ rootNovelty μ R (fun x => ‖z t x‖)) :
    Real.exp (-12)/(32000*M*Real.log (2*M))≤
      (∑ t,p t*powerPotential μ (1+1/Real.log (4*M)) (z t))-
       powerPotential μ (1+1/Real.log (4*M)) m := by
  let q := 1+1/Real.log (4*M)
  let ε := (1/100000:ℝ)/M^2
  let C := Real.exp (-12)/(32*Real.log (2*M))
  let tail (t : τ) := cutTail (fun x => ‖m x‖) (fun x => ‖z t x‖) ε
  have hq := macro_power_exponent M hM
  have hq0 : 0≤q := by dsimp [q]; linarith [hq.1]
  have hMp : 0<M := by linarith
  have hlog : 0<Real.log (2*M) := Real.log_pos (by linarith)
  have hC : 0≤C := by dsimp [C]; positivity
  have htail (t : τ) : 1/(1000*M)≤∫ x,tail t x ∂μ :=
    macro_tail_mass μ R (fun x => ‖m x‖) (fun x => ‖z t x‖) M hM hμ
      hRM hmm.norm (hzm t).norm hR hR1 (fun _ => norm_nonneg _) hm
      (fun _ => norm_nonneg _) (hz t) hparent (hchild t)
  have htailM (t : τ) : Measurable (tail t) :=
    cutTail_measurable _ _ ε hmm.norm (hzm t).norm
  have htailI (t : τ) : Integrable (tail t) μ := by
    apply realInt μ _ 1 (htailM t)
    intro x
    have h := cutTail_bounds (fun x => ‖m x‖) (fun x => ‖z t x‖) ε (fun _ => norm_nonneg _) x
    change |tail t x|≤1
    rw [abs_of_nonneg h.1]
    exact h.2.trans (hz t x)
  have hpowI (a : X→ℂ) (ham : Measurable a) (ha : ∀ x,‖a x‖≤1) :
      Integrable (fun x => ‖a x‖^q) μ := by
    apply realInt μ _ 1 ((Real.continuous_rpow_const hq0).measurable.comp ham.norm)
    intro x
    change |‖a x‖^q|≤1
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one (norm_nonneg _) (ha x) hq0
  have hpoint (x : X) :
      (∑ t,p t*(C*tail t x))≤(∑ t,p t*‖z t x‖^q)-‖m x‖^q := by
    have h := relative_power_mean_gain (Finset.univ : Finset τ) p (m x) (fun t => z t x)
      hp1 (hbar x) (fun t _ => hp t) q hq.1 hq.2
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ (hp t)
    exact macro_point_lower M hM (m x) (z t x)
  have hI : Integrable (fun x => ∑ t,p t*(C*tail t x)) μ :=
    integrable_finsetSum _ (fun t _ => ((htailI t).const_mul C).const_mul (p t))
  have hJ : Integrable (fun x => (∑ t,p t*‖z t x‖^q)-‖m x‖^q) μ :=
    (integrable_finsetSum _ (fun t _ => (hpowI (z t) (hzm t) (hz t)).const_mul _)).sub
        (hpowI m hmm hm)
  have hg := integral_mono hI hJ hpoint
  have heL : (∫ x,∑ t,p t*(C*tail t x) ∂μ)=∑ t,p t*(C*∫ x,tail t x ∂μ) := by
    rw [integral_finsetSum _ (fun t _ => ((htailI t).const_mul C).const_mul (p t))]
    simp only [integral_const_mul]
  have heR : (∫ x,(∑ t,p t*‖z t x‖^q)-‖m x‖^q ∂μ)=
      (∑ t,p t*powerPotential μ q (z t))-powerPotential μ q m := by
    unfold powerPotential
    rw [integral_sub (integrable_finsetSum _ (fun t _ => (hpowI (z t) (hzm t) (hz t)).const_mul _))
      (hpowI m hmm hm)]
    rw [integral_finsetSum _ (fun t _ => (hpowI (z t) (hzm t) (hz t)).const_mul _)]
    simp only [integral_const_mul]
  rw [heL,heR] at hg
  have hsum : C*(1/(1000*M))≤∑ t,p t*(C*∫ x,tail t x ∂μ) := by
    calc
      _ = ∑ t,p t*(C*(1/(1000*M))) := by rw [←Finset.sum_mul,hp1,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun t _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htail t) hC) (hp t))
  have he : Real.exp (-12)/(32000*M*Real.log (2*M))=C*(1/(1000*M)) := by
    dsimp [C]
    field_simp; ring
  rw [he]
  exact hsum.trans hg

theorem powerPotential_mean_nondecreasing (p : τ → ℝ) (m : X → ℂ) (z : τ → X → ℂ) (q : ℝ)
    (hq : 1 < q) (hq2 : q ≤ 2)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hbar : ∀ x, (∑ t, (p t : ℂ) * z t x) = m x)
    (hmm : Measurable m) (hzm : ∀ t, Measurable (z t))
    (hm : ∀ x, ‖m x‖ ≤ 1) (hz : ∀ t x, ‖z t x‖ ≤ 1) :
    powerPotential μ q m≤∑ t,p t*powerPotential μ q (z t) := by
  have hq0 : 0≤q := by linarith
  have hpowI (a : X→ℂ) (ham : Measurable a) (ha : ∀ x,‖a x‖≤1) :
      Integrable (fun x => ‖a x‖^q) μ := by
    apply realInt μ _ 1 ((Real.continuous_rpow_const hq0).measurable.comp ham.norm)
    intro x
    change |‖a x‖^q|≤1
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one (norm_nonneg _) (ha x) hq0
  have hpoint (x : X) : ‖m x‖^q≤∑ t,p t*‖z t x‖^q := by
    have h := relative_power_mean_gain (Finset.univ : Finset τ) p (m x)
      (fun t => z t x) hp1 (hbar x) (fun t _ => hp t) q hq hq2
    have hn : 0≤∑ t,p t*(if ‖m x‖≤‖z t x‖/2 ∧ 0<‖z t x‖ then
        (q-1)*‖z t x‖^q/16 else 0) := by
      apply Finset.sum_nonneg
      intro t _
      apply mul_nonneg (hp t)
      split_ifs
      · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg (norm_nonneg _) _))
            (by norm_num)
      · exact le_rfl
    exact sub_nonneg.mp (hn.trans h)
  have h := integral_mono (hpowI m hmm hm)
    (integrable_finsetSum _ (fun t _ => (hpowI (z t) (hzm t) (hz t)).const_mul _)) hpoint
  unfold powerPotential
  rw [integral_finsetSum _ (fun t _ => (hpowI (z t) (hzm t) (hz t)).const_mul _)] at h
  simpa only [integral_const_mul] using h

end FourierMeasureEntropy


end
end FourierBank
