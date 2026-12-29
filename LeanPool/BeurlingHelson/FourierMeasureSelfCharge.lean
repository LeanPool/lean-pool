/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.WeakMeasureSelection
public import LeanPool.BeurlingHelson.WeightedRpow
public import LeanPool.BeurlingHelson.FourierMeasureTransfer
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Residual and novelty functionals for self-charge -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierMeasureSelfCharge
open MeasureTheory WeakMeasureSelection FourierWeightedResidual
open scoped BigOperators
variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

private theorem realInt (f : X → ℝ) (C : ℝ) (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hb x))

/-- The absolute difference between `(max a δ)^t * (max b δ)^t` and `(max c (δ^2))^t`. -/
def floorError (a b c δ t : ℝ) : ℝ :=
  |(max a δ)^t*(max b δ)^t-(max c (δ*δ))^t|

/-- The supremum of `floorError a b c δ t` over `t` in `[0,1]`. -/
def fullResidual (a b c δ : ℝ) : ℝ :=
  sSup ((fun t => floorError a b c δ t) '' Set.Icc (0:ℝ) 1)

theorem floorError_bounds (a b c δ t : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (ht : 0 ≤ t) : 0 ≤ floorError a b c δ t ∧ floorError a b c δ t ≤ 1 := by
  have hX0 : 0 ≤ max a δ := ha.trans (le_max_left _ _)
  have hY0 : 0 ≤ max b δ := hb.trans (le_max_left _ _)
  have hZ0 : 0 ≤ max c (δ*δ) := hc.trans (le_max_left _ _)
  have hX1 : max a δ ≤ 1 := max_le ha1 hd1
  have hY1 : max b δ ≤ 1 := max_le hb1 hd1
  have hZ1 : max c (δ*δ) ≤ 1 := max_le hc1 (by nlinarith [mul_le_mul_of_nonneg_right hd1 hd.le])
  have hAX0 : 0 ≤ (max a δ)^t := Real.rpow_nonneg hX0 _
  have hAY0 : 0 ≤ (max b δ)^t := Real.rpow_nonneg hY0 _
  have hAZ0 : 0 ≤ (max c (δ*δ))^t := Real.rpow_nonneg hZ0 _
  have hAX1 := Real.rpow_le_one hX0 hX1 ht
  have hAY1 := Real.rpow_le_one hY0 hY1 ht
  have hAZ1 := Real.rpow_le_one hZ0 hZ1 ht
  unfold floorError
  refine ⟨abs_nonneg _, abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith [mul_nonneg hAX0 hAY0]
  · nlinarith [mul_le_mul_of_nonneg_right hAX1 hAY0]

theorem fullResidual_bounds (a b c δ : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    0 ≤ fullResidual a b c δ ∧ fullResidual a b c δ ≤ 1 := by
  unfold fullResidual
  have hall (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    floorError_bounds a b c δ t ha ha1 hb hb1 hc hc1 hd hd1 ht.1
  have hba : BddAbove ((fun t => floorError a b c δ t) '' Set.Icc (0:ℝ) 1) := by
    use 1
    rintro _ ⟨t,ht,rfl⟩
    exact (hall t ht).2
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  constructor
  · exact (hall 0 h0).1.trans (le_csSup hba ⟨0,h0,rfl⟩)
  · have hne : (((fun t => floorError a b c δ t) '' Set.Icc (0:ℝ) 1):Set ℝ).Nonempty :=
      ⟨floorError a b c δ 0,⟨0,h0,rfl⟩⟩
    apply csSup_le hne
    rintro v ⟨t,ht,rfl⟩
    exact (hall t ht).2

theorem fullResidual_weighted (a b c δ : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    Real.sqrt (a*b)*fullResidual a b c δ ≤
      2*Real.sqrt |a*b-c|+Real.sqrt δ := by
  by_cases hs : Real.sqrt (a*b)=0
  · rw [hs,zero_mul]; positivity
  · have hp : 0 < Real.sqrt (a*b) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    rw [mul_comm]
    apply (le_div_iff₀ hp).mp
    unfold fullResidual
    have hne : (((fun t => floorError a b c δ t) '' Set.Icc (0:ℝ) 1):Set ℝ).Nonempty :=
      ⟨floorError a b c δ 0,⟨0,by norm_num,rfl⟩⟩
    apply csSup_le hne
    · rintro v ⟨t,ht,rfl⟩
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm]
      exact self_residual_original a b c δ t ha ha1 hb hb1 hc hc1 hd hd1 ht.1 ht.2

theorem fullResidual_continuous {Y : Type*} [TopologicalSpace Y]
    (a b c : Y → ℝ) (δ : ℝ) (hd : 0 < δ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => fullResidual (a x) (b x) (c x) δ) := by
  unfold fullResidual
  apply isCompact_Icc.continuous_sSup
  have hA : Continuous (fun x : Y × ℝ => max (a x.1) δ) :=
    (ha.comp continuous_fst).max continuous_const
  have hB : Continuous (fun x : Y × ℝ => max (b x.1) δ) :=
    (hb.comp continuous_fst).max continuous_const
  have hC : Continuous (fun x : Y × ℝ => max (c x.1) (δ*δ)) :=
    (hc.comp continuous_fst).max continuous_const
  have haP := hA.rpow continuous_snd (fun x =>
    Or.inl (ne_of_gt (hd.trans_le (le_max_right _ _))))
  have hbP := hB.rpow continuous_snd (fun x =>
    Or.inl (ne_of_gt (hd.trans_le (le_max_right _ _))))
  have hcP := hC.rpow continuous_snd (fun x =>
    Or.inl (ne_of_gt ((mul_pos hd hd).trans_le (le_max_right _ _))))
  exact ((haP.mul hbP).sub hcP).abs

theorem integrated_sqrt_CS (f : X → ℝ) (C T : ℝ) (hm : Measurable f)
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ C)
    (hT : μ.real Set.univ ≤ T) :
    (∫ x, Real.sqrt (f x) ∂μ) ≤ Real.sqrt (T * ∫ x, f x ∂μ) := by
  have hsM : Measurable (fun x => Real.sqrt (f x)) := Real.continuous_sqrt.measurable.comp hm
  have hs0 : ∀ x, 0 ≤ Real.sqrt (f x) := fun _ => Real.sqrt_nonneg _
  have hs := integral_square_CS μ (fun x => Real.sqrt (f x)) (Real.sqrt C) hsM hs0
    (fun x => Real.sqrt_le_sqrt (hb x))
  simp only [Real.sq_sqrt (hf _)] at hs
  have hI : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf
  have hsI : 0 ≤ ∫ x, Real.sqrt (f x) ∂μ := integral_nonneg hs0
  have hT0 : 0 ≤ T := (by positivity : 0 ≤ μ.real Set.univ).trans hT
  apply (sq_le_sq₀ hsI (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg hT0 hI)]
  exact hs.trans (mul_le_mul_of_nonneg_right hT hI)

theorem integrated_self_charge (a b c R : X → ℝ) (δ T K : ℝ)
    (haM : Measurable a) (hbM : Measurable b) (hcM : Measurable c) (hRM : Measurable R)
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hc : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : ∀ x, R x = fullResidual (a x) (b x) (c x) δ)
    (hT : μ.real Set.univ ≤ T)
    (hK : (∫ x, |a x * b x - c x| ∂μ) ≤ K) :
    (∫ x, Real.sqrt (a x*b x)*R x ∂μ) ≤ T*Real.sqrt δ + 2*Real.sqrt (T*K) := by
  have hT0 : 0 ≤ T := (by positivity : 0 ≤ μ.real Set.univ).trans hT
  have hrBound (x : X) := fullResidual_bounds (a x) (b x) (c x) δ (ha x) (ha1 x)
    (hb x) (hb1 x) (hc x) (hc1 x) hδ hδ1
  have hAB (x : X) : 0 ≤ a x*b x ∧ a x*b x ≤ 1 := by
    refine ⟨mul_nonneg (ha x) (hb x),?_⟩
    nlinarith [mul_le_mul_of_nonneg_right (ha1 x) (hb x),hb1 x]
  have hres (x : X) : |a x*b x-c x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hAB x).1,hc1 x],by linarith [(hAB x).2,hc x]⟩
  have hresM : Measurable (fun x => |a x*b x-c x|) :=
      continuous_abs.measurable.comp ((haM.mul hbM).sub hcM)
  have hsM : Measurable (fun x => Real.sqrt |a x*b x-c x|) :=
      Real.continuous_sqrt.measurable.comp hresM
  have hsI : Integrable (fun x => Real.sqrt |a x*b x-c x|) μ :=
    realInt μ _ 1 hsM (fun x => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa using Real.sqrt_le_sqrt (hres x))
  have hleftI : Integrable (fun x => Real.sqrt (a x*b x)*R x) μ := by
    apply realInt μ _ 1 ((Real.continuous_sqrt.measurable.comp (haM.mul hbM)).mul hRM)
    intro x
    change |Real.sqrt (a x*b x)*R x| ≤ 1
    have h0 : 0 ≤ R x := by rw [hR]; exact (hrBound x).1
    have h1 : R x ≤ 1 := by rw [hR]; exact (hrBound x).2
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h0)]
    have h2 : Real.sqrt (a x*b x) ≤ 1 := by simpa using Real.sqrt_le_sqrt (hAB x).2
    nlinarith [mul_le_mul_of_nonneg_right h2 h0,h1]
  have hrightI : Integrable (fun x => 2*Real.sqrt |a x*b x-c x| + Real.sqrt δ) μ :=
    (hsI.const_mul _).add (integrable_const _)
  have hpoint (x : X) : Real.sqrt (a x*b x)*R x ≤
      2*Real.sqrt |a x*b x-c x|+Real.sqrt δ := by
    rw [hR]
    exact fullResidual_weighted (a x) (b x) (c x) δ (ha x) (ha1 x)
      (hb x) (hb1 x) (hc x) (hc1 x) hδ hδ1
  have hCS := integrated_sqrt_CS μ (fun x => |a x*b x-c x|) 1 T hresM
    (fun _ => abs_nonneg _) hres hT
  have hCS' : (∫ x, Real.sqrt |a x*b x-c x| ∂μ) ≤ Real.sqrt (T*K) :=
    hCS.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK hT0))
  calc
    _ ≤ ∫ x, 2*Real.sqrt |a x*b x-c x| + Real.sqrt δ ∂μ :=
      integral_mono hleftI hrightI hpoint
    _ = 2*(∫ x, Real.sqrt |a x*b x-c x| ∂μ) + μ.real Set.univ*Real.sqrt δ := by
      rw [integral_add (hsI.const_mul _)
          (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hT (Real.sqrt_nonneg δ)]

section Pair
variable {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
variable (ν : Measure Y) [IsFiniteMeasure ν]

/-- The integral of `R (x,y) * √(w x * w y)` over the product measure. -/
def novelty (R : Y × Y → ℝ) (w : Y → ℝ) : ℝ :=
  ∫ xy : Y × Y, R xy*Real.sqrt (w xy.1*w xy.2) ∂ν.prod ν

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem pairMass_bound (M : ℝ) (hM : ν.real Set.univ ≤ M) :
    (ν.prod ν).real Set.univ ≤ M^2 := by
  rw [← Set.univ_prod_univ, measureReal_prod_prod]
  have hn : 0 ≤ ν.real Set.univ := by positivity
  nlinarith [mul_le_mul hM hM hn (hn.trans hM)]

theorem pair_self_charge (a b c : Y × Y → ℝ) (δ M κ : ℝ)
    (haM : Continuous a) (hbM : Continuous b) (hcM : Continuous c)
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hc : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M)
    (hν : ν.real Set.univ ≤ M)
    (hκ : (∫ xy : Y × Y, |a xy * b xy - c xy| ∂ν.prod ν) ≤ M * κ) :
    (∫ xy : Y × Y, Real.sqrt (a xy*b xy)*fullResidual (a xy) (b xy) (c xy) δ ∂ν.prod ν)
      ≤ M^2*Real.sqrt δ + 2*M*Real.sqrt (M*κ) := by
  have h := integrated_self_charge (ν.prod ν) a b c
    (fun x => fullResidual (a x) (b x) (c x) δ) δ (M^2) (M*κ)
    haM.measurable hbM.measurable hcM.measurable
    (fullResidual_continuous a b c δ hδ haM hbM hcM).measurable
    ha ha1 hb hb1 hc hc1 hδ hδ1 (fun _ => rfl) (pairMass_bound ν M hν) hκ
  rw [Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM] at h
  linarith

section Relative
variable {τ : Type*} [Fintype τ]

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem root_geometric_concavity (p a b : τ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    (∑ t, p t*Real.sqrt (a t*b t)) ≤
      Real.sqrt ((∑ t, p t*a t)*(∑ t, p t*b t)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset τ)
    (fun t => Real.sqrt (p t*a t)) (fun t => Real.sqrt (p t*b t))
  have hLeft (t : τ) : Real.sqrt (p t*a t)*Real.sqrt (p t*b t) =
      p t*Real.sqrt (a t*b t) := by
    rw [← Real.sqrt_mul (mul_nonneg (hp t) (ha t))]
    rw [show (p t*a t)*(p t*b t) = (p t)^2*(a t*b t) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hp t)]
  simp only [hLeft,Real.sq_sqrt (mul_nonneg (hp _) (ha _)),
    Real.sq_sqrt (mul_nonneg (hp _) (hb _))] at hcs
  have h0 : 0 ≤ ∑ t, p t*Real.sqrt (a t*b t) :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (hp t) (Real.sqrt_nonneg _))
  have hA : 0 ≤ ∑ t, p t*a t := Finset.sum_nonneg (fun t _ => mul_nonneg (hp t) (ha t))
  have hB : 0 ≤ ∑ t, p t*b t := Finset.sum_nonneg (fun t _ => mul_nonneg (hp t) (hb t))
  apply (sq_le_sq₀ h0 (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg hA hB)]
  exact hcs

/-- The integral of `R (x,y) * a x * a y` over the product measure. -/
def rootNovelty (R : Y × Y → ℝ) (a : Y → ℝ) : ℝ :=
  ∫ xy : Y × Y, R xy*a xy.1*a xy.2 ∂ν.prod ν

/-- The value `b x` where `2 a x < b x`, and zero elsewhere. -/
def cutAbove (a b : Y → ℝ) (x : Y) : ℝ :=
  if 2*a x < b x then b x else 0

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem cutAbove_measurable (a b : Y → ℝ) (ham : Measurable a) (hbm : Measurable b) :
    Measurable (cutAbove a b) := by
  unfold cutAbove
  exact Measurable.ite (measurableSet_lt (measurable_const.mul ham) hbm) hbm measurable_const

omit [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem cutAbove_bounds (a b : Y → ℝ) (hb : ∀ x, 0 ≤ b x) (x : Y) :
    0 ≤ cutAbove a b x ∧ cutAbove a b x ≤ b x := by
  unfold cutAbove
  split_ifs
  · exact ⟨hb x,le_rfl⟩
  · exact ⟨le_rfl,hb x⟩

omit [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem relative_pair_point (R : ℝ) (a b : Y → ℝ)
    (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (x y : Y) :
    R*b x*b y ≤ 4*(R*a x*a y)+cutAbove a b x*b y+b x*cutAbove a b y := by
  have hcX := cutAbove_bounds a b hb x
  have hcY := cutAbove_bounds a b hb y
  by_cases hx : 2*a x < b x
  · rw [show cutAbove a b x = b x from ite_eq_left hx]
    nlinarith only [mul_nonneg (mul_nonneg hR (ha x)) (ha y),
      mul_nonneg (hb x) hcY.1, mul_nonneg (mul_nonneg (sub_nonneg.mpr hR1) (hb x)) (hb y)]
  · by_cases hy : 2*a y < b y
    · rw [show cutAbove a b y = b y from ite_eq_left hy]
      nlinarith only [mul_nonneg (mul_nonneg hR (ha x)) (ha y),
        mul_nonneg hcX.1 (hb y),mul_nonneg (mul_nonneg (sub_nonneg.mpr hR1) (hb x)) (hb y)]
    · have hh : b x*b y ≤ (2*a x)*(2*a y) :=
        mul_le_mul (le_of_not_gt hx) (le_of_not_gt hy) (hb y) (mul_nonneg (by norm_num) (ha x))
      have hm := mul_le_mul_of_nonneg_left hh hR
      nlinarith only [hm,mul_nonneg hcX.1 (hb y),mul_nonneg (hb x) hcY.1]

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem relative_novelty (R : Y × Y → ℝ) (a b : Y → ℝ) (M : ℝ)
    (hRM : Measurable R) (ham : Measurable a) (hbm : Measurable b)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hν : ν.real Set.univ ≤ M) :
    rootNovelty ν R b ≤ 4*rootNovelty ν R a + 2*M*(∫ x, cutAbove a b x ∂ν) := by
  let c := cutAbove a b
  have hcM : Measurable c := cutAbove_measurable a b ham hbm
  have hc0 : ∀ x, 0 ≤ c x := fun x => (cutAbove_bounds a b hb x).1
  have hc1 : ∀ x, c x ≤ 1 := fun x => (cutAbove_bounds a b hb x).2.trans (hb1 x)
  have hI (w : Y → ℝ) (hwm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
      Integrable (fun xy : Y × Y => R xy*w xy.1*w xy.2) (ν.prod ν) := by
    apply realInt (ν.prod ν) _ 1 ((hRM.mul (hwm.comp measurable_fst)).mul (hwm.comp measurable_snd))
    intro xy
    change |R xy*w xy.1*w xy.2| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hR xy) (hw _)) (hw _))]
    exact le_trans (mul_le_mul_of_nonneg_right
      (by
          nlinarith [mul_le_mul_of_nonneg_right (hR1 xy) (hw xy.1),hw1 xy.1] :
            R xy*w xy.1 ≤ 1) (hw xy.2)) (by simpa using hw1 xy.2)
  have hJ (w v : Y → ℝ) (hwm : Measurable w) (hvm : Measurable v)
      (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
      (hv : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1) :
      Integrable (fun xy : Y × Y => w xy.1*v xy.2) (ν.prod ν) := by
    apply realInt (ν.prod ν) _ 1 ((hwm.comp measurable_fst).mul (hvm.comp measurable_snd))
    intro xy
    change |w xy.1*v xy.2| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hw _) (hv _))]
    simpa using mul_le_mul (hw1 xy.1) (hv1 xy.2) (hv xy.2) (by norm_num : (0:ℝ) ≤ 1)
  have hI1 := (hI a ham ha ha1).const_mul (4:ℝ)
  have hI2 := hJ c b hcM hbm hc0 hc1 hb hb1
  have hI3 := hJ b c hbm hcM hb hb1 hc0 hc1
  have hcomp : rootNovelty ν R b ≤
      ∫ xy : Y × Y, (4*(R xy*a xy.1*a xy.2)+c xy.1*b xy.2)+b xy.1*c xy.2 ∂ν.prod ν := by
    unfold rootNovelty
    exact integral_mono (hI b hbm hb hb1) ((hI1.add hI2).add hI3)
      (fun xy => relative_pair_point (R xy) a b (hR xy) (hR1 xy) ha hb xy.1 xy.2)
  have he : (∫ xy : Y × Y, (4*(R xy*a xy.1*a xy.2)+c xy.1*b xy.2)+b xy.1*c xy.2 ∂ν.prod ν) =
      4*rootNovelty ν R a+(∫ x,c x ∂ν)*(∫ x,b x ∂ν)+(∫ x,b x ∂ν)*(∫ x,c x ∂ν) := by
    have h12 : (∫ xy : Y × Y, (4*(R xy*a xy.1*a xy.2)+c xy.1*b xy.2) ∂ν.prod ν) =
        (∫ xy : Y × Y, 4*(R xy*a xy.1*a xy.2) ∂ν.prod ν)+(∫ xy : Y × Y,c xy.1*b xy.2 ∂ν.prod ν) :=
      integral_add hI1 hI2
    have h123 : (∫ xy : Y × Y, (4*(R xy*a xy.1*a xy.2)+c xy.1*b xy.2)+b xy.1*c xy.2 ∂ν.prod ν) =
        (∫ xy : Y × Y, (4*(R xy*a xy.1*a xy.2)+c xy.1*b xy.2) ∂ν.prod ν)+(∫ xy : Y × Y,b xy.1*c
            xy.2 ∂ν.prod ν) :=
      integral_add (hI1.add hI2) hI3
    rw [h123,h12,integral_const_mul]
    unfold rootNovelty
    rw [integral_prod_mul c b,integral_prod_mul b c]
  rw [he] at hcomp
  have hBi : Integrable b ν :=
      realInt ν _ 1 hbm (fun x => by rw [abs_of_nonneg (hb x)]; exact hb1 x)
  have hB : (∫ x,b x ∂ν) ≤ M := calc
    _ ≤ ∫ _ : Y, (1:ℝ) ∂ν := integral_mono hBi (integrable_const _) hb1
    _ ≤ M := by simpa using hν
  have hC : 0 ≤ ∫ x,c x ∂ν := integral_nonneg hc0
  change rootNovelty ν R b ≤ 4*rootNovelty ν R a+2*M*(∫ x,c x ∂ν)
  nlinarith only [hcomp,mul_le_mul_of_nonneg_left hB hC]

/-- The gap between the quadratic mean and the arithmetic mean of `a` and `b`. -/
def rootGap (a b : ℝ) : ℝ := Real.sqrt ((a^2+b^2)/2)-(a+b)/2

omit [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem gap_cut_point (a b : Y → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (x : Y) :
    cutAbove a b x / 25 ≤ rootGap (a x) (b x) := by
  by_cases h : 2*a x < b x
  · rw [show cutAbove a b x = b x from ite_eq_left h]
    exact sqrt_jensen_pair_gap (a x) (b x) (ha x) (hb x) (by linarith)
  · rw [show cutAbove a b x = 0 from ite_eq_right h,zero_div]
    exact sqrt_jensen_pair_nonneg (a x) (b x) (ha x) (hb x)

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem integrated_relative_gap (R : Y × Y → ℝ) (a b : Y → ℝ) (M : ℝ)
    (hRM : Measurable R) (ham : Measurable a) (hbm : Measurable b)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hself : rootNovelty ν R a ≤ 1 / 10000)
    (hnew : 1 / 200 ≤ rootNovelty ν R b) :
    1/(12500*M) ≤ ∫ x, rootGap (a x) (b x) ∂ν := by
  let c := cutAbove a b
  have hrel := relative_novelty ν R a b M hRM ham hbm hR hR1 ha ha1 hb hb1 hν
  have hcharge : 1/(500*M) ≤ ∫ x,c x ∂ν := by
    apply (div_le_iff₀ (by positivity)).2
    change 1 ≤ (∫ x,cutAbove a b x ∂ν)*(500*M)
    linarith only [hrel,hself,hnew]
  have hcM : Measurable c := cutAbove_measurable a b ham hbm
  have hcI : Integrable (fun x => c x/25) ν := by
    apply realInt ν _ 1 (hcM.div_const _)
    intro x
    have h0 : 0 ≤ c x := (cutAbove_bounds a b hb x).1
    have h1 : c x ≤ 1 := (cutAbove_bounds a b hb x).2.trans (hb1 x)
    rw [abs_of_nonneg (div_nonneg h0 (by norm_num))]
    linarith
  have hgM : Measurable (fun x => rootGap (a x) (b x)) := by
    unfold rootGap
    exact (Real.continuous_sqrt.measurable.comp
        (((ham.pow_const 2).add (hbm.pow_const 2)).div_const 2)).sub
      ((ham.add hbm).div_const 2)
  have hgI : Integrable (fun x => rootGap (a x) (b x)) ν := by
    apply realInt ν _ 1 hgM
    intro x
    have hg0 := sqrt_jensen_pair_nonneg (a x) (b x) (ha x) (hb x)
    unfold rootGap
    rw [abs_of_nonneg hg0]
    have hn : (a x)^2 ≤ 1 := by nlinarith [ha x,ha1 x]
    have hm : (b x)^2 ≤ 1 := by nlinarith [hb x,hb1 x]
    have hs : Real.sqrt (((a x)^2+(b x)^2)/2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show ((a x)^2+(b x)^2)/2 ≤ 1 by linarith)
    linarith [ha x,hb x]
  have hgap := integral_mono hcI hgI (gap_cut_point a b ha hb)
  have he : (∫ x, c x/25 ∂ν) = (∫ x,c x ∂ν)/25 := by
    simp [div_eq_mul_inv,integral_mul_const]
  change (∫ x,c x/25 ∂ν) ≤ _ at hgap
  rw [he] at hgap
  have hscaled := div_le_div_of_nonneg_right hcharge (by norm_num : (0:ℝ) ≤ 25)
  apply le_trans _ (hscaled.trans hgap)
  apply le_of_eq
  field_simp; norm_num

/-- The `p`-weighted average of the masks `w t` at `x`. -/
def avgMask (p : τ → ℝ) (w : τ → Y → ℝ) (x : Y) : ℝ := ∑ t, p t*w t x

omit [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem avgMask_bounds (p : τ → ℝ) (w : τ → Y → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) (x : Y) :
    0 ≤ avgMask p w x ∧ avgMask p w x ≤ 1 := by
  unfold avgMask
  refine ⟨Finset.sum_nonneg (fun t _ => mul_nonneg (hp t) (hw t x)),?_⟩
  rw [← hp1]
  exact Finset.sum_le_sum (fun t _ => by
    simpa using mul_le_mul_of_nonneg_left (hw1 t x) (hp t))

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem avgMask_measurable (p : τ → ℝ) (w : τ → Y → ℝ)
    (hwm : ∀ t, Measurable (w t)) : Measurable (avgMask p w) := by
  unfold avgMask
  exact Finset.measurable_sum _ (fun t _ => measurable_const.mul (hwm t))

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem novelty_concave (R : Y × Y → ℝ) (p : τ → ℝ) (w : τ → Y → ℝ)
    (hRM : Measurable R) (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) :
    (∑ t, p t * novelty ν R (w t)) ≤ novelty ν R (avgMask p w) := by
  have hInt (z : Y → ℝ) (hzm : Measurable z) (hz : ∀ x, 0 ≤ z x)
      (hz1 : ∀ x, z x ≤ 1) :
      Integrable (fun xy : Y × Y => R xy*Real.sqrt (z xy.1*z xy.2)) (ν.prod ν) := by
    apply realInt (ν.prod ν) _ 1 (hRM.mul (Real.continuous_sqrt.measurable.comp
      ((hzm.comp measurable_fst).mul (hzm.comp measurable_snd))))
    intro xy
    change |R xy*Real.sqrt (z xy.1*z xy.2)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hR xy) (Real.sqrt_nonneg _))]
    have hzP : z xy.1*z xy.2 ≤ 1 := by
      simpa using (mul_le_mul (hz1 xy.1) (hz1 xy.2) (hz xy.2) (by norm_num : (0:ℝ) ≤ 1))
    have hs : Real.sqrt (z xy.1*z xy.2) ≤ 1 := by simpa using Real.sqrt_le_sqrt hzP
    simpa using mul_le_mul (hR1 xy) hs (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hsumI : Integrable (fun xy : Y × Y =>
      ∑ t, p t*(R xy*Real.sqrt (w t xy.1*w t xy.2))) (ν.prod ν) :=
    integrable_finsetSum _ (fun t _ => (hInt (w t) (hwm t) (hw t) (hw1 t)).const_mul _)
  have hmeanI := hInt (avgMask p w) (avgMask_measurable p w hwm)
    (fun x => (avgMask_bounds p w hp hp1 hw hw1 x).1)
    (fun x => (avgMask_bounds p w hp hp1 hw hw1 x).2)
  have hpoint (xy : Y × Y) :
      (∑ t, p t*(R xy*Real.sqrt (w t xy.1*w t xy.2))) ≤
        R xy*Real.sqrt (avgMask p w xy.1*avgMask p w xy.2) := by
    have hc := root_geometric_concavity p (fun t => w t xy.1) (fun t => w t xy.2) hp
      (fun t => hw t xy.1) (fun t => hw t xy.2)
    calc
      _ = R xy * ∑ t, p t*Real.sqrt (w t xy.1*w t xy.2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (hR xy)
  have h := integral_mono hsumI hmeanI hpoint
  unfold novelty
  rw [integral_finsetSum _ (fun t _ => (hInt (w t) (hwm t) (hw t) (hw1 t)).const_mul _)] at h
  simpa only [integral_const_mul] using h

/-- The integral of the square root of `w` with respect to `ν`. -/
def potential (w : Y → ℝ) : ℝ := ∫ x, Real.sqrt (w x) ∂ν

omit [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem pair_jensen_point (p : τ → ℝ) (w : τ → Y → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (x : Y) :
    (∑ st : τ × τ, p st.1*p st.2 *
        rootGap (Real.sqrt (w st.1 x)) (Real.sqrt (w st.2 x))) ≤
      Real.sqrt (avgMask p w x) - ∑ t, p t*Real.sqrt (w t x) := by
  let q : τ × τ → ℝ := fun st => p st.1*p st.2
  let Z : τ × τ → ℝ := fun st => (w st.1 x+w st.2 x)/2
  have hq : ∀ st, 0 ≤ q st := fun st => mul_nonneg (hp _) (hp _)
  have hq1 : ∑ st, q st = 1 := by
    simp only [q,Fintype.sum_prod_type,← Finset.mul_sum,hp1,mul_one]
  have hZ : ∀ st, 0 ≤ Z st := fun st => div_nonneg (add_nonneg (hw _ _) (hw _ _)) (by norm_num)
  have hmean : ∀ f : τ → ℝ,
      (∑ st : τ × τ, q st * ((f st.1 + f st.2)/2)) = ∑ t, p t*f t := by
    intro f
    have he : (∑ st : τ × τ, q st * ((f st.1+f st.2)/2)) =
        ((∑ st : τ × τ, q st*f st.1) + (∑ st : τ × τ, q st*f st.2))/2 := by
      rw [← Finset.sum_add_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro st _
      ring
    rw [he]
    have h1 : (∑ st : τ × τ, q st*f st.1) = ∑ t, p t*f t := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [q,show ∀ b : τ, p a*p b*f a = (p a*f a)*p b from fun _ => by ring]
      rw [← Finset.mul_sum,hp1,mul_one]
    have h2 : (∑ st : τ × τ, q st*f st.2) = ∑ t, p t*f t := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [q,show ∀ a : τ, p a*p b*f b = (p b*f b)*p a from fun _ => by ring]
      rw [← Finset.mul_sum,hp1,mul_one]
    rw [h1,h2]
    ring
  have hJ := WeakVarianceCore.avgRoot_le_sqrt q Z hq hq1 hZ
  unfold WeakVarianceCore.avgRoot WeakVarianceCore.avgValue at hJ
  change (∑ st : τ × τ, q st*Real.sqrt (Z st)) ≤ Real.sqrt
      (∑ st : τ × τ, q st*((w st.1 x+w st.2 x)/2)) at hJ
  rw [hmean (fun t => w t x)] at hJ
  change _ ≤ Real.sqrt (avgMask p w x) at hJ
  change (∑ st : τ × τ, q st*rootGap (Real.sqrt (w st.1 x)) (Real.sqrt (w st.2 x))) ≤ _
  unfold rootGap
  simp only [Real.sq_sqrt (hw _ _),mul_sub,Finset.sum_sub_distrib]
  rw [hmean (fun t => Real.sqrt (w t x))]
  exact sub_le_sub_right hJ _

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem potential_pair_jensen (p : τ → ℝ) (w : τ → Y → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) :
    (∑ st : τ × τ, p st.1*p st.2 * ∫ x,
      rootGap (Real.sqrt (w st.1 x)) (Real.sqrt (w st.2 x)) ∂ν) ≤
      potential ν (avgMask p w) - ∑ t, p t*potential ν (w t) := by
  have hSqI (z : Y → ℝ) (hzm : Measurable z) (hz1 : ∀ x, z x ≤ 1) :
      Integrable (fun x => Real.sqrt (z x)) ν := by
    apply realInt ν _ 1 (Real.continuous_sqrt.measurable.comp hzm)
    intro x
    change |Real.sqrt (z x)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (hz1 x)
  have hGapI (st : τ × τ) :
      Integrable (fun x => rootGap (Real.sqrt (w st.1 x)) (Real.sqrt (w st.2 x))) ν := by
    have he : (fun x => rootGap (Real.sqrt (w st.1 x)) (Real.sqrt (w st.2 x))) =
        fun x => Real.sqrt ((w st.1 x+w st.2 x)/2) -
          (Real.sqrt (w st.1 x)+Real.sqrt (w st.2 x))/2 := by
      funext x
      unfold rootGap
      rw [Real.sq_sqrt (hw _ _),Real.sq_sqrt (hw _ _)]
    rw [he]
    have hM : Measurable (fun x => (w st.1 x+w st.2 x)/2) :=
      ((hwm st.1).add (hwm st.2)).div_const 2
    have hB (x : Y) : (w st.1 x+w st.2 x)/2 ≤ 1 := by linarith [hw1 st.1 x,hw1 st.2 x]
    exact (hSqI _ hM hB).sub (((hSqI _ (hwm st.1) (hw1 st.1)).add
      (hSqI _ (hwm st.2) (hw1 st.2))).div_const _)
  have hI1 : Integrable (fun x => ∑ st : τ × τ, p st.1*p st.2 *
      rootGap (Real.sqrt (w st.1 x)) (Real.sqrt (w st.2 x))) ν :=
    integrable_finsetSum _ (fun st _ => (hGapI st).const_mul _)
  have hI2 : Integrable (fun x => Real.sqrt (avgMask p w x) - ∑ t,p t*Real.sqrt (w t x)) ν :=
    (hSqI _ (avgMask_measurable p w hwm)
      (fun x => (avgMask_bounds p w hp hp1 hw hw1 x).2)).sub
      (integrable_finsetSum _ (fun t _ => (hSqI _ (hwm t) (hw1 t)).const_mul _))
  have h := integral_mono hI1 hI2 (pair_jensen_point p w hp hp1 hw)
  have he : (∫ x, Real.sqrt (avgMask p w x) - ∑ t,p t*Real.sqrt (w t x) ∂ν) =
      potential ν (avgMask p w)-∑ t,p t*potential ν (w t) := by
    unfold potential
    rw [integral_sub (hSqI _ (avgMask_measurable p w hwm)
      (fun x => (avgMask_bounds p w hp hp1 hw hw1 x).2))
      (integrable_finsetSum _ (fun t _ => (hSqI _ (hwm t) (hw1 t)).const_mul _))]
    rw [integral_finsetSum _ (fun t _ => (hSqI _ (hwm t) (hw1 t)).const_mul _)]
    simp only [integral_const_mul]
  rw [he,integral_finsetSum _ (fun st _ => (hGapI st).const_mul _)] at h
  simpa only [integral_const_mul] using h

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem level_promotion (p : τ → ℝ) (w : τ → Y → ℝ) (M : ℝ)
    (hM : 0 < M) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hdiag : ∑ t, p t ^ 2 ≤ 1 / 20)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hgap : ∀ i j, i ≠ j → 1 / (12500 * M) ≤
      ∫ x, rootGap (Real.sqrt (w i x)) (Real.sqrt (w j x)) ∂ν) :
    1/(20000*M) ≤ potential ν (avgMask p w)-∑ t,p t*potential ν (w t) := by
  classical
  let q : τ × τ → ℝ := fun st => p st.1*p st.2
  let c : ℝ := 1/(12500*M)
  let G : τ × τ → ℝ := fun st =>
    ∫ x, rootGap (Real.sqrt (w st.1 x)) (Real.sqrt (w st.2 x)) ∂ν
  have hq : ∀ st, 0 ≤ q st := fun st => mul_nonneg (hp _) (hp _)
  have hq1 : ∑ st, q st = 1 := by
    simp only [q,Fintype.sum_prod_type,← Finset.mul_sum,hp1,mul_one]
  have hG (st : τ × τ) : 0 ≤ G st :=
    integral_nonneg (fun x => sqrt_jensen_pair_nonneg _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hpoint (st : τ × τ) :
      (if st.1=st.2 then 0 else q st*c) ≤ q st*G st := by
    split_ifs with hs
    · exact mul_nonneg (hq st) (hG st)
    · exact mul_le_mul_of_nonneg_left (hgap st.1 st.2 hs) (hq st)
  have hsum : (∑ st : τ × τ, if st.1=st.2 then 0 else q st*c) ≤ ∑ st,q st*G st :=
    Finset.sum_le_sum (fun st _ => hpoint st)
  have hmass : (∑ st : τ × τ, if st.1=st.2 then q st else 0)=∑ t,p t^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [q,pow_two]
  have hcomp : (∑ st : τ × τ, if st.1=st.2 then 0 else q st) =
      1-∑ t,p t^2 := by
    rw [← hq1,← hmass,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro st _
    split_ifs <;> ring
  have he : (∑ st : τ × τ, if st.1=st.2 then 0 else q st*c) =
      (1-∑ t,p t^2)*c := by
    rw [← hcomp,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro st _
    split_ifs <;> ring
  rw [he] at hsum
  have hJ := potential_pair_jensen ν p w hp hp1 hwm hw hw1
  change (∑ st,q st*G st) ≤ _ at hJ
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hb := mul_le_mul_of_nonneg_right (show (19/20:ℝ) ≤ 1-∑ t,p t^2 by linarith) hc0
  have hconst : 1/(20000*M) ≤ (19/20:ℝ)*c := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity)).2
    field_simp; norm_num
  exact hconst.trans (hb.trans (hsum.trans hJ))

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem level_promotion_from_novelty [LinearOrder τ] (p : τ → ℝ) (w : τ → Y → ℝ)
    (R : τ → Y × Y → ℝ) (M : ℝ) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hdiag : ∑ t, p t ^ 2 ≤ 1 / 20)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hRm : ∀ t, Measurable (R t)) (hR : ∀ t xy, 0 ≤ R t xy) (hR1 : ∀ t xy, R t xy ≤ 1)
    (hself : ∀ t, rootNovelty ν (R t) (fun x => Real.sqrt (w t x)) ≤ 1 / 10000)
    (hnew : ∀ i j, i < j → 1 / 200 ≤ rootNovelty ν (R i) (fun x => Real.sqrt (w j x))) :
    1/(20000*M) ≤ potential ν (avgMask p w)-∑ t,p t*potential ν (w t) := by
  apply level_promotion ν p w M hM hp hp1 hdiag hwm hw hw1
  have hPair (i j : τ) (hij : i<j) :
      1/(12500*M) ≤ ∫ x, rootGap (Real.sqrt (w i x)) (Real.sqrt (w j x)) ∂ν :=
    integrated_relative_gap ν (R i) (fun x => Real.sqrt (w i x)) (fun x => Real.sqrt (w j x)) M
      (hRm i) (Real.continuous_sqrt.measurable.comp (hwm i))
      (Real.continuous_sqrt.measurable.comp (hwm j)) (hR i) (hR1 i)
      (fun _ => Real.sqrt_nonneg _) (fun x => by simpa using Real.sqrt_le_sqrt (hw1 i x))
      (fun _ => Real.sqrt_nonneg _) (fun x => by simpa using Real.sqrt_le_sqrt (hw1 j x))
      hM hν (hself i) (hnew i j hij)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hPair i j h
  · have he : (fun x => rootGap (Real.sqrt (w i x)) (Real.sqrt (w j x))) =
        fun x => rootGap (Real.sqrt (w j x)) (Real.sqrt (w i x)) := by
      funext x
      unfold rootGap
      rw [add_comm ((Real.sqrt (w i x))^2),add_comm (Real.sqrt (w i x))]
    rw [he]
    exact hPair j i h

omit [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem uniform_probability_20 (hN : 20 ≤ Fintype.card τ) :
    let p : τ → ℝ := fun _ => 1/(Fintype.card τ:ℝ)
    (∀ t, 0 ≤ p t) ∧ (∑ t,p t=1) ∧ (∑ t,p t^2≤1/20) := by
  dsimp
  have hN' : 20 ≤ (Fintype.card τ:ℝ) := by exact_mod_cast hN
  have hNp : 0 < (Fintype.card τ:ℝ) := by linarith
  refine ⟨fun _ => by positivity,?_,?_⟩
  · simp [Finset.sum_const,nsmul_eq_mul,ne_of_gt hNp]
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    calc
      (Fintype.card τ:ℝ)*(1/(Fintype.card τ:ℝ))^2 = 1/(Fintype.card τ:ℝ) := by
        field_simp
      _ ≤ 1/20 := (one_div_le_one_div_of_le (by norm_num) hN')

end Relative
end Pair
section Spectral
open FourierMeasureTransfer WeakVarianceCore WeakMeasureCore
variable {τ : Type*} [Fintype τ]
variable (ν νb : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure νb]

omit [IsFiniteMeasure νb] in
theorem real_mask_residual_bound (p : τ → ℝ) (s : τ → ℝ) (w : ℝ → ℝ)
    (κ M : ℝ) (hκ : 0 ≤ κ)
    (hν : ν.real Set.univ ≤ M) (hνb : νb ≤ ν)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hwm : Continuous w)
    (heq : ∀ x, witnessMean p s x = (w x : ℂ))
    (hweak : mweak ν p (fun t => χ (s t)) (κ ^ 2)) :
    (∫ xy : ℝ × ℝ, |w xy.1*w xy.2-w (xy.1-xy.2)| ∂νb.prod νb) ≤ M*κ := by
  have h := witness_covariance_bound ν p s κ M hκ hν hp hp1 hweak
  simp only [heq,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at h
  have hM : Measurable (fun xy : ℝ × ℝ => |w xy.1*w xy.2-w (xy.1-xy.2)|) :=
    continuous_abs.measurable.comp
      (((hwm.measurable.comp measurable_fst).mul (hwm.measurable.comp measurable_snd)).sub
        (hwm.measurable.comp (measurable_fst.sub measurable_snd)))
  have hI : Integrable (fun xy : ℝ × ℝ => |w xy.1*w xy.2-w (xy.1-xy.2)|) (ν.prod ν) := by
    apply realInt (ν.prod ν) _ 1 hM
    intro xy
    rw [abs_abs]
    apply abs_le.mpr
    have h0 : 0 ≤ w xy.1*w xy.2 := mul_nonneg (hw _) (hw _)
    have h1 : w xy.1*w xy.2 ≤ 1 := by
      simpa using mul_le_mul (hw1 xy.1) (hw1 xy.2) (hw xy.2) (by norm_num : (0:ℝ) ≤ 1)
    exact ⟨by linarith [hw1 (xy.1-xy.2)], by linarith [hw (xy.1-xy.2)]⟩
  exact (integral_mono_measure (Measure.prod_mono hνb hνb)
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) hI).trans h

theorem exact_spectral_self_charge (p : τ → ℝ) (s : τ → ℝ) (w : ℝ → ℝ) (δ κ M : ℝ)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hν : ν.real Set.univ ≤ M) (hνb : νb ≤ ν)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwm : Continuous w)
    (heq : ∀ x, witnessMean p s x = (w x : ℂ))
    (hweak : mweak ν p (fun t => χ (s t)) (κ ^ 2)) :
    rootNovelty νb (fun xy => fullResidual (w xy.1) (w xy.2) (w (xy.1-xy.2)) δ)
      (fun x => Real.sqrt (w x)) ≤ M^2*Real.sqrt δ+2*M*Real.sqrt (M*κ) := by
  have hm : νb.real Set.univ≤M := (ENNReal.toReal_mono (by finiteness) (hνb Set.univ)).trans hν
  have hr := real_mask_residual_bound ν νb p s w κ M hκ hν hνb hp hp1 hw hw1 hwm heq hweak
  have h := pair_self_charge νb (fun xy => w xy.1) (fun xy => w xy.2)
    (fun xy => w (xy.1-xy.2)) δ M κ (hwm.comp continuous_fst) (hwm.comp continuous_snd)
    (hwm.comp (continuous_fst.sub continuous_snd)) (fun _ => hw _) (fun _ => hw1 _)
    (fun _ => hw _) (fun _ => hw1 _) (fun _ => hw _) (fun _ => hw1 _)
    hδ hδ1 hM hm hr
  unfold rootNovelty
  have he : (fun xy : ℝ × ℝ => fullResidual (w xy.1) (w xy.2) (w (xy.1-xy.2)) δ *
      Real.sqrt (w xy.1) * Real.sqrt (w xy.2)) =
      fun xy => Real.sqrt (w xy.1*w xy.2)*fullResidual (w xy.1) (w xy.2) (w (xy.1-xy.2)) δ := by
    funext xy
    rw [Real.sqrt_mul (hw _)]
    ring
  rw [he]
  exact h

end Spectral
end FourierMeasureSelfCharge


end
end FourierBank
