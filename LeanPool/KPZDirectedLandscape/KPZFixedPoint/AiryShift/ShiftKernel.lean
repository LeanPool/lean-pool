/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.OneSidedKernel
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.InitialGaussian
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.HeightProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Splitting the initial increment out of the reflected root grid. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private noncomputable def shiftLabel {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ) :
    Fin (k + 1) ≃ (packedReflectionWedge h c).sites := by
  classical
  let f (i : Fin (k + 1)) : (packedReflectionWedge h c).sites :=
    ⟨c - h.time i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply h.time_strictMono.injective
    have he := congrArg Subtype.val hij
    change c - h.time i = c - h.time j at he
    linarith
  · intro x
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i, Subtype.ext hi⟩

private theorem shiftLabel_val {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (i : Fin (k + 1)) : (shiftLabel h c i).val = c - h.time i := rfl

private theorem shiftLabel_height {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (i : Fin (k + 1)) :
    (packedReflectionWedge h c).height (shiftLabel h c i) = h.height i := by
  classical
  change (∑ j, if c - h.time j = c - h.time i then h.height j else 0) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun he => hj (h.time_strictMono.injective (by linarith)))]
  · simp

private theorem shiftLabel_nonpos {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (hc : c ≤ h.time 0) (i : Fin (k + 1)) : (shiftLabel h c i).val ≤ 0 :=
  sub_nonpos.mpr (hc.trans (h.time_strictMono.monotone (Fin.zero_le i)))

private theorem shiftLabel_abs {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (hc : c ≤ h.time 0) (i : Fin (k + 1)) : |(shiftLabel h c i).val| = h.time i - c := by
  rw [abs_of_nonpos (shiftLabel_nonpos h c hc i), shiftLabel_val]
  ring

private theorem shiftVariance_zero {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (hc : c ≤ h.time 0) :
    gridIncrementVariance (packedReflectionWedge h c).sites (shiftLabel h c 0) =
      Real.toNNReal (2 * (h.time 0 - c)) := by
  classical
  unfold gridIncrementVariance
  have he : ((packedReflectionWedge h c).sites.filter fun y =>
      0 < (shiftLabel h c 0).val * y ∧ |y| < |(shiftLabel h c 0).val|) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyS, _, hlt⟩ := Finset.mem_filter.mp hy
    obtain ⟨j, hj⟩ := (shiftLabel h c).surjective ⟨y, hyS⟩
    have hj' : (shiftLabel h c j).val = y := congrArg Subtype.val hj
    rw [← hj', shiftLabel_abs h c hc, shiftLabel_abs h c hc,
      sub_lt_sub_iff_right] at hlt
    exact (not_lt_of_ge (h.time_strictMono.monotone (Fin.zero_le j))) hlt
  let S := insert (0 : ℝ) (((packedReflectionWedge h c).sites.filter fun y =>
    0 < (shiftLabel h c 0).val * y ∧ |y| < |(shiftLabel h c 0).val|).image abs)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hmax : S.max' hS = 0 := by
    have hsingle : S = {0} := by simp [S, he]
    apply le_antisymm
    · apply Finset.max'_le
      simpa only [hsingle, Finset.mem_singleton] using fun x (hx : x = (0 : ℝ)) => hx.le
    · apply Finset.le_max'
      simp only [hsingle, Finset.mem_singleton]
  change Real.toNNReal (2 * (|(shiftLabel h c 0).val| - S.max' hS)) = _
  rw [hmax, sub_zero, shiftLabel_abs h c hc]

private theorem shiftVariance_succ {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (hc : c ≤ h.time 0) (i : Fin k) :
    gridIncrementVariance (packedReflectionWedge h c).sites (shiftLabel h c i.succ) =
      Real.toNNReal (2 * (h.time i.succ - h.time i.castSucc)) := by
  classical
  unfold gridIncrementVariance
  let S := insert (0 : ℝ) (((packedReflectionWedge h c).sites.filter fun y =>
    0 < (shiftLabel h c i.succ).val * y ∧ |y| < |(shiftLabel h c i.succ).val|).image abs)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hx : S.max' hS = h.time i.castSucc - c := by
    have hn : c ≤ h.time i.castSucc :=
      hc.trans (h.time_strictMono.monotone (Fin.zero_le _))
    apply le_antisymm
    · apply Finset.max'_le
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact sub_nonneg.mpr hn
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hyS, _, hyi⟩ := Finset.mem_filter.mp hy
      obtain ⟨j, hj⟩ := (shiftLabel h c).surjective ⟨y, hyS⟩
      have hj' : (shiftLabel h c j).val = y := congrArg Subtype.val hj
      rw [← hj', shiftLabel_abs h c hc, shiftLabel_abs h c hc, sub_lt_sub_iff_right,
        h.time_strictMono.lt_iff_lt] at hyi
      have hji : j ≤ i.castSucc := by
        change j.val ≤ i.val
        exact Nat.le_of_lt_succ hyi
      rw [← hj', shiftLabel_abs h c hc]
      exact sub_le_sub_right (h.time_strictMono.monotone hji) _
    · apply Finset.le_max'
      rcases hn.eq_or_lt with he | hp
      · rw [← he, sub_self]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [← shiftLabel_abs h c hc]
        apply Finset.mem_image.mpr
        refine ⟨_, Finset.mem_filter.mpr ⟨(shiftLabel h c i.castSucc).property, ?_, ?_⟩, rfl⟩
        · rw [shiftLabel_val, shiftLabel_val]
          exact mul_pos_of_neg_of_neg
            (sub_neg.mpr (hp.trans (h.time_strictMono Fin.castSucc_lt_succ)))
            (sub_neg.mpr hp)
        · rw [shiftLabel_abs h c hc, shiftLabel_abs h c hc, sub_lt_sub_iff_right]
          exact h.time_strictMono Fin.castSucc_lt_succ
  change Real.toNNReal (2 * (|(shiftLabel h c i.succ).val| - S.max' hS)) = _
  rw [hx, shiftLabel_abs h c hc]
  congr 1
  ring

private theorem shiftBrownian {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (hc : c ≤ h.time 0) (w : (packedReflectionWedge h c).sites → ℝ) (i : Fin (k + 1)) :
    gridBrownian (packedReflectionWedge h c).sites w (shiftLabel h c i) =
      (if c < h.time 0 then w (shiftLabel h c 0) else 0) +
      ∑ j : Fin k, if j.succ ≤ i then w (shiftLabel h c j.succ) else 0 := by
  classical
  let e := shiftLabel h c
  unfold gridBrownian
  rw [← e.sum_comp, Fin.sum_univ_succ]
  have hgate (j : Fin (k + 1)) :
      (0 < (e i).val * (e j).val ∧ |(e j).val| ≤ |(e i).val|) ↔
        c < h.time j ∧ j ≤ i := by
    rw [shiftLabel_abs h c hc, shiftLabel_abs h c hc, sub_le_sub_iff_right,
      h.time_strictMono.le_iff_le]
    constructor
    · rintro ⟨hp, hj⟩
      refine ⟨?_, hj⟩
      by_contra! hnj
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (shiftLabel_nonpos h c hc i)
        (sub_nonneg.mpr hnj))) hp
    · rintro ⟨hp, hj⟩
      exact ⟨mul_pos_of_neg_of_neg
        (sub_neg.mpr (hp.trans_le (h.time_strictMono.monotone hj))) (sub_neg.mpr hp), hj⟩
  change (if 0 < (e i).val * (e 0).val ∧ |(e 0).val| ≤ |(e i).val| then _ else _) +
    (∑ j : Fin k, if 0 < (e i).val * (e j.succ).val ∧
      |(e j.succ).val| ≤ |(e i).val| then _ else _) = _
  simp only [hgate, Fin.zero_le, and_true]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [hc.trans_lt (h.time_strictMono (Fin.succ_pos j)), true_and, e]

private noncomputable def shiftTailLaw {k : ℕ} (h : TASEP.PackedWedge k) :
    Measure (Fin k → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (Real.toNNReal (2 * (h.time i.succ - h.time i.castSucc)))

private noncomputable def shiftGridEquiv {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ) :
    ((packedReflectionWedge h c).sites → ℝ) ≃ᵐ (ℝ × (Fin k → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (shiftLabel h c)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)

private instance shiftTailLaw_probability {k : ℕ} (h : TASEP.PackedWedge k) :
    IsProbabilityMeasure (shiftTailLaw h) := by
  unfold shiftTailLaw
  infer_instance

private theorem shiftGridEquiv_preserving {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (hc : c ≤ h.time 0) :
    MeasurePreserving (shiftGridEquiv h c) (gridGaussian (packedReflectionWedge h c).sites)
      ((gaussianReal 0 (Real.toNNReal (2 * (h.time 0 - c)))).prod (shiftTailLaw h)) := by
  let μ (i : (packedReflectionWedge h c).sites) :=
    gaussianReal 0 (gridIncrementVariance (packedReflectionWedge h c).sites i)
  have hp := measurePreserving_piCongrLeft (α := fun _ => ℝ) μ (shiftLabel h c)
  have hq := measurePreserving_piFinSuccAbove (fun i => μ (shiftLabel h c i)) 0
  simpa only [shiftGridEquiv, MeasurableEquiv.coe_trans, gridGaussian, μ, Fin.succAbove_zero,
    shiftVariance_zero h c hc, shiftVariance_succ h c hc, shiftTailLaw] using
      hq.comp (hp.symm (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (shiftLabel h c)))

private theorem shiftGridEquiv_apply {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (w : (packedReflectionWedge h c).sites → ℝ) :
    shiftGridEquiv h c w = (w (shiftLabel h c 0), fun j => w (shiftLabel h c j.succ)) := by
  rfl

private theorem shiftHeight {k : ℕ} (h : TASEP.PackedWedge k) (ha : 0 < h.time 0)
    (s : ℝ) (w : Fin k → ℝ) (i : Fin (k + 1)) :
    gridBrownian (packedReflectionWedge h 0).sites ((shiftGridEquiv h 0).symm (s, w))
        (shiftLabel h 0 i) =
      s + gridBrownian (packedReflectionWedge h (h.time 0)).sites
        ((shiftGridEquiv h (h.time 0)).symm (0, w)) (shiftLabel h (h.time 0) i) := by
  have hd := (shiftGridEquiv h 0).apply_symm_apply (s, w)
  have hc := (shiftGridEquiv h (h.time 0)).apply_symm_apply (0, w)
  rw [shiftGridEquiv_apply] at hd hc
  have hd₀ := congrArg Prod.fst hd
  have hd₁ := congrFun (congrArg Prod.snd hd)
  have hc₁ := congrFun (congrArg Prod.snd hc)
  dsimp only at hd₀ hd₁ hc₁
  simp only [shiftBrownian h 0 ha.le, shiftBrownian h (h.time 0) le_rfl, ite_eq_left ha,
    lt_irrefl, ite_false, zero_add]
  simp only [hd₀, hd₁, hc₁]

private theorem shiftHitIntegrand {k : ℕ} (h : TASEP.PackedWedge k)
    (ha : 0 < h.time 0) (r : TASEP.Positive) (x z v s : ℝ) (w : Fin k → ℝ)
    (i : Fin (k + 1)) :
    hittingAiryIntegrand (packedReflectionWedge h 0) true r x z v (shiftLabel h 0 i)
        ((shiftGridEquiv h 0).symm (s, w)) =
      hittingAiryIntegrand (packedReflectionWedge h (h.time 0)) true r (x - h.time 0)
        (z + s) v (shiftLabel h (h.time 0) i) ((shiftGridEquiv h (h.time 0)).symm (0, w)) := by
  classical
  have ht (c : ℝ) (j : Fin (k + 1)) :
      sideDistance true (shiftLabel h c j) = h.time j - c := by
    simp [sideDistance, shiftLabel_val]
  have hdist (c : ℝ) (hc : c ≤ h.time 0) (j : Fin (k + 1)) :
      0 ≤ h.time j - c := sub_nonneg.mpr (hc.trans (h.time_strictMono.monotone (Fin.zero_le j)))
  rw [mqrHittingAiryIntegrand_if, mqrHittingAiryIntegrand_if]
  unfold mqrHitAt
  rw [(shiftLabel h 0).symm.forall_congr_left, (shiftLabel h (h.time 0)).symm.forall_congr_left]
  simp only [Equiv.symm_symm]
  simp only [ht, hdist 0 ha.le, hdist (h.time 0) le_rfl, true_and, true_implies,
    shiftLabel_height, shiftHeight h ha, ← add_assoc, sub_lt_sub_iff_right]
  congr 2
  ring

private theorem shiftHittingKernel {k : ℕ} (h : TASEP.PackedWedge k) (ha : 0 < h.time 0)
    (r : TASEP.Positive) (x z v : ℝ) :
    hittingAiryKernel (packedReflectionWedge h 0) true r x z v =
      ∫ s, hittingAiryKernel (packedReflectionWedge h (h.time 0)) true r (x - h.time 0)
        (z + s) v ∂gaussianReal 0 (Real.toNNReal (2 * h.time 0)) := by
  let a := h.time 0
  let μ := gaussianReal 0 (Real.toNNReal (2 * a))
  let D (i : Fin (k + 1)) := hittingAiryIntegrand (packedReflectionWedge h 0) true
    r x z v (shiftLabel h 0 i)
  let C (i : Fin (k + 1)) (s : ℝ) := hittingAiryIntegrand (packedReflectionWedge h a)
    true r (x - a) (z + s) v (shiftLabel h a i)
  let F (i : Fin (k + 1)) (p : ℝ × (Fin k → ℝ)) := D i ((shiftGridEquiv h 0).symm p)
  have hd : MeasurePreserving (shiftGridEquiv h 0) (gridGaussian (packedReflectionWedge h 0).sites)
      (μ.prod (shiftTailLaw h)) := by
    simpa only [sub_zero] using shiftGridEquiv_preserving h 0 ha.le
  have hc : MeasurePreserving (shiftGridEquiv h a) (gridGaussian (packedReflectionWedge h a).sites)
      ((Measure.dirac 0).prod (shiftTailLaw h)) := by
    simpa only [a, sub_self, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var] using
      shiftGridEquiv_preserving h a le_rfl
  have hF (i : Fin (k + 1)) : Integrable (F i) (μ.prod (shiftTailLaw h)) :=
    ((hd.symm _).integrable_comp_emb (shiftGridEquiv h 0).symm.measurableEmbedding).mpr
      (integrable_mqr_hittingAiryIntegrand _ _ _ _ _ _ _)
  have hs (i : Fin (k + 1)) (s : ℝ) :
      (∫ w, F i (s, w) ∂shiftTailLaw h) =
        ∫ w, C i s w ∂gridGaussian (packedReflectionWedge h a).sites := by
    let G (p : ℝ × (Fin k → ℝ)) := C i s ((shiftGridEquiv h a).symm p)
    have hG : Integrable G ((Measure.dirac 0).prod (shiftTailLaw h)) :=
      ((hc.symm _).integrable_comp_emb (shiftGridEquiv h a).symm.measurableEmbedding).mpr
        (integrable_mqr_hittingAiryIntegrand _ _ _ _ _ _ _)
    rw [← (hc.symm _).integral_comp' (C i s), integral_prod G hG]
    rw [integral_dirac]
    exact integral_congr_ae (Eventually.of_forall fun w => shiftHitIntegrand h ha r x z v s w i)
  unfold hittingAiryKernel
  rw [← (shiftLabel h 0).sum_comp]
  have hsum (s : ℝ) :
      (∑ j : (packedReflectionWedge h a).sites, ∫ w,
        hittingAiryIntegrand (packedReflectionWedge h a) true r (x - a) (z + s) v j w
          ∂gridGaussian (packedReflectionWedge h a).sites) =
        ∑ i, ∫ w, C i s w ∂gridGaussian (packedReflectionWedge h a).sites :=
    ((shiftLabel h a).sum_comp _).symm
  refine Eq.trans ?_ (integral_congr_ae (Eventually.of_forall hsum)).symm
  change (∑ i, ∫ w, D i w ∂gridGaussian (packedReflectionWedge h 0).sites) =
    ∫ s, ∑ i, ∫ w, C i s w ∂gridGaussian (packedReflectionWedge h a).sites ∂μ
  simp_rw [← hs]
  rw [integral_finsetSum _ (fun i _ => (hF i).integral_prod_left)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_prod (F i) (hF i)]
  exact ((hd.symm _).integral_comp' (D i)).symm

private theorem shiftHitProduct {k : ℕ} (h : TASEP.PackedWedge k) (ha : 0 < h.time 0)
    (r : TASEP.Positive) (x y u v : ℝ) :
    (∫ z, hittingAiryKernel (packedReflectionWedge h 0) true r x z u *
        airyKernel r y z v) =
      ∫ z, hittingAiryKernel (packedReflectionWedge h (h.time 0)) true r (x - h.time 0)
        z u * airyKernel r (y + h.time 0) z v := by
  let a := h.time 0
  let μ := gaussianReal 0 (Real.toNNReal (2 * a))
  let H := fun z => hittingAiryKernel (packedReflectionWedge h a) true r (x - a) z u
  let A := fun z => airyKernel r y z v
  let G (p : ℝ × ℝ) := H p.2 * A (p.2 - p.1)
  let F (p : ℝ × ℝ) := H (p.2 + p.1) * A p.2
  obtain ⟨d, hd, hdy⟩ := exists_mqrAiryPositiveLine r y
  obtain ⟨C, hC, hbound⟩ := norm_airyKernel_le_of_pos r y d hd hdy
  have hG : Integrable G (μ.prod volume) := by
    refine ((Integrable.mul_prod
      (integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal (2 * a)) (-d))
      (integrable_mqrWeightedHitKernel (packedReflectionWedge h a) true r (x - a) u d
        hd.le).norm).const_mul (C * Real.exp (-(d * v)))).mono' ?_ ?_
    · have hmeas : Measurable G :=
        ((measurable_mqrHittingAiryKernel _ _ _ _ _).comp measurable_snd).mul
          ((measurable_mqrAiryKernel r y v).comp (measurable_snd.sub measurable_fst))
      exact hmeas.aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨s, z⟩ => ?_
      change ‖H z * airyKernel r y (z - s) v‖ ≤ C * Real.exp (-(d * v)) *
        (Real.exp (-d * s) * ‖Real.exp (d * z) * H z‖)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left (hbound (z - s) v) (norm_nonneg _)).trans_eq ?_
      rw [show d * (z - s - v) = -(d * v) + (-d * s + d * z) by ring,
        Real.exp_add, Real.exp_add]
      ring
  have hchange : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + p.1))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (measurable_snd.add measurable_fst)
      (Eventually.of_forall fun s => (measurePreserving_add_right volume s).map_eq)
  have hF : Integrable F (μ.prod volume) := by
    have hi := (hchange.integrable_comp hG.aestronglyMeasurable).mpr hG
    have he : G ∘ (fun p : ℝ × ℝ => (p.1, p.2 + p.1)) = F := by
      funext p
      change H (p.2 + p.1) * A (p.2 + p.1 - p.1) = H (p.2 + p.1) * A p.2
      rw [add_sub_cancel_right]
    rwa [he] at hi
  have htranslate (s : ℝ) :
      (∫ z, F (s, z)) = ∫ z, G (s, z) := by
    have he := (measurePreserving_add_right volume s).integral_comp'
      (f := MeasurableEquiv.addRight s) (fun z => G (s, z))
    change (∫ z, H (z + s) * A (z + s - s)) = _ at he
    simpa only [F, add_sub_cancel_right] using he
  calc
    _ = ∫ z, ∫ s, F (s, z) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      dsimp only
      rw [shiftHittingKernel h ha]
      exact (integral_mul_const _ _).symm
    _ = ∫ s, (∫ z, F (s, z)) ∂μ := by rw [← integral_prod_symm F hF, integral_prod F hF]
    _ = ∫ s, (∫ z, G (s, z)) ∂μ := integral_congr_ae (Eventually.of_forall htranslate)
    _ = ∫ z, ∫ s, G (s, z) ∂μ := by rw [← integral_prod G hG, integral_prod_symm G hG]
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change (∫ s, H z * airyKernel r y (z - s) v ∂μ) = _
      rw [integral_const_mul, packedGaussian_airyKernel r a ha.le]

theorem oneSidedPackedKernel_shift {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) :
    oneSidedPackedKernel h 0 r ξ =
      oneSidedPackedKernel h (h.time 0) r (fun i => ξ i + h.time 0) := by
  rcases (h.time_nonneg 0).eq_or_lt with hzero | ha
  · simp only [← hzero, add_zero]
  · funext u v
    unfold oneSidedPackedKernel
    rw [shiftHitProduct h ha]
    rw [show -(ξ u.1 + h.time 0) = -ξ u.1 - h.time 0 by ring]
    simp only [add_lt_add_iff_right]
    split_ifs
    · congr 3
      ring
    · rfl

end KPZDirectedLandscape.KPZFixedPoint
