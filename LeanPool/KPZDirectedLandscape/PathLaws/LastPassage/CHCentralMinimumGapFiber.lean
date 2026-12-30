/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Analysis.Real.Pi.Bounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHExteriorCentralActualTilt
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHPairFirstHitNearContact
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.AffineRescaling

/-! # CH central minimum gap fiber -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped NNReal

namespace PathLaws.DL

/-- The literal event that an adjacent pair of continuous paths comes within
`δ` on the whole central interval (Corwin–Hammond Proposition 5.6, (56)). -/
def chCentralSmallGap {s t : ℝ} (n : ℕ) (δ : ℝ) :
    Set (Fin (n + 1) → C(Icc s t, ℝ)) :=
  {p | ∃ i : Fin n, ∃ u : Icc s t, p i.succ u - p i.castSucc u ≤ δ}

/-- The adjacent small-gap event is Borel by compactness of the interval
(Corwin–Hammond Proposition 5.6, (56)). -/
theorem measurableSet_chCentralSmallGap {s t : ℝ} (n : ℕ) (δ : ℝ) :
    MeasurableSet (chCentralSmallGap (s := s) (t := t) n δ) := by
  classical
  have hclosed (i : Fin n) : IsClosed {p : Fin (n + 1) → C(Icc s t, ℝ) |
      ∃ u : Icc s t, p i.succ u - p i.castSucc u ≤ δ} := by
    have hc : IsClosed {q : (Fin (n + 1) → C(Icc s t, ℝ)) × Icc s t |
        q.1 i.succ q.2 - q.1 i.castSucc q.2 ≤ δ} := by
      apply isClosed_le _ continuous_const
      exact (continuous_eval.comp ((continuous_apply i.succ).comp continuous_fst |>.prodMk
        continuous_snd)).sub
        (continuous_eval.comp ((continuous_apply i.castSucc).comp continuous_fst |>.prodMk
          continuous_snd))
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨p, u, hu, rfl⟩
    · rintro ⟨q, u, hu, rfl⟩
      exact ⟨u, hu⟩
  have heq : chCentralSmallGap (s := s) (t := t) n δ =
      ⋃ i : Fin n, {p | ∃ u : Icc s t, p i.succ u - p i.castSucc u ≤ δ} := by
    ext p
    simp only [chCentralSmallGap, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun i => (hclosed i).measurableSet

/-- The same chord translation as `ch_central_section_mass` transfers any
literal intersection, including a small-gap event, to the pinned product
(Corwin–Hammond Lemma 5.15 and Proposition 5.6, (56)). -/
theorem ch_central_section_inter_mass {s t : ℝ} (hst : s < t)
    (n : ℕ) (x y : Fin (n + 1) → ℝ)
    (D E : Set (Fin (n + 1) → C(Icc s t, ℝ))) :
    let ν := Measure.pi fun _ : Fin (n + 1) =>
      (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc s t, ℝ))
    ν {p | (fun i => p i + brownianBridgePath hst (x i) (y i)
      (ContinuousMap.const NNReal 0)) ∈ D ∩ E} =
      (Measure.pi fun i => (brownianBridgeLaw hst (x i) (y i)
        standardWienerPathLaw : Measure C(Icc s t, ℝ))) (D ∩ E) := by
  classical
  intro ν
  let chord : Fin (n + 1) → C(Icc s t, ℝ) := fun i =>
    brownianBridgePath hst (x i) (y i) (ContinuousMap.const NNReal 0)
  let e : (Fin (n + 1) → C(Icc s t, ℝ)) ≃ᵐ (Fin (n + 1) → C(Icc s t, ℝ)) :=
    { toFun := fun p i => p i + chord i
      invFun := fun p i => p i - chord i
      left_inv := by intro p; funext i; exact add_sub_cancel_right _ _
      right_inv := by intro p; funext i; exact sub_add_cancel _ _
      measurable_toFun := Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const
      measurable_invFun := Measurable.of_eval fun i => (measurable_pi_apply i).sub measurable_const
        }
  -- The measurable equivalence transfers the literal event without a Borel assumption.
  have hlaw : ν.map e = Measure.pi (fun i =>
      (brownianBridgeLaw hst (x i) (y i) standardWienerPathLaw : Measure C(Icc s t, ℝ))) :=
    ch_centered_bridge_product_add_chord_law hst n x y
  rw [← hlaw, e.map_apply]
  rfl

private def chShiftTime {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d) :
    C(Icc a b, Icc c d) :=
  ⟨fun u => ⟨e + u, by rw [← ha]; exact add_le_add_right u.property.1 e,
    by rw [← hb]; exact add_le_add_right u.property.2 e⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

private def chShiftPath {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d)
    (p : C(Icc c d, ℝ)) : C(Icc a b, ℝ) := p.comp (chShiftTime e ha hb)

private theorem ch_map_shiftPath {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (x y : ℝ) :
    (brownianBridgeLaw hcd x y standardWienerPathLaw : Measure C(Icc c d, ℝ)).map
      (chShiftPath e ha hb) =
    (brownianBridgeLaw hab x y standardWienerPathLaw : Measure C(Icc a b, ℝ)) := by
  -- Unit-scale affine transport identifies the shifted pinned bridge law.
  have ha' : e + (1 : NNReal) * a = c := by simpa only [NNReal.coe_one, one_mul] using ha
  have hb' : e + (1 : NNReal) * b = d := by simpa only [NNReal.coe_one, one_mul] using hb
  cases ha'
  cases hb'
  have hm := map_affineBridgeRescale_brownianBridgeLaw hab 1 one_pos e 0 0 x y
    standardWienerPathLaw standardWienerPathLaw
    standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
  have hrescale : affineBridgeRescale (a := a) (b := b) 1 e 0 0 =
      chShiftPath e ha hb := by
    funext p
    ext u
    have hu : affineIntervalTime 1 e u = chShiftTime e ha hb u := by
      apply Subtype.ext
      change e + (1 : NNReal) * u.val = e + u.val
      rw [NNReal.coe_one, one_mul]
    simp only [affineBridgeRescale, ContinuousMap.coe_mk, NNReal.coe_one, Real.sqrt_one,
      inv_one, one_mul, zero_mul, add_zero, chShiftPath]
    exact congrArg p hu
  rw [hrescale] at hm
  simpa only [NNReal.coe_one, Real.sqrt_one, inv_one, one_mul, zero_mul, add_zero] using hm

private theorem ch_pi_injective_projection {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (j : κ → ι) (hj : Function.Injective j) :
    (Measure.pi μ).map (fun p k => p (j k)) = Measure.pi (fun k => μ (j k)) := by
  -- Independence survives injective restriction to the selected rows.
  have hi : iIndepFun (fun i (p : ι → α) => p i) (Measure.pi μ) := by
    simpa only [id_eq] using (iIndepFun_pi (μ := μ) (X := fun _ => id)
      (fun _ => aemeasurable_id))
  have hp := (hi.precomp hj).map_fun_eq_pi_map
    (fun k => (measurable_pi_apply (j k)).aemeasurable)
  rw [hp]
  congr 1
  funext k
  exact (measurePreserving_eval μ (j k)).map_eq

private theorem ch_sqrt_contact_bound (q δ H : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hδ : 0 < δ) (hH : 0 < H) (hl : q ≤ 4 * δ * H) :
    q ≤ 8 * Real.sqrt (δ * H / Real.pi) := by
  -- Combine the linear estimate with the probability bound and π < 4.
  have hp : 0 < Real.pi := Real.pi_pos
  have hs : 0 ≤ Real.sqrt (δ * H / Real.pi) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (δ * H / Real.pi) ^ 2 = δ * H / Real.pi :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hδ.le hH.le) hp.le)
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hq2 : q ^ 2 ≤ 4 * δ * H := by nlinarith
  have heq : Real.sqrt (δ * H / Real.pi) ^ 2 * Real.pi = δ * H := by
    rw [hs2, div_mul_cancel₀ _ (ne_of_gt hp)]
  nlinarith [mul_nonneg (sq_nonneg (Real.sqrt (δ * H / Real.pi))) (sub_nonneg.mpr hpi.le)]

private theorem ch_map_shiftPair {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (x y : Fin 2 → ℝ) :
    (Measure.pi fun i : Fin 2 =>
      (brownianBridgeLaw hcd (x i) (y i) standardWienerPathLaw : Measure C(Icc c d, ℝ))).map
      (fun p i => chShiftPath e ha hb (p i)) =
    Measure.pi (fun i : Fin 2 =>
      (brownianBridgeLaw hab (x i) (y i) standardWienerPathLaw : Measure C(Icc a b, ℝ))) := by
  rw [Measure.pi_map_pi (fun _ =>
    (ContinuousMap.measurable_iff_eval.mpr fun u =>
      ContinuousMap.measurable_eval (chShiftTime e ha hb u)).aemeasurable)]
  congr 1
  funext i
  exact ch_map_shiftPath hab hcd e ha hb (x i) (y i)

private def chPairContact {a b : ℝ} (δ : ℝ) : Set (Fin 2 → C(Icc a b, ℝ)) :=
  {p | (∀ u, p 0 u < p 1 u) ∧ ∃ u, p 1 u - p 0 u ≤ δ}

private theorem ch_shiftTime_surjective {a b c d : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) : Function.Surjective (chShiftTime e ha hb) := by
  -- Subtracting the time shift gives an inverse on the closed intervals.
  intro u
  have hl : a ≤ (u : ℝ) - e := by linarith [u.property.1]
  have hr : (u : ℝ) - e ≤ b := by linarith [u.property.2]
  refine ⟨⟨(u : ℝ) - e, hl, hr⟩, ?_⟩
  apply Subtype.ext
  change e + ((u : ℝ) - e) = u
  ring

private theorem ch_shiftPair_preimage {a b c d : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) (δ : ℝ) :
    (fun p i => chShiftPath e ha hb (p i)) ⁻¹' chPairContact (a := a) (b := b) δ =
      chPairContact (a := c) (b := d) δ := by
  ext p
  simp only [Set.mem_preimage, chPairContact, Set.mem_ofPred_eq, chShiftPath,
    ContinuousMap.comp_apply]
  constructor
  · rintro ⟨ho, u, hu⟩
    constructor
    · intro v
      obtain ⟨w, rfl⟩ := ch_shiftTime_surjective e ha hb v
      exact ho w
    · exact ⟨chShiftTime e ha hb u, hu⟩
  · rintro ⟨ho, v, hv⟩
    obtain ⟨u, rfl⟩ := ch_shiftTime_surjective e ha hb v
    exact ⟨fun w => ho _, u, hv⟩

private theorem chPairContact_measurable {a b : ℝ} (δ : ℝ) :
    MeasurableSet (chPairContact (a := a) (b := b) δ) := by
  have hc : IsClosed {q : (Fin 2 → C(Icc a b, ℝ)) × Icc a b |
      q.1 1 q.2 - q.1 0 q.2 ≤ δ} := by
    apply isClosed_le _ continuous_const
    exact (continuous_eval.comp ((continuous_apply (1 : Fin 2)).comp continuous_fst |>.prodMk
      continuous_snd)).sub
      (continuous_eval.comp ((continuous_apply (0 : Fin 2)).comp continuous_fst |>.prodMk
        continuous_snd))
  have he : IsClosed {p : Fin 2 → C(Icc a b, ℝ) | ∃ u, p 1 u - p 0 u ≤ δ} := by
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨p, u, hu, rfl⟩
    · rintro ⟨q, u, hu, rfl⟩
      exact ⟨u, hu⟩
  have ho : IsOpen {p : Fin 2 → C(Icc a b, ℝ) | ∀ u, p 0 u < p 1 u} := by
    have hh : IsOpen {p : C(Icc a b, ℝ) | ∀ u, 0 < p u} := by
      simpa [Set.range_subset_iff] using
        (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc a b)
          (show IsOpen (Ioi (0 : ℝ)) from isOpen_Ioi))
    have hm : Continuous (fun p : Fin 2 → C(Icc a b, ℝ) => p 1 - p 0) :=
      (continuous_apply 1).sub (continuous_apply 0)
    convert hh.preimage hm using 1
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_apply, sub_pos]
  exact ho.measurableSet.inter he.measurableSet

private theorem ch_shifted_pair_first_hit (L : ℝ≥0) (hL : (0 : ℝ) < L) (e : ℝ)
    (x y a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw (by linarith : e < e + (L : ℝ))
      (![x,x+a] i) (![y,y+b] i) standardWienerPathLaw : Measure C(Icc e (e + L), ℝ))).real
      (chPairContact δ) ≤ 2 * δ * (a+b) / L := by
  -- Transfer the accepted first-hit estimate through the pair shift law.
  have h := ch_central_pair_near_contact_first_hit L hL x y a b δ ha hb hδ
  change (Measure.pi _).real (chPairContact δ) ≤ _ at h
  have hm := ch_map_shiftPair (a := 0) (b := (L : ℝ)) (c := e) (d := e + L)
    hL (by linarith) e (by simp) (by simp) ![x,x+a] ![y,y+b]
  have hmeas : Measurable (fun p : Fin 2 → C(Icc e (e + L), ℝ) =>
      fun i => chShiftPath (a := 0) (b := (L : ℝ)) e (by simp) (by simp) (p i)) := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval (chShiftTime (a := 0) (b := (L : ℝ))
      (c := e) (d := e + L) e (by simp) (by simp) u)).comp (measurable_pi_apply i)
  rw [← hm, Measure.real, Measure.map_apply hmeas
    (chPairContact_measurable δ), ch_shiftPair_preimage] at h
  exact h

private theorem ch_projected_pair_first_hit (n : ℕ) (L : ℝ≥0) (hL : (0 : ℝ) < L)
    (e : ℝ) (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (δ : ℝ) (hδ : 0 < δ) (i : Fin n) :
    let μ := Measure.pi fun j : Fin (n + 1) =>
      (brownianBridgeLaw (by linarith : e < e + (L : ℝ)) (x j) (y j)
        standardWienerPathLaw : Measure C(Icc e (e + L), ℝ))
    μ.real {p | (∀ u, p i.castSucc u < p i.succ u) ∧
      ∃ u, p i.succ u - p i.castSucc u ≤ δ} ≤
      2 * δ * ((x i.succ - x i.castSucc) + (y i.succ - y i.castSucc)) / L := by
  intro μ
  -- Select the distinct adjacent rows and identify both endpoint vectors.
  let j : Fin 2 → Fin (n + 1) := ![i.castSucc, i.succ]
  have hj : Function.Injective j := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [j, Fin.ext_iff]
  have h := ch_shifted_pair_first_hit L hL e (x i.castSucc) (y i.castSucc)
    (x i.succ - x i.castSucc) (y i.succ - y i.castSucc) δ
    (sub_pos.mpr (hx (by simp))) (sub_pos.mpr (hy (by simp))) hδ
  have hlaw : μ.map (fun p k => p (j k)) = Measure.pi (fun k : Fin 2 =>
      (brownianBridgeLaw (by linarith : e < e + (L : ℝ)) (x (j k)) (y (j k))
        standardWienerPathLaw : Measure C(Icc e (e + L), ℝ))) :=
    ch_pi_injective_projection _ j hj
  have heq : (Measure.pi (fun k : Fin 2 =>
      (brownianBridgeLaw (by linarith : e < e + (L : ℝ)) (x (j k)) (y (j k))
        standardWienerPathLaw : Measure C(Icc e (e + L), ℝ)))) =
      (Measure.pi fun k : Fin 2 => (brownianBridgeLaw (by linarith : e < e + (L : ℝ))
        (![x i.castSucc, x i.castSucc + (x i.succ - x i.castSucc)] k)
        (![y i.castSucc, y i.castSucc + (y i.succ - y i.castSucc)] k)
        standardWienerPathLaw : Measure C(Icc e (e + L), ℝ))) := by
    congr 1
    funext k
    fin_cases k <;> simp [j]
  rw [← heq, ← hlaw, Measure.real, Measure.map_apply
    (Measurable.of_eval fun k => measurable_pi_apply (j k))
    (chPairContact_measurable δ)] at h
  simpa only [Measure.real, chPairContact, Set.preimage_ofPred_eq, j, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

private theorem ch_projected_pair_sqrt_bound (n : ℕ) (L : ℝ≥0) (hL : (1 : ℝ) ≤ L)
    (e : ℝ) (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (δ H : ℝ) (hδ : 0 < δ) (hH : 0 < H)
    (hxy : ∀ i, |x i| ≤ H ∧ |y i| ≤ H) (i : Fin n) :
    let μ := Measure.pi fun j : Fin (n + 1) =>
      (brownianBridgeLaw (by linarith : e < e + (L : ℝ)) (x j) (y j)
        standardWienerPathLaw : Measure C(Icc e (e + L), ℝ))
    μ.real {p | (∀ u, p i.castSucc u < p i.succ u) ∧
      ∃ u, p i.succ u - p i.castSucc u ≤ δ} ≤ 16 * Real.sqrt (δ * H / Real.pi) := by
  intro μ
  let E : Set (Fin (n + 1) → C(Icc e (e + L), ℝ)) :=
    {p | (∀ u, p i.castSucc u < p i.succ u) ∧
      ∃ u, p i.succ u - p i.castSucc u ≤ δ}
  let q := μ.real E
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  have hlinear : q ≤ 2 * δ * ((x i.succ - x i.castSucc) +
      (y i.succ - y i.castSucc)) / L :=
    ch_projected_pair_first_hit n L (by linarith) e x y hx hy δ hδ i
  -- Both endpoint gaps are at most twice the height cutoff.
  have hdx : x i.succ - x i.castSucc ≤ 2 * H := by
    have ha := (abs_le.mp (hxy i.succ).1).2
    have hb := (abs_le.mp (hxy i.castSucc).1).1
    linarith
  have hdy : y i.succ - y i.castSucc ≤ 2 * H := by
    have ha := (abs_le.mp (hxy i.succ).2).2
    have hb := (abs_le.mp (hxy i.castSucc).2).1
    linarith
  have hlin : q ≤ 8 * δ * H := by
    have hnum : 2 * δ * ((x i.succ - x i.castSucc) +
        (y i.succ - y i.castSucc)) ≤ 8 * δ * H := by nlinarith
    have hdiv : 2 * δ * ((x i.succ - x i.castSucc) +
        (y i.succ - y i.castSucc)) / L ≤ 8 * δ * H := by
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < L)).2
      nlinarith [mul_nonneg (mul_nonneg hδ.le hH.le) (show (0 : ℝ) ≤ L - 1 by linarith)]
    exact hlinear.trans hdiv
  have hh := ch_sqrt_contact_bound (q / 2) δ H (by linarith) (by linarith)
    hδ hH (by linarith)
  change q ≤ _
  linarith

private theorem ch_pinned_smallGap_bound (n : ℕ) (L : ℝ≥0) (hL : (1 : ℝ) ≤ L)
    (e : ℝ) (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (δ H : ℝ) (hδ : 0 < δ) (hH : 0 < H)
    (hxy : ∀ i, |x i| ≤ H ∧ |y i| ≤ H) (f : Icc e (e + L) → ℝ) :
    let μ := Measure.pi fun j : Fin (n + 1) =>
      (brownianBridgeLaw (by linarith : e < e + (L : ℝ)) (x j) (y j)
        standardWienerPathLaw : Measure C(Icc e (e + L), ℝ))
    μ ({p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, f u < p 0 u} ∩
      chCentralSmallGap n δ) ≤ ENNReal.ofReal (16 * n * Real.sqrt (δ * H / Real.pi)) := by
  classical
  intro μ
  let E : Fin n → Set (Fin (n + 1) → C(Icc e (e + L), ℝ)) := fun i =>
    {p | (∀ u, p i.castSucc u < p i.succ u) ∧
      ∃ u, p i.succ u - p i.castSucc u ≤ δ}
  -- Full avoidance implies pair order, so contact is covered by the union.
  have hinc : {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, f u < p 0 u} ∩
      chCentralSmallGap n δ ⊆ ⋃ i, E i := by
    rintro p ⟨⟨ho, _⟩, i, u, hu⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨fun v => ho v (by simp), u, hu⟩⟩
  have hbound (i : Fin n) : μ (E i) ≤ ENNReal.ofReal (16 * Real.sqrt (δ * H / Real.pi)) := by
    have h := ch_projected_pair_sqrt_bound n L hL e x y hx hy δ H hδ hH hxy i
    have h' := ENNReal.ofReal_le_ofReal h
    change ENNReal.ofReal (μ.real (E i)) ≤ _ at h'
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (E i))] using h'
  calc
    _ ≤ μ (⋃ i, E i) := measure_mono hinc
    _ ≤ ∑ i, μ (E i) := by simpa only [tsum_fintype] using measure_iUnion_le E
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (16 * Real.sqrt (δ * H / Real.pi)) :=
      Finset.sum_le_sum (fun i _ => hbound i)
    _ = ENNReal.ofReal (16 * n * Real.sqrt (δ * H / Real.pi)) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ))]
      congr 1
      ring

/-- The reconstructed literal small-gap section satisfies the Corwin–Hammond
(56) estimate. The numerator transfer uses `ch_central_section_inter_mass`,
and the pinned pair bound uses `ch_central_pair_near_contact_first_hit`. -/
theorem ch_central_smallGap_section_bound (n : ℕ) (L : ℝ≥0) (hL : (1 : ℝ) ≤ L)
    (e : ℝ) (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (δ H η : ℝ) (hδ : 0 < δ) (hH : 0 < H) (hη : 0 < η)
    (hxy : ∀ i, |x i| ≤ H ∧ |y i| ≤ H) (f : Icc e (e + L) → ℝ) :
    let hst : e < e + (L : ℝ) := by linarith
    let ν := Measure.pi fun _ : Fin (n + 1) =>
      (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc e (e + L), ℝ))
    let chord := fun i => brownianBridgePath hst (x i) (y i) (ContinuousMap.const NNReal 0)
    let D : Set (Fin (n + 1) → C(Icc e (e + L), ℝ)) :=
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, f u < p 0 u}
    let G := {p | (fun i => p i + chord i) ∈ D}
    let E := {p | (fun i => p i + chord i) ∈ chCentralSmallGap n δ}
    ENNReal.ofReal η < ν G →
    ν (G ∩ E) ≤ ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) * ν G := by
  classical
  intro hst ν chord D G E hacc
  -- The same chord equivalence transfers the literal numerator to pinned paths.
  have hnum : ν (G ∩ E) ≤ ENNReal.ofReal (16 * n * Real.sqrt (δ * H / Real.pi)) := by
    have ht := ch_central_section_inter_mass hst n x y D (chCentralSmallGap n δ)
    have hb := ch_pinned_smallGap_bound n L hL e x y hx hy δ H hδ hH hxy f
    change ν (G ∩ E) = _ at ht
    rw [ht]
    exact hb
  -- The acceptance lower bound converts the absolute estimate to a fiber ratio.
  have hc : 0 ≤ 16 * (n : ℝ) * Real.sqrt (δ * H / Real.pi) := by positivity
  have hr : ENNReal.ofReal (16 * (n : ℝ) * Real.sqrt (δ * H / Real.pi)) =
      ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) * ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul (div_nonneg hc hη.le), div_mul_cancel₀ _ (ne_of_gt hη)]
  calc
    _ ≤ ENNReal.ofReal (16 * n * Real.sqrt (δ * H / Real.pi)) := hnum
    _ = ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) * ENNReal.ofReal η := hr
    _ ≤ _ := by gcongr

/-- The physical center reconstructed from the two exterior cuts and the
centered residual, as in Corwin–Hammond Lemma 5.15. -/
noncomputable def chCentralReconstructed {s t T : ℝ} (hs : 0 < s) (hst : s < t)
    (htT : t < T) {n : ℕ} (q : CHExteriorCentralCoordinates n s t T) :
    Fin (n + 1) → C(Icc s t, ℝ) := fun i =>
  q.2 i + brownianBridgePath hst ((q.1 i).1 ⟨s, hs.le, le_rfl⟩)
    ((q.1 i).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0)

/-- The reconstructed literal adjacent small-gap event in (56). -/
noncomputable def chCentralReconstructedSmallGap {s t T : ℝ} (hs : 0 < s) (hst : s < t)
    (htT : t < T) (n : ℕ) (δ : ℝ) : Set (CHExteriorCentralCoordinates n s t T) :=
  chCentralReconstructed hs hst htT ⁻¹' chCentralSmallGap n δ

/-- The reconstructed event is Borel; its readout is the chord map used by
`ch_central_section_mass` (Corwin–Hammond Lemma 5.15 and (56)). -/
theorem measurableSet_chCentralReconstructedSmallGap {s t T : ℝ} (hs : 0 < s)
    (hst : s < t) (htT : t < T) (n : ℕ) (δ : ℝ) :
    MeasurableSet (chCentralReconstructedSmallGap hs hst htT n δ) := by
  apply (measurableSet_chCentralSmallGap n δ).preimage
  apply Measurable.of_eval
  intro i
  have hl : Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
      (q.1 i).1 ⟨s, hs.le, le_rfl⟩) :=
    (ContinuousMap.measurable_eval _).comp
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hr : Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
      (q.1 i).2 ⟨t, le_rfl, htT.le⟩) :=
    (ContinuousMap.measurable_eval _).comp
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  have hc : Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
      brownianBridgePath hst ((q.1 i).1 ⟨s, hs.le, le_rfl⟩)
        ((q.1 i).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0)) :=
    (continuous_brownianBridgePath_joint_provider hst).measurable.comp
      ((hl.prodMk hr).prodMk measurable_const)
  exact ((measurable_pi_apply i).comp measurable_snd).add hc

/-- Completed measurability of the literal avoiding intersection follows from
`measurableSet_chCentralReconstructedSmallGap` and the completed acceptance
event of `ch_central_graph_nullMeasurable` (Corwin–Hammond (56)). -/
theorem ch_central_gap_inter_nullMeasurable {s t T : ℝ} (hs : 0 < s) (hst : s < t)
    (htT : t < T) (n : ℕ) (δ : ℝ) (μ : Measure (CHExteriorCentralCoordinates n s t T))
    (G : Set (CHExteriorCentralCoordinates n s t T)) (hG : NullMeasurableSet G μ) :
    NullMeasurableSet (G ∩ chCentralReconstructedSmallGap hs hst htT n δ) μ :=
  hG.inter (measurableSet_chCentralReconstructedSmallGap hs hst htT n δ).nullMeasurableSet

private theorem ch_section_bound_at_endpoint (n : ℕ) (L : ℝ≥0) (hL : (1 : ℝ) ≤ L)
    (e t : ℝ) (ht : t = e + L) (hst : e < t)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (δ H η : ℝ) (hδ : 0 < δ) (hH : 0 < H) (hη : 0 < η)
    (hxy : ∀ i, |x i| ≤ H ∧ |y i| ≤ H) (f : Icc e t → ℝ) :
    let ν := Measure.pi fun _ : Fin (n + 1) =>
      (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc e t, ℝ))
    let chord := fun i => brownianBridgePath hst (x i) (y i) (ContinuousMap.const NNReal 0)
    let D : Set (Fin (n + 1) → C(Icc e t, ℝ)) :=
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, f u < p 0 u}
    let G := {p | (fun i => p i + chord i) ∈ D}
    let E := {p | (fun i => p i + chord i) ∈ chCentralSmallGap n δ}
    ENNReal.ofReal η < ν G →
    ν (G ∩ E) ≤ ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) * ν G := by
  subst t
  exact ch_central_smallGap_section_bound n L hL e x y hx hy δ H η hδ hH hη hxy f

/-- The literal central section satisfies (56) at the observed exterior cuts;
`ch_central_smallGap_section_bound` gives the pinned product estimate and
`ch_central_section_mass` identifies its acceptance. -/
theorem ch_central_minimum_gap_fiber (T : ℝ≥0) (hT : (3 : ℝ) ≤ T) (n : ℕ)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ) (δ H η : ℝ)
    (hδ : 0 < δ) (hH : 0 < H) (hη : 0 < η)
    (ω : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ) - 1) T, ℝ)) :
    let hs : (0 : ℝ) < 1 := by norm_num
    let hst : (1 : ℝ) < (T : ℝ) - 1 := by linarith
    let htT : (T : ℝ) - 1 < T := by linarith
    let x := fun i => (ω i).1 ⟨1, hs.le, le_rfl⟩
    let y := fun i => (ω i).2 ⟨(T : ℝ) - 1, le_rfl, htT.le⟩
    let ν := Measure.pi fun _ : Fin (n + 1) =>
      (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc 1 ((T : ℝ) - 1), ℝ))
    let G : Set (CHExteriorCentralCoordinates n 1 ((T : ℝ) - 1) T) := {q |
      (∀ u, StrictMono (fun i => chCentralReconstructed hs hst htT q i u)) ∧
      ∀ u : Icc (1 : ℝ) ((T : ℝ) - 1), f ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ <
        chCentralReconstructed hs hst htT q 0 u}
    let E := chCentralReconstructedSmallGap hs hst htT n δ
    StrictMono x → StrictMono y → (∀ i, |x i| ≤ H ∧ |y i| ≤ H) →
    ENNReal.ofReal η < ν (Prod.mk ω ⁻¹' G) →
    ν (Prod.mk ω ⁻¹' (G ∩ E)) ≤
      ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) *
        ν (Prod.mk ω ⁻¹' G) := by
  intro hs hst htT x y ν G E hx hy hxy hacc
  -- The physical middle interval has length T - 2, at least one.
  let L : ℝ≥0 := ⟨(T : ℝ) - 2, by linarith⟩
  have hL : (1 : ℝ) ≤ L := by change (1 : ℝ) ≤ (T : ℝ) - 2; linarith
  have he : 1 + (L : ℝ) = (T : ℝ) - 1 := by change 1 + ((T : ℝ) - 2) = _; ring
  have h := ch_section_bound_at_endpoint n L hL 1 ((T : ℝ) - 1) he.symm hst
    x y hx hy δ H η hδ hH hη hxy
    (fun u => f ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩)
  exact h hacc

end PathLaws.DL
