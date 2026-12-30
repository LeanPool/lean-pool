/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowRawLeAuxAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowInBoxAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DeficitMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMeanAux

/-! # Deterministic and integration helpers for the anchor offset bound -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.Strict.Improvement.AnchorOffsetBoundAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The two reference copies use the same private label and have zero shift. -/
def referenceCopy (b : Bool) : RoadCopy Unit := ⟨b, 0, ()⟩

/-- The supremum of the passage-time deficit over pairs of points in the box. -/
noncomputable def boxDeficit (μ : PlaneNorm) (n : ℕ+) (B : ℝ) (ω : Config) : ℝ≥0∞ :=
  ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
    (∀ i : Fin 2, |xy.1.val i - (0 : Plane) i| ≤ B * (n : ℝ)) ∧
    (∀ i : Fin 2, |xy.2.val i - (0 : Plane) i| ≤ B * (n : ℝ))},
    ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
      (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ))

theorem measurable_boxDeficit (B : ℝ) : Measurable (boxDeficit μ n B) := by
  unfold boxDeficit
  exact DeficitMeasurableAux.measurable_iSup_ofRealDeficit μ
    (fun xy : {xy : MetricGraphPoint × MetricGraphPoint //
      (∀ i : Fin 2, |xy.1.val i - (0 : Plane) i| ≤ B * (n : ℝ)) ∧
      (∀ i : Fin 2, |xy.2.val i - (0 : Plane) i| ≤ B * (n : ℝ))} => xy.val)

theorem real_mean_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {K : α → ℝ≥0∞} (hm : Measurable K) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ x, K x ∂ν ≤ ENNReal.ofReal M) :
    Integrable (fun x => (K x).toReal) ν ∧
      (∀ᵐ x ∂ν, K x ≠ ∞) ∧ (∫ x, (K x).toReal ∂ν) ≤ M := by
  have hfin : (∫⁻ x, K x ∂ν) ≠ ∞ := by
    exact ne_top_of_le_ne_top (by simp) h
  have hae : ∀ᵐ x ∂ν, K x < ∞ := ae_lt_top hm hfin
  have hint : Integrable (fun x => (K x).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have he : (∫ x, (K x).toReal ∂ν) ≤ M := by
    rw [integral_toReal hm.aemeasurable hae]
    have ht : (∫⁻ x, K x ∂ν).toReal ≤ (ENNReal.ofReal M).toReal :=
      ENNReal.toReal_mono (by simp) h
    simpa only [ENNReal.toReal_ofReal hM] using ht
  exact ⟨hint, hae.mono (fun _ hx => hx.ne), he⟩

/-- Every signed subinterval of a window is bounded by its full excess and three lower deficits. -/
theorem signed_window_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    {l a b r K : ℝ} (hK : 0 ≤ K)
    (hl : l ≤ min a b) (hr : max a b ≤ r)
    (hlo : ∀ u v, l ≤ u → u ≤ v → v ≤ r → -K ≤ forwardExcess h n ω p u v) :
    |signedExcess h n ω p a b| ≤ forwardExcess h n ω p l r + 3 * K := by
  rw [WindowRawLeAuxAux.abs_signedExcess_eq]
  have hab : min a b ≤ max a b := min_le_max
  have e1 := WindowRawLeAuxAux.excess_add h n ω p hl hab
  have e2 := WindowRawLeAuxAux.excess_add h n ω p (hl.trans hab) hr
  have k1 := hlo l (min a b) le_rfl hl (hab.trans hr)
  have k2 := hlo (max a b) r (hl.trans hab) hr le_rfl
  have k3 := hlo (min a b) (max a b) hl hab hr
  have k4 := hlo l r le_rfl (hl.trans (hab.trans hr)) le_rfl
  exact abs_le.mpr ⟨by linarith only [k3, k4, hK], by linarith only [e1, e2, k1, k2, hK]⟩

theorem reference_parameter (b : Bool) : copyParameterAt g n (referenceCopy b) 0 = 0 := by
  have hz : toPlane (referenceCopy b).shift = 0 := by ext i; fin_cases i <;> norm_num
    [referenceCopy, toPlane]
  simp only [copyParameterAt, hz, smul_zero, sub_zero]
  cases b <;> simp [abCoord, referenceCopy]

theorem reference_nominal (b : Bool) : copyNominal g n (referenceCopy b) 0 = 0 := by
  have hz : toPlane (referenceCopy b).shift = 0 := by ext i; fin_cases i <;> norm_num
    [referenceCopy, toPlane]
  simp only [copyNominal, hz, smul_zero, zero_smul, add_zero]

/-- Tracking on the reference window gives a box independent of the geometry. -/
theorem reference_box (π : RoadPair P g n) (b : Bool) (hg : NearFaceEndpoints 1 g)
    (x : World π.U Unit)
    (hx : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (referenceCopy b) x) u -
      (1 / (n : ℝ)) • toPlane (referenceCopy b).shift -
      (copyWalk π (referenceCopy b) x).val.2 u • copyDirection g (referenceCopy b))‖ ≤
        (g.s : ℝ) / 1000) :
    ∀ u : ℝ, -1 ≤ (copyWalk π (referenceCopy b) x).val.2 u →
      (copyWalk π (referenceCopy b) x).val.2 u ≤ 1 →
      ∀ i : Fin 2, |walkPoint (copyWalk π (referenceCopy b) x) u i - (0 : Plane) i| ≤
        (3 * (‖f.a‖ + ‖f.b‖ + 2)) * (n : ℝ) := by
  intro u hlo hhi i
  have hs : (g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    norm_num at h ⊢
    exact h
  have hs0 : 0 ≤ (g.s : ℝ) := by exact_mod_cast g.s_pos.le
  have hsr : ‖(g.s : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs0]
    linarith only [hs]
  have hd : ‖g.frame (copyDirection g (referenceCopy b))‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro j
    cases b <;> fin_cases j <;>
      simp only [referenceCopy, copyDirection, Bool.cond_false, Bool.cond_true,
        directionA, directionB, map_add, map_smul, frameV, frameW,
        ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
    all_goals norm_num
    all_goals simpa only [Rat.norm_cast_real] using hsr
  have ht : |(copyWalk π (referenceCopy b) x).val.2 u| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
  have he := hx u
  have hz : toPlane (referenceCopy b).shift = 0 := by
    ext j; fin_cases j <;> norm_num [referenceCopy, toPlane]
  rw [hz, smul_zero, sub_zero] at he
  have hy : ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (referenceCopy b) x) u)‖ ≤ 3 := by
    have hnorm := norm_le_insert' (g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (referenceCopy b)
      x) u))
      (g.frame ((copyWalk π (referenceCopy b) x).val.2 u • copyDirection g (referenceCopy b)))
    rw [← map_sub] at hnorm
    have ht' : ‖g.frame ((copyWalk π (referenceCopy b) x).val.2 u • copyDirection g (referenceCopy
      b))‖ ≤ 1 := by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul ht hd (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    linarith only [hnorm, he, ht', hs]
  have hc := coord_le_of_frame hg ((1 / (n : ℝ)) • walkPoint (copyWalk π (referenceCopy b) x) u) i
  norm_num only [mul_one] at hc
  have hB : 0 ≤ ‖f.a‖ + ‖f.b‖ + 2 := by positivity
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hy hB)
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hid : walkPoint (copyWalk π (referenceCopy b) x) u i = (n : ℝ) *
      (((1 / (n : ℝ)) • walkPoint (copyWalk π (referenceCopy b) x) u) i) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  simp only [PiLp.zero_apply, sub_zero]
  rw [hid, abs_mul, abs_of_pos hn]
  nlinarith only [hc', hn]

end AhlbergHoffman.Strict.Improvement.AnchorOffsetBoundAux
