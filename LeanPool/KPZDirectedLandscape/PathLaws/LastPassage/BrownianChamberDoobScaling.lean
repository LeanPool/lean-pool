/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathConsistency
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTailAux
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSurvivalAsymptotic

/-! Compact path transformations for Brownian chamber scaling. -/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped NNReal ENNReal BigOperators

/-- Positive coordinate scaling preserves the strict chamber, as used in
`brownianChamberDoobPathLaw_apply`. -/
def brownianChamberScale {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (x : BrownianChamber n) : BrownianChamber n :=
  ⟨fun i => (a : ℝ) * x.val i, fun _ _ hij =>
    mul_lt_mul_of_pos_left (x.property hij) (by exact_mod_cast ha)⟩

/-- Parabolic scaling of compact paths, on the actual scaled time window, as
in `brownianChamberDoobPathLaw_apply`. -/
noncomputable def brownianChamberCompactScale {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :
    Fin n → C(Set.Icc (0 : ℝ) ((a ^ 2 * T : ℝ≥0) : ℝ), ℝ) := fun i =>
  ⟨fun u => (a : ℝ) * X i ⟨u.val / (a : ℝ) ^ 2, by
      have hp : 0 < (a : ℝ) ^ 2 := pow_pos (by exact_mod_cast ha) _
      constructor
      · exact div_nonneg u.property.1 hp.le
      · apply (div_le_iff₀ hp).2
        have hu := u.property.2
        simpa only [NNReal.coe_mul, NNReal.coe_pow, mul_comm] using hu⟩,
    by
      apply Continuous.const_mul
      apply (X i).continuous.comp
      exact Continuous.subtype_mk (by fun_prop) _⟩

/-- Evaluation of compact parabolic scaling, from the definition of
`brownianChamberCompactScale`. -/
theorem brownianChamberCompactScale_apply {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) (i : Fin n)
    (u : Set.Icc (0 : ℝ) (((a ^ 2 * T : ℝ≥0) : ℝ))) :
    brownianChamberCompactScale a ha T X i u =
      (a : ℝ) * X i ⟨u.val / (a : ℝ) ^ 2, by
        have hp : 0 < (a : ℝ) ^ 2 := pow_pos (by exact_mod_cast ha) _
        constructor
        · exact div_nonneg u.property.1 hp.le
        · apply (div_le_iff₀ hp).2
          have hu := u.property.2
          simpa only [NNReal.coe_mul, NNReal.coe_pow, mul_comm] using hu⟩ := by
  rfl

/-- Compact parabolic scaling is measurable by evaluation, using
`ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberCompactScale {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) : Measurable (brownianChamberCompactScale (n := n) a ha T) := by
  -- Each output evaluation is a constant multiple of one input evaluation.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  simp only [brownianChamberCompactScale_apply]
  exact ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).const_mul _

/-- Brownian parabolic scaling of a nonnegative path, in the parameterization
of `IsBrownianReal.smul`. -/
noncomputable def brownianWienerScale (c : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => (Real.sqrt c)⁻¹ * w (c * t), by fun_prop⟩

/-- Evaluation of `brownianWienerScale`. -/
theorem brownianWienerScale_apply (c : ℝ≥0) (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    brownianWienerScale c w t = (Real.sqrt c)⁻¹ * w (c * t) := rfl

/-- The path transformation in `IsBrownianReal.smul` is measurable. -/
theorem measurable_brownianWienerScale (c : ℝ≥0) : Measurable (brownianWienerScale c) := by
  -- Each evaluation is a scaled evaluation at the time c * t.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (c * t)).const_mul _

/-- The standard Wiener law is invariant under the scaling of
`IsBrownianReal.smul`, by Brownian path-law uniqueness. -/
theorem standardWienerPathLaw_map_brownianWienerScale (c : ℝ≥0) (hc : c ≠ 0) :
    (DL.standardWienerPathLaw : MeasureTheory.Measure C(ℝ≥0, ℝ)).map
      (brownianWienerScale c) = DL.standardWienerPathLaw := by
  -- Scale the Brownian process and transfer its law to continuous paths.
  have hb : ProbabilityTheory.IsBrownianReal
      (fun t w => brownianWienerScale c w t)
      (DL.standardWienerPathLaw : MeasureTheory.Measure C(ℝ≥0, ℝ)) :=
    DL.standardWienerPathLaw_isBrownian.smul hc
  let W := DL.standardWienerPathLaw.map (brownianWienerScale c)
  have hW : ProbabilityTheory.IsBrownianReal (fun t w => w t)
      (W : MeasureTheory.Measure C(ℝ≥0, ℝ)) :=
    brownian_continuousPath_map _ _ hb
  -- Uniqueness identifies this probability law with the original one.
  have heq := Provider.brownian_coordinate_law_eq W DL.standardWienerPathLaw hW
    DL.standardWienerPathLaw_isBrownian
  exact congrArg (fun ν : MeasureTheory.ProbabilityMeasure C(ℝ≥0, ℝ) =>
    (ν : MeasureTheory.Measure C(ℝ≥0, ℝ))) heq

/-- Independent Wiener rows retain their law under simultaneous scaling, by
`standardWienerPathLaw_map_brownianWienerScale` and `Measure.pi_map_pi`. -/
theorem brownianRowLaw_map_brownianWienerScale (n : ℕ) (c : ℝ≥0) (hc : c ≠ 0) :
    (DL.brownianRowLaw n : MeasureTheory.Measure (Fin n → C(ℝ≥0, ℝ))).map
      (fun w i => brownianWienerScale c (w i)) = DL.brownianRowLaw n := by
  -- Map each independent coordinate, including the empty product.
  change (MeasureTheory.Measure.pi (fun _ : Fin n =>
    (DL.standardWienerPathLaw : MeasureTheory.Measure C(ℝ≥0, ℝ)))).map _ = _
  rw [MeasureTheory.Measure.pi_map_pi (fun _ => (measurable_brownianWienerScale c).aemeasurable)]
  simp only [standardWienerPathLaw_map_brownianWienerScale c hc, DL.brownianRowLaw]
  rfl

/-- Scaling with time factor `a⁻²` has spatial factor `a`, by
`brownianWienerScale_apply`. -/
theorem brownianWienerScale_inv_sq_apply (a : ℝ≥0) (ha : 0 < a)
    (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    brownianWienerScale (a ^ 2)⁻¹ w t = (a : ℝ) * w (t / a ^ 2) := by
  -- The inverse square root cancels the positive spatial scale.
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [brownianWienerScale_apply, NNReal.coe_inv, NNReal.coe_pow,
    Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos ha', inv_inv, div_eq_inv_mul]

/-- Positive scaling cancels from the Vandermonde ratio, by
`vandermonde_det_mul_start`. -/
theorem brownianChamber_vandermonde_ratio_scale {n : ℕ} (a : ℝ) (ha : 0 < a)
    (x y : Fin n → ℝ) :
    (Matrix.vandermonde (fun i => a * y i)).det /
      (Matrix.vandermonde (fun i => a * x i)).det =
        (Matrix.vandermonde y).det / (Matrix.vandermonde x).det := by
  -- Extract the same nonzero factor from both determinants.
  rw [vandermonde_det_mul_start, vandermonde_det_mul_start]
  have h : (∏ k : Fin n, a ^ k.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (ne_of_gt ha)
  exact mul_div_mul_left _ _ h

/-- Compact Brownian windows transform with their Wiener rows, by
`brownianChamberPath` and `brownianWienerScale_inv_sq_apply`. -/
theorem brownianChamberCompactScale_path {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (x : Fin n → ℝ) (w : Fin n → C(ℝ≥0, ℝ)) :
    brownianChamberCompactScale a ha T (fun i => brownianChamberPath T (x i) (w i)) =
      (fun i => brownianChamberPath (a ^ 2 * T) ((a : ℝ) * x i)
        (brownianWienerScale (a ^ 2)⁻¹ (w i))) := by
  -- Evaluate both paths at the same point in the scaled window.
  funext i
  ext u
  rw [brownianChamberCompactScale_apply]
  let t : ℝ≥0 := ⟨u.val, u.property.1⟩
  have h := brownianWienerScale_inv_sq_apply a ha (w i) t
  have htime : (t / a ^ 2 : ℝ≥0) =
      (⟨u.val / (a : ℝ) ^ 2, div_nonneg u.property.1 (sq_nonneg _)⟩ : ℝ≥0) := by
    apply NNReal.eq
    change ((t / a ^ 2 : ℝ≥0) : ℝ) = u.val / (a : ℝ) ^ 2
    with_unfolding_all rfl
  rw [htime] at h
  dsimp only [t] at h
  change (a : ℝ) * (x i + w i ⟨_, _⟩) = (a : ℝ) * x i +
    brownianWienerScale (a ^ 2)⁻¹ (w i) ⟨u.val, u.property.1⟩
  rw [h, mul_add]

/-- Scaling a compact window preserves strict survival, by
`brownianChamberCompactScale_apply` and positivity of the scale. -/
theorem brownianChamberCompactScale_survival_iff {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :
    (∀ u, StrictMono (fun i => brownianChamberCompactScale a ha T X i u)) ↔
      (∀ t, StrictMono (fun i => X i t)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hp : 0 < (a : ℝ) ^ 2 := pow_pos ha' _
  constructor
  · -- Every original time has a corresponding scaled time.
    intro h t
    let u : Set.Icc (0 : ℝ) ((a ^ 2 * T : ℝ≥0) : ℝ) :=
      ⟨(a : ℝ) ^ 2 * t.val, mul_nonneg hp.le t.property.1, by
        have ht := mul_le_mul_of_nonneg_left t.property.2 hp.le
        simpa only [NNReal.coe_mul, NNReal.coe_pow] using ht⟩
    have hu := h u
    intro i j hij
    have hh := hu hij
    dsimp only at hh
    rw [brownianChamberCompactScale_apply, brownianChamberCompactScale_apply] at hh
    have he : (⟨u.val / (a : ℝ) ^ 2, div_nonneg u.property.1 hp.le,
        (div_le_iff₀ hp).2 (by
          have hu' := u.property.2
          simpa only [NNReal.coe_mul, NNReal.coe_pow, mul_comm] using hu')⟩ :
        Set.Icc (0 : ℝ) T) = t := by
      apply Subtype.ext
      dsimp only [u]
      exact mul_div_cancel_left₀ t.val (ne_of_gt hp)
    rw [he] at hh
    change (a : ℝ) * X i t < (a : ℝ) * X j t at hh
    nlinarith only [hh, ha']
  · -- Every scaled time maps back into the original window.
    intro h u i j hij
    dsimp only
    rw [brownianChamberCompactScale_apply, brownianChamberCompactScale_apply]
    exact mul_lt_mul_of_pos_left (h _ hij) ha'

/-- The compact unconditioned Brownian path kernel scales with its actual
window, by `brownianRowLaw_map_brownianWienerScale`. -/
theorem brownianChamberPathsKernel_map_scale {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (x : Fin n → ℝ) :
    (brownianChamberPathsKernel n T x).map (brownianChamberCompactScale a ha T) =
      brownianChamberPathsKernel n (a ^ 2 * T) (fun i => (a : ℝ) * x i) := by
  let F := fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath T (x i) (w i)
  let G := fun (w : Fin n → C(ℝ≥0, ℝ)) i =>
    brownianChamberPath (a ^ 2 * T) ((a : ℝ) * x i) (w i)
  let R := fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianWienerScale (a ^ 2)⁻¹ (w i)
  have hF : Measurable F := (continuous_brownianChamberPaths_joint T).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (continuous_brownianChamberPaths_joint (a ^ 2 * T)).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_brownianWienerScale _).comp (measurable_pi_apply i)
  have hpaths (S : ℝ≥0) (z : Fin n → ℝ) :
      brownianChamberPathsKernel n S z =
        (DL.brownianRowLaw n : MeasureTheory.Measure (Fin n → C(ℝ≥0, ℝ))).map
          (fun w i => brownianChamberPath S (z i) (w i)) := by
    rw [brownianChamberPathsKernel_apply]
    symm
    exact MeasureTheory.Measure.pi_map_pi (fun i =>
      ((continuous_brownianChamberPath_joint S).measurable.comp
        (measurable_const.prodMk measurable_id)).aemeasurable)
  -- Commute the row map through the compact window and use Brownian scaling.
  rw [hpaths T x, hpaths (a ^ 2 * T), MeasureTheory.Measure.map_map
    (measurable_brownianChamberCompactScale a ha T) hF]
  have hcomp : (brownianChamberCompactScale a ha T) ∘ F = G ∘ R := by
    funext w
    exact brownianChamberCompactScale_path a ha T x w
  rw [hcomp, ← MeasureTheory.Measure.map_map hG hR,
    brownianRowLaw_map_brownianWienerScale n _ (inv_ne_zero (pow_ne_zero _ (ne_of_gt ha)))]

/-- Terminal evaluation commutes with compact scaling, by
`brownianChamberCompactScale_apply`. -/
theorem brownianChamberEndpoint_compactScale {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :
    brownianChamberEndpoint (a ^ 2 * T) (brownianChamberCompactScale a ha T X) =
      fun i => (a : ℝ) * brownianChamberEndpoint T X i := by
  -- The scaled endpoint maps back to the original endpoint.
  funext i
  change brownianChamberCompactScale a ha T X i ⟨(a ^ 2 * T : ℝ≥0), (a ^ 2 * T).val_nonneg,
      le_rfl⟩ = _
  rw [brownianChamberCompactScale_apply]
  congr 2
  apply Subtype.ext
  change ((a ^ 2 * T : ℝ≥0) : ℝ) / (a : ℝ) ^ 2 = T
  rw [NNReal.coe_mul, NNReal.coe_pow]
  exact mul_div_cancel_left₀ (T : ℝ) (ne_of_gt (pow_pos (by exact_mod_cast ha) _))

/-- The literal compact Doob law scales parabolically, using
`brownianChamberPathsKernel_map_scale` and its Vandermonde tilt. -/
theorem brownianChamberDoobPathLaw_map_scale {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (x : BrownianChamber n) :
    (brownianChamberDoobPathLaw T x).map (brownianChamberCompactScale a ha T) =
      brownianChamberDoobPathLaw (a ^ 2 * T) (brownianChamberScale a ha x) := by
  let S := brownianChamberCompactScale (n := n) a ha T
  let F := fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath T (x.val i) (w i)
  let G := fun (w : Fin n → C(ℝ≥0, ℝ)) i =>
    brownianChamberPath (a ^ 2 * T) ((a : ℝ) * x.val i) (w i)
  let R := fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianWienerScale (a ^ 2)⁻¹ (w i)
  have hS : Measurable S := measurable_brownianChamberCompactScale a ha T
  have hG : Measurable G := (continuous_brownianChamberPaths_joint (a ^ 2 * T)).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_brownianWienerScale _).comp (measurable_pi_apply i)
  let V := fun Y : Fin n → C(Set.Icc (0 : ℝ) ((a ^ 2 * T : ℝ≥0) : ℝ), ℝ) =>
    ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint (a ^ 2 * T) Y)).det /
      (Matrix.vandermonde (brownianChamberScale a ha x).val).det)
  have hV : Measurable V := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun X : Fin n → C(Set.Icc (0 : ℝ) ((a ^ 2 * T : ℝ≥0) : ℝ), ℝ) =>
      X i ⟨a ^ 2 * T, (a ^ 2 * T).val_nonneg, le_rfl⟩ ^ (j : ℕ))
    fun_prop
  -- Evaluate both laws on an arbitrary measurable event.
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hS hE, brownianChamberDoobPathLaw_apply _ _ _ (hS hE),
    brownianChamberDoobPathLaw_apply _ _ _ hE]
  let A : Set (Fin n → C(ℝ≥0, ℝ)) :=
    {w | G w ∈ E ∧ ∀ t : ℝ≥0, t ≤ a ^ 2 * T →
      StrictMono (fun i => (a : ℝ) * x.val i + w i t)}
  have hA : MeasurableSet A := by
    have heq : A = G ⁻¹' (E ∩ brownianChamberSurvival (a ^ 2 * T)) := by
      ext w
      exact and_congr_right fun _ => (brownianChamber_survival_iff _ _ w).symm
    rw [heq]
    exact (hE.inter measurableSet_ordered_paths).preimage hG
  -- The transformed row gives exactly the scaled path and survival event.
  have hset : R ⁻¹' A = {w : Fin n → C(ℝ≥0, ℝ) |
      S (F w) ∈ E ∧ ∀ t : ℝ≥0, t ≤ T →
        StrictMono (fun i => x.val i + w i t)} := by
    ext w
    have hp : S (F w) = G (R w) := brownianChamberCompactScale_path a ha T x.val w
    change (G (R w) ∈ E ∧ _) ↔ (S (F w) ∈ E ∧ _)
    rw [← hp]
    have hs : (∀ u, StrictMono (fun i => G (R w) i u)) ↔
        (∀ u, StrictMono (fun i => F w i u)) := by
      rw [← hp]
      exact brownianChamberCompactScale_survival_iff a ha T (F w)
    exact and_congr_right fun _ =>
      (brownianChamber_survival_iff _ _ (R w)).symm.trans
        (hs.trans (brownianChamber_survival_iff T x.val w))
  -- Endpoint scaling cancels the common Vandermonde factor.
  have hweight (w : Fin n → C(ℝ≥0, ℝ)) :
      V (G (R w)) = ENNReal.ofReal ((Matrix.vandermonde (fun i => x.val i + w i T)).det /
        (Matrix.vandermonde x.val).det) := by
    have hp : S (F w) = G (R w) := brownianChamberCompactScale_path a ha T x.val w
    rw [← hp]
    dsimp only [V, S, brownianChamberScale]
    rw [brownianChamberEndpoint_compactScale,
      brownianChamber_vandermonde_ratio_scale (a : ℝ) (by exact_mod_cast ha)]
    rfl
  -- Change variables on the row law, which is invariant under Wiener scaling.
  change _ = ∫⁻ w in A, V (G w) ∂(DL.brownianRowLaw n)
  have hmap : (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map R =
      DL.brownianRowLaw n :=
    brownianRowLaw_map_brownianWienerScale n _ (inv_ne_zero (pow_ne_zero _ (ne_of_gt ha)))
  conv_rhs => rw [← hmap, setLIntegral_map hA (show Measurable (fun w => V (G w)) from hV.comp hG)
    hR, hset]
  apply lintegral_congr
  intro w
  exact (hweight w).symm

end PathLaws
