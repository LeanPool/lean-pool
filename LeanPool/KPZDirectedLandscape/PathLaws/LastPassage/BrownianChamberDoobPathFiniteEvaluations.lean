/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceWindows
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntrancePositiveTimePath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobFiniteLaws

/-! # Finite evaluations of Brownian chamber paths -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- A surviving prefix event and a nonnegative suffix test obey the joint cut
identity, by `brownianChamber_position_increment_restrict` and
`brownianChamber_suffix_test_product_integral`. -/
theorem brownianChamber_prefix_suffix_test_integral {n : ℕ} (s q : ℝ≥0)
    (x : BrownianChamber n) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (hE : MeasurableSet E)
    (f : (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let A := {w : Fin n → C(ℝ≥0, ℝ) |
      (fun i => brownianChamberPath s (x.val i) (w i)) ∈ E ∧
      ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x.val i + w i t)}
    let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x.val i + w i s
    let J := fun w => (U w, brownianVectorIncrementPathOn q s w)
    let G := brownianChamberPathFromIncrement (n := n) q
    let S := G ⁻¹' brownianChamberSurvival q
    (∫⁻ p, S.indicator (fun p => ENNReal.ofReal
      ((Matrix.vandermonde (brownianChamberEndpoint q (G p))).det /
        (Matrix.vandermonde x.val).det) * f (G p)) p ∂((P.restrict A).map J)) =
      ∫⁻ y, if hy : StrictMono y then
        ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det) *
          ∫⁻ X, f X ∂(brownianChamberDoobPathKernel n q ⟨y, hy⟩)
        else 0 ∂((P.restrict A).map U) := by
  intro P A U J G S
  -- The prefix event and survival are measurable at the cut.
  have hA : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] A := by
    simpa only [Set.mem_univ, and_true] using
      brownianChamber_prefix_event_measurable s x.val E hE Set.univ MeasurableSet.univ
  -- Restart the Wiener increments and integrate the suffix at each cut position.
  rw [brownianChamber_position_increment_restrict s q x.val A hA]
  exact brownianChamber_suffix_test_product_integral q x ((P.restrict A).map U)
    (brownianChamber_prefix_position_ae s x.val E hE) f hf

/-- The cut position weighted on a measurable prefix event is the endpoint
image of the restricted compact Doob law, by `brownianChamberDoobPathLaw_apply`.
This identity also holds when the duration or rank is zero. -/
theorem brownianChamber_weighted_prefix_position_law {n : ℕ} (s : ℝ≥0)
    (x : BrownianChamber n) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (hE : MeasurableSet E) :
    ((((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).restrict
      {w | (fun i => brownianChamberPath s (x.val i) (w i)) ∈ E ∧
        ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x.val i + w i t)}).map
        (fun w i => x.val i + w i s)).withDensity (fun y => ENNReal.ofReal
          ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det))) =
      ((brownianChamberDoobPathLaw s x).restrict E).map (brownianChamberEndpoint s) := by
  let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x.val i + w i s
  let R := fun y : Fin n → ℝ => ENNReal.ofReal
    ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)
  have hU : Measurable U := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x.val i)
  have he : Measurable (brownianChamberEndpoint (n := n) s) := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hR : Measurable R := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  -- Test the endpoint image against an arbitrary measurable set.
  ext B hB
  rw [withDensity_apply _ hB, setLIntegral_map hB hR hU,
    Measure.restrict_restrict (hU hB), Measure.map_apply he hB,
    Measure.restrict_apply (he hB), brownianChamberDoobPathLaw_apply _ _ _
      ((he hB).inter hE)]
  congr 2
  ext w
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  tauto

/-- A prefix event and suffix event under the compact Doob law have the joint
cut formula, using the restart interface `brownianChamber_position_increment_restrict`
and `brownianChamber_suffix_test_product_integral` (DOV SS:brownian). -/
theorem brownianChamberDoobPathLaw_prefix_suffix {n : ℕ} (s q : ℝ≥0)
    (x : BrownianChamber n) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (F : Set (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)))
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    brownianChamberDoobPathLaw (s + q) x
      ((brownianChamberPathRestrict s q) ⁻¹' E ∩
        (brownianChamberPathSuffix s q) ⁻¹' F) =
      ∫⁻ X in E, if h : StrictMono (brownianChamberEndpoint s X) then
        brownianChamberDoobPathKernel n q ⟨brownianChamberEndpoint s X, h⟩ F
        else 0 ∂brownianChamberDoobPathLaw s x := by
  classical
  let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  let A := {w : Fin n → C(ℝ≥0, ℝ) |
    (fun i => brownianChamberPath s (x.val i) (w i)) ∈ E ∧
    ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x.val i + w i t)}
  let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x.val i + w i s
  let J := fun w => (U w, brownianVectorIncrementPathOn q s w)
  let G := brownianChamberPathFromIncrement (n := n) q
  let S := G ⁻¹' brownianChamberSurvival q
  let R := fun y : Fin n → ℝ => ENNReal.ofReal
    ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)
  let K := fun y : Fin n → ℝ => if hy : StrictMono y then
    brownianChamberDoobPathKernel n q ⟨y, hy⟩ F else 0
  let H := S.indicator (fun p => R (brownianChamberEndpoint q (G p)) * F.indicator 1 (G p))
  have hU : Measurable U := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x.val i)
  have hJ : Measurable J := by
    exact hU.prodMk (measurable_brownianVectorIncrementPathOn_stopping_provider q
      (fun _ => s) (isStoppingTime_const _ _))
  have hG : Measurable G := measurable_brownianChamberPathFromIncrement q
  have hS : MeasurableSet S := measurableSet_ordered_paths.preimage hG
  have he (t : ℝ≥0) : Measurable (brownianChamberEndpoint (n := n) t) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hR : Measurable R := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  have hK : Measurable K := (Kernel.measurable_coe _ hF).dite measurable_const
    (measurableSet_brownian_chamber n)
  have hH : Measurable H := ((hR.comp (he q |>.comp hG)).mul
    ((measurable_const.indicator hF).comp hG)).indicator hS
  -- The restart law retains the full prefix event and integrates the suffix.
  have hcut : (∫⁻ p, H p ∂((P.restrict A).map J)) =
      ∫⁻ y, R y * K y ∂((P.restrict A).map U) := by
    simpa only [H, R, K, mul_dite, mul_zero, lintegral_indicator_one hF] using
      brownianChamber_prefix_suffix_test_integral s q x E hE (F.indicator 1)
        (measurable_const.indicator hF)
  -- The prefix tilt is the literal restricted compact law at its endpoint.
  change (∫⁻ p, H p ∂((P.restrict A).map J)) =
    ∫⁻ y, (R * K) y ∂((P.restrict A).map U) at hcut
  rw [← lintegral_withDensity_eq_lintegral_mul _ hR hK,
    brownianChamber_weighted_prefix_position_law s x E hE,
    lintegral_map hK (he s)] at hcut
  rw [lintegral_map hH hJ] at hcut
  -- Reconstruct the suffix and combine its survival with prefix survival.
  have hsurv (w : Fin n → C(ℝ≥0, ℝ)) : J w ∈ S ↔
      ∀ t : ℝ≥0, t ≤ q → StrictMono
        (fun i => (x.val i + w i s) + (w i (s + t) - w i s)) := by
    constructor
    · intro h t ht; exact h ⟨t, t.val_nonneg, ht⟩
    · intro h t; exact h ⟨t.val, t.property.1⟩ t.property.2
  have hind : (fun w => H (J w)) = (J ⁻¹' S ∩ (G ∘ J) ⁻¹' F).indicator
      (fun w => R (fun i => x.val i + w i (s + q))) := by
    funext w
    have hend : brownianChamberEndpoint q (G (J w)) =
        fun i => x.val i + w i (s + q) := by
      funext i; change (x.val i + w i s) + (w i (s + q) - w i s) = _; ring
    by_cases hs : J w ∈ S <;> by_cases ht : G (J w) ∈ F <;> simp [H, hend, hs, ht]
  rw [hind, lintegral_indicator (hS.preimage hJ |>.inter (hF.preimage (hG.comp hJ))),
    Measure.restrict_restrict (hS.preimage hJ |>.inter (hF.preimage (hG.comp hJ)))] at hcut
  rw [brownianChamberDoobPathLaw_apply _ _ _
    (((measurable_brownianChamberPathRestrict s q) hE).inter
      ((measurable_brownianChamberPathSuffix s q) hF))]
  convert hcut using 1
  congr 2
  ext w
  have hp : brownianChamberPathRestrict s q
      (fun i => brownianChamberPath (s + q) (x.val i) (w i)) =
      (fun i => brownianChamberPath s (x.val i) (w i)) := rfl
  have hgJ : (G ∘ J) w = brownianChamberPathSuffix s q
      (fun i => brownianChamberPath (s + q) (x.val i) (w i)) :=
    (brownianChamberPathSuffix_wiener s q x.val w).symm
  simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, hp, hgJ,
    hsurv, brownianChamber_survival_split]
  tauto

/-- The joint prefix and terminal-position law uses the Doob transition at the
literal prefix endpoint, by `brownianChamberDoobPathLaw_prefix_suffix` and
`brownianChamberDoobPathKernel_endpoint`. -/
theorem brownianChamberDoobPathLaw_prefix_endpoint {n : ℕ} (s q : ℝ≥0)
    (x : BrownianChamber n) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (B : Set (Fin n → ℝ)) (hE : MeasurableSet E) (hB : MeasurableSet B) :
    brownianChamberDoobPathLaw (s + q) x
      ((brownianChamberPathRestrict s q) ⁻¹' E ∩
        (brownianChamberEndpoint (s + q)) ⁻¹' B) =
      ∫⁻ X in E, if h : StrictMono (brownianChamberEndpoint s X) then
        brownianChamberDoobKernel q ⟨brownianChamberEndpoint s X, h⟩
          ((Subtype.val : BrownianChamber n → Fin n → ℝ) ⁻¹' B)
        else 0 ∂brownianChamberDoobPathLaw s x := by
  classical
  have he (t : ℝ≥0) : Measurable (brownianChamberEndpoint (n := n) t) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Evaluate the suffix at its terminal time and transfer its law to the kernel.
  have h := brownianChamberDoobPathLaw_prefix_suffix s q x E
    ((brownianChamberEndpoint q) ⁻¹' B) hE ((he q) hB)
  have hclock (X : Fin n → C(Set.Icc (0 : ℝ) (s + q), ℝ)) :
      brownianChamberEndpoint q (brownianChamberPathSuffix s q X) =
        brownianChamberEndpoint (s + q) X := by
    funext i
    rfl
  simp only [Set.preimage_preimage] at h
  rw [show (fun X => brownianChamberEndpoint q (brownianChamberPathSuffix s q X)) =
    brownianChamberEndpoint (s + q) from funext hclock] at h
  rw [h]
  apply lintegral_congr
  intro X
  split
  next hX =>
    have hm := congrArg (fun μ : Measure (Fin n → ℝ) => μ B)
      (brownianChamberDoobPathKernel_endpoint q ⟨brownianChamberEndpoint s X, hX⟩)
    rw [Measure.map_apply (he q) hB, Measure.map_apply measurable_subtypeVal hB] at hm
    exact hm
  next => rfl

/-- The literal positive-time evaluation has the entrance distribution, by
`brownianChamberEntranceWindow_endpoint` and the zero-duration window
characterization of `existsUnique_brownianChamberEntranceContinuousLaw`
(DOV SS:brownian). -/
theorem brownianChamberEntranceContinuousLaw_eval {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) =
          brownianChamberEntranceWindow n a q)
    (t : ℝ≥0) (ht : 0 < t) :
    (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
      (fun X i => X i ⟨t, ht⟩) =
      (brownianChamberEntranceMeasure n t).map
        (Subtype.val : BrownianChamber n → Fin n → ℝ) := by
  have he : Measurable (brownianChamberEndpoint (n := n) 0) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Restrict to the zero-duration window and evaluate its endpoint.
  have h := congrArg (fun μ => μ.map (brownianChamberEndpoint (n := n) 0)) (hP t 0 ht)
  rw [Measure.map_map he (measurable_brownianChamberEntranceGlobalRestrict t 0 ht),
    brownianChamberEntranceWindow_endpoint n t 0 ht, add_zero] at h
  convert h using 1
  congr 1
  funext X i
  change X i ⟨t, ht⟩ = X i ⟨⟨(t : ℝ) + 0, _⟩, _⟩
  congr 2
  exact NNReal.eq (add_zero (t : ℝ)).symm

/-- A single literal positive-time evaluation has the ambient image of the
one-coordinate entrance history, by `brownianChamberEntranceContinuousLaw_eval`
and `brownianChamberEntranceHistoryLaw_one` (DOV SS:brownian). -/
theorem brownianChamberEntranceContinuousLaw_one_history {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) =
          brownianChamberEntranceWindow n a q)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) :
    (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
      (fun X (_ : Fin 1) i => X i ⟨t 0, ht⟩) =
      (brownianChamberEntranceHistoryLaw n t 1).map
        (fun Y j => (Y j).val) := by
  let e := fun X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) => fun i => X i ⟨t 0, ht⟩
  let c := fun y : Fin n → ℝ => fun _ : Fin 1 => y
  let v := fun Y : Fin 1 → BrownianChamber n => fun j => (Y j).val
  let d := fun y : BrownianChamber n => fun _ : Fin 1 => y
  have he : Measurable e := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hc : Measurable c := Measurable.of_eval fun _ => measurable_id
  have hv : Measurable v := Measurable.of_eval fun j =>
    measurable_subtypeVal.comp (measurable_pi_apply j)
  have hd : Measurable d := Measurable.of_eval fun _ => measurable_id
  -- Apply the singleton-history embedding to the literal one-time marginal.
  change Measure.map (c ∘ e) (P : Measure _) = Measure.map v _
  rw [← Measure.map_map hc he, brownianChamberEntranceContinuousLaw_eval P hP (t 0) ht,
    brownianChamberEntranceHistoryLaw_one n t ht, Measure.map_map hv hd,
    Measure.map_map hc measurable_subtypeVal]
  rfl

/-- The empty positive-time observation is the ambient image of the empty
entrance history, by `brownianChamberEntranceHistoryLaw`. -/
theorem brownianChamberEntranceContinuousLaw_empty_history {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (t : ℕ → ℝ≥0) :
    (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
      (fun _ => (Fin.elim0 : Fin 0 → Fin n → ℝ)) =
      (brownianChamberEntranceHistoryLaw n t 0).map (fun Y j => (Y j).val) := by
  have hv : Measurable (fun Y : Fin 0 → BrownianChamber n => fun j => (Y j).val) :=
    Measurable.of_eval fun j => Fin.elim0 j
  -- Both empty histories are the unit mass at the unique empty vector.
  change _ = (Measure.dirac (Fin.elim0 : Fin 0 → BrownianChamber n)).map _
  rw [Measure.map_dirac' hv]
  have hempty : (fun j : Fin 0 => ((Fin.elim0 : Fin 0 → BrownianChamber n) j).val) =
      (Fin.elim0 : Fin 0 → Fin n → ℝ) := Subsingleton.elim _ _
  rw [hempty]
  rw [Measure.map_const, measure_univ, one_smul]

private theorem entranceWindow_prefix_endpoint {n : ℕ} (a s q : ℝ≥0)
    {E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))} {B : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) (hB : MeasurableSet B) :
    brownianChamberEntranceWindow n a (s + q)
      ((brownianChamberPathRestrict s q) ⁻¹' E ∩
        brownianChamberEndpoint (s + q) ⁻¹' B) =
      ∫⁻ X in E, if h : StrictMono (brownianChamberEndpoint s X) then
        brownianChamberDoobKernel q ⟨brownianChamberEndpoint s X, h⟩
          ((Subtype.val : BrownianChamber n → Fin n → ℝ) ⁻¹' B)
        else 0 ∂brownianChamberEntranceWindow n a s := by
  classical
  let K := fun y : Fin n → ℝ => if hy : StrictMono y then
    brownianChamberDoobKernel q ⟨y, hy⟩ (Subtype.val ⁻¹' B) else 0
  have hK : Measurable K :=
    (Kernel.measurable_coe _ (measurable_subtypeVal hB)).dite measurable_const
      (measurableSet_brownian_chamber n)
  have he (u : ℝ≥0) : Measurable (brownianChamberEndpoint (n := n) u) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hA : MeasurableSet ((brownianChamberPathRestrict s q) ⁻¹' E ∩
      brownianChamberEndpoint (s + q) ⁻¹' B) :=
    ((measurable_brownianChamberPathRestrict s q) hE).inter (he _ hB)
  -- Mix the joint cut formula over the exact entrance distribution.
  change _ = ∫⁻ X in E, (K ∘ brownianChamberEndpoint s) X ∂_
  rw [← lintegral_indicator hE, brownianChamberEntranceWindow, brownianChamberEntranceWindow,
    Measure.bind_apply hA (Kernel.aemeasurable _), Measure.lintegral_bind (Kernel.aemeasurable _)
      (((hK.comp (he s)).indicator hE).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [lintegral_indicator hE, brownianChamberDoobPathKernel_apply,
    brownianChamberDoobPathKernel_apply]
  exact brownianChamberDoobPathLaw_prefix_endpoint s q x E B hE hB

/-- The literal positive-time observations have the ambient image of the entrance
history, by the joint compact cut and `brownianChamberEntranceHistoryLaw`
(DOV SS:brownian). -/
theorem brownianChamberEntranceContinuousLaw_history {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) =
          brownianChamberEntranceWindow n a q)
    (t : ℕ → ℝ≥0) (k : ℕ) (ht : ∀ j : Fin (k + 1), 0 < t j)
    (hm : StrictMono (fun j : Fin (k + 1) => t j)) :
    (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
      (fun X (j : Fin (k + 1)) i => X i ⟨t j, ht j⟩) =
      (brownianChamberEntranceHistoryLaw n t (k + 1)).map
        (fun Y j => (Y j).val) := by
  classical
  induction k with
  | zero =>
    -- The initial observation is the entrance measure.
    convert brownianChamberEntranceContinuousLaw_one_history P hP t (ht 0) using 2
    funext X j i
    have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    rfl
  | succ k ih =>
    let a := t 0
    let s := t k - a
    let q := t (k + 1) - t k
    have ha : 0 < a := ht 0
    have hat : ∀ j : Fin (k + 2), a ≤ t j := fun j => hm.monotone (Fin.zero_le j)
    have has : a + s = t k := add_tsub_cancel_of_le (hat (Fin.last k).castSucc)
    have hsq : t k + q = t (k + 1) :=
      add_tsub_cancel_of_le (hm.monotone (by exact Fin.le_last (Fin.last k).castSucc))
    have ht₀ : ∀ j : Fin (k + 1), 0 < t j := fun j => ht j.castSucc
    have hmono₀ : StrictMono (fun j : Fin (k + 1) => t j) := fun _ _ h =>
      hm (Fin.castSucc_lt_castSucc_iff.mpr h)
    let e := fun X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) =>
      fun (j : Fin (k + 1)) i => X i ⟨t j, ht₀ j⟩
    let z := fun X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) => fun i =>
      X i ⟨t (k + 1), ht (Fin.last (k + 1))⟩
    let v := fun Y : Fin (k + 1) → BrownianChamber n => fun j => (Y j).val
    let w := fun y : BrownianChamber n => y.val
    let μ := brownianChamberEntranceHistoryLaw n t (k + 1)
    let κ := brownianChamberEntranceHistoryKernel n t (k + 1)
    let : IsProbabilityMeasure μ := brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ha _
    let : IsMarkovKernel κ := brownianChamberEntranceHistoryKernel_isMarkov n t ha _
    have he : Measurable e := Measurable.of_eval fun _ => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    have hz : Measurable z := Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    have hv : Measurable v := Measurable.of_eval fun j =>
      measurable_subtypeVal.comp (measurable_pi_apply j)
    have hw : Measurable w := measurable_subtypeVal
    have hrel (j : Fin (k + 1)) : t j - a ≤ s :=
      tsub_le_tsub_right (hmono₀.monotone (Fin.le_last j)) _
    let c := fun (j : Fin (k + 1)) =>
      (⟨(↑(t j - a) : ℝ), (t j - a).val_nonneg, by exact_mod_cast hrel j⟩ : Set.Icc (0 : ℝ) s)
    let d := fun X : Fin n → C(Set.Icc (0 : ℝ) s, ℝ) =>
      fun (j : Fin (k + 1)) i => X i (c j)
    have hd : Measurable d := Measurable.of_eval fun _ => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    -- Translate each relative evaluation to its literal positive clock.
    have heq : d ∘ brownianChamberEntranceGlobalRestrict a s ha = e := by
      funext X j i
      apply congrArg (X i)
      apply Subtype.ext
      apply NNReal.eq
      change (a : ℝ) + (↑(t j - a) : ℝ) = (t j : ℝ)
      exact_mod_cast (add_tsub_cancel_of_le (hat j.castSucc))
    have hcut : brownianChamberPathRestrict (n := n) s q ∘
        brownianChamberEntranceGlobalRestrict a (s + q) ha =
        brownianChamberEntranceGlobalRestrict a s ha := rfl
    have hzeq : brownianChamberEndpoint (s + q) ∘
        brownianChamberEntranceGlobalRestrict a (s + q) ha = z := by
      funext X i
      apply congrArg (X i)
      apply Subtype.ext
      apply NNReal.eq
      change (a : ℝ) + (↑(s + q) : ℝ) = (t (k + 1) : ℝ)
      exact_mod_cast (show a + (s + q) = t (k + 1) by rw [← add_assoc, has, hsq])
    have hdmap : (brownianChamberEntranceWindow n a s).map d = μ.map v := by
      rw [← hP a s ha, Measure.map_map hd (measurable_brownianChamberEntranceGlobalRestrict _ _ _),
        heq]
      exact ih ht₀ hmono₀
    -- Identify the joint law before appending the last coordinate.
    have hpair : (P : Measure _).map (fun X => (e X, z X)) =
        (μ ⊗ₘ κ).map (Prod.map v w) := by
      apply Measure.ext_prod
      intro A B hA hB
      let K := fun y : Fin n → ℝ => if hy : StrictMono y then
        brownianChamberDoobKernel q ⟨y, hy⟩ (w ⁻¹' B) else 0
      have hK : Measurable K :=
        (Kernel.measurable_coe _ (hw hB)).dite measurable_const
          (measurableSet_brownian_chamber n)
      have hpre : (fun X => (e X, z X)) ⁻¹' (A ×ˢ B) =
          brownianChamberEntranceGlobalRestrict a (s + q) ha ⁻¹'
            ((brownianChamberPathRestrict s q) ⁻¹' (d ⁻¹' A) ∩
              brownianChamberEndpoint (s + q) ⁻¹' B) := by
        ext X
        have hp := congrFun hcut X
        have h₁ := congrFun heq X
        have h₂ := congrFun hzeq X
        simp only [Function.comp_apply] at hp h₁ h₂
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, hp, h₁, h₂]
      have hend : Measurable (brownianChamberEndpoint (n := n) (s + q)) :=
        Measurable.of_eval fun i =>
          (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
      rw [Measure.map_apply (he.prodMk hz) (hA.prod hB), hpre,
        ← Measure.map_apply (measurable_brownianChamberEntranceGlobalRestrict _ _ _)
          (((measurable_brownianChamberPathRestrict s q) (hd hA)).inter
            (hend hB)),
        hP, entranceWindow_prefix_endpoint a s q (hd hA) hB]
      rw [Measure.map_apply (hv.prodMap hw) (hA.prod hB)]
      change _ = (μ ⊗ₘ κ) ((v ⁻¹' A) ×ˢ (w ⁻¹' B))
      rw [Measure.compProd_apply_prod (hv hA) (hw hB)]
      change (∫⁻ X in d ⁻¹' A, K (brownianChamberEndpoint s X)
        ∂brownianChamberEntranceWindow n a s) = _
      let test := K ∘ (fun Y : Fin (k + 1) → Fin n → ℝ => Y (Fin.last k))
      have htest : Measurable test := hK.comp (measurable_pi_apply _)
      change (∫⁻ X in d ⁻¹' A, test (d X) ∂brownianChamberEntranceWindow n a s) = _
      rw [← setLIntegral_map hA htest hd, hdmap, setLIntegral_map hA htest hv]
      apply lintegral_congr
      intro Y
      dsimp only [test, Function.comp_apply, K, v]
      have hy : StrictMono ((Y (Fin.last k)).val) := (Y (Fin.last k)).property
      rw [dite_eq_left hy]
      rfl
    let append := fun p : (Fin (k + 1) → Fin n → ℝ) × (Fin n → ℝ) =>
      (Fin.snoc p.1 p.2 : Fin (k + 2) → Fin n → ℝ)
    have happ : Measurable append := (continuous_fst.finSnoc continuous_snd).measurable
    -- Appending the new coordinate recovers the accepted history recurrence.
    have h := congrArg (fun ν : Measure _ => ν.map append) hpair
    rw [Measure.map_map happ (he.prodMk hz), Measure.map_map happ (hv.prodMap hw)] at h
    have hval : Measurable (fun Y : Fin (k + 2) → BrownianChamber n => fun j => (Y j).val) :=
      Measurable.of_eval fun j => measurable_subtypeVal.comp (measurable_pi_apply j)
    rw [brownianChamberEntranceHistoryLaw, Measure.map_map hval (measurable_snoc_history n _)]
    convert h using 2
    · funext X j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [Function.comp_apply, append, Fin.snoc_last, z, Fin.val_last]
      · simp only [Function.comp_apply, append, Fin.snoc_castSucc, e, Fin.val_castSucc]
    · funext Y j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [Function.comp_apply, append, Fin.snoc_last, Prod.map_snd, w]
      · simp only [Function.comp_apply, append, Fin.snoc_castSucc, Prod.map_fst, v]

/-- A measurable nonnegative suffix test on a prefix event integrates against
the compact Doob kernel from the cut position, by
`brownianChamberDoobPathLaw_prefix_suffix` (DOV SS:brownian). -/
theorem brownianChamberDoobPathLaw_prefix_suffix_lintegral {n : ℕ} (s q : ℝ≥0)
    (x : BrownianChamber n) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (hE : MeasurableSet E)
    (f : (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X in brownianChamberPathRestrict s q ⁻¹' E,
        f (brownianChamberPathSuffix s q X) ∂brownianChamberDoobPathLaw (s + q) x) =
      ∫⁻ X in E, if h : StrictMono (brownianChamberEndpoint s X) then
        ∫⁻ Y, f Y ∂brownianChamberDoobPathKernel n q ⟨brownianChamberEndpoint s X, h⟩
        else 0 ∂brownianChamberDoobPathLaw s x := by
  classical
  let K := fun X : Fin n → C(Set.Icc (0 : ℝ) s, ℝ) =>
    if h : StrictMono (brownianChamberEndpoint s X) then
      brownianChamberDoobPathKernel n q ⟨brownianChamberEndpoint s X, h⟩ else 0
  have he : Measurable (brownianChamberEndpoint (n := n) s) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hK : Measurable K := by
    exact ((brownianChamberDoobPathKernel n q).measurable.dite measurable_const
      (measurableSet_brownian_chamber n)).comp he
  have hs := measurable_brownianChamberPathSuffix (n := n) s q
  -- On every measurable suffix event the restricted image is the kernel mixture.
  have hmap : ((brownianChamberDoobPathLaw (s + q) x).restrict
      (brownianChamberPathRestrict s q ⁻¹' E)).map (brownianChamberPathSuffix s q) =
      Measure.bind ((brownianChamberDoobPathLaw s x).restrict E) K := by
    ext F hF
    rw [Measure.map_apply hs hF, Measure.restrict_apply (hs hF), Set.inter_comm,
      brownianChamberDoobPathLaw_prefix_suffix s q x E F hE hF,
      Measure.bind_apply hF hK.aemeasurable]
    apply lintegral_congr
    intro X
    by_cases h : StrictMono (brownianChamberEndpoint s X)
    · simp only [K, h, dite_true]
    · simp only [K, h, dite_false, FunLike.coe_zero, Pi.zero_apply]
  -- Integrate the test against the identified suffix measure.
  rw [← lintegral_map hf hs, hmap, Measure.lintegral_bind hK.aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro X
  by_cases h : StrictMono (brownianChamberEndpoint s X) <;>
    simp only [K, h, dite_true, dite_false, lintegral_zero_measure]

end PathLaws
