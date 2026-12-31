/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberTransition
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.ProductStrongMarkov
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # Brownian chamber path measurability -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

/-- The compact path map in `brownian_chamber_killed_transition` is jointly
continuous in its initial value and Brownian path. -/
theorem continuous_brownianChamberPath_joint (T : ℝ≥0) :
    Continuous (fun p : ℝ × C(ℝ≥0, ℝ) => brownianChamberPath T p.1 p.2) := by
  -- Joint evaluation is continuous, and currying gives compact-open continuity.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × C(ℝ≥0, ℝ)) × Set.Icc (0 : ℝ) T =>
    p.1.1 + p.1.2 ⟨p.2.val, p.2.property.1⟩)
  have ht : Continuous (fun p : (ℝ × C(ℝ≥0, ℝ)) × Set.Icc (0 : ℝ) T =>
      (⟨p.2.val, p.2.property.1⟩ : ℝ≥0)) := by
    exact continuous_snd.subtypeVal.nnRealMk _
  exact continuous_fst.fst.add (continuous_eval.comp (continuous_fst.snd.prodMk ht))

/-- The vector of compact paths in `brownian_chamber_killed_transition` is
jointly continuous in the initial vector and the input paths. -/
theorem continuous_brownianChamberPaths_joint {n : ℕ} (T : ℝ≥0) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → C(ℝ≥0, ℝ)) =>
      fun i => brownianChamberPath T (p.1 i) (p.2 i)) := by
  -- Apply the scalar joint continuity coordinate by coordinate.
  apply continuous_pi
  intro i
  have h : Continuous (fun p : (Fin n → ℝ) × (Fin n → C(ℝ≥0, ℝ)) =>
      (p.1 i, p.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd)
  exact (continuous_brownianChamberPath_joint T).comp h

/-- The strict survival event in `brownian_chamber_killed_transition` is
Borel as a function of the initial vector and the input paths. -/
theorem measurableSet_brownianChamber_survival {n : ℕ} (T : ℝ≥0) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → C(ℝ≥0, ℝ)) |
      ∀ u : Set.Icc (0 : ℝ) T,
        StrictMono (fun i => brownianChamberPath T (p.1 i) (p.2 i) u)} := by
  -- Pull back the accepted compact ordered-path event by the continuous map.
  exact (measurableSet_ordered_paths (n := n) (a := 0) (b := T)).preimage
    (continuous_brownianChamberPaths_joint T).measurable

/-- The compact ordered paths in `brownian_chamber_killed_transition`. -/
def brownianChamberSurvival {n : ℕ} (T : ℝ≥0) :
    Set (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :=
  {X | ∀ u : Set.Icc (0 : ℝ) T, StrictMono (fun i => X i u)}

/-- The compact terminal vector in `brownian_chamber_killed_transition`. -/
def brownianChamberEndpoint {n : ℕ} (T : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) : Fin n → ℝ :=
  fun i => X i ⟨T, T.val_nonneg, le_rfl⟩

/-- Independent standard Wiener paths shifted and restricted as in
`brownian_chamber_killed_transition`. -/
noncomputable def brownianChamberPathsKernel (n : ℕ) (T : ℝ≥0) :
    Kernel (Fin n → ℝ) (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :=
  (Kernel.id.prod (Kernel.const _ (DL.brownianRowLaw n :
    Measure (Fin n → C(ℝ≥0, ℝ))))).map
      (fun p => fun i => brownianChamberPath T (p.1 i) (p.2 i))

/-- The killed standard Wiener endpoint kernel of
`brownian_chamber_killed_transition`. -/
noncomputable def brownianChamberKernel (n : ℕ) (T : ℝ≥0) :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  ((brownianChamberPathsKernel n T).restrict
    (measurableSet_ordered_paths (n := n) (a := 0) (b := T))).map
      (brownianChamberEndpoint T)

/-- The path kernel is exactly the product of compact shifted Wiener laws in
`brownian_chamber_killed_transition`. -/
theorem brownianChamberPathsKernel_apply (n : ℕ) (T : ℝ≥0) (x : Fin n → ℝ) :
    brownianChamberPathsKernel n T x =
      Measure.pi (fun i : Fin n =>
        (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
          (brownianChamberPath T (x i))) := by
  -- The tagged product fixes the initial vector and leaves the Wiener rows.
  let f := fun p : (Fin n → ℝ) × (Fin n → C(ℝ≥0, ℝ)) =>
    fun i => brownianChamberPath T (p.1 i) (p.2 i)
  have hf : Measurable f := (continuous_brownianChamberPaths_joint T).measurable
  unfold brownianChamberPathsKernel
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  change (Measure.pi (fun _ : Fin n =>
    (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)))).map
      (fun w i => brownianChamberPath T (x i) (w i)) = _
  -- Finite products commute with the coordinatewise measurable maps.
  apply Measure.pi_map_pi
  intro i
  exact ((continuous_brownianChamberPath_joint T).measurable.comp
    (measurable_const.prodMk measurable_id)).aemeasurable

/-- Applying the killed kernel gives the restricted, terminally evaluated
product measure in `brownian_chamber_killed_transition`. -/
theorem brownianChamberKernel_apply (n : ℕ) (T : ℝ≥0) (x : Fin n → ℝ) :
    brownianChamberKernel n T x =
      ((Measure.pi (fun i : Fin n =>
        (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
          (brownianChamberPath T (x i)))).restrict (brownianChamberSurvival T)).map
            (brownianChamberEndpoint T) := by
  -- Restrict the identified product law and push it to the terminal vector.
  have he : Measurable (brownianChamberEndpoint (n := n) T) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  rw [brownianChamberKernel, Kernel.map_apply _ he, Kernel.restrict_apply,
    brownianChamberPathsKernel_apply]
  rfl

/-- The endpoint kernel has total mass at most one, as in
`brownian_chamber_killed_transition`. -/
theorem brownianChamberKernel_subprobability (n : ℕ) (T : ℝ≥0)
    (x : Fin n → ℝ) : brownianChamberKernel n T x Set.univ ≤ 1 := by
  -- Mapping preserves mass and restricting can only decrease it.
  have he : Measurable (brownianChamberEndpoint (n := n) T) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  rw [brownianChamberKernel, Kernel.map_apply _ he, Measure.map_apply he MeasurableSet.univ,
    Set.preimage_univ, Kernel.restrict_apply' _ _ _ MeasurableSet.univ, Set.univ_inter]
  have hp : IsMarkovKernel (brownianChamberPathsKernel n T) := by
    unfold brownianChamberPathsKernel
    exact Kernel.IsMarkovKernel.map _ (continuous_brownianChamberPaths_joint T).measurable
  let := hp
  exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := brownianChamberPathsKernel n
    T x))

/-- The strict-order event of `brownian_chamber_killed_transition` splits at
the deterministic cut, with the cut time included in both parts. -/
theorem brownianChamber_survival_split {n : ℕ} (s q : ℝ≥0)
    (x : Fin n → ℝ) (w : Fin n → C(ℝ≥0, ℝ)) :
    (∀ t : ℝ≥0, t ≤ s + q → StrictMono (fun i => x i + w i t)) ↔
      (∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)) ∧
      (∀ t : ℝ≥0, t ≤ q → StrictMono
        (fun i => (x i + w i s) + (w i (s + t) - w i s))) := by
  constructor
  · intro h
    constructor
    · -- The prefix includes the cut time.
      intro t ht
      exact h t (ht.trans le_self_add)
    · -- The suffix begins at the actual position and includes its zero time.
      intro t ht
      have ht' : s + t ≤ s + q := by simpa only [add_comm] using add_le_add_left ht s
      have heq : (fun i => (x i + w i s) + (w i (s + t) - w i s)) =
          (fun i => x i + w i (s + t)) := by
        funext i
        ring
      rw [heq]
      exact h (s + t) ht'
  · intro h t ht
    by_cases hts : t ≤ s
    · -- Times before the cut are covered by the prefix.
      exact h.1 t hts
    · -- Every later time is the cut plus an elapsed suffix time.
      have hst : s ≤ t := le_of_not_ge hts
      have hq : t - s ≤ q := (tsub_le_iff_right).2 (by simpa only [add_comm] using ht)
      have heq : s + (t - s) = t := add_tsub_cancel_of_le hst
      have hsuf := h.2 (t - s) hq
      rw [heq] at hsuf
      have hfun : (fun i => (x i + w i s) + (w i t - w i s)) =
          (fun i => x i + w i t) := by
        funext i
        ring
      rwa [hfun] at hsuf

/-- The survival event in `brownian_chamber_killed_transition` is the
nonnegative-time strict-order event through the same terminal time. -/
theorem brownianChamber_survival_iff {n : ℕ} (T : ℝ≥0)
    (x : Fin n → ℝ) (w : Fin n → C(ℝ≥0, ℝ)) :
    (∀ u : Set.Icc (0 : ℝ) T,
      StrictMono (fun i => brownianChamberPath T (x i) (w i) u)) ↔
    (∀ t : ℝ≥0, t ≤ T → StrictMono (fun i => x i + w i t)) := by
  constructor
  · -- Each nonnegative time below T is a point of the compact interval.
    intro h t ht
    exact h ⟨t, t.val_nonneg, ht⟩
  · -- Conversely, every compact-interval point gives a nonnegative time.
    intro h u
    exact h ⟨u.val, u.property.1⟩ u.property.2

/-- At zero elapsed time the compact path law in
`brownian_chamber_killed_transition` is concentrated on the initial vector. -/
theorem brownianChamberPathsKernel_zero (n : ℕ) (x : Fin n → ℝ) :
    brownianChamberPathsKernel n 0 x =
      Measure.dirac (fun i => ContinuousMap.const (Set.Icc (0 : ℝ) (0 : ℝ≥0)) (x i)) := by
  -- The Brownian zero pin makes each compact path a constant almost surely.
  have hcoord (i : Fin n) :
      (fun w : C(ℝ≥0, ℝ) => brownianChamberPath 0 (x i) w) =ᵐ[
        (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))]
      fun _ => ContinuousMap.const (Set.Icc (0 : ℝ) (0 : ℝ≥0)) (x i) := by
    filter_upwards [DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw
    ext u
    have hu : u.val = 0 := le_antisymm u.property.2 u.property.1
    change x i + w ⟨u.val, u.property.1⟩ = x i
    have ht : (⟨u.val, u.property.1⟩ : ℝ≥0) = 0 := NNReal.eq hu
    rw [ht]
    change x i + w (0 : ℝ≥0) = x i
    rw [hw, add_zero]
  -- Map each coordinate law before taking the finite product.
  have hm (i : Fin n) : Measurable (brownianChamberPath 0 (x i)) :=
    (continuous_brownianChamberPath_joint 0).measurable.comp
      (measurable_const.prodMk measurable_id)
  rw [brownianChamberPathsKernel_apply]
  rw [← Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  rw [Measure.map_congr (Measure.ae_eq_pi hcoord), Measure.map_const,
    measure_univ, one_smul]

/-- At zero elapsed time the killed law of
`brownian_chamber_killed_transition` is Dirac at a starting point in the chamber. -/
theorem brownianChamberKernel_zero (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) :
    brownianChamberKernel n 0 x = Measure.dirac x := by
  classical
  have he : Measurable (brownianChamberEndpoint (n := n) 0) := by
    exact measurable_pi_iff.mpr fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- The zero-time path law is supported on the constant ordered paths.
  have hmem : (fun i => ContinuousMap.const (Set.Icc (0 : ℝ) (0 : ℝ≥0)) (x i)) ∈
      brownianChamberSurvival 0 := fun _ => hx
  rw [brownianChamberKernel, Kernel.map_apply _ he, Kernel.restrict_apply,
    brownianChamberPathsKernel_zero]
  -- Restriction preserves this atom, and terminal evaluation returns its start.
  have hA : MeasurableSet (brownianChamberSurvival (n := n) 0) :=
    measurableSet_ordered_paths
  change (((Measure.dirac (fun i =>
    ContinuousMap.const (Set.Icc (0 : ℝ) (0 : ℝ≥0)) (x i))).restrict
      (brownianChamberSurvival 0)).map (brownianChamberEndpoint 0)) = _
  rw [restrict_dirac' hA]
  rw [ite_eq_left hmem, Measure.map_dirac' he]
  rfl

/-- For the standard Wiener rows used in `brownian_chamber_killed_transition`,
the suffix increment law on a prefix event is the original compact path law
scaled by the prefix probability. This specializes the accepted declaration
`map_brownianVectorIncrementPathOn_restrict_provider`. -/
theorem brownianChamber_increment_restrict (n : ℕ) (s q : ℝ≥0)
    (E : Set (Fin n → C(ℝ≥0, ℝ)))
    (hE : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] E) :
    ((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).restrict E).map
        (brownianVectorIncrementPathOn q s) =
      ((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))) E) •
        (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
          (brownianVectorPathOn q) := by
  -- Independent standard Wiener coordinates give the accepted vector process.
  have hB := isBrownianVectorOn_pi_provider
    (fun _ : Fin n => DL.standardWienerPathLaw)
    (fun _ => DL.standardWienerPathLaw_isBrownian) (s + q)
  -- Apply the deterministic restart law at the end of the entire prefix.
  exact map_brownianVectorIncrementPathOn_restrict_provider
    (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
    (1 : Matrix (Fin n) (Fin n) ℝ) s q hB s le_rfl E hE


private theorem measurable_chamber_eval {n : ℕ} (s t : ℝ≥0) (ht : t ≤ s)
    (i : Fin n) : Measurable[brownianVectorNaturalFiltration (ι := Fin n) s]
      (fun w : Fin n → C(ℝ≥0, ℝ) => w i t) := by
  -- Each observation before the cut is a generator of the natural filtration.
  rw [brownianVectorNaturalFiltration_eq_iSup_provider]
  exact (((comap_measurable (fun w : Fin n → C(ℝ≥0, ℝ) => w i t)).iSup' ht).iSup' t).iSup' i

private theorem measurable_chamber_prefix {n : ℕ} (s : ℝ≥0) (x : Fin n → ℝ) :
    Measurable[brownianVectorNaturalFiltration (ι := Fin n) s]
      (fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath s (x i) (w i)) := by
  -- Point evaluations of the compact prefix use only observations before s.
  let : MeasurableSpace (Fin n → C(ℝ≥0, ℝ)) := brownianVectorNaturalFiltration s
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (measurable_chamber_eval s ⟨u.val, u.property.1⟩ u.property.2 i).const_add (x i)

private theorem measurable_chamber_increment {n : ℕ} (q s : ℝ≥0) :
    Measurable (brownianVectorIncrementPathOn (ι := Fin n) q s) := by
  -- Both evaluations defining an increment are ordinary measurable evaluations.
  let : LocallyCompactSpace (Set.Iic q) := isClosed_Iic.locallyCompactSpace
  exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    ((ContinuousMap.measurable_eval (s + u.val)).comp (measurable_pi_apply i)).sub
      ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i))

private theorem measurable_chamber_path {n : ℕ} (q : ℝ≥0) :
    Measurable (brownianVectorPathOn (ι := Fin n) q) := by
  -- The unshifted compact path is measurable by its point evaluations.
  let : LocallyCompactSpace (Set.Iic q) := isClosed_Iic.locallyCompactSpace
  exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval u.val).comp (measurable_pi_apply i)

private theorem chamber_endpoint_law (n : ℕ) (T : ℝ≥0) (x : Fin n → ℝ) :
    brownianChamberKernel n T x =
      (((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).restrict
        {w | ∀ t : ℝ≥0, t ≤ T → StrictMono (fun i => x i + w i t)}).map
          (fun w i => x i + w i T)) := by
  -- Commute the finite product with the compact path map, then pull back survival.
  have hm : Measurable (fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath T (x i) (w i)) :=
    (continuous_brownianChamberPaths_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)
  have he : Measurable (brownianChamberEndpoint (n := n) T) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hc (i : Fin n) : Measurable (brownianChamberPath T (x i)) :=
    (continuous_brownianChamberPath_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)
  rw [brownianChamberKernel_apply, ← Measure.pi_map_pi (fun i => (hc i).aemeasurable),
    Measure.restrict_map hm (show MeasurableSet (brownianChamberSurvival (n := n) T)
      from measurableSet_ordered_paths), Measure.map_map he hm]
  congr 2
  ext w
  exact brownianChamber_survival_iff T x w

private theorem chamber_joint_law (n : ℕ) (s q : ℝ≥0) (x : Fin n → ℝ) :
    (((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).restrict
      {w | ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)}).map
        (fun w => ((fun i => x i + w i s), brownianVectorIncrementPathOn q s w))) =
      (brownianChamberKernel n s x).prod
        ((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
          (brownianVectorPathOn q)) := by
  let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  let E := {w : Fin n → C(ℝ≥0, ℝ) |
    ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)}
  let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s
  have hE : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] E := by
    -- Survival is the pullback of the accepted Borel compact survival event.
    have h := measurableSet_ordered_paths.preimage (measurable_chamber_prefix s x)
    convert h using 1
    ext w
    exact (brownianChamber_survival_iff s x w).symm
  have hU : Measurable[brownianVectorNaturalFiltration (ι := Fin n) s] U := by
    -- The position at the cut is a measurable function of the observation at s.
    let : MeasurableSpace (Fin n → C(ℝ≥0, ℝ)) := brownianVectorNaturalFiltration s
    exact Measurable.of_eval fun i => (measurable_chamber_eval s s le_rfl i).const_add (x i)
  have hU' : Measurable U := hU.mono (Filtration.le _ _) le_rfl
  have hZ := measurable_chamber_increment (n := n) q s
  -- On rectangles, apply the accepted restricted increment law to E ∩ U⁻¹(A).
  rw [chamber_endpoint_law]
  change (P.restrict E).map (fun w => (U w, brownianVectorIncrementPathOn q s w)) =
    ((P.restrict E).map U).prod (P.map (brownianVectorPathOn q))
  apply Measure.ext_prod
  intro A B hA hB
  have hEA := hE.inter (hU hA)
  have hlaw := congrArg (fun μ => μ B)
    (brownianChamber_increment_restrict n s q (E ∩ U ⁻¹' A) hEA)
  rw [Measure.map_apply hZ hB, Measure.restrict_apply (hZ hB),
    smul_apply, smul_eq_mul] at hlaw
  rw [Measure.map_apply (hU'.prodMk hZ) (hA.prod hB),
    Measure.restrict_apply ((hU'.prodMk hZ) (hA.prod hB)), Measure.prod_prod,
    Measure.map_apply hU' hA, Measure.restrict_apply (hU' hA)]
  have hrect : (fun w => (U w, brownianVectorIncrementPathOn q s w)) ⁻¹' (A ×ˢ B) ∩ E =
      (brownianVectorIncrementPathOn q s ⁻¹' B) ∩ (E ∩ U ⁻¹' A) := by
    -- Rearrange rectangle membership into the past event and future test.
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  rw [hrect, Set.inter_comm (U ⁻¹' A) E]
  exact hlaw


private theorem measurable_chamber_suffix_test {n : ℕ} (q : ℝ≥0)
    {C : Set (Fin n → ℝ)} (hC : MeasurableSet C) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) |
      (∀ (t : ℝ≥0) (ht : t ≤ q), StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩)) ∧
        (fun i => p.1 i + p.2 i ⟨q, le_rfl⟩) ∈ C} := by
  -- Reparameterize the compact suffix to the accepted real-interval path carrier.
  let f : ((Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) →
      Fin n → C(Set.Icc (0 : ℝ) q, ℝ) := fun p i =>
    ⟨fun t => p.1 i + p.2 i ⟨⟨t.val, t.property.1⟩, t.property.2⟩, by fun_prop⟩
  have hf : Measurable f := by
    -- Check the reparameterized path at every row and compact time.
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((measurable_pi_apply i).comp measurable_fst).add
      ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd))
  have hS : MeasurableSet {p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) |
      ∀ (t : ℝ≥0) (ht : t ≤ q), StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩)} := by
    -- Pull back compact survival and identify its nonnegative-time parameter.
    convert measurableSet_ordered_paths.preimage hf using 1
    ext p
    constructor
    · intro h t
      exact h ⟨t.val, t.property.1⟩ t.property.2
    · intro h t ht
      exact h ⟨t, t.val_nonneg, ht⟩
  -- Intersect compact survival with the measurable terminal test.
  have he : Measurable (fun p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) =>
      fun i => p.1 i + p.2 i ⟨q, le_rfl⟩) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).add
      ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd))
  exact hS.inter (he hC)

/-- The killed standard Wiener transitions of DOV SS:brownian compose at
any deterministic cut, including zero times and the empty family. The restart
step uses `brownianChamber_increment_restrict`. -/
theorem brownianChamberKernel_semigroup (n : ℕ) (s q : ℝ≥0) :
    brownianChamberKernel n (s + q) =
      (brownianChamberKernel n q) ∘ₖ (brownianChamberKernel n s) := by
  -- Test the two endpoint measures on a measurable set using the compact suffix.
  classical
  ext x C hC
  let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  let E := {w : Fin n → C(ℝ≥0, ℝ) |
    ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)}
  let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s
  let J := fun w => (U w, brownianVectorIncrementPathOn q s w)
  let Q := P.map (brownianVectorPathOn q)
  let H : Set ((Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) :=
    {p | (∀ (t : ℝ≥0) (ht : t ≤ q), StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩)) ∧
      (fun i => p.1 i + p.2 i ⟨q, le_rfl⟩) ∈ C}
  have hH : MeasurableSet H := measurable_chamber_suffix_test q hC
  have hterminal (T : ℝ≥0) (u : Fin n → ℝ) :
      Measurable (fun w : Fin n → C(ℝ≥0, ℝ) => fun i => u i + w i T) :=
    Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add (u i)
  have hJ : Measurable J := (hterminal s x).prodMk (measurable_chamber_increment q s)
  have hwhole : brownianChamberKernel n (s + q) x C = ((P.restrict E).map J) H := by
    -- Split survival through the cut and cancel the reanchoring at the endpoint.
    rw [chamber_endpoint_law, Measure.map_apply (hterminal (s + q) x) hC,
      Measure.restrict_apply ((hterminal (s + q) x) hC),
      Measure.map_apply hJ hH, Measure.restrict_apply (hJ hH)]
    congr 1
    ext w
    have hend : (fun i => (x i + w i s) + (w i (s + q) - w i s)) =
        (fun i => x i + w i (s + q)) := by
      -- The suffix increment cancels its base value row by row.
      funext i
      ring
    change ((fun i => x i + w i (s + q)) ∈ C ∧
      (∀ t : ℝ≥0, t ≤ s + q → StrictMono (fun i => x i + w i t))) ↔
        (((∀ (t : ℝ≥0) (_ : t ≤ q), StrictMono
          (fun i => (x i + w i s) + (w i (s + t) - w i s))) ∧
          (fun i => (x i + w i s) + (w i (s + q) - w i s)) ∈ C) ∧
            (∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)))
    rw [brownianChamber_survival_split, hend]
    tauto
  have hsection (u : Fin n → ℝ) : Q (Prod.mk u ⁻¹' H) = brownianChamberKernel n q u C := by
    -- The section is precisely survival and terminal evaluation under fresh Wiener rows.
    rw [Measure.map_apply (measurable_chamber_path q) (hH.preimage measurable_prodMk_left),
      chamber_endpoint_law, Measure.map_apply (hterminal q u) hC,
      Measure.restrict_apply ((hterminal q u) hC)]
    congr 1
    ext w
    change ((∀ (t : ℝ≥0) (_ : t ≤ q), StrictMono (fun i => u i + w i t)) ∧
      (fun i => u i + w i q) ∈ C) ↔
        ((fun i => u i + w i q) ∈ C ∧
          (∀ t : ℝ≥0, t ≤ q → StrictMono (fun i => u i + w i t)))
    exact and_comm
  -- The restricted joint law is a product; its sections give kernel composition.
  rw [hwhole, chamber_joint_law, Measure.prod_apply hH, Kernel.comp_apply' _ _ _ hC]
  exact lintegral_congr fun u => hsection u

end PathLaws
