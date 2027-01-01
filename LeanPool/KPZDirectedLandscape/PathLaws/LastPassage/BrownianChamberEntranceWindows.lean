/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathConsistency
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobEntrance

/-! # Compact Brownian chamber entrance windows -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem measurable_chamber_path_ratio {n : ℕ} (T : ℝ≥0) :
    Measurable (fun p : BrownianChamber n × (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) =>
      ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint T p.2)).det /
        (Matrix.vandermonde p.1.val).det)) := by
  -- Both determinants are continuous and terminal evaluation is measurable.
  have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  have he : Measurable (brownianChamberEndpoint (n := n) T) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  exact (((hv.measurable.comp he).comp measurable_snd).div
    (hv.measurable.comp (measurable_subtypeVal.comp measurable_fst))).ennreal_ofReal


/-- The compact Doob path kernel is the killed Wiener path kernel tilted by
its terminal Vandermonde ratio, as in `brownianChamberDoobPathLaw`. -/
noncomputable def brownianChamberDoobPathKernel (n : ℕ) (T : ℝ≥0) :
    Kernel (BrownianChamber n) (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :=
  let : IsMarkovKernel (brownianChamberPathsKernel n T) := by
    unfold brownianChamberPathsKernel
    exact Kernel.IsMarkovKernel.map _ (continuous_brownianChamberPaths_joint T).measurable
  (((brownianChamberPathsKernel n T).restrict
    (measurableSet_ordered_paths (n := n) (a := 0) (b := T))).comap
      Subtype.val measurable_subtypeVal).withDensity
    (fun x X => ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint T X)).det /
      (Matrix.vandermonde x.val).det))

/-- Evaluation of the compact path kernel gives the literal law
`brownianChamberDoobPathLaw`. -/
theorem brownianChamberDoobPathKernel_apply {n : ℕ} (T : ℝ≥0)
    (x : BrownianChamber n) :
    brownianChamberDoobPathKernel n T x = brownianChamberDoobPathLaw T x := by
  -- Joint measurability identifies the kernel density with the measure density.
  let : IsMarkovKernel (brownianChamberPathsKernel n T) := by
    unfold brownianChamberPathsKernel
    exact Kernel.IsMarkovKernel.map _ (continuous_brownianChamberPaths_joint T).measurable
  rw [brownianChamberDoobPathKernel, Kernel.withDensity_apply _
    (measurable_chamber_path_ratio T), Kernel.comap_apply, Kernel.restrict_apply]
  rfl

/-- The compact path kernel is Markov at every duration, by
`brownianChamberDoobPathLaw_mass`. -/
theorem brownianChamberDoobPathKernel_isMarkov (n : ℕ) (T : ℝ≥0) :
    IsMarkovKernel (brownianChamberDoobPathKernel n T) := by
  -- The accepted normalization includes the zero-duration atom.
  constructor
  intro x
  constructor
  rw [brownianChamberDoobPathKernel_apply]
  exact brownianChamberDoobPathLaw_mass T x

/-- The entrance window in the relative clock starts from the entrance measure
and follows the compact kernel `brownianChamberDoobPathKernel`. -/
noncomputable def brownianChamberEntranceWindow (n : ℕ) (a q : ℝ≥0) :
    Measure (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) :=
  (brownianChamberDoobPathKernel n q) ∘ₘ (brownianChamberEntranceMeasure n a)

/-- For positive entrance time the relative-clock window is a probability law,
by `brownianChamberEntranceMeasure_isProbabilityMeasure` and
`brownianChamberDoobPathKernel_isMarkov`. -/
theorem brownianChamberEntranceWindow_isProbabilityMeasure (n : ℕ) (a q : ℝ≥0)
    (ha : 0 < a) : IsProbabilityMeasure (brownianChamberEntranceWindow n a q) := by
  -- The mixture of the entrance probability and a Markov kernel is a probability.
  let := brownianChamberEntranceMeasure_isProbabilityMeasure n a ha
  let := brownianChamberDoobPathKernel_isMarkov n q
  unfold brownianChamberEntranceWindow
  infer_instance

/-- Restricting the upper end of an entrance window preserves its law, by
`brownianChamberDoobPathLaw_restrict`. -/
theorem brownianChamberEntranceWindow_restrict (n : ℕ) (a s q : ℝ≥0) :
    (brownianChamberEntranceWindow n a (s + q)).map (brownianChamberPathRestrict s q) =
      brownianChamberEntranceWindow n a s := by
  -- Apply the path-law restriction under the entrance mixture.
  rw [brownianChamberEntranceWindow, Measure.map_comp _ _
    (measurable_brownianChamberPathRestrict s q), brownianChamberEntranceWindow]
  congr 1
  ext x
  rw [Kernel.map_apply _ (measurable_brownianChamberPathRestrict s q),
    brownianChamberDoobPathKernel_apply, brownianChamberDoobPathKernel_apply]
  rw [brownianChamberDoobPathLaw_restrict s q x]

/-- Translate a compact path suffix to the relative interval `[0,q]`, as in
`brownianChamber_survival_split`. -/
def brownianChamberPathSuffix {n : ℕ} (s q : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + q) : ℝ), ℝ)) :
    Fin n → C(Set.Icc (0 : ℝ) q, ℝ) :=
  fun i => (X i).comp ⟨fun t => ⟨(s : ℝ) + t.val, add_nonneg s.val_nonneg t.property.1,
    by simpa only [NNReal.coe_add, add_comm] using add_le_add_left t.property.2 (s : ℝ)⟩,
    (continuous_const.add continuous_subtypeVal).subtype_mk _⟩

/-- The translated suffix is measurable by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberPathSuffix {n : ℕ} (s q : ℝ≥0) :
    Measurable (brownianChamberPathSuffix (n := n) s q) := by
  -- A suffix evaluation is an evaluation at the translated time.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + q) : ℝ), ℝ) => X i ⟨(s : ℝ) + t.val,
    add_nonneg s.val_nonneg t.property.1, by simpa only [NNReal.coe_add,
                                               add_comm] using add_le_add_left t.property.2 (s :
    ℝ)⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)

/-- Terminal evaluation of the compact Doob path law gives the Doob transition,
including duration zero, by `brownianChamberDoobPathLaw_endpoint` and
`brownianChamberDoobPathLaw_zero`. -/
theorem brownianChamberDoobPathKernel_endpoint {n : ℕ} (q : ℝ≥0)
    (x : BrownianChamber n) :
    (brownianChamberDoobPathKernel n q x).map (brownianChamberEndpoint q) =
      (brownianChamberDoobKernel q x).map (Subtype.val : BrownianChamber n → Fin n → ℝ) := by
  -- Positive duration is the accepted endpoint theorem; zero is a constant path.
  rw [brownianChamberDoobPathKernel_apply]
  by_cases hq : q = 0
  · subst q
    rw [brownianChamberDoobPathLaw_zero, brownianChamberDoobKernel_zero, Kernel.id_apply]
    have he : Measurable (brownianChamberEndpoint (n := n) 0) :=
      Measurable.of_eval fun i =>
        (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    rw [Measure.map_dirac' he _, Measure.map_dirac' measurable_subtypeVal _]
    rfl
  · exact brownianChamberDoobPathLaw_endpoint q (pos_iff_ne_zero.mpr hq) x

/-- The terminal vector of an entrance window has the entrance law at the
translated time, by `brownianChamberEntranceMeasure_comp`. -/
theorem brownianChamberEntranceWindow_endpoint (n : ℕ) (a q : ℝ≥0) (ha : 0 < a) :
    (brownianChamberEntranceWindow n a q).map (brownianChamberEndpoint q) =
      (brownianChamberEntranceMeasure n (a + q)).map
        (Subtype.val : BrownianChamber n → Fin n → ℝ) := by
  -- Push terminal evaluation through the mixture and compose the entrance law.
  have he : Measurable (brownianChamberEndpoint (n := n) q) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  rw [brownianChamberEntranceWindow, Measure.map_comp _ _ he,
    ← brownianChamberEntranceMeasure_comp a q ha, Measure.map_comp _ _ measurable_subtypeVal]
  congr 1
  ext x
  rw [Kernel.map_apply _ he, Kernel.map_apply _ measurable_subtypeVal,
    brownianChamberDoobPathKernel_endpoint]

/-- Reconstruct compact paths from a cut position and relative increments, as in
`brownianChamber_position_increment_restrict`. -/
def brownianChamberPathFromIncrement {n : ℕ} (q : ℝ≥0)
    (p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) :
    Fin n → C(Set.Icc (0 : ℝ) q, ℝ) :=
  fun i => ⟨fun t => p.1 i + p.2 i ⟨⟨t.val, t.property.1⟩, t.property.2⟩, by fun_prop⟩

/-- The reconstruction is measurable by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberPathFromIncrement {n : ℕ} (q : ℝ≥0) :
    Measurable (brownianChamberPathFromIncrement (n := n) q) := by
  -- Each reconstructed evaluation is the sum of measurable coordinate evaluations.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) =>
    p.1 i + p.2 i ⟨⟨t.val, t.property.1⟩, t.property.2⟩)
  exact ((measurable_pi_apply i).comp measurable_fst).add
    ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd))

/-- Translating a shifted Wiener path agrees with reconstruction from its cut
position and increment, as in `brownianChamber_position_increment_restrict`. -/
theorem brownianChamberPathSuffix_wiener {n : ℕ} (s q : ℝ≥0)
    (x : Fin n → ℝ) (w : Fin n → C(ℝ≥0, ℝ)) :
    brownianChamberPathSuffix s q (fun i => brownianChamberPath (s + q) (x i) (w i)) =
      brownianChamberPathFromIncrement q
        (fun i => x i + w i s, brownianVectorIncrementPathOn q s w) := by
  -- The increment subtracts the cut value, which cancels in reconstruction.
  ext i t
  simp only [brownianChamberPathSuffix, brownianChamberPathFromIncrement,
    brownianChamberPath, brownianVectorIncrementPathOn, brownianIncrementPath,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.restrict_apply]
  ring_nf
  congr 2

/-- On prefix survival, the translated Wiener suffix is the reconstruction of
the cut position and an independent compact Wiener increment, by
`brownianChamber_position_increment_restrict`. -/
theorem brownianChamber_wiener_suffix_restart {n : ℕ} (s q : ℝ≥0)
    (x : Fin n → ℝ) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let A := {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)}
    let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s
    ((P.restrict A).map (fun w => brownianChamberPathSuffix s q
      (fun i => brownianChamberPath (s + q) (x i) (w i)))) =
      (((P.restrict A).map U).prod (P.map (brownianVectorPathOn q))).map
        (brownianChamberPathFromIncrement q) := by
  intro P A U
  -- Prefix survival is a natural-filtration event, with both tests unrestricted.
  have hA : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] A := by
    have h := brownianChamber_prefix_event_measurable s x Set.univ MeasurableSet.univ
      Set.univ MeasurableSet.univ
    simpa only [Set.mem_univ, true_and, and_true] using h
  let J := fun w : Fin n → C(ℝ≥0, ℝ) => (U w, brownianVectorIncrementPathOn q s w)
  have hU : Measurable U := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x i)
  have hZ : Measurable (brownianVectorIncrementPathOn (ι := Fin n) q s) := by
    let : LocallyCompactSpace (Set.Iic q) := isClosed_Iic.locallyCompactSpace
    exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun t =>
      ((ContinuousMap.measurable_eval (s + t.val)).comp (measurable_pi_apply i)).sub
        ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i))
  have hJ : Measurable J := hU.prodMk hZ
  -- The restricted joint law factors; reconstruction translates it to path space.
  have h := brownianChamber_position_increment_restrict s q x A hA
  change (P.restrict A).map J = ((P.restrict A).map U).prod
    (P.map (brownianVectorPathOn q)) at h
  rw [← h, Measure.map_map (measurable_brownianChamberPathFromIncrement q) hJ]
  congr 1
  funext w
  exact brownianChamberPathSuffix_wiener s q x w

/-- On surviving suffixes, the terminal tilt factors at the cut for every
nonnegative suffix test, by `brownianChamber_vandermonde_ratio_mul`. -/
theorem brownianChamber_suffix_weight_factor {n : ℕ} (q : ℝ≥0)
    (x y : BrownianChamber n) (z : Fin n → C(Set.Iic q, ℝ))
    (f : (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) → ℝ≥0∞)
    (hz : brownianChamberPathFromIncrement q (y.val, z) ∈ brownianChamberSurvival q) :
    ENNReal.ofReal ((Matrix.vandermonde
      (brownianChamberEndpoint q (brownianChamberPathFromIncrement q (y.val, z)))).det /
      (Matrix.vandermonde x.val).det) * f (brownianChamberPathFromIncrement q (y.val, z)) =
    ENNReal.ofReal ((Matrix.vandermonde y.val).det / (Matrix.vandermonde x.val).det) *
      (ENNReal.ofReal ((Matrix.vandermonde
        (brownianChamberEndpoint q (brownianChamberPathFromIncrement q (y.val, z)))).det /
        (Matrix.vandermonde y.val).det) * f (brownianChamberPathFromIncrement q (y.val, z))) := by
  -- Survival includes the endpoint, so all three Vandermonde determinants are positive.
  have ht : StrictMono (brownianChamberEndpoint q
      (brownianChamberPathFromIncrement q (y.val, z))) := hz ⟨q, q.val_nonneg, le_rfl⟩
  rw [← mul_assoc, brownianChamber_vandermonde_ratio_mul x y
    ⟨brownianChamberEndpoint q (brownianChamberPathFromIncrement q (y.val, z)), ht⟩]

/-- Fresh compact Wiener increments reconstructed at a fixed position have the
compact Wiener path kernel law, by `brownianChamberPathsKernel_apply`. -/
theorem brownianChamber_reconstruct_wiener_law {n : ℕ} (q : ℝ≥0)
    (y : Fin n → ℝ) :
    (((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianVectorPathOn q)).map
      (fun z => brownianChamberPathFromIncrement q (y, z))) =
      brownianChamberPathsKernel n q y := by
  let F := brownianVectorPathOn (ι := Fin n) q
  let G := fun z => brownianChamberPathFromIncrement q (y, z)
  have hF : Measurable F := by
    let : LocallyCompactSpace (Set.Iic q) := isClosed_Iic.locallyCompactSpace
    exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun t =>
      (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply i)
  have hG : Measurable G := (measurable_brownianChamberPathFromIncrement q).comp
    (measurable_const.prodMk measurable_id)
  -- First undo the compact restriction, then identify the product path law.
  change ((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map F).map G = _
  rw [Measure.map_map hG hF, brownianChamberPathsKernel_apply]
  have heq : G ∘ F = fun w i => brownianChamberPath q (y i) (w i) := by
    funext w i
    ext t
    rfl
  rw [heq]
  change (Measure.pi (fun _ : Fin n => (DL.standardWienerPathLaw :
    Measure C(ℝ≥0, ℝ)))).map (fun w i => brownianChamberPath q (y i) (w i)) = _
  apply Measure.pi_map_pi
  intro i
  exact ((continuous_brownianChamberPath_joint q).measurable.comp
    (measurable_const.prodMk measurable_id)).aemeasurable

/-- Fresh suffix tests weighted by survival and the terminal ratio give the
literal compact Doob kernel, by `brownianChamber_reconstruct_wiener_law` and
`brownianChamberDoobPathLaw`. -/
theorem brownianChamber_reconstruct_doob_lintegral {n : ℕ} (q : ℝ≥0)
    (y : BrownianChamber n)
    (f : (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z in {z : Fin n → C(Set.Iic q, ℝ) | brownianChamberPathFromIncrement q (y.val, z) ∈
        brownianChamberSurvival q},
      ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint q
        (brownianChamberPathFromIncrement q (y.val, z)))).det /
        (Matrix.vandermonde y.val).det) * f (brownianChamberPathFromIncrement q (y.val, z))
      ∂((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianVectorPathOn q)) =
      ∫⁻ X, f X ∂(brownianChamberDoobPathKernel n q y) := by
  let G : (Fin n → C(Set.Iic q, ℝ)) → Fin n → C(Set.Icc (0 : ℝ) q, ℝ) :=
    fun z => brownianChamberPathFromIncrement q (y.val, z)
  let V := fun X : Fin n → C(Set.Icc (0 : ℝ) q, ℝ) =>
    ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint q X)).det /
      (Matrix.vandermonde y.val).det)
  have hG : Measurable G := (measurable_brownianChamberPathFromIncrement q).comp
    (measurable_const.prodMk measurable_id)
  have hV : Measurable V := by
    have hv : Continuous (fun v : Fin n → ℝ => (Matrix.vandermonde v).det) := by
      apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun v : Fin n → ℝ => v i ^ (j : ℕ))
      fun_prop
    have he : Measurable (brownianChamberEndpoint (n := n) q) :=
      Measurable.of_eval fun i =>
        (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    exact ((hv.measurable.comp he).div_const _).ennreal_ofReal
  -- Expand the literal tilt, keeping the test arbitrary and nonnegative.
  have htilt : (∫⁻ X, f X ∂(brownianChamberDoobPathKernel n q y)) =
      ∫⁻ X in brownianChamberSurvival q, V X * f X
        ∂(brownianChamberPathsKernel n q y.val) := by
    calc
      _ = ∫⁻ X, f X ∂(brownianChamberDoobPathLaw q y) :=
        congrArg (fun μ => ∫⁻ X, f X ∂μ) (brownianChamberDoobPathKernel_apply q y)
      _ = _ := lintegral_withDensity_eq_lintegral_mul _ hV hf
  -- Pull the surviving weighted test back through fresh-increment reconstruction.
  let Q : Measure (Fin n → C(Set.Iic q, ℝ)) :=
    (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map (brownianVectorPathOn q)
  have hmap : Q.map G = brownianChamberPathsKernel n q y.val :=
    brownianChamber_reconstruct_wiener_law q y.val
  have htest := setLIntegral_map (μ := Q)
    (s := brownianChamberSurvival q)
    (f := fun X => V X * f X) (g := G)
    measurableSet_ordered_paths (hV.mul hf) hG
  have htransfer := congrArg (fun μ =>
    ∫⁻ X in brownianChamberSurvival q, V X * f X ∂μ) hmap
  exact htest.symm.trans (htransfer.trans htilt.symm)

/-- Integrating a nonnegative suffix test factors the initial-to-terminal tilt
at the intermediate chamber vector, by `brownianChamber_suffix_weight_factor`
and `brownianChamber_reconstruct_doob_lintegral`. -/
theorem brownianChamber_suffix_test_integral {n : ℕ} (q : ℝ≥0)
    (x y : BrownianChamber n)
    (f : (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z in {z : Fin n → C(Set.Iic q, ℝ) | brownianChamberPathFromIncrement q (y.val, z) ∈
        brownianChamberSurvival q},
      ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint q
        (brownianChamberPathFromIncrement q (y.val, z)))).det /
        (Matrix.vandermonde x.val).det) * f (brownianChamberPathFromIncrement q (y.val, z))
      ∂((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianVectorPathOn q)) =
      ENNReal.ofReal ((Matrix.vandermonde y.val).det / (Matrix.vandermonde x.val).det) *
        ∫⁻ X, f X ∂(brownianChamberDoobPathKernel n q y) := by
  let Q : Measure (Fin n → C(Set.Iic q, ℝ)) :=
    (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map (brownianVectorPathOn q)
  let G : (Fin n → C(Set.Iic q, ℝ)) → Fin n → C(Set.Icc (0 : ℝ) q, ℝ) :=
    fun z => brownianChamberPathFromIncrement q (y.val, z)
  let S := G ⁻¹' brownianChamberSurvival q
  let V := fun X : Fin n → C(Set.Icc (0 : ℝ) q, ℝ) =>
    ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint q X)).det /
      (Matrix.vandermonde y.val).det)
  let c := ENNReal.ofReal ((Matrix.vandermonde y.val).det / (Matrix.vandermonde x.val).det)
  have hG : Measurable G := (measurable_brownianChamberPathFromIncrement q).comp
    (show Measurable (fun z : Fin n → C(Set.Iic q, ℝ) => (y.val, z)) from
      measurable_const.prodMk measurable_id)
  have hS : MeasurableSet S := measurableSet_ordered_paths.preimage hG
  have hV : Measurable V := by
    have hv : Continuous (fun v : Fin n → ℝ => (Matrix.vandermonde v).det) := by
      apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun v : Fin n → ℝ => v i ^ (j : ℕ))
      fun_prop
    have he : Measurable (brownianChamberEndpoint (n := n) q) :=
      Measurable.of_eval fun i =>
        (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    exact ((hv.measurable.comp he).div_const _).ennreal_ofReal
  -- On surviving increments the ratio splits at the ordered intermediate vector.
  have hfactor : (∫⁻ z in S, ENNReal.ofReal ((Matrix.vandermonde
      (brownianChamberEndpoint q (G z))).det / (Matrix.vandermonde x.val).det) *
      f (G z) ∂Q) = ∫⁻ z in S, c * (V (G z) * f (G z)) ∂Q := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hS] with z hz
    exact brownianChamber_suffix_weight_factor q x y z f hz
  -- Pull out the prefix weight and identify the remaining literal suffix law.
  change _ = c * ∫⁻ X, f X ∂(brownianChamberDoobPathKernel n q y)
  calc
    _ = ∫⁻ z in S, c * (V (G z) * f (G z)) ∂Q := hfactor
    _ = c * ∫⁻ z in S, V (G z) * f (G z) ∂Q :=
      lintegral_const_mul c ((hV.comp hG).mul (hf.comp hG))
    _ = _ := congrArg (fun r : ℝ≥0∞ => c * r)
      (brownianChamber_reconstruct_doob_lintegral q y f hf)

/-- Tonelli's theorem and `brownianChamber_suffix_test_integral` integrate a
suffix test over any measure supported on chamber positions. -/
theorem brownianChamber_suffix_test_product_integral {n : ℕ} (q : ℝ≥0)
    (x : BrownianChamber n) (μ : Measure (Fin n → ℝ))
    (hμ : ∀ᵐ y ∂μ, StrictMono y)
    (f : (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    let Q := (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianVectorPathOn q)
    let G := brownianChamberPathFromIncrement (n := n) q
    let S := G ⁻¹' brownianChamberSurvival q
    (∫⁻ p, S.indicator (fun p => ENNReal.ofReal
      ((Matrix.vandermonde (brownianChamberEndpoint q (G p))).det /
        (Matrix.vandermonde x.val).det) * f (G p)) p ∂μ.prod Q) =
      ∫⁻ y, if hy : StrictMono y then
        ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det) *
          ∫⁻ X, f X ∂(brownianChamberDoobPathKernel n q ⟨y, hy⟩)
        else 0 ∂μ := by
  classical
  intro Q G S
  have hG : Measurable G := measurable_brownianChamberPathFromIncrement q
  have hS : MeasurableSet S := measurableSet_ordered_paths.preimage hG
  have hV : Measurable (fun p => ENNReal.ofReal
      ((Matrix.vandermonde (brownianChamberEndpoint q (G p))).det /
        (Matrix.vandermonde x.val).det) * f (G p)) := by
    have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
      apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
      fun_prop
    have he : Measurable (brownianChamberEndpoint (n := n) q) :=
      Measurable.of_eval fun i =>
        (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    exact (((hv.measurable.comp (he.comp hG)).div_const _).ennreal_ofReal).mul (hf.comp hG)
  let : SFinite Q := by dsimp [Q]; infer_instance
  -- Tonelli reduces the product to the already established inner identity.
  rw [lintegral_prod _ (hV.indicator hS).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hμ] with y hy
  simp only [dite_eq_left hy]
  have hSy : MeasurableSet (Prod.mk y ⁻¹' S) := hS.preimage measurable_prodMk_left
  rw [show (fun z => S.indicator (fun p => ENNReal.ofReal
      ((Matrix.vandermonde (brownianChamberEndpoint q (G p))).det /
        (Matrix.vandermonde x.val).det) * f (G p)) (y, z)) =
      (Prod.mk y ⁻¹' S).indicator (fun z => ENNReal.ofReal
      ((Matrix.vandermonde (brownianChamberEndpoint q (G (y, z)))).det /
        (Matrix.vandermonde x.val).det) * f (G (y, z))) from rfl,
    lintegral_indicator hSy]
  exact brownianChamber_suffix_test_integral q x ⟨y, hy⟩ f hf

private theorem measurable_entrance_ratio {n : ℕ} (x : BrownianChamber n) :
    Measurable (fun y : Fin n → ℝ => ENNReal.ofReal
      ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)) := by
  -- The Vandermonde is polynomial in the endpoint coordinates.
  apply Measurable.ennreal_ofReal
  apply Measurable.div_const
  apply Continuous.measurable
  apply Continuous.matrix_det
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
  fun_prop

/-- Weighting the surviving cut position gives the ambient Doob transition,
by `brownianChamberDoobPathLaw_apply` and `brownianChamberDoobPathKernel_endpoint`.
The endpoint identity includes the exact zero-time atom. -/
theorem brownianChamber_weighted_position_law {n : ℕ} (s : ℝ≥0)
    (x : BrownianChamber n) :
    ((((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).restrict
      {w | ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x.val i + w i t)}).map
        (fun w i => x.val i + w i s)).withDensity (fun y => ENNReal.ofReal
          ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det))) =
      (brownianChamberDoobKernel s x).map (Subtype.val : BrownianChamber n → Fin n → ℝ) := by
  have hU : Measurable (fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x.val i + w i s) :=
    Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x.val i)
  have he : Measurable (brownianChamberEndpoint (n := n) s) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Compare endpoint events under the literal compact path tilt.
  rw [← brownianChamberDoobPathKernel_endpoint s x, brownianChamberDoobPathKernel_apply]
  ext B hB
  rw [withDensity_apply _ hB, setLIntegral_map hB (measurable_entrance_ratio x) hU,
    Measure.restrict_restrict (hU hB), Measure.map_apply he hB,
    brownianChamberDoobPathLaw_apply _ _ _ (he hB)]
  rfl

/-- The translated suffix of the literal compact Doob law is mixed by its
actual cut-position transition, by `brownianChamber_position_increment_restrict`,
`brownianChamber_suffix_test_product_integral` and
`brownianChamber_weighted_position_law`. All durations and ranks are allowed. -/
theorem brownianChamberDoobPathLaw_suffix {n : ℕ} (s q : ℝ≥0)
    (x : BrownianChamber n) :
    (brownianChamberDoobPathLaw (s + q) x).map (brownianChamberPathSuffix s q) =
      (brownianChamberDoobPathKernel n q) ∘ₘ (brownianChamberDoobKernel s x) := by
  classical
  ext E hE
  let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  let A := {w : Fin n → C(ℝ≥0, ℝ) |
    ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x.val i + w i t)}
  let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x.val i + w i s
  let μ := (P.restrict A).map U
  let J := fun w => (U w, brownianVectorIncrementPathOn q s w)
  let G := brownianChamberPathFromIncrement (n := n) q
  let S := G ⁻¹' brownianChamberSurvival q
  let R := fun y : Fin n → ℝ => ENNReal.ofReal
    ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)
  let F := fun y : Fin n → ℝ => if hy : StrictMono y then
    brownianChamberDoobPathKernel n q ⟨y, hy⟩ E else 0
  let H := S.indicator (fun p => R (brownianChamberEndpoint q (G p)) * E.indicator 1 (G p))
  have hU : Measurable U := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x.val i)
  have hJ : Measurable J := by
    let : LocallyCompactSpace (Set.Iic q) := isClosed_Iic.locallyCompactSpace
    exact hU.prodMk (Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr
      fun t => ((ContinuousMap.measurable_eval (s + t.val)).comp (measurable_pi_apply i)).sub
        ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)))
  have hA : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] A := by
    simpa only [Set.mem_univ, true_and, and_true] using
      brownianChamber_prefix_event_measurable s x.val Set.univ MeasurableSet.univ
        Set.univ MeasurableSet.univ
  have hG : Measurable G := measurable_brownianChamberPathFromIncrement q
  have hS : MeasurableSet S := measurableSet_ordered_paths.preimage hG
  have he : Measurable (brownianChamberEndpoint (n := n) q) := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hR : Measurable R := measurable_entrance_ratio x
  have hF : Measurable F := (Kernel.measurable_coe _ hE).dite measurable_const
    (measurableSet_brownian_chamber n)
  have hH : Measurable H := ((hR.comp (he.comp hG)).mul
    ((measurable_const.indicator hE).comp hG)).indicator hS
  have hμ : μ = brownianChamberKernel n s x.val :=
    (brownianChamberKernel_eq_wiener_restrict_map n s x.val).symm
  -- Use the checked product integral, with the indicator as suffix test.
  have hprod : (∫⁻ p, H p ∂μ.prod (P.map (brownianVectorPathOn q))) =
      ∫⁻ y, R y * F y ∂μ := by
    -- Survival supports the cut law on the chamber, where the checked identity applies.
    have hm : ∀ᵐ y ∂μ, StrictMono y := hμ ▸ brownianChamberKernel_ae_strictMono s x.val
    simpa only [H, R, F, mul_dite, mul_zero, lintegral_indicator_one hE] using
      brownianChamber_suffix_test_product_integral q x μ hm (E.indicator 1)
        (measurable_const.indicator hE)
  -- The weighted position measure is identified through its ambient pushforward.
  change (∫⁻ p, H p ∂μ.prod (P.map (brownianVectorPathOn q))) = ∫⁻ y, (R * F) y ∂μ at hprod
  rw [← lintegral_withDensity_eq_lintegral_mul _ hR hF,
    brownianChamber_weighted_position_law s x, lintegral_map hF measurable_subtypeVal] at hprod
  have hFeq (y : BrownianChamber n) : F y.val = brownianChamberDoobPathKernel n q y E :=
    dite_eq_left y.property
  simp only [hFeq] at hprod
  -- Pull the single measurable test through the restricted joint restart law.
  rw [← brownianChamber_position_increment_restrict s q x.val A hA,
    lintegral_map hH hJ] at hprod
  rw [Measure.bind_apply hE (Kernel.aemeasurable _), ← hprod,
    Measure.map_apply (measurable_brownianChamberPathSuffix s q) hE,
    brownianChamberDoobPathLaw_apply _ _ _
      ((measurable_brownianChamberPathSuffix s q) hE)]
  -- Reconstruction identifies both the test and the suffix survival event.
  have hsurv (w : Fin n → C(ℝ≥0, ℝ)) : J w ∈ S ↔
      ∀ t : ℝ≥0, t ≤ q → StrictMono
        (fun i => (x.val i + w i s) + (w i (s + t) - w i s)) := by
    -- Reparameterize the reconstructed compact survival event by nonnegative times.
    constructor
    · intro h t ht; exact h ⟨t, t.val_nonneg, ht⟩
    · intro h t; exact h ⟨t.val, t.property.1⟩ t.property.2
  have hind : (fun w => H (J w)) = (J ⁻¹' S ∩
      (fun w => G (J w)) ⁻¹' E).indicator
        (fun w => R (fun i => x.val i + w i (s + q))) := by
    -- Cancel the cut value at the terminal time and combine the two indicators.
    funext w
    have hend : brownianChamberEndpoint q (G (J w)) =
        fun i => x.val i + w i (s + q) := by
      funext i; change (x.val i + w i s) + (w i (s + q) - w i s) = _; ring
    by_cases hs : J w ∈ S <;> by_cases ht : G (J w) ∈ E <;> simp [H, hend, hs, ht]
  rw [hind]
  change _ = ∫⁻ w, ((J ⁻¹' S ∩ (G ∘ J) ⁻¹' E).indicator
    (fun w => R (fun i => x.val i + w i (s + q)))) w ∂P.restrict A
  rw [lintegral_indicator (hS.preimage hJ |>.inter (hE.preimage (hG.comp hJ))),
    Measure.restrict_restrict (hS.preimage hJ |>.inter (hE.preimage (hG.comp hJ)))]
  congr 2
  ext w
  have hgJ : (G ∘ J) w = brownianChamberPathSuffix s q
      (fun i => brownianChamberPath (s + q) (x.val i) (w i)) :=
    (brownianChamberPathSuffix_wiener s q x.val w).symm
  simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, hsurv,
    hgJ, brownianChamber_survival_split]
  tauto

/-- Moving the lower endpoint forward gives the entrance window at the new
time, by `brownianChamberDoobPathLaw_suffix` and `brownianChamberEntranceMeasure_comp`.
The clocks are relative; zero durations and rank zero are included. -/
theorem brownianChamberEntranceWindow_suffix (n : ℕ) (a s q : ℝ≥0) (ha : 0 < a) :
    (brownianChamberEntranceWindow n a (s + q)).map (brownianChamberPathSuffix s q) =
      brownianChamberEntranceWindow n (a + s) q := by
  -- Transfer the suffix identity through the entrance mixture and compose its positions.
  rw [brownianChamberEntranceWindow, Measure.map_comp _ _
    (measurable_brownianChamberPathSuffix s q), brownianChamberEntranceWindow,
    ← brownianChamberEntranceMeasure_comp a s ha, Measure.comp_assoc]
  congr 1
  ext x : 1
  rw [Kernel.map_apply _ (measurable_brownianChamberPathSuffix s q),
    brownianChamberDoobPathKernel_apply, Kernel.comp_apply]
  exact brownianChamberDoobPathLaw_suffix s q x

/-- A nested entrance window has the same law after translating the lower cut
and restricting the upper cut, by `brownianChamberEntranceWindow_suffix` and
`brownianChamberEntranceWindow_restrict`. The elapsed lengths may vanish. -/
theorem brownianChamberEntranceWindow_nested (n : ℕ) (a s q r : ℝ≥0) (ha : 0 < a) :
    ((brownianChamberEntranceWindow n a (s + (q + r))).map
      (brownianChamberPathSuffix s (q + r))).map (brownianChamberPathRestrict q r) =
        brownianChamberEntranceWindow n (a + s) q := by
  -- Apply the lower restriction, then the upper restriction in its new relative clock.
  rw [brownianChamberEntranceWindow_suffix n a s (q + r) ha,
    brownianChamberEntranceWindow_restrict]

end PathLaws
