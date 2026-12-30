/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobSemigroup

/-! # Compact Brownian chamber Doob path laws -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The compact standard Wiener rows, killed on leaving the strict chamber and
weighted by the terminal Vandermonde ratio, as in
`brownianChamberDoobKernel_map_eq_path_tilt`. -/
noncomputable def brownianChamberDoobPathLaw {n : ℕ} (T : ℝ≥0)
    (x : BrownianChamber n) : Measure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :=
  ((brownianChamberPathsKernel n T x.val).restrict (brownianChamberSurvival T)).withDensity
    (fun X => ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint T X)).det /
      (Matrix.vandermonde x.val).det))

/-- At positive time the terminal law of the compact path tilt is the Doob
transition, by `brownianChamberDoobKernel_map_eq_path_tilt`. -/
theorem brownianChamberDoobPathLaw_endpoint {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (x : BrownianChamber n) :
    (brownianChamberDoobPathLaw T x).map (brownianChamberEndpoint T) =
      (brownianChamberDoobKernel T x).map (Subtype.val : BrownianChamber n → (Fin n → ℝ)) := by
  -- Identify the compact path kernel with the product of standard Wiener rows.
  rw [brownianChamberDoobPathLaw, brownianChamberPathsKernel_apply]
  exact (brownianChamberDoobKernel_map_eq_path_tilt
    (fun _ => DL.standardWienerPathLaw) (fun _ => DL.standardWienerPathLaw_isBrownian)
    T hT x).symm

/-- At positive time the compact path tilt has total mass one, by
`brownianChamberDoobKernel_isMarkov` and `brownianChamberDoobPathLaw_endpoint`. -/
theorem brownianChamberDoobPathLaw_mass_pos {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (x : BrownianChamber n) : brownianChamberDoobPathLaw T x Set.univ = 1 := by
  -- Push forward by terminal evaluation; the Doob kernel is Markov.
  have he : Measurable (brownianChamberEndpoint (n := n) T) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  let := brownianChamberDoobKernel_isMarkov (n := n) T
  have h := congrArg (fun μ => μ Set.univ) (brownianChamberDoobPathLaw_endpoint T hT x)
  rw [Measure.map_apply he MeasurableSet.univ,
    Measure.map_apply measurable_subtypeVal MeasurableSet.univ] at h
  simpa only [Set.preimage_univ, measure_univ] using h

/-- At zero time the literal compact tilt is the constant initial path, by
`brownianChamberPathsKernel_zero`. -/
theorem brownianChamberDoobPathLaw_zero {n : ℕ} (x : BrownianChamber n) :
    brownianChamberDoobPathLaw 0 x =
      Measure.dirac (fun i => ContinuousMap.const (Set.Icc (0 : ℝ) (0 : ℝ≥0)) (x.val i)) := by
  classical
  -- The compact Wiener law is the initial path, which survives and has weight one.
  have hA : MeasurableSet (brownianChamberSurvival (n := n) 0) :=
    measurableSet_ordered_paths
  have hmem : (fun i => ContinuousMap.const (Set.Icc (0 : ℝ) (0 : ℝ≥0)) (x.val i)) ∈
      brownianChamberSurvival 0 := fun _ => x.property
  rw [brownianChamberDoobPathLaw, brownianChamberPathsKernel_zero, restrict_dirac' hA,
    ite_eq_left hmem, dirac_withDensity]
  have hdet : (Matrix.vandermonde x.val).det ≠ 0 :=
    ne_of_gt (vandermonde_det_pos_of_strictMono x.val x.property)
  change ENNReal.ofReal ((Matrix.vandermonde x.val).det / (Matrix.vandermonde x.val).det) • _ = _
  simp only [div_self hdet,
    ENNReal.ofReal_one, one_smul]

/-- The literal compact path tilt is a probability measure, including at zero,
by `brownianChamberDoobPathLaw_mass_pos` and `brownianChamberDoobPathLaw_zero`. -/
theorem brownianChamberDoobPathLaw_mass {n : ℕ} (T : ℝ≥0)
    (x : BrownianChamber n) : brownianChamberDoobPathLaw T x Set.univ = 1 := by
  -- The zero-time atom has unit mass; positive times use the Doob transition.
  by_cases hT : T = 0
  · subst T
    rw [brownianChamberDoobPathLaw_zero, measure_univ]
  · exact brownianChamberDoobPathLaw_mass_pos T (pos_iff_ne_zero.mpr hT) x

private theorem measurable_doob_chamber_eval {n : ℕ} (s t : ℝ≥0) (ht : t ≤ s)
    (i : Fin n) : Measurable[brownianVectorNaturalFiltration (ι := Fin n) s]
      (fun w : Fin n → C(ℝ≥0, ℝ) => w i t) := by
  -- Each observation before the cut generates the natural filtration.
  rw [brownianVectorNaturalFiltration_eq_iSup_provider]
  exact (((comap_measurable (fun w : Fin n → C(ℝ≥0, ℝ) => w i t)).iSup' ht).iSup' t).iSup' i

private theorem measurable_doob_chamber_prefix {n : ℕ} (s : ℝ≥0) (x : Fin n → ℝ) :
    Measurable[brownianVectorNaturalFiltration (ι := Fin n) s]
      (fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath s (x i) (w i)) := by
  -- Every evaluation of the compact prefix is an observation before the cut.
  let : MeasurableSpace (Fin n → C(ℝ≥0, ℝ)) := brownianVectorNaturalFiltration s
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (measurable_doob_chamber_eval s ⟨u.val, u.property.1⟩ u.property.2 i).const_add (x i)

private theorem measurable_doob_chamber_increment {n : ℕ} (q s : ℝ≥0) :
    Measurable (brownianVectorIncrementPathOn (ι := Fin n) q s) := by
  -- The increment is the difference of two measurable path evaluations.
  let : LocallyCompactSpace (Set.Iic q) := isClosed_Iic.locallyCompactSpace
  exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    ((ContinuousMap.measurable_eval (s + u.val)).comp (measurable_pi_apply i)).sub
      ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i))

/-- A compact prefix event intersected with survival and an intermediate-position
 test belongs to the natural filtration, as in `brownianChamber_survival_iff`. -/
theorem brownianChamber_prefix_event_measurable {n : ℕ} (s : ℝ≥0) (x : Fin n → ℝ)
    (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))) (hE : MeasurableSet E)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s]
      {w : Fin n → C(ℝ≥0, ℝ) |
        (fun i => brownianChamberPath s (x i) (w i)) ∈ E ∧
        (∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)) ∧
        (fun i => x i + w i s) ∈ A} := by
  -- Pull the path event and survival back through the compact prefix map.
  have hp := measurable_doob_chamber_prefix s x
  have hs : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s]
      {w : Fin n → C(ℝ≥0, ℝ) |
        ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)} := by
    have h := measurableSet_ordered_paths.preimage hp
    convert h using 1
    ext w
    exact (brownianChamber_survival_iff s x w).symm
  -- The position test uses only evaluation at the cut.
  have hu : Measurable[brownianVectorNaturalFiltration (ι := Fin n) s]
      (fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s) := by
    let : MeasurableSpace (Fin n → C(ℝ≥0, ℝ)) := brownianVectorNaturalFiltration s
    exact Measurable.of_eval fun i => (measurable_doob_chamber_eval s s le_rfl i).const_add (x i)
  exact (hp hE).inter (hs.inter (hu hA))

/-- On any prefix event, the cut position and subsequent compact Wiener increments
have product law, by `brownianChamber_increment_restrict`. -/
theorem brownianChamber_position_increment_restrict {n : ℕ} (s q : ℝ≥0)
    (x : Fin n → ℝ) (E : Set (Fin n → C(ℝ≥0, ℝ)))
    (hE : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] E) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s
    ((P.restrict E).map (fun w => (U w, brownianVectorIncrementPathOn q s w))) =
      ((P.restrict E).map U).prod (P.map (brownianVectorPathOn q)) := by
  intro P U
  have hU : Measurable[brownianVectorNaturalFiltration (ι := Fin n) s] U := by
    -- The cut position belongs to the natural filtration.
    let : MeasurableSpace (Fin n → C(ℝ≥0, ℝ)) := brownianVectorNaturalFiltration s
    exact Measurable.of_eval fun i => (measurable_doob_chamber_eval s s le_rfl i).const_add (x i)
  have hU' : Measurable U := hU.mono (Filtration.le _ _) le_rfl
  have hZ := measurable_doob_chamber_increment (n := n) q s
  -- Test rectangles by applying the increment law to the event E intersected
  -- with the inverse image of the position test.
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
    -- Rearrange the rectangle as a future test and a prefix event.
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  rw [hrect, Set.inter_comm (U ⁻¹' A) E]
  exact hlaw

/-- The terminal Vandermonde ratio integrates to one under the killed endpoint
law, including at zero, by `brownianChamberDoobKernel_lintegral`. -/
theorem brownianChamberKernel_lintegral_vandermonde_ratio {n : ℕ} (q : ℝ≥0)
    (x : BrownianChamber n) :
    ∫⁻ y, ENNReal.ofReal ((Matrix.vandermonde y).det /
      (Matrix.vandermonde x.val).det) ∂brownianChamberKernel n q x.val = 1 := by
  by_cases hq : q = 0
  · -- At zero, the killed endpoint law is the Dirac measure at the start.
    subst q
    rw [brownianChamberKernel_zero n x.val x.property, lintegral_dirac']
    · rw [div_self (ne_of_gt (vandermonde_det_pos_of_strictMono x.val x.property)),
          ENNReal.ofReal_one]
    · apply Measurable.ennreal_ofReal
      apply Measurable.div_const
      apply Continuous.measurable
      apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
      fun_prop
  · -- At positive time this is the total mass of the Markov Doob transition.
    let := brownianChamberDoobKernel_isMarkov (n := n) q
    have h := brownianChamberDoobKernel_lintegral q (pos_iff_ne_zero.mpr hq) x
      (fun _ => 1) measurable_const
    simpa only [mul_one, lintegral_one, measure_univ] using h.symm

/-- The killed endpoint kernel is obtained from the full standard Wiener rows
by restriction to strict survival and evaluation at the terminal time, as in
`brownianChamberKernel_apply`. -/
theorem brownianChamberKernel_eq_wiener_restrict_map (n : ℕ) (T : ℝ≥0)
    (x : Fin n → ℝ) :
    brownianChamberKernel n T x =
      (((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).restrict
        {w | ∀ t : ℝ≥0, t ≤ T → StrictMono (fun i => x i + w i t)}).map
          (fun w i => x i + w i T)) := by
  -- Commute the product with the compact path map and pull back survival.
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
  -- The compact survival event is the same event in nonnegative time.
  congr 2
  ext w
  exact brownianChamber_survival_iff T x w

/-- On a fresh standard Wiener suffix, the terminal Vandermonde ratio integrates
 to one over strict survival, by `brownianChamberKernel_lintegral_vandermonde_ratio`. -/
theorem brownianChamber_wiener_survival_lintegral_ratio {n : ℕ} (q : ℝ≥0)
    (x : BrownianChamber n) :
    ∫⁻ w, ENNReal.ofReal ((Matrix.vandermonde (fun i => x.val i + w i q)).det /
      (Matrix.vandermonde x.val).det) ∂((DL.brownianRowLaw n :
        Measure (Fin n → C(ℝ≥0, ℝ))).restrict
          {w | ∀ t : ℝ≥0, t ≤ q → StrictMono (fun i => x.val i + w i t)}) = 1 := by
  -- Transfer the integral through the endpoint map to the killed kernel.
  have hv : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal
      ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  have he : Measurable (fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x.val i + w i q) :=
    Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval q).comp (measurable_pi_apply i)).const_add (x.val i)
  have h := brownianChamberKernel_lintegral_vandermonde_ratio q x
  rw [brownianChamberKernel_eq_wiener_restrict_map, lintegral_map hv he] at h
  exact h

/-- The fresh compact Wiener suffix has unit terminal-ratio integral over
survival, by `brownianChamber_wiener_survival_lintegral_ratio`. -/
theorem brownianChamber_compact_suffix_lintegral_ratio {n : ℕ} (q : ℝ≥0)
    (x : BrownianChamber n) :
    ∫⁻ z in {z : Fin n → C(Set.Iic q, ℝ) |
      ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => x.val i + z i ⟨t, ht⟩)},
      ENNReal.ofReal ((Matrix.vandermonde (fun i => x.val i + z i ⟨q, le_rfl⟩)).det /
        (Matrix.vandermonde x.val).det) ∂((DL.brownianRowLaw n :
          Measure (Fin n → C(ℝ≥0, ℝ))).map (brownianVectorPathOn q)) = 1 := by
  let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  let S : Set (Fin n → C(Set.Iic q, ℝ)) := {z |
    ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => x.val i + z i ⟨t, ht⟩)}
  let F := brownianVectorPathOn (ι := Fin n) q
  let V := fun z : Fin n → C(Set.Iic q, ℝ) => ENNReal.ofReal
    ((Matrix.vandermonde (fun i => x.val i + z i ⟨q, le_rfl⟩)).det /
      (Matrix.vandermonde x.val).det)
  -- Reparameterize compact nonnegative-time paths onto the real interval.
  let g : (Fin n → C(Set.Iic q, ℝ)) → Fin n → C(Set.Icc (0 : ℝ) q, ℝ) :=
    fun z i => ⟨fun t => x.val i + z i ⟨⟨t.val, t.property.1⟩, t.property.2⟩, by fun_prop⟩
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).const_add (x.val i)
  have hS : MeasurableSet S := by
    have h := measurableSet_ordered_paths.preimage hg
    convert h using 1
    ext z
    constructor
    · intro hz t
      exact hz ⟨t.val, t.property.1⟩ t.property.2
    · intro hz t ht
      exact hz ⟨t, t.val_nonneg, ht⟩
  have hF : Measurable F := by
    let : LocallyCompactSpace (Set.Iic q) := isClosed_Iic.locallyCompactSpace
    exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
      (ContinuousMap.measurable_eval u.val).comp (measurable_pi_apply i)
  have hV : Measurable V := by
    have hdet : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
      apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
      fun_prop
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply hdet.measurable.comp
    exact Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).const_add (x.val i)
  -- Pull restriction and the integral back to the full Wiener rows.
  change ∫⁻ z, V z ∂((P.map F).restrict S) = 1
  rw [Measure.restrict_map hF hS, lintegral_map hV hF]
  exact brownianChamber_wiener_survival_lintegral_ratio q x

private theorem measurable_doob_suffix_survival {n : ℕ} (q : ℝ≥0) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) |
      ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩)} := by
  -- Reparameterize each suffix as a path on the compact real interval.
  let f : ((Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) →
      Fin n → C(Set.Icc (0 : ℝ) q, ℝ) := fun p i =>
    ⟨fun t => p.1 i + p.2 i ⟨⟨t.val, t.property.1⟩, t.property.2⟩, by fun_prop⟩
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((measurable_pi_apply i).comp measurable_fst).add
      ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd))
  -- Compact path survival is Borel, and its pullback is the suffix event.
  convert measurableSet_ordered_paths.preimage hf using 1
  ext p
  constructor
  · intro h t
    exact h ⟨t.val, t.property.1⟩ t.property.2
  · intro h t ht
    exact h ⟨t, t.val_nonneg, ht⟩

/-- Integrating the full terminal ratio over a fresh compact Wiener suffix
leaves the prefix Vandermonde ratio, by
`brownianChamber_compact_suffix_lintegral_ratio` and
`brownianChamber_vandermonde_ratio_mul`. -/
theorem brownianChamber_suffix_ratio_integral {n : ℕ} (q : ℝ≥0)
    (x : BrownianChamber n) (μ : Measure (Fin n → ℝ))
    (hμ : ∀ᵐ y ∂μ, StrictMono y) :
    let Q := (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianVectorPathOn q)
    let S : Set ((Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) := {p |
      ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩)}
    (∫⁻ p, S.indicator (fun p => ENNReal.ofReal
      ((Matrix.vandermonde (fun i => p.1 i + p.2 i ⟨q, le_rfl⟩)).det /
        (Matrix.vandermonde x.val).det)) p ∂μ.prod Q) =
      ∫⁻ y, ENNReal.ofReal ((Matrix.vandermonde y).det /
        (Matrix.vandermonde x.val).det) ∂μ := by
  intro Q S
  let R : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal ((Matrix.vandermonde b).det / (Matrix.vandermonde a).det)
  let Z := fun p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) =>
    fun i => p.1 i + p.2 i ⟨q, le_rfl⟩
  have hR : Measurable (Function.uncurry R) := by
    have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
      apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
      fun_prop
    exact ((hv.measurable.comp measurable_snd).div
      (hv.measurable.comp measurable_fst)).ennreal_ofReal
  have hZ : Measurable Z := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add
      ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd))
  have hS : MeasurableSet S := measurable_doob_suffix_survival q
  have hpair : Measurable (fun p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) => (x.val, Z p)) :=
    measurable_const.prodMk hZ
  have hV : Measurable (fun p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) => R x.val (Z p)) := by
    change Measurable ((Function.uncurry R) ∘ (fun p => (x.val, Z p)))
    exact hR.comp hpair
  have hQ : SFinite Q := by
    dsimp [Q]
    infer_instance
  let := hQ
  -- Tonelli reduces the product integral to one suffix integral per position.
  change (∫⁻ p, S.indicator (fun p => R x.val (Z p)) p ∂μ.prod Q) = _
  rw [lintegral_prod _ (hV.indicator hS).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hμ] with y hy
  let Sy : Set (Fin n → C(Set.Iic q, ℝ)) := Prod.mk y ⁻¹' S
  let v : (Fin n → C(Set.Iic q, ℝ)) → ℝ≥0∞ := fun z => R y (Z (y, z))
  have hSy : MeasurableSet Sy := hS.preimage measurable_prodMk_left
  have hv : Measurable v := by
    change Measurable ((Function.uncurry R) ∘ (fun z => (y, Z (y, z))))
    exact hR.comp (measurable_const.prodMk (hZ.comp measurable_prodMk_left))
  -- Survival makes the terminal vector ordered, so the two ratios cancel.
  have hfactor (z : Fin n → C(Set.Iic q, ℝ)) :
      S.indicator (fun p => R x.val (Z p)) (y, z) =
        R x.val y * Sy.indicator v z := by
    by_cases hz : z ∈ Sy
    · have hz' : StrictMono (Z (y, z)) := hz q le_rfl
      simp only [Set.indicator_of_mem hz, Set.indicator_of_mem (show (y, z) ∈ S from hz)]
      exact (brownianChamber_vandermonde_ratio_mul x ⟨y, hy⟩ ⟨Z (y, z), hz'⟩).symm
    · simp only [Set.indicator_of_notMem hz, Set.indicator_of_notMem
        (show (y, z) ∉ S from hz), mul_zero]
  simp_rw [hfactor]
  rw [lintegral_const_mul _ (hv.indicator hSy), lintegral_indicator hSy]
  -- The suffix ratio has integral one at every chamber starting point.
  have hn := brownianChamber_compact_suffix_lintegral_ratio q ⟨y, hy⟩
  change (∫⁻ z in Sy, v z ∂Q) = 1 at hn
  rw [hn, mul_one]

/-- Restrict each compact path on `[0,s+q]` to `[0,s]`. -/
def brownianChamberPathRestrict {n : ℕ} (s q : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + q) : ℝ), ℝ)) :
    Fin n → C(Set.Icc (0 : ℝ) s, ℝ) :=
  fun i => (X i).comp ⟨fun t => ⟨t.val, t.property.1,
      t.property.2.trans (by exact_mod_cast (le_self_add : s ≤ s +
    q))⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- Restriction of compact paths is measurable, by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberPathRestrict {n : ℕ} (s q : ℝ≥0) :
    Measurable (brownianChamberPathRestrict (n := n) s q) := by
  -- Every prefix evaluation is an evaluation of the original path.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + q) : ℝ), ℝ) => X i ⟨t.val,
      t.property.1,
    t.property.2.trans (by exact_mod_cast (le_self_add : s ≤ s + q))⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)

/-- The intermediate position of a surviving prefix lies in the strict chamber,
using `brownianChamber_survival_iff`. -/
theorem brownianChamber_prefix_position_ae {n : ℕ} (s : ℝ≥0) (x : Fin n → ℝ)
    (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))) (hE : MeasurableSet E) :
    ∀ᵐ y ∂(((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).restrict
      {w | (fun i => brownianChamberPath s (x i) (w i)) ∈ E ∧
        ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)}).map
        (fun w i => x i + w i s)), StrictMono y := by
  let A : Set (Fin n → C(ℝ≥0, ℝ)) := {w |
    (fun i => brownianChamberPath s (x i) (w i)) ∈ E ∧
      ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)}
  have hA : MeasurableSet A := by
    have hp := measurable_doob_chamber_prefix s x
    have hs : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s]
        {w : Fin n → C(ℝ≥0, ℝ) |
          ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)} := by
      have h := measurableSet_ordered_paths.preimage hp
      convert h using 1
      ext w
      exact (brownianChamber_survival_iff s x w).symm
    exact Filtration.le _ _ _ ((hp hE).inter hs)
  have hU : Measurable (fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s) :=
    Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x i)
  -- The survival event includes the cut itself; transfer it through the map.
  rw [ae_map_iff hU.aemeasurable (measurableSet_brownian_chamber n)]
  filter_upwards [ae_restrict_mem hA] with w hw
  exact hw.2 s le_rfl

/-- For a measurable surviving prefix event, integrating the terminal weight
across the suffix leaves the weight at the cut, by
`brownianChamber_position_increment_restrict` and
`brownianChamber_suffix_ratio_integral`. -/
theorem brownianChamber_prefix_suffix_ratio {n : ℕ} (s q : ℝ≥0)
    (x : BrownianChamber n) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (hE : MeasurableSet E) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let A := {w : Fin n → C(ℝ≥0, ℝ) |
      (fun i => brownianChamberPath s (x.val i) (w i)) ∈ E ∧
      ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x.val i + w i t)}
    let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x.val i + w i s
    let J := fun w => (U w, brownianVectorIncrementPathOn q s w)
    let S : Set ((Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) := {p |
      ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩)}
    (∫⁻ p, S.indicator (fun p => ENNReal.ofReal
      ((Matrix.vandermonde (fun i => p.1 i + p.2 i ⟨q, le_rfl⟩)).det /
        (Matrix.vandermonde x.val).det)) p ∂((P.restrict A).map J)) =
      ∫⁻ y, ENNReal.ofReal ((Matrix.vandermonde y).det /
        (Matrix.vandermonde x.val).det) ∂((P.restrict A).map U) := by
  intro P A U J S
  -- A prefix event intersected with survival belongs to the natural filtration.
  have hA : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] A := by
    have hp := measurable_doob_chamber_prefix s x.val
    have hs : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s]
        {w : Fin n → C(ℝ≥0, ℝ) |
          ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x.val i + w i t)} := by
      have h := measurableSet_ordered_paths.preimage hp
      convert h using 1
      ext w
      exact (brownianChamber_survival_iff s x.val w).symm
    exact (hp hE).inter hs
  -- The joint law factors, and survival puts the intermediate position in the chamber.
  rw [brownianChamber_position_increment_restrict s q x.val A hA]
  exact brownianChamber_suffix_ratio_integral q x ((P.restrict A).map U)
    (brownianChamber_prefix_position_ae s x.val E hE)

/-- Evaluation of the literal path tilt on an event, using
`brownianChamberPathsKernel_apply` and `brownianChamber_survival_iff`. -/
theorem brownianChamberDoobPathLaw_apply {n : ℕ} (T : ℝ≥0)
    (x : BrownianChamber n) (E : Set (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)))
    (hE : MeasurableSet E) :
    brownianChamberDoobPathLaw T x E =
      ∫⁻ w in {w : Fin n → C(ℝ≥0, ℝ) |
        (fun i => brownianChamberPath T (x.val i) (w i)) ∈ E ∧
        ∀ t : ℝ≥0, t ≤ T → StrictMono (fun i => x.val i + w i t)},
        ENNReal.ofReal ((Matrix.vandermonde (fun i => x.val i + w i T)).det /
          (Matrix.vandermonde x.val).det) ∂(DL.brownianRowLaw n) := by
  let F := fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath T (x.val i) (w i)
  have hF : Measurable F := (continuous_brownianChamberPaths_joint T).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hc (i : Fin n) : Measurable (brownianChamberPath T (x.val i)) :=
    (continuous_brownianChamberPath_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hv : Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
      ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint T X)).det /
        (Matrix.vandermonde x.val).det)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
      X i ⟨T, T.val_nonneg, le_rfl⟩ ^ (j : ℕ))
    fun_prop
  -- Pull both the event and survival back through the compact Wiener map.
  have hES : MeasurableSet (E ∩ brownianChamberSurvival T) :=
    hE.inter measurableSet_ordered_paths
  rw [brownianChamberDoobPathLaw, withDensity_apply _ hE,
    Measure.restrict_restrict hE, brownianChamberPathsKernel_apply,
    ← Measure.pi_map_pi (fun i => (hc i).aemeasurable),
    Measure.restrict_map hF hES, lintegral_map hv hF]
  have hset : F ⁻¹' (E ∩ brownianChamberSurvival T) =
      {w : Fin n → C(ℝ≥0, ℝ) |
        F w ∈ E ∧ ∀ t : ℝ≥0, t ≤ T → StrictMono (fun i => x.val i + w i t)} := by
    ext w
    exact and_congr_right fun _ => (brownianChamber_survival_iff T x.val w)
  rw [hset]
  rfl

/-- Restriction preserves the literal terminal tilt, by
`brownianChamber_survival_split` and `brownianChamber_prefix_suffix_ratio`. -/
theorem brownianChamberDoobPathLaw_restrict {n : ℕ} (s q : ℝ≥0)
    (x : BrownianChamber n) :
    (brownianChamberDoobPathLaw (s + q) x).map (brownianChamberPathRestrict s q) =
      brownianChamberDoobPathLaw s x := by
  classical
  -- Test a prefix event, and factor its joint cut-position and increment law.
  apply Measure.ext
  intro E hE
  let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  let A := {w : Fin n → C(ℝ≥0, ℝ) |
    (fun i => brownianChamberPath s (x.val i) (w i)) ∈ E ∧
      ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x.val i + w i t)}
  let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x.val i + w i s
  let J := fun w => (U w, brownianVectorIncrementPathOn q s w)
  let S : Set ((Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) := {p |
    ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩)}
  let R := fun y : Fin n → ℝ => ENNReal.ofReal
    ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)
  let Z := fun p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) =>
    fun i => p.1 i + p.2 i ⟨q, le_rfl⟩
  have hR : Measurable R := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  have hU : Measurable U := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x.val i)
  have hJ : Measurable J := hU.prodMk (measurable_doob_chamber_increment q s)
  have hZ : Measurable Z := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add
      ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd))
  have hS : MeasurableSet S := measurable_doob_suffix_survival q
  have h := brownianChamber_prefix_suffix_ratio s q x E hE
  change (∫⁻ p, S.indicator (fun p => R (Z p)) p ∂((P.restrict A).map J)) =
    ∫⁻ y, R y ∂((P.restrict A).map U) at h
  have hV : Measurable (fun p => S.indicator (fun p => R (Z p)) p) :=
    (show Measurable (fun p => R (Z p)) from hR.comp hZ).indicator hS
  rw [lintegral_map hV hJ, lintegral_map hR hU] at h
  -- Pull suffix survival back to the rows and combine it with prefix survival.
  have hind : (fun w => S.indicator (fun p => R (Z p)) (J w)) =
      (J ⁻¹' S).indicator (fun w => R (fun i => x.val i + w i (s + q))) := by
    funext w
    by_cases hw : J w ∈ S
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ J ⁻¹' S from hw)]
      congr 2
      funext i
      change (x.val i + w i s) + (w i (s + q) - w i s) = _
      ring
    · exact (Set.indicator_of_notMem hw _).trans
        (Set.indicator_of_notMem (show w ∉ J ⁻¹' S from hw) _).symm
  rw [hind, lintegral_indicator (hS.preimage hJ),
    Measure.restrict_restrict (hS.preimage hJ)] at h
  -- Compact restriction commutes with the Wiener path map, including at zero.
  rw [Measure.map_apply (measurable_brownianChamberPathRestrict s q) hE,
    brownianChamberDoobPathLaw_apply _ _ _
      ((measurable_brownianChamberPathRestrict s q) hE),
    brownianChamberDoobPathLaw_apply _ _ _ hE]
  convert h using 1
  congr 2
  ext w
  have hp : brownianChamberPathRestrict s q
      (fun i => brownianChamberPath (s + q) (x.val i) (w i)) =
      (fun i => brownianChamberPath s (x.val i) (w i)) := rfl
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hp]
  change (_ ∧ _) ↔ ((∀ t : ℝ≥0, ∀ ht : t ≤ q,
    StrictMono (fun i => (x.val i + w i s) + (w i (s + t) - w i s))) ∧ _ ∧ _)
  rw [brownianChamber_survival_split]
  tauto

end PathLaws
