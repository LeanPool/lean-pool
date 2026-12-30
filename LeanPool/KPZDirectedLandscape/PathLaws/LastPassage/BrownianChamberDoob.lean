/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianVandermondeHarmonic
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.OneSided
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Basic

/-! # Vandermonde on the Brownian chamber -/

@[expose] public section

namespace PathLaws
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal


/-- The Vandermonde determinant is positive on the ascending chamber, by
`Matrix.det_vandermonde`, including in dimension zero. -/
theorem vandermonde_det_pos_of_strictMono {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) : 0 < (Matrix.vandermonde x).det := by
  -- Each factor in the Vandermonde product is a positive coordinate gap.
  rw [Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- The Vandermonde-normalized Gaussian determinant has chamber integral one,
by `PathLaws.gaussian_vandermonde_harmonic`. -/
theorem gaussian_vandermonde_normalized_integral {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun y : Fin n → ℝ =>
      ((Matrix.of fun i j => ProbabilityTheory.gaussianPDFReal (x i) t (y j)).det *
        (Matrix.vandermonde y).det) / (Matrix.vandermonde x).det) ∧
    (∫ y in {y : Fin n → ℝ | StrictMono y},
      ((Matrix.of fun i j => ProbabilityTheory.gaussianPDFReal (x i) t (y j)).det *
        (Matrix.vandermonde y).det) / (Matrix.vandermonde x).det) = 1 := by
  -- Integrability and harmonicity are inherited from the Gaussian chamber integral.
  have h := gaussian_vandermonde_harmonic x ht
  refine ⟨h.1.div_const _, ?_⟩
  rw [MeasureTheory.integral_div, h.2, div_self (ne_of_gt (vandermonde_det_pos_of_strictMono x hx))]

/-- The ascending chamber is measurable, using `measurableSet_lt`. -/
theorem measurableSet_brownian_chamber (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
  -- Strict ordering is a finite intersection of measurable inequalities.
  change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- The open ascending chamber. -/
abbrev BrownianChamber (n : ℕ) := {x : Fin n → ℝ // x ∈ {y | StrictMono y}}

/-- Joint measurability of the determinant and Vandermonde ratio used in
`PathLaws.gaussian_vandermonde_harmonic`. -/
theorem measurable_brownian_chamber_density {n : ℕ} (t : ℝ≥0) :
    Measurable (fun p : BrownianChamber n × (Fin n → ℝ) =>
      ENNReal.ofReal (((Matrix.of fun i j => gaussianPDFReal (p.1.val i) t (p.2 j)).det *
        (Matrix.vandermonde p.2).det) / (Matrix.vandermonde p.1.val).det)) := by
  -- The Gaussian and both determinants are continuous in their coordinates.
  have hx : Continuous (fun p : BrownianChamber n × (Fin n → ℝ) => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  apply Measurable.ennreal_ofReal
  apply Measurable.div
  · apply Continuous.measurable
    apply Continuous.mul
    · apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun p : BrownianChamber n × (Fin n → ℝ) => gaussianPDFReal (p.1.val i) t
          (p.2
        j))
      have hxi : Continuous (fun p : BrownianChamber n × (Fin n → ℝ) => p.1.val i) :=
        (continuous_apply i).comp hx
      unfold gaussianPDFReal
      fun_prop (disch := assumption)
    · apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun p : BrownianChamber n × (Fin n → ℝ) => p.2 i ^ (j : ℕ))
      fun_prop (disch := assumption)
  · apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun p : BrownianChamber n × (Fin n → ℝ) => p.1.val i ^ (j : ℕ))
    have hxi : Continuous (fun p : BrownianChamber n × (Fin n → ℝ) => p.1.val i) :=
      (continuous_apply i).comp hx
    fun_prop (disch := assumption)

/-- The ambient normalized determinant kernel, restricted to the chamber. -/
noncomputable def brownianChamberAmbientKernel {n : ℕ} (t : ℝ≥0) :
    Kernel (BrownianChamber n) (Fin n → ℝ) :=
  ((Kernel.const _ (volume : Measure (Fin n → ℝ))).withDensity
    (fun x y => ENNReal.ofReal (((Matrix.of fun i j => gaussianPDFReal (x.val i) t (y j)).det *
      (Matrix.vandermonde y).det) / (Matrix.vandermonde x.val).det))).restrict
        (measurableSet_brownian_chamber n)

/-- The positive-time normalized determinant kernel on the ascending chamber. -/
noncomputable def brownianChamberPositiveKernel {n : ℕ} (t : ℝ≥0) :
    Kernel (BrownianChamber n) (BrownianChamber n) :=
  (brownianChamberAmbientKernel t).comapRight
    (MeasurableEmbedding.subtypeVal (measurableSet_brownian_chamber n))

/-- The chamber transition uses the identity at zero. -/
noncomputable def brownianChamberDoobKernel {n : ℕ} (t : ℝ≥0) :
    Kernel (BrownianChamber n) (BrownianChamber n) :=
  if t = 0 then Kernel.id else brownianChamberPositiveKernel t

/-- The determinant in `PathLaws.brownian_chamber_killed_transition_density`
is nonnegative for two chamber points. -/
theorem brownian_chamber_det_nonneg_unconditional {n : ℕ} (t : ℝ≥0) (ht : 0 < t)
    (x y : BrownianChamber n) :
    0 ≤ (Matrix.of fun i j => gaussianPDFReal (x.val i) t (y.val j)).det := by
  -- Use the accepted continuous Brownian path law to instantiate the killed-law result.
  obtain ⟨W, hW, _⟩ := existsUnique_isBrownianReal_eval
  exact brownian_chamber_det_nonneg (fun _ => W) (fun _ => hW) t ht x.val x.property y.val
      y.property

/-- At positive time the ambient density kernel has unit mass on the chamber,
by `PathLaws.gaussian_vandermonde_harmonic`. -/
theorem brownianChamberAmbientKernel_mass {n : ℕ} (t : ℝ≥0) (ht : 0 < t)
    (x : BrownianChamber n) :
    brownianChamberAmbientKernel t x {y | StrictMono y} = 1 := by
  -- The restricted density integrates to the normalized real chamber integral.
  rw [brownianChamberAmbientKernel, Kernel.restrict_apply, Kernel.withDensity_apply _
    (measurable_brownian_chamber_density t), Kernel.const_apply,
    Measure.restrict_apply (measurableSet_brownian_chamber n), Set.inter_self,
    withDensity_apply _ (measurableSet_brownian_chamber n)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((gaussian_vandermonde_normalized_integral x.val x.property ht).1.integrableOn) ?_,
    (gaussian_vandermonde_normalized_integral x.val x.property ht).2, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem (measurableSet_brownian_chamber n)] with y hy
  exact div_nonneg (mul_nonneg (brownian_chamber_det_nonneg_unconditional t ht x ⟨y, hy⟩)
    (vandermonde_det_pos_of_strictMono y hy).le)
    (vandermonde_det_pos_of_strictMono x.val x.property).le

/-- The chamber transition is conservative, using `brownianChamberAmbientKernel_mass`. -/
theorem brownianChamberDoobKernel_isMarkov {n : ℕ} (t : ℝ≥0) :
    IsMarkovKernel (brownianChamberDoobKernel (n := n) t) := by
  -- At zero use the identity; otherwise the subtype comap preserves unit mass.
  by_cases ht : t = 0
  · subst t
    simpa [brownianChamberDoobKernel] using (inferInstance : IsMarkovKernel (Kernel.id : Kernel
      (BrownianChamber n) _))
  · rw [brownianChamberDoobKernel, ite_eq_right ht]
    apply Kernel.IsMarkovKernel.comapRight
    intro x
    have hr : Set.range (Subtype.val : BrownianChamber n → (Fin n → ℝ)) =
        {y | StrictMono y} := by
      ext y
      exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    change brownianChamberAmbientKernel t x (Set.range (Subtype.val : BrownianChamber n → (Fin n
      → ℝ))) = 1
    rw [hr]
    exact brownianChamberAmbientKernel_mass t (pos_iff_ne_zero.mpr ht) x

/-- At time zero `brownianChamberDoobKernel` is the identity kernel. -/
theorem brownianChamberDoobKernel_zero {n : ℕ} :
    brownianChamberDoobKernel (n := n) 0 = Kernel.id := by
  -- The zero-time branch is chosen before forming any density.
  simp only [brownianChamberDoobKernel, ite_true]

/-- At positive time the ambient pushforward is the restricted normalized
determinant density from `PathLaws.gaussian_vandermonde_harmonic`. -/
theorem brownianChamberDoobKernel_map {n : ℕ} (t : ℝ≥0) (ht : 0 < t)
    (x : BrownianChamber n) :
    (brownianChamberDoobKernel t x).map (Subtype.val : BrownianChamber n → (Fin n → ℝ)) =
      (volume.withDensity (fun y => ENNReal.ofReal
        (((Matrix.of fun i j => gaussianPDFReal (x.val i) t (y j)).det *
          (Matrix.vandermonde y).det) / (Matrix.vandermonde x.val).det))).restrict
            {y | StrictMono y} := by
  -- Map the subtype comap back to its measurable ambient support.
  rw [brownianChamberDoobKernel, ite_eq_right (ne_of_gt ht),
    brownianChamberPositiveKernel, Kernel.comapRight_apply,
    map_comap_subtypeVal (measurableSet_brownian_chamber n),
    brownianChamberAmbientKernel, Kernel.restrict_apply, Kernel.withDensity_apply _
      (measurable_brownian_chamber_density t), Kernel.const_apply, Measure.restrict_restrict,
    Set.inter_self]
  exact measurableSet_brownian_chamber n

/-- The ambient pushforward of the Doob transition is the killed endpoint law
tilted by the Vandermonde ratio, using
`PathLaws.brownian_chamber_killed_transition_density`. -/
theorem brownianChamberDoobKernel_map_eq_killed_tilt {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (t : ℝ≥0) (ht : 0 < t) (x : BrownianChamber n) :
    let Q := fun i => (W i).toMeasure.map (brownianChamberPath t (x.val i))
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) t, ℝ) |
      ∀ u : Set.Icc (0 : ℝ) t, StrictMono (fun i => X i u)}
    let N := ((Measure.pi Q).restrict A).map
      (fun X => fun i => X i ⟨t, t.val_nonneg, le_rfl⟩)
    (brownianChamberDoobKernel t x).map (Subtype.val : BrownianChamber n → (Fin n → ℝ)) =
      N.withDensity (fun y => ENNReal.ofReal ((Matrix.vandermonde y).det /
        (Matrix.vandermonde x.val).det)) := by
  intro Q A N
  -- Replace the killed endpoint law by its accepted chamber density.
  have hN : N = (volume.withDensity (fun y => ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x.val i) t (y j))))).restrict
        {y | StrictMono y} :=
    brownian_chamber_killed_transition_density W hW t ht x.val x.property
  rw [brownianChamberDoobKernel_map t ht x, hN]
  let C : Set (Fin n → ℝ) := {y | StrictMono y}
  let d : (Fin n → ℝ) → ℝ := fun y =>
    (Matrix.of fun i j => gaussianPDFReal (x.val i) t (y j)).det
  let v : (Fin n → ℝ) → ℝ := fun y =>
    (Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det
  change (volume.withDensity (fun y => ENNReal.ofReal (d y * (Matrix.vandermonde y).det /
    (Matrix.vandermonde x.val).det))).restrict C =
    ((volume.withDensity (fun y => ENNReal.ofReal (d y))).restrict C).withDensity
      (fun y => ENNReal.ofReal (v y))
  have hC : MeasurableSet C := measurableSet_brownian_chamber n
  have hd : Measurable (fun y => ENNReal.ofReal (d y)) :=
    (continuous_brownian_chamber_det t x.val).measurable.ennreal_ofReal
  have hv : Measurable (fun y => ENNReal.ofReal (v y)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  -- On the chamber the ratio is nonnegative, so the two densities multiply exactly.
  rw [restrict_withDensity hC, restrict_withDensity hC, ← withDensity_mul _ hd hv]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hC] with y hy
  change ENNReal.ofReal (d y * (Matrix.vandermonde y).det /
    (Matrix.vandermonde x.val).det) = ENNReal.ofReal (d y) * ENNReal.ofReal (v y)
  rw [mul_div_assoc, ENNReal.ofReal_mul']
  exact div_nonneg (vandermonde_det_pos_of_strictMono y hy).le
    (vandermonde_det_pos_of_strictMono x.val x.property).le

/-- The Doob transition is also the endpoint law of the killed compact path
measure tilted by the endpoint Vandermonde ratio, by
`brownianChamberDoobKernel_map_eq_killed_tilt`. -/
theorem brownianChamberDoobKernel_map_eq_path_tilt {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (t : ℝ≥0) (ht : 0 < t) (x : BrownianChamber n) :
    let Q := fun i => (W i).toMeasure.map (brownianChamberPath t (x.val i))
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) t, ℝ) |
      ∀ u : Set.Icc (0 : ℝ) t, StrictMono (fun i => X i u)}
    let e := fun X : Fin n → C(Set.Icc (0 : ℝ) t, ℝ) =>
      fun i => X i ⟨t, t.val_nonneg, le_rfl⟩
    (brownianChamberDoobKernel t x).map (Subtype.val : BrownianChamber n → (Fin n → ℝ)) =
      (((Measure.pi Q).restrict A).withDensity (fun X => ENNReal.ofReal
        ((Matrix.vandermonde (e X)).det / (Matrix.vandermonde x.val).det))).map e := by
  intro Q A e
  -- Transfer the terminal weight through the measurable endpoint map.
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  let v : (Fin n → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal
    ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)
  have hv : Measurable v := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  rw [brownianChamberDoobKernel_map_eq_killed_tilt W hW t ht x]
  change ((Measure.map e ((Measure.pi Q).restrict A)).withDensity v) =
    (((Measure.pi Q).restrict A).withDensity (fun X => v (e X))).map e
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply he hs,
    withDensity_apply _ (he hs), setLIntegral_map hs hv he]

end PathLaws
