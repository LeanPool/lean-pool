/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.ContinuousPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeSpatialScale

/-!
# Independence of Brownian cell increments

Dauvergne–Ortmann–Virág, Definition D:bridge-rep and Step 1 of the ensuing
passage proof, split the bridge paths using Brownian motions on the same rows.
The free, centered cell residual law below supplies the unconditioned part of
that construction. Finite-cell independence and the measurable chord-removal
map give the details implicit in the source's path splitting. The coupling to
the ordered, conditioned bridge cells is a separate step.
-/

@[expose] public section

namespace PathLaws.LastPassage.AiryMeshBridgeResidualIndependence

open MeasureTheory ProbabilityTheory Set PathLaws.FeynmanKacRegularityAux
open scoped NNReal

/-- A future vector increment path is independent of the joint history of any
family of earlier increment paths. This is the finite-cell induction step from
`vectorIncrementPathOn_law_indep` in [BI-4.5]. -/
theorem incrementPath_indep_earlier {ι J : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) P)
    (s q : ℝ≥0) (hsq : s + q ≤ T) (a d : J → ℝ≥0)
    (hprior : ∀ j, a j + d j ≤ s) :
    Indep (MeasurableSpace.comap (vectorIncrementPathOn (ι := ι) s q) inferInstance)
      (⨆ j, MeasurableSpace.comap (vectorIncrementPathOn (ι := ι) (a j) (d j))
        inferInstance) P := by
  -- Every evaluation of each earlier path is measurable in the past at s.
  have hpast (j : J) :
      Measurable[ℱ s] (vectorIncrementPathOn (ι := ι) (a j) (d j)) := by
    let : MeasurableSpace (ι → C(ℝ≥0, ℝ)) := ℱ s
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    have htime : a j + u.val ≤ s :=
      (add_le_add (le_refl (a j)) (show u.val ≤ d j from u.property)).trans (hprior j)
    have hstart : a j ≤ s := (le_self_add : a j ≤ a j + d j).trans (hprior j)
    have hT : s ≤ T := (le_self_add : s ≤ s + q).trans hsq
    have h₁ := (hB.adapted ⟨a j + u.val, htime.trans hT⟩).mono (ℱ.mono htime) le_rfl
    have h₂ := (hB.adapted ⟨a j, hstart.trans hT⟩).mono (ℱ.mono hstart) le_rfl
    exact h₁.sub h₂
  -- Restrict the provider's independent past to the joint earlier-cell history.
  exact indep_of_indep_of_le_right (vectorIncrementPathOn_law_indep hB s q hsq).2
    (iSup_le fun j => (hpast j).comap_le)

/-- Ordered disjoint vector increment paths have the product of their original
finite-horizon vector path laws. This is the finite-cell application of
`vectorIncrementPathOn_law_indep` and `incrementPath_indep_earlier` in [BI-4.5]. -/
theorem ordered_incrementPath_joint_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) P)
    {n : ℕ} (a d : Fin n → ℝ≥0)
    (hbound : ∀ i, a i + d i ≤ T)
    (horder : ∀ i j, i < j → a i + d i ≤ a j) :
    P.map (fun w i => vectorIncrementPathOn (a i) (d i) w) =
      Measure.pi (fun i => P.map (vectorPathOn (ι := ι) (d i))) := by
  classical
  let : IsProbabilityMeasure P := hB.probability
  have hind : iIndepFun (fun i => vectorIncrementPathOn (ι := ι) (a i) (d i)) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro I sets hsets
    induction I using Finset.induction_on_max with
    | empty => simp
    | insert j I hj ih =>
      have hnot : j ∉ I := fun h => lt_irrefl j (hj j h)
      have hmj : MeasurableSet[MeasurableSpace.comap
          (vectorIncrementPathOn (ι := ι) (a j) (d j)) inferInstance]
          (vectorIncrementPathOn (ι := ι) (a j) (d j) ⁻¹' sets j) :=
        (comap_measurable _) (hsets j (Finset.mem_insert_self _ _))
      have hmp : MeasurableSet[⨆ i : I, MeasurableSpace.comap
          (vectorIncrementPathOn (ι := ι) (a i) (d i)) inferInstance]
          (⋂ i ∈ I, vectorIncrementPathOn (ι := ι) (a i) (d i) ⁻¹' sets i) := by
        apply I.measurableSet_biInter
        intro i hi
        exact (le_iSup (fun k : I => MeasurableSpace.comap
          (vectorIncrementPathOn (ι := ι) (a k) (d k)) inferInstance) ⟨i, hi⟩)
          _ ((comap_measurable _) (hsets i (Finset.mem_insert_of_mem hi)))
      have hi := incrementPath_indep_earlier hB (a j) (d j) (hbound j)
        (fun i : I => a i) (fun i : I => d i)
        (fun i => horder i j (hj i i.property))
      rw [Indep_iff] at hi
      have he := hi _ _ hmj hmp
      rw [Finset.set_biInter_insert, he, Finset.prod_insert hnot,
        ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))]
  -- Replace each increment marginal by the corresponding zero-start path law.
  rw [hind.map_fun_eq_pi_map (fun i => (measurable_vectorIncrementPathOn (a i) (d i)).aemeasurable)]
  congr 1
  funext i
  exact (vectorIncrementPathOn_law_indep hB (a i) (d i) (hbound i)).1.map_eq

/-- The actual vector increment on every cell of a strictly ordered mesh has
joint product law, by `ordered_incrementPath_joint_law` and the marginal
law in `vectorIncrementPathOn_law_indep` [BI-4.5]. -/
theorem mesh_incrementPath_joint_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (hs : StrictMono s)
    (hB : IsBrownianVectorOn ℱ 1 (s (Fin.last n))
      (fun u w => brownianVectorEval u.val w) P) :
    P.map (fun w (i : Fin n) => vectorIncrementPathOn (s i.castSucc)
        (s i.succ - s i.castSucc) w) =
      Measure.pi (fun i : Fin n => P.map
        (vectorPathOn (ι := ι) (s i.succ - s i.castSucc))) := by
  apply ordered_incrementPath_joint_law hB
  · intro i
    rw [add_tsub_cancel_of_le (hs.monotone (Fin.castSucc_le_succ i))]
    exact hs.monotone (Fin.le_last _)
  · intro i j hij
    rw [add_tsub_cancel_of_le (hs.monotone (Fin.castSucc_le_succ i))]
    apply hs.monotone
    exact Fin.le_iff_val_le_val.mpr (by simpa using hij)


/-- The physical zero-endpoint residual of a vector path on a positive cell,
with variance multiplied by two, as in `brownianBridgePath`. -/
noncomputable def cellResidual {ι : Type*} (q : ℝ≥0)
    (u : C(Iic q, EuclideanSpace ℝ ι)) (j : ι) : C(Icc (0 : ℝ) (q : ℝ), ℝ) :=
  ⟨fun t => Real.sqrt 2 *
    (u ⟨⟨t.val, t.property.1⟩, by exact_mod_cast t.property.2⟩ j -
      t.val / (q : ℝ) * u ⟨q, le_rfl⟩ j), by fun_prop⟩

/-- Cell chord removal is measurable, using the evaluation maps of
`vectorPathOn` and the bridge formula `brownianBridgePath`. -/
theorem measurable_cellResidual {ι : Type*} [Finite ι] (q : ℝ≥0) :
    Measurable (cellResidual (ι := ι) q) := by
  let := Fintype.ofFinite ι
  apply Measurable.of_eval
  intro j
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact measurable_const.mul ((((PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).measurable.comp
    (ContinuousMap.measurable_eval _)).sub
    (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).measurable.comp
      (ContinuousMap.measurable_eval _)))))

/-- Chord removal commutes with the original coordinate paths, by the defining
formula of `brownianBridgePath`. -/
theorem cellResidual_vectorPathOn {ι : Type*} (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (w : ι → C(ℝ≥0, ℝ)) (j : ι) :
    cellResidual q (vectorPathOn q w) j =
      Real.sqrt 2 • brownianBridgePath hq 0 0 (w j) := by
  ext t
  simp [cellResidual, vectorPathOn, brownianVectorEval, brownianBridgePath, ContinuousMap.coe_mk]
  rfl


/-- Applying the physical chord map to each ordered cell transports the
independent increment paths to the corresponding product of transformed
free-path laws, by `mesh_incrementPath_joint_law` and `Measure.pi_map_pi`. -/
theorem mesh_cellResidual_joint_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (hs : StrictMono s)
    (hB : IsBrownianVectorOn ℱ 1 (s (Fin.last n))
      (fun u w => brownianVectorEval u.val w) P) :
    P.map (fun w (i : Fin n) => cellResidual (s i.succ - s i.castSucc)
      (vectorIncrementPathOn (s i.castSucc) (s i.succ - s i.castSucc) w)) =
      Measure.pi (fun i : Fin n =>
        (P.map (vectorPathOn (ι := ι) (s i.succ - s i.castSucc))).map
          (cellResidual (s i.succ - s i.castSucc))) := by
  let : IsProbabilityMeasure P := hB.probability
  -- Form the cellwise measurable map on the dependent path product.
  have hm : Measurable (fun w (i : Fin n) =>
      vectorIncrementPathOn (ι := ι) (s i.castSucc) (s i.succ - s i.castSucc) w) :=
    Measurable.of_eval fun i => measurable_vectorIncrementPathOn _ _
  have hf : Measurable (fun (x : (i : Fin n) → C(Iic (s i.succ - s i.castSucc), EuclideanSpace ℝ ι))
    (i : Fin n) =>
      cellResidual (s i.succ - s i.castSucc) (x i)) :=
    Measurable.of_eval fun i => (measurable_cellResidual _).comp (measurable_pi_apply i)
  change P.map ((fun x (i : Fin n) => cellResidual (s i.succ - s i.castSucc) (x i)) ∘
    (fun w (i : Fin n) => vectorIncrementPathOn (s i.castSucc) (s i.succ - s i.castSucc) w)) = _
  -- Push the joint increment law through that map, then distribute over cells.
  rw [← Measure.map_map hf hm, mesh_incrementPath_joint_law s hs hB]
  exact Measure.pi_map_pi (fun i => (measurable_cellResidual _).aemeasurable)


/-- The free vector path residual has independent variance-two bridge
coordinates, by `cellResidual_vectorPathOn`, `Measure.pi_map_pi`, and
`map_smul_brownianBridgeLaw_variance_two`. -/
theorem cellResidual_free_law {ι : Type*} [Fintype ι]
    (W : ι → ProbabilityMeasure C(ℝ≥0, ℝ)) (q : ℝ≥0) (hq : 0 < (q : ℝ)) :
    ((Measure.pi fun j => (W j : Measure C(ℝ≥0, ℝ))).map
      (vectorPathOn q)).map (cellResidual q) =
    Measure.pi (fun j => (brownianBridgeLaw hq 0 0 (scaledPathLaw 2 (W j)) :
      Measure C(Icc (0 : ℝ) (q : ℝ), ℝ))) := by
  -- Identify each coordinate with the scaled bridge made from the same row.
  have heq : (cellResidual q) ∘ (vectorPathOn (ι := ι) q) =
      (fun w j => Real.sqrt 2 • brownianBridgePath hq 0 0 (w j)) := by
    funext w j
    exact cellResidual_vectorPathOn q hq w j
  rw [Measure.map_map (measurable_cellResidual q) (measurable_vectorPathOn q), heq]
  change (Measure.pi (fun j => (W j : Measure C(ℝ≥0, ℝ)))).map
    (fun w j => ((fun p => Real.sqrt 2 • p) ∘ brownianBridgePath hq 0 0) (w j)) = _
  -- Distribute the map over row laws and apply the variance-two scaling law.
  rw [Measure.pi_map_pi (fun j => ((by fun_prop : Measurable (fun p :
      C(Icc (0 : ℝ) (q : ℝ), ℝ) => Real.sqrt 2 • p)).comp
      (measurable_brownianBridgePath hq 0 0)).aemeasurable)]
  congr 1
  funext j
  rw [← Measure.map_map (by fun_prop : Measurable (fun p :
      C(Icc (0 : ℝ) (q : ℝ), ℝ) => Real.sqrt 2 • p))
      (measurable_brownianBridgePath hq 0 0)]
  change (brownianBridgeLaw hq 0 0 (W j) : Measure C(Icc (0 : ℝ) (q : ℝ), ℝ)).map
    (fun p => Real.sqrt 2 • p) = _
  simpa only [zero_div] using
    (map_smul_brownianBridgeLaw_variance_two (x := 0) (y := 0) hq (W j))


/-- The residual read from the original increment path is the actual row
increment minus its endpoint chord, by `vectorIncrementPathOn`. -/
theorem cellResidual_increment_apply {ι : Type*} [Fintype ι]
    (a q : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) (j : ι)
    (t : Icc (0 : ℝ) (q : ℝ)) :
    cellResidual q (vectorIncrementPathOn a q w) j t =
      Real.sqrt 2 * ((w j (a + ⟨t.val, t.property.1⟩) - w j a) -
        t.val / (q : ℝ) * (w j (a + q) - w j a)) := by
  rfl

/-- On independent standard Brownian rows, all physical cell residuals have
the product of variance-two centered bridge laws. This combines
`mesh_cellResidual_joint_law`, `cellResidual_free_law`, and
`isBrownianVectorOn_pi_provider` [BI-4.5]. -/
theorem mesh_residual_product_law {ι : Type*} [Fintype ι]
    (W : ι → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ j, IsBrownianReal (fun t w => w t) (W j).toMeasure)
    {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (hs : StrictMono s) :
    let P := Measure.pi (fun j => (W j : Measure C(ℝ≥0, ℝ)))
    P.map (fun w (i : Fin n) => cellResidual (s i.succ - s i.castSucc)
      (vectorIncrementPathOn (s i.castSucc) (s i.succ - s i.castSucc) w)) =
    Measure.pi (fun i : Fin n => Measure.pi (fun j =>
      (brownianBridgeLaw (show (0 : ℝ) < (s i.succ - s i.castSucc : ℝ≥0) from
        NNReal.coe_pos.mpr (tsub_pos_of_lt (hs (show i.castSucc < i.succ from
          Fin.castSucc_lt_succ)))) 0 0
        (scaledPathLaw 2 (W j)) : Measure C(Icc (0 : ℝ)
          ((s i.succ - s i.castSucc : ℝ≥0) : ℝ), ℝ)))) := by
  classical
  dsimp only
  -- The product of Brownian row laws supplies the vector Brownian instance.
  have hB := isBrownianVectorOn_pi_provider W hW (s (Fin.last n))
  -- Replace the cell marginals by their independent scalar bridge products.
  rw [mesh_cellResidual_joint_law s hs hB]
  congr 1
  funext i
  exact cellResidual_free_law W _ _


end PathLaws.LastPassage.AiryMeshBridgeResidualIndependence
