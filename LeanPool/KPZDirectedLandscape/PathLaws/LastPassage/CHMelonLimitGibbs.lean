/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHPaddedTopBlockGibbsTests
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonTopBlockTestLimitAssembly
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonExteriorCylinderExtension

/-! Finite tests for the top-block limit in Corwin–Hammond Proposition 3.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction NNReal

namespace PathLaws.DL

open BrownianBridgeGibbs

/-- The finite exterior tests pass from the actual padded melon laws to their
strictly ordered weak limit. This combines `padded_top_block_gibbs_tests` with
`rescaledMelon_topBlock_test_limit`, following Corwin–Hammond Proposition 3.7. -/
theorem melon_limit_topBlock_finite_tests
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => L i t))
    (m : ℕ) {a b : ℝ} (hab : a < b)
    (F : Finset (ExteriorIndex 0 m a b))
    (φ : (F → ℝ) →ᵇ ℝ) (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    (∫ L, φ (finiteExteriorEvaluation 0 m a b F L) *
      f (interiorRestriction 0 m a b L) ∂(P : Measure LineEnsemble)) =
    ∫ L, φ (finiteExteriorEvaluation 0 m a b F L) *
      (∫ z, f z ∂physicalTopBlockBridgeLaw hab
        (fun i => L i.val a) (fun i => L i.val b)
        ((L (m + 1)).comp ⟨Subtype.val, continuous_subtype_val⟩))
      ∂(P : Measure LineEnsemble) := by
  -- The finite Gibbs identity holds eventually for each exterior cylinder.
  have hfinite := padded_top_block_gibbs_tests Q hpad m hab F φ f
  -- Weak convergence transfers both sides to the same ordered limit.
  have hlimit := rescaledMelon_topBlock_test_limit Q hpad P hQ hstrict m hab F φ f
  apply hlimit.2.2.2.2.2.2
  have hE (L : LineEnsemble) :
      {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
        (∀ i t, L (m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)} =
      {z | (∀ t, StrictAnti (fun i => z i t)) ∧ ∀ i t, L (m + 1) t.val < z i t} :=
    Set.ext fun _ => and_comm
  filter_upwards [hfinite] with n hn
  simpa only [physicalTopBlockBridgeLaw, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    hE] using hn.2.2.2


private abbrev Block (m : ℕ) (a b : ℝ) := Fin (m + 1) → C(Set.Icc a b, ℝ)
private abbrev Obs (m : ℕ) (a b : ℝ) := ExteriorPathSpace 0 m a b

private def rowIndex (m : ℕ) (i : Fin (m + 1)) : Set.Icc 0 (0 + m) :=
  ⟨i.val, by simp; omega⟩

private def wallIndex (m : ℕ) : {i : ℕ // i ∉ Set.Icc 0 (0 + m)} :=
  ⟨m + 1, by simp⟩

private def pinLeft {m : ℕ} {a b : ℝ} (o : Obs m a b) (i : Fin (m + 1)) : ℝ :=
  (o.1 (rowIndex m i)).1 ⟨a, le_rfl⟩

private def pinRight {m : ℕ} {a b : ℝ} (o : Obs m a b) (i : Fin (m + 1)) : ℝ :=
  (o.1 (rowIndex m i)).2 ⟨b, le_rfl⟩

private def wall {m : ℕ} {a b : ℝ} (o : Obs m a b) : C(Set.Icc a b, ℝ) :=
  (o.2 (wallIndex m)).comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem measurable_pins_wall {m : ℕ} {a b : ℝ} :
    Measurable (fun o : Obs m a b => ((pinLeft o, pinRight o), wall o)) := by
  have hl : Measurable (fun o : Obs m a b => pinLeft o) := by
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.measurable_eval _).comp
      (((measurable_pi_apply (rowIndex m i)).comp measurable_fst).fst)
  have hr : Measurable (fun o : Obs m a b => pinRight o) := by
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.measurable_eval _).comp
      (((measurable_pi_apply (rowIndex m i)).comp measurable_fst).snd)
  have hw : Measurable (fun o : Obs m a b => wall o) :=
    (ContinuousMap.continuous_precomp _).measurable.comp
      ((measurable_pi_apply (wallIndex m)).comp measurable_snd)
  exact (hl.prodMk hr).prodMk hw

private noncomputable def restore {m : ℕ} {a b : ℝ} (hab : a < b)
    (z : Block m 0 1) : Block m a b :=
  fun i => Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab)

private theorem continuous_restore {m : ℕ} {a b : ℝ} (hab : a < b) :
    Continuous (restore (m := m) hab) := by
  apply continuous_pi
  intro i
  exact ((ContinuousMap.continuous_precomp (topBlockInverseClock hab)).comp
    (continuous_apply i.rev)).const_smul (Real.sqrt 2)

private noncomputable def unitParams {m : ℕ} {a b : ℝ} (hab : a < b) (o : Obs m a b) :=
  ((⟨b - a, sub_pos.mpr hab⟩ : {l : ℝ // 0 < l}),
    (fun i : Fin (m + 1) => pinLeft o i.rev / Real.sqrt 2,
     fun i : Fin (m + 1) => pinRight o i.rev / Real.sqrt 2))

private theorem measurable_unitParams {m : ℕ} {a b : ℝ} (hab : a < b) :
    Measurable (unitParams (m := m) hab) := by
  have h := measurable_pins_wall (m := m) (a := a) (b := b)
  unfold unitParams
  apply Measurable.prodMk measurable_const
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i.rev).comp h.fst.fst).div_const _
  · apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i.rev).comp h.fst.snd).div_const _

private noncomputable def freeKernel {m : ℕ} {a b : ℝ} (hab : a < b) :
    Kernel (Obs m a b) (Block m a b) :=
  ((rescaledMelonFreeBridgeKernel (m + 1)).comap (unitParams hab)
    (measurable_unitParams hab)).map (restore hab)

private instance freeKernel_markov {m : ℕ} {a b : ℝ} (hab : a < b) :
    IsMarkovKernel (freeKernel (m := m) hab) :=
  Kernel.IsMarkovKernel.map _ (continuous_restore hab).measurable

private theorem freeKernel_apply {m : ℕ} {a b : ℝ} (hab : a < b) (o : Obs m a b) :
    freeKernel hab o = Measure.pi (fun i => (brownianBridgeLaw hab (pinLeft o i)
      (pinRight o i) (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))) := by
  let T : Block m a b → Block m 0 1 := fun z i =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  have hS := (continuous_restore (m := m) hab).measurable
  -- Transport the unit product back by the inverse clock, height scale, and row reversal.
  have hST : restore hab ∘ T = id := by
    funext z
    exact topBlock_restore_physical hab z
  rw [freeKernel, Kernel.map_apply _ hS, Kernel.comap_apply,
    rescaledMelonFreeBridgeKernel_apply]
  change (Measure.pi _).map (restore hab) = _
  simp only [unitParams]
  rw [← map_physical_topBlock_free_to_unit hab (pinLeft o) (pinRight o),
    Measure.map_map hS hT, hST, Measure.map_id]


private def acceptance {m : ℕ} {a b : ℝ} : Set (Obs m a b × Block m a b) :=
  {p | (∀ i t, wall p.1 t < p.2 i t) ∧ ∀ t, StrictAnti (fun i => p.2 i t)}

private theorem measurable_acceptance {m : ℕ} {a b : ℝ} (hab : a < b) :
    MeasurableSet (acceptance (m := m) (a := a) (b := b)) := by
  let W := fun p : Obs m a b × Block m a b =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (wall p.1)
  let T := fun p : Obs m a b × Block m a b => fun i : Fin (m + 1) =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (p.2 i.rev)
  have hW : Measurable W :=
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable.comp
      (measurable_pins_wall (m := m) (a := a) (b := b)).snd).comp measurable_fst
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable.comp
      ((measurable_pi_apply i.rev).comp measurable_snd))
  -- Pull the measurable unit-clock event back through the physical-to-unit map.
  have h := (measurableSet_joint_normalizedBridge_avoiding (m + 1)).preimage (hW.prodMk hT)
  convert h using 1
  ext p
  simpa only [acceptance, Set.mem_ofPred_eq, Set.mem_preimage, W, T,
    ContinuousMap.smul_apply, smul_eq_mul] using
    (topBlock_physical_event_iff_unit hab (wall p.1) p.2)

private noncomputable def literalKernel {m : ℕ} {a b : ℝ} (hab : a < b) :
    Kernel (Obs m a b) (Block m a b) :=
  normalizedSectionKernel (freeKernel hab) acceptance (measurable_acceptance hab)

private theorem literalKernel_apply {m : ℕ} {a b : ℝ} (hab : a < b) (o : Obs m a b) :
    literalKernel hab o = physicalTopBlockBridgeLaw hab (pinLeft o) (pinRight o) (wall o) := by
  simp only [literalKernel, normalizedSectionKernel, Kernel.coe_mk, freeKernel_apply,
    acceptance, Set.preimage_ofPred_eq, physicalTopBlockBridgeLaw]

private noncomputable def goodSet {m : ℕ} {a b : ℝ} (hab : a < b) : Set (Obs m a b) :=
  {o | 0 < freeKernel hab o (Prod.mk o ⁻¹' acceptance)}

private theorem measurable_goodSet {m : ℕ} {a b : ℝ} (hab : a < b) :
    MeasurableSet (goodSet (m := m) hab) :=
  measurableSet_lt measurable_const
    (Kernel.measurable_kernel_prodMk_left (κ := freeKernel hab) (measurable_acceptance hab))

/-- The exterior bridge kernel of Corwin–Hammond Definition 2.3 uses the
actual pins and lower path; at zero acceptance it uses a fixed point mass. -/
private noncomputable def melonTopBlockKernel {m : ℕ} {a b : ℝ} (hab : a < b) :
    Kernel (ExteriorPathSpace 0 m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)) := by
  classical
  exact Kernel.piecewise (measurable_goodSet hab) (literalKernel hab)
    (Kernel.deterministic (fun _ => 0) measurable_const)

private instance melonTopBlockKernel_markov {m : ℕ} {a b : ℝ} (hab : a < b) :
    IsMarkovKernel (melonTopBlockKernel (m := m) hab) := by
  classical
  refine ⟨fun o => ⟨?_⟩⟩
  -- A positive section normalizes to a probability; the other branch is a point mass.
  rw [melonTopBlockKernel, Kernel.piecewise_apply]
  split_ifs with h
  · have hp : IsProbabilityMeasure (literalKernel hab o) := by
      change IsProbabilityMeasure (ProbabilityTheory.cond (freeKernel hab o)
        (Prod.mk o ⁻¹' acceptance))
      exact ProbabilityTheory.cond_isProbabilityMeasure (ne_of_gt h)
    exact measure_univ
  · exact measure_univ


private theorem observation_values {m : ℕ} {a b : ℝ} (L : LineEnsemble) :
    pinLeft (exteriorPathObservation 0 m a b L) = (fun i => L i.val a) ∧
    pinRight (exteriorPathObservation 0 m a b L) = (fun i => L i.val b) ∧
    wall (exteriorPathObservation 0 m a b L) =
      (L (m + 1)).comp ⟨Subtype.val, continuous_subtype_val⟩ := by
  exact ⟨rfl, rfl, rfl⟩

private theorem physical_acceptance_pos {m : ℕ} {a b : ℝ} (hab : a < b)
    (L : LineEnsemble) (hL : ∀ t, StrictAnti (fun i : ℕ => L i t)) :
    exteriorPathObservation 0 m a b L ∈ goodSet hab := by
  let o := exteriorPathObservation 0 m a b L
  let x := pinLeft o
  let y := pinRight o
  let w := wall o
  let r := Real.sqrt 2
  let X := fun v : Fin (m + 1) → ℝ => fun i : Fin (m + 1) => v i.rev / r
  let W := r⁻¹ • bridgeTimeChange hab w
  let T : Block m a b → Block m 0 1 := fun z i => r⁻¹ • bridgeTimeChange hab (z i.rev)
  let B : Set (Block m 0 1) := {z | (∀ i u, W u < z i u) ∧
    ∀ u, StrictMono (fun i => z i u)}
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hx : StrictMono (X x) := by
    intro i j hij
    apply div_lt_div_of_pos_right _ hr
    exact hL a (Fin.rev_lt_rev.mpr hij)
  have hy : StrictMono (X y) := by
    intro i j hij
    apply div_lt_div_of_pos_right _ hr
    exact hL b (Fin.rev_lt_rev.mpr hij)
  have hwx (i : Fin (m + 1)) : W ⟨0, by norm_num⟩ < X x i := by
    have h := hL a (show i.rev.val < m + 1 from i.rev.isLt)
    simpa [W, X, w, x, o, wall, pinLeft, exteriorPathObservation, rowIndex,
      wallIndex, bridgeTimeChange, bridgeUnitTime, div_eq_mul_inv, mul_comm] using
      div_lt_div_of_pos_right h hr
  have hwy (i : Fin (m + 1)) : W ⟨1, by norm_num⟩ < X y i := by
    have h := hL b (show i.rev.val < m + 1 from i.rev.isLt)
    simpa [W, X, w, y, o, wall, pinRight, exteriorPathObservation, rowIndex,
      wallIndex, bridgeTimeChange, bridgeUnitTime, div_eq_mul_inv, mul_comm] using
      div_lt_div_of_pos_right h hr
  let d : ℝ≥0 := ⟨b - a, (sub_pos.mpr hab).le⟩
  have hd : (0 : ℝ) < d := sub_pos.mpr hab
  -- Strictly ordered endpoints and the lower row give a positive unit bridge tube.
  have hp := normalized_ordered_bridge_above_wall_pos (Nat.succ_pos m) d hd
    (X x) (X y) hx hy W (hwx ⟨0, Nat.succ_pos m⟩) (hwy ⟨0, Nat.succ_pos m⟩)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul r⁻¹).measurable).comp (measurable_pi_apply i.rev)
  have hB : MeasurableSet B := measurableSet_normalizedBridge_avoiding W
  have hpre : (Prod.mk o ⁻¹' acceptance) = T ⁻¹' B := by
    ext z
    simpa only [acceptance, Set.mem_preimage, Set.mem_ofPred_eq, T, B, W, r,
      ContinuousMap.smul_apply, smul_eq_mul] using topBlock_physical_event_iff_unit hab w z
  change 0 < freeKernel hab o (Prod.mk o ⁻¹' acceptance)
  -- The free-product transport identifies the physical and unit acceptance masses.
  rw [hpre, ← Measure.map_apply hT hB, freeKernel_apply,
    map_physical_topBlock_free_to_unit]
  exact hp


/-- For the actual padded melon laws and their strictly ordered weak limit,
Corwin–Hammond Proposition 3.7 gives the top-block joint and conditional laws.
The bridge product uses variance two and the actual two pins and lower row;
the exceptional zero-acceptance observations receive a fixed point mass. -/
theorem melon_limit_topBlock_gibbs
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => L i t))
    (m : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ K : Kernel (ExteriorPathSpace 0 m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)),
      IsMarkovKernel K ∧
      (∀ᵐ L ∂(P : Measure LineEnsemble),
        let G := Measure.pi fun i : Fin (m + 1) =>
          (brownianBridgeLaw hab (L i.val a) (L i.val b)
            (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
        let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
          (∀ i t, L (m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
        0 < G A ∧ K (exteriorPathObservation 0 m a b L) = (G A)⁻¹ • G.restrict A) ∧
      (P : Measure LineEnsemble).map (fun L =>
        (exteriorPathObservation 0 m a b L, interiorRestriction 0 m a b L)) =
        ((P : Measure LineEnsemble).map (exteriorPathObservation 0 m a b)) ⊗ₘ K ∧
      condDistrib (interiorRestriction 0 m a b) (exteriorPathObservation 0 m a b)
        (P : Measure LineEnsemble) =ᵐ[(P : Measure LineEnsemble).map
          (exteriorPathObservation 0 m a b)] K := by
  classical
  let K := melonTopBlockKernel (m := m) hab
  have hK : IsMarkovKernel K := inferInstance
  have hae : ∀ᵐ L ∂(P : Measure LineEnsemble),
      0 < freeKernel hab (exteriorPathObservation 0 m a b L)
        (Prod.mk (exteriorPathObservation 0 m a b L) ⁻¹' acceptance) ∧
      K (exteriorPathObservation 0 m a b L) =
        physicalTopBlockBridgeLaw hab (fun i => L i.val a) (fun i => L i.val b)
          ((L (m + 1)).comp ⟨Subtype.val, continuous_subtype_val⟩) := by
    filter_upwards [hstrict] with L hL
    have hp := physical_acceptance_pos (m := m) hab L hL
    refine ⟨hp, ?_⟩
    change melonTopBlockKernel hab (exteriorPathObservation 0 m a b L) = _
    rw [melonTopBlockKernel, Kernel.piecewise_apply, ite_eq_left hp, literalKernel_apply]
    rw [(observation_values L).1, (observation_values L).2.1, (observation_values L).2.2]
  -- Replace the literal law in each checked finite test by the a.e. equal kernel.
  have htests (F : Finset (ExteriorIndex 0 m a b)) (φ : (F → ℝ) →ᵇ ℝ)
      (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
      (∫ L, φ (finiteExteriorEvaluation 0 m a b F L) *
        f (interiorRestriction 0 m a b L) ∂(P : Measure LineEnsemble)) =
      ∫ L, φ (finiteExteriorEvaluation 0 m a b F L) *
        (∫ z, f z ∂K (exteriorPathObservation 0 m a b L)) ∂(P : Measure LineEnsemble) := by
    rw [melon_limit_topBlock_finite_tests Q hpad P hQ hstrict m hab F φ f]
    apply integral_congr_ae
    filter_upwards [hae] with L hL
    rw [hL.2]
  -- Extend the finite tests to the full path exterior and the conditional law.
  have hjoint := exteriorPath_joint_and_condDistrib 0 m a b (P : Measure LineEnsemble) K htests
  refine ⟨K, hK, ?_, hjoint⟩
  filter_upwards [hae] with L hL
  have hp := hL.1
  rw [freeKernel_apply, (observation_values L).1, (observation_values L).2.1] at hp
  change 0 < (Measure.pi fun i : Fin (m + 1) => (brownianBridgeLaw hab (L i.val a) (L i.val b)
    (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ)))
    {z | (∀ i t, L (m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)} at hp
  exact ⟨hp, hL.2⟩

end PathLaws.DL
