/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSurvivalLongTime
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathConsistency
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ScheffeTV

/-! Compact-prefix limits under long survival of the standard Brownian chamber process. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace PathLaws

/-- The actual killed standard Wiener law has positive mass eventually, by
`brownian_chamber_killed_total_mass_long_time_explicit` (DOV `SS:brownian`). -/
theorem brownianChamberKernel_mass_eventually_pos {n : ℕ} (x : BrownianChamber n) :
    ∀ᶠ T : ℝ≥0 in atTop, 0 < (brownianChamberKernel n T x.val Set.univ).toReal := by
  -- The normalized mass tends to the strictly positive rank constant.
  have h := brownian_chamber_killed_total_mass_long_time_explicit
    (fun _ : Fin n => DL.standardWienerPathLaw)
    (fun _ => DL.standardWienerPathLaw_isBrownian) x.val x.property
  have ht := h.2.2.eventually (eventually_gt_nhds h.2.1)
  filter_upwards [ht, eventually_gt_atTop (0 : ℝ≥0)] with T hT hpos
  -- At positive time the Vandermonde normalization is strictly positive.
  have hd : 0 < ((Real.sqrt T)⁻¹) ^ (∑ k : Fin n, k.val) *
      (Matrix.vandermonde x.val).det :=
    mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (show (0 : ℝ) < T from hpos))) _)
      (vandermonde_det_pos_of_strictMono x.val x.property)
  have hk : 0 < (brownianChamberKernel n T x.val Set.univ).toReal /
      (((Real.sqrt T)⁻¹) ^ (∑ k : Fin n, k.val) * (Matrix.vandermonde x.val).det) := by
    rw [brownianChamberKernel_apply]
    change 0 < ((Measure.map (fun X i => X i ⟨T, T.val_nonneg, le_rfl⟩)
      ((Measure.pi (fun i : Fin n => (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
        (brownianChamberPath T (x.val i)))).restrict (brownianChamberSurvival T))) Set.univ).toReal
            /
          _
    exact hT
  exact (div_pos_iff_of_pos_right hd).mp hk

/-- The survival probability of a fresh compact Wiener suffix is the mass of
`brownianChamberKernel_eq_wiener_restrict_map`, including at zero time. -/
theorem brownianChamber_compact_suffix_survival {n : ℕ} (q : ℝ≥0)
    (y : Fin n → ℝ) :
    ((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianVectorPathOn q))
      {z | ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => y i + z i ⟨t, ht⟩)} =
      brownianChamberKernel n q y Set.univ := by
  let S : Set (Fin n → C(Set.Iic q, ℝ)) := {z |
    ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => y i + z i ⟨t, ht⟩)}
  let F := brownianVectorPathOn (ι := Fin n) q
  -- Reparameterize the compact nonnegative-time suffix as a real interval path.
  let g : (Fin n → C(Set.Iic q, ℝ)) → Fin n → C(Set.Icc (0 : ℝ) q, ℝ) :=
    fun z i => ⟨fun t => y i + z i ⟨⟨t.val, t.property.1⟩, t.property.2⟩, by fun_prop⟩
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).const_add (y i)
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
  have he : Measurable (fun w : Fin n → C(ℝ≥0, ℝ) => fun i => y i + w i q) :=
    Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval q).comp (measurable_pi_apply i)).const_add (y i)
  -- Pull the suffix event back to Wiener rows and erase the endpoint map on univ.
  change (Measure.map F (DL.brownianRowLaw n : Measure _)) S = _
  rw [Measure.map_apply hF hS, brownianChamberKernel_eq_wiener_restrict_map,
    Measure.map_apply he MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rfl

/-- A surviving prefix event followed by survival through the suffix has the
restart integral given by `brownianChamber_position_increment_restrict` and
`brownianChamber_compact_suffix_survival` (DOV `SS:brownian`). -/
theorem brownianChamber_restart_survival {n : ℕ} (s q : ℝ≥0)
    (x : Fin n → ℝ) (A : Set (Fin n → C(ℝ≥0, ℝ)))
    (hA : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] A)
    (hAs : ∀ w ∈ A, ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s
    P (A ∩ {w | ∀ t : ℝ≥0, t ≤ s + q → StrictMono (fun i => x i + w i t)}) =
      ∫⁻ y, brownianChamberKernel n q y Set.univ ∂((P.restrict A).map U) := by
  intro P U
  let J := fun w => (U w, brownianVectorIncrementPathOn q s w)
  let S : Set ((Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) := {p |
    ∀ t : ℝ≥0, ∀ ht : t ≤ q, StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩)}
  -- Compact suffix survival is a Borel event in position and increment.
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
  have hS : MeasurableSet S := by
    convert measurableSet_ordered_paths.preimage hf using 1
    ext p
    constructor
    · intro h t
      exact h ⟨t.val, t.property.1⟩ t.property.2
    · intro h t ht
      exact h ⟨t, t.val_nonneg, ht⟩
  have hU : Measurable U := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x i)
  have hinc : Measurable (brownianVectorIncrementPathOn (ι := Fin n) q s) := by
    let : LocallyCompactSpace (Set.Iic q) := isClosed_Iic.locallyCompactSpace
    exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
      ((ContinuousMap.measurable_eval (s + u.val)).comp (measurable_pi_apply i)).sub
        ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i))
  have hJ : Measurable J := hU.prodMk hinc
  have hwhole : P (A ∩ {w | ∀ t : ℝ≥0, t ≤ s + q →
      StrictMono (fun i => x i + w i t)}) = ((P.restrict A).map J) S := by
    -- Split survival at the cut; on A the prefix part already holds.
    rw [Measure.map_apply hJ hS, Measure.restrict_apply (hJ hS)]
    congr 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [brownianChamber_survival_split]
    constructor
    · rintro ⟨ha, _, hs⟩
      exact ⟨hs, ha⟩
    · rintro ⟨hs, ha⟩
      exact ⟨ha, hAs w ha, hs⟩
  -- The restart product law and Tonelli identify each section with survival.
  rw [hwhole, brownianChamber_position_increment_restrict s q x A hA,
    Measure.prod_apply hS]
  exact lintegral_congr fun y => brownianChamber_compact_suffix_survival q y

/-- On a compact prefix event, survival through the whole interval is the
restart integral over the killed prefix endpoint, by
`brownianChamber_restart_survival` (DOV `SS:brownian`). -/
theorem brownianChamber_prefix_survival_restart {n : ℕ} (s q : ℝ≥0)
    (x : Fin n → ℝ) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (hE : MeasurableSet E) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let A := {w : Fin n → C(ℝ≥0, ℝ) |
      (fun i => brownianChamberPath s (x i) (w i)) ∈ E ∧
      ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)}
    let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s
    P {w | (fun i => brownianChamberPath s (x i) (w i)) ∈ E ∧
      ∀ t : ℝ≥0, t ≤ s + q → StrictMono (fun i => x i + w i t)} =
      ∫⁻ y, brownianChamberKernel n q y Set.univ ∂((P.restrict A).map U) := by
  intro P A U
  -- The compact prefix event and prefix survival are measurable at the cut.
  have hA : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s] A := by
    have h := brownianChamber_prefix_event_measurable s x E hE Set.univ MeasurableSet.univ
    simpa only [Set.mem_univ, and_true] using h
  have h := brownianChamber_restart_survival s q x A hA (fun _ hw => hw.2)
  -- Whole-interval survival implies the prefix part of A.
  convert h using 1
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨he, hs⟩
    exact ⟨⟨he, fun t ht => hs t (ht.trans le_self_add)⟩, hs⟩
  · rintro ⟨⟨he, _⟩, hs⟩
    exact ⟨he, hs⟩

/-- The denominator of the conditional law at a fixed prefix and a diverging
suffix is eventually positive, by `brownianChamberKernel_mass_eventually_pos`. -/
theorem brownianChamberKernel_suffix_mass_eventually_pos {n : ℕ}
    (s : ℝ≥0) (x : BrownianChamber n) :
    ∀ᶠ q : ℝ≥0 in atTop,
      0 < (brownianChamberKernel n (s + q) x.val Set.univ).toReal := by
  -- Adding a fixed nonnegative prefix preserves divergence to infinity.
  have ht : Tendsto (fun q : ℝ≥0 => s + q) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_self) tendsto_id
  exact ht.eventually (brownianChamberKernel_mass_eventually_pos x)

/-- Restricting the killed long compact Wiener law to a prefix has suffix
survival as its density against the killed compact prefix law, by
`brownianChamber_prefix_survival_restart` (DOV `SS:brownian`). -/
theorem brownianChamber_killed_path_restrict_density {n : ℕ}
    (s q : ℝ≥0) (x : Fin n → ℝ) :
    (((brownianChamberPathsKernel n (s + q) x).restrict
      (brownianChamberSurvival (s + q))).map (brownianChamberPathRestrict s q)) =
    ((brownianChamberPathsKernel n s x).restrict (brownianChamberSurvival s)).withDensity
      (fun X => brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ) := by
  let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  let F := fun (T : ℝ≥0) (w : Fin n → C(ℝ≥0, ℝ)) i =>
    brownianChamberPath T (x i) (w i)
  let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s
  let D := fun y : Fin n → ℝ => brownianChamberKernel n q y Set.univ
  have hF (T : ℝ≥0) : Measurable (F T) :=
    (continuous_brownianChamberPaths_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hcoord (T : ℝ≥0) (i : Fin n) : Measurable (brownianChamberPath T (x i)) :=
    (continuous_brownianChamberPath_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hU : Measurable U := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x i)
  have hD : Measurable D := Kernel.measurable_coe _ MeasurableSet.univ
  have he : Measurable (brownianChamberEndpoint (n := n) s) := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Test both compact laws on a measurable prefix event.
  apply Measure.ext
  intro E hE
  let A : Set (Fin n → C(ℝ≥0, ℝ)) := {w | F s w ∈ E ∧
    ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t)}
  have h := brownianChamber_prefix_survival_restart s q x E hE
  change P {w | F s w ∈ E ∧
    ∀ t : ℝ≥0, t ≤ s + q → StrictMono (fun i => x i + w i t)} =
      ∫⁻ y, D y ∂((P.restrict A).map U) at h
  rw [lintegral_map hD hU] at h
  -- Pull the killed long path law to the underlying Wiener rows.
  rw [Measure.map_apply (measurable_brownianChamberPathRestrict s q) hE,
    brownianChamberPathsKernel_apply, ← Measure.pi_map_pi (fun i => (hcoord (s + q)
      i).aemeasurable),
    Measure.restrict_map (hF (s + q)) (show MeasurableSet (brownianChamberSurvival (n := n) (s + q))
      from measurableSet_ordered_paths),
    Measure.map_apply (hF (s + q)) ((measurable_brownianChamberPathRestrict s q) hE),
    Measure.restrict_apply ((hF (s + q)) ((measurable_brownianChamberPathRestrict s q) hE))]
  -- Pull the density and the killed prefix event back to the same rows.
  rw [withDensity_apply _ hE, brownianChamberPathsKernel_apply,
    ← Measure.pi_map_pi (fun i => (hcoord s i).aemeasurable),
    Measure.restrict_restrict hE,
    Measure.restrict_map (hF s) (hE.inter (show MeasurableSet (brownianChamberSurvival (n := n) s)
      from measurableSet_ordered_paths)),
    ]
  change P (F (s + q) ⁻¹' (brownianChamberPathRestrict s q ⁻¹' E) ∩
    F (s + q) ⁻¹' brownianChamberSurvival (s + q)) =
    ∫⁻ X, D (brownianChamberEndpoint s X) ∂((P.restrict
      (F s ⁻¹' (E ∩ brownianChamberSurvival s))).map (F s))
  rw [lintegral_map (show Measurable (fun X => D (brownianChamberEndpoint s X)) from hD.comp he) (hF
    s)]
  convert h using 1
  · congr 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    change (F s w ∈ E ∧ _) ↔ (F s w ∈ E ∧ _)
    exact and_congr_right fun _ => brownianChamber_survival_iff (s + q) x w
  · have hset : F s ⁻¹' (E ∩ brownianChamberSurvival s) = A := by
      ext w
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      exact and_congr_right fun _ => brownianChamber_survival_iff s x w
    rw [hset]
    rfl

/-- If long survival has positive mass, its normalized compact prefix law is a
probability measure with the survival-ratio density from
`brownianChamber_killed_path_restrict_density` (DOV `SS:brownian`). -/
theorem brownianChamber_conditioned_prefix_density {n : ℕ}
    (s q : ℝ≥0) (x : Fin n → ℝ)
    (hp : 0 < brownianChamberKernel n (s + q) x Set.univ) :
    let r := brownianChamberKernel n (s + q) x Set.univ
    let L := ((brownianChamberPathsKernel n (s + q) x).restrict
      (brownianChamberSurvival (s + q))).map (brownianChamberPathRestrict s q)
    (r⁻¹ • L) Set.univ = 1 ∧
    r⁻¹ • L = ((brownianChamberPathsKernel n s x).restrict
      (brownianChamberSurvival s)).withDensity
        (fun X => brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ / r) := by
  intro r L
  have he : Measurable (brownianChamberEndpoint (n := n) (s + q)) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hmass : L Set.univ = r := by
    -- Restriction and endpoint evaluation preserve the killed law's total mass.
    dsimp only [L, r]
    rw [brownianChamberKernel, Kernel.map_apply _ he,
      Measure.map_apply he MeasurableSet.univ,
      Measure.map_apply (measurable_brownianChamberPathRestrict s q) MeasurableSet.univ]
    rfl
  have htop : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (brownianChamberKernel_subprobability n (s + q) x)
  constructor
  · -- Divide by the strictly positive finite survival probability.
    rw [smul_apply, smul_eq_mul, hmass, ENNReal.inv_mul_cancel hp.ne' htop]
  · -- Scale the restart density by the same normalizing constant.
    dsimp only [L]
    rw [brownianChamber_killed_path_restrict_density]
    have hd : Measurable (fun X =>
        brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ) :=
      (Kernel.measurable_coe _ MeasurableSet.univ).comp
        (Measurable.of_eval fun i =>
          (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))
    rw [← withDensity_smul r⁻¹ hd]
    congr 1
    funext X
    exact mul_comm _ _

/-- A fixed prefix does not change the square-root time scale at infinity,
the elementary time comparison used with
`brownian_chamber_killed_total_mass_long_time_explicit`. -/
theorem brownianChamber_sqrt_time_ratio_tendsto (s : ℝ≥0) (k : ℕ) :
    Tendsto (fun q : ℝ≥0 => (Real.sqrt ((s + q : ℝ≥0) : ℝ) /
      Real.sqrt (q : ℝ)) ^ k) atTop (𝓝 1) := by
  -- The ratio of the times is one plus a vanishing fixed-prefix term.
  have hcoe : Tendsto (fun q : ℝ≥0 => (q : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hdiv : Tendsto (fun q : ℝ≥0 => (s : ℝ) / (q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcoe
  have htime : Tendsto (fun q : ℝ≥0 => (((s + q : ℝ≥0) : ℝ) / (q : ℝ)))
      atTop (𝓝 1) := by
    have h : Tendsto (fun q : ℝ≥0 => (s : ℝ) / (q : ℝ) + 1) atTop (𝓝 (1 : ℝ)) := by
      simpa only [zero_add] using hdiv.add_const 1
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with q hq
    have hq' : (q : ℝ) ≠ 0 := ne_of_gt (show (0 : ℝ) < q from hq)
    simp only [NNReal.coe_add]
    field_simp
  -- Continuity of the square root and a fixed power give the desired ratio.
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp htime
  have hp := hsqrt.pow k
  simp only [Real.sqrt_one, one_pow] at hp
  apply hp.congr'
  filter_upwards with q
  change (Real.sqrt (((s + q : ℝ≥0) : ℝ) / (q : ℝ))) ^ k = _
  rw [Real.sqrt_div (NNReal.coe_nonneg (s + q)) (q : ℝ)]

/-- The actual killed kernel mass has the normalized long-time limit of
`brownian_chamber_killed_total_mass_long_time_explicit` (DOV `SS:brownian`). -/
theorem brownianChamberKernel_normalized_mass_tendsto {n : ℕ} (x : BrownianChamber n) :
    IntegrableOn (fun y : Fin n → ℝ =>
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ))) {y | StrictMono y} ∧
    Tendsto (fun T : ℝ≥0 => (brownianChamberKernel n T x.val Set.univ).toReal /
      (((Real.sqrt T)⁻¹) ^ (∑ k : Fin n, k.val) * (Matrix.vandermonde x.val).det))
      atTop (𝓝 (∫ y in {y : Fin n → ℝ | StrictMono y},
        ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
          (∏ k : Fin n, (k.val.factorial : ℝ)))) := by
  -- Identify the theorem's endpoint pushforward with the literal killed kernel.
  have h := (brownian_chamber_killed_total_mass_long_time_explicit
    (fun _ : Fin n => DL.standardWienerPathLaw)
    (fun _ => DL.standardWienerPathLaw_isBrownian) x.val x.property)
  refine ⟨h.1, ?_⟩
  apply h.2.2.congr'
  filter_upwards with T
  rw [brownianChamberKernel_apply]
  rfl

/-- For two fixed ordered starts, the survival ratio tends to their
Vandermonde ratio, by `brownianChamberKernel_normalized_mass_tendsto` and
`brownianChamber_sqrt_time_ratio_tendsto` (DOV `SS:brownian`). -/
theorem brownianChamber_survival_ratio_tendsto {n : ℕ} (s : ℝ≥0)
    (x y : BrownianChamber n) :
    Tendsto (fun q : ℝ≥0 => (brownianChamberKernel n q y.val Set.univ).toReal /
      (brownianChamberKernel n (s + q) x.val Set.univ).toReal) atTop
      (𝓝 ((Matrix.vandermonde y.val).det / (Matrix.vandermonde x.val).det)) := by
  let C := ∫ z in {z : Fin n → ℝ | StrictMono z},
    ((∏ j : Fin n, gaussianPDFReal 0 1 (z j)) * (Matrix.vandermonde z).det) /
      (∏ k : Fin n, (k.val.factorial : ℝ))
  let d := ∑ k : Fin n, k.val
  let a := fun (z : BrownianChamber n) (T : ℝ≥0) =>
    (brownianChamberKernel n T z.val Set.univ).toReal /
      (((Real.sqrt T)⁻¹) ^ d * (Matrix.vandermonde z.val).det)
  -- Both normalized masses approach the same positive rank constant.
  have hC : 0 < C := (integral_arbitrary_ray_gaussian_pos n).2
  have hy : Tendsto (a y) atTop (𝓝 C) := (brownianChamberKernel_normalized_mass_tendsto y).2
  have hshift : Tendsto (fun q : ℝ≥0 => s + q) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_self) tendsto_id
  have hx : Tendsto (fun q => a x (s + q)) atTop (𝓝 C) :=
    (brownianChamberKernel_normalized_mass_tendsto x).2.comp hshift
  -- Cancel the common constant and compare suffix time q with full time s + q.
  have hr := (hy.div hx (ne_of_gt hC)).mul (brownianChamber_sqrt_time_ratio_tendsto s d)
  have hvx : (Matrix.vandermonde x.val).det ≠ 0 :=
    ne_of_gt (vandermonde_det_pos_of_strictMono x.val x.property)
  have hvy : (Matrix.vandermonde y.val).det ≠ 0 :=
    ne_of_gt (vandermonde_det_pos_of_strictMono y.val y.property)
  have hlim := hr.mul_const ((Matrix.vandermonde y.val).det / (Matrix.vandermonde x.val).det)
  have hlim' : Tendsto (fun q : ℝ≥0 =>
      (a y q / a x (s + q)) *
      (Real.sqrt ((s + q : ℝ≥0) : ℝ) / Real.sqrt (q : ℝ)) ^ d *
      ((Matrix.vandermonde y.val).det / (Matrix.vandermonde x.val).det)) atTop
      (𝓝 ((Matrix.vandermonde y.val).det / (Matrix.vandermonde x.val).det)) := by
    simpa only [Pi.div_apply, div_self (ne_of_gt hC), one_mul] using hlim
  -- The normalizations cancel pointwise once the time and survival are positive.
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0),
    brownianChamberKernel_suffix_mass_eventually_pos s x] with q hq hm
  have hq0 : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < q from hq))
  have hsq0 : Real.sqrt ((s + q : ℝ≥0) : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < ((s + q : ℝ≥0) : ℝ) from (show (0 : ℝ≥0) < s + q
      from lt_of_lt_of_le hq le_add_self)))
  dsimp only [a]
  simp only [div_pow, inv_pow]
  field_simp

/-- The terminal vector of the killed compact prefix is strictly ordered, by
`measurableSet_ordered_paths` (DOV `SS:brownian`). -/
theorem brownianChamber_killed_prefix_endpoint_ae {n : ℕ} (s : ℝ≥0)
    (x : Fin n → ℝ) :
    ∀ᵐ X ∂((brownianChamberPathsKernel n s x).restrict (brownianChamberSurvival s)),
      StrictMono (brownianChamberEndpoint s X) := by
  -- Prefix survival includes its terminal time, including at zero.
  filter_upwards [ae_restrict_mem (show MeasurableSet (brownianChamberSurvival (n := n) s)
    from measurableSet_ordered_paths)] with X hX
  exact hX ⟨s, s.val_nonneg, le_rfl⟩

/-- On the killed compact prefix law, the survival-ratio density converges
pointwise almost everywhere to the Doob density, by
`brownianChamber_survival_ratio_tendsto` and
`brownianChamber_killed_prefix_endpoint_ae` (DOV `SS:brownian`). -/
theorem brownianChamber_prefix_density_ae_tendsto {n : ℕ} (s : ℝ≥0)
    (x : BrownianChamber n) :
    ∀ᵐ X ∂((brownianChamberPathsKernel n s x.val).restrict (brownianChamberSurvival s)),
      Tendsto (fun q : ℝ≥0 =>
        (brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ).toReal /
          (brownianChamberKernel n (s + q) x.val Set.univ).toReal) atTop
        (𝓝 ((Matrix.vandermonde (brownianChamberEndpoint s X)).det /
          (Matrix.vandermonde x.val).det)) := by
  -- Every terminal vector on the killed support is an ordered starting vector.
  filter_upwards [brownianChamber_killed_prefix_endpoint_ae s x.val] with X hX
  exact brownianChamber_survival_ratio_tendsto s x ⟨brownianChamberEndpoint s X, hX⟩

private theorem integrable_of_density_mass_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hn : 0 ≤ᵐ[μ] f)
    (hm : (μ.withDensity (fun z => ENNReal.ofReal (f z))) Set.univ = 1) :
    Integrable f μ := by
  -- Unit density mass makes its nonnegative part integrable.
  have hpos : Integrable (fun z => (ENNReal.ofReal (f z)).toReal) μ := by
    apply integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable
    have h := hm
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [h]
    exact ENNReal.one_ne_top
  -- Nonnegativity identifies the density with this integrable real part.
  exact hpos.congr (by
    filter_upwards [hn] with z hz
    exact ENNReal.toReal_ofReal hz)

/-- The genuine conditional compact prefix laws converge in total variation
on their positive-survival domain, by `brownianChamber_conditioned_prefix_density`,
`brownianChamber_prefix_density_ae_tendsto`, and
`brownianChamberDoobPathLaw_mass` (DOV `SS:brownian`). -/
theorem brownianChamber_conditioned_prefix_totalVariation_tendsto {n : ℕ}
    (s : ℝ≥0) (x : BrownianChamber n) :
    let Q : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) :=
      ⟨brownianChamberDoobPathLaw s x, ⟨brownianChamberDoobPathLaw_mass s x⟩⟩
    let P : {q : ℝ≥0 // 0 < brownianChamberKernel n (s + q) x.val Set.univ} →
        ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) := fun q =>
      ⟨(brownianChamberKernel n (s + q.val) x.val Set.univ)⁻¹ •
        (((brownianChamberPathsKernel n (s + q.val) x.val).restrict
          (brownianChamberSurvival (s + q.val))).map (brownianChamberPathRestrict s q.val)),
        ⟨(brownianChamber_conditioned_prefix_density s q.val x.val q.property).1⟩⟩
    Tendsto (fun q => (((P q : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).toSignedMeasure -
      (Q : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).toSignedMeasure).totalVariation Set.univ))
      (comap Subtype.val atTop) (𝓝 0) := by
  -- Work against the killed prefix law and normalize its Doob density.
  dsimp only
  let μ := (brownianChamberPathsKernel n s x.val).restrict (brownianChamberSurvival s)
  let g := fun (X : Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) =>
    (Matrix.vandermonde (brownianChamberEndpoint s X)).det / (Matrix.vandermonde x.val).det
  have he : Measurable (brownianChamberEndpoint (n := n) s) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hg : Measurable g := by
    have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
      apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
      fun_prop
    exact (hv.measurable.comp he).div_const _
  have hgn : 0 ≤ᵐ[μ] g := by
    filter_upwards [brownianChamber_killed_prefix_endpoint_ae s x.val] with X hX
    exact le_of_lt (div_pos (vandermonde_det_pos_of_strictMono _ hX)
      (vandermonde_det_pos_of_strictMono _ x.property))
  have hgm : (μ.withDensity (fun X => ENNReal.ofReal (g X))) Set.univ = 1 :=
    brownianChamberDoobPathLaw_mass s x
  have hgI := integrable_of_density_mass_one μ g hg hgn hgm
  let Q : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) :=
    ⟨brownianChamberDoobPathLaw s x, ⟨brownianChamberDoobPathLaw_mass s x⟩⟩
  -- Test arbitrary diverging sequences in the positive-mass domain.
  apply tendsto_of_seq_tendsto
  intro q hq
  have hqt : Tendsto (fun k => (q k).val) atTop atTop :=
    (tendsto_comap).comp hq
  let f := fun k X =>
    (brownianChamberKernel n (q k).val (brownianChamberEndpoint s X) Set.univ).toReal /
      (brownianChamberKernel n (s + (q k).val) x.val Set.univ).toReal
  let L := fun k => (brownianChamberKernel n (s + (q k).val) x.val Set.univ)⁻¹ •
    (((brownianChamberPathsKernel n (s + (q k).val) x.val).restrict
      (brownianChamberSurvival (s + (q k).val))).map (brownianChamberPathRestrict s (q k).val))
  have hL k := brownianChamber_conditioned_prefix_density s (q k).val x.val (q k).property
  let P : ℕ → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) :=
    fun k => ⟨L k, ⟨(hL k).1⟩⟩
  have hfn k : 0 ≤ᵐ[μ] f k := by
    filter_upwards with X
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hf k : Measurable (f k) :=
    (((Kernel.measurable_coe _ MeasurableSet.univ).comp he).ennreal_toReal).div_const _
  have hP k : (P k : Measure _) = μ.withDensity (fun X => ENNReal.ofReal (f k X)) := by
    -- Finite kernel masses identify the real and extended-real ratio densities.
    change L k = _
    dsimp only [L]
    rw [(hL k).2]
    apply withDensity_congr_ae
    filter_upwards with X
    dsimp only [f]
    rw [← ENNReal.toReal_div, ENNReal.ofReal_toReal]
    exact ENNReal.div_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (brownianChamberKernel_subprobability n (q k).val _)) (q k).property.ne'
  have hfI k : Integrable (f k) μ :=
    integrable_of_density_mass_one μ (f k) (hf k) (hfn k)
      (by rw [← hP k]; exact (P k).property.measure_univ)
  have hlim : ∀ᵐ X ∂μ, Tendsto (fun k => f k X) atTop (𝓝 (g X)) := by
    -- Fixed terminal vectors need only pointwise survival asymptotics.
    filter_upwards [brownianChamber_prefix_density_ae_tendsto s x] with X hX
    exact hX.comp hqt
  -- Scheffé upgrades density convergence using the two unit-mass identities.
  exact tendsto_totalVariation_of_ae_tendsto_density μ P Q f g hfI hgI hfn hgn hP rfl hlim

end PathLaws
