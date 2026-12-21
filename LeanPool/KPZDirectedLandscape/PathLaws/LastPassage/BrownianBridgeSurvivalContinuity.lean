/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberBridge
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeCovariance
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegrationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgePositivity

/-! # Brownian bridge survival continuity

A deterministic ingredient for the no-touch argument preceding DOV T:airy-line.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- In the midpoint-conditioning argument for the no-touch principle of
Corwin–Hammond, Corollary 2.9, at most one value of the midpoint coefficient
can make an affine family nonnegative everywhere and zero where its tent is
strictly positive. -/
theorem subsingleton_nonnegative_touch_coefficients {α : Type*}
    (f g : α → ℝ) :
    Set.Subsingleton {z : ℝ | (∀ t, 0 ≤ f t + z * g t) ∧
      ∃ t, 0 < g t ∧ f t + z * g t = 0} := by
  intro a ha b hb
  -- Compare the two coefficients at a zero of the larger coefficient.
  rcases le_total a b with hab | hba
  · obtain ⟨t, hgt, ht⟩ := hb.2
    have hn := ha.1 t
    have hmul : (b - a) * g t ≤ 0 := by nlinarith only [hn, ht]
    have hdiff : b - a ≤ 0 := by nlinarith only [hgt, hmul]
    linarith
  · obtain ⟨t, hgt, ht⟩ := ha.2
    have hn := hb.1 t
    have hmul : (a - b) * g t ≤ 0 := by nlinarith only [hn, ht]
    have hdiff : a - b ≤ 0 := by nlinarith only [hgt, hmul]
    linarith

/-- Tonelli’s theorem and `subsingleton_nonnegative_touch_coefficients` show that
a measurable no-touch event has zero mass when the coefficient law is atomless.
This is the midpoint-conditioning step of Corwin–Hammond, Corollary 2.9. -/
theorem measure_nonnegative_touch_coefficients_zero {α Ω : Type*}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.SFinite ν]
    [MeasureTheory.NullSingletonClass ν] (f : Ω → α → ℝ) (g : α → ℝ)
    (hm : MeasurableSet {p : Ω × ℝ | (∀ t, 0 ≤ f p.1 t + p.2 * g t) ∧
      ∃ t, 0 < g t ∧ f p.1 t + p.2 * g t = 0}) :
    μ.prod ν {p : Ω × ℝ | (∀ t, 0 ≤ f p.1 t + p.2 * g t) ∧
      ∃ t, 0 < g t ∧ f p.1 t + p.2 * g t = 0} = 0 := by
  -- Each coefficient section is a singleton or empty, hence atomless-null.
  apply MeasureTheory.Measure.measure_prod_null_of_ae_null hm
  filter_upwards with ω
  exact (subsingleton_nonnegative_touch_coefficients (f ω) g).measure_zero ν

/-- The centered bridge midpoint has an atomless law, by the covariance
formula `hasGaussianLaw_brownianBridgePath_eval`. -/
theorem centered_bridge_midpoint_atomless (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    let m : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ) / 2, by constructor <;> linarith⟩
    NullSingletonClass ((standardWienerPathLaw : Measure NonnegativePath).map
      (fun w => brownianBridgePath hT 0 0 w m)) := by
  intro m
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let X := fun w => brownianBridgePath hT 0 0 w m
  have h := hasGaussianLaw_brownianBridgePath_eval hT 0 0 W
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal (fun _ : Unit => m)
  have hg : HasGaussianLaw X W := h.1.eval ()
  -- The covariance formula gives midpoint variance T/4, which is positive.
  have hv : Var[X; W] = (T : ℝ) / 4 := by
    rw [← covariance_self hg.aemeasurable]
    have hc := h.2.2 () ()
    change cov[X, X; W] = _ at hc
    rw [hc]
    dsimp [m]
    simp only [sub_zero, min_self]
    field_simp
    ring
  rw [hg.map_eq_gaussianReal]
  apply nullSingletonClass_gaussianReal
  rw [hv]
  exact (Real.toNNReal_pos.mpr (by linarith : 0 < (T : ℝ) / 4)).ne'

/-- The tent coefficient is the midpoint covariance divided by its variance,
using the kernel of `hasGaussianLaw_brownianBridgePath_eval`. -/
theorem bridge_midpoint_tent_covariance (T u : ℝ) (hT : 0 < T)
    :
    min u (T / 2) - u * (T / 2) / T =
      (2 * min u (T - u) / T) * (T / 4) := by
  -- On each half interval, the two minimum expressions simplify.
  by_cases h : u ≤ T / 2
  · rw [min_eq_left h, min_eq_left (by linarith : u ≤ T - u)]
    field_simp
    ring
  · have hmid : T / 2 ≤ u := le_of_not_ge h
    rw [min_eq_right hmid, min_eq_right (by linarith : T - u ≤ u)]
    field_simp
    ring

/-- The midpoint tent in `bridge_midpoint_tent_covariance` is positive
at each interior time. -/
theorem bridge_midpoint_tent_pos (T u : ℝ) (hT : 0 < T)
    (hu : 0 < u) (huT : u < T) :
    0 < 2 * min u (T - u) / T := by
  -- Both distances to the endpoints are positive.
  exact div_pos (mul_pos (by norm_num) (lt_min hu (sub_pos.mpr huT))) hT

/-- Subtracting the midpoint tent makes each centered bridge evaluation
uncorrelated with the midpoint, by `bridge_midpoint_tent_covariance` and
`hasGaussianLaw_brownianBridgePath_eval`. -/
theorem centered_bridge_midpoint_residual_covariance (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (u : Set.Icc (0 : ℝ) (T : ℝ)) :
    let m : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ) / 2, by constructor <;> linarith⟩
    let B := brownianBridgePath hT 0 0
    cov[fun w => B w u - (2 * min (u : ℝ) ((T : ℝ) - u) / T) * B w m,
      fun w => B w m; (standardWienerPathLaw : Measure NonnegativePath)] = 0 := by
  intro m B
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let τ : Bool → Set.Icc (0 : ℝ) (T : ℝ) := fun b => if b then u else m
  have h := hasGaussianLaw_brownianBridgePath_eval hT 0 0 W
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal τ
  have hu := (h.2.1 true).1
  have hm := (h.2.1 false).1
  have hc := h.2.2 true false
  have hv := h.2.2 false false
  simp only [τ, Bool.false_eq_true, ↓reduceIte, sub_zero] at hu hm hc hv
  change cov[fun w => B w u, fun w => B w m; W] = _ at hc
  change cov[fun w => B w m, fun w => B w m; W] = _ at hv
  -- Expand covariance and substitute the bridge kernel at the two times.
  change cov[fun w => B w u - (2 * min (u : ℝ) ((T : ℝ) - u) / T) * B w m,
      fun w => B w m; W] = 0
  rw [covariance_fun_sub_left hu (hm.const_mul _) hm, covariance_const_mul_left, hc, hv]
  dsimp [m]
  simp only [min_self]
  have ht := bridge_midpoint_tent_covariance (T : ℝ) u hT
  have he : (T : ℝ) / 2 - ((T : ℝ) / 2) * ((T : ℝ) / 2) / T = (T : ℝ) / 4 := by
    field_simp
    ring
  rw [he]
  linarith only [ht]

/-- The whole centered bridge residual after midpoint regression is independent
of the midpoint, by Gaussian independence and
`centered_bridge_midpoint_residual_covariance`. -/
theorem indepFun_centered_bridge_midpoint_residual (T : ℝ≥0)
    (hT : (0 : ℝ) < T) :
    let m : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ) / 2, by constructor <;> linarith⟩
    let B := brownianBridgePath hT 0 0
    let R := fun w => (⟨fun u => B w u -
      (2 * min (u : ℝ) ((T : ℝ) - u) / T) * B w m, by fun_prop⟩ :
        C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    IndepFun R (fun w => B w m) (standardWienerPathLaw : Measure NonnegativePath) := by
  classical
  intro m B R
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let X (u : Set.Icc (0 : ℝ) (T : ℝ)) (w : NonnegativePath) :=
    B w u - (2 * min (u : ℝ) ((T : ℝ) - u) / T) * B w m
  let Y (_ : Unit) (w : NonnegativePath) := B w m
  -- The accepted finite bridge evaluation laws form a Gaussian process.
  have hB : IsGaussianProcess (fun u w => B w u) W := by
    constructor
    intro I
    exact (hasGaussianLaw_brownianBridgePath_eval hT 0 0 W
      standardWienerPathLaw_isBrownian.toIsPreBrownianReal (fun i : I => i.1)).1
  -- Each residual evaluation is a linear combination of two bridge evaluations.
  have hG : IsGaussianProcess (Sum.elim X Y) W := by
    apply hB.of_isGaussianProcess
    rintro (u | v)
    · refine ⟨{u, m},
        { toFun := fun z => z ⟨u, by simp⟩ -
            (2 * min (u : ℝ) ((T : ℝ) - u) / T) * z ⟨m, by simp⟩
          map_add' := by intros; dsimp; ring
          map_smul' := by intros; dsimp; ring }, ?_⟩
      intro w
      rfl
    · refine ⟨{m},
        { toFun := fun z => z ⟨m, by simp⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }, ?_⟩
      intro w
      rfl
  -- Zero covariance yields independence of all evaluations and the midpoint.
  have hi := hG.indepFun_of_covariance_eq_zero
    (fun u => (hB.aemeasurable u).sub ((hB.aemeasurable m).const_mul _))
    (fun _ => hB.aemeasurable m)
    (fun u _ => centered_bridge_midpoint_residual_covariance T hT u)
  have he : IndepFun (fun w u => X u w) (fun w => B w m) W :=
    hi.comp measurable_id (measurable_pi_apply ())
  change IndepFun (fun w u => R w u) (fun w => B w m) W at he
  -- The path Borel σ-algebra is generated by evaluations.
  unfold IndepFun Kernel.IndepFun at he ⊢
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  simpa only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
    Function.comp_def] using he

/-- The compact-path no-touch event in Corwin–Hammond, Corollary 2.9,
is measurable, including its interior zero condition expressed by a positive tent. -/
theorem measurableSet_nonnegative_touch_paths {α : Type*}
    [TopologicalSpace α] [CompactSpace α] [T2Space α]
    (g : C(α, ℝ)) :
    MeasurableSet {p : C(α, ℝ) × ℝ | (∀ t, 0 ≤ p.1 t + p.2 * g t) ∧
      ∃ t, 0 < g t ∧ p.1 t + p.2 * g t = 0} := by
  -- Universal nonnegativity is an intersection of closed evaluation events.
  have hn : IsClosed {p : C(α, ℝ) × ℝ | ∀ t, 0 ≤ p.1 t + p.2 * g t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)
  -- Bound the positive tent away from zero before projecting along compact time.
  have hc (n : ℕ) : IsClosed {p : (C(α, ℝ) × ℝ) × α |
      1 / (n + 1 : ℝ) ≤ g p.2 ∧ p.1.1 p.2 + p.1.2 * g p.2 = 0} :=
    (isClosed_le (f := fun _ : (C(α, ℝ) × ℝ) × α => 1 / (n + 1 : ℝ))
      continuous_const (by fun_prop)).inter
      (isClosed_eq (f := fun p : (C(α, ℝ) × ℝ) × α =>
        p.1.1 p.2 + p.1.2 * g p.2) (by fun_prop) continuous_const)
  have hp (n : ℕ) := isClosedMap_fst_of_compactSpace _ (hc n)
  have he : {p : C(α, ℝ) × ℝ | ∃ t, 0 < g t ∧ p.1 t + p.2 * g t = 0} =
      ⋃ n : ℕ, Prod.fst '' {p : (C(α, ℝ) × ℝ) × α |
        1 / (n + 1 : ℝ) ≤ g p.2 ∧ p.1.1 p.2 + p.1.2 * g p.2 = 0} := by
    ext p
    constructor
    · rintro ⟨t, ht, hz⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
      exact Set.mem_iUnion.mpr ⟨n, ⟨(p, t), ⟨hn.le, hz⟩, rfl⟩⟩
    · intro h
      obtain ⟨n, ⟨q, hq, heq⟩⟩ := Set.mem_iUnion.mp h
      subst p
      exact ⟨q.2, lt_of_lt_of_le (by positivity) hq.1, hq.2⟩
  -- A countable union of these projections gives the positive-tent zero event.
  have hm : MeasurableSet {p : C(α, ℝ) × ℝ |
      ∃ t, 0 < g t ∧ p.1 t + p.2 * g t = 0} := by
    rw [he]
    exact MeasurableSet.iUnion fun n => (hp n).measurableSet
  exact hn.measurableSet.inter hm

/-- Independent residual paths and an atomless midpoint cannot touch a positive
tent from above, by `measure_nonnegative_touch_coefficients_zero` and
`measurableSet_nonnegative_touch_paths` (Corwin–Hammond, Corollary 2.9). -/
theorem measure_independent_nonnegative_touch_zero {α Ω : Type*}
    [TopologicalSpace α] [CompactSpace α] [T2Space α] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Ω → C(α, ℝ)) (Z : Ω → ℝ)
    (hR : Measurable R) (hZ : Measurable Z) (hI : IndepFun R Z μ)
    [NullSingletonClass (μ.map Z)] (g : C(α, ℝ)) :
    μ {ω | (∀ t, 0 ≤ R ω t + Z ω * g t) ∧
      ∃ t, 0 < g t ∧ R ω t + Z ω * g t = 0} = 0 := by
  let A := {p : C(α, ℝ) × ℝ | (∀ t, 0 ≤ p.1 t + p.2 * g t) ∧
    ∃ t, 0 < g t ∧ p.1 t + p.2 * g t = 0}
  have hA : MeasurableSet A := measurableSet_nonnegative_touch_paths g
  -- Independence identifies the joint law with the product of its marginals.
  have hj := hI.map_prod_eq_prod_map_map hR.aemeasurable hZ.aemeasurable
  have hn : (μ.map R).prod (μ.map Z) A = 0 :=
    measure_nonnegative_touch_coefficients_zero (μ.map R) (μ.map Z)
      (fun p t => p t) g hA
  -- Tonelli makes every coefficient section null; pull back the joint event.
  rw [← hj, Measure.map_apply (hR.prodMk hZ) hA] at hn
  exact hn

/-- A positive multiple of a centered bridge plus deterministic drift has no
interior zero while remaining nonnegative. This specializes
`indepFun_centered_bridge_midpoint_residual` and
`measure_independent_nonnegative_touch_zero`, the midpoint argument for
Corwin–Hammond, Corollary 2.9. -/
theorem centered_bridge_drift_no_touch (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (f : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (c : ℝ) (hc : 0 < c) :
    (standardWienerPathLaw : Measure NonnegativePath)
      {w | (∀ u, 0 ≤ f u + c * brownianBridgePath hT 0 0 w u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f u + c * brownianBridgePath hT 0 0 w u = 0} = 0 := by
  let m : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨(T : ℝ) / 2, by constructor <;> linarith⟩
  let B := brownianBridgePath hT 0 0
  let g : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    ⟨fun u => 2 * min (u : ℝ) ((T : ℝ) - u) / T, by fun_prop⟩
  let Z := fun w => B w m
  let R := fun w => B w - Z w • g
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  have hB : Measurable B := measurable_brownianBridgePath hT 0 0
  have hZ : Measurable Z := (ContinuousMap.measurable_eval m).comp hB
  have hR : Measurable R := hB.sub (hZ.smul measurable_const)
  -- Midpoint regression leaves an independent continuous residual path.
  have hI : IndepFun R Z W := by
    have hi := indepFun_centered_bridge_midpoint_residual T hT
    convert hi using 1
    funext w
    ext u
    exact congrArg (fun a => B w u - a) (mul_comm _ _)
  let S := fun w => f + c • R w
  have hS : Measurable S := measurable_const.add (hR.const_smul c)
  have hSI : IndepFun S Z W :=
    hI.comp (show Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      f + c • p) by fun_prop) measurable_id
  have : NullSingletonClass (W.map Z) := centered_bridge_midpoint_atomless T hT
  -- Tonelli and the atomless midpoint exclude nonnegative interior contact.
  have hn := measure_independent_nonnegative_touch_zero W S Z hS hZ hSI (c • g)
  have he (w : NonnegativePath) (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      S w u + Z w * (c • g) u = f u + c * B w u := by
    change f u + c * (B w u - Z w * g u) + Z w * (c * g u) = _
    ring
  have hg (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      0 < (c • g) u ↔ 0 < (u : ℝ) ∧ (u : ℝ) < T := by
    change 0 < c * (2 * min (u : ℝ) ((T : ℝ) - u) / T) ↔ _
    rw [mul_pos_iff_of_pos_left hc]
    constructor
    · intro h
      have hmin : 0 < min (u : ℝ) ((T : ℝ) - u) := by
        have hmul := (div_pos_iff_of_pos_right hT).mp h
        linarith only [hmul]
      exact ⟨(lt_min_iff.mp hmin).1, sub_pos.mp (lt_min_iff.mp hmin).2⟩
    · rintro ⟨hu, huT⟩
      exact bridge_midpoint_tent_pos T u hT hu huT
  -- Reassemble the residual and midpoint to recover the original bridge gap.
  convert hn using 1
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, he, hg, and_assoc, B]

/-- The positive-tent contact event for a single continuous path is measurable,
by `measurableSet_nonnegative_touch_paths` (Corwin–Hammond, Corollary 2.9). -/
theorem measurableSet_nonnegative_touch_path {α : Type*}
    [TopologicalSpace α] [CompactSpace α] [T2Space α] (g : C(α, ℝ)) :
    MeasurableSet {p : C(α, ℝ) | (∀ t, 0 ≤ p t) ∧
      ∃ t, 0 < g t ∧ p t = 0} := by
  -- Fix the scalar coefficient at zero in the measurable joint event.
  simpa only [Set.preimage_ofPred_eq, id_eq, zero_mul, add_zero] using
    (measurableSet_nonnegative_touch_paths g).preimage
      (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

/-- The difference of two independent centered bridges, with deterministic
drift, has no interior contact from above. The variance-two reduction uses
`centered_bridge_normalized_difference_law`; the scalar no-touch step is
`centered_bridge_drift_no_touch` (Corwin–Hammond, Corollary 2.9). -/
theorem centered_bridge_pair_drift_no_touch (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (f : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
      brownianBridgeLaw hT 0 0 standardWienerPathLaw
    (μ.prod μ) {p | (∀ u, 0 ≤ f u + p.2 u - p.1 u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
        f u + p.2 u - p.1 u = 0} = 0 := by
  intro μ
  let g : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    ⟨fun u => 2 * min (u : ℝ) ((T : ℝ) - u) / T, by fun_prop⟩
  let A := {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
    (∀ u, 0 ≤ f u + Real.sqrt 2 * p u) ∧
    ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
      f u + Real.sqrt 2 * p u = 0}
  have hg (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      0 < g u ↔ 0 < (u : ℝ) ∧ (u : ℝ) < T := by
    change 0 < 2 * min (u : ℝ) ((T : ℝ) - u) / T ↔ _
    rw [div_pos_iff_of_pos_right hT, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
      lt_min_iff, sub_pos]
  have hA : MeasurableSet A := by
    have hm := (measurableSet_nonnegative_touch_path g).preimage
      (show Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
        f + Real.sqrt 2 • p) by fun_prop)
    simpa only [Set.preimage_ofPred_eq, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hg, and_assoc] using hm
  -- The single centered bridge has no contact after scaling by sqrt two.
  have hn : μ A = 0 := by
    change ((standardWienerPathLaw : Measure NonnegativePath).map
      (brownianBridgePath hT 0 0)) A = 0
    rw [Measure.map_apply (measurable_brownianBridgePath hT 0 0) hA]
    exact centered_bridge_drift_no_touch T hT f (Real.sqrt 2)
      (Real.sqrt_pos.mpr (by norm_num))
  -- The normalized independent difference has exactly the centered bridge law.
  let D := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)
  have hD : Measurable D := by fun_prop
  have hlaw : (μ.prod μ).map D = μ := centered_bridge_normalized_difference_law T hT
  rw [← hlaw, Measure.map_apply hD hA] at hn
  -- Undo the normalization to recover the literal scalar gap.
  have he (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      f u + Real.sqrt 2 * D p u = f u + p.2 u - p.1 u := by
    change f u + Real.sqrt 2 * ((1 / Real.sqrt 2) * (p.2 u - p.1 u)) = _
    field_simp
    ring
  convert hn using 1
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, he]

/-- Two independent endpoint bridge samplers have no interior contact while
their gap stays nonnegative. The affine bridge formula and
`centered_bridge_pair_drift_no_touch` implement the two-row no-touch step of
Corwin–Hammond, Corollary 2.9. -/
theorem brownianBridge_pair_no_interior_touch (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x₁ x₂ y₁ y₂ : ℝ) :
    let W := (standardWienerPathLaw : Measure NonnegativePath)
    (W.prod W) {w |
      (∀ u, brownianBridgePath hT x₁ y₁ w.1 u ≤ brownianBridgePath hT x₂ y₂ w.2 u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
        brownianBridgePath hT x₁ y₁ w.1 u = brownianBridgePath hT x₂ y₂ w.2 u} = 0 := by
  intro W
  let B := brownianBridgePath hT 0 0
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let f : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    ⟨fun u => x₂ - x₁ + (u : ℝ) / T * ((y₂ - y₁) - (x₂ - x₁)), by fun_prop⟩
  let g : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    ⟨fun u => 2 * min (u : ℝ) ((T : ℝ) - u) / T, by fun_prop⟩
  let A := {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
    (∀ u, 0 ≤ f u + p.2 u - p.1 u) ∧
    ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
      f u + p.2 u - p.1 u = 0}
  have hg (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      0 < g u ↔ 0 < (u : ℝ) ∧ (u : ℝ) < T := by
    change 0 < 2 * min (u : ℝ) ((T : ℝ) - u) / T ↔ _
    rw [div_pos_iff_of_pos_right hT, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
      lt_min_iff, sub_pos]
  have hA : MeasurableSet A := by
    have hm := (measurableSet_nonnegative_touch_path g).preimage
      (show Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) ×
        C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => f + p.2 - p.1) by fun_prop)
    simpa only [Set.preimage_ofPred_eq, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, hg, and_assoc] using hm
  -- Pull the no-touch result for independent centered paths back to Wiener noise.
  have hn : (μ.prod μ) A = 0 := centered_bridge_pair_drift_no_touch T hT f
  have hB : Measurable B := measurable_brownianBridgePath hT 0 0
  change ((W.map B).prod (W.map B)) A = 0 at hn
  rw [Measure.map_prod_map _ _ hB hB, Measure.map_apply (hB.prodMap hB) hA] at hn
  -- The deterministic affine drift accounts for both pairs of endpoints.
  have he (w : NonnegativePath × NonnegativePath) (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      f u + B w.2 u - B w.1 u =
        brownianBridgePath hT x₂ y₂ w.2 u - brownianBridgePath hT x₁ y₁ w.1 u := by
    dsimp [f, B, brownianBridgePath]
    ring
  convert hn using 1
  congr 1
  ext w
  change ((∀ u, brownianBridgePath hT x₁ y₁ w.1 u ≤ brownianBridgePath hT x₂ y₂ w.2 u) ∧
    (∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
      brownianBridgePath hT x₁ y₁ w.1 u = brownianBridgePath hT x₂ y₂ w.2 u)) ↔
    (∀ u, 0 ≤ f u + B w.2 u - B w.1 u) ∧
    ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
      f u + B w.2 u - B w.1 u = 0
  simp only [he, sub_nonneg, sub_eq_zero]
  simp only [eq_comm]

/-- With positive endpoint gaps, two independent endpoint bridges cannot touch
while staying weakly ordered on the literal compact interval. This combines
`brownianBridge_pair_no_interior_touch` with `brownianBridgePath_start` and
`brownianBridgePath_end` (Corwin–Hammond, Corollary 2.9). -/
theorem brownianBridge_pair_no_touch (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ < x₂) (hy : y₁ < y₂) :
    let W := (standardWienerPathLaw : Measure NonnegativePath)
    (W.prod W) {w |
      (∀ u, brownianBridgePath hT x₁ y₁ w.1 u ≤ brownianBridgePath hT x₂ y₂ w.2 u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ),
        brownianBridgePath hT x₁ y₁ w.1 u = brownianBridgePath hT x₂ y₂ w.2 u} = 0 := by
  intro W
  have hi : ∀ᵐ w ∂W.prod W, ¬
      ((∀ u, brownianBridgePath hT x₁ y₁ w.1 u ≤ brownianBridgePath hT x₂ y₂ w.2 u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
        brownianBridgePath hT x₁ y₁ w.1 u = brownianBridgePath hT x₂ y₂ w.2 u) := by
    apply ae_iff.mpr
    simpa only [not_not] using brownianBridge_pair_no_interior_touch T hT x₁ x₂ y₁ y₂
  -- Both Wiener coordinates start at zero almost surely under the product law.
  have h₁ : ∀ᵐ w ∂W.prod W, w.1 0 = 0 :=
    (measurePreserving_fst (μ := W) (ν := W)).quasiMeasurePreserving.ae
      standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  have h₂ : ∀ᵐ w ∂W.prod W, w.2 0 = 0 :=
    (measurePreserving_snd (μ := W) (ν := W)).quasiMeasurePreserving.ae
      standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  have hn : ∀ᵐ w ∂W.prod W, ¬
      ((∀ u, brownianBridgePath hT x₁ y₁ w.1 u ≤ brownianBridgePath hT x₂ y₂ w.2 u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ),
        brownianBridgePath hT x₁ y₁ w.1 u = brownianBridgePath hT x₂ y₂ w.2 u) := by
    filter_upwards [hi, h₁, h₂] with w hw hw₁ hw₂
    rintro ⟨horder, u, hu⟩
    -- A zero at either boundary contradicts the strictly ordered endpoint data.
    have hu0 : (0 : ℝ) < u := by
      by_contra h
      have he : u = ⟨0, le_rfl, hT.le⟩ := Subtype.ext (le_antisymm (le_of_not_gt h) u.2.1)
      rw [he, brownianBridgePath_start hT x₁ y₁ w.1 hw₁,
        brownianBridgePath_start hT x₂ y₂ w.2 hw₂] at hu
      exact hx.ne hu
    have huT : (u : ℝ) < T := by
      by_contra h
      have he : u = ⟨T, T.2, le_rfl⟩ := Subtype.ext (le_antisymm u.2.2 (le_of_not_gt h))
      rw [he, brownianBridgePath_end hT x₁ y₁ w.1,
        brownianBridgePath_end hT x₂ y₂ w.2] at hu
      exact hy.ne hu
    -- The remaining interior contact is excluded by the midpoint argument.
    exact hw ⟨horder, u, hu0, huT, hu⟩
  simpa only [not_not] using (ae_iff.mp hn)

/-- Distinct coordinates of the independent Wiener product have product law,
by `iIndepFun_pi` and `measurePreserving_eval`. -/
theorem wiener_product_pair_law {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)).map
      (fun w => (w i, w j)) =
      (standardWienerPathLaw : Measure NonnegativePath).prod standardWienerPathLaw := by
  let μ : Fin n → Measure NonnegativePath := fun _ => standardWienerPathLaw
  -- Distinct coordinate projections are independent under the product law.
  have hi : iIndepFun (fun i (w : Fin n → NonnegativePath) => w i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := (hi.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  -- Each coordinate marginal is the original Wiener law.
  rw [(measurePreserving_eval μ i).map_eq, (measurePreserving_eval μ j).map_eq] at h
  exact h

end PathLaws.DL
