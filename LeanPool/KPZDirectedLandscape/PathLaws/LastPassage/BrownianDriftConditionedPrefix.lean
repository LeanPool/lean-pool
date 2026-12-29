/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianDriftedChamberSurvival
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoob
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathConsistency

/-! # Compact Brownian prefixes conditioned on all-time survival -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace PathLaws

/-- The normalized gap product is bounded by the Vandermonde determinant,
using the gap factors in `equispaced_drift_brownian_chamber_survival`. -/
theorem normalized_drift_gap_product_le {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) {r : ℝ} (hr : 0 < r) :
    (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i))) / r) ≤
      (Matrix.vandermonde x).det := by
  classical
  -- Write the Vandermonde in the same order as the survival product.
  have hp : (Matrix.vandermonde x).det =
      ∏ j, ∏ i ∈ Finset.Iio j, (x j - x i) := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_comm'
    intro i j
    simp only [Finset.mem_univ, true_and, and_true, Finset.mem_Iio, Finset.mem_Ioi]
  rw [hp]
  -- The elementary exponential bound controls each positive gap factor.
  have hfac (i j : Fin n) (hij : i < j) :
      0 ≤ (1 - Real.exp (-r * (x j - x i))) / r ∧
        (1 - Real.exp (-r * (x j - x i))) / r ≤ x j - x i := by
    have hg := sub_pos.mpr (hx hij)
    have hg' : -r * (x j - x i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hg.le
    refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hg')) hr.le, ?_⟩
    apply (div_le_iff₀ hr).2
    linarith [Real.add_one_le_exp (-r * (x j - x i))]
  apply Finset.prod_le_prod₀
  · intro j _
    exact Finset.prod_nonneg fun i hi => (hfac i j (Finset.mem_Iio.mp hi)).1
  · intro j _
    exact Finset.prod_le_prod₀ (fun i hi => (hfac i j (Finset.mem_Iio.mp hi)).1)
      (fun i hi => (hfac i j (Finset.mem_Iio.mp hi)).2)

private theorem drift_gap_ratio_eq {n : ℕ} (x y : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) :
    (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (y j - y i)))) /
      (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i)))) =
    (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (y j - y i))) / r) /
      (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i))) / r) := by
  -- Cancel the common product of drift spacings.
  have hden : (∏ j : Fin n, ∏ _i ∈ Finset.Iio j, r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun _ _ => hr
  simp only [Finset.prod_div_distrib]
  rw [div_div_div_cancel_right₀ hden]

/-- The all-time survival gap-product ratio converges to the Vandermonde ratio,
by `equispaced_drift_brownian_chamber_survival` and `tendsto_equispaced_drift_product`. -/
theorem tendsto_drift_gap_ratio {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (y : Fin n → ℝ) :
    Tendsto (fun r : ℝ =>
      (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (y j - y i)))) /
        (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i))))) (𝓝[>] 0)
      (𝓝 ((Matrix.vandermonde y).det / (Matrix.vandermonde x).det)) := by
  -- Divide the two normalized product limits and cancel their common factors.
  refine ((tendsto_equispaced_drift_product y).div
    (tendsto_equispaced_drift_product x)
    (vandermonde_det_pos_of_strictMono x hx).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (drift_gap_ratio_eq x y (show 0 < r from hr).ne').symm

/-- For small positive drift, the survival gap-product ratio has a uniform
Vandermonde bound, by `normalized_drift_gap_product_le` and
`tendsto_equispaced_drift_product`. -/
theorem eventually_drift_gap_ratio_upper {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : Fin n → ℝ, StrictMono y →
      (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (y j - y i)))) /
        (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i)))) ≤
        (Matrix.vandermonde y).det / ((Matrix.vandermonde x).det / 2) := by
  -- The denominator converges to a strictly positive Vandermonde.
  have hpos := vandermonde_det_pos_of_strictMono x hx
  have ht := tendsto_equispaced_drift_product x
  have hh : (Matrix.vandermonde x).det / 2 < (Matrix.vandermonde x).det := by linarith
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_nhds hh)] with r hr hden
  have hr' : 0 < r := hr
  have hhalf : 0 < (Matrix.vandermonde x).det / 2 := by positivity
  have hd : 0 < ∏ j, ∏ i ∈ Finset.Iio j,
      (1 - Real.exp (-r * (x j - x i))) / r := hhalf.trans hden
  intro y hy
  -- Bound the numerator and replace the denominator by half its limit.
  rw [drift_gap_ratio_eq x y hr'.ne']
  exact (div_le_div_of_nonneg_right (normalized_drift_gap_product_le hy hr') hd.le).trans
    (div_le_div_of_nonneg_left (vandermonde_det_pos_of_strictMono y hy).le
      hhalf hden.le)


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The drifted compact law killed on strict survival is the killed free law
with terminal exponential density, by `brownianChamberPathsKernel_map_drift`. -/
theorem drifted_chamber_killed_path_density {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x ξ : Fin n → ℝ) :
    ((brownianChamberPathsKernel n T x).map
      (fun p i => p i + ⟨fun s => ξ i * s.val,
          continuous_const.mul continuous_subtypeVal⟩)).restrict
        (brownianChamberSurvival T) =
    ((brownianChamberPathsKernel n T x).restrict (brownianChamberSurvival T)).withDensity
      (fun p => ENNReal.ofReal (Real.exp (∑ i, (ξ i *
        (p i ⟨T, T.val_nonneg, le_rfl⟩ - x i) - ξ i ^ 2 * (T : ℝ) / 2)))) := by
  -- Apply the compact drift tilt and commute restriction with the density.
  have hA : MeasurableSet (brownianChamberSurvival (n := n) T) := measurableSet_ordered_paths
  rw [brownianChamberPathsKernel_map_drift T hT x ξ,
    restrict_withDensity hA]

/-- The actual all-time survival event has the positive gap-product mass of
`equispaced_drift_brownian_chamber_survival`. -/
theorem equispaced_drift_survival_mass {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (r : ℝ) (hr : 0 < r) :
    (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + (r * (i : ℝ)) * (t : ℝ))} =
    ENNReal.ofReal (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i)))) := by
  -- Lift the accepted real-valued survival formula to the finite measure mass.
  rw [← equispaced_drift_brownian_chamber_survival x hx r hr,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Conditioning on the actual all-time survival event is well-defined, by
`equispaced_drift_survival_mass` and `equispaced_drift_product_pos`. -/
theorem equispaced_drift_survival_mass_ne_zero {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (r : ℝ) (hr : 0 < r) :
    (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + (r * (i : ℝ)) * (t : ℝ))} ≠ 0 := by
  -- Each strictly positive gap contributes a positive factor.
  rw [equispaced_drift_survival_mass x hx r hr]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (equispaced_drift_product_pos hx hr))


/-- The compact drifted observation in BBO §§5.1–5.2 is measurable by
`continuous_brownianChamberPath_joint` and coordinatewise drift addition. -/
theorem measurable_drift_prefix {n : ℕ} (T : ℝ≥0) (x ξ : Fin n → ℝ) :
    Measurable (fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath T (x i) (w i) +
      ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩) := by
  -- The shifted prefix is continuous in the Wiener path.
  apply measurable_pi_iff.mpr
  intro i
  exact ((continuous_brownianChamberPath_joint T).measurable.comp
    (measurable_const.prodMk (measurable_pi_apply i))).add_const _

/-- The all-time drifted survival event is measurable, by compact survival
measurability `measurableSet_ordered_paths` and exhaustion by integer times. -/
theorem measurableSet_drifted_chamber_survival {n : ℕ} (x ξ : Fin n → ℝ) :
    MeasurableSet {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} := by
  let E : ℕ → Set (Fin n → C(ℝ≥0, ℝ)) := fun k =>
    {w | ∀ t : ℝ≥0, t ≤ k → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))}
  let F := fun (T : ℝ≥0) (w : Fin n → C(ℝ≥0, ℝ)) i =>
    brownianChamberPath T (x i) (w i) +
      ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩
  -- Each finite-time event is the pullback of compact path survival.
  have hF (T : ℝ≥0) : Measurable (F T) := measurable_drift_prefix T x ξ
  have hE (k : ℕ) : MeasurableSet (E k) := by
    have heq : E k = F k ⁻¹' brownianChamberSurvival k := by
      ext w
      constructor
      · intro hw u
        exact hw ⟨u.val, u.property.1⟩ u.property.2
      · intro hw t ht
        exact hw ⟨t, t.val_nonneg, ht⟩
    rw [heq]
    exact measurableSet_ordered_paths.preimage (hF k)
  -- Every nonnegative time belongs to one of the integer horizons.
  have heq : (⋂ k, E k) =
      {w | ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hw t
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact hw k t hk
    · intro hw k t _
      exact hw t
  rw [← heq]
  exact MeasurableSet.iInter hE


/-- Split the actual all-time drifted survival event at a deterministic time,
as in the finite-time identity `brownianChamber_survival_split`. -/
theorem drifted_chamber_survival_split {n : ℕ} (s : ℝ≥0)
    (x ξ : Fin n → ℝ) (w : Fin n → C(ℝ≥0, ℝ)) :
    (∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))) ↔
      (∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))) ∧
      (∀ t : ℝ≥0, StrictMono (fun i =>
        (x i + w i s + ξ i * (s : ℝ)) + (w i (s + t) - w i s) + ξ i * (t : ℝ))) := by
  constructor
  · intro h
    constructor
    · -- The prefix is part of the all-time event.
      intro t _
      exact h t
    · -- The suffix starts at the cut position and uses fresh increments.
      intro t
      have heq : (fun i => (x i + w i s + ξ i * (s : ℝ)) +
          (w i (s + t) - w i s) + ξ i * (t : ℝ)) =
          (fun i => x i + w i (s + t) + ξ i * ((s + t : ℝ≥0) : ℝ)) := by
        funext i
        simp only [NNReal.coe_add]
        ring
      rw [heq]
      exact h (s + t)
  · intro h t
    by_cases hts : t ≤ s
    · -- A time in the prefix is covered directly.
      exact h.1 t hts
    · -- A later time is the cut plus its elapsed suffix time.
      have hst : s ≤ t := le_of_not_ge hts
      have heq : s + (t - s) = t := add_tsub_cancel_of_le hst
      have hs := h.2 (t - s)
      have hc : ((s : ℝ) + ((t - s : ℝ≥0) : ℝ)) = (t : ℝ) := by
        exact_mod_cast heq
      rw [heq] at hs
      have hf : (fun i => (x i + w i s + ξ i * (s : ℝ)) + (w i t - w i s) +
          ξ i * ((t - s : ℝ≥0) : ℝ)) = (fun i => x i + w i t + ξ i * (t : ℝ)) := by
        funext i
        rw [← hc]
        ring
      rwa [hf] at hs


/-- A drifted compact prefix event intersected with strict prefix survival is
in the Brownian natural filtration, using `measurableSet_ordered_paths`. -/
theorem drifted_chamber_prefix_event_measurable {n : ℕ} (s : ℝ≥0)
    (x ξ : Fin n → ℝ) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (hE : MeasurableSet E) :
    MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s]
      {w : Fin n → C(ℝ≥0, ℝ) |
        (fun i => brownianChamberPath s (x i) (w i) +
          ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩) ∈ E ∧
        ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} := by
  -- Every evaluation of the drifted prefix uses only a past Brownian evaluation.
  have hp : Measurable[brownianVectorNaturalFiltration (ι := Fin n) s]
      (fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath s (x i) (w i) +
        ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩) := by
    let : MeasurableSpace (Fin n → C(ℝ≥0, ℝ)) := brownianVectorNaturalFiltration s
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    have he : Measurable[brownianVectorNaturalFiltration (ι := Fin n) s]
        (fun w : Fin n → C(ℝ≥0, ℝ) => w i ⟨u.val, u.property.1⟩) := by
      rw [brownianVectorNaturalFiltration_eq_iSup_provider]
      exact (((comap_measurable (fun w : Fin n → C(ℝ≥0, ℝ) => w i ⟨u.val, u.property.1⟩)).iSup'
        u.property.2).iSup' ⟨u.val, u.property.1⟩).iSup' i
    exact (he.const_add (x i)).add_const _
  -- Strict survival is the pullback of the compact ordered-path event.
  have hs := measurableSet_ordered_paths.preimage hp
  have hs' : MeasurableSet[brownianVectorNaturalFiltration (ι := Fin n) s]
      {w : Fin n → C(ℝ≥0, ℝ) |
        ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} := by
    convert hs using 1
    ext w
    constructor
    · intro hw u
      exact hw ⟨u.val, u.property.1⟩ u.property.2
    · intro hw t ht
      exact hw ⟨t, t.val_nonneg, ht⟩
  exact (hp hE).inter hs'

/-- At the end of a surviving drifted prefix, the cut position and future
increments factor, by `brownianChamber_position_increment_restrict`. -/
theorem drifted_chamber_prefix_increment_restrict {n : ℕ} (s q : ℝ≥0)
    (x ξ : Fin n → ℝ) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (hE : MeasurableSet E) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let A := {w : Fin n → C(ℝ≥0, ℝ) |
      (fun i => brownianChamberPath s (x i) (w i) +
        ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩) ∈ E ∧
      ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))}
    let U := fun w : Fin n → C(ℝ≥0, ℝ) => fun i => x i + w i s + ξ i * (s : ℝ)
    ((P.restrict A).map (fun w => (U w, brownianVectorIncrementPathOn q s w))) =
      ((P.restrict A).map U).prod (P.map (brownianVectorPathOn q)) := by
  intro P A U
  -- Apply the accepted independent-increments product law at the shifted start.
  have h := brownianChamber_position_increment_restrict s q
    (fun i => x i + ξ i * (s : ℝ)) A
    (drifted_chamber_prefix_event_measurable s x ξ E hE)
  have heq : (fun w : Fin n → C(ℝ≥0, ℝ) =>
      fun i => (x i + ξ i * (s : ℝ)) + w i s) = U := by
    funext w i
    dsimp [U]
    ring
  rw [heq] at h
  exact h


private theorem measurableSet_drift_suffix {n : ℕ} (q : ℝ≥0) (ξ : Fin n → ℝ) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ)) |
      ∀ t : ℝ≥0, ∀ ht : t ≤ q,
        StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩ + ξ i * (t : ℝ))} := by
  -- Regard the suffix with drift as a compact path starting at the cut position.
  let f (p : (Fin n → ℝ) × (Fin n → C(Set.Iic q, ℝ))) i :
      C(Set.Icc (0 : ℝ) q, ℝ) :=
    ⟨fun t => p.1 i + p.2 i ⟨⟨t.val, t.property.1⟩, t.property.2⟩ + ξ i * t.val, by fun_prop⟩
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (((measurable_pi_apply i).comp measurable_fst).add
      ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp
        measurable_snd))).add_const _
  -- Pull back the compact ordered-path event.
  convert measurableSet_ordered_paths.preimage hf using 1
  ext p
  constructor
  · intro h t
    exact h ⟨t.val, t.property.1⟩ t.property.2
  · intro h t ht
    exact h ⟨t, t.val_nonneg, ht⟩

/-- Integrate the actual infinite suffix survival event against an independent
fresh Wiener row, by `drifted_chamber_prefix_increment_restrict` and
`measurableSet_drift_suffix`. -/
theorem drifted_chamber_prefix_suffix_mass {n : ℕ} (s : ℝ≥0)
    (x ξ : Fin n → ℝ) (E : Set (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    (hE : MeasurableSet E) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let F := fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath s (x i) (w i) +
      ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩
    let A := {w | F w ∈ E ∧
      ∀ t : ℝ≥0, t ≤ s → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))}
    let U := fun (w : Fin n → C(ℝ≥0, ℝ)) i => x i + w i s + ξ i * (s : ℝ)
    P {w | F w ∈ E ∧ ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} =
      ∫⁻ y, P {w | ∀ t : ℝ≥0, StrictMono (fun i => y i + w i t + ξ i * (t : ℝ))}
        ∂((P.restrict A).map U) := by
  intro P F A U
  let W := Fin n → C(ℝ≥0, ℝ)
  let μ := (P.restrict A).map U
  let B (k : ℕ) : Set W := {w | ∀ t : ℝ≥0, t ≤ k →
    StrictMono (fun i => U w i + (w i (s + t) - w i s) + ξ i * (t : ℝ))}
  let D (k : ℕ) : Set ((Fin n → ℝ) × W) := {p | ∀ t : ℝ≥0, t ≤ k →
    StrictMono (fun i => p.1 i + p.2 i t + ξ i * (t : ℝ))}
  have hU : Measurable U := Measurable.of_eval fun i =>
    (((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).const_add (x i)).add_const _
  have hR (k : ℕ) : Measurable (brownianVectorPathOn (ι := Fin n) k) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.continuous_restrict (Set.Iic (k : ℝ≥0))).measurable.comp
        (measurable_pi_apply i)
  have hI (k : ℕ) : Measurable (brownianVectorIncrementPathOn (ι := Fin n) k s) :=
    measurable_brownianVectorIncrementPathOn_stopping_provider k
      (fun _ => s) (isStoppingTime_const _ _)
  -- Transfer each compact suffix test through the independent-increments product law.
  have hfinite (k : ℕ) : (P.restrict A) (B k) = (μ.prod P) (D k) := by
    let C := {p : (Fin n → ℝ) × (Fin n → C(Set.Iic (k : ℝ≥0), ℝ)) |
      ∀ t : ℝ≥0, ∀ ht : t ≤ k,
        StrictMono (fun i => p.1 i + p.2 i ⟨t, ht⟩ + ξ i * (t : ℝ))}
    have hC : MeasurableSet C := measurableSet_drift_suffix k ξ
    have h := congrArg (fun ν => ν C) (drifted_chamber_prefix_increment_restrict s k x ξ E hE)
    change ((P.restrict A).map (fun w => (U w, brownianVectorIncrementPathOn k s w))) C =
      (μ.prod (P.map (brownianVectorPathOn k))) C at h
    nth_rw 1 [← Measure.map_id (μ := μ)] at h
    rw [Measure.map_apply (hU.prodMk (hI k)) hC, Measure.map_prod_map μ P measurable_id (hR k),
      Measure.map_apply (measurable_id.prodMap (hR k)) hC] at h
    exact h
  have hD (k : ℕ) : MeasurableSet (D k) :=
    (measurableSet_drift_suffix k ξ).preimage (measurable_id.prodMap (hR k))
  have hB (k : ℕ) : MeasurableSet (B k) :=
    (measurableSet_drift_suffix k ξ).preimage (hU.prodMk (hI k))
  -- Exhaust the infinite suffix by decreasing integer-horizon events.
  have hBa : Antitone B := fun i j hij w hw t ht => hw t (ht.trans (by exact_mod_cast hij))
  have hDa : Antitone D := fun i j hij p hp t ht => hp t (ht.trans (by exact_mod_cast hij))
  have hlim : (P.restrict A) (⋂ k, B k) = (μ.prod P) (⋂ k, D k) := by
    rw [hBa.measure_iInter (fun k => (hB k).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
      hDa.measure_iInter (fun k => (hD k).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact iInf_congr hfinite
  rw [Measure.restrict_apply (MeasurableSet.iInter hB),
    Measure.prod_apply (MeasurableSet.iInter hD)] at hlim
  -- Identify both intersections by taking an integer horizon above each time.
  have hall (f : ℝ≥0 → Prop) : (∀ k : ℕ, ∀ t : ℝ≥0, t ≤ k → f t) ↔ ∀ t, f t := by
    constructor
    · intro h t
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact h k t hk
    · intro h _ t _
      exact h t
  convert hlim using 1
  · congr 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, B, A]
    rw [drifted_chamber_survival_split s x ξ w]
    change _ ↔ (∀ k : ℕ, ∀ t : ℝ≥0, t ≤ k →
      StrictMono (fun i => U w i + (w i (s + t) - w i s) + ξ i * (t : ℝ))) ∧ _
    rw [hall (fun t => StrictMono (fun i => U w i + (w i (s + t) - w i s) + ξ i * (t : ℝ)))]
    tauto
  · apply lintegral_congr
    intro y
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, D, hall]


/-- The exact compact prefix law given actual all-time strict survival, by
`drifted_chamber_prefix_suffix_mass`, `equispaced_drift_survival_mass` and
`drifted_chamber_killed_path_density`. -/
theorem equispaced_drift_conditioned_prefix_density {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : BrownianChamber n) (r : ℝ) (hr : 0 < r) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let ξ : Fin n → ℝ := fun i => r * (i : ℝ)
    let S := {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, StrictMono (fun i => x.val i + w i t + ξ i * (t : ℝ))}
    (ProbabilityTheory.cond P S).map
      (fun w i => brownianChamberPath T (x.val i) (w i) +
        ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩) =
    (brownianChamberPathsKernel n T x.val).withDensity
      ((brownianChamberSurvival T).indicator fun p =>
        ENNReal.ofReal (Real.exp (∑ i, (ξ i *
          (brownianChamberEndpoint T p i - x.val i) - ξ i ^ 2 * (T : ℝ) / 2))) *
        (ENNReal.ofReal (∏ j, ∏ i ∈ Finset.Iio j,
          (1 - Real.exp (-r * (brownianChamberEndpoint T p j - brownianChamberEndpoint T p i))))) /
        ENNReal.ofReal (∏ j, ∏ i ∈ Finset.Iio j,
          (1 - Real.exp (-r * (x.val j - x.val i))))) := by
  intro P ξ S
  let F := fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath T (x.val i) (w i) +
    ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩
  let G := fun (p : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) i =>
    p i + ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩
  let U := brownianChamberEndpoint (n := n) T
  let K := brownianChamberPathsKernel n T x.val
  let H := brownianChamberSurvival (n := n) T
  let h := fun y : Fin n → ℝ => ENNReal.ofReal
    (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (y j - y i))))
  let g := fun p => ENNReal.ofReal (Real.exp (∑ i, (ξ i *
    (U p i - x.val i) - ξ i ^ 2 * (T : ℝ) / 2)))
  have hF := measurable_drift_prefix T x.val ξ
  have hG : Measurable G := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add_const _
  have hU : Measurable U := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hH : MeasurableSet H := measurableSet_ordered_paths
  have hh : Measurable h := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_prod _ fun j _ => Finset.measurable_prod _ fun i _ =>
      measurable_const.sub (Real.continuous_exp.measurable.comp
        (((measurable_pi_apply (X := fun _ : Fin n => ℝ) j).sub (measurable_pi_apply i)).const_mul
          (-r)))
  have hg : Measurable g := by
    apply Measurable.ennreal_ofReal
    apply Real.continuous_exp.measurable.comp
    exact Finset.measurable_sum _ fun i _ =>
      ((((measurable_pi_apply i).comp hU).sub_const _).const_mul _).sub_const _
  have hP : P.map F = K.map G := by
    -- The free shifted prefix is the drift map of the free compact kernel.
    rw [show K = _ from brownianChamberPathsKernel_apply n T x.val, ← Measure.pi_map_pi]
    · rw [Measure.map_map hG]
      · rfl
      · exact (continuous_brownianChamberPaths_joint T).measurable.comp
          (measurable_const.prodMk measurable_id)
    · intro i
      exact (((continuous_brownianChamberPath_joint T).measurable.comp
        (measurable_const.prodMk measurable_id)).aemeasurable)
  change (ProbabilityTheory.cond P S).map F =
    K.withDensity (H.indicator fun p => g p * h (U p) / h x.val)
  rw [withDensity_indicator hH]
  ext E hE
  let A := F ⁻¹' (E ∩ H)
  have hA : MeasurableSet A := hF (hE.inter hH)
  -- Replace suffix survival by its gap product at each surviving endpoint.
  have hs := drifted_chamber_prefix_suffix_mass T x.val ξ E hE
  have hAeq : {w | F w ∈ E ∧ ∀ t : ℝ≥0, t ≤ T →
      StrictMono (fun i => x.val i + w i t + ξ i * (t : ℝ))} = A := by
    ext w
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_right fun _ => ⟨fun h u => h ⟨u.val, u.property.1⟩ u.property.2,
      fun h t ht => h ⟨t, t.val_nonneg, ht⟩⟩
  dsimp only at hs
  rw [hAeq] at hs
  change P (F ⁻¹' E ∩ S) = ∫⁻ y, P {w | ∀ t : ℝ≥0,
    StrictMono (fun i => y i + w i t + ξ i * (t : ℝ))} ∂((P.restrict A).map (U ∘ F)) at hs
  have hstrict : MeasurableSet {y : Fin n → ℝ | StrictMono y} :=
    measurableSet_brownian_chamber n
  have he : ∀ᵐ y ∂((P.restrict A).map (U ∘ F)), StrictMono y := by
    rw [ae_map_iff (hU.comp hF).aemeasurable hstrict]
    filter_upwards [ae_restrict_mem hA] with w hw
    exact hw.2 ⟨T, T.val_nonneg, le_rfl⟩
  have hm : P (F ⁻¹' E ∩ S) = ∫⁻ y, h y ∂((P.restrict A).map (U ∘ F)) := by
    rw [hs]
    apply lintegral_congr_ae
    filter_upwards [he] with y hy
    exact equispaced_drift_survival_mass y hy r hr
  -- Transfer the endpoint integral to the compact path and apply the drift tilt.
  have hF' : Measurable F := hF
  rw [← Measure.map_map hU hF', lintegral_map hh hU,
    ← Measure.restrict_map hF' (hE.inter hH), hP,
    ← Measure.restrict_restrict hE, drifted_chamber_killed_path_density T hT x.val ξ,
    restrict_withDensity hE, Measure.restrict_restrict hE] at hm
  change P (F ⁻¹' E ∩ S) = ∫⁻ p, (h ∘ U) p ∂((K.restrict (E ∩ H)).withDensity g) at hm
  rw [lintegral_withDensity_eq_lintegral_mul _ hg (hh.comp hU)] at hm
  -- Divide by the actual survival probability and combine the densities.
  have hmass : P S = h x.val := equispaced_drift_survival_mass x.val x.property r hr
  have hS : MeasurableSet S := measurableSet_drifted_chamber_survival x.val ξ
  rw [Measure.map_apply hF' hE, ProbabilityTheory.cond_apply hS,
    Set.inter_comm S, hm, hmass,
    withDensity_apply _ hE, Measure.restrict_restrict hE,
    ← lintegral_const_mul _ ((hg.mul (hh.comp hU)))]
  apply lintegral_congr
  intro p
  rw [div_eq_mul_inv, mul_comm (h x.val)⁻¹]
  rfl


/-- At zero time conditioning preserves the initial path Dirac, by
`equispaced_drift_survival_mass_ne_zero` and `brownianChamberDoobPathLaw_zero`. -/
theorem equispaced_drift_conditioned_prefix_zero {n : ℕ}
    (x : BrownianChamber n) (r : ℝ) (hr : 0 < r) :
    let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
    let ξ : Fin n → ℝ := fun i => r * (i : ℝ)
    let S := {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, StrictMono (fun i => x.val i + w i t + ξ i * (t : ℝ))}
    (ProbabilityTheory.cond P S).map
      (fun w i => brownianChamberPath 0 (x.val i) (w i) +
        ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩) =
      brownianChamberDoobPathLaw 0 x := by
  intro P ξ S
  -- Wiener rows start at zero almost surely, also under conditioning.
  have hzero : ∀ᵐ w ∂P, ∀ i, w i 0 = 0 := by
    rw [ae_all_iff]
    intro i
    have hi := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
    have hm : P.map (fun w => w i) = (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
      (measurePreserving_eval (μ := fun _ : Fin n =>
        (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) i).map_eq
    have hmeas : MeasurableSet {w : C(ℝ≥0, ℝ) | w 0 = 0} :=
      measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable hmeas).mp (hm.symm ▸ hi)
  have hc : ∀ᵐ w ∂ProbabilityTheory.cond P S, ∀ i, w i 0 = 0 :=
    cond_absolutelyContinuous.ae_le hzero
  -- Every compact evaluation is at zero, so the prefix equals the initial path.
  have hp : (fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath 0 (x.val i) (w i) +
      ⟨fun u => ξ i * u.val,
          continuous_const.mul continuous_subtypeVal⟩) =ᵐ[ProbabilityTheory.cond P
        S]
      fun _ i => ContinuousMap.const (Set.Icc (0 : ℝ) (0 : ℝ≥0)) (x.val i) := by
    filter_upwards [hc] with w hw
    funext i
    ext u
    have hu : u.val = 0 := le_antisymm u.property.2 u.property.1
    have ht : (⟨u.val, u.property.1⟩ : ℝ≥0) = 0 := NNReal.eq hu
    change x.val i + w i ⟨u.val, u.property.1⟩ + ξ i * u.val = x.val i
    have hv := (congrArg (fun t : ℝ≥0 => w i t) ht).trans (hw i)
    rw [hv, hu, mul_zero, add_zero, add_zero]
  let := cond_isProbabilityMeasure (equispaced_drift_survival_mass_ne_zero x.val x.property r hr)
  rw [Measure.map_congr hp, Measure.map_const, measure_univ, one_smul,
    brownianChamberDoobPathLaw_zero]

end PathLaws
