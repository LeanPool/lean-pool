/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgeClockDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgePath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathFiniteEvaluations
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobHistoryDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescingBridgeFiniteLimit

/-! # Finite laws of coalesced Brownian bridges -/

@[expose] public section

namespace PathLaws.DL
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BigOperators

/-- The inverse clock and spatial scale are positive at interior bridge times,
by the inverse-clock formula in `bridgeInverseTime` (DOV SS:brownian). -/
theorem bridge_inverse_clock_pos {T u : ℝ} (hT : 0 < T) (hu : 0 < u) (huT : u < T) :
    0 < u / (T - u) ∧ 0 < (T - u) / Real.sqrt T := by
  -- Both denominators are positive on the interior of the bridge interval.
  exact ⟨div_pos hu (sub_pos.mpr huT),
    div_pos (sub_pos.mpr huT) (Real.sqrt_pos.mpr hT)⟩

/-- Positive block scaling preserves each strict chamber in both directions,
as in `map_restrict_chamber_positive_pi_scale` (DOV SS:brownian). -/
theorem strictMono_positive_block_scale_iff {m n : ℕ} (a : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (x : Fin m → Fin n → ℝ) :
    (∀ j, StrictMono (fun i => a j * x j i)) ↔ ∀ j, StrictMono (x j) := by
  -- Cancel the positive factor independently in each observation block.
  simp only [StrictMono, mul_lt_mul_iff_right₀ (ha _)]

/-- The positive finite evaluations of the zero-start entrance law have the
ambient Doob history density, by `brownianChamberEntranceContinuousLaw_history`
and `brownianChamberEntranceHistoryLaw_ambient_density` (DOV SS:brownian). -/
theorem brownianChamberEntranceZeroPath_history_density {n k : ℕ}
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha ∘
          brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q)
    (t : ℕ → ℝ≥0) (ht : ∀ j : Fin (k + 1), 0 < t j)
    (hs : StrictMono (fun j : Fin (k + 1) => t j)) :
    (P : Measure (Fin n → C(ℝ≥0, ℝ))).map (fun X (j : Fin (k + 1)) i => X i (t j)) =
      (volume.restrict {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity
        (fun z => ENNReal.ofReal
          (((∏ i : Fin n, gaussianPDFReal 0 (t 0) (z 0 i)) *
            (Matrix.vandermonde (z 0)).det *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (z 0 j - z 0 i) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ))))) *
            ∏ l : Fin k,
              ((Matrix.of fun i j : Fin n => gaussianPDFReal (z l.castSucc i)
                (t l.succ - t l.castSucc) (z l.succ j)).det *
                (Matrix.vandermonde (z l.succ)).det /
                (Matrix.vandermonde (z l.castSucc)).det))) := by
  -- Restrict the zero-start paths to positive times, retaining the window laws.
  let Q : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) :=
    ⟨(P : Measure (Fin n → C(ℝ≥0, ℝ))).map brownianChamberEntrancePositiveRestrict,
      (Measure.isProbabilityMeasure_map_iff (measurable_brownianChamberEntrancePositiveRestrict
        n).aemeasurable).2 inferInstance⟩
  have hQ (a q : ℝ≥0) (ha : 0 < a) :
      (Q : Measure _).map (brownianChamberEntranceGlobalRestrict a q ha) =
        brownianChamberEntranceWindow n a q := by
    change ((P : Measure (Fin n → C(ℝ≥0, ℝ))).map brownianChamberEntrancePositiveRestrict).map _ = _
    rw [Measure.map_map (measurable_brownianChamberEntranceGlobalRestrict a q ha)
      (measurable_brownianChamberEntrancePositiveRestrict n)]
    exact hP a q ha
  -- The accepted history law gives the literal joint density.
  have hm : Measurable (fun X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) =>
      fun (j : Fin (k + 1)) i => X i ⟨t j, ht j⟩) :=
    Measurable.of_eval fun j => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hh := brownianChamberEntranceContinuousLaw_history Q hQ t k ht hs
  change ((P : Measure (Fin n → C(ℝ≥0, ℝ))).map brownianChamberEntrancePositiveRestrict).map _
    = _ at hh
  rw [Measure.map_map hm (measurable_brownianChamberEntrancePositiveRestrict n)] at hh
  change (P : Measure (Fin n → C(ℝ≥0, ℝ))).map (fun X (j : Fin (k + 1)) i => X i (t j)) = _ at hh
  rw [hh, brownianChamberEntranceHistoryLaw_ambient_density n k t (ht 0) hs]

/-- The finite evaluations of an actual bridge law are the block-scaled finite
evaluations of its motion image, by `bridgeToMotion_inverse` (DOV SS:brownian). -/
theorem brownianCoalescedBridgePathLaw_fin_eval_map {n m : ℕ} {T : ℝ}
    (hT : 0 < T)
    (P : Measure (Fin n → C(ℝ≥0, ℝ)))
    (B : Measure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)))
    (hB : B.map (fun Y i => bridgeToMotion hT (Y i)) = P)
    (s : Fin m → Set.Icc (0 : ℝ) T) (hs : ∀ j, (s j : ℝ) < T) :
    B.map (fun Y j i => Y i (s j)) =
      (P.map (fun X j i => X i (bridgeInverseTime ⟨s j, hs j⟩))).map
        (fun x j i => ((T - s j) / Real.sqrt T) * x j i) := by
  let F := fun Y : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) => fun i => bridgeToMotion hT (Y i)
  let e := fun X : Fin n → C(ℝ≥0, ℝ) =>
    fun j i => X i (bridgeInverseTime ⟨s j, hs j⟩)
  let g := fun x : Fin m → Fin n → ℝ => fun j i => ((T - s j) / Real.sqrt T) * x j i
  -- All maps are measurable by continuity of the clock and evaluations.
  have hF : Measurable F := Measurable.of_eval fun i =>
    (continuous_bridgeToMotion hT).measurable.comp (measurable_pi_apply i)
  have he : Measurable e := Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hg : Measurable g := by dsimp [g]; fun_prop
  -- The inverse-clock identity identifies the two evaluation maps pointwise.
  have hcomp : g ∘ e ∘ F = (fun Y j i => Y i (s j)) := by
    funext Y j i
    exact (bridgeToMotion_inverse hT (Y i) (s j) (hs j)).symm
  change B.map _ = (P.map e).map g
  rw [← hB, Measure.map_map he hF, Measure.map_map hg (he.comp hF), hcomp]

/-- Positive simultaneous block scaling has the product of the inverse block
Jacobians, by `map_volume_positive_pi_scale` and `Measure.pi_map_pi`. -/
theorem map_volume_positive_block_scale {m n : ℕ} (a : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) :
    Measure.map (fun x : Fin m → Fin n → ℝ => fun j i => a j * x j i) volume =
      (∏ j, ENNReal.ofReal ((a j ^ n)⁻¹)) • volume := by
  let f (j : Fin m) (x : Fin n → ℝ) := fun i => a j * x i
  have hf (j : Fin m) : Measurable (f j) := by dsimp [f]; fun_prop
  have hmap (j : Fin m) : Measure.map (f j) volume =
      ENNReal.ofReal ((a j ^ n)⁻¹) • (volume : Measure (Fin n → ℝ)) :=
    map_volume_positive_pi_scale (a j) (ha j)
  have hσscale (j : Fin m) : SigmaFinite (ENNReal.ofReal ((a j ^ n)⁻¹) •
      (volume : Measure (Fin n → ℝ))) := by
    rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, Measure.coe_nnreal_smul]
    infer_instance
  let : ∀ j, SigmaFinite (ENNReal.ofReal ((a j ^ n)⁻¹) •
      (volume : Measure (Fin n → ℝ))) := hσscale
  have hσ (j : Fin m) : SigmaFinite (Measure.map (f j) volume) := by
    rw [hmap]
    infer_instance
  let : ∀ j, SigmaFinite (Measure.map (f j) volume) := hσ
  -- The product law of the block maps reduces the Jacobian to scalar factors.
  rw [MeasureTheory.volume_pi, Measure.pi_map_pi (fun j => (hf j).aemeasurable)]
  simp_rw [hmap]
  apply Measure.pi_eq
  intro s hs
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

/-- Positive block scaling pushes restricted chamber volume forward with the
product Jacobian, by `map_volume_positive_block_scale` and
`strictMono_positive_block_scale_iff`. -/
theorem map_restrict_chamber_positive_block_scale {m n : ℕ} (a : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) :
    Measure.map (fun x : Fin m → Fin n → ℝ => fun j i => a j * x j i)
      (volume.restrict {x | ∀ j, StrictMono (x j)}) =
      (∏ j, ENNReal.ofReal ((a j ^ n)⁻¹)) •
        volume.restrict {x | ∀ j, StrictMono (x j)} := by
  let C := {x : Fin m → Fin n → ℝ | ∀ j, StrictMono (x j)}
  let f := fun x : Fin m → Fin n → ℝ => fun j i => a j * x j i
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hC : MeasurableSet C := measurableSet_finite_ascending_observations
  -- Each positive factor preserves and reflects strict order in its block.
  have hpre : f ⁻¹' C = C := by
    ext x
    exact strictMono_positive_block_scale_iff a ha x
  -- Restrict the product-volume change of variables to the invariant chamber.
  have h := Measure.restrict_map hf hC (μ := (volume : Measure (Fin m → Fin n → ℝ)))
  rw [hpre, map_volume_positive_block_scale a ha, Measure.restrict_smul] at h
  exact h.symm

/-- The image of a chamber density under positive block scaling has the
inverse-scaled density and product Jacobian, by
`map_restrict_chamber_positive_block_scale` and `Measure.restrict_map`. -/
theorem map_withDensity_positive_block_scale {m n : ℕ} (a : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (d : (Fin m → Fin n → ℝ) → ℝ≥0∞) (hd : Measurable d) :
    Measure.map (fun x : Fin m → Fin n → ℝ => fun j i => a j * x j i)
      ((volume.restrict {x | ∀ j, StrictMono (x j)}).withDensity d) =
      (volume.restrict {x | ∀ j, StrictMono (x j)}).withDensity
        (fun z => (∏ j, ENNReal.ofReal ((a j ^ n)⁻¹)) *
          d (fun j i => z j i / a j)) := by
  let f := fun x : Fin m → Fin n → ℝ => fun j i => a j * x j i
  let g := fun z : Fin m → Fin n → ℝ => fun j i => z j i / a j
  let μ := (volume : Measure (Fin m → Fin n → ℝ)).restrict {x | ∀ j, StrictMono (x j)}
  let c := ∏ j, ENNReal.ofReal ((a j ^ n)⁻¹)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hgf : g ∘ f = id := by
    funext x j i
    dsimp [f, g]
    exact mul_div_cancel_left₀ (x j i) (ne_of_gt (ha j))
  -- Pull the density back from the inverse-scaled output coordinates.
  have hmap : (μ.withDensity d).map f = (μ.map f).withDensity (d ∘ g) := by
    have heq : d = (d ∘ g) ∘ f := by rw [Function.comp_assoc, hgf, Function.comp_id]
    conv_lhs => rw [heq]
    ext s hs
    rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
      setLIntegral_map hs (hd.comp hg) hf]
    rfl
  -- Substitute the chamber-volume Jacobian and absorb it into the density.
  change (μ.withDensity d).map f = μ.withDensity (fun z => c * d (g z))
  rw [hmap, map_restrict_chamber_positive_block_scale a ha,
    withDensity_smul_measure, ← withDensity_smul c (hd.comp hg)]
  rfl

/-- An empty family of bridge evaluations has the point mass at the unique
empty history, by `Measure.map_const` (DOV SS:brownian). -/
theorem brownianCoalescedBridgePathLaw_empty_history {n : ℕ} {T : ℝ}
    (B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)))
    (s : Fin 0 → Set.Icc (0 : ℝ) T) :
    (B : Measure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ))).map
      (fun Y j i => Y i (s j)) = Measure.dirac (fun j : Fin 0 => Fin.elim0 j) := by
  -- There are no observation coordinates, so every path gives the same history.
  have he : (fun Y : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) => fun j i => Y i (s j)) =
      (fun _ => fun j : Fin 0 => Fin.elim0 j) := by
    funext Y j
    exact Fin.elim0 j
  rw [he, Measure.map_const, measure_univ, one_smul]

/-- Interior evaluations of the inverse-clock bridge have the Gaussian chamber
history measure in `coalescing_bridge_finite_history_limit` (DOV SS:brownian).
The identification uses `coalesced_bridge_clock_finite_density`. -/
theorem brownianCoalescedBridgePathLaw_finite_history_density {n k : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha ∘
          brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q)
    (hB : (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map (fun Y i => bridgeToMotion hT (Y
      i)) = (P : Measure (Fin n → C(ℝ≥0, ℝ))))
    (u : Fin (k + 1) → ℝ≥0)
    (hu0 : ∀ j, (0 : ℝ) < u j) (hu : StrictMono u) (huT : ∀ j, u j < T) :
    let A := fun (v : ℝ≥0) (x : Fin n → ℝ) =>
      (∏ i : Fin n, gaussianPDFReal 0 v (x i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / ((v : ℝ) * ((j : ℝ) - (i : ℝ)))
    let D := (gaussianPDFReal 0 T 0) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
    (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map (fun X j i => X i ⟨u j,
      (u j).coe_nonneg, (huT j).le⟩) =
      (volume.restrict {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity (fun z
        => ENNReal.ofReal
        (A (u 0) (z 0) *
          (∏ l : Fin k, (Matrix.of fun i j : Fin n => gaussianPDFReal
            (z l.castSucc i) (u l.succ - u l.castSucc) (z l.succ j)).det) *
          A (T - u (Fin.last k)) (z (Fin.last k)) / D)) := by
  intro A D
  let U (j : ℕ) : ℝ≥0 := if hj : j < k + 1 then u ⟨j, hj⟩ else 0
  have hU (j : Fin (k + 1)) : U j = u j := dite_eq_left j.isLt
  let s (j : Fin (k + 1)) : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨u j, (u j).coe_nonneg, (huT j).le⟩
  have hs (j : Fin (k + 1)) : (s j : ℝ) < T := huT j
  let a (j : Fin (k + 1)) := ((T : ℝ) - u j) / Real.sqrt T
  let R (j : ℕ) := ((U j : ℝ) / ((T : ℝ) - U j)).toNNReal
  -- The transformed times are positive and strictly ordered, and the scales are positive.
  have ha (j : Fin (k + 1)) : 0 < a j :=
    (bridge_inverse_clock_pos hT (hu0 j) (huT j)).2
  have hR (j : Fin (k + 1)) : (R j : ℝ) = (u j : ℝ) / ((T : ℝ) - u j) := by
    dsimp only [R]
    rw [hU, Real.coe_toNNReal _ (bridge_inverse_clock_pos hT (hu0 j) (huT j)).1.le]
  have hRp (j : Fin (k + 1)) : 0 < R j := by
    change (0 : ℝ) < (R j : ℝ)
    rw [hR]
    exact (bridge_inverse_clock_pos hT (hu0 j) (huT j)).1
  have hRs : StrictMono (fun j : Fin (k + 1) => R j) := by
    intro i j hij
    change (R i : ℝ) < (R j : ℝ)
    rw [hR, hR]
    exact sub_pos.mp (bridge_motion_clock_increment (u i).coe_nonneg (hu hij) (huT j)).1
  have hclock (j : Fin (k + 1)) : bridgeInverseTime ⟨s j, hs j⟩ = R j :=
    Subtype.ext (hR j).symm
  -- Transfer the actual entrance density through simultaneous scaling.
  let V (x : Fin n → ℝ) := (Matrix.vandermonde x).det
  let H (x : Fin n → ℝ) :=
    (∏ i : Fin n, gaussianPDFReal 0 (R 0) (x i)) * V x *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / ((R 0 : ℝ) * ((j : ℝ) - (i : ℝ)))
  let K (v : ℝ≥0) (x y : Fin n → ℝ) :=
    (Matrix.of fun i j : Fin n => gaussianPDFReal (x i) v (y j)).det
  let W (x : Fin (k + 1) → Fin n → ℝ) :=
    H (x 0) * ∏ l : Fin k, K (R l.succ - R l.castSucc) (x l.castSucc) (x l.succ) *
      V (x l.succ) / V (x l.castSucc)
  have hV : Continuous V := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x : Fin n → ℝ => x i ^ (j : ℕ))
    fun_prop
  have hK (v : ℝ≥0) : Continuous (Function.uncurry (K v)) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      gaussianPDFReal (p.1 i) v (p.2 j))
    unfold gaussianPDFReal
    fun_prop
  have hH : Measurable H := by
    have hg : Measurable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 (R 0) (x i)) :=
      Finset.measurable_prod _ fun i _ =>
        (measurable_gaussianPDFReal 0 (R 0)).comp (measurable_pi_apply i)
    apply (hg.mul hV.measurable).mul
    exact Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
        ((measurable_pi_apply j).sub (measurable_pi_apply i)).div measurable_const
  have hW : Measurable (fun x => ENNReal.ofReal (W x)) := by
    apply Measurable.ennreal_ofReal
    apply (hH.comp (measurable_pi_apply 0)).mul
    apply Finset.measurable_prod
    intro l _
    have hk := (hK (R l.succ - R l.castSucc)).measurable.comp
      ((measurable_pi_apply (X := fun _ : Fin (k + 1) => Fin n → ℝ) l.castSucc).prodMk
        (measurable_pi_apply l.succ))
    exact (hk.mul (hV.measurable.comp (measurable_pi_apply l.succ))).div
      (hV.measurable.comp (measurable_pi_apply l.castSucc))
  change (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map (fun X j i => X i (s j)) = _
  rw [brownianCoalescedBridgePathLaw_fin_eval_map hT _ _ hB s hs]
  simp_rw [hclock]
  rw [brownianChamberEntranceZeroPath_history_density P hP R hRp hRs]
  change Measure.map (fun x j i => a j * x j i)
    ((volume.restrict {x | ∀ j, StrictMono (x j)}).withDensity
      (fun x => ENNReal.ofReal (W x))) = _
  rw [map_withDensity_positive_block_scale a ha _ hW]
  -- Identify densities on the chamber with the physical-time clock formula.
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_finite_ascending_observations (n := n) (k := k + 1))] with z hz
  let Z (j : ℕ) : Fin n → ℝ := if hj : j < k + 1 then z ⟨j, hj⟩ else 0
  have hZ (j : Fin (k + 1)) : Z j = z j := dite_eq_left j.isLt
  have htime (j : ℕ) (hj : j ≤ k) : 0 < (U j : ℝ) ∧ (U j : ℝ) < T := by
    rw [show U j = u ⟨j, Nat.lt_succ_of_le hj⟩ from dite_eq_left (Nat.lt_succ_of_le hj)]
    exact ⟨hu0 _, huT _⟩
  have hord (j : ℕ) (hj : j < k) : (U j : ℝ) < U (j + 1) := by
    rw [hU (⟨j, by omega⟩ : Fin (k + 1)), hU (⟨j + 1, by omega⟩ : Fin (k + 1))]
    exact hu (show (⟨j, _⟩ : Fin (k + 1)) < ⟨j + 1, _⟩ from Nat.lt_succ_self j)
  have hch (j : ℕ) (hj : j ≤ k) : StrictMono (Z j) := by
    rw [show Z j = z ⟨j, Nat.lt_succ_of_le hj⟩ from dite_eq_left (Nat.lt_succ_of_le hj)]
    exact hz _
  have h := coalesced_bridge_clock_finite_density k hT (fun j => (U j : ℝ)) Z
    htime hord hch
  dsimp only at h
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range] at h
  rw [show U 0 = u 0 from hU 0, show Z 0 = z 0 from hZ 0,
    show U k = u (Fin.last k) from hU (Fin.last k),
    show Z k = z (Fin.last k) from hZ (Fin.last k)] at h
  simp only [
    show ∀ l : Fin k, U l = u l.castSucc from fun l => hU l.castSucc,
    show ∀ l : Fin k, U (l + 1) = u l.succ from fun l => hU l.succ,
    show ∀ l : Fin k, Z l = z l.castSucc from fun l => hZ l.castSucc,
    show ∀ l : Fin k, Z (l + 1) = z l.succ from fun l => hZ l.succ] at h
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => inv_nonneg.mpr (pow_nonneg (ha j).le _)),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => inv_nonneg.mpr (pow_nonneg (ha j).le _))]
  congr 1
  -- Assign the first Jacobian to the entrance and each remaining one to its transition.
  let x (j : Fin (k + 1)) (i : Fin n) := z j i / a j
  let J (j : Fin (k + 1)) := (a j ^ n)⁻¹
  let Q (l : Fin k) := K (R l.succ - R l.castSucc) (x l.castSucc) (x l.succ) *
    V (x l.succ) / V (x l.castSucc)
  change (∏ j, J j) * (H (x 0) * ∏ l, Q l) = _
  rw [Fin.prod_univ_succ]
  calc
    _ = (H (x 0) * J 0) * ∏ l, J l.succ * Q l := by
      rw [Finset.prod_mul_distrib]
      ac_rfl
    _ = _ := by
      have hgap (l : Fin k) :
          ((u l.succ : ℝ) - u l.castSucc).toNNReal = u l.succ - u l.castSucc := by
        rw [← NNReal.coe_sub (hu (Fin.castSucc_lt_succ (i := l))).le, Real.toNNReal_coe]
      have hRgap (l : Fin k) :
          ((u l.succ : ℝ) / (T - u l.succ) -
            (u l.castSucc : ℝ) / (T - u l.castSucc)).toNNReal = R l.succ - R l.castSucc := by
        have he := bridge_motion_clock_increment_toNNReal (u l.castSucc).coe_nonneg
          (hu (Fin.castSucc_lt_succ (i := l))) (huT l.succ)
        have hRsuc : ((u l.succ : ℝ) / (T - u l.succ)).toNNReal = R l.succ := by
          rw [← hR l.succ, Real.toNNReal_coe]
        have hRprev : ((u l.castSucc : ℝ) / (T - u l.castSucc)).toNNReal = R l.castSucc := by
          rw [← hR l.castSucc, Real.toNNReal_coe]
        calc
          _ = ((u l.succ : ℝ) / (T - u l.succ)).toNNReal -
              ((u l.castSucc : ℝ) / (T - u l.castSucc)).toNNReal := he.symm
          _ = _ := by rw [hRsuc, hRprev]
      have hRzero : (R 0 : ℝ) = (u 0 : ℝ) / (T - u 0) := hR 0
      simp only [hgap, hRgap, ← hRzero, ← NNReal.coe_sub (huT (Fin.last k)).le,
        Real.toNNReal_coe] at h
      dsimp only [A, D]
      rw [← h]
      congr 1
      apply Finset.prod_congr rfl
      intro l _
      simp only [J, Q, K, V, x, a, div_eq_mul_inv]
      ac_rfl

/-- The finite observation laws of the positive-spacing ordered bridges converge
uniformly on measurable events to those of the continuous inverse-clock bridge,
by `coalescing_bridge_finite_history_limit` (DOV SS:brownian). -/
theorem brownianCoalescedBridgePathLaw_finite_history_limit {n k : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha ∘
          brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q)
    (hB : (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map (fun Y i => bridgeToMotion hT (Y
      i)) = (P : Measure (Fin n → C(ℝ≥0, ℝ))))
    (u : Fin (k + 1) → ℝ≥0)
    (hu0 : ∀ j, (0 : ℝ) < u j) (hu : StrictMono u) (huT : ∀ j, u j < T) :
    let K := fun z : Fin (k + 1) → Fin n → ℝ =>
      ∏ l : Fin k, (Matrix.of fun i j : Fin n => gaussianPDFReal
        (z l.castSucc i) (u l.succ - u l.castSucc) (z l.succ j)).det
    let a := fun (ε : ℝ) (i : Fin n) => ε * (i : ℝ)
    let V := fun ε => (Matrix.vandermonde (a ε)).det
    let D := fun ε =>
      (Matrix.of fun i j : Fin n => gaussianPDFReal (a ε i) T (a ε j)).det / V ε ^ 2
    let A := fun (v : ℝ≥0) (x : Fin n → ℝ) =>
      (∏ i : Fin n, gaussianPDFReal 0 v (x i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / ((v : ℝ) * ((j : ℝ) - (i : ℝ)))
    let N := (gaussianPDFReal 0 T 0) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
    let F := fun ε z =>
      (((Matrix.of fun i j : Fin n => gaussianPDFReal (a ε i) (u 0) (z 0 j)).det / V ε) *
        K z * ((Matrix.of fun i j : Fin n =>
          gaussianPDFReal (z (Fin.last k) i) (T - u (Fin.last k)) (a ε j)).det / V ε)) / D ε
    let G := fun z => A (u 0) (z 0) * K z * A (T - u (Fin.last k)) (z (Fin.last k)) / N
    let eval := fun (X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) j i =>
      X i ⟨u j, (u j).coe_nonneg, (huT j).le⟩
    (∀ᶠ ε in 𝓝[>] 0, Integrable (fun z => |F ε z - G z|)) ∧
    Tendsto (fun ε => ∫ z, |F ε z - G z|) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ (hε : 0 < ε) (E : Set (Fin (k + 1) → Fin n → ℝ)), MeasurableSet E →
      |(((orderedBrownianBridgeKernel T hT (a ε) ⟨a ε, strictMono_spaced_start hε⟩).map
        eval) E).toReal - (((B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map eval)
          E).toReal| ≤ ∫ z, |F ε z - G z| := by
  intro K a V D A N F G eval
  -- Substitute the actual bridge evaluation law into the uniform Gaussian estimate.
  have hLaw := brownianCoalescedBridgePathLaw_finite_history_density T hT P B hP hB u hu0 hu huT
  change (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map eval =
    (volume.restrict {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity
      (fun z => ENNReal.ofReal (G z)) at hLaw
  rw [hLaw]
  exact (coalescing_bridge_finite_history_limit (n := n) T hT u hu0 hu huT).2

end PathLaws.DL

end
