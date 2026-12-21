/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BridgeWeakLimitAvoidance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeMaximumReflection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHScalarCappedBridgeComparison
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.WeakClosedCoupling
/-! Scalar two-wall clearance for the Lean derivation adapting §6 to Corwin–Hammond Lemma 5.2, which cites Lemma 2.6. -/

@[expose] public section

open Set
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace PathLaws.DL

/-- The minimum of the two clearance infima is positive exactly when the path lies strictly between both walls. This is the strict two-wall clearance in the Lean derivation adapting §6 for Lemma 5.2, which cites Lemma 2.6. -/
theorem scalar_two_wall_clearance_pos_iff (f g p : C(Icc (0 : ℝ) 1, ℝ)) :
    0 < min (sInf (range fun t => p t - f t)) (sInf (range fun t => g t - p t)) ↔
      ∀ t, f t < p t ∧ p t < g t := by
  -- Each continuous clearance attains its infimum on the compact interval.
  have hl : IsCompact (range fun t => p t - f t) :=
    isCompact_range (p.continuous.sub f.continuous)
  have hu : IsCompact (range fun t => g t - p t) :=
    isCompact_range (g.continuous.sub p.continuous)
  constructor
  · intro h t
    have hleft : 0 < sInf (range fun t => p t - f t) := (lt_min_iff.mp h).1
    have hright : 0 < sInf (range fun t => g t - p t) := (lt_min_iff.mp h).2
    exact ⟨sub_pos.mp (hleft.trans_le (csInf_le hl.bddBelow ⟨t, rfl⟩)),
      sub_pos.mp (hright.trans_le (csInf_le hu.bddBelow ⟨t, rfl⟩))⟩
  · intro h
    apply lt_min
    · obtain ⟨t, ht⟩ := hl.sInf_mem (range_nonempty _)
      rw [← ht]
      exact sub_pos.mpr (h t).1
    · obtain ⟨t, ht⟩ := hu.sInf_mem (range_nonempty _)
      rw [← ht]
      exact sub_pos.mpr (h t).2

/-- A zero two-wall clearance forces one individual clearance to vanish. The
Lean derivation adapting §6 for Lemma 5.2 (citing Lemma 2.6) uses this boundary
inclusion to reduce to one-wall no-touch inputs. -/
theorem scalar_two_wall_clearance_eq_zero (f g p : C(Icc (0 : ℝ) 1, ℝ))
    (h : min (sInf (range fun t => p t - f t))
      (sInf (range fun t => g t - p t)) = 0) :
    sInf (range fun t => p t - f t) = 0 ∨
      sInf (range fun t => g t - p t) = 0 := by
  rcases le_total (sInf (range fun t => p t - f t))
      (sInf (range fun t => g t - p t)) with hle | hle
  · exact Or.inl (by simpa only [min_eq_left hle] using h)
  · exact Or.inr (by simpa only [min_eq_right hle] using h)

private theorem zero_inf_is_nonnegative_touch (q : C(Icc (0 : ℝ) 1, ℝ))
    (h : sInf (range q) = 0) : (∀ t, 0 ≤ q t) ∧ ∃ t, q t = 0 := by
  have hc : IsCompact (range q) := isCompact_range q.continuous
  constructor
  · intro t
    have ht := csInf_le hc.bddBelow (mem_range_self t)
    simpa only [h] using ht
  · obtain ⟨t, ht⟩ := hc.sInf_mem (range_nonempty q)
    exact ⟨t, ht.trans h⟩

/-- Zero two-wall clearance implies a nonnegative touch of at least one wall.
The Lean derivation adapting §6 for Lemma 5.2 (citing Lemma 2.6) applies the
scalar bridge no-touch input `centered_bridge_drift_no_touch`. -/
theorem scalar_two_wall_clearance_boundary (f g p : C(Icc (0 : ℝ) 1, ℝ))
    (h : min (sInf (range fun t => p t - f t))
      (sInf (range fun t => g t - p t)) = 0) :
    ((∀ t, f t ≤ p t) ∧ ∃ t, p t = f t) ∨
      ((∀ t, p t ≤ g t) ∧ ∃ t, p t = g t) := by
  rcases scalar_two_wall_clearance_eq_zero f g p h with hl | hu
  · have ht := zero_inf_is_nonnegative_touch (p - f) hl
    exact Or.inl ⟨fun t => sub_nonneg.mp (ht.1 t), by
      obtain ⟨t, ht⟩ := ht.2
      exact ⟨t, sub_eq_zero.mp ht⟩⟩
  · have ht := zero_inf_is_nonnegative_touch (g - p) hu
    exact Or.inr ⟨fun t => sub_nonneg.mp (ht.1 t), by
      obtain ⟨t, ht⟩ := ht.2
      exact ⟨t, (sub_eq_zero.mp ht).symm⟩⟩

/-- The two-wall clearance changes by at most the path distance plus the larger
wall distance. This is the uniform perturbation estimate in the Lean derivation
adapting §6 for Lemma 5.2 (citing Lemma 2.6). -/
theorem scalar_two_wall_clearance_dist_le
    (f g p f' g' p' : C(Icc (0 : ℝ) 1, ℝ)) :
    |min (sInf (range fun t => p t - f t)) (sInf (range fun t => g t - p t)) -
      min (sInf (range fun t => p' t - f' t)) (sInf (range fun t => g' t - p' t))| ≤
      dist p p' + max (dist f f') (dist g g') := by
  have hl : |sInf (range fun t => p t - f t) - sInf (range fun t => p' t - f' t)| ≤
      dist p p' + dist f f' := by
    apply abs_sInf_range_sub_le_of_forall_abs_sub_le
      (isCompact_range (p.continuous.sub f.continuous)).bddBelow
      (isCompact_range (p'.continuous.sub f'.continuous)).bddBelow
    intro t
    exact bridge_gap_dist_le f f' p p' t
  have hu : |sInf (range fun t => g t - p t) - sInf (range fun t => g' t - p' t)| ≤
      dist p p' + dist g g' := by
    apply abs_sInf_range_sub_le_of_forall_abs_sub_le
      (isCompact_range (g.continuous.sub p.continuous)).bddBelow
      (isCompact_range (g'.continuous.sub p'.continuous)).bddBelow
    intro t
    have h := bridge_gap_dist_le p p' g g' t
    simpa only [Pi.sub_apply, add_comm] using h
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (hl.trans (by gcongr; exact le_max_left _ _))
      (hu.trans (by gcongr; exact le_max_right _ _)))

/-- Under a null clearance boundary, bounded tests on strict two-wall
restrictions converge as the walls and free laws converge. This applies
`tendsto_positive_gap_integral` to the strict clearance in the Lean derivation
adapting §6 for Lemma 5.2 (citing Lemma 2.6). -/
theorem scalar_two_wall_restricted_integral_tendsto
    (f g : C(Icc (0 : ℝ) 1, ℝ)) (fs gs : ℕ → C(Icc (0 : ℝ) 1, ℝ))
    (hf : Tendsto fs atTop (𝓝 f)) (hg : Tendsto gs atTop (𝓝 g))
    (Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
    (P : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
    (hQ : Tendsto Q atTop (𝓝 P))
    (hz : (P : Measure C(Icc (0 : ℝ) 1, ℝ)) {p | min (sInf (range fun t => p t - f t))
      (sInf (range fun t => g t - p t)) = 0} = 0)
    (F : C(Icc (0 : ℝ) 1, ℝ) →ᵇ ℝ) :
    Tendsto (fun k => ∫ p in {p | ∀ t, fs k t < p t ∧ p t < gs k t},
      F p ∂(Q k : Measure _)) atTop
      (𝓝 (∫ p in {p | ∀ t, f t < p t ∧ p t < g t}, F p ∂(P : Measure _))) := by
  let gap (a b p : C(Icc (0 : ℝ) 1, ℝ)) :=
    min (sInf (range fun t => p t - a t)) (sInf (range fun t => b t - p t))
  have hcont (a b : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (gap a b) := by
    apply (show LipschitzWith 1 (gap a b) from ?_).continuous
    rw [lipschitzWith_iff_dist_le_mul]
    intro p p'
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_self, max_self, add_zero, gap] using
      scalar_two_wall_clearance_dist_le a b p a b p'
  have hclose : ∀ δ > 0, ∀ η > 0, ∃ C : Set C(Icc (0 : ℝ) 1, ℝ), MeasurableSet C ∧
      (∀ᶠ k in atTop, (Q k : Measure _) Cᶜ < ENNReal.ofReal η ∧
        ∀ p ∈ C, |gap (fs k) (gs k) p - gap f g p| < δ) := by
    intro δ hδ η hη
    refine ⟨univ, MeasurableSet.univ, ?_⟩
    filter_upwards [hf.eventually (Metric.ball_mem_nhds f hδ),
      hg.eventually (Metric.ball_mem_nhds g hδ)] with k hkf hkg
    refine ⟨by simpa using ENNReal.ofReal_pos.mpr hη, ?_⟩
    intro p _
    have h := scalar_two_wall_clearance_dist_le (fs k) (gs k) p f g p
    simp only [dist_self, zero_add] at h
    exact h.trans_lt (max_lt hkf hkg)
  have ht := (tendsto_positive_gap_integral Q P hQ (gap f g)
    (fun k => gap (fs k) (gs k)) (hcont f g) (fun k => hcont (fs k) (gs k))
    hclose hz F).2.2
  simpa only [scalar_two_wall_clearance_pos_iff, gap] using ht

private theorem scalar_conditioned_tendsto_of_restricted_integrals
    (Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
    (P : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
    (A : ℕ → Set C(Icc (0 : ℝ) 1, ℝ)) (B : Set C(Icc (0 : ℝ) 1, ℝ))
    (hp : 0 < (P : Measure _) B)
    (htest : ∀ F : C(Icc (0 : ℝ) 1, ℝ) →ᵇ ℝ,
      (∀ k, IntegrableOn F (A k) (Q k : Measure _)) ∧ IntegrableOn F B (P : Measure _) ∧
      Tendsto (fun k => ∫ p in A k, F p ∂(Q k : Measure _)) atTop
        (𝓝 (∫ p in B, F p ∂(P : Measure _)))) :
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
      (Klim : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ)),
      (∀ k, (K k : Measure _) = ProbabilityTheory.cond (Q (k + N) : Measure _) (A (k + N))) ∧
      (Klim : Measure _) = ProbabilityTheory.cond (P : Measure _) B ∧ Tendsto K atTop (𝓝 Klim) := by
  have hmass (μ : Measure C(Icc (0 : ℝ) 1, ℝ)) [IsFiniteMeasure μ] (s : Set _) :
      IntegrableOn (fun _ => (1 : ℝ)) s μ ∧ (∫ _ in s, (1 : ℝ) ∂μ) = (μ s).toReal := by
    refine ⟨(integrable_const 1).integrableOn, ?_⟩
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  -- The constant test gives convergence and eventual positivity of the acceptance masses.
  have hden := (htest (1 : C(Icc (0 : ℝ) 1, ℝ) →ᵇ ℝ)).2.2
  have hdp : 0 < ∫ _ in B, (1 : ℝ) ∂(P : Measure _) := by
    rw [(hmass _ _).2]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hev : ∀ᶠ k in atTop, 0 < (Q k : Measure _) (A k) := by
    filter_upwards [hden.eventually (eventually_gt_nhds hdp)] with k hk
    change 0 < (∫ _ in A k, (1 : ℝ) ∂(Q k : Measure _)) at hk
    rw [(hmass _ _).2] at hk
    exact pos_iff_ne_zero.mpr fun hz' => by simp [hz'] at hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let K (k : ℕ) : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨ProbabilityTheory.cond (Q (k + N) : Measure _) (A (k + N)),
      cond_isProbabilityMeasure (hN _ (Nat.le_add_left _ _)).ne'⟩
  let Klim : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨ProbabilityTheory.cond (P : Measure _) B, cond_isProbabilityMeasure hp.ne'⟩
  refine ⟨N, K, Klim, fun _ => rfl, rfl, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have hquot (μ : Measure C(Icc (0 : ℝ) 1, ℝ)) [IsFiniteMeasure μ]
      (s : Set _) (hs : 0 < μ s) :
      Integrable F (ProbabilityTheory.cond μ s) ∧ IntegrableOn F s μ ∧
      IntegrableOn (fun _ => (1 : ℝ)) s μ ∧
      (∫ p, F p ∂ProbabilityTheory.cond μ s) = (∫ p in s, F p ∂μ) / (∫ _ in s, (1 : ℝ) ∂μ) := by
    let _ := cond_isProbabilityMeasure hs.ne'
    refine ⟨F.integrable (μ := ProbabilityTheory.cond μ s),
      (F.integrable (μ := μ)).integrableOn, (hmass μ s).1, ?_⟩
    rw [ProbabilityTheory.cond, integral_smul_measure, (hmass _ _).2]
    simp [ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
  -- Normalization divides the test integrals by those same masses.
  have hc := ((htest F).2.2.div hden hdp.ne').comp (tendsto_add_atTop_nat N)
  change Tendsto (fun k => ∫ p, F p ∂ProbabilityTheory.cond (Q (k + N) : Measure _) (A (k + N)))
    atTop (𝓝 (∫ p, F p ∂ProbabilityTheory.cond (P : Measure _) B))
  have hq (k : ℕ) := hquot (Q (k + N) : Measure _) (A (k + N)) (hN _ (Nat.le_add_left _ _))
  have hl := hquot (P : Measure _) B hp
  simp_rw [fun k => (hq k).2.2.2, hl.2.2.2]
  exact hc

/-- Positive limiting acceptance normalizes the two-wall restricted laws on a
tail, conditional on a null clearance boundary. This combines
`scalar_two_wall_restricted_integral_tendsto` with the normalization in
Corwin–Hammond Definition 2.3. -/
theorem scalar_two_wall_conditioned_tendsto
    (f g : C(Icc (0 : ℝ) 1, ℝ)) (fs gs : ℕ → C(Icc (0 : ℝ) 1, ℝ))
    (hf : Tendsto fs atTop (𝓝 f)) (hg : Tendsto gs atTop (𝓝 g))
    (Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
    (P : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
    (hQ : Tendsto Q atTop (𝓝 P))
    (hz : (P : Measure C(Icc (0 : ℝ) 1, ℝ))
      {p | min (sInf (range fun t => p t - f t))
        (sInf (range fun t => g t - p t)) = 0} = 0)
    (hp : 0 < (P : Measure C(Icc (0 : ℝ) 1, ℝ)) {p | ∀ t, f t < p t ∧ p t < g t}) :
    let A := fun k => {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, fs k t < p t ∧ p t < gs k t}
    let B := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, f t < p t ∧ p t < g t}
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
      (Klim : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ)),
      (∀ k, (K k : Measure _) = ProbabilityTheory.cond (Q (k + N) : Measure _) (A (k + N))) ∧
      (Klim : Measure _) = ProbabilityTheory.cond (P : Measure _) B ∧ Tendsto K atTop (𝓝 Klim) := by
  intro A B
  apply scalar_conditioned_tendsto_of_restricted_integrals Q P A B hp
  intro F
  exact ⟨fun k => (F.integrable (μ := (Q k : Measure _))).integrableOn,
    (F.integrable (μ := (P : Measure _))).integrableOn,
    scalar_two_wall_restricted_integral_tendsto f g fs gs hf hg Q P hQ hz F⟩

private theorem measurableSet_wall_touch {J : Type*} [TopologicalSpace J] [CompactSpace J]
    (f : C(J, ℝ)) :
    MeasurableSet {p : C(J, ℝ) | (∀ t, f t ≤ p t) ∧ ∃ t, p t = f t} := by
  have hc : IsClosed {p : C(J, ℝ) | ∀ t, f t ≤ p t} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le continuous_const (continuous_eval_const t)
  convert hc.measurableSet.diff (isOpen_strict_wall f).measurableSet using 1
  ext p
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_forall, not_lt]
  exact and_congr_right fun hp => exists_congr fun t => ⟨le_of_eq, fun ht => le_antisymm ht (hp t)⟩

private noncomputable def bridgeChord (T : ℝ≥0) (a b : ℝ) :
    C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  ⟨fun t => a + (t : ℝ) / T * (b - a), by fun_prop⟩

private theorem bridge_decompose (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (w : NonnegativePath) (t : Icc (0 : ℝ) (T : ℝ)) :
    brownianBridgePath hT a b w t =
      brownianBridgePath hT 0 0 w t + bridgeChord T a b t := by
  simp only [brownianBridgePath, bridgeChord, ContinuousMap.coe_mk, sub_zero,
    add_zero, mul_zero]
  ring

private theorem bridge_lower_touch_null (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (f : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (ha : f ⟨0, le_rfl, hT.le⟩ < a) (hb : f ⟨T, hT.le, le_rfl⟩ < b) :
    (brownianBridgeLaw hT a b standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | (∀ t, f t ≤ p t) ∧ ∃ t, p t = f t} = 0 := by
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let chord := bridgeChord T a b
  let B := brownianBridgePath hT 0 0
  let drift := chord - f
  -- The affine part contributes the deterministic drift in the no-touch theorem.
  have hgap (w : NonnegativePath) (t : Icc (0 : ℝ) (T : ℝ)) :
      brownianBridgePath hT a b w t - f t = drift t + 1 * B w t := by
    rw [bridge_decompose T hT a b w t]
    change B w t + chord t - f t = chord t - f t + 1 * B w t
    ring
  have hn := centered_bridge_drift_no_touch T hT drift 1 one_pos
  change W.map (brownianBridgePath hT a b) _ = 0
  rw [Measure.map_apply (measurable_brownianBridgePath hT a b) (measurableSet_wall_touch f)]
  suffices h : ∀ᵐ w ∂W, w ∉ brownianBridgePath hT a b ⁻¹'
      {p | (∀ t, f t ≤ p t) ∧ ∃ t, p t = f t} by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h
  have hn' : ∀ᵐ w ∂W,
    ¬ ((∀ t, 0 ≤ drift t + 1 * B w t) ∧ ∃ t : Icc (0 : ℝ) (T : ℝ),
      0 < (t : ℝ) ∧ (t : ℝ) < T ∧ drift t + 1 * B w t = 0) := by
    exact ae_iff.mpr (by simpa only [not_not] using hn)
  filter_upwards [hn', standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw hw0
  rintro ⟨hle, t, ht⟩
  -- The strict endpoint clearances force a contact to occur in the interior.
  have hzero : (t : ℝ) ≠ 0 := by
    intro hz
    have he : t = ⟨0, le_rfl, hT.le⟩ := Subtype.ext hz
    rw [he, brownianBridgePath_start hT a b w hw0] at ht
    exact ha.ne ht.symm
  have hend : (t : ℝ) ≠ T := by
    intro hz
    have he : t = ⟨T, hT.le, le_rfl⟩ := Subtype.ext hz
    rw [he, brownianBridgePath_end] at ht
    exact hb.ne ht.symm
  exact hw ⟨fun u => by rw [← hgap]; exact sub_nonneg.mpr (hle u),
    t, lt_of_le_of_ne t.2.1 hzero.symm, lt_of_le_of_ne t.2.2 hend,
    (hgap w t).symm.trans (sub_eq_zero.mpr ht)⟩

private theorem bridge_negation (T : ℝ≥0) (hT : (0 : ℝ) < T) (a b : ℝ) :
    (brownianBridgeLaw hT a b standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map
      (fun p => -p) = brownianBridgeLaw hT (-a) (-b) standardWienerPathLaw := by
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let B := brownianBridgePath hT 0 0
  let X := C(Icc (0 : ℝ) (T : ℝ), ℝ)
  let chord := bridgeChord T a b
  let shift := fun p : X => p + chord
  let reflected := fun p : X => p - chord
  have hB := measurable_brownianBridgePath hT 0 0
  have hs : Measurable shift := measurable_id.add measurable_const
  have hr : Measurable reflected := measurable_id.sub measurable_const
  have hn : Measurable (fun p : X => -p) := measurable_id.neg
  have he : brownianBridgePath hT a b = shift ∘ B := by
    funext w
    ext t
    change brownianBridgePath hT a b w t = B w t + chord t
    exact bridge_decompose T hT a b w t
  have he' : brownianBridgePath hT (-a) (-b) = reflected ∘ B := by
    funext w
    ext t
    change brownianBridgePath hT (-a) (-b) w t = B w t - chord t
    rw [bridge_decompose T hT (-a) (-b) w t]
    change B w t + (-a + (t : ℝ) / T * (-b - -a)) =
      B w t - (a + (t : ℝ) / T * (b - a))
    ring
  have hneg : (W.map B).map (fun p => -p) = W.map B :=
    ch_centered_bridge_negation T hT
  -- Reflect the centered law and subtract the original endpoint chord.
  change (W.map (brownianBridgePath hT a b)).map (fun p => -p) =
    W.map (brownianBridgePath hT (-a) (-b))
  rw [he, he', ← Measure.map_map hs hB, ← Measure.map_map hr hB]
  conv_rhs => rw [← hneg, Measure.map_map hr hn]
  rw [Measure.map_map hn hs]
  congr 1
  funext p
  simp [shift, reflected, sub_eq_add_neg, add_comm]

private theorem bridge_upper_touch_null (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (g : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (ha : a < g ⟨0, le_rfl, hT.le⟩) (hb : b < g ⟨T, hT.le, le_rfl⟩) :
    (brownianBridgeLaw hT a b standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | (∀ t, p t ≤ g t) ∧ ∃ t, p t = g t} = 0 := by
  have hn := bridge_lower_touch_null T hT (-a) (-b) (-g) (neg_lt_neg ha) (neg_lt_neg hb)
  rw [← bridge_negation T hT a b, Measure.map_apply (show Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ),
    ℝ) => -p) from measurable_id.neg)
    (measurableSet_wall_touch (-g))] at hn
  simpa only [preimage_ofPred_eq, Pi.neg_apply, id_eq, ContinuousMap.neg_apply, neg_le_neg_iff,
    neg_inj] using hn

open BrownianBridgeGibbs

private theorem unit_upper_touch_null (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (g : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hag : a < g ⟨0, le_rfl, hT.le⟩) (hbg : b < g ⟨T, hT.le, le_rfl⟩) :
    let P := (brownianBridgeLaw hT a b standardWienerPathLaw :
      ProbabilityMeasure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (bridgeTimeChange hT)
    let G := bridgeTimeChange hT g
    (P : Measure C(Icc (0 : ℝ) 1, ℝ)) {p | (∀ t, p t ≤ G t) ∧ ∃ t, p t = G t} = 0 := by
  intro P G
  let B := {p : C(Icc (0 : ℝ) 1, ℝ) | (∀ t, p t ≤ G t) ∧ ∃ t, p t = G t}
  let μ := (brownianBridgeLaw hT a b standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  have hm := (continuous_bridgeTimeChange hT).measurable
  -- The clock takes the unit-time upper contact event back to physical time.
  have hmeas : MeasurableSet B := by
    simpa only [B, preimage_ofPred_eq, Pi.neg_apply, id_eq, ContinuousMap.neg_apply, neg_le_neg_iff,
      neg_inj] using
      (measurableSet_wall_touch (-G)).preimage (measurable_id.neg :
        Measurable (fun p : C(Icc (0 : ℝ) 1, ℝ) => -p))
  change μ.map (bridgeTimeChange hT) B = 0
  rw [Measure.map_apply hm hmeas]
  have he : bridgeTimeChange hT ⁻¹' B =
      {p | (∀ t, p t ≤ g t) ∧ ∃ t, p t = g t} := by
    ext p
    change ((∀ u, p (bridgeUnitTime hT u) ≤ g (bridgeUnitTime hT u)) ∧
      ∃ u, p (bridgeUnitTime hT u) = g (bridgeUnitTime hT u)) ↔ _
    simp only [mem_ofPred_eq]
    exact and_congr ((unitTime_surjective hT).forall (p := fun t => p t ≤ g t).symm)
      ((unitTime_surjective hT).exists (p := fun t => p t = g t).symm)
  rw [he]
  exact bridge_upper_touch_null T hT a b g hag hbg

private theorem unit_clearance_null (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (f g : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (haf : f ⟨0, le_rfl, hT.le⟩ < a) (hbf : f ⟨T, hT.le, le_rfl⟩ < b)
    (hag : a < g ⟨0, le_rfl, hT.le⟩) (hbg : b < g ⟨T, hT.le, le_rfl⟩) :
    let P := (brownianBridgeLaw hT a b standardWienerPathLaw :
      ProbabilityMeasure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (bridgeTimeChange hT)
    let F := bridgeTimeChange hT f
    let G := bridgeTimeChange hT g
    (P : Measure C(Icc (0 : ℝ) 1, ℝ))
      {p | min (sInf (range fun t => p t - F t)) (sInf (range fun t => G t - p t)) = 0} = 0 := by
  intro P F G
  let A := {p : C(Icc (0 : ℝ) 1, ℝ) | (∀ t, F t ≤ p t) ∧ ∃ t, p t = F t}
  let B := {p : C(Icc (0 : ℝ) 1, ℝ) | (∀ t, p t ≤ G t) ∧ ∃ t, p t = G t}
  let μ := (brownianBridgeLaw hT a b standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  have hm := (continuous_bridgeTimeChange hT).measurable
  have hA : (P : Measure _) A = 0 := by
    change μ.map (bridgeTimeChange hT) A = 0
    rw [Measure.map_apply hm (measurableSet_wall_touch F)]
    have he : bridgeTimeChange hT ⁻¹' A =
        {p | (∀ t, f t ≤ p t) ∧ ∃ t, p t = f t} := by
      ext p
      change ((∀ u, f (bridgeUnitTime hT u) ≤ p (bridgeUnitTime hT u)) ∧
        ∃ u, p (bridgeUnitTime hT u) = f (bridgeUnitTime hT u)) ↔ _
      simp only [mem_ofPred_eq]
      exact and_congr ((unitTime_surjective hT).forall (p := fun t => f t ≤ p t).symm)
        ((unitTime_surjective hT).exists (p := fun t => p t = f t).symm)
    rw [he]
    exact bridge_lower_touch_null T hT a b f haf hbf
  have hB : (P : Measure _) B = 0 := unit_upper_touch_null T hT a b g hag hbg
  -- Either zero clearance gives one of the two null contact events.
  exact measure_mono_null (fun p hp => scalar_two_wall_clearance_boundary F G p hp)
    (measure_union_null hA hB)

private theorem scalar_upper_conditioned_tendsto
    (g : C(Icc (0 : ℝ) 1, ℝ)) (gs : ℕ → C(Icc (0 : ℝ) 1, ℝ))
    (hg : Tendsto gs atTop (𝓝 g)) (Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
    (P : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ)) (hQ : Tendsto Q atTop (𝓝 P))
    (hz : (P : Measure C(Icc (0 : ℝ) 1, ℝ)) {p | (∀ t, p t ≤ g t) ∧ ∃ t, p t = g t} = 0)
    (hp : 0 < (P : Measure C(Icc (0 : ℝ) 1, ℝ)) {p | ∀ t, p t < g t}) :
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
      (Klim : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ)),
      (∀ k, (K k : Measure _) = ProbabilityTheory.cond (Q (k + N) : Measure C(Icc (0 : ℝ) 1,
        ℝ)) {p | ∀ t, p t < gs (k + N) t}) ∧
      (Klim : Measure _) = ProbabilityTheory.cond (P : Measure C(Icc (0 : ℝ) 1, ℝ)) {p | ∀ t,
        p t < g t} ∧ Tendsto K atTop (𝓝 Klim) := by
  refine scalar_conditioned_tendsto_of_restricted_integrals Q P
    (fun k => {p | ∀ t, p t < gs k t}) {p | ∀ t, p t < g t} hp ?_
  let gap (w p : C(Icc (0 : ℝ) 1, ℝ)) := sInf (range fun t => w t - p t)
  have hpos (w p : C(Icc (0 : ℝ) 1, ℝ)) : 0 < gap w p ↔ ∀ t, p t < w t := by
    have hc := isCompact_range (w.continuous.sub p.continuous)
    refine ⟨fun h t => sub_pos.mp (h.trans_le (csInf_le hc.bddBelow ⟨t, rfl⟩)), fun h => ?_⟩
    obtain ⟨t, ht⟩ := hc.sInf_mem (range_nonempty _)
    change 0 < sInf (range (⇑w - ⇑p))
    rw [← ht]
    exact sub_pos.mpr (h t)
  have hdist (w w' p p' : C(Icc (0 : ℝ) 1, ℝ)) :
      |gap w p - gap w' p'| ≤ dist p p' + dist w w' := by
    apply abs_sInf_range_sub_le_of_forall_abs_sub_le
      (isCompact_range (w.continuous.sub p.continuous)).bddBelow
      (isCompact_range (w'.continuous.sub p'.continuous)).bddBelow
    exact fun t => by simpa only [Pi.sub_apply, add_comm] using bridge_gap_dist_le p p' w w' t
  have hcont (w : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (gap w) := by
    apply (show LipschitzWith 1 (gap w) from ?_).continuous
    rw [lipschitzWith_iff_dist_le_mul]
    intro p p'
    simpa only [Real.dist_eq, dist_self, add_zero, NNReal.coe_one, one_mul] using hdist w w p p'
  have hzero : (P : Measure C(Icc (0 : ℝ) 1, ℝ)) {p | gap g p = 0} = 0 := by
    apply measure_mono_null _ hz
    intro p hp
    obtain ⟨hle, t, ht⟩ := zero_inf_is_nonnegative_touch (g - p) hp
    exact ⟨fun u => sub_nonneg.mp (hle u), t, (sub_eq_zero.mp ht).symm⟩
  -- The rounded ceiling converges uniformly, so the clearance perturbation does too.
  intro F
  have h := tendsto_positive_gap_integral Q P hQ (gap g) (fun k => gap (gs k))
    (hcont g) (fun k => hcont (gs k)) (fun δ hδ η hη => ⟨univ, MeasurableSet.univ, by
      filter_upwards [hg.eventually (Metric.ball_mem_nhds g hδ)] with k hk
      refine ⟨by simpa using ENNReal.ofReal_pos.mpr hη, fun p _ => ?_⟩
      have h := hdist (gs k) g p p
      simp only [dist_self, zero_add] at h
      exact h.trans_lt hk⟩) hzero F
  simpa only [hpos, IntegrableOn] using h

private theorem scalar_capped_unit_coupling (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (f g : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (ha : f ⟨0, le_rfl, hT.le⟩ < a ∧ a < g ⟨0, le_rfl, hT.le⟩)
    (hb : f ⟨T, hT.le, le_rfl⟩ < b ∧ b < g ⟨T, hT.le, le_rfl⟩) :
    let P := (brownianBridgeLaw hT a b standardWienerPathLaw :
      ProbabilityMeasure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (bridgeTimeChange hT)
    let F := bridgeTimeChange hT f
    let G := bridgeTimeChange hT g
    let E := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, F t < p t ∧ p t < G t}
    let D := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, p t < G t}
    0 < (P : Measure _) E →
    ∃ Q : ProbabilityMeasure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)),
      (Q.map Prod.fst : Measure _) = ProbabilityTheory.cond (P : Measure _) D ∧
      (Q.map Prod.snd : Measure _) = ProbabilityTheory.cond (P : Measure _) E ∧
      (Q : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) {z | ∀ t, z.1 t ≤ z.2 t} = 1 := by
  intro P F G E D hp
  let f₀ := f ∘ projIcc 0 (T : ℝ) hT.le
  let g₀ := g ∘ projIcc 0 (T : ℝ) hT.le
  -- The same free rounded bridge and the same rounded ceiling serve both marginals.
  obtain ⟨M, W, hW, htW⟩ := rounded_scalar_free_bridge_tendsto T hT a b
  let fs := fun k => bridgeTimeChange hT (AvoidingWalk.barrierInterpolant T hT (k + M) f₀)
  let gs := fun k => bridgeTimeChange hT (AvoidingWalk.barrierInterpolant T hT (k + M) g₀)
  have hm := tendsto_add_atTop_nat M
  have hf : Tendsto fs atTop (𝓝 F) := (rounded_scalar_wall_tendsto T hT f).comp hm
  have hg : Tendsto gs atTop (𝓝 G) := (rounded_scalar_wall_tendsto T hT g).comp hm
  have hD : 0 < (P : Measure _) D := hp.trans_le (measure_mono fun _ h t => (h t).2)
  obtain ⟨N, U, Ulim, hU, hUlim, htU⟩ := scalar_upper_conditioned_tendsto G gs hg W P htW
    (unit_upper_touch_null T hT a b g ha.2 hb.2) hD
  obtain ⟨K, V, Vlim, hV, hVlim, htV⟩ := scalar_two_wall_conditioned_tendsto F G fs gs hf hg W P htW
    (unit_clearance_null T hT a b f g ha.1 hb.1 ha.2 hb.2) hp
  -- Use the common tail for normalization and the finite capped coupling.
  have hc (k : ℕ) :
      ∃ Q : ProbabilityMeasure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)),
        Q.map Prod.fst = U (k + K) ∧ Q.map Prod.snd = V (k + N) ∧
        (Q : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) {z | ∀ t, z.1 t ≤ z.2 t} = 1 := by
    let j := (k + N) + K
    let m := j + M
    let l := AvoidingWalk.endpointSite T m 0 a
    let r := AvoidingWalk.endpointSite T m (m + 1) b
    have hVj := hV (k + N)
    have hpos : 0 < (W j : Measure C(Icc (0 : ℝ) 1, ℝ))
        {p | ∀ t, fs j t < p t ∧ p t < gs j t} := by
      refine pos_iff_ne_zero.mpr fun hz => (IsProbabilityMeasure.ne_zero (V (k + N) : Measure C(Icc
        (0 : ℝ) 1, ℝ))) ?_
      exact hVj.trans (cond_eq_zero_of_meas_eq_zero hz)
    have he : Even l := by
      simpa only [l, AvoidingWalk.endpointSite, Nat.cast_zero, sub_zero] using
        AvoidingWalk.bridgeCellSite_parity 0 (Real.sqrt (T / (m + 1))) a
    rw [hW j] at hpos
    obtain ⟨Q, h₁, h₂, ho⟩ := rounded_scalar_capped_coupling T hT m l r he f₀ g₀ hpos
    have hu : (k + K) + N = j := by dsimp [j]; omega
    have hUj := hU (k + K)
    rw [hu, hW j] at hUj
    rw [hW j] at hVj
    exact ⟨Q, Subtype.ext (h₁.trans hUj.symm), Subtype.ext (h₂.trans hVj.symm), ho⟩
  choose Q h₁ h₂ ho using hc
  have hlim₁ := (htU.comp (tendsto_add_atTop_nat K)).congr (fun k => (h₁ k).symm)
  have hlim₂ := (htV.comp (tendsto_add_atTop_nat N)).congr (fun k => (h₂ k).symm)
  -- Closedness of pointwise order preserves full mass under the coupling limit.
  obtain ⟨B, hB₁, hB₂, hBo⟩ :=
    exists_closed_coupling_of_marginal_tendsto Q Ulim Vlim hlim₁ hlim₂ _ order_closed ho
  exact ⟨B, (congrArg Subtype.val hB₁).trans hUlim,
    (congrArg Subtype.val hB₂).trans hVlim, hBo⟩

/-- The first comparison of Corwin–Hammond Lemma 5.2, citing Lemma 2.6, removes
the lower wall of a Brownian bridge under a common ceiling. This Lean derivation
adapts §6: it uses the rounded common-ceiling walk comparison, two-wall strict
clearance and boundary nullity from `centered_bridge_drift_no_touch`, then takes
the limiting ordered coupling. -/
theorem ch_scalar_bridge_remove_lower_wall {L R : ℝ} (hLR : L < R)
    (a b : ℝ) (f g : C(Icc L R, ℝ)) :
    let μ : Measure C(Icc L R, ℝ) :=
      brownianBridgeLaw hLR a b standardWienerPathLaw
    let E := {p : C(Icc L R, ℝ) | ∀ t, f t < p t ∧ p t < g t}
    let F := {p : C(Icc L R, ℝ) | ∀ t, p t < g t}
    0 < μ E →
      ∃ Q : ProbabilityMeasure (C(Icc L R, ℝ) × C(Icc L R, ℝ)),
        (Q.map Prod.fst : Measure _) = ProbabilityTheory.cond μ F ∧
        (Q.map Prod.snd : Measure _) = ProbabilityTheory.cond μ E ∧
        (Q : Measure (C(Icc L R, ℝ) × C(Icc L R, ℝ))) {z | ∀ t, z.1 t ≤ z.2 t} = 1 := by
  intro μ E F hEpos
  -- Positive acceptance and the almost-sure endpoint law give strict endpoint room.
  obtain ⟨p, hp, hpa, hpb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hEpos.ne'
    (ae_mono Measure.restrict_le_self (Provider.brownianBridgeLaw_endpoints_ae
      standardWienerPathLaw standardWienerPathLaw_isBrownian hLR a b))
  let T : ℝ≥0 := ⟨R - L, sub_nonneg.mpr hLR.le⟩
  have hT : (0 : ℝ) < T := sub_pos.mpr hLR
  let j : C(Icc (0 : ℝ) (T : ℝ), Icc L R) := ⟨fun t => ⟨L + t.val,
    by linarith only [t.2.1], by have ht : t.val ≤ R - L := t.2.2; linarith only [ht]⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  let U := bridgeTimeChange hLR
  let P := (brownianBridgeLaw hT a b standardWienerPathLaw :
    ProbabilityMeasure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (bridgeTimeChange hT)
  have hclock : j.comp (bridgeUnitTime hT) = bridgeUnitTime hLR := by
    ext t
    change L + (0 + ((R - L) - 0) * t.val) = L + (R - L) * t.val
    ring
  have hP : (P : Measure C(Icc (0 : ℝ) 1, ℝ)) = μ.map U := by
    change Measure.map (bridgeTimeChange hT) _ = Measure.map (bridgeTimeChange hLR) _
    rw [map_bridgeTimeChange_brownianBridgeLaw, map_bridgeTimeChange_brownianBridgeLaw]
    simp only [sub_zero]
    rfl
  let A := {q : C(Icc (0 : ℝ) 1, ℝ) | ∀ u, U f u < q u ∧ q u < U g u}
  let B := {q : C(Icc (0 : ℝ) 1, ℝ) | ∀ u, q u < U g u}
  have hA : U ⁻¹' A = E := by
    ext q
    exact ((unitTime_surjective hLR).forall (p := fun t => f t < q t ∧ q t < g t)).symm
  have hB : U ⁻¹' B = F := by
    ext q
    exact ((unitTime_surjective hLR).forall (p := fun t => q t < g t)).symm
  have hAm : MeasurableSet A := by
    convert ((isOpen_strict_wall (U f)).inter (isOpen_strict_ceiling (U g))).measurableSet using 1
    ext q
    exact forall_and
  have hUm := (continuous_bridgeTimeChange hLR).measurable
  have hpos : 0 < (P : Measure _) A := by rw [hP, Measure.map_apply hUm hAm, hA]; exact hEpos
  have ha : f (j ⟨0, le_rfl, hT.le⟩) < a ∧ a < g (j ⟨0, le_rfl, hT.le⟩) := by
    have h := hp (⟨L, le_rfl, hLR.le⟩ : Icc L R)
    rw [hpa] at h
    simpa only [j, ContinuousMap.coe_mk, add_zero] using h
  have hb : f (j ⟨T, hT.le, le_rfl⟩) < b ∧ b < g (j ⟨T, hT.le, le_rfl⟩) := by
    have h := hp (⟨R, hLR.le, le_rfl⟩ : Icc L R)
    rw [hpb] at h
    have hj : j ⟨T, hT.le, le_rfl⟩ = ⟨R, hLR.le, le_rfl⟩ := by
      apply Subtype.ext
      change L + (R - L) = R
      ring
    exact hj ▸ h
  -- Translation matches the durations and leaves both wall tests unchanged.
  have hf : bridgeTimeChange hT (f.comp j) = U f := by
    rw [bridgeTimeChange, ContinuousMap.comp_assoc, hclock]; rfl
  have hg : bridgeTimeChange hT (g.comp j) = U g := by
    rw [bridgeTimeChange, ContinuousMap.comp_assoc, hclock]; rfl
  have hc := scalar_capped_unit_coupling T hT a b (f.comp j) (g.comp j) ha hb
  dsimp only at hc
  rw [hf, hg] at hc
  obtain ⟨Q, h₁, h₂, ho⟩ := hc hpos
  rw [hP] at h₁ h₂
  obtain ⟨Q', hQ'₁, hQ'₂, horder⟩ := scalar_ordered_coupling_of_unit_time hLR μ A B hAm
    (isOpen_strict_ceiling (U g)).measurableSet Q h₁ h₂ ho
  exact ⟨Q', hB ▸ hQ'₁, hA ▸ hQ'₂, horder⟩
end PathLaws.DL
