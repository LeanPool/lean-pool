/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeSurvivalContinuityAux

/-! # Continuity of avoiding bridge laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- A continuous positive gap on the normalized window has a uniform positive
margin, as used in Corwin–Hammond, Lemma 2.5 and equation (58). -/
theorem normalized_window_positive_margin
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (h : ∀ u, 0 < g u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, ε ≤ g u := by
  -- Compactness supplies a point attaining the minimum of the gap.
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn
    (⟨⟨0, by norm_num⟩, Set.mem_univ _⟩) g.continuous.continuousOn
  exact ⟨g u, h u, fun v => hu (Set.mem_univ v)⟩

/-- A uniformly convergent sequence preserves the strict sign of a compact gap
when the limiting gap is either positive everywhere or negative somewhere, as
in Corwin–Hammond, Lemma 2.5 and equation (58). -/
theorem normalized_window_gap_eventually {ι : Type*} (l : Filter ι)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (gs : ι → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hg : Filter.Tendsto gs l (nhds g))
    (hgood : (∀ u, 0 < g u) ∨ ∃ u, g u < 0) :
    ∀ᶠ k in l, (∀ u, 0 < gs k u) ↔ (∀ u, 0 < g u) := by
  classical
  rcases hgood with hpos | ⟨u, hneg⟩
  · -- A uniform perturbation smaller than the minimum preserves positivity.
    obtain ⟨ε, hε, hm⟩ := normalized_window_positive_margin g hpos
    have he : ∀ᶠ k in l, dist (gs k) g < ε :=
      hg.eventually (Metric.ball_mem_nhds g hε)
    filter_upwards [he] with k hk
    constructor
    · intro _; exact hpos
    · intro _ t
      have hd := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t :
        dist (gs k t) (g t) ≤ dist (gs k) g) hk
      rw [Real.dist_eq] at hd
      have ha := abs_lt.mp hd
      have ht := hm t
      linarith
  · -- A negative value persists at the same time under uniform convergence.
    have he : ∀ᶠ k in l, dist (gs k) g < -g u :=
      hg.eventually (Metric.ball_mem_nhds g (neg_pos.mpr hneg))
    filter_upwards [he] with k hk
    have hd := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist u :
      dist (gs k u) (g u) ≤ dist (gs k) g) hk
    rw [Real.dist_eq] at hd
    have ha := abs_lt.mp hd
    have hn : gs k u < 0 := by linarith
    constructor
    · intro h; exact (not_lt_of_ge hn.le (h u)).elim
    · intro h; exact (not_lt_of_ge hneg.le (h u)).elim

/-- Each coordinate in the independent Wiener product avoids nonnegative
interior contact with a deterministic continuous barrier, by
`centered_bridge_drift_no_touch` and `measurePreserving_eval`
(Corwin–Hammond, Corollary 2.9). -/
theorem ae_centered_bridge_product_drift_no_touch {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (f : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ i : Fin n, ¬ ((∀ u, 0 ≤ f i u + c * brownianBridgePath hT 0 0 (w i) u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f i u + c * brownianBridgePath hT 0 0 (w i) u = 0) := by
  -- Pull each scalar null event back through its measure-preserving coordinate.
  apply ae_all_iff.mpr
  intro i
  have hn : ∀ᵐ w ∂(standardWienerPathLaw : Measure NonnegativePath), ¬
      ((∀ u, 0 ≤ f i u + c * brownianBridgePath hT 0 0 w u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f i u + c * brownianBridgePath hT 0 0 w u = 0) := by
    apply ae_iff.mpr
    simpa only [not_not] using centered_bridge_drift_no_touch T hT (f i) c hc
  exact (measurePreserving_eval (fun _ : Fin n =>
    (standardWienerPathLaw : Measure NonnegativePath)) i).quasiMeasurePreserving.ae hn

/-- Two independent centered bridges with a common positive scale cannot have
nonnegative interior contact with deterministic drift. This is the scaled form
of `centered_bridge_pair_drift_no_touch` (Corwin–Hammond, Corollary 2.9). -/
theorem ae_scaled_centered_bridge_pair_drift_no_touch (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (f : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂(standardWienerPathLaw : Measure NonnegativePath).prod standardWienerPathLaw,
      ¬ ((∀ u, 0 ≤ f u + c * brownianBridgePath hT 0 0 w.2 u -
          c * brownianBridgePath hT 0 0 w.1 u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f u + c * brownianBridgePath hT 0 0 w.2 u -
            c * brownianBridgePath hT 0 0 w.1 u = 0) := by
  let W : Measure NonnegativePath := standardWienerPathLaw
  let B := brownianBridgePath hT 0 0
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let d : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := c⁻¹ • f
  have hn : ∀ᵐ p ∂μ.prod μ, ¬ ((∀ u, 0 ≤ d u + p.2 u - p.1 u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
        d u + p.2 u - p.1 u = 0) := by
    apply ae_iff.mpr
    simpa only [not_not] using centered_bridge_pair_drift_no_touch T hT d
  -- The paired centered bridge sampler pushes the two Wiener laws to μ × μ.
  have hB : Measurable B := measurable_brownianBridgePath hT 0 0
  have hm : MeasurePreserving (fun w : NonnegativePath × NonnegativePath => (B w.1, B w.2))
      (W.prod W) (μ.prod μ) := by
    refine ⟨hB.prodMap hB, ?_⟩
    change (W.prod W).map (Prod.map B B) = (W.map B).prod (W.map B)
    exact (Measure.map_prod_map W W hB hB).symm
  have hp := hm.quasiMeasurePreserving.ae hn
  -- Dividing the drift by the positive common scale preserves signs and zeros.
  filter_upwards [hp] with w hw
  intro h
  apply hw
  have he (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      f u + c * B w.2 u - c * B w.1 u = c * (d u + B w.2 u - B w.1 u) := by
    dsimp [d]
    field_simp [ne_of_gt hc]
  constructor
  · intro u
    have hh := h.1 u
    rw [he] at hh
    exact nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using hh) hc
  · obtain ⟨u, hu0, huT, hz⟩ := h.2
    rw [he] at hz
    exact ⟨u, hu0, huT, (mul_eq_zero.mp hz).resolve_left (ne_of_gt hc)⟩

/-- Every distinct pair of independent Wiener coordinates avoids scaled
nonnegative interior contact, by `wiener_product_pair_law` and
`ae_scaled_centered_bridge_pair_drift_no_touch` (Corwin–Hammond,
Corollary 2.9). -/
theorem ae_scaled_centered_bridge_product_pair_no_touch {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T)
    (f : Fin n → Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ i j : Fin n, i ≠ j → ¬
        ((∀ u, 0 ≤ f i j u + c * brownianBridgePath hT 0 0 (w j) u -
            c * brownianBridgePath hT 0 0 (w i) u) ∧
          ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
            f i j u + c * brownianBridgePath hT 0 0 (w j) u -
              c * brownianBridgePath hT 0 0 (w i) u = 0) := by
  -- Pull each pair event back along its measure-preserving projection.
  have hp (i j : Fin n) (hij : i ≠ j) :
      ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
        (standardWienerPathLaw : Measure NonnegativePath)), ¬
        ((∀ u, 0 ≤ f i j u + c * brownianBridgePath hT 0 0 (w j) u -
            c * brownianBridgePath hT 0 0 (w i) u) ∧
          ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
            f i j u + c * brownianBridgePath hT 0 0 (w j) u -
              c * brownianBridgePath hT 0 0 (w i) u = 0) := by
    have hm : MeasurePreserving (fun w : Fin n → NonnegativePath => (w i, w j))
        (Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))
        ((standardWienerPathLaw : Measure NonnegativePath).prod standardWienerPathLaw) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),
        wiener_product_pair_law i j hij⟩
    exact hm.quasiMeasurePreserving.ae
      (ae_scaled_centered_bridge_pair_drift_no_touch T hT (f i j) c hc)
  -- There are only finitely many coordinate pairs.
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i ≠ j
  · exact (hp i j hij).mono fun _ h _ => h
  · exact Filter.Eventually.of_forall fun _ h => (hij h).elim

/-- A normalized bridge path is an affine endpoint interpolant plus a scaled
canonical centered unit bridge, as in Corwin–Hammond, Lemma 2.5. -/
noncomputable def normalizedBridgePath (x y c : ℝ) (w : NonnegativePath) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ContinuousMap.const _ x + (y - x) •
    (⟨fun u => (u : ℝ), continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) +
      c • (show C(Set.Icc (0 : ℝ) 1, ℝ) from by
        simpa only [NNReal.coe_zero, NNReal.coe_one] using
          brownianBridgePath (by norm_num : (0 : ℝ) < (1 : ℝ)) 0 0 w)

/-- For each Wiener sample the normalized bridge path varies continuously in
its endpoints and scale, by continuity of the operations in
`normalizedBridgePath` (Corwin–Hammond, Lemma 2.5). -/
theorem continuous_normalizedBridgePath (w : NonnegativePath) :
    Continuous (fun p : ℝ × ℝ × ℝ => normalizedBridgePath p.1 p.2.1 p.2.2 w) := by
  -- The affine interpolant and centered path are continuous-map combinations.
  unfold normalizedBridgePath
  fun_prop

/-- Endpoint and scale convergence gives uniform path convergence in the
normalized coupling, by `continuous_normalizedBridgePath`
(Corwin–Hammond, Lemma 2.5). -/
theorem tendsto_normalizedBridgePath {ι : Type*} (l : Filter ι)
    (x y c : ι → ℝ) (x₀ y₀ c₀ : ℝ) (w : NonnegativePath)
    (hx : Filter.Tendsto x l (nhds x₀)) (hy : Filter.Tendsto y l (nhds y₀))
    (hc : Filter.Tendsto c l (nhds c₀)) :
    Filter.Tendsto (fun k => normalizedBridgePath (x k) (y k) (c k) w) l
      (nhds (normalizedBridgePath x₀ y₀ c₀ w)) := by
  -- Package the convergent parameters and apply the continuous path map.
  exact (continuous_normalizedBridgePath w).continuousAt.tendsto.comp
    (hx.prodMk_nhds (hy.prodMk_nhds hc))

/-- A finite family of convergent normalized gaps has an eventually unchanged
joint strict-order event whenever every limiting gap is strictly positive
throughout or negative somewhere. This combines
`normalized_window_gap_eventually` for the finite constraints of
Corwin–Hammond, Lemma 2.5. -/
theorem normalized_window_finite_gaps_eventually {n : ℕ} {ι : Type*}
    (l : Filter ι) (g : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ))
    (gs : ι → Fin n → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hg : ∀ i, Filter.Tendsto (fun k => gs k i) l (nhds (g i)))
    (hgood : ∀ i, (∀ u, 0 < g i u) ∨ ∃ u, g i u < 0) :
    ∀ᶠ k in l, (∀ i u, 0 < gs k i u) ↔ (∀ i u, 0 < g i u) := by
  -- Intersect the finitely many eventual sign equivalences.
  have he : ∀ᶠ k in l, ∀ i, (∀ u, 0 < gs k i u) ↔ (∀ u, 0 < g i u) := by
    apply Filter.eventually_all.mpr
    intro i
    exact normalized_window_gap_eventually l (g i) (fun k => gs k i) (hg i) (hgood i)
  filter_upwards [he] with k hk
  constructor
  · intro h i
    exact (hk i).mp (h i)
  · intro h i
    exact (hk i).mpr (h i)

/-- Strictly positive endpoints turn the exclusion of nonnegative interior
contact into the positive-or-negative gap dichotomy used in
`normalized_window_gap_eventually` (Corwin–Hammond, Lemma 2.5). -/
theorem normalized_window_gap_dichotomy
    (g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : 0 < g ⟨0, by norm_num⟩) (h1 : 0 < g ⟨1, by norm_num⟩)
    (hn : ¬ ((∀ u, 0 ≤ g u) ∧ ∃ u : Set.Icc (0 : ℝ) 1,
      0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ g u = 0)) :
    (∀ u, 0 < g u) ∨ ∃ u, g u < 0 := by
  classical
  by_cases h : ∀ u, 0 ≤ g u
  · -- Any zero in a nonnegative gap must lie in the interior.
    left
    intro u
    apply lt_of_le_of_ne (h u)
    intro hz
    have hu0 : 0 < (u : ℝ) := by
      by_contra hh
      have he : u = ⟨0, by norm_num⟩ := Subtype.ext (le_antisymm (le_of_not_gt hh) u.2.1)
      rw [he] at hz
      exact (ne_of_gt h0) hz.symm
    have hu1 : (u : ℝ) < 1 := by
      by_contra hh
      have he : u = ⟨1, by norm_num⟩ := Subtype.ext (le_antisymm u.2.2 (le_of_not_gt hh))
      rw [he] at hz
      exact (ne_of_gt h1) hz.symm
    exact hn ⟨h, u, hu0, hu1, hz.symm⟩
  · -- Failure of nonnegativity supplies a strict negative witness.
    push Not at h
    exact Or.inr h

/-- The normalized affine bridge starts at its prescribed endpoint when the
Wiener sample starts at zero, by `brownianBridgePath_start` (Corwin–Hammond,
Lemma 2.5). -/
theorem normalizedBridgePath_start (x y c : ℝ) (w : NonnegativePath) (hw : w 0 = 0) :
    normalizedBridgePath x y c w ⟨0, by norm_num⟩ = x := by
  -- The centered unit bridge vanishes at the initial time.
  have hz := brownianBridgePath_start (by norm_num : (0 : ℝ) < 1) 0 0 w hw
  change x + (y - x) * 0 + c * (brownianBridgePath
    (by norm_num : (0 : ℝ) < 1) 0 0 w) ⟨0, by norm_num⟩ = x
  rw [hz]
  ring

/-- The normalized affine bridge ends at its prescribed endpoint, by
`brownianBridgePath_end` (Corwin–Hammond, Lemma 2.5). -/
theorem normalizedBridgePath_end (x y c : ℝ) (w : NonnegativePath) :
    normalizedBridgePath x y c w ⟨1, by norm_num⟩ = y := by
  -- The centered unit bridge vanishes at the terminal time.
  have hz := brownianBridgePath_end (by norm_num : (0 : ℝ) < 1) 0 0 w
  change x + (y - x) * 1 + c * (brownianBridgePath
    (by norm_num : (0 : ℝ) < 1) 0 0 w) ⟨1, by norm_num⟩ = y
  rw [hz]
  ring

/-- Independent normalized bridges have, simultaneously for every ordered row
pair and every row against the lower barrier, either a positive gap throughout
or a negative value. This combines the product no-touch results and
`normalized_window_gap_dichotomy`, as in Corwin–Hammond, Lemma 2.5. -/
theorem ae_normalizedBridge_gaps_dichotomy {n : ℕ} (x y : Fin n → ℝ)
    (barrier : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ) (hc : 0 < c)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxbarrier : ∀ i, barrier ⟨0, by norm_num⟩ < x i)
    (hybarrier : ∀ i, barrier ⟨1, by norm_num⟩ < y i) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      (∀ i, (∀ u, barrier u < normalizedBridgePath (x i) (y i) c (w i) u) ∨
        ∃ u, normalizedBridgePath (x i) (y i) c (w i) u < barrier u) ∧
      (∀ i j, i < j →
        (∀ u, normalizedBridgePath (x i) (y i) c (w i) u <
          normalizedBridgePath (x j) (y j) c (w j) u) ∨
        ∃ u, normalizedBridgePath (x j) (y j) c (w j) u <
          normalizedBridgePath (x i) (y i) c (w i) u) := by
  let T : ℝ≥0 := ⟨1, by norm_num⟩
  have hT : (0 : ℝ) < T := by change (0 : ℝ) < 1; norm_num
  let a (i : Fin n) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u => x i + (y i - x i) * (u : ℝ), by fun_prop⟩
  let f : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun i => a i - barrier
  let d : Fin n → Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun i j => a j - a i
  -- Both types of interior contact are null on the common product space.
  have hb := ae_centered_bridge_product_drift_no_touch T hT f c hc
  have hp := ae_scaled_centered_bridge_product_pair_no_touch T hT d c hc
  have hz : ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)), ∀ i, w i 0 = 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)) i).quasiMeasurePreserving.ae
      standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  filter_upwards [hb, hp, hz] with w hbar hpair hw
  constructor
  · intro i
    let g := normalizedBridgePath (x i) (y i) c (w i) - barrier
    have h0 : 0 < g ⟨0, by norm_num⟩ := by
      change 0 < normalizedBridgePath (x i) (y i) c (w i) ⟨0, by norm_num⟩ - _
      rw [normalizedBridgePath_start _ _ _ _ (hw i)]
      exact sub_pos.mpr (hxbarrier i)
    have h1 : 0 < g ⟨1, by norm_num⟩ := by
      change 0 < normalizedBridgePath (x i) (y i) c (w i) ⟨1, by norm_num⟩ - _
      rw [normalizedBridgePath_end]
      exact sub_pos.mpr (hybarrier i)
    have hn : ¬ ((∀ u, 0 ≤ g u) ∧ ∃ u : Set.Icc (0 : ℝ) 1,
        0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ g u = 0) := by
      have he (u : Set.Icc (0 : ℝ) 1) :
          f i u + c * brownianBridgePath hT 0 0 (w i) u = g u := by
        change (x i + (y i - x i) * (u : ℝ) - barrier u) +
          c * brownianBridgePath hT 0 0 (w i) u =
          (x i + (y i - x i) * (u : ℝ) +
            c * brownianBridgePath hT 0 0 (w i) u) - barrier u
        ring
      rintro ⟨ha, u, hu0, hu1, hu⟩
      apply hbar i
      exact ⟨fun t => (he t).symm ▸ ha t, u, hu0, hu1, by rw [he]; exact hu⟩
    -- Strict endpoints and no contact yield the barrier gap dichotomy.
    simpa only [g, ContinuousMap.sub_apply, sub_pos, sub_neg] using
      normalized_window_gap_dichotomy g h0 h1 hn
  · intro i j hij
    let g := normalizedBridgePath (x j) (y j) c (w j) -
      normalizedBridgePath (x i) (y i) c (w i)
    have h0 : 0 < g ⟨0, by norm_num⟩ := by
      change 0 < normalizedBridgePath (x j) (y j) c (w j) ⟨0, by norm_num⟩ - _
      rw [normalizedBridgePath_start _ _ _ _ (hw j), normalizedBridgePath_start _ _ _ _ (hw i)]
      exact sub_pos.mpr (hx hij)
    have h1 : 0 < g ⟨1, by norm_num⟩ := by
      change 0 < normalizedBridgePath (x j) (y j) c (w j) ⟨1, by norm_num⟩ - _
      rw [normalizedBridgePath_end, normalizedBridgePath_end]
      exact sub_pos.mpr (hy hij)
    have hn : ¬ ((∀ u, 0 ≤ g u) ∧ ∃ u : Set.Icc (0 : ℝ) 1,
        0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ g u = 0) := by
      have he (u : Set.Icc (0 : ℝ) 1) :
          d i j u + c * brownianBridgePath hT 0 0 (w j) u -
            c * brownianBridgePath hT 0 0 (w i) u = g u := by
        change (x j + (y j - x j) * (u : ℝ) -
          (x i + (y i - x i) * (u : ℝ))) +
          c * brownianBridgePath hT 0 0 (w j) u -
          c * brownianBridgePath hT 0 0 (w i) u =
          (x j + (y j - x j) * (u : ℝ) +
            c * brownianBridgePath hT 0 0 (w j) u) -
          (x i + (y i - x i) * (u : ℝ) +
            c * brownianBridgePath hT 0 0 (w i) u)
        ring
      rintro ⟨ha, u, hu0, hu1, hu⟩
      apply hpair i j (ne_of_lt hij)
      exact ⟨fun t => (he t).symm ▸ ha t, u, hu0, hu1, by rw [he]; exact hu⟩
    -- Apply the same argument to each pairwise gap.
    simpa only [g, ContinuousMap.sub_apply, sub_pos, sub_neg] using
      normalized_window_gap_dichotomy g h0 h1 hn

/-- Along convergent endpoint vectors, scales, and lower barriers, the strict
avoiding event for the common normalized Wiener coupling is eventually stable
almost surely. This combines `ae_normalizedBridge_gaps_dichotomy` and
`normalized_window_gap_eventually` (Corwin–Hammond, Lemma 2.5). -/
theorem ae_normalizedBridge_avoiding_eventually {n : ℕ} {ι : Type*} (l : Filter ι)
    (x y : Fin n → ℝ) (barrier : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ)
    (xs ys : ι → Fin n → ℝ) (bs : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (cs : ι → ℝ)
    (hx : Filter.Tendsto xs l (nhds x)) (hy : Filter.Tendsto ys l (nhds y))
    (hb : Filter.Tendsto bs l (nhds barrier)) (hc : Filter.Tendsto cs l (nhds c))
    (hcpos : 0 < c) (hxo : StrictMono x) (hyo : StrictMono y)
    (hxb : ∀ i, barrier ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, barrier ⟨1, by norm_num⟩ < y i) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ᶠ k in l,
        ((∀ i u, bs k u < normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u) ∧
          ∀ u i j, i < j → normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u <
            normalizedBridgePath (xs k j) (ys k j) (cs k) (w j) u) ↔
        ((∀ i u, barrier u < normalizedBridgePath (x i) (y i) c (w i) u) ∧
          ∀ u i j, i < j → normalizedBridgePath (x i) (y i) c (w i) u <
            normalizedBridgePath (x j) (y j) c (w j) u) := by
  -- The no-touch dichotomy holds simultaneously for all constraints.
  filter_upwards [ae_normalizedBridge_gaps_dichotomy x y barrier c hcpos hxo hyo hxb hyb]
    with w hw
  have hp (i : Fin n) : Filter.Tendsto
      (fun k => normalizedBridgePath (xs k i) (ys k i) (cs k) (w i)) l
      (nhds (normalizedBridgePath (x i) (y i) c (w i))) :=
    tendsto_normalizedBridgePath l (fun k => xs k i) (fun k => ys k i) cs
      (x i) (y i) c (w i) ((continuous_apply i).continuousAt.tendsto.comp hx)
      ((continuous_apply i).continuousAt.tendsto.comp hy) hc
  -- Uniformly convergent barrier gaps retain their strict-order status.
  have hbar : ∀ᶠ k in l, ∀ i,
      (∀ u, bs k u < normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u) ↔
      (∀ u, barrier u < normalizedBridgePath (x i) (y i) c (w i) u) := by
    apply Filter.eventually_all.mpr
    intro i
    have hd : (∀ u, 0 < (normalizedBridgePath (x i) (y i) c (w i) - barrier) u) ∨
        ∃ u, (normalizedBridgePath (x i) (y i) c (w i) - barrier) u < 0 := by
      simpa only [ContinuousMap.sub_apply, sub_pos, sub_neg] using hw.1 i
    have he := normalized_window_gap_eventually l _
      (fun k => normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) - bs k)
      ((hp i).sub hb) hd
    simpa only [ContinuousMap.sub_apply, sub_pos] using he
  -- The same applies to each pair of rows; only finitely many pairs occur.
  have hpair : ∀ᶠ k in l, ∀ i j, i < j →
      ((∀ u, normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u <
        normalizedBridgePath (xs k j) (ys k j) (cs k) (w j) u) ↔
       (∀ u, normalizedBridgePath (x i) (y i) c (w i) u <
        normalizedBridgePath (x j) (y j) c (w j) u)) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have hd : (∀ u, 0 < (normalizedBridgePath (x j) (y j) c (w j) -
          normalizedBridgePath (x i) (y i) c (w i)) u) ∨
          ∃ u, (normalizedBridgePath (x j) (y j) c (w j) -
            normalizedBridgePath (x i) (y i) c (w i)) u < 0 := by
        simpa only [ContinuousMap.sub_apply, sub_pos, sub_neg] using hw.2 i j hij
      have he := normalized_window_gap_eventually l _
        (fun k => normalizedBridgePath (xs k j) (ys k j) (cs k) (w j) -
          normalizedBridgePath (xs k i) (ys k i) (cs k) (w i)) ((hp j).sub (hp i)) hd
      exact he.mono fun _ h _ => by simpa only [ContinuousMap.sub_apply, sub_pos] using h
    · exact Filter.Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [hbar, hpair] with k hbar hpair
  constructor <;> rintro ⟨hb', hp'⟩ <;> constructor
  · intro i; exact (hbar i).mp (hb' i)
  · intro u i j hij; exact (hpair i j hij).mp (fun t => hp' t i j hij) u
  · intro i; exact (hbar i).mpr (hb' i)
  · intro u i j hij; exact (hpair i j hij).mpr (fun t => hp' t i j hij) u

/-- Strict row order above a continuous lower barrier is a measurable path
event, by compact-time projection and `measurableSet_ordered_paths`
(Corwin–Hammond, Lemma 2.5). -/
theorem measurableSet_normalizedBridge_avoiding {n : ℕ}
    (barrier : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MeasurableSet {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, barrier u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)} := by
  -- Failed barrier inequalities form a closed set before compact projection.
  have hc : IsClosed {p : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) × Set.Icc (0 : ℝ) 1 |
      ∃ i, p.1 i p.2 ≤ barrier p.2} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le (by fun_prop) (by fun_prop)
  have hp := isClosedMap_fst_of_compactSpace _ hc
  have he : {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) | ∀ i u, barrier u < X i u} =
      (Prod.fst '' {p : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) × Set.Icc (0 : ℝ) 1 |
        ∃ i, p.1 i p.2 ≤ barrier p.2})ᶜ := by
    ext X
    constructor
    · intro h ⟨⟨Y, u⟩, ⟨i, hi⟩, heq⟩
      change Y = X at heq
      subst Y
      exact (h i u).not_ge hi
    · intro h i u
      by_contra hn
      exact h ⟨(X, u), ⟨i, le_of_not_gt hn⟩, rfl⟩
  -- Intersect with the established measurable strict-order event.
  exact (he ▸ hp.measurableSet.compl).inter measurableSet_ordered_paths

/-- The normalized bridge sampler is measurable in its Wiener input, by
`measurable_brownianBridgePath` and the affine formula
(Corwin–Hammond, Lemma 2.5). -/
theorem measurable_normalizedBridgePath (x y c : ℝ) :
    Measurable (normalizedBridgePath x y c) := by
  -- Only the centered bridge term depends on the Wiener sample.
  unfold normalizedBridgePath
  exact measurable_const.add
    ((measurable_brownianBridgePath (by norm_num : (0 : ℝ) < 1) 0 0).const_smul c)

/-- Bounded continuous tests of the normalized coupled rows, restricted to the
strict avoiding event, converge by `ae_normalizedBridge_avoiding_eventually`
and dominated convergence (Corwin–Hammond, Lemma 2.5 and equation (58)). -/
theorem tendsto_normalizedBridge_avoiding_numerator {n : ℕ}
    (x y : Fin n → ℝ) (barrier : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ)
    (xs ys : ℕ → Fin n → ℝ) (bs : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (cs : ℕ → ℝ)
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hb : Filter.Tendsto bs Filter.atTop (nhds barrier))
    (hc : Filter.Tendsto cs Filter.atTop (nhds c))
    (hcpos : 0 < c) (hxo : StrictMono x) (hyo : StrictMono y)
    (hxb : ∀ i, barrier ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, barrier ⟨1, by norm_num⟩ < y i)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let μ : Measure (Fin n → NonnegativePath) :=
      Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
    let A := fun b : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        (∀ i u, b u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
    let R := fun (a b : Fin n → ℝ) (s : ℝ) (w : Fin n → NonnegativePath) i =>
      normalizedBridgePath (a i) (b i) s (w i)
    (∀ k, Integrable (fun w => (A (bs k)).indicator test (R (xs k) (ys k) (cs k) w)) μ) ∧
    Integrable (fun w => (A barrier).indicator test (R x y c w)) μ ∧
    Filter.Tendsto (fun k => ∫ w, (A (bs k)).indicator test (R (xs k) (ys k) (cs k) w) ∂μ)
      Filter.atTop (nhds (∫ w, (A barrier).indicator test (R x y c w) ∂μ)) := by
  classical
  intro μ A R
  let F := fun k w => (A (bs k)).indicator test (R (xs k) (ys k) (cs k) w)
  let G := fun w => (A barrier).indicator test (R x y c w)
  have hm (a b : Fin n → ℝ) (s : ℝ) : Measurable (R a b s) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_normalizedBridgePath (a i) (b i) s).comp (measurable_pi_apply i)
  have hmeas (b : C(Set.Icc (0 : ℝ) 1, ℝ)) (a z : Fin n → ℝ) (s : ℝ) :
      Measurable (fun w => (A b).indicator test (R a z s w)) :=
    (htest.measurable.indicator (measurableSet_normalizedBridge_avoiding b)).comp (hm a z s)
  have hbound (b : C(Set.Icc (0 : ℝ) 1, ℝ)) (a z : Fin n → ℝ) (s : ℝ) (w) :
      ‖(A b).indicator test (R a z s w)‖ ≤ M := by
    by_cases h : R a z s w ∈ A b
    · simpa [h] using hM (R a z s w)
    · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (R a z s w))
      simpa [h] using hM0
  have hi (k) : Integrable (F k) μ := Integrable.of_bound
    (hmeas (bs k) (xs k) (ys k) (cs k)).aestronglyMeasurable M
    (Filter.Eventually.of_forall (hbound (bs k) (xs k) (ys k) (cs k)))
  have hg : Integrable G μ := Integrable.of_bound
    (hmeas barrier x y c).aestronglyMeasurable M
    (Filter.Eventually.of_forall (hbound barrier x y c))
  refine ⟨hi, hg, ?_⟩
  -- The tests converge pathwise, and the avoiding indicators eventually agree.
  have hlim : ∀ᵐ w ∂μ, Filter.Tendsto (fun k => F k w) Filter.atTop (nhds (G w)) := by
    filter_upwards [ae_normalizedBridge_avoiding_eventually Filter.atTop x y barrier c
      xs ys bs cs hx hy hb hc hcpos hxo hyo hxb hyb] with w hw
    have hr : Filter.Tendsto (fun k => R (xs k) (ys k) (cs k) w) Filter.atTop
        (nhds (R x y c w)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact tendsto_normalizedBridgePath Filter.atTop (fun k => xs k i) (fun k => ys k i)
        cs (x i) (y i) c (w i) ((continuous_apply i).continuousAt.tendsto.comp hx)
        ((continuous_apply i).continuousAt.tendsto.comp hy) hc
    by_cases h : R x y c w ∈ A barrier
    · have he : ∀ᶠ k in Filter.atTop, F k w = test (R (xs k) (ys k) (cs k) w) := by
        filter_upwards [hw] with k hk
        have h' : R (xs k) (ys k) (cs k) w ∈ A (bs k) := hk.mpr h
        simp [F, h']
      have hg' : G w = test (R x y c w) := by simp [G, h]
      rw [hg']
      exact (htest.continuousAt.tendsto.comp hr).congr' (he.mono fun _ e => e.symm)
    · have he : ∀ᶠ k in Filter.atTop, F k w = 0 := by
        filter_upwards [hw] with k hk
        have h' : R (xs k) (ys k) (cs k) w ∉ A (bs k) := fun hh => h (hk.mp hh)
        simp [F, h']
      have hg' : G w = 0 := by simp [G, h]
      rw [hg']
      exact tendsto_const_nhds.congr' (he.mono fun _ e => e.symm)
  -- A constant integrable bound supplies dominated convergence.
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Filter.Eventually.of_forall fun k => (hi k).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall
      (hbound (bs k) (xs k) (ys k) (cs k))
  · exact integrable_const M
  · exact hlim

end PathLaws.DL
