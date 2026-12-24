/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgePositivity
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeOccupationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.NormalizedSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeTentClearance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeLawContinuity

/-! # Brownian bridge lower-wall positivity -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The two chords through the tent-raised midpoint equal the original chord
plus the common tent, as used in `bridge_tent_clears_wall`. -/
theorem midpoint_chords_eq_tent (T x y H t : ℝ) (hT : 0 < T) :
    (if t ≤ T / 2 then
      x + t / (T / 2) * ((x + (T / 2) / T * (y - x) + H * (T / 2)) - x)
    else
      (x + (T / 2) / T * (y - x) + H * (T / 2)) +
        (t - T / 2) / (T - T / 2) *
          (y - (x + (T / 2) / T * (y - x) + H * (T / 2)))) =
      x + t / T * (y - x) + H * min t (T - t) := by
  -- On each half, the tent is affine and matches the midpoint height.
  by_cases ht : t ≤ T / 2
  · rw [ite_eq_left ht, min_eq_left (by linarith)]
    field_simp [hT.ne']
    ring
  · rw [ite_eq_right ht, min_eq_right (by linarith)]
    field_simp [hT.ne']
    ring

/-- A positive Wiener prefix event has positive mass under the actual bridge
prefix, by `map_prefixPath_brownianBridgeLaw_eq_withDensity_provider`. -/
theorem bridge_prefix_pos_of_wiener_prefix_pos (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : ℝ)
    (A : Set C(Icc (0 : ℝ) (s : ℝ), ℝ))
    (hA : 0 < ((standardWienerPathLaw : Measure NonnegativePath).map
      (brownianSegment s x)) A) :
    0 < ((brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le)) A := by
  let μ := (standardWienerPathLaw : Measure NonnegativePath).map (brownianSegment s x)
  let f := fun p : C(Icc (0 : ℝ) (s : ℝ), ℝ) => ENNReal.ofReal
    (gaussianPDFReal (p ⟨s, s.coe_nonneg, le_rfl⟩) (T - s) y /
      gaussianPDFReal x T y)
  have hf : Measurable f := BridgeDisintegrationAux.measurable_endpoint_ratio s (T - s) T x y
  have hq : T - s ≠ 0 := (tsub_pos_iff_lt.mpr hs).ne'
  have ht : T ≠ 0 := by exact_mod_cast hT.ne'
  have hp : ∀ p, f p ≠ 0 := fun p => (ENNReal.ofReal_pos.mpr
    (div_pos (gaussianPDFReal_pos _ _ _ hq) (gaussianPDFReal_pos _ _ _ ht))).ne'
  -- The Gaussian density ratio is positive at every prefix endpoint.
  have hac : μ ≪ μ.withDensity f :=
    withDensity_absolutelyContinuous' hf.aemeasurable (Filter.Eventually.of_forall hp)
  have hlaw : ((brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le)) = μ.withDensity f := by
    simpa only [BridgeOccupationAux.scaledPathLaw_one, one_mul] using
      map_prefixPath_brownianBridgeLaw_eq_withDensity_provider standardWienerPathLaw
        standardWienerPathLaw_isBrownian 1 T s zero_lt_one hT hs x y
  -- Absolute continuity in the reverse direction transfers positive mass.
  rw [hlaw]
  exact pos_iff_ne_zero.mpr (fun hz => hA.ne' (hac hz))

/-- Adding the same hump to every endpoint chord preserves a uniform positive
row gap. This deterministic row-gap argument applies `endpoint_interpolant_uniform_gap`
to the joint acceptance event of Corwin–Hammond, Definition 2.3. -/
theorem endpoint_interpolant_common_hump_uniform_gap {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hump : Icc (0 : ℝ) (T : ℝ) → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin n, i < j → ∀ u,
      δ ≤ (endpointInterpolant T hT (x j) (y j) u + hump u) -
        (endpointInterpolant T hT (x i) (y i) u + hump u) := by
  -- The common hump cancels, leaving the uniform gap between the chords.
  obtain ⟨δ, hδ, hgap⟩ := endpoint_interpolant_uniform_gap hn T hT x y hx hy
  refine ⟨δ, hδ, ?_⟩
  intro i j hij u
  linarith [hgap i j hij u]


private theorem wiener_prefix_chord_pos (s : ℝ≥0) (hs : (0 : ℝ) < s)
    (x m r : ℝ) (hr : 0 < r) :
    0 < ((standardWienerPathLaw : Measure NonnegativePath).map (brownianSegment s x))
      {p | ‖p - endpointInterpolant s hs x m‖ < r / 2} := by
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let Z := brownianBridgePath hs 0 0
  let A := Ioo (m - r / 4) (m + r / 4)
  let B := Z ⁻¹' Metric.ball 0 (r / 4)
  let F := fun p : ℝ × NonnegativePath => brownianBridgePath hs x p.1 p.2
  have hF : Measurable F := measurable_bridge_joint hs x
  have hE : MeasurableSet {p | ‖p - endpointInterpolant s hs x m‖ < r / 2} :=
    measurableSet_lt (by fun_prop) measurable_const
  -- The Gaussian midpoint interval and the centered bridge ball both have positive mass.
  have hA : 0 < gaussianReal x s A := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have hv := gaussianReal_absolutelyContinuous' x (by exact_mod_cast hs.ne')
      (s := A) h
    rw [Real.volume_Ioo] at hv
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hv
  have hB := centered_bridge_ball_zero_pos s hs (show 0 < r / 4 by linarith)
  change 0 < W.map Z (Metric.ball 0 (r / 4)) at hB
  rw [Measure.map_apply (measurable_brownianBridgePath hs 0 0)
    Metric.isOpen_ball.measurableSet] at hB
  -- Reconstruction adds the centered error and a fraction of the midpoint error.
  have hsub : A ×ˢ B ⊆ F ⁻¹' {p | ‖p - endpointInterpolant s hs x m‖ < r / 2} := by
    intro p hp
    have hy : |p.1 - m| < r / 4 := by
      have h := hp.1
      exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    have hz : ‖Z p.2‖ < r / 4 := by
      simpa only [B, mem_preimage, Metric.mem_ball, dist_zero_right] using hp.2
    change ‖F p - endpointInterpolant s hs x m‖ < r / 2
    apply (ContinuousMap.norm_lt_iff _ (by linarith : 0 < r / 2)).2
    intro u
    have he : (F p - endpointInterpolant s hs x m) u =
        Z p.2 u + ((u : ℝ) / s) * (p.1 - m) := by
      simp only [F, Z, endpointInterpolant, ContinuousMap.sub_apply, brownianBridgePath,
        ContinuousMap.coe_mk, sub_zero, mul_zero]
      ring
    have hu : 0 ≤ (u : ℝ) / s := div_nonneg u.2.1 hs.le
    have hu' : (u : ℝ) / s ≤ 1 := (div_le_one hs).2 u.2.2
    have hb := (ContinuousMap.norm_coe_le_norm (Z p.2) u).trans_lt hz
    rw [he, Real.norm_eq_abs]
    calc
      _ ≤ |Z p.2 u| + |((u : ℝ) / s) * (p.1 - m)| := abs_add_le _ _
      _ ≤ |Z p.2 u| + |p.1 - m| := by
        rw [abs_mul, abs_of_nonneg hu]
        exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hu') _
      _ < r / 2 := by rw [Real.norm_eq_abs] at hb; linarith
  -- Push the positive rectangle through the unit-variance segment law.
  have hmap := map_segment_eq_bridge_product standardWienerPathLaw
    standardWienerPathLaw_isBrownian 1 s hs x
  simp only [BridgeOccupationAux.scaledPathLaw_one, one_mul] at hmap
  rw [hmap, Measure.map_apply hF hE]
  have hm : 0 < (gaussianReal x s).prod W (A ×ˢ B) := by
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hA.ne' hB.ne')
  exact hm.trans_le (measure_mono hsub)


open BrownianBridgeGibbs

private theorem bridgeTimeChange_norm_lt_iff {a b : ℝ} (hab : a < b)
    (p q : C(Icc a b, ℝ)) {r : ℝ} (hr : 0 < r) :
    ‖bridgeTimeChange hab p - bridgeTimeChange hab q‖ < r ↔ ‖p - q‖ < r := by
  -- The affine parametrization covers the entire physical interval.
  simp only [ContinuousMap.norm_lt_iff _ hr, ContinuousMap.sub_apply]
  constructor
  · intro h u
    let v : Icc (0 : ℝ) 1 := ⟨(u.val - a) / (b - a),
      div_nonneg (sub_nonneg.mpr u.2.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right u.2.2 a)⟩
    have hv : bridgeUnitTime hab v = u := by
      apply Subtype.ext
      change a + (b - a) * ((u.val - a) / (b - a)) = u.val
      field_simp [(sub_pos.mpr hab).ne']
      ring
    have h' := h v
    change ‖p (bridgeUnitTime hab v) - q (bridgeUnitTime hab v)‖ < r at h'
    rwa [hv] at h'
  · intro h u
    exact h (bridgeUnitTime hab u)

private theorem physical_bridge_chord_pos {a b : ℝ} (hab : a < b) (x y : ℝ)
    {r : ℝ} (hr : 0 < r) :
    0 < (brownianBridgeLaw hab x y standardWienerPathLaw : Measure C(Icc a b, ℝ))
      {p | ‖p - brownianBridgePath hab x y (ContinuousMap.const ℝ≥0 0)‖ < r} := by
  let d : ℝ≥0 := ⟨b - a, (sub_pos.mpr hab).le⟩
  have hd : 0 < (d : ℝ) := sub_pos.mpr hab
  let w : NonnegativePath := ContinuousMap.const ℝ≥0 0
  have hchord : endpointInterpolant d hd x y = brownianBridgePath hd x y w := by
    ext u
    simp only [endpointInterpolant, brownianBridgePath, w, ContinuousMap.coe_mk,
      ContinuousMap.const, sub_zero, mul_zero, zero_add]
  -- Both normalized laws have the same physical duration and endpoints.
  have hmap :
      (brownianBridgeLaw hab x y standardWienerPathLaw : Measure C(Icc a b, ℝ)).map
          (bridgeTimeChange hab) =
        (brownianBridgeLaw hd x y standardWienerPathLaw :
          Measure C(Icc (0 : ℝ) (d : ℝ), ℝ)).map (bridgeTimeChange hd) := by
    rw [map_bridgeTimeChange_brownianBridgeLaw, map_bridgeTimeChange_brownianBridgeLaw]
    congr 2
    apply Subtype.ext
    exact (sub_zero (b - a)).symm
  have hc : bridgeTimeChange hab (brownianBridgePath hab x y w) =
      bridgeTimeChange hd (brownianBridgePath hd x y w) := by
    rw [bridgeTimeChange_brownianBridgePath, bridgeTimeChange_brownianBridgePath]
    congr 1
    apply Subtype.ext
    exact (sub_zero _).symm
  let E := {p | ‖p - bridgeTimeChange hd (brownianBridgePath hd x y w)‖ < r}
  have hE : MeasurableSet E := measurableSet_lt (by fun_prop) measurable_const
  have h0 : bridgeTimeChange hd ⁻¹' E =
      {p | ‖p - endpointInterpolant d hd x y‖ < r} := by
    ext p
    rw [hchord]
    exact bridgeTimeChange_norm_lt_iff hd p _ hr
  have h1 : bridgeTimeChange hab ⁻¹' E =
      {p | ‖p - brownianBridgePath hab x y w‖ < r} := by
    ext p
    change ‖bridgeTimeChange hab p - bridgeTimeChange hd (brownianBridgePath hd x y w)‖ < r ↔ _
    rw [← hc]
    exact bridgeTimeChange_norm_lt_iff hab p _ hr
  -- Transfer the positive chord tube from the zero-starting time interval.
  have h := congrArg (fun μ : Measure C(Icc (0 : ℝ) 1, ℝ) => μ E) hmap
  rw [Measure.map_apply (continuous_bridgeTimeChange hab).measurable hE,
    Measure.map_apply (continuous_bridgeTimeChange hd).measurable hE, h0, h1] at h
  rw [h]
  exact bridge_interpolant_tube_pos d hd x y hr

/-- An actual scalar Brownian bridge assigns positive mass to the two
cell tubes about a prescribed broken chord. This is the scalar support step
of Corwin–Hammond, Corollary 2.10, using
`hasCondDistrib_suffix_brownianBridgeLaw`. -/
theorem bridge_two_piece_chord_tube_pos (T s : ℝ≥0) (hT : (0 : ℝ) < T)
    (hs : (0 : ℝ) < s) (hst : s < T) (x m y : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ‖prefixPath hst.le p - endpointInterpolant s hs x m‖ < r ∧
        ‖bridgeSuffix (c := s) p -
          brownianBridgePath (show (s : ℝ) < T from hst) m y
            (ContinuousMap.const ℝ≥0 0)‖ < r} := by
  let W := standardWienerPathLaw
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT x y W
  let P := prefixPath hst.le
  let Q := bridgeSuffix (T := T) (c := s)
  let ν := μ.map P
  let K := suffixKernel W hst y
  let A := {p | ‖p - endpointInterpolant s hs x m‖ < r / 2}
  let chord := fun z => brownianBridgePath (show (s : ℝ) < T from hst) z y
    (ContinuousMap.const ℝ≥0 0)
  let B := {q | ‖q - chord m‖ < r}
  have mA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have mB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have mPQ : Measurable (fun p => (P p, Q p)) :=
    (measurable_prefixPath hst.le).prodMk measurable_bridgeSuffix
  -- Transfer the Wiener prefix event to the actual bridge prefix.
  have hA : 0 < ν A := bridge_prefix_pos_of_wiener_prefix_pos T s hT hst x y A
    (wiener_prefix_chord_pos s hs x m r hr)
  have hK (p : C(Icc (0 : ℝ) (s : ℝ), ℝ)) (hp : p ∈ A) : 0 < K p B := by
    let z := p ⟨s, s.coe_nonneg, le_rfl⟩
    have hz : |z - m| < r / 2 := by
      have h := (ContinuousMap.norm_lt_iff _ (by linarith : 0 < r / 2)).1 hp
        ⟨s, s.coe_nonneg, le_rfl⟩
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h
      have he : endpointInterpolant s hs x m ⟨s, s.coe_nonneg, le_rfl⟩ = m := by
        change x + (s : ℝ) / s * (m - x) = m
        rw [div_self hs.ne', one_mul]
        ring
      rwa [he] at h
    -- Moving the initial suffix endpoint moves the chord by at most that error.
    have hdist : ‖chord z - chord m‖ ≤ |z - m| := by
      apply (ContinuousMap.norm_le _ (abs_nonneg _)).2
      intro u
      let t := (u.val - s) / ((T : ℝ) - s)
      have hst' : (s : ℝ) < T := hst
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr u.2.1) (sub_pos.mpr hst').le
      have ht1 : t ≤ 1 :=
        (div_le_one (sub_pos.mpr hst')).mpr (sub_le_sub_right u.2.2 _)
      have he : (chord z - chord m) u = (1 - t) * (z - m) := by
        simp only [chord, ContinuousMap.sub_apply, brownianBridgePath, ContinuousMap.coe_mk,
          ContinuousMap.const, t, sub_zero, mul_zero, zero_add]
        ring
      rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have hsub : {q | ‖q - chord z‖ < r / 2} ⊆ B := by
      intro q hq
      change ‖q - chord m‖ < r
      calc
        _ ≤ ‖q - chord z‖ + ‖chord z - chord m‖ := by
          nth_rw 1 [← sub_add_sub_cancel q (chord z) (chord m)]
          exact norm_add_le _ _
        _ < r := by exact (add_lt_add hq (hdist.trans_lt hz)).trans_eq (by ring)
    -- The conditional chord tube fits inside the requested suffix tube.
    rw [suffixKernel_apply]
    exact (physical_bridge_chord_pos (show (s : ℝ) < T from hst) z y
      (show 0 < r / 2 by linarith)).trans_le (measure_mono hsub)
  -- The rectangle has positive mass by integrating over the positive prefix set.
  have hmeas : Measurable (fun p => K p B) := Kernel.measurable_coe K mB
  have hint : 0 < ∫⁻ p in A, K p B ∂ν :=
    (setLIntegral_pos_iff hmeas).2
      (hA.trans_le (measure_mono fun p hp => ⟨(hK p hp).ne', hp⟩))
  have hrect : 0 < μ ((fun p => (P p, Q p)) ⁻¹' (A ×ˢ B)) := by
    rw [← Measure.map_apply mPQ (mA.prod mB)]
    rw [(hasCondDistrib_suffix_brownianBridgeLaw W standardWienerPathLaw_isBrownian
      hT hst x y).map_eq, Measure.compProd_apply_prod mA mB]
    exact hint
  refine hrect.trans_le (measure_mono ?_)
  intro p hp
  exact ⟨(show ‖P p - endpointInterpolant s hs x m‖ < r / 2 from hp.1).trans
    (by linarith), hp.2⟩

/-- Independent Brownian bridges simultaneously enter prescribed two-piece chord
tubes with positive probability, by `bridge_two_piece_chord_tube_pos` and
`Measure.pi_pi`. -/
theorem bridge_product_two_piece_chord_tube_pos {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hst : s < T)
    (x m y : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ i, ‖prefixPath hst.le (X i) - endpointInterpolant s hs (x i) (m i)‖ < r ∧
        ‖bridgeSuffix (c := s) (X i) -
          brownianBridgePath (show (s : ℝ) < T from hst) (m i) (y i)
            (ContinuousMap.const ℝ≥0 0)‖ < r} := by
  classical
  let μ (i : Fin n) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw
  let S (i : Fin n) : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    {p | ‖prefixPath hst.le p - endpointInterpolant s hs (x i) (m i)‖ < r ∧
      ‖bridgeSuffix (c := s) p -
        brownianBridgePath (show (s : ℝ) < T from hst) (m i) (y i)
          (ContinuousMap.const ℝ≥0 0)‖ < r}
  -- Each scalar bridge has positive mass in its two segment tubes.
  have hS (i : Fin n) : 0 < μ i (S i) :=
    bridge_two_piece_chord_tube_pos T s hT hs hst (x i) (m i) (y i) hr
  -- Independence makes the mass of the rectangle the product of these masses.
  have hrect : 0 < (Measure.pi μ) (univ.pi S) := by
    rw [Measure.pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact (hS i).ne'
  exact hrect.trans_le (measure_mono (by intro X hX i; exact hX i (mem_univ i)))

/-- A product of independent bridges has positive mass on the joint strict
ordering and lower-wall acceptance event of Corwin–Hammond, Definition 2.3.
The scalar support argument follows Corollary 2.10. -/
theorem ordered_bridge_above_wall_pos {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (wall : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hxwall : wall ⟨0, le_rfl, hT.le⟩ < x ⟨0, hn⟩)
    (hywall : wall ⟨T, hT.le, le_rfl⟩ < y ⟨0, hn⟩) :
    0 < (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | (∀ u, StrictMono (fun i => X i u)) ∧ ∀ u i, wall u < X i u} := by
  classical
  let s : ℝ≥0 := T / 2
  have hsval : (s : ℝ) = (T : ℝ) / 2 := by simp [s]
  have hs : (0 : ℝ) < s := by rw [hsval]; linarith
  have hst : s < T := by exact_mod_cast (show (s : ℝ) < T by rw [hsval]; linarith)
  let b : Fin n := ⟨0, hn⟩
  -- Endpoint continuity and a compact interior bound yield a tent clearing the wall.
  obtain ⟨H, ε, _, hε, hwall⟩ := bridge_tent_clears_wall hT (x b) (y b) wall hxwall hywall
  let hump : Icc (0 : ℝ) (T : ℝ) → ℝ := fun u => H * min u.val ((T : ℝ) - u.val)
  obtain ⟨δ, hδ, hgap⟩ := endpoint_interpolant_common_hump_uniform_gap hn T hT x y hx hy hump
  let r : ℝ := min ε δ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : 2 * r < ε := by dsimp [r]; have := min_le_left ε δ; linarith
  have hrδ : 2 * r < δ := by dsimp [r]; have := min_le_right ε δ; linarith
  let m : Fin n → ℝ := fun i => x i + ((T : ℝ) / 2) / T * (y i - x i) + H * ((T : ℝ) / 2)
  -- A product of two-piece tubes has positive probability.
  have htube := bridge_product_two_piece_chord_tube_pos T s hT hs hst x m y hr
  refine htube.trans_le (measure_mono ?_)
  intro X hX
  -- The two segment chords form the common tent above each endpoint chord.
  have hclose (i : Fin n) (u : Icc (0 : ℝ) (T : ℝ)) :
      |X i u - (endpointInterpolant T hT (x i) (y i) u + hump u)| < r := by
    have hid := midpoint_chords_eq_tent (T : ℝ) (x i) (y i) H u.val hT
    by_cases hu : u.val ≤ (T : ℝ) / 2
    · let v : Icc (0 : ℝ) (s : ℝ) := ⟨u.val, u.2.1, by rw [hsval]; exact hu⟩
      have h := (ContinuousMap.norm_lt_iff _ hr).1 (hX i).1 v
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h
      rw [ite_eq_left hu] at hid
      change |X i u - (endpointInterpolant T hT (x i) (y i) u + hump u)| < r
      simp only [prefixPath, endpointInterpolant, ContinuousMap.coe_mk, m, hsval] at h
      change |X i u - (x i + u.val / (T : ℝ) * (y i - x i) + H * min u.val ((T : ℝ) - u.val))| < r
      rw [← hid]
      exact h
    · let v : Icc (s : ℝ) (T : ℝ) := ⟨u.val, by rw [hsval]; linarith, u.2.2⟩
      have h := (ContinuousMap.norm_lt_iff _ hr).1 (hX i).2 v
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h
      rw [ite_eq_right hu] at hid
      simp only [bridgeSuffix, brownianBridgePath, ContinuousMap.coe_mk,
        ContinuousMap.const, sub_zero, mul_zero, zero_add, m, hsval] at h
      change |X i u - (x i + u.val / (T : ℝ) * (y i - x i) + H * min u.val ((T : ℝ) - u.val))| < r
      rw [← hid]
      exact h
  constructor
  · -- The common tent cancels, leaving the uniform chord gap.
    intro u i j hij
    have hi := abs_lt.mp (hclose i u)
    have hj := abs_lt.mp (hclose j u)
    have hg := hgap i j hij u
    linarith
  · -- The bottom tent clears the wall; order places every other row above it.
    intro u i
    have hc := (abs_lt.mp (hclose i u)).1
    have hw := hwall u
    have hbi : b ≤ i := by change 0 ≤ i.val; omega
    have hi : x b ≤ x i := hx.monotone hbi
    have hj : y b ≤ y i := hy.monotone hbi
    have hu0 : 0 ≤ u.val / (T : ℝ) := div_nonneg u.2.1 hT.le
    have hu1 : u.val / (T : ℝ) ≤ 1 := (div_le_one hT).2 u.2.2
    have ha := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hi)
    have hb := mul_nonneg hu0 (sub_nonneg.mpr hj)
    change wall u + ε ≤ x b + u.val / (T : ℝ) * (y b - x b) + hump u at hw
    change -r < X i u - (x i + u.val / (T : ℝ) * (y i - x i) + hump u) at hc
    nlinarith

/-- Affine time parametrization preserves positive avoidance probability and
the physical duration in `unitBridgeKernel`, by
`map_bridgeTimeChange_brownianBridgeLaw`. The acceptance event is from
Corwin–Hammond, Definition 2.3, and the scalar support argument from Corollary 2.10. -/
theorem normalized_ordered_bridge_above_wall_pos {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (wall : C(Icc (0 : ℝ) 1, ℝ))
    (hxwall : wall ⟨0, le_rfl, zero_le_one⟩ < x ⟨0, hn⟩)
    (hywall : wall ⟨1, zero_le_one, le_rfl⟩ < y ⟨0, hn⟩) :
    0 < (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (x i, y i)))
      {X | (∀ i u, wall u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)} := by
  classical
  let f : C(Icc (0 : ℝ) (T : ℝ), Icc (0 : ℝ) 1) :=
    ⟨fun u => ⟨u.val / T, div_nonneg u.2.1 hT.le,
      (div_le_one hT).2 u.2.2⟩, by fun_prop⟩
  let w : C(Icc (0 : ℝ) (T : ℝ), ℝ) := wall.comp f
  have hw0 : w ⟨0, le_rfl, hT.le⟩ < x ⟨0, hn⟩ := by
    change wall (f ⟨0, le_rfl, hT.le⟩) < _
    have he : f ⟨0, le_rfl, hT.le⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
      apply Subtype.ext
      simp [f]
    rw [he]
    exact hxwall
  have hw1 : w ⟨T, hT.le, le_rfl⟩ < y ⟨0, hn⟩ := by
    change wall (f ⟨T, hT.le, le_rfl⟩) < _
    have he : f ⟨T, hT.le, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩ := by
      apply Subtype.ext
      simp [f, hT.ne']
    rw [he]
    exact hywall
  -- Pull the unit wall back to the physical interval.
  have hp := ordered_bridge_above_wall_pos hn T hT x y hx hy w hw0 hw1
  let F := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => bridgeTimeChange hT (X i)
  let A := {X : Fin n → C(Icc (0 : ℝ) 1, ℝ) |
    (∀ i u, wall u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
  have hA : MeasurableSet A := measurableSet_normalizedBridge_avoiding wall
  have hF : Measurable F := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply i)
  have hsub : {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ u, StrictMono (fun i => X i u)) ∧ ∀ u i, w u < X i u} ⊆ F ⁻¹' A := by
    intro X hX
    constructor
    · intro i u
      have h := hX.2 (bridgeUnitTime hT u) i
      have he : f (bridgeUnitTime hT u) = u := by
        apply Subtype.ext
        change ((0 : ℝ) + ((T : ℝ) - 0) * u.val) / T = u.val
        field_simp [hT.ne']
        ring
      simpa [w, F, bridgeTimeChange, he] using h
    · intro u
      exact hX.1 (bridgeUnitTime hT u)
  -- Push forward each independent bridge without changing its variance.
  have hmap : (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).map F =
      Measure.pi (fun i => unitBridgeKernel standardWienerPathLaw
        (⟨(T : ℝ), hT⟩, (x i, y i))) := by
    rw [Measure.pi_map_pi (fun _ => (continuous_bridgeTimeChange hT).measurable.aemeasurable)]
    congr 1
    funext i
    simpa using map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT (x i) (y i)
  have hp' := hp.trans_le (measure_mono hsub)
  rw [← Measure.map_apply hF hA, hmap] at hp'
  exact hp'

end PathLaws.DL
