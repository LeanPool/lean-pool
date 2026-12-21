/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BridgeWeakLimitAvoidance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkStripStability
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Uniform approximation of strip minima -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction NNReal

namespace PathLaws.DL

/-- The unit time interval used for the strip limit of avoiding walks. -/
abbrev StripWindow := Set.Icc (0 : ℝ) 1
/-- A continuous real curve on the unit strip time interval. -/
abbrev StripCurve := C(StripWindow, ℝ)
/-- The portions of the strip at or before `a` and at or after `b`. -/
def stripGapSet (a b : ℝ) : Set StripWindow := {u | (u : ℝ) ≤ a ∨ b ≤ (u : ℝ)}
/-- The strip mesh indices outside the open time interval `(a, b)`. -/
def stripMeshSet (a b : ℝ) (m : ℕ) : Set (Fin (m + 2)) :=
  {j | (stripMeshPoint m j : ℝ) ≤ a ∨ b ≤ (stripMeshPoint m j : ℝ)}

private theorem strip_compact (a b : ℝ) : IsCompact (stripGapSet a b) := by
  -- The strips are a closed subset of the compact unit interval.
  exact ((isClosed_le continuous_subtype_val continuous_const).union
    (isClosed_le continuous_const continuous_subtype_val)).isCompact

private theorem strip_nonempty (a b : ℝ) (ha : 0 ≤ a) : (stripGapSet a b).Nonempty :=
  ⟨⟨0, by norm_num⟩, Or.inl ha⟩

private theorem mesh_nonempty (a b : ℝ) (ha : 0 ≤ a) (m : ℕ) : (stripMeshSet a b m).Nonempty :=
  ⟨⟨0, by omega⟩, Or.inl (by simpa [stripMeshPoint] using ha)⟩

/-- The minimum of a continuous gap on the closed endpoint strips. -/
noncomputable def stripGapMinimum (a b : ℝ) (_ha : 0 ≤ a) (g : StripCurve) : ℝ :=
  sInf (g '' stripGapSet a b)

/-- The minimum of a continuous gap on the selected strip vertices. -/
noncomputable def stripMeshGapMinimum (a b : ℝ) (_ha : 0 ≤ a) (m : ℕ) (g : StripCurve) : ℝ :=
  sInf ((fun j => g (stripMeshPoint m j)) '' stripMeshSet a b m)

private theorem strip_min_dist (a b : ℝ) (ha : 0 ≤ a) (g h : StripCurve) :
    |stripGapMinimum a b ha g - stripGapMinimum a b ha h| ≤ dist g h := by
  -- Apply the infimum bound to evaluation on the nonempty strip.
  let : Nonempty (stripGapSet a b) := (strip_nonempty a b ha).to_subtype
  have he (f : StripCurve) : range (fun u : stripGapSet a b => f u.1) = f '' stripGapSet a b := by
    ext x; simp only [mem_range, mem_image]; constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  have hb (f : StripCurve) : BddBelow (range (fun u : stripGapSet a b => f u.1)) := by
    rw [he]; exact ((strip_compact a b).image f.continuous).bddBelow
  have hh := abs_sInf_range_sub_le_of_forall_abs_sub_le (hb g) (hb h)
    (fun u => by simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := g) (g := h)
      u.1))
  simpa only [he, stripGapMinimum] using hh

private theorem mesh_min_dist (a b : ℝ) (ha : 0 ≤ a) (m : ℕ) (g h : StripCurve) :
    |stripMeshGapMinimum a b ha m g - stripMeshGapMinimum a b ha m h| ≤ dist g h := by
  -- The same estimate applies to the nonempty finite set of selected vertices.
  let : Nonempty (stripMeshSet a b m) := (mesh_nonempty a b ha m).to_subtype
  have he (f : StripCurve) : range (fun j : stripMeshSet a b m => f (stripMeshPoint m j.1)) =
      (fun j => f (stripMeshPoint m j)) '' stripMeshSet a b m := by
    ext x; simp only [mem_range, mem_image]; constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  have hb (f : StripCurve) : BddBelow (range (fun j : stripMeshSet a b m => f (stripMeshPoint m
    j.1))) := by
    rw [he]; exact ((Set.toFinite (stripMeshSet a b m)).image _).bddBelow
  have hh := abs_sInf_range_sub_le_of_forall_abs_sub_le (hb g) (hb h)
    (fun j => by simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := g) (g := h)
      (stripMeshPoint m j.1)))
  simpa only [he, stripMeshGapMinimum] using hh

private theorem mesh_min_tendsto (a b : ℝ) (ha : 0 ≤ a) (g : StripCurve) :
    Tendsto (fun m => stripMeshGapMinimum a b ha m g) atTop (𝓝 (stripGapMinimum a b ha g)) := by
  -- Identify the chosen minimizers in the accepted pointwise convergence theorem.
  obtain ⟨v, hv, hvmin, j, hj, ht⟩ := strip_mesh_minima_tendsto a b ha g (fun _ => g)
    tendsto_const_nhds
  have hv' : stripGapMinimum a b ha g = g v := by
    apply le_antisymm
    · exact csInf_le ((strip_compact a b).image g.continuous).bddBelow ⟨v, hv, rfl⟩
    · apply le_csInf ((strip_nonempty a b ha).image g)
      rintro x ⟨u, hu, rfl⟩
      exact hvmin u hu
  have hj' (m : ℕ) : stripMeshGapMinimum a b ha m g = g (stripMeshPoint m (j m)) := by
    apply le_antisymm
    · exact csInf_le ((Set.toFinite (stripMeshSet a b m)).image _).bddBelow ⟨j m, (hj m).1, rfl⟩
    · apply le_csInf ((mesh_nonempty a b ha m).image _)
      rintro x ⟨u, hu, rfl⟩
      exact (hj m).2 u hu
  simpa only [hj', hv'] using ht

/-- Selected strip minima converge uniformly on compact families of gaps, by
`strip_mesh_minima_tendsto` and `IsCompact.finite_cover_balls` (the omitted §6
invariance-principle step for Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and 5.13). -/
theorem strip_mesh_minima_uniform_on_compact (a b : ℝ) (ha : 0 ≤ a)
    (K : Set StripCurve) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ g ∈ K,
      |stripMeshGapMinimum a b ha m g - stripGapMinimum a b ha g| < ε := by
  -- A finite net reduces uniform convergence to finitely many pointwise limits.
  obtain ⟨S, _hSK, hSfin, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 4 by positivity)
  have ht : ∀ᶠ m in atTop, ∀ g ∈ S,
      |stripMeshGapMinimum a b ha m g - stripGapMinimum a b ha g| < ε / 2 := by
    apply hSfin.eventually_all.mpr
    intro g hg
    have h := (mesh_min_tendsto a b ha g).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 2 by
      positivity))
    filter_upwards [h] with m hm
    simpa only [Metric.mem_ball, Real.dist_eq] using hm
  filter_upwards [ht] with m hm g hg
  obtain ⟨c, hcS, hgc⟩ := Set.mem_iUnion₂.mp (hcover hg)
  have hd : dist g c < ε / 4 := hgc
  have h₁ := mesh_min_dist a b ha m g c
  have h₂ := strip_min_dist a b ha g c
  have h₃ := hm c hcS
  have habs := abs_add_le (stripMeshGapMinimum a b ha m g - stripMeshGapMinimum a b ha m c)
    (stripMeshGapMinimum a b ha m c - stripGapMinimum a b ha c)
  have habs' := abs_add_le ((stripMeshGapMinimum a b ha m g - stripMeshGapMinimum a b ha m c) +
    (stripMeshGapMinimum a b ha m c - stripGapMinimum a b ha c))
    (stripGapMinimum a b ha c - stripGapMinimum a b ha g)
  rw [abs_sub_comm] at h₂
  have he : (stripMeshGapMinimum a b ha m g - stripMeshGapMinimum a b ha m c) +
      (stripMeshGapMinimum a b ha m c - stripGapMinimum a b ha c) +
      (stripGapMinimum a b ha c - stripGapMinimum a b ha g) =
      stripMeshGapMinimum a b ha m g - stripGapMinimum a b ha g := by ring
  rw [he] at habs'
  linarith

/-- On a compact family of row ensembles, selected mesh minima approximate all
row-wall and adjacent-row minima uniformly for a moving wall, by
`strip_mesh_minima_uniform_on_compact` (the omitted §6 invariance-principle step for Corwin–Hammond
Lemma 2.7; applications: Lemmas 5.9 and 5.13). -/
theorem strip_mesh_row_gap_minima_uniform_on_compact (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (K : Set (Fin (n + 1) → StripCurve)) (hK : IsCompact K)
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (w : StripCurve) (ws : ℕ → StripCurve) (hw : Tendsto ws atTop (𝓝 w))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ p ∈ K,
      (∀ i : Fin (n + 1),
        |stripMeshGapMinimum a b ha (mesh m) (p i - ws m) -
          stripGapMinimum a b ha (p i - w)| < ε) ∧
      (∀ i : Fin n,
        |stripMeshGapMinimum a b ha (mesh m) (p i.succ - p i.castSucc) -
          stripGapMinimum a b ha (p i.succ - p i.castSucc)| < ε) := by
  -- Continuous images of the same compact family contain every limiting gap.
  have hwalls (i : Fin (n + 1)) : ∀ᶠ m in atTop, ∀ p ∈ K,
      |stripMeshGapMinimum a b ha (mesh m) (p i - w) -
        stripGapMinimum a b ha (p i - w)| < ε / 2 := by
    have hc : Continuous (fun p : Fin (n + 1) → StripCurve => p i - w) :=
      (continuous_apply i).sub continuous_const
    have h := strip_mesh_minima_uniform_on_compact a b ha _ (hK.image hc) (ε / 2) (by positivity)
    filter_upwards [hmesh.eventually h] with m hm p hp
    exact hm _ ⟨p, hp, rfl⟩
  have hrows (i : Fin n) : ∀ᶠ m in atTop, ∀ p ∈ K,
      |stripMeshGapMinimum a b ha (mesh m) (p i.succ - p i.castSucc) -
        stripGapMinimum a b ha (p i.succ - p i.castSucc)| < ε := by
    have hc : Continuous (fun p : Fin (n + 1) → StripCurve => p i.succ - p i.castSucc) :=
      (continuous_apply i.succ).sub (continuous_apply i.castSucc)
    have h := strip_mesh_minima_uniform_on_compact a b ha _ (hK.image hc) ε hε
    filter_upwards [hmesh.eventually h] with m hm p hp
    exact hm _ ⟨p, hp, rfl⟩
  -- The moving wall changes the sampled minimum by its uniform distance.
  have ht := hw.eventually (Metric.ball_mem_nhds w (show 0 < ε / 2 by positivity))
  filter_upwards [Filter.eventually_all.mpr hwalls, Filter.eventually_all.mpr hrows, ht] with m hm
    hr ht p hp
  refine ⟨?_, fun i => hr i p hp⟩
  intro i
  have hd := mesh_min_dist a b ha (mesh m) (p i - ws m) (p i - w)
  have he : dist (p i - ws m) (p i - w) = dist (ws m) w := by
    rw [dist_comm (ws m) w]
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  rw [he] at hd
  have ht' : dist (ws m) w < ε / 2 := ht
  have hh := hm i p hp
  have hs := abs_add_le
    (stripMeshGapMinimum a b ha (mesh m) (p i - ws m) - stripMeshGapMinimum a b ha (mesh m) (p i -
      w))
    (stripMeshGapMinimum a b ha (mesh m) (p i - w) - stripGapMinimum a b ha (p i - w))
  have hid : (stripMeshGapMinimum a b ha (mesh m) (p i - ws m) - stripMeshGapMinimum a b ha (mesh m)
    (p i - w)) +
      (stripMeshGapMinimum a b ha (mesh m) (p i - w) - stripGapMinimum a b ha (p i - w)) =
      stripMeshGapMinimum a b ha (mesh m) (p i - ws m) - stripGapMinimum a b ha (p i - w) := by ring
  rw [hid] at hs
  linarith

/-- A weakly convergent sequence of probability measures has common compact
high-mass sets, by `isTightMeasureSet_of_isCompact_closure` (the tightness
step for Corwin–Hammond Lemma 2.7). -/
theorem weak_limit_common_compact {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (Q : ℕ → MeasureTheory.ProbabilityMeasure E) (P : MeasureTheory.ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 P)) (η : ℝ) (hη : 0 < η) :
    ∃ K : Set E, IsCompact K ∧ ∀ m,
      (Q m : MeasureTheory.Measure E) Kᶜ < ENNReal.ofReal η := by
  -- The range together with its limit is compact, hence tight by Prokhorov.
  have hc := hQ.isCompact_insert_range
  have ht := MeasureTheory.isTightMeasureSet_of_isCompact_closure
    (S := insert P (Set.range Q)) (by simpa only [hc.isClosed.closure_eq] using hc)
  have hη' : 0 < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K, hK, hmass⟩ :=
    MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht _ hη'
  refine ⟨K, hK, fun m => ?_⟩
  exact (hmass (Q m : MeasureTheory.Measure E) ⟨Q m, by simp, rfl⟩).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith))

/-- The finite family of wall and adjacent-row gap curves. The wall family
is nonempty even when there are no adjacent rows (the omitted §6 invariance-principle step for
Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and 5.13). -/
def stripRowGapCurve (n : ℕ) (w : StripCurve) (p : Fin (n + 1) → StripCurve) :
    Fin (n + 1) ⊕ Fin n → StripCurve
  | .inl i => p i - w
  | .inr i => p i.succ - p i.castSucc

/-- The minimum of all wall and adjacent-row strip gaps, as in the finite
family controlled by `strip_mesh_row_gap_minima_uniform_on_compact`
(the omitted §6 invariance-principle step for Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and
5.13). -/
noncomputable def stripRowMinimum (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (w : StripCurve) (p : Fin (n + 1) → StripCurve) : ℝ :=
  sInf (range (fun i => stripGapMinimum a b ha (stripRowGapCurve n w p i)))

/-- The corresponding minimum over the selected mesh, from
`strip_mesh_row_gap_minima_uniform_on_compact` (the omitted §6 invariance-principle step for
Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and 5.13). -/
noncomputable def stripMeshRowMinimum (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (m : ℕ)
    (w : StripCurve) (p : Fin (n + 1) → StripCurve) : ℝ :=
  sInf (range (fun i => stripMeshGapMinimum a b ha m (stripRowGapCurve n w p i)))

/-- The finite mesh minimum approximates the finite strip minimum uniformly
on compact row families, by `strip_mesh_row_gap_minima_uniform_on_compact`
(the omitted §6 invariance-principle step for Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and
5.13). -/
theorem strip_mesh_row_minimum_uniform_on_compact (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (K : Set (Fin (n + 1) → StripCurve)) (hK : IsCompact K)
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (w : StripCurve) (ws : ℕ → StripCurve) (hw : Tendsto ws atTop (𝓝 w))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ p ∈ K,
      |stripMeshRowMinimum n a b ha (mesh m) (ws m) p - stripRowMinimum n a b ha w p| < ε := by
  -- Take half the tolerance so the finite-minimum bound gives a strict estimate.
  have h := strip_mesh_row_gap_minima_uniform_on_compact n a b ha K hK mesh hmesh w ws hw
    (ε / 2) (by positivity)
  filter_upwards [h] with m hm p hp
  let : Nonempty (Fin (n + 1) ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hb (f : (Fin (n + 1) ⊕ Fin n) → ℝ) : BddBelow (range f) :=
    (Set.finite_range f).bddBelow
  -- Apply the elementary Lipschitz estimate to the same finite index family.
  have hmin := abs_sInf_range_sub_le_of_forall_abs_sub_le
    (hb (fun i => stripMeshGapMinimum a b ha (mesh m) (stripRowGapCurve n (ws m) p i)))
    (hb (fun i => stripGapMinimum a b ha (stripRowGapCurve n w p i)))
    (D := ε / 2) (fun i => by
      cases i with
      | inl i => exact (hm p hp).1 i |>.le
      | inr i => exact (hm p hp).2 i |>.le)
  exact hmin.trans_lt (by linarith)

private theorem continuous_finite_min {I : Type*} [Finite I] [Nonempty I] :
    Continuous (fun f : I → ℝ => sInf (range f)) := by
  let := Fintype.ofFinite I
  -- The finite infimum is one-Lipschitz in the product uniform metric.
  apply (show LipschitzWith 1 (fun f : I → ℝ => sInf (range f)) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_sInf_range_sub_le_of_forall_abs_sub_le
    (Set.finite_range f).bddBelow (Set.finite_range g).bddBelow
    (fun i => by simpa only [Real.dist_eq] using dist_le_pi_dist f g i)

private theorem continuous_strip_gap_minimum (a b : ℝ) (ha : 0 ≤ a) :
    Continuous (stripGapMinimum a b ha) := by
  -- The strip minimum is one-Lipschitz in the uniform metric.
  apply (show LipschitzWith 1 (stripGapMinimum a b ha) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro g h
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using strip_min_dist a b ha g h

private theorem continuous_mesh_gap_minimum (a b : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    Continuous (stripMeshGapMinimum a b ha m) := by
  -- The selected mesh minimum satisfies the same Lipschitz bound.
  apply (show LipschitzWith 1 (stripMeshGapMinimum a b ha m) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro g h
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using mesh_min_dist a b ha m g h

/-- The limiting finite row minimum is continuous, by `strip_min_dist` and
`abs_sInf_range_sub_le_of_forall_abs_sub_le` (the omitted §6 invariance-principle step for
Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and 5.13). -/
theorem continuous_stripRowMinimum (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (w : StripCurve) :
    Continuous (stripRowMinimum n a b ha w) := by
  -- Each gap varies continuously, and finite minimization is continuous.
  let : Nonempty (Fin (n + 1) ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  apply continuous_finite_min.comp
  apply continuous_pi fun i => ?_
  cases i with
  | inl i => exact (continuous_strip_gap_minimum a b ha).comp ((continuous_apply i).sub
    continuous_const)
  | inr i => exact (continuous_strip_gap_minimum a b ha).comp ((continuous_apply i.succ).sub
    (continuous_apply i.castSucc))

/-- Each finite mesh row minimum is continuous, by `mesh_min_dist` and
`abs_sInf_range_sub_le_of_forall_abs_sub_le` (the omitted §6 invariance-principle step for
Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and 5.13). -/
theorem continuous_stripMeshRowMinimum (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (m : ℕ) (w : StripCurve) :
    Continuous (stripMeshRowMinimum n a b ha m w) := by
  -- The same finite-family argument applies at each fixed mesh.
  let : Nonempty (Fin (n + 1) ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  apply continuous_finite_min.comp
  apply continuous_pi fun i => ?_
  cases i with
  | inl i => exact (continuous_mesh_gap_minimum a b ha m).comp ((continuous_apply i).sub
    continuous_const)
  | inr i => exact (continuous_mesh_gap_minimum a b ha m).comp ((continuous_apply i.succ).sub
    (continuous_apply i.castSucc))

private theorem mesh_gap_minimum_pos (a b : ℝ) (ha : 0 ≤ a) (m : ℕ) (g : StripCurve) :
    0 < stripMeshGapMinimum a b ha m g ↔
      ∀ j ∈ stripMeshSet a b m, 0 < g (stripMeshPoint m j) := by
  -- The selected finite set is nonempty and attains its minimum.
  have hc := ((Set.toFinite (stripMeshSet a b m)).image (fun j => g (stripMeshPoint m j))).isCompact
  constructor
  · intro h j hj
    exact h.trans_le (csInf_le hc.bddBelow ⟨j, hj, rfl⟩)
  · intro h
    obtain ⟨j, hj, he⟩ := hc.sInf_mem ((mesh_nonempty a b ha m).image _)
    change g (stripMeshPoint m j) = stripMeshGapMinimum a b ha m g at he
    rw [← he]
    exact h j hj

/-- Positivity of the finite mesh minimum is exactly the selected mesh
wall-and-order event in `avoidingWalkInterpolantLaw_reversed_selected_mesh_cond`
(the omitted §6 invariance-principle step for Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and
5.13). -/
theorem stripMeshRowMinimum_pos_iff (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (m : ℕ)
    (w : StripCurve) (p : Fin (n + 1) → StripCurve) :
    0 < stripMeshRowMinimum n a b ha m w p ↔
      ∀ j ∈ stripMeshSet a b m,
        (∀ i, w (stripMeshPoint m j) < p i (stripMeshPoint m j)) ∧
        StrictMono (fun i => p i (stripMeshPoint m j)) := by
  -- The finite family always has at least its first wall gap.
  let : Nonempty (Fin (n + 1) ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let F := fun i => stripMeshGapMinimum a b ha m (stripRowGapCurve n w p i)
  have hc : IsCompact (range F) := (Set.finite_range F).isCompact
  have hpos : 0 < stripMeshRowMinimum n a b ha m w p ↔ ∀ i, 0 < F i := by
    constructor
    · intro h i
      exact h.trans_le (csInf_le hc.bddBelow ⟨i, rfl⟩)
    · intro h
      obtain ⟨i, hi⟩ := hc.sInf_mem (range_nonempty F)
      change F i = stripMeshRowMinimum n a b ha m w p at hi
      rw [← hi]
      exact h i
  rw [hpos]
  constructor
  · intro h j hj
    constructor
    · intro i
      have hg := (mesh_gap_minimum_pos a b ha m _).mp (h (.inl i)) j hj
      simpa [F, stripRowGapCurve, ContinuousMap.sub_apply, sub_pos] using hg
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hg := (mesh_gap_minimum_pos a b ha m _).mp (h (.inr i)) j hj
      simpa [F, stripRowGapCurve, ContinuousMap.sub_apply, sub_pos] using hg
  · intro h i
    apply (mesh_gap_minimum_pos a b ha m _).mpr
    intro j hj
    cases i with
    | inl i => simpa [stripRowGapCurve, ContinuousMap.sub_apply, sub_pos] using (h j hj).1 i
    | inr i =>
      have ho := (Fin.strictMono_iff_lt_succ.mp (h j hj).2) i
      simpa [stripRowGapCurve, ContinuousMap.sub_apply, sub_pos] using ho

private theorem strip_gap_minimum_pos (a b : ℝ) (ha : 0 ≤ a) (g : StripCurve) :
    0 < stripGapMinimum a b ha g ↔ ∀ u ∈ stripGapSet a b, 0 < g u := by
  -- Compactness and nonemptiness give an attained strip minimum.
  have hc := (strip_compact a b).image g.continuous
  constructor
  · intro h u hu
    exact h.trans_le (csInf_le hc.bddBelow ⟨u, hu, rfl⟩)
  · intro h
    obtain ⟨u, hu, he⟩ := hc.sInf_mem ((strip_nonempty a b ha).image g)
    change g u = stripGapMinimum a b ha g at he
    rw [← he]
    exact h u hu

private theorem strip_row_minimum_le (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (w : StripCurve) (p : Fin (n + 1) → StripCurve) (i : Fin (n + 1) ⊕ Fin n)
    (u : StripWindow) (hu : u ∈ stripGapSet a b) :
    stripRowMinimum n a b ha w p ≤ stripRowGapCurve n w p i u := by
  -- Compare first with the indexed gap minimum, then with its value at u.
  apply (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩).trans
  exact csInf_le ((strip_compact a b).image (stripRowGapCurve n w p i).continuous).bddBelow ⟨u, hu,
    rfl⟩

/-- Positivity of the limiting finite minimum is the strict strip avoidance
event, by compact attainment and adjacent ordering in Lean’s derivation of
the omitted §6 step for Corwin–Hammond Lemma 2.7. -/
theorem stripRowMinimum_pos_iff (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (w : StripCurve) (p : Fin (n + 1) → StripCurve) :
    0 < stripRowMinimum n a b ha w p ↔
      ∀ u ∈ stripGapSet a b, (∀ i, w u < p i u) ∧ StrictMono (fun i => p i u) := by
  -- The finite family attains its minimum, and adjacent inequalities characterize order.
  let : Nonempty (Fin (n + 1) ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let F := fun i => stripGapMinimum a b ha (stripRowGapCurve n w p i)
  have hc : IsCompact (range F) := (Set.finite_range F).isCompact
  have hpos : 0 < stripRowMinimum n a b ha w p ↔ ∀ i, 0 < F i := by
    constructor
    · intro h i
      exact h.trans_le (csInf_le hc.bddBelow ⟨i, rfl⟩)
    · intro h
      obtain ⟨i, hi⟩ := hc.sInf_mem (range_nonempty F)
      change F i = stripRowMinimum n a b ha w p at hi
      rw [← hi]
      exact h i
  rw [hpos]
  constructor
  · intro h u hu
    constructor
    · intro i
      have hg := (strip_gap_minimum_pos a b ha _).mp (h (.inl i)) u hu
      simpa [F, stripRowGapCurve, ContinuousMap.sub_apply, sub_pos] using hg
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hg := (strip_gap_minimum_pos a b ha _).mp (h (.inr i)) u hu
      simpa [F, stripRowGapCurve, ContinuousMap.sub_apply, sub_pos] using hg
  · intro h i
    apply (strip_gap_minimum_pos a b ha _).mpr
    intro u hu
    cases i with
    | inl i => simpa [stripRowGapCurve, ContinuousMap.sub_apply, sub_pos] using (h u hu).1 i
    | inr i =>
      have ho := (Fin.strictMono_iff_lt_succ.mp (h u hu).2) i
      simpa [stripRowGapCurve, ContinuousMap.sub_apply, sub_pos] using ho

/-- The limiting finite minimum is almost surely nonzero under the coupled
bridge law, by `ae_normalizedBridge_strip_gaps_dichotomy` (the omitted §6 invariance-principle step
for Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and 5.13). -/
theorem ae_stripRowMinimum_ne_zero (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (x y : Fin (n + 1) → ℝ) (w : StripCurve) (c : ℝ) (hc : 0 < c)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxb : ∀ i, w ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, w ⟨1, by norm_num⟩ < y i) :
    ∀ᵐ z ∂(MeasureTheory.Measure.pi fun _ : Fin (n + 1) =>
        (standardWienerPathLaw : MeasureTheory.Measure NonnegativePath)),
      stripRowMinimum n a b ha w
        (fun i => normalizedBridgePath (x i) (y i) c (z i)) ≠ 0 := by
  -- A negative witness contradicts a zero minimum; otherwise all gaps are positive.
  filter_upwards [ae_normalizedBridge_strip_gaps_dichotomy x y w c hc hx hy hxb hyb a b] with z hz
  let p : Fin (n + 1) → StripCurve := fun i => normalizedBridgePath (x i) (y i) c (z i)
  change stripRowMinimum n a b ha w p ≠ 0
  intro he
  apply (ne_of_gt ((stripRowMinimum_pos_iff n a b ha w p).mpr ?_)) he
  intro u hu
  constructor
  · intro i
    rcases hz.1 i with hp | ⟨v, hv, hn⟩
    · exact hp u hu
    · have hm := strip_row_minimum_le n a b ha w p (.inl i) v hv
      change stripRowMinimum n a b ha w p ≤ p i v - w v at hm
      linarith
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    rcases hz.2 i.castSucc i.succ (Fin.castSucc_lt_succ) with hp | ⟨v, hv, hn⟩
    · exact hp u hu
    · have hm := strip_row_minimum_le n a b ha w p (.inr i) v hv
      change stripRowMinimum n a b ha w p ≤ p i.succ v - p i.castSucc v at hm
      linarith

/-- The unnormalized signed bounded-test integrals over the actual selected
mesh event converge to their strict strip counterparts. This combines
`ae_stripRowMinimum_ne_zero`, `map_physicalBridge_product_eq_normalized` and
`tendsto_positive_gap_integral` (the omitted §6 invariance-principle step for Corwin–Hammond Lemma
2.7; applications: Lemmas 5.9 and 5.13). -/
theorem tendsto_strip_selected_mesh_integral (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (L : ℝ≥0) (hL : 0 < L) (t : ℝ) (x y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (w : StripCurve) (ws : ℕ → StripCurve) (hw : Tendsto ws atTop (𝓝 w))
    (hxb : ∀ i, w ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, w ⟨1, by norm_num⟩ < y i)
    (Q : ℕ → MeasureTheory.ProbabilityMeasure (Fin (n + 1) → StripCurve))
    (P : MeasureTheory.ProbabilityMeasure (Fin (n + 1) → StripCurve))
    (hQ : Tendsto Q atTop (𝓝 P))
    (hP :
      let H : t + (L : ℝ) * 0 < t + (L : ℝ) * 1 := by
        have hp : (0 : ℝ) < L := by exact_mod_cast hL
        simp only [mul_zero, add_zero, mul_one]
        exact lt_add_of_pos_right t hp
      (P : MeasureTheory.Measure _) =
        (MeasureTheory.Measure.pi (fun i => (brownianBridgeLaw H (x i) (y i) standardWienerPathLaw :
          MeasureTheory.Measure C(Set.Icc (t + (L : ℝ) * 0) (t + (L : ℝ) * 1), ℝ)))).map
          (fun p i => (p i).comp (BrownianBridgeGibbs.affineIntervalTime L t)))
    (f : (Fin (n + 1) → StripCurve) →ᵇ ℝ) :
    let A := fun m => {p : Fin (n + 1) → StripCurve |
      ∀ j ∈ stripMeshSet a b (mesh m),
        (∀ i, ws m (stripMeshPoint (mesh m) j) < p i (stripMeshPoint (mesh m) j)) ∧
        StrictMono (fun i => p i (stripMeshPoint (mesh m) j))}
    let B := {p : Fin (n + 1) → StripCurve |
      ∀ u ∈ stripGapSet a b, (∀ i, w u < p i u) ∧ StrictMono (fun i => p i u)}
    (∀ m, MeasureTheory.Integrable f ((Q m : MeasureTheory.Measure _).restrict (A m))) ∧
    MeasureTheory.Integrable f ((P : MeasureTheory.Measure _).restrict B) ∧
    Tendsto (fun m => ∫ p in A m, f p ∂(Q m : MeasureTheory.Measure _)) atTop
      (𝓝 (∫ p in B, f p ∂(P : MeasureTheory.Measure _))) := by
  intro A B
  -- Transport the coupled bridge dichotomy to the physical bridge product law.
  let W : MeasureTheory.Measure (Fin (n + 1) → NonnegativePath) :=
    MeasureTheory.Measure.pi fun _ => (standardWienerPathLaw : MeasureTheory.Measure
      NonnegativePath)
  let c := Real.sqrt (L : ℝ)
  let T : (Fin (n + 1) → NonnegativePath) → (Fin (n + 1) → StripCurve) :=
    fun z i => normalizedBridgePath (x i) (y i) c (z i)
  have hmap : (P : MeasureTheory.Measure _) = W.map T :=
    hP.trans (map_physicalBridge_product_eq_normalized L hL t x y)
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    exact (measurable_normalizedBridgePath (x i) (y i) c).comp (measurable_pi_apply i)
  have hz : (P : MeasureTheory.Measure _) {p | stripRowMinimum n a b ha w p = 0} = 0 := by
    rw [hmap, MeasureTheory.Measure.map_apply hT
      (isClosed_eq (continuous_stripRowMinimum n a b ha w) continuous_const).measurableSet]
    have h := MeasureTheory.ae_iff.mp (ae_stripRowMinimum_ne_zero n a b ha x y w c
      (Real.sqrt_pos.2 (by exact_mod_cast hL)) hx hy hxb hyb)
    simpa only [W, T, preimage_ofPred_eq, not_ne_iff] using h
  -- Tightness and the finite-minimum estimate verify the cutoff hypotheses.
  have hclose : ∀ δ > 0, ∀ η > 0, ∃ C : Set (Fin (n + 1) → StripCurve), MeasurableSet C ∧
      (∀ᶠ m in atTop, (Q m : MeasureTheory.Measure _) Cᶜ < ENNReal.ofReal η ∧
        ∀ p ∈ C, |stripMeshRowMinimum n a b ha (mesh m) (ws m) p - stripRowMinimum n a b ha w p| <
          δ) := by
    intro δ hδ η hη
    obtain ⟨K, hK, hmass⟩ := weak_limit_common_compact Q P hQ η hη
    refine ⟨K, hK.measurableSet, ?_⟩
    filter_upwards [strip_mesh_row_minimum_uniform_on_compact n a b ha K hK mesh hmesh w ws hw δ hδ]
      with m hm
    exact ⟨hmass m, hm⟩
  have ht := tendsto_positive_gap_integral Q P hQ (stripRowMinimum n a b ha w)
    (fun m => stripMeshRowMinimum n a b ha (mesh m) (ws m))
    (continuous_stripRowMinimum n a b ha w)
    (fun m => continuous_stripMeshRowMinimum n a b ha (mesh m) (ws m)) hclose hz f
  -- Rewrite positive minima as the actual mesh and strip avoidance events.
  have hA (m : ℕ) : A m = {p | 0 < stripMeshRowMinimum n a b ha (mesh m) (ws m) p} := by
    ext p
    exact (stripMeshRowMinimum_pos_iff n a b ha (mesh m) (ws m) p).symm
  have hB : B = {p | 0 < stripRowMinimum n a b ha w p} := by
    ext p
    exact (stripRowMinimum_pos_iff n a b ha w p).symm
  simpa only [hA, hB] using ht

end PathLaws.DL
