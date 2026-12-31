/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStrongGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeLowerWallPositivity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeLawContinuity

/-! Positive acceptance for stopping-window bridge observations. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL
open BrownianBridgeGibbs

/-- The proper top-block observation has positive unit-window bridge acceptance.
The endpoints and wall are the actual affine readouts of the ordered outer
window. Source: `normalized_ordered_bridge_above_wall_pos` and
`rescaledMelonTopBlock_readout_ordered` (Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonTopBlock_proper_normalized_acceptance_pos {N k : ℕ}
    (hk : k ≤ N + 1) (hkpos : 0 < k) (hproper : k < N + 1)
    {A B : ℝ} (X : Fin (N + 1) → C(Set.Icc A B, ℝ))
    (hX : ∀ y, StrictMono fun i : Fin (N + 1) => X i.rev y)
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B})
    (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    let rows := fun i : Fin k => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p
    let wall := rescaledMelonAffineReadout (X (rescaledMelonLowerRow hproper).val) p
    let x := fun i => rows i ⟨0, by norm_num⟩
    let y := fun i => rows i ⟨1, by norm_num⟩
    0 < (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (x i, y i)))
      {z | (∀ i u, wall u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)} := by
  intro rows wall x y
  -- Simultaneous order supplies both ordered endpoint vectors and wall gaps.
  obtain ⟨hrows, hwall⟩ := rescaledMelonTopBlock_readout_ordered hk X hX p
  exact normalized_ordered_bridge_above_wall_pos hkpos T hT x y
    (hrows ⟨0, by norm_num⟩) (hrows ⟨1, by norm_num⟩) wall
    (hwall hproper ⟨0, hkpos⟩ ⟨0, by norm_num⟩)
    (hwall hproper ⟨0, hkpos⟩ ⟨1, by norm_num⟩)

/-- Full-block unit-window bridge acceptance is positive, using
`ordered_bridge_paths_pos` and the affine bridge time change
(Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonTopBlock_full_normalized_acceptance_pos {N k : ℕ}
    (hk : k ≤ N + 1) {A B : ℝ}
    (X : Fin (N + 1) → C(Set.Icc A B, ℝ))
    (hX : ∀ y, StrictMono fun i : Fin (N + 1) => X i.rev y)
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B})
    (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    let rows := fun i : Fin k => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p
    let x := fun i => rows i ⟨0, by norm_num⟩
    let y := fun i => rows i ⟨1, by norm_num⟩
    0 < (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (x i, y i)))
      {z | ∀ u, StrictMono (fun i => z i u)} := by
  classical
  intro rows x y
  -- The readouts give ordered endpoint vectors for the physical bridges.
  have hord := (rescaledMelonTopBlock_readout_ordered hk X hX p).1
  have hp := ordered_bridge_paths_pos T hT x y (hord ⟨0, by norm_num⟩)
    (hord ⟨1, by norm_num⟩)
  let F := fun z : Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => bridgeTimeChange hT (z i)
  let E := {z : Fin k → C(Icc (0 : ℝ) 1, ℝ) | ∀ u, StrictMono (fun i => z i u)}
  have hF : Measurable F := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply i)
  have hsub : {z : Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u, StrictMono (fun i => z i u)} ⊆ F ⁻¹' E := by
    intro z hz u
    exact hz (bridgeUnitTime hT u)
  -- Map each bridge to the unit interval without changing its variance.
  have hmap : (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).map F =
      Measure.pi (fun i => unitBridgeKernel standardWienerPathLaw
        (⟨(T : ℝ), hT⟩, (x i, y i))) := by
    rw [Measure.pi_map_pi (fun _ => (continuous_bridgeTimeChange hT).measurable.aemeasurable)]
    congr 1
    funext i
    simpa using map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT (x i) (y i)
  have hp' := hp.trans_le (measure_mono hsub)
  rw [← Measure.map_apply hF measurableSet_ordered_paths, hmap] at hp'
  exact hp'

/-- Full-block strict order is eventually stable under coupled bridge convergence.
This is the Kimi Low proof from `full-block-bridge-order-stability/Verify.lean`,
using `ae_normalizedBridge_gaps_dichotomy` for Corwin–Hammond (58). -/
theorem ae_normalizedBridge_full_order_eventually {n : ℕ}
    (x y : Fin n → ℝ) (c : ℝ)
    (xs ys : ℕ → Fin n → ℝ) (cs : ℕ → ℝ)
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hc : Filter.Tendsto cs Filter.atTop (nhds c))
    (hcpos : 0 < c) (hxo : StrictMono x) (hyo : StrictMono y) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ᶠ k in Filter.atTop,
        (∀ u, StrictMono (fun i => normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u)) ↔
        (∀ u, StrictMono (fun i => normalizedBridgePath (x i) (y i) c (w i) u)) := by
  -- Choose an auxiliary wall below every limiting endpoint.
  obtain ⟨b, hb⟩ : BddBelow (Set.range x ∪ Set.range y) :=
    ((Set.finite_range x).union (Set.finite_range y)).bddBelow
  let b' := b - 1
  have hxb (i : Fin n) : b' < x i := by
    apply lt_of_lt_of_le _ (hb (Or.inl ⟨i, rfl⟩))
    exact sub_one_lt b
  have hyb (i : Fin n) : b' < y i := by
    apply lt_of_lt_of_le _ (hb (Or.inr ⟨i, rfl⟩))
    exact sub_one_lt b
  -- The accepted gap dichotomy controls every limiting pair.
  filter_upwards [ae_normalizedBridge_gaps_dichotomy x y
    (ContinuousMap.const _ b') c hcpos hxo hyo
    (fun i => by simpa using hxb i) (fun i => by simpa using hyb i)] with w hw
  have hpath (i : Fin n) :
      Filter.Tendsto
        (fun k => normalizedBridgePath (xs k i) (ys k i) (cs k) (w i))
        Filter.atTop (nhds (normalizedBridgePath (x i) (y i) c (w i))) :=
    tendsto_normalizedBridgePath Filter.atTop
      (fun k => xs k i) (fun k => ys k i) cs (x i) (y i) c (w i)
      ((continuous_apply i).continuousAt.tendsto.comp hx)
      ((continuous_apply i).continuousAt.tendsto.comp hy) hc
  -- Uniform path convergence preserves each pairwise gap or crossing.
  have hpairs : ∀ᶠ k in Filter.atTop, ∀ i j, i < j →
      ((∀ u, normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u <
          normalizedBridgePath (xs k j) (ys k j) (cs k) (w j) u) ↔
       (∀ u, normalizedBridgePath (x i) (y i) c (w i) u <
          normalizedBridgePath (x j) (y j) c (w j) u)) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i < j
    · have hgood :
          (∀ u, 0 < normalizedBridgePath (x j) (y j) c (w j) u -
            normalizedBridgePath (x i) (y i) c (w i) u) ∨
          ∃ u, normalizedBridgePath (x j) (y j) c (w j) u -
            normalizedBridgePath (x i) (y i) c (w i) u < 0 := by
        rcases hw.2 i j hij with h | h
        · exact Or.inl fun u => sub_pos.mpr (h u)
        · obtain ⟨u, hu⟩ := h
          exact Or.inr ⟨u, sub_neg.mpr hu⟩
      filter_upwards [normalized_window_gap_eventually Filter.atTop _ _
        ((hpath j).sub (hpath i)) hgood] with k hk
      intro _
      simpa only [sub_apply, sub_pos] using hk
    · filter_upwards [] with k
      intro h
      exact (hij h).elim
  -- Pairwise comparisons are exactly strict order.
  filter_upwards [hpairs] with _ hk
  constructor
  · intro h u i j hij
    exact (hk i j hij).mp (fun u => h u hij) u
  · intro h u i j hij
    exact (hk i j hij).mpr (fun u => h u hij) u

/-- Full-block bounded test numerators converge by `ae_normalizedBridge_full_order_eventually`
and dominated convergence, as in Corwin–Hammond (58). -/
theorem tendsto_normalizedBridge_full_numerator {n : ℕ}
    (x y : Fin n → ℝ) (c : ℝ)
    (xs ys : ℕ → Fin n → ℝ) (cs : ℕ → ℝ)
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hc : Filter.Tendsto cs Filter.atTop (nhds c))
    (hcpos : 0 < c) (hxo : StrictMono x) (hyo : StrictMono y)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let μ : Measure (Fin n → NonnegativePath) :=
      Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        ∀ u, StrictMono (fun i => X i u)}
    let R := fun (a b : Fin n → ℝ) (s : ℝ) (w : Fin n → NonnegativePath) i =>
      normalizedBridgePath (a i) (b i) s (w i)
    (∀ k, Integrable (fun w => A.indicator test (R (xs k) (ys k) (cs k) w)) μ) ∧
    Integrable (fun w => A.indicator test (R x y c w)) μ ∧
    Filter.Tendsto (fun k => ∫ w, A.indicator test (R (xs k) (ys k) (cs k) w) ∂μ)
      Filter.atTop (nhds (∫ w, A.indicator test (R x y c w) ∂μ)) := by
  classical
  intro μ A R
  let F := fun k w => A.indicator test (R (xs k) (ys k) (cs k) w)
  let G := fun w => A.indicator test (R x y c w)
  have hm (a b : Fin n → ℝ) (s : ℝ) : Measurable (R a b s) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_normalizedBridgePath (a i) (b i) s).comp (measurable_pi_apply i)
  have hmeas (a z : Fin n → ℝ) (s : ℝ) :
      Measurable (fun w => A.indicator test (R a z s w)) :=
    (htest.measurable.indicator (measurableSet_ordered_paths)).comp (hm a z s)
  have hbound (a z : Fin n → ℝ) (s : ℝ) (w) :
      ‖A.indicator test (R a z s w)‖ ≤ M := by
    by_cases h : R a z s w ∈ A
    · simpa [h] using hM (R a z s w)
    · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (R a z s w))
      simpa [h] using hM0
  have hi (k) : Integrable (F k) μ := Integrable.of_bound
    (hmeas (xs k) (ys k) (cs k)).aestronglyMeasurable M
    (Filter.Eventually.of_forall (hbound (xs k) (ys k) (cs k)))
  have hg : Integrable G μ := Integrable.of_bound
    (hmeas x y c).aestronglyMeasurable M
    (Filter.Eventually.of_forall (hbound x y c))
  refine ⟨hi, hg, ?_⟩
  -- The tests converge pathwise, and the order indicators eventually agree.
  have hlim : ∀ᵐ w ∂μ, Filter.Tendsto (fun k => F k w) Filter.atTop (nhds (G w)) := by
    filter_upwards [ae_normalizedBridge_full_order_eventually x y c
      xs ys cs hx hy hc hcpos hxo hyo] with w hw
    have hr : Filter.Tendsto (fun k => R (xs k) (ys k) (cs k) w) Filter.atTop
        (nhds (R x y c w)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact tendsto_normalizedBridgePath Filter.atTop (fun k => xs k i) (fun k => ys k i)
        cs (x i) (y i) c (w i) ((continuous_apply i).continuousAt.tendsto.comp hx)
        ((continuous_apply i).continuousAt.tendsto.comp hy) hc
    by_cases h : R x y c w ∈ A
    · have he : ∀ᶠ k in Filter.atTop, F k w = test (R (xs k) (ys k) (cs k) w) := by
        filter_upwards [hw] with k hk
        have h' : R (xs k) (ys k) (cs k) w ∈ A := hk.mpr h
        simp [F, h']
      have hg' : G w = test (R x y c w) := by simp [G, h]
      rw [hg']
      exact (htest.continuousAt.tendsto.comp hr).congr' (he.mono fun _ e => e.symm)
    · have he : ∀ᶠ k in Filter.atTop, F k w = 0 := by
        filter_upwards [hw] with k hk
        have h' : R (xs k) (ys k) (cs k) w ∉ A := fun hh => h (hk.mp hh)
        simp [F, h']
      have hg' : G w = 0 := by simp [G, h]
      rw [hg']
      exact tendsto_const_nhds.congr' (he.mono fun _ e => e.symm)
  -- A constant integrable bound supplies dominated convergence.
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Filter.Eventually.of_forall fun k => (hi k).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall
      (hbound (xs k) (ys k) (cs k))
  · exact integrable_const M
  · exact hlim


/-- Full-block normalized coupled expectations converge at positive acceptance,
by `tendsto_normalizedBridge_full_numerator` (Corwin–Hammond (58)). -/
theorem tendsto_normalizedBridge_full_expectation {n : ℕ}
    (x y : Fin n → ℝ) (c : ℝ)
    (xs ys : ℕ → Fin n → ℝ) (cs : ℕ → ℝ)
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hc : Filter.Tendsto cs Filter.atTop (nhds c))
    (hcpos : 0 < c) (hxo : StrictMono x) (hyo : StrictMono y)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let μ : Measure (Fin n → NonnegativePath) :=
      Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        ∀ u, StrictMono (fun i => X i u)}
    let R := fun (a b : Fin n → ℝ) (s : ℝ) (w : Fin n → NonnegativePath) i =>
      normalizedBridgePath (a i) (b i) s (w i)
    0 < (∫ w, A.indicator (fun _ => (1 : ℝ)) (R x y c w) ∂μ) →
    (∀ k, Integrable (fun w => A.indicator test (R (xs k) (ys k) (cs k) w)) μ ∧
      Integrable (fun w => A.indicator (fun _ => (1 : ℝ)) (R (xs k) (ys k) (cs k) w)) μ) ∧
    Integrable (fun w => A.indicator test (R x y c w)) μ ∧
    Integrable (fun w => A.indicator (fun _ => (1 : ℝ)) (R x y c w)) μ ∧
    Filter.Tendsto
      (fun k => (∫ w, A.indicator test (R (xs k) (ys k) (cs k) w) ∂μ) /
        (∫ w, A.indicator (fun _ => (1 : ℝ)) (R (xs k) (ys k) (cs k) w) ∂μ))
      Filter.atTop (nhds ((∫ w, A.indicator test (R x y c w) ∂μ) /
        (∫ w, A.indicator (fun _ => (1 : ℝ)) (R x y c w) ∂μ))) := by
  intro μ A R hpos
  -- Apply dominated convergence to the test and to the constant-one test.
  have hn := tendsto_normalizedBridge_full_numerator x y c xs ys cs
    hx hy hc hcpos hxo hyo test htest M hM
  have hd := tendsto_normalizedBridge_full_numerator x y c xs ys cs
    hx hy hc hcpos hxo hyo (fun _ => 1) continuous_const 1 (by simp)
  -- Division is continuous at the positive limiting acceptance mass.
  exact ⟨fun k => ⟨hn.1 k, hd.1 k⟩, hn.2.1, hd.2.1,
    hn.2.2.div hd.2.2 (ne_of_gt hpos)⟩

/-- Coupled full-order indicator integrals transfer to the restricted law,
by `integral_map_of_stronglyMeasurable` and `integral_indicator`
(Corwin–Hammond, equation (58)). -/
theorem normalizedBridge_full_indicator_integrals {n : ℕ} (x y : Fin n → ℝ) (c : ℝ)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let μ : Measure (Fin n → NonnegativePath) :=
      Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
    let R := fun (w : Fin n → NonnegativePath) i => normalizedBridgePath (x i) (y i) c (w i)
    let Q := μ.map R
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => X i u)}
    Integrable (fun w => A.indicator test (R w)) μ ∧
    Integrable test (Q.restrict A) ∧
    (∫ w, A.indicator test (R w) ∂μ) = ∫ X in A, test X ∂Q := by
  intro μ R Q A
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    exact (measurable_normalizedBridgePath (x i) (y i) c).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_ordered_paths
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2
    inferInstance
  -- A bounded test and its indicator are integrable under the product law.
  have hq : Integrable test Q := Integrable.of_bound htest.aestronglyMeasurable M
    (Filter.Eventually.of_forall hM)
  have hi : Integrable (A.indicator test) Q := hq.indicator hA
  have hp : Integrable (fun w => A.indicator test (R w)) μ :=
    (integrable_map_measure (htest.measurable.indicator hA).aestronglyMeasurable
      hR.aemeasurable).1 hi
  refine ⟨hp, hq.integrableOn, ?_⟩
  -- Change variables to the coupled law, then restrict to the ordered event.
  rw [← integral_map_of_stronglyMeasurable hR
    (htest.stronglyMeasurable.indicator hA), integral_indicator hA]

/-- Full-block physical bridge expectations converge under the normalized
restriction, by `map_physicalBridge_product_eq_normalized` and
`tendsto_normalizedBridge_full_expectation` (Corwin–Hammond (58)). -/
theorem tendsto_physicalBridge_full_expectation {n : ℕ}
    (L : {l : ℝ≥0 // 0 < l}) (Ls : ℕ → {l : ℝ≥0 // 0 < l})
    (t : ℝ) (ts : ℕ → ℝ)
    (x y : Fin n → ℝ) (xs ys : ℕ → Fin n → ℝ)
    (hL : Filter.Tendsto (fun k => (Ls k : ℝ≥0) : ℕ → ℝ≥0) Filter.atTop (nhds (L : ℝ≥0)))
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hxo : StrictMono x) (hyo : StrictMono y)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        ∀ u, StrictMono (fun i => X i u)}
    let Q := fun (l : {l : ℝ≥0 // 0 < l}) (z : ℝ) (a b : Fin n → ℝ) =>
      let H : (z : ℝ) + (l.val : ℝ) * 0 < z + (l.val : ℝ) * 1 := by
        have hp : (0 : ℝ) < l.val := by exact_mod_cast l.property
        linarith
      (Measure.pi (fun i => (brownianBridgeLaw H (a i) (b i) standardWienerPathLaw :
        Measure C(Set.Icc (z + (l.val : ℝ) * 0) (z + (l.val : ℝ) * 1), ℝ)))).map
        (fun p i => (p i).comp (BrownianBridgeGibbs.affineIntervalTime l.val z))
    Integrable (fun _ => (1 : ℝ)) ((Q L t x y).restrict A) ∧
    (0 < (∫ _X in A, (1 : ℝ) ∂(Q L t x y)) →
      (∀ k, Integrable test ((Q (Ls k) (ts k) (xs k) (ys k)).restrict A) ∧
        Integrable (fun _ => (1 : ℝ)) ((Q (Ls k) (ts k) (xs k) (ys k)).restrict A)) ∧
      Integrable test ((Q L t x y).restrict A) ∧
      (∀ᶠ k in Filter.atTop, 0 < (∫ _X in A, (1 : ℝ) ∂(Q (Ls k) (ts k) (xs k) (ys k)))) ∧
      Filter.Tendsto
        (fun k => (∫ X in A, test X ∂(Q (Ls k) (ts k) (xs k) (ys k))) /
          (∫ _X in A, (1 : ℝ) ∂(Q (Ls k) (ts k) (xs k) (ys k)))) Filter.atTop
        (nhds ((∫ X in A, test X ∂(Q L t x y)) /
          (∫ _X in A, (1 : ℝ) ∂(Q L t x y))))) := by
  intro A Q
  let μ : Measure (Fin n → NonnegativePath) :=
    Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
  let R := fun (a b : Fin n → ℝ) (s : ℝ) (w : Fin n → NonnegativePath) i =>
    normalizedBridgePath (a i) (b i) s (w i)
  have hQ (l : {l : ℝ≥0 // 0 < l}) (z : ℝ) (a b : Fin n → ℝ) :
      Q l z a b = μ.map (R a b (Real.sqrt l.val)) :=
    map_physicalBridge_product_eq_normalized l.val l.property z a b
  have hi (l : {l : ℝ≥0 // 0 < l}) (z : ℝ) (a b : Fin n → ℝ)
      (f : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
      (hf : Continuous f) (B : ℝ) (hB : ∀ X, ‖f X‖ ≤ B) :
      Integrable f ((Q l z a b).restrict A) ∧
      (∫ w, A.indicator f (R a b (Real.sqrt l.val) w) ∂μ) =
        ∫ X in A, f X ∂(Q l z a b) := by
    rw [hQ]
    exact (normalizedBridge_full_indicator_integrals a b (Real.sqrt l.val) f hf B hB).2
  have hone := hi L t x y (fun _ => 1) continuous_const 1 (by simp)
  refine ⟨hone.1, fun hp => ?_⟩
  -- The numerator and acceptance integrals are those of the coupled law.
  have htesteq := hi L t x y test htest M hM
  have hseq (k) := hi (Ls k) (ts k) (xs k) (ys k) test htest M hM
  have hseqone (k) := hi (Ls k) (ts k) (xs k) (ys k) (fun _ => 1)
    continuous_const 1 (by simp)
  refine ⟨fun k => ⟨(hseq k).1, (hseqone k).1⟩, htesteq.1, ?_⟩
  -- Continuity of the square root converts convergence of positive lengths.
  have hs : Filter.Tendsto (fun k => Real.sqrt (Ls k).val) Filter.atTop
      (nhds (Real.sqrt L.val)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (NNReal.continuous_coe.continuousAt.tendsto.comp hL)
  have hspos : 0 < Real.sqrt (L.val : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast L.property)
  have hm := (tendsto_normalizedBridge_full_numerator x y (Real.sqrt L.val)
    xs ys (fun k => Real.sqrt (Ls k).val) hx hy hs hspos hxo hyo
    (fun _ => 1) continuous_const 1 (by simp)).2.2
  change Filter.Tendsto (fun k => ∫ w, A.indicator (fun _ => (1 : ℝ))
    (R (xs k) (ys k) (Real.sqrt (Ls k).val) w) ∂μ) Filter.atTop
      (nhds (∫ w, A.indicator (fun _ => (1 : ℝ)) (R x y (Real.sqrt L.val) w) ∂μ)) at hm
  simp only [(hseqone _).2, hone.2] at hm
  refine ⟨hm.eventually (eventually_gt_nhds hp), ?_⟩
  have ht := tendsto_normalizedBridge_full_expectation x y (Real.sqrt L.val)
    xs ys (fun k => Real.sqrt (Ls k).val) hx hy hs hspos hxo hyo test htest M hM
    (by rw [hone.2]; exact hp)
  have ht := ht.2.2.2
  change Filter.Tendsto (fun k =>
    (∫ w, A.indicator test (R (xs k) (ys k) (Real.sqrt (Ls k).val) w) ∂μ) /
    (∫ w, A.indicator (fun _ => (1 : ℝ)) (R (xs k) (ys k) (Real.sqrt (Ls k).val) w) ∂μ))
    Filter.atTop (nhds ((∫ w, A.indicator test (R x y (Real.sqrt L.val) w) ∂μ) /
    (∫ w, A.indicator (fun _ => (1 : ℝ)) (R x y (Real.sqrt L.val) w) ∂μ))) at ht
  simp only [(hseq _).2, (hseqone _).2, htesteq.2, hone.2] at ht
  exact ht

/-- A full-order normalized restriction has the acceptance quotient as its
integral, by `integral_smul_measure` (Corwin–Hammond (58)). -/
theorem integral_normalized_full_restriction {n : ℕ}
    (Q : Measure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
    (f : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ) :
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => X i u)}
    0 < Q A → Integrable f (Q.restrict A) →
    Integrable (fun _ => (1 : ℝ)) (Q.restrict A) →
    Integrable f ((Q A)⁻¹ • Q.restrict A) ∧
    (∫ X, f X ∂((Q A)⁻¹ • Q.restrict A)) =
      (∫ X in A, f X ∂Q) / (∫ _X in A, (1 : ℝ) ∂Q) := by
  intro A hp hf hone
  -- Positivity makes the inverse mass finite, preserving integrability.
  refine ⟨hf.smul_measure (ENNReal.inv_ne_top.mpr (ne_of_gt hp)), ?_⟩
  -- Scalar multiplication of the restricted measure gives the quotient.
  rw [integral_smul_measure, setIntegral_const]
  simp [Measure.real, ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Positive acceptance converts a convergent quotient of restricted integrals
into the corresponding normalized expectation limit, by
`integral_normalized_full_restriction` (Corwin–Hammond (58)). -/
theorem tendsto_full_normalized_restriction {n : ℕ}
    (Q : Measure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
    (Qs : ℕ → Measure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
    (f : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ) :
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => X i u)}
    (∀ k, Integrable f ((Qs k).restrict A) ∧
      Integrable (fun _ => (1 : ℝ)) ((Qs k).restrict A)) →
    Integrable f (Q.restrict A) → Integrable (fun _ => (1 : ℝ)) (Q.restrict A) →
    0 < (∫ _X in A, (1 : ℝ) ∂Q) →
    (∀ᶠ k in Filter.atTop, 0 < (∫ _X in A, (1 : ℝ) ∂(Qs k))) →
    Filter.Tendsto (fun k => (∫ X in A, f X ∂(Qs k)) /
      (∫ _X in A, (1 : ℝ) ∂(Qs k))) Filter.atTop
      (nhds ((∫ X in A, f X ∂Q) / (∫ _X in A, (1 : ℝ) ∂Q))) →
    (∀ k, Integrable f (((Qs k) A)⁻¹ • (Qs k).restrict A)) ∧
    Integrable f ((Q A)⁻¹ • Q.restrict A) ∧
    Filter.Tendsto (fun k => ∫ X, f X ∂(((Qs k) A)⁻¹ • (Qs k).restrict A))
      Filter.atTop (nhds (∫ X, f X ∂((Q A)⁻¹ • Q.restrict A))) := by
  intro A hi hf hone hp hps ht
  -- A positive integral implies positive acceptance mass.
  have hmass (P : Measure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
      (h : 0 < (∫ _X in A, (1 : ℝ) ∂P)) : 0 < P A := by
    by_contra hn
    have hz : P A = 0 := le_antisymm (not_lt.mp hn) bot_le
    have : (∫ _X in A, (1 : ℝ) ∂P) = 0 := by simp [Measure.real, hz]
    linarith
  -- Zero-mass restrictions vanish; positive masses preserve integrability.
  have hint (P : Measure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
      (h : Integrable f (P.restrict A)) : Integrable f ((P A)⁻¹ • P.restrict A) := by
    by_cases hz : P A = 0
    · rw [Measure.restrict_eq_zero.mpr hz, smul_zero]
      exact integrable_zero_measure
    · exact h.smul_measure (ENNReal.inv_ne_top.mpr hz)
  refine ⟨fun k => hint (Qs k) (hi k).1, hint Q hf, ?_⟩
  -- Identify the limiting integral and eventually each approximating integral.
  have he := (integral_normalized_full_restriction Q f (hmass Q hp) hf hone).2
  rw [he]
  apply ht.congr'
  filter_upwards [hps] with k hk
  exact ((integral_normalized_full_restriction (Qs k) f (hmass (Qs k) hk)
    (hi k).1 (hi k).2).2).symm

/-- Full-block physical bridge expectations under the actual normalized
restrictions converge, by `tendsto_physicalBridge_full_expectation` and
`tendsto_full_normalized_restriction` (Corwin–Hammond (58)). -/
theorem tendsto_physicalBridge_full_normalized_expectation {n : ℕ}
    (L : {l : ℝ≥0 // 0 < l}) (Ls : ℕ → {l : ℝ≥0 // 0 < l})
    (t : ℝ) (ts : ℕ → ℝ)
    (x y : Fin n → ℝ) (xs ys : ℕ → Fin n → ℝ)
    (hL : Filter.Tendsto (fun k => (Ls k : ℝ≥0) : ℕ → ℝ≥0) Filter.atTop (nhds (L : ℝ≥0)))
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hxo : StrictMono x) (hyo : StrictMono y)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        ∀ u, StrictMono (fun i => X i u)}
    let Q := fun (l : {l : ℝ≥0 // 0 < l}) (z : ℝ) (a b : Fin n → ℝ) =>
      let H : (z : ℝ) + (l.val : ℝ) * 0 < z + (l.val : ℝ) * 1 := by
        have hp : (0 : ℝ) < l.val := by exact_mod_cast l.property
        linarith
      (Measure.pi (fun i => (brownianBridgeLaw H (a i) (b i) standardWienerPathLaw :
        Measure C(Set.Icc (z + (l.val : ℝ) * 0) (z + (l.val : ℝ) * 1), ℝ)))).map
        (fun p i => (p i).comp (BrownianBridgeGibbs.affineIntervalTime l.val z))
    0 < (Q L t x y A) →
    (∀ k, Integrable test (((Q (Ls k) (ts k) (xs k) (ys k)) A)⁻¹ •
      (Q (Ls k) (ts k) (xs k) (ys k)).restrict A)) ∧
    Integrable test ((Q L t x y A)⁻¹ • (Q L t x y).restrict A) ∧
    Filter.Tendsto
      (fun k => ∫ X, test X ∂((((Q (Ls k) (ts k) (xs k) (ys k)) A)⁻¹) •
        (Q (Ls k) (ts k) (xs k) (ys k)).restrict A)) Filter.atTop
      (nhds (∫ X, test X ∂(((Q L t x y A)⁻¹) • (Q L t x y).restrict A))) := by
  intro A Q hp
  -- The physical quotient limit supplies all integrability and acceptance facts.
  have h := tendsto_physicalBridge_full_expectation L Ls t ts x y xs ys hL hx hy
    hxo hyo test htest M hM
  -- Its constant-one projection gives the limiting restricted-law integrability.
  have hone := h.1
  -- Finite probability mass turns positive acceptance mass into a positive real integral.
  have hpint : 0 < (∫ _X in A, (1 : ℝ) ∂(Q L t x y)) := by
    have hfinite : Q L t x y A ≠ ∞ := measure_ne_top _ _
    have hreal : 0 < ((Q L t x y A).toReal) := ENNReal.toReal_pos (ne_of_gt hp) hfinite
    simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] using hreal
  have hs := h.2 hpint
  -- Convert each quotient into its normalized restricted-law expectation.
  exact tendsto_full_normalized_restriction (Q L t x y)
    (fun k => Q (Ls k) (ts k) (xs k) (ys k)) test hs.1 hs.2.1 hone hpint hs.2.2.1 hs.2.2.2

/-- The unit-window law obtained by conditioning the independent bridges on the
actual top-block order event, using the normalized restriction in Corwin–Hammond
Definition 2.3 and equation (58). Positive acceptance is supplied by
`rescaledMelonTopBlock_proper_normalized_acceptance_pos` and
`rescaledMelonTopBlock_full_normalized_acceptance_pos`. -/
noncomputable def rescaledMelonTopBlockBridgeLaw {N k : ℕ} (hk : k ≤ N + 1)
    {A B : ℝ} (X : Fin (N + 1) → C(Icc A B, ℝ))
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B}) :
    Measure (Fin k → C(Icc (0 : ℝ) 1, ℝ)) :=
  let q := ⟨p.val, p.property.1, p.property.2.1.le, p.property.2.2⟩
  let z := fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) q
  let d : ℝ≥0 := ⟨p.val.2 - p.val.1, (sub_pos.mpr p.property.2.1).le⟩
  let Q := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
    (⟨(d : ℝ), sub_pos.mpr p.property.2.1⟩, (z i ⟨0, by norm_num⟩, z i ⟨1, by norm_num⟩))
  let E := {z : Fin k → C(Icc (0 : ℝ) 1, ℝ) |
    if hb : k < N + 1 then
      (∀ i u, rescaledMelonAffineReadout (X (rescaledMelonLowerRow hb).val) q u < z i u) ∧
        ∀ u, StrictMono fun i => z i u
    else ∀ u, StrictMono fun i => z i u}
  (Q E)⁻¹ • Q.restrict E

/-- Bounded continuous tests are integrable under the stopped bridge law.
Source: `integrable_rescaledMelon_normalized_restriction` (Corwin–Hammond (58)). -/
theorem integrable_rescaledMelonTopBlockBridgeLaw {N k : ℕ} (hk : k ≤ N + 1)
    {A B : ℝ} (X : Fin (N + 1) → C(Icc A B, ℝ))
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B})
    (f : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    Integrable f (rescaledMelonTopBlockBridgeLaw hk X p) := by
  -- The product of unit bridge kernels is finite, so conditioning preserves integrability.
  unfold rescaledMelonTopBlockBridgeLaw
  exact integrable_rescaledMelon_normalized_restriction _ _ f hf.measurable M hM

/-- The actual stopped bridge expectations converge by
`tendsto_rescaledMelon_proper_unit_expectation` and
`tendsto_physicalBridge_full_normalized_expectation` (Corwin–Hammond (58)). -/
theorem tendsto_rescaledMelonTopBlockBridgeLaw {N k : ℕ}
    (hk : k ≤ N + 1) (hkpos : 0 < k) {A B : ℝ}
    (X : Fin (N + 1) → C(Icc A B, ℝ)) (hX : ∀ u, StrictMono fun j => X (Fin.rev j) u)
    (p : ℕ → {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B})
    (q : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B})
    (hp : Filter.Tendsto (fun m => (p m).val) Filter.atTop (nhds q.val))
    (f : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hf : Continuous f)
    (C₀ : ℝ) (hf₀ : ∀ z, ‖f z‖ ≤ C₀) :
    (∀ m, Integrable f (rescaledMelonTopBlockBridgeLaw hk X (p m))) ∧
    Integrable f (rescaledMelonTopBlockBridgeLaw hk X q) ∧
    Filter.Tendsto (fun m => ∫ z, f z ∂rescaledMelonTopBlockBridgeLaw hk X (p m))
      Filter.atTop (nhds (∫ z, f z ∂rescaledMelonTopBlockBridgeLaw hk X q)) := by
  refine ⟨fun m => integrable_rescaledMelonTopBlockBridgeLaw hk X (p m) f hf C₀ hf₀,
    integrable_rescaledMelonTopBlockBridgeLaw hk X q f hf C₀ hf₀, ?_⟩
  let relax := fun (v : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B}) =>
    (⟨v.val, v.property.1, v.property.2.1.le, v.property.2.2⟩ : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧
        p.2 ≤ B})
  let d := fun (v : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B}) =>
    (⟨⟨v.val.2 - v.val.1, (sub_pos.mpr v.property.2.1).le⟩,
        by exact_mod_cast sub_pos.mpr v.property.2.1⟩ :
      {l : ℝ≥0 // 0 < l})
  let rows := fun v i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) (relax v)
  let x := fun v i => rows v i ⟨0, by norm_num⟩
  let y := fun v i => rows v i ⟨1, by norm_num⟩
  -- Uniform readout convergence supplies the endpoint vectors and the lower wall.
  have hr := tendsto_rescaledMelonAffineReadout X (relax ∘ p) (relax q)
    (tendsto_subtype_rng.mpr hp)
  have hend (u : Icc (0 : ℝ) 1) :
      Filter.Tendsto (fun m i => rows (p m) i u) Filter.atTop (nhds (fun i => rows q i u)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he : Continuous (fun g : C(Icc (0 : ℝ) 1, ℝ) => g u) := by fun_prop
    exact he.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hr) (rescaledMelonTopRow hk i).val)
  have hd : Filter.Tendsto (fun m => (d (p m)).val) Filter.atTop (nhds (d q).val) :=
    NNReal.tendsto_coe.mp ((continuous_snd.tendsto _ |>.comp hp).sub
      (continuous_fst.tendsto _ |>.comp hp))
  obtain ⟨ho, hw⟩ := rescaledMelonTopBlock_readout_ordered hk X hX (relax q)
  by_cases hb : k < N + 1
  · -- The proper block uses the actual lower row and positive acceptance.
    let wall := fun v => rescaledMelonAffineReadout (X (rescaledMelonLowerRow hb).val) (relax v)
    have h := tendsto_rescaledMelon_proper_unit_expectation (d q) (d ∘ p) (x q) (y q)
      (x ∘ p) (y ∘ p) (wall q) (wall ∘ p) hd (hend _) (hend _)
      ((tendsto_pi_nhds.mp hr) (rescaledMelonLowerRow hb).val) (ho _) (ho _) (hw hb · _) (hw hb · _)
      f hf C₀ hf₀ (rescaledMelonTopBlock_proper_normalized_acceptance_pos hk hkpos hb X hX
        (relax q) (d q).val (by exact_mod_cast (d q).property))
    simpa only [rescaledMelonTopBlockBridgeLaw, dite_eq_left hb, d, x, y, rows, wall, relax,
      Function.comp_def] using h.2.2
  · -- The full block uses mutual order with no lower row, retaining the actual duration.
    have h := tendsto_physicalBridge_full_normalized_expectation (d q) (d ∘ p) 0 (fun _ => 0)
      (x q) (y q) (x ∘ p) (y ∘ p) hd (hend _) (hend _) (ho _) (ho _) f hf C₀ hf₀
    dsimp only at h
    simp_rw [rescaledMelon_affineBridgeProduct_eq_unit] at h
    have hp₀ := rescaledMelonTopBlock_full_normalized_acceptance_pos hk X hX (relax q)
      (d q).val (by exact_mod_cast (d q).property)
    specialize h (by simpa only [x, y, rows] using hp₀)
    simpa only [rescaledMelonTopBlockBridgeLaw, dite_eq_right hb, d, x, y, rows, relax,
      Function.comp_def] using h.2.2

end PathLaws.DL
