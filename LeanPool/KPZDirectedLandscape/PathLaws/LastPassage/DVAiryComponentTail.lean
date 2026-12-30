/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAirySameLawClockReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVJammedFactorialTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVRigidityWindowUnionBound
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryIntervalJammedExponential
-- for the shared clock support
import all LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualRayFactorialMoments
import Mathlib.Analysis.Convex.Deriv

/-! # DV airy component tail -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs PathLaws.LastPassage AiryBridgeGraph AiryBridgeRepresentationLaw

local macro "AiryRectangularLimit(" P:term ")" : term =>
  `(∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
    ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw y rank hN) atTop
        (𝓝 (($P : ProbabilityMeasure LineEnsemble).map (fun f (i : Fin (k * r)) =>
          f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
            (y (finProdFinEquiv.symm i).1)))))

/-- The actual centered path source has both the full centered path marginal and
its one-clock jammed-count bound. This is the same-law specialization of
`exists_actual_centered_path_interval_source` and
`actual_airy_interval_jammed_factorial_moment` in Dauvergne–Virág (51)–(52). -/
theorem actual_centered_path_jammed_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ProbabilityMeasure LineEnsemble)
    (_hrect : AiryRectangularLimit(P))
    (s : ℝ),
    ∃ μ : Measure (AiryIntervalSource s),
      μ.map (fun L j => L.val j s) =
        ((P.map (fun L j => L j s + s ^ 2) : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) ∧
      μ.map Subtype.val = (P : Measure LineEnsemble).map
        (fun L j => L j + ContinuousMap.const ℝ (s ^ 2)) ∧
      IsProbabilityMeasure μ ∧
      ∀ (a L δ : ℝ) (_ha : 1 ≤ a) (hL : 0 ≤ L) (_hδ : 0 < δ)
        (m : ℕ) (_hm : 6 ≤ m),
        let hac : -a ≤ -a + L := le_add_of_nonneg_right hL
        (μ.map (intervalConfiguration s (-a) (-a + L) hac)).real
          {z | m ≤ 2 * coordinateJammed z.2.val δ} ≤
            (C * a ^ 2 * δ ^ 3 * L) ^ (m / 6) := by
  obtain ⟨K, hK, hmoment⟩ := actual_airy_interval_jammed_factorial_moment
  refine ⟨Real.exp 1 * K, by positivity, ?_⟩
  intro P hrect s
  obtain ⟨μ, hclock, hpath, hprob⟩ := exists_actual_centered_path_interval_source P hrect s
  refine ⟨μ, hclock, hpath, hprob, ?_⟩
  let : IsProbabilityMeasure μ := hprob
  intro a L δ ha hL hδ m hm hac
  by_cases hLpos : 0 < L
  · let ν := μ.map (intervalConfiguration s (-a) (-a + L) hac)
    let e := m / 6
    have he : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by dsimp [e]; omega)
    let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    -- Corollary 5.6 supplies the moment and its integrability on this same law.
    obtain ⟨hI, hmoment⟩ := hmoment s a L δ ha hLpos hδ (P.map (fun L j => L j s + s ^ 2))
      (actual_padded_singleton_clock_readout P hrect s) μ hclock e
    have hfac : (0 : ℝ) < e.factorial := by positivity
    -- Apply binomial Markov (51), then cancel the factor e^e by Stirling (52).
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * e) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    have hstirling : ((e : ℝ) / Real.exp 1)^e ≤ (e.factorial : ℝ) :=
      (le_mul_of_one_le_left (by positivity) hsqrt).trans (Stirling.le_factorial_stirling e)
    calc
      _ ≤ (∫ z, (((coordinateJammed z.2.val δ / 3).choose e * e.factorial : ℕ) : ℝ) ∂ν) /
          (e.factorial : ℝ) := configuration_jammed_tail_le_factorial_moment ν m hm hI
      _ ≤ (K * e * a^2 * δ^3 * L)^e / (e.factorial : ℝ) :=
        div_le_div_of_nonneg_right hmoment hfac.le
      _ ≤ _ := by
        apply (div_le_iff₀ hfac).2
        have h := mul_le_mul_of_nonneg_left hstirling
          (show 0 ≤ (Real.exp 1 * K * a^2 * δ^3 * L)^e by positivity)
        rw [← mul_pow] at h
        convert h using 2; field_simp
  · -- A configuration in a singleton has no pair of distinct points.
    obtain rfl : L = 0 := le_antisymm (le_of_not_gt hLpos) hL
    have hempty : {z : IntervalConfiguration (-a) (-a + 0) | m ≤ 2 * coordinateJammed z.2.val δ}
        = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => by
      have hpoint (i : Fin z.1) : z.2.val i = -a := by simpa using z.2.property.2 i
      have hzero : coordinateJammed z.2.val δ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
        rintro ⟨j, hj, _⟩
        exact hj (z.2.property.1.injective ((hpoint j).trans (hpoint i).symm))
      change m ≤ 2 * coordinateJammed z.2.val δ at hz
      omega
    rw [hempty, measureReal_empty]; positivity

/-- The actual singleton readout satisfies the uniform rank-rigidity estimate
`detrended_clock_rank_tail`, at every clock of the same padded path law. -/
theorem actual_padded_clock_rank_tail :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (P : ProbabilityMeasure LineEnsemble)
      (_hrect : AiryRectangularLimit(P))
      (s : ℝ) (i : ℕ+) (u : ℝ),
      β * Real.log ((i.val : ℝ) + 1) < u →
      ((P.map (fun L j => L j s + s ^ 2) : ProbabilityMeasure (ℕ → ℝ)) :
        Measure (ℕ → ℝ)).real {v |
          u * (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
            |v (i.val - 1) + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
              (i.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤ C * Real.exp (-u / 5) := by
  obtain ⟨β, C, hβ, hC, htail⟩ := detrended_clock_rank_tail
  refine ⟨β, C, hβ, hC, ?_⟩
  intro P hrect s i u hu
  exact htail s i u (P.map (fun L j => L j s + s ^ 2))
    (actual_padded_singleton_clock_readout P hrect s) hu

/-- The characterized actual clock laws give one measurable conull carrier
for a countable family of clocks. Its restricted measure maps back to the same
path law. Source: `actual_padded_clock_law_eq_characterized`. -/
theorem actual_finite_clock_carrier
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : AiryRectangularLimit(P))
    {ι : Type*} [Countable ι] (clock : ι → ℝ) :
    ∃ G : Set LineEnsemble, MeasurableSet G ∧
      (∀ L ∈ G, ∀ r, StrictAnti (fun j => L j (clock r) + (clock r)^2) ∧
        Tendsto (fun j => L j (clock r) + (clock r)^2) atTop atBot) ∧
      let μ := (P : Measure LineEnsemble).comap (Subtype.val : G → LineEnsemble)
      μ.map Subtype.val = (P : Measure LineEnsemble) ∧ IsProbabilityMeasure μ := by
  classical
  let S : Set (ℕ → ℝ) := {v | StrictAnti v ∧ Tendsto v atTop atBot}
  have hS : MeasurableSet S := measurableSet_ranked_clock_good
  let e (r : ι) (L : LineEnsemble) (j : ℕ) := L j (clock r) + (clock r)^2
  have he (r : ι) : Measurable (e r) := Measurable.of_eval fun j =>
    ((ContinuousMap.measurable_eval (clock r)).comp (measurable_pi_apply j)).add measurable_const
  let G : Set LineEnsemble := ⋂ r, (e r) ⁻¹' S
  have hG : MeasurableSet G := MeasurableSet.iInter fun r => hS.preimage (he r)
  have hae : ∀ᵐ L ∂(P : Measure LineEnsemble), L ∈ G := by
    have hall : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ r, e r L ∈ S := by
      apply ae_all_iff.mpr
      intro r
      obtain ⟨R, hR, _, hRP⟩ := actual_padded_clock_law_eq_characterized P hrect (clock r)
      have hs : (P : Measure LineEnsemble) ((e r) ⁻¹' S) = 1 := by
        rw [← Measure.map_apply (he r) hS]
        change ((P.map (e r) : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) S = 1
        rw [← hRP]
        exact (mem_ae_iff_prob_eq_one hS).1 hR
      exact (mem_ae_iff_prob_eq_one (hS.preimage (he r))).2 hs
    filter_upwards [hall] with L hL
    exact Set.mem_iInter.mpr hL
  let μ := (P : Measure LineEnsemble).comap (Subtype.val : G → LineEnsemble)
  have hmap : μ.map Subtype.val = (P : Measure LineEnsemble) :=
    (map_comap_subtypeVal (s := G) hG (P : Measure LineEnsemble)).trans
      (Measure.restrict_eq_self_of_ae_mem hae)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).1 (by
      rw [hmap]
      infer_instance)
  exact ⟨G, hG, fun L hL r => (Set.mem_iInter.mp hL r), hmap, hprob⟩

/-- On the actual finite-clock carrier, the physical grid and centered paths
provide the inputs to `component_rigidity_window_union_bound` (DV (49)). -/
theorem actual_grid_carrier_readout
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : AiryRectangularLimit(P))
    (n ℓ : ℕ) (t δ : ℝ) :
    let clock := meshTime t ℓ
    ∃ G : Set LineEnsemble, MeasurableSet G ∧
      let μ := (P : Measure LineEnsemble).comap (Subtype.val : G → LineEnsemble)
      μ.map Subtype.val = (P : Measure LineEnsemble) ∧ IsProbabilityMeasure μ ∧
      ∃ (x : ∀ ω : G, LegalFiber δ (adjacency δ (observations n ℓ t ω.val)))
        (centered : ∀ (_ω : G) r, AiryIntervalSource (clock r)),
        (∀ ω q r, (x ω).val q r = ω.val q.val (clock r)) ∧
        (∀ ω r j, (centered ω r).val j (clock r) = ω.val j (clock r) + (clock r)^2) ∧
        (∀ ω r, (centered ω r).val = fun j => ω.val j + ContinuousMap.const ℝ ((clock r)^2)) := by
  classical
  intro clock
  obtain ⟨G, hG, hsupport, hmap, hprob⟩ := actual_finite_clock_carrier P hrect clock
  refine ⟨G, hG, hmap, hprob, ?_⟩
  let x (ω : G) : LegalFiber δ (adjacency δ (observations n ℓ t ω.val)) := by
    refine ⟨_, rfl, ?_⟩
    intro r i j hij
    have h := (hsupport ω.val ω.property r).1 hij
    dsimp [clock, observations] at h ⊢
    linarith
  let centered (ω : G) (r : Fin (ℓ + 1)) : AiryIntervalSource (clock r) :=
    ⟨fun j => ω.val j + ContinuousMap.const ℝ ((clock r)^2), by
      simpa only [add_apply, ContinuousMap.const_apply] using hsupport ω.val ω.property r⟩
  exact ⟨x, centered, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩


private theorem measurableSet_component_grid (n ℓ m : ℕ) (δ : ℝ) :
    MeasurableSet {z : Fin n → Fin (ℓ + 1) → ℝ |
      ∃ v : Vertex n ℓ, m ≤ (componentRows (adjacency δ z) v).card} := by
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun v => ?_
  have hcard : Measurable (fun a : Vertex n ℓ → Vertex n ℓ → Bool =>
      (componentRows a v).card) := measurable_of_finite _
  exact measurableSet_le measurable_const (hcard.comp (measurable_adjacency δ))

/-- The component-row event has the same probability on the grid pushforward
as on the ensemble, by `measurable_observations` and `componentRows` (DV (47)). -/
theorem airy_component_event_grid_law (P : ProbabilityMeasure LineEnsemble)
    (n ℓ m : ℕ) (t δ : ℝ) :
    ((P : Measure LineEnsemble).map (observations n ℓ t)).real
      {z | ∃ v : Vertex n ℓ, m ≤ (componentRows (adjacency δ z) v).card} =
    (P : Measure LineEnsemble).real
      {f | ∃ v : Vertex n ℓ, m ≤ (componentRows (adjacency δ (observations n ℓ t f)) v).card} :=
  map_measureReal_apply (measurable_observations n ℓ t) (measurableSet_component_grid n ℓ m δ)

private theorem centered_source_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Measure LineEnsemble) {s : ℝ}
    (f : Ω → LineEnsemble) (hf : Measurable f) (hmap : μ.map f = P)
    (g : Ω → AiryIntervalSource s)
    (hg : ∀ ω, (g ω).val = fun j => f ω j + ContinuousMap.const ℝ (s ^ 2))
    (ν : Measure (AiryIntervalSource s))
    (hν : ν.map Subtype.val = P.map (fun L j => L j + ContinuousMap.const ℝ (s ^ 2))) :
    Measurable g ∧ μ.map g = ν := by
  let shift : LineEnsemble → LineEnsemble := fun L j => L j + ContinuousMap.const ℝ (s ^ 2)
  have hshift : Measurable shift :=
    Measurable.of_eval fun j => (measurable_pi_apply j).add measurable_const
  have heq : Subtype.val ∘ g = shift ∘ f := funext hg
  have hmeas : Measurable g := (heq ▸ hshift.comp hf).subtype_mk
  let support : Set LineEnsemble :=
    {L | StrictAnti (fun j => L j s) ∧ Tendsto (fun j => L j s) atTop atBot}
  have hs : MeasurableSet support :=
    measurableSet_ranked_clock_good.preimage (Measurable.of_eval fun j =>
      (ContinuousMap.measurable_eval s).comp (measurable_pi_apply j))
  refine ⟨hmeas, (MeasurableEmbedding.subtypeVal hs).map_injective ?_⟩
  change (μ.map g).map (Subtype.val : AiryIntervalSource s → LineEnsemble) = ν.map Subtype.val
  have hval : Measurable (Subtype.val : AiryIntervalSource s → LineEnsemble)
    := measurable_subtypeVal
  rw [Measure.map_map hval hmeas, heq, ← Measure.map_map hshift hf, hmap, hν]

private theorem rank_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Measure LineEnsemble)
    (f : Ω → LineEnsemble) (hf : Measurable f) (hmap : μ.map f = P)
    {n ℓ : ℕ} (clock : Fin (ℓ + 1) → ℝ) {κ b D : ℝ} :
    let e (r : Fin (ℓ + 1)) (L : LineEnsemble) (j : ℕ) := L j (clock r) + (clock r)^2
    let T (q : Fin n) : Set (ℕ → ℝ) :=
      {v | |v q.val + κ * ((q.val + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)| <
        b * ((q.val + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (n + 1)}
    (∀ q r, (P.map (e r)).real (T q)ᶜ ≤ D) →
      μ.real {ω | ∀ q r, e r (f ω) ∈ T q}ᶜ ≤ (n : ℝ) * (ℓ + 1) * D := by
  intro e T htail
  have hT (q : Fin n) : MeasurableSet (T q) :=
    measurableSet_lt ((measurable_pi_apply q.val).add measurable_const).abs measurable_const
  have he (r : Fin (ℓ + 1)) : Measurable (e r) := Measurable.of_eval fun j =>
    ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply j)).add measurable_const
  rw [show {ω | ∀ q r, e r (f ω) ∈ T q}ᶜ =
      ⋃ (q : Fin n) (r : Fin (ℓ + 1)), (e r ∘ f) ⁻¹' (T q)ᶜ by ext ω; simp]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _q : Fin n, ∑ _r : Fin (ℓ + 1), D := by
      refine Finset.sum_le_sum fun q _ => (measureReal_iUnion_fintype_le _).trans ?_
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← map_measureReal_apply ((he r).comp hf) (hT q).compl, ← Measure.map_map (he r) hf, hmap]
      exact htail q r
    _ = _ := by simp [mul_assoc]

/-- The actual component event is bounded by the same-law rigidity and jammed
tails from `actual_padded_clock_rank_tail` and `actual_centered_path_jammed_tail`
in the confined windows of `component_rigidity_window_union_bound` (DV (49)–(52)). -/
theorem airy_component_rigidity_window_bound :
    ∃ β D K : ℝ, 0 < β ∧ 0 < D ∧ 0 < K ∧
      ∀ (P : ProbabilityMeasure LineEnsemble)
      (_hrect : AiryRectangularLimit(P))
      (n ℓ m : ℕ) (t δ b : ℝ), 6 ≤ m → 0 < δ → 0 ≤ b →
      β * Real.log (n + 1) < b * Real.log (n + 1) →
      let κ : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
      let A (i : ℕ) := κ * (i : ℝ) ^ ((2 : ℝ) / 3) +
        b * (i : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (n + 1)
      let W (i j : ℕ) := κ * m * (i : ℝ) ^ (-(1 : ℝ) / 3) +
        2 * b * (j : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (n + 1)
      (P : Measure LineEnsemble).real {f | ∃ v : Vertex n ℓ,
        m ≤ (componentRows (adjacency δ (observations n ℓ t f)) v).card} ≤
          (n : ℝ) * (ℓ + 1) * (D * Real.exp (-(b * Real.log (n + 1)) / 5)) +
          ∑ q : {q : Fin n // m ≤ q.val + 1}, ∑ _r : Fin (ℓ + 1),
            (K * A (q.val.val + 1)^2 * δ^3 * W (q.val.val + 1) (q.val.val + 1 - m +
                1))^(m / 6) := by
  classical
  obtain ⟨β, D, hβ, hD, hrank⟩ := actual_padded_clock_rank_tail
  obtain ⟨K, hK, hjammed⟩ := actual_centered_path_jammed_tail
  refine ⟨β, D, K, hβ, hD, hK, ?_⟩
  intro P hrect n ℓ m t δ b hm hδ hb hbβ κ A W
  let clock := meshTime t ℓ
  let graph (f : LineEnsemble) := adjacency δ (observations n ℓ t f)
  obtain ⟨G, _, hmap, hprob, x, centered, hread, hcenter, hfull⟩ :=
    actual_grid_carrier_readout P hrect n ℓ t δ
  let μ := (P : Measure LineEnsemble).comap (Subtype.val : G → LineEnsemble)
  let : IsProbabilityMeasure μ := hprob
  let incl : G → LineEnsemble := Subtype.val
  have hincl : Measurable incl := measurable_subtypeVal
  -- Apply the graph reduction on the joint finite-clock carrier.
  have hbound := component_rigidity_window_union_bound μ (fun ω => graph (incl ω))
    x clock incl centered hread hcenter hm hb
  have hE : MeasurableSet {f : LineEnsemble | ∃ v : Vertex n ℓ,
      m ≤ (componentRows (graph f) v).card} :=
    (measurableSet_component_grid n ℓ m δ).preimage (measurable_observations n ℓ t)
  have htransfer := map_measureReal_apply (μ := μ) hincl hE
  rw [hmap] at htransfer
  refine htransfer.le.trans (hbound.trans ?_)
  apply add_le_add
  · -- Apply the rank tail after transporting each physical readout to the detrended clock.
    simp only [hread]
    apply rank_failure_bound μ (P : Measure LineEnsemble) incl hincl hmap clock
    intro q r
    let i : ℕ+ := ⟨q.val + 1, Nat.succ_pos _⟩
    have hlog : Real.log ((i.val : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by
        exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt q.isLt) 1)
    have hu := (mul_le_mul_of_nonneg_left hlog hβ.le).trans_lt hbβ
    have ht := hrank P hrect (clock r) i (b * Real.log (n + 1)) hu
    have hi : i.val = q.val + 1 := rfl
    rw [hi, Nat.add_sub_cancel, mul_right_comm b (Real.log ((n : ℝ) + 1))] at ht
    simp only [Set.compl_ofPred, not_lt]; exact ht
  · -- The centered carrier and the factorial tail have identical full path pushforwards.
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
    let i := q.val.val + 1
    let j := i - m + 1
    have hκ : 1 ≤ κ := Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    have hi : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le q.val.val)
    have hlog := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))
    have hA : 1 ≤ A i := by
      have hbase : 1 ≤ κ * (i : ℝ) ^ ((2 : ℝ) / 3) :=
        one_le_mul_of_one_le_of_one_le hκ (Real.one_le_rpow hi (by norm_num))
      exact hbase.trans (le_add_of_nonneg_right (by positivity))
    have hW : 0 ≤ W i j := by positivity
    obtain ⟨ν, _, hν, _, htail⟩ := hjammed P hrect (clock r)
    obtain ⟨hcentered, hsame⟩ :=
      centered_source_map_eq μ (P : Measure LineEnsemble) incl hincl hmap
        (fun ω => centered ω r) (fun ω => hfull ω r) ν hν
    let interval := intervalConfiguration (clock r) (-A i) (-A i + W i j)
      (le_add_of_nonneg_right hW)
    let J := {z : IntervalConfiguration (-A i) (-A i + W i j) |
      m ≤ 2 * coordinateJammed z.2.val δ}
    have hJ : MeasurableSet J :=
      measurableSet_le measurable_const (measurable_const.mul (measurable_configurationJammed δ))
    have hinterval : Measurable interval := measurable_intervalConfiguration _ _ _ _
    -- Restrict at the same clock before evaluating the jammed event.
    have hJmap := map_measureReal_apply (μ := μ) (hinterval.comp hcentered) hJ
    rw [← Measure.map_map hinterval hcentered, hsame] at hJmap
    exact hJmap.ge.trans (htail (A i) (W i j) δ hA hW hδ m hm)

/-- The inverse-rank bound in the paragraph after Dauvergne–Virág (52) is
the secant inequality for the convex function `r ↦ r ^ (-1/3)` on `[1,i]`. -/
private theorem inverse_rank_secant {i j : ℝ} (hi : 1 < i) (hj : 1 ≤ j) (hji : j ≤ i) :
    j^(-(1 : ℝ) / 3) ≤ i^(-(1 : ℝ) / 3) + (i - j) / (i - 1) := by
  let p := -(1 : ℝ) / 3
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x^p) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (f' := fun x => p * x^(p - 1)) (f'' := fun x => p * ((p - 1) * x^((p - 1) - 1)))
      ?_ ?_ ?_ ?_
    · exact fun _ hx =>
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).continuousAt.continuousWithinAt
    all_goals simp only [isOpen_Ioi.interior_eq]
    · exact fun _ hx => (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).hasDerivWithinAt
    · exact fun _ hx =>
        ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul p).hasDerivWithinAt
    · intro x hx
      rw [← mul_assoc]; exact mul_nonneg (by norm_num [p]) (Real.rpow_nonneg (le_of_lt hx) _)
  let θ := (i - j) / (i - 1)
  have hden : 0 < i - 1 := sub_pos.mpr hi
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hji) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).2 (by linarith)
  have hpoint : (1 - θ) * i + θ = j := by dsimp [θ]; field_simp; ring
  have hsec := hconv.2 (zero_lt_one.trans hi) (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul, mul_one, hpoint, Real.one_rpow] at hsec
  exact hsec.trans (add_le_add (mul_le_of_le_one_left
    (Real.rpow_nonneg (zero_lt_one.trans hi).le p) (sub_le_self 1 hθ0)) le_rfl)

/-- The window product bound in Dauvergne–Virág (52) and the paragraph after
it, using the secant bound on the lower rank to estimate the width. -/
private theorem component_window_scale {n m i j : ℕ} {κ d Q B : ℝ}
    (hm : 2 ≤ m) (hmi : m ≤ i) (hin : i ≤ n) (hj : j = i - m + 1)
    (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hQ : 1 ≤ Q) (hB : 0 ≤ B)
    (hBQ : B ≤ d * m * Q) :
    (κ * (i : ℝ)^((2 : ℝ) / 3) + B * (i : ℝ)^(-(1 : ℝ) / 3))^2 *
      (κ * m * (i : ℝ)^(-(1 : ℝ) / 3) + 2 * B * (j : ℝ)^(-(1 : ℝ) / 3)) ≤
      4 * (κ + 4*d)^3 * n * (m : ℝ)^((4 : ℝ) / 3) * Q^3 := by
  let U := (κ + 4*d) * Q
  let p := (2 : ℝ) / 3
  let q := -(1 : ℝ) / 3
  let w := ((m : ℝ) - 1) / ((i : ℝ) - 1)
  have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast hm.trans hmi
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hi : (0 : ℝ) < i := by linarith
  have hm' : (m : ℝ) ≤ i := by exact_mod_cast hmi
  have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hwidthCoeff : κ + 2 * d * Q ≤ U := by dsimp [U]; nlinarith
  -- Bound the left endpoint by a multiple of i^(2/3), using m ≤ i.
  have hA : κ * (i : ℝ)^p + B * (i : ℝ)^q ≤ U * (i : ℝ)^p := by
    have hBi : B ≤ d * Q * i := by rw [mul_right_comm d Q]; exact hBQ.trans (by gcongr)
    have hip : (i : ℝ) * (i : ℝ)^q = (i : ℝ)^p := by
      rw [← show 1 + q = p by norm_num [p, q], Real.rpow_add hi, Real.rpow_one]
    calc
      _ ≤ κ * (i : ℝ)^p + (d * Q * i) * (i : ℝ)^q := by gcongr
      _ = (κ + d * Q) * (i : ℝ)^p := by rw [mul_assoc (d * Q), hip]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  -- Insert the secant bound into the upper estimate for the width ℓ_i.
  have hInv : (j : ℝ)^q ≤ (i : ℝ)^q + w := by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hji : (j : ℝ) ≤ i := by exact_mod_cast (show j ≤ i by omega)
    have hj' : (i : ℝ) - j = m - 1 := by rw [hj, Nat.cast_add, Nat.cast_sub hmi]; norm_num; ring
    simpa only [hj'] using inverse_rank_secant (show (1 : ℝ) < i by linarith) hj1 hji
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hm1) (by linarith)
  have hwidth : κ * m * (i : ℝ)^q + 2 * B * (j : ℝ)^q ≤ U * m * ((i : ℝ)^q + w) := by
    calc
      _ ≤ κ * m * ((i : ℝ)^q + w) + 2 * (d * m * Q) * ((i : ℝ)^q + w) := by
        gcongr; exact le_add_of_nonneg_right hw
      _ = (κ + 2 * d * Q) * m * ((i : ℝ)^q + w) := by ring
      _ ≤ _ := by gcongr
  -- The two terms after multiplication are controlled by i and 2m i^(1/3).
  have hpower : ((i : ℝ)^p)^2 * (i : ℝ)^q = i := by
    rw [← Real.rpow_mul_natCast hi.le, ← Real.rpow_add hi]; norm_num [p, q]
  have hcorrection : ((i : ℝ)^p)^2 * w ≤ 2 * m * (i : ℝ)^((1 : ℝ) / 3) := by
    have hw' : (i : ℝ) * w ≤ 2 * m := by
      dsimp [w]; rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℝ) < i - 1)]
      nlinarith [mul_nonneg (show 0 ≤ (i : ℝ) - 2 by linarith) (show 0 ≤ (m : ℝ) by positivity)]
    have hip := Real.rpow_add hi ((1 : ℝ) / 3) 1
    rw [Real.rpow_one] at hip
    rw [← Real.rpow_mul_natCast hi.le, show p * (2 : ℕ) = (1 : ℝ) / 3 + 1 by norm_num [p],
      hip, mul_assoc]
    convert mul_le_mul_of_nonneg_left hw' (Real.rpow_nonneg hi.le (1 / 3)) using 1; ring
  have hmPow : (m : ℝ) ≤ (m : ℝ)^((4 : ℝ) / 3) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hm1 (show (1 : ℝ) ≤ 4 / 3 by norm_num)
  have hmix : (m : ℝ)^((2 : ℝ) / 3) * (i : ℝ)^((1 : ℝ) / 3) ≤ n := by
    calc
      _ ≤ (i : ℝ)^((2 : ℝ) / 3) * (i : ℝ)^((1 : ℝ) / 3) := by gcongr
      _ = i := by rw [← Real.rpow_add hi]; norm_num
      _ ≤ _ := hin'
  have hprod : (m : ℝ) * ((i : ℝ) + 2 * m * (i : ℝ)^((1 : ℝ) / 3)) ≤
      4 * n * (m : ℝ)^((4 : ℝ) / 3) := by
    have hm2 : (m : ℝ)^2 = (m : ℝ)^((4 : ℝ) / 3) * (m : ℝ)^((2 : ℝ) / 3) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < m)]; norm_num [Real.rpow_ofNat]
    have hmain := mul_le_mul hmPow hin' hi.le (by positivity)
    have hcorr := mul_le_mul_of_nonneg_left hmix (Real.rpow_nonneg (Nat.cast_nonneg m) (4 / 3))
    rw [← mul_assoc, ← hm2] at hcorr
    nlinarith only [hmain, hcorr, show 0 ≤ (n : ℝ) * (m : ℝ)^((4 : ℝ) / 3) by positivity]
  calc
    _ ≤ (U * (i : ℝ)^p)^2 * (U * m * ((i : ℝ)^q + w)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hA _) hwidth (by positivity) (by positivity)
    _ = U^3 * (m * ((((i : ℝ)^p)^2 * (i : ℝ)^q) + (((i : ℝ)^p)^2 * w))) := by ring
    _ ≤ U^3 * (m * (i + 2 * m * (i : ℝ)^((1 : ℝ) / 3))) := by rw [hpower]; gcongr
    _ ≤ U^3 * (4 * n * (m : ℝ)^((4 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by dsimp [U]; ring

/-- Dauvergne–Virág Proposition 5.9, (47), for the actual parabolic Airy grid
at physical spacing `ε * n^(-1/3)`. The component size counts rows. -/
theorem airy_component_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ProbabilityMeasure LineEnsemble)
      (_hrect : AiryRectangularLimit(P))
      (n ℓ : ℕ) (_hn : 2 ≤ n) (_hℓ : 1 ≤ ℓ) (t : ℝ) (_ht : 0 < t)
      (ε : ℝ) (_hε : 0 < ε) (_hε₁ : ε ≤ 1) (m : ℕ),
      let δ := ε * (n : ℝ) ^ (-(1 : ℝ) / 3)
      (P : Measure LineEnsemble).real {f | ∃ v : Vertex n ℓ,
        m ≤ (componentRows (adjacency δ (observations n ℓ t f)) v).card} ≤
          (ℓ : ℝ) * n * (C * m * Real.log (n / ε))^m * ε^(3 * (m / 6)) := by
  obtain ⟨β, D, K, hβ, hD, hK, hbound⟩ := airy_component_rigidity_window_bound
  let κ : ℝ := (3 * Real.pi / 2)^((2 : ℝ) / 3)
  let d := β + 1 + 15
  let H := max 1 (4 * K * (κ + 4*d)^3)
  let F := max 1 (2 * (D + 1))
  have hH : 1 ≤ H := le_max_left _ _
  have hF : 1 ≤ F := le_max_left _ _
  refine ⟨2 * F * H, by positivity, ?_⟩
  intro P hrect n ℓ hn hℓ t _ ε hε hε₁ m δ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hn0 : (0 : ℝ) < n := by linarith
  let Q := 2 * Real.log (n / ε)
  have hQ : 1 ≤ Q := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      ((le_div_iff₀ hε).2 (show (2 : ℝ) * ε ≤ n by linarith))
    have hhalf := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hhalf
    dsimp [Q]
    linarith
  let e := m / 6
  have hexp : 3 * e ≤ m := by
    have := Nat.div_mul_le_self m 6
    omega
  have hfactor : (2 * F * H) * m * Real.log (n / ε) = F * (H * m * Q) := by dsimp [Q]; ring
  rw [hfactor]
  -- The component count is at most n, and small m uses total mass one.
  by_cases hmn : m ≤ n
  swap
  · have hempty : {f : LineEnsemble | ∃ v : Vertex n ℓ,
        m ≤ (componentRows (adjacency δ (observations n ℓ t f)) v).card} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro f ⟨v, hv⟩
      exact hmn (hv.trans (by simpa using Finset.card_le_univ (componentRows _ v)))
    rw [hempty, measureReal_empty]
    positivity
  by_cases hm : 6 ≤ m
  swap
  · have he : e = 0 := Nat.div_eq_of_lt (by omega)
    change _ ≤ (ℓ : ℝ) * n * (F * (H * m * Q))^m * ε^(3 * e)
    rw [he, mul_zero, pow_zero, mul_one]
    refine measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hℓ1 (by linarith)) ?_)
    rcases m with _ | m
    · simp
    · have hm1 : (1 : ℝ) ≤ (m.succ : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hF
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH hm1) hQ))
  -- Choose the confinement parameter in (50), with strict eligibility at every rank.
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  let γ := -Real.log ε / Real.log n
  let b := max (β + 1) (15 * γ * e)
  let B := b * Real.log (n + 1)
  have hnlog := Real.log_pos (show (1 : ℝ) < n by linarith)
  have hlog := Real.log_le_log hn0 (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
  have hεlog := Real.log_nonpos hε.le hε₁
  have hγ : 0 ≤ γ := div_nonneg (neg_nonneg.mpr hεlog) hnlog.le
  have hγlog : γ * Real.log n = -Real.log ε := div_mul_cancel₀ _ hnlog.ne'
  have hbβ : β < b := (lt_add_one β).trans_le (le_max_left _ _)
  have hb : 0 ≤ b := hβ.le.trans hbβ.le
  have hBQ : B ≤ d * m * Q := by
    have hlog₂ : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (by positivity : 0 < (n : ℝ) + 1) (show (n : ℝ) + 1 ≤ n^2 by nlinarith)
    have hQeq : Q = 2 * (Real.log n - Real.log ε) := by dsimp [Q]; rw [Real.log_div hn0.ne' hε.ne']
    have he : (e : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m 6
    dsimp only [B, b]
    rw [max_mul_of_nonneg _ _ (hnlog.le.trans hlog)]
    apply max_le
    · calc
        _ ≤ (β + 1) * Q := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by dsimp [d]; gcongr; nlinarith
    · calc
        _ ≤ 15 * γ * e * (2 * Real.log n) := by gcongr
        _ = 15 * e * (2 * (-Real.log ε)) := by
          calc
            _ = 15 * e * (2 * (γ * Real.log n)) := by ring
            _ = _ := by rw [hγlog]
        _ ≤ _ := by dsimp [d]; gcongr <;> linarith
  have hdecay : Real.exp (-B / 5) ≤ ε^(3 * e) := by
    rw [← Real.exp_log (pow_pos hε _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
    have hlow : 15 * e * (-Real.log ε) ≤ B := by
      calc
        _ = (15 * γ * e) * Real.log n := by rw [← hγlog]; ring
        _ ≤ _ := mul_le_mul (le_max_right _ _) hlog hnlog.le (by positivity)
    linarith
  have hB : 0 ≤ B := mul_nonneg hb (hnlog.le.trans hlog)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδcube : δ^3 = ε^3 * (n : ℝ)⁻¹ := by
    rw [show δ = ε * (n : ℝ)^(-(1 : ℝ) / 3) from rfl, mul_pow, ← Real.rpow_mul_natCast hn0.le]
    norm_num [Real.rpow_neg_one]
  have h := hbound P hrect n ℓ m t δ b hm hδ hb (mul_lt_mul_of_pos_right hbβ (hnlog.trans_le hlog))
  let M := H * m * Q
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH hm1) hQ
  have hjam (i : ℕ) (hmi : m ≤ i) (hin : i ≤ n) :
      (K * (κ * (i : ℝ)^((2 : ℝ) / 3) + B * (i : ℝ)^(-(1 : ℝ) / 3))^2 * δ^3 *
        (κ * m * (i : ℝ)^(-(1 : ℝ) / 3) + 2 * B * ((i - m + 1 : ℕ) : ℝ)^(-(1 : ℝ) / 3)))^e
        ≤ M^m * ε^(3 * e) := by
    have hw := component_window_scale (by omega : 2 ≤ m) hmi hin rfl
      (κ := κ) (by dsimp [κ]; positivity) (by dsimp [d]; positivity) hQ hB hBQ
    have hmPow : (m : ℝ)^((4 : ℝ) / 3) ≤ (m : ℝ)^3 := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hm1
        (show (4 : ℝ) / 3 ≤ (3 : ℕ) by norm_num)
    refine (pow_le_pow_left₀ (by dsimp [κ]; positivity) (b := M^3 * ε^3) ?_ e).trans ?_
    · rw [hδcube]
      calc
        _ = (K * ε^3 * (n : ℝ)⁻¹) * (_^2 * _) := by ring
        _ ≤ (K * ε^3 * (n : ℝ)⁻¹) * (4 * (κ + 4*d)^3 * n * (m : ℝ)^((4 : ℝ) / 3) * Q^3) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
        _ = (4 * K * (κ + 4*d)^3) * (m : ℝ)^((4 : ℝ) / 3) * Q^3 * ε^3 := by
          field_simp
        _ ≤ M^3 * ε^3 := by
          have hH' : 4 * K * (κ + 4*d)^3 ≤ H^3 :=
            (le_max_right _ _).trans (le_self_pow₀ hH (by decide))
          have hbase := mul_le_mul hH' hmPow (by positivity) (by positivity)
          have hprod := mul_le_mul_of_nonneg_right hbase (pow_nonneg (zero_le_one.trans hQ) 3)
          exact mul_le_mul_of_nonneg_right (by simpa only [M, mul_pow] using hprod) (by positivity)
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hexp) (by positivity)
  -- Sum over at most n terminating ranks and ℓ+1 endpoint clocks.
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdecay hD.le) (by positivity))
    (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun _ _ =>
      show _ ≤ M^m * ε^(3 * e) from ?_)).trans ?_)
  · convert hjam (q.val.val + 1) q.property (Nat.succ_le_of_lt q.val.isLt) using 2;
      dsimp [B]; ring
  · have hcard : (Fintype.card {q : Fin n // m ≤ q.val + 1} : ℝ) ≤ n := by
      exact_mod_cast (Fintype.card_subtype_le (fun q : Fin n => m ≤ q.val + 1)).trans_eq
        (Fintype.card_fin n)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
    calc
      _ ≤ (n : ℝ) * (ℓ + 1) * ((D + 1) * M^m * ε^(3 * e)) := by
        have hpow : 1 ≤ M^m := one_le_pow₀ hM
        have hr : D * ε^(3 * e) ≤ D * (M^m * ε^(3 * e)) := by
          nth_rw 1 [← one_mul (ε^(3 * e))]
          gcongr
        have hj := mul_le_mul_of_nonneg_right hcard (show 0 ≤ ((ℓ : ℝ) + 1) * (M^m * ε^(3 * e)) by
          positivity)
        linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (n : ℝ) * (ℓ + 1) by positivity)]
      _ ≤ (ℓ : ℝ) * n * ((F * M)^m) * ε^(3 * e) := by
        have hf : 2 * (D + 1) ≤ F^m := (le_max_right _ _).trans
          (le_self_pow₀ hF (by omega))
        calc
          _ ≤ (n : ℝ) * (2 * ℓ) * ((D + 1) * M^m * ε^(3 * e)) := by gcongr; linarith
          _ = (ℓ : ℝ) * n * ((2 * (D + 1)) * M^m) * ε^(3 * e) := by ring
          _ ≤ _ := by
            rw [mul_pow F M m]
            gcongr

end PathLaws.DL
