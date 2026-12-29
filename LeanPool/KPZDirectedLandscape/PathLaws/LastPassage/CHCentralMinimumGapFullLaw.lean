/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralMinimumGapFiber
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralGoodExteriorEvent
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralGoodFiberIntegration

/-! # CH central minimum gap full law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The central reconstruction in Corwin–Hammond Lemma 5.15 reads the
actual physical path on the central interval. -/
theorem ch_central_reconstructed_observe {s t T : ℝ} (hs : 0 < s)
    (hst : s < t) (htT : t < T) (n : ℕ)
    (p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ))
    (i : Fin (n + 1)) (u : Icc s t) :
    chCentralReconstructed hs hst htT (chExteriorCentralObserve hs hst htT p) i u =
      p i ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ := by
  let q := chExteriorCentralObserve hs hst htT p
  let q' : {q : CHExteriorCentralCoordinates n s t T // CHExteriorCentralCompatible hst q} :=
    ⟨q, chExteriorCentralObserve_compatible hs hst htT p⟩
  have hp : chExteriorCentralReconstruct hs hst htT q' = p :=
    chExteriorCentralReconstruct_observe hs hst htT p
  let v : Icc (0 : ℝ) T := ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩
  have h := chExteriorCentralReconstruct_middle hs hst htT q' i v u.property.1 u.property.2
  rw [hp] at h
  exact h.symm

/-- The literal near-contact event in Corwin–Hammond (56) pulls back through
Lemma 5.15's joint observation to the corresponding physical gap event. -/
theorem ch_reconstructed_smallGap_preimage {s t T : ℝ} (hs : 0 < s)
    (hst : s < t) (htT : t < T) (n : ℕ) (δ : ℝ) :
    chExteriorCentralObserve (n := n) hs hst htT ⁻¹'
        chCentralReconstructedSmallGap hs hst htT n δ =
      {p | ∃ i : Fin n, ∃ u : Icc s t,
        p i.succ ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ -
          p i.castSucc ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ ≤ δ} := by
  ext p
  simp only [mem_preimage, chCentralReconstructedSmallGap, chCentralSmallGap,
    mem_ofPred_eq, ch_central_reconstructed_observe]


-- Apply (56) with the literal completed good event, using a Borel representative.
private theorem good_fiber_integration_completed
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G E : Set (Ω × X)} (hG : NullMeasurableSet G (μ.prod ν))
    (hE : MeasurableSet E) (hZ : 0 < (μ.prod ν) G)
    {A : Set Ω} (hA : NullMeasurableSet A μ) (p : ℝ≥0∞)
    (hbound : ∀ᵐ ω ∂μ, ω ∈ A →
      ν (Prod.mk ω ⁻¹' (G ∩ E)) ≤ p * ν (Prod.mk ω ⁻¹' G)) :
    (cond (μ.prod ν) G) E ≤ p + ((cond (μ.prod ν) G).map Prod.fst) Aᶜ := by
  let A' := toMeasurable μ A
  have hAeq : A' =ᵐ[μ] A := hA.toMeasurable_ae_eq
  have htilt := ch_central_acceptance_completed_tilt μ ν hG
  have hAC : (cond (μ.prod ν) G).map Prod.fst ≪ μ := by
    rw [htilt.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hbound' : ∀ᵐ ω ∂μ, ω ∈ A' →
      ν (Prod.mk ω ⁻¹' (G ∩ E)) ≤ p * ν (Prod.mk ω ⁻¹' G) := by
    filter_upwards [hbound, hAeq] with ω hω heq
    intro hω'
    exact hω (heq.mp hω')
  have h := ch_central_good_fiber_integration μ ν hG hE hZ
    (measurableSet_toMeasurable μ A) p hbound'
  have heq : ((cond (μ.prod ν) G).map Prod.fst) A'ᶜ =
      ((cond (μ.prod ν) G).map Prod.fst) Aᶜ :=
    measure_congr (by
      filter_upwards [hAC.ae_le hAeq] with ω hω
      simp only [mem_compl_iff, hω])
  change (cond (μ.prod ν) G) E ≤ p + ((cond (μ.prod ν) G).map Prod.fst) A'ᶜ at h
  rw [heq] at h
  exact h


-- Strip avoidance imposes strict order at both of its boundary cuts.
private theorem strip_cut_order (T : ℝ≥0) (hT : (3 : ℝ) ≤ T) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ) (g : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, (by linarith : (0 : ℝ) ≤ T)⟩ < x 0)
    (hyg : g ⟨T, (by linarith : (0 : ℝ) ≤ T), le_rfl⟩ < y 0) :
    let hs : (0 : ℝ) < 1 := by norm_num
    let hm : (1 : ℝ) < (T : ℝ) - 1 := by linarith
    let ht : (T : ℝ) - 1 < T := by linarith
    let I := Icc (0 : ℝ) (T : ℝ)
    let μ := Measure.pi fun i : Fin (n + 1) =>
      (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
        standardWienerPathLaw : Measure C(I, ℝ))
    let S : Set I := {u | (u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u}
    let A := {p : Fin (n + 1) → C(I, ℝ) |
      (∀ u ∈ S, StrictMono (fun i => p i u)) ∧ ∀ u ∈ S, f u < p 0 u}
    let E := fun p => (chExteriorCentralObserve (n := n) hs hm ht p).1
    let B := (cond μ A).map E
    ∀ᵐ ω ∂B,
      StrictMono (fun i => (ω i).1 ⟨1, hs.le, le_rfl⟩) ∧
      StrictMono (fun i => (ω i).2 ⟨(T : ℝ) - 1, le_rfl, ht.le⟩) := by
  intro hs hm ht I μ S A E B
  have hS : IsCompact S := by
    apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal)
  obtain ⟨_, hA, _, _, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T (by linarith) n x y hx hy S hS f g hfg hxg hyg
  have hA' : NullMeasurableSet A μ := hA
  have hE : Measurable E := measurable_fst.comp
    (ch_brownian_bridge_vector_exterior_central_split_law hs hm ht x y).1
  -- Under strip conditioning, both cuts belong to the avoiding strips.
  let left := fun (ω : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ) - 1) T, ℝ)) i => (ω i).1
    ⟨1, hs.le, le_rfl⟩
  let right := fun (ω : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ) - 1) T, ℝ)) i => (ω i).2
    ⟨(T : ℝ) - 1, le_rfl, ht.le⟩
  let s : I := ⟨1, by constructor <;> linarith⟩
  let t : I := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
  have horder (eval : _ → Fin (n + 1) → ℝ) (v : I) (hv : v ∈ S)
      (hmeas : ∀ i, Measurable (fun ω => eval ω i))
      (heval : ∀ p i, eval (E p) i = p i v) :
      ∀ᵐ ω ∂B, StrictMono (eval ω) := by
    have hset : MeasurableSet {ω | StrictMono (eval ω)} := by
      change MeasurableSet {ω | ∀ i j, i < j → eval ω i < eval ω j}
      simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt (hmeas i) (hmeas j)
    apply (ae_map_iff hE.aemeasurable hset).2
    filter_upwards [ae_cond_mem₀ hA'] with p hp
    intro i j hij
    rw [heval, heval]
    exact hp.1 v hv hij
  have hl : ∀ i, Measurable (fun ω => left ω i) := fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_fst.comp (measurable_pi_apply i))
  have hr : ∀ i, Measurable (fun ω => right ω i) := fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_snd.comp (measurable_pi_apply i))
  have hel : ∀ p i, left (E p) i = p i s := by
    intro p i
    simp [left, E, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion, s]
  have her : ∀ p i, right (E p) i = p i t := by
    intro p i
    simp [right, E, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion, t]
  exact (horder left s (Or.inl le_rfl) hl hel).and
    (horder right t (Or.inr le_rfl) hr her)


-- Integrate (56) over the literal good exterior event at fixed physical data.
private theorem physical_gap_bound (T : ℝ≥0) (hT : (3 : ℝ) ≤ T) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ) (g : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, (by linarith : (0 : ℝ) ≤ T)⟩ < x 0)
    (hyg : g ⟨T, (by linarith : (0 : ℝ) ≤ T), le_rfl⟩ < y 0)
    (δ H η : ℝ) (hδ : 0 < δ) (hH : 0 < H) (hη : 0 < η) :
    let hs : (0 : ℝ) < 1 := by norm_num
    let hm : (1 : ℝ) < (T : ℝ) - 1 := by linarith
    let ht : (T : ℝ) - 1 < T := by linarith
    let I := Icc (0 : ℝ) (T : ℝ)
    let J := Icc (1 : ℝ) ((T : ℝ) - 1)
    let X := Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ) - 1) T, ℝ)
    let μ := Measure.pi fun i : Fin (n + 1) =>
      (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
        standardWienerPathLaw : Measure C(I, ℝ))
    let D := {p : Fin (n + 1) → C(I, ℝ) |
      (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, f u < p 0 u}
    let F := chExteriorCentralObserve (n := n) hs hm ht
    let P := (cond μ D).map (fun p => (F p).1)
    let left := fun (ω : X) i => (ω i).1 ⟨1, hs.le, le_rfl⟩
    let right := fun (ω : X) i => (ω i).2 ⟨(T : ℝ) - 1, le_rfl, ht.le⟩
    let a := fun ω : X => (Measure.pi fun i =>
      (brownianBridgeLaw hm (left ω i) (right ω i) standardWienerPathLaw : Measure C(J, ℝ)))
      {p | (∀ u : J, StrictMono (fun i => p i u)) ∧
        ∀ u : J, f ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ < p 0 u}
    let Good : Set X := {ω | ENNReal.ofReal η < a ω ∧
      ∀ i, |left ω i| ≤ H ∧ |right ω i| ≤ H}
    (cond μ D) {p | ∃ i : Fin n, ∃ u : J,
      p i.succ ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ -
        p i.castSucc ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ ≤ δ} ≤
      ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) + P Goodᶜ := by
  intro hs hm ht I J X μ D F P left right a Good
  let S : Set I := {u | (u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u}
  let A : Set (Fin (n + 1) → C(I, ℝ)) :=
    {p | (∀ u ∈ S, StrictMono (fun i => p i u)) ∧ ∀ u ∈ S, f u < p 0 u}
  let B := (cond μ A).map (fun p => (F p).1)
  let ν := Measure.pi fun _ : Fin (n + 1) =>
    (brownianBridgeLaw hm 0 0 standardWienerPathLaw : Measure C(J, ℝ))
  let G : Set (CHExteriorCentralCoordinates n 1 ((T : ℝ) - 1) T) := {q |
    (∀ u, StrictMono (fun i => chCentralReconstructed hs hm ht q i u)) ∧
      ∀ u : J, f ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ <
        chCentralReconstructed hs hm ht q 0 u}
  let E := chCentralReconstructedSmallGap hs hm ht n δ
  have hS : IsCompact S := by
    apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal)
  obtain ⟨_, _, _, hApos, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T (by linarith) n x y hx hy S hS f g hfg hxg hyg
  have hApos' : 0 < μ A := hApos
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure hApos'.ne'
  let : IsProbabilityMeasure B := inferInstance
  have hF : Measurable F := (ch_brownian_bridge_vector_exterior_central_split_law hs hm ht x y).1
  -- Split the full avoiding law into the exterior and centered middle coordinates.
  obtain ⟨hG, hZ, hsplit⟩ := ch_exterior_central_full_split T (by linarith) n x y hx hy f g hfg hxg
    hyg
  have hG' : NullMeasurableSet G (B.prod ν) := hG
  have hZ' : 0 < (B.prod ν) G := hZ
  have hsplit' : (cond μ D).map F = cond (B.prod ν) G := hsplit
  obtain ⟨_, ha, _, _⟩ := ch_exterior_central_actual_tilt T (by linarith) n x y hx hy f g hfg hxg
    hyg
  have ha' : AEMeasurable a B := ha
  have hl (i : Fin (n + 1)) : Measurable (fun ω : X => left ω i) :=
    (ContinuousMap.measurable_eval _).comp (measurable_fst.comp (measurable_pi_apply i))
  have hr (i : Fin (n + 1)) : Measurable (fun ω : X => right ω i) :=
    (ContinuousMap.measurable_eval _).comp (measurable_snd.comp (measurable_pi_apply i))
  have hcap : MeasurableSet {ω : X | ∀ i, |left ω i| ≤ H ∧ |right ω i| ≤ H} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le (hl i).abs measurable_const).inter
      (measurableSet_le (hr i).abs measurable_const)
  have hGood : NullMeasurableSet Good B := by
    have hacc : NullMeasurableSet {ω : X | ENNReal.ofReal η < a ω} B :=
      (measurableSet_lt (measurable_const : Measurable (fun _ : X => ENNReal.ofReal η))
      ha'.measurable_mk).nullMeasurableSet.congr (by
        filter_upwards [ha'.ae_eq_mk] with ω hω
        simp only [hω])
    exact hacc.inter hcap.nullMeasurableSet
  have horder := strip_cut_order T hT n x y hx hy f g hfg hxg hyg
  have horder' : ∀ᵐ ω ∂B, StrictMono (left ω) ∧ StrictMono (right ω) := horder
  have hsection (ω : X) : ν (Prod.mk ω ⁻¹' G) = a ω := by
    exact ch_central_section_mass hs hm ht n
      (fun u => f ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩) ω
  -- The section mass is the acceptance at the observed cuts, so (56) applies.
  have hbound : ∀ᵐ ω ∂B, ω ∈ Good →
      ν (Prod.mk ω ⁻¹' (G ∩ E)) ≤
        ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) *
          ν (Prod.mk ω ⁻¹' G) := by
    filter_upwards [horder'] with ω hω hgood
    apply ch_central_minimum_gap_fiber T hT n f δ H η hδ hH hη ω hω.1 hω.2 hgood.2
    rw [hsection]
    exact hgood.1
  -- Integrate the good fibers and charge the complement to the full exterior law.
  have h := good_fiber_integration_completed B ν hG'
    (measurableSet_chCentralReconstructedSmallGap hs hm ht n δ) hZ' hGood _ hbound
  have hmargin : (cond (B.prod ν) G).map Prod.fst = P := by
    rw [← hsplit', Measure.map_map measurable_fst hF]
    rfl
  rw [hmargin] at h
  -- Pull the reconstructed event back to the actual central interval.
  rw [← hsplit', Measure.map_apply hF (measurableSet_chCentralReconstructedSmallGap hs hm ht n δ),
    ch_reconstructed_smallGap_preimage] at h
  exact h


-- Choose the (56) cutoff after the good-event height and acceptance cutoffs.
private theorem gap_cutoff (n : ℕ) (H η b : ℝ) (hH : 0 < H) (hη : 0 < η) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ (16 * n * Real.sqrt (δ * H / Real.pi)) / η ≤ b / 2 := by
  let c : ℝ := b * η / (32 * ((n : ℝ) + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  let δ : ℝ := c ^ 2 * Real.pi / H
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have heq : δ * H / Real.pi = c ^ 2 := by
    dsimp [δ]
    field_simp
  have hsqrt : Real.sqrt (δ * H / Real.pi) = c := by
    rw [heq, Real.sqrt_sq_eq_abs, abs_of_pos hc]
  refine ⟨δ, hδ, ?_⟩
  rw [hsqrt]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  dsimp [c]
  apply (div_le_iff₀ hη).2
  have hd : 0 < 32 * ((n : ℝ) + 1) := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).2
  nlinarith


/-- Corwin–Hammond Proposition 5.6, (32), for elapsed time: one positive
cutoff works for every allowed duration, wall, and endpoint pair. -/
theorem ch_central_minimum_gap_uniform_threshold
    (n : ℕ) (K : ℝ≥0) (M U : ℝ) (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (T : ℝ≥0) (hT : 3 ≤ (T : ℝ)), (T : ℝ) ≤ U →
      ∀ (f : ℝ → ℝ), Measurable (fun t : Icc (0 : ℝ) (T : ℝ) => f t) →
      (∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) g ∧
        (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ g t) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) v →
          (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ v t) →
          ∀ t ∈ Icc (0 : ℝ) (T : ℝ), g t ≤ v t) ∧
        LipschitzWith K (fun t : Icc (0 : ℝ) (T : ℝ) => g t)) →
      ∀ (x y : Fin (n + 1) → ℝ), StrictMono x → StrictMono y →
      f 0 < x 0 → f T < y 0 →
      (-M ≤ min (x 0) (y 0) ∧
        min (x 0) (y 0) < max (x (Fin.last n)) (y (Fin.last n)) ∧
        max (x (Fin.last n)) (y (Fin.last n)) ≤ M) →
      let hs : (0 : ℝ) < 1 := by norm_num
      let ht : (T : ℝ) - 1 < T := by linarith
      let I := Icc (0 : ℝ) (T : ℝ)
      let J := Icc (1 : ℝ) ((T : ℝ) - 1)
      let μ := Measure.pi fun i =>
        (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
          standardWienerPathLaw : Measure C(I, ℝ))
      let D : Set (Fin (n + 1) → C(I, ℝ)) :=
        {p | (∀ u : I, StrictMono (fun i => p i u)) ∧ ∀ u : I, f u < p 0 u}
      (cond μ D) {p | ∃ i : Fin n, ∃ u : J,
        p i.succ ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ -
          p i.castSucc ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ < δ} <
        ENNReal.ofReal ε := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro T hT hTU f hf hCM x y hx hy hfx hfy hXY hs ht I J μ D
    have hempty : {p : Fin (0 + 1) → C(I, ℝ) | ∃ i : Fin 0, ∃ u : J,
        p i.succ ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ -
          p i.castSucc ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ < (1 : ℝ)} = ∅ := by
      ext p
      simp
    rw [hempty, measure_empty]
    exact ENNReal.ofReal_pos.mpr hε
  let b := min ε 1 / 4
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by dsimp [b]; linarith [min_le_right ε 1]
  have hbε : 2 * b < ε := by dsimp [b]; linarith [min_le_left ε 1]
  -- Choose the good-event parameters and then the gap cutoff before the data.
  obtain ⟨η, H, hη, hH, hgood⟩ := ch_central_good_exterior_event n K M U hK hM hU b hb
  obtain ⟨δ, hδ, hδbound⟩ := gap_cutoff n H η b hH hη hb
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTU f hf hCM x y hx hy hfx hfy hXY hs ht I J μ D
  have hpos : (0 : ℝ) < T := by linarith
  have hm : (1 : ℝ) < (T : ℝ) - 1 := by linarith
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  obtain ⟨hg0, hgT⟩ := ch_leastConcaveMajorant_endpoints hpos f g hg hfg hleast
  let g' : C(I, ℝ) := ⟨fun u => g u, hLip.continuous⟩
  have hfg' : ∀ u : I, f u ≤ g' u := fun u => hfg u u.property
  have hxg : g' ⟨0, le_rfl, hpos.le⟩ < x 0 := by simpa [g', hg0] using hfx
  have hyg : g' ⟨T, hpos.le, le_rfl⟩ < y 0 := by simpa [g', hgT] using hfy
  let X := Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ) - 1) T, ℝ)
  let F := chExteriorCentralObserve (n := n) hs hm ht
  let P := (cond μ D).map (fun p => (F p).1)
  let left := fun (ω : X) i => (ω i).1 ⟨1, hs.le, le_rfl⟩
  let right := fun (ω : X) i => (ω i).2 ⟨(T : ℝ) - 1, le_rfl, ht.le⟩
  let a := fun ω : X => (Measure.pi fun i =>
    (brownianBridgeLaw hm (left ω i) (right ω i) standardWienerPathLaw : Measure C(J, ℝ)))
    {p | (∀ u : J, StrictMono (fun i => p i u)) ∧ ∀ u : J, f u < p 0 u}
  let Good : Set X := {ω | ENNReal.ofReal η < a ω ∧
    ∀ i, |left ω i| ≤ H ∧ |right ω i| ≤ H}
  have hE : Measurable (fun p => (F p).1) := measurable_fst.comp
    (ch_brownian_bridge_vector_exterior_central_split_law hs hm ht x y).1
  obtain ⟨_, _, _, hDpos, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T hpos n x y hx hy univ isCompact_univ (fun u => f u) g' hfg' hxg hyg
  have hDpos' : 0 < μ D := by simpa only [mem_univ, forall_const] using hDpos
  let : IsProbabilityMeasure (cond μ D) := cond_isProbabilityMeasure hDpos'.ne'
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2
    inferInstance
  have hg' := hgood T hT hTU f hf ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hfx hfy hXY
  have hGN : NullMeasurableSet Good P := hg'.1
  have hGP : 1 - ENNReal.ofReal b < P Good := hg'.2
  have hb1' : ENNReal.ofReal b ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal hb1
  -- The high-probability good event gives a strict bound on its complement.
  have htotal := measure_add_measure_compl₀ hGN
  rw [measure_univ] at htotal
  have hsum : 1 < P Good + ENNReal.ofReal b :=
    (ENNReal.sub_lt_iff_lt_right ENNReal.ofReal_ne_top hb1').1 hGP
  rw [← htotal] at hsum
  have hbad : P Goodᶜ < ENNReal.ofReal b :=
    (ENNReal.add_lt_add_iff_left (measure_ne_top P Good)).1 hsum
  have hbound := physical_gap_bound T hT n x y hx hy (fun u => f u) g' hfg' hxg hyg
    δ H η hδ hH hη
  have hbound' : (cond μ D) {p | ∃ i : Fin n, ∃ u : J,
      p i.succ ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ -
        p i.castSucc ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ ≤ δ} ≤
      ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) + P Goodᶜ := hbound
  have hsmall : ENNReal.ofReal ((16 * n * Real.sqrt (δ * H / Real.pi)) / η) ≤ ENNReal.ofReal (b / 2)
    :=
    ENNReal.ofReal_le_ofReal hδbound
  have hsum' : ENNReal.ofReal (b / 2) + ENNReal.ofReal b < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ b / 2) hb.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  have hsubset : {p : Fin (n + 1) → C(I, ℝ) | ∃ i : Fin n, ∃ u : J,
      p i.succ ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ -
        p i.castSucc ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ < δ} ⊆
      {p | ∃ i : Fin n, ∃ u : J,
      p i.succ ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ -
        p i.castSucc ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ ≤ δ} := by
    rintro p ⟨i, u, hu⟩
    exact ⟨i, u, hu.le⟩
  have hadd : ENNReal.ofReal (b / 2) + P Goodᶜ <
      ENNReal.ofReal (b / 2) + ENNReal.ofReal b :=
    ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hbad
  exact (measure_mono hsubset).trans_lt (hbound'.trans_lt
    (((add_le_add hsmall (le_refl (P Goodᶜ))).trans_lt hadd).trans hsum'))


/-- The minimum in Corwin–Hammond Proposition 5.6, (32), is attained over
all adjacent pairs and central times. Its strict threshold test is exactly the
existential gap test. -/
theorem ch_adjacent_gap_compact_minimum {s t : ℝ} (hst : s ≤ t) (n : ℕ)
    (p : Fin (n + 2) → C(Icc s t, ℝ)) (δ : ℝ) :
    ∃ i₀ : Fin (n + 1), ∃ u₀ : Icc s t,
      (∀ i : Fin (n + 1), ∀ u : Icc s t,
        p i₀.succ u₀ - p i₀.castSucc u₀ ≤ p i.succ u - p i.castSucc u) ∧
      (p i₀.succ u₀ - p i₀.castSucc u₀ < δ ↔
        ∃ i : Fin (n + 1), ∃ u : Icc s t, p i.succ u - p i.castSucc u < δ) := by
  let z : Fin (n + 1) × Icc s t := (0, ⟨s, le_rfl, hst⟩)
  have htop : Continuous (fun q : Fin (n + 1) × Icc s t => p q.1.succ q.2) := by
    exact continuous_eval.comp (((continuous_of_discreteTopology :
      Continuous (fun i : Fin (n + 1) => p i.succ)).comp continuous_fst).prodMk continuous_snd)
  have hbottom : Continuous (fun q : Fin (n + 1) × Icc s t => p q.1.castSucc q.2) := by
    exact continuous_eval.comp (((continuous_of_discreteTopology :
      Continuous (fun i : Fin (n + 1) => p i.castSucc)).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨q, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨z, mem_univ z⟩
    (htop.sub hbottom).continuousOn
  refine ⟨q.1, q.2, ?_, ?_⟩
  · intro i u
    exact hmin (mem_univ (i, u))
  · constructor
    · intro h
      exact ⟨q.1, q.2, h⟩
    · rintro ⟨i, u, h⟩
      exact (hmin (mem_univ (i, u))).trans_lt h


/-- Corwin–Hammond Proposition 5.6, (31) and (32), share a positive cutoff:
with the same full avoiding law, both exceptional probabilities are below ε. -/
theorem ch_central_acceptance_and_gap_uniform_threshold
    (n : ℕ) (K : ℝ≥0) (M U : ℝ) (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (T : ℝ≥0) (hT : 3 ≤ (T : ℝ)), (T : ℝ) ≤ U →
      ∀ (f : ℝ → ℝ), Measurable (fun t : Icc (0 : ℝ) (T : ℝ) => f t) →
      (∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) g ∧
        (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ g t) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) v →
          (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ v t) →
          ∀ t ∈ Icc (0 : ℝ) (T : ℝ), g t ≤ v t) ∧
        LipschitzWith K (fun t : Icc (0 : ℝ) (T : ℝ) => g t)) →
      ∀ (x y : Fin (n + 1) → ℝ), StrictMono x → StrictMono y →
      f 0 < x 0 → f T < y 0 →
      (-M ≤ min (x 0) (y 0) ∧
        min (x 0) (y 0) < max (x (Fin.last n)) (y (Fin.last n)) ∧
        max (x (Fin.last n)) (y (Fin.last n)) ≤ M) →
      let hs : (0 : ℝ) < 1 := by norm_num
      let ht : (T : ℝ) - 1 < T := by linarith
      let I := Icc (0 : ℝ) (T : ℝ)
      let J := Icc (1 : ℝ) ((T : ℝ) - 1)
      let s : I := ⟨1, by constructor <;> linarith⟩
      let t : I := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
      let hmid : (1 : ℝ) < (T : ℝ) - 1 := by linarith
      let μ := Measure.pi fun i =>
        (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
          standardWienerPathLaw : Measure C(I, ℝ))
      let D : Set (Fin (n + 1) → C(I, ℝ)) :=
        {p | (∀ u : I, StrictMono (fun i => p i u)) ∧ ∀ u : I, f u < p 0 u}
      let a := fun p : Fin (n + 1) → C(I, ℝ) =>
        (Measure.pi fun i =>
          (brownianBridgeLaw hmid (p i s) (p i t) standardWienerPathLaw : Measure C(J, ℝ)))
          {b | (∀ u : J, StrictMono (fun i => b i u)) ∧ ∀ u : J, f u < b 0 u}
      (cond μ D) {p | a p < ENNReal.ofReal δ} < ENNReal.ofReal ε ∧
      (cond μ D) {p | ∃ i : Fin n, ∃ u : J,
        p i.succ ⟨u, hs.le.trans u.property.1, u.property.2.trans ht.le⟩ -
          p i.castSucc ⟨u, hs.le.trans u.property.1,
              u.property.2.trans ht.le⟩ < δ} < ENNReal.ofReal ε := by
  obtain ⟨δ₁, hδ₁, h31⟩ := ch_central_acceptance_uniform_threshold n K M U hK hM hU ε hε
  obtain ⟨δ₂, hδ₂, h32⟩ := ch_central_minimum_gap_uniform_threshold n K M U hK hM hU ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro T hT hTU f hf hCM x y hx hy hfx hfy hXY hs ht I J s t hmid μ D a
  have h31' := h31 T hT hTU f hf hCM x y hx hy hfx hfy hXY
  have h32' := h32 T hT hTU f hf hCM x y hx hy hfx hfy hXY
  constructor
  · apply (measure_mono (μ := cond μ D) ?_).trans_lt h31'
    intro p hp
    exact hp.trans_le (ENNReal.ofReal_le_ofReal (min_le_left δ₁ δ₂))
  · apply (measure_mono (μ := cond μ D) ?_).trans_lt h32'
    rintro p ⟨i, u, hu⟩
    exact ⟨i, u, hu.trans_le (min_le_right δ₁ δ₂)⟩


/-- The time translation used in the unit-scale bridge transport in
`map_affineBridgeRescale_brownianBridgeLaw`. -/
def chGapShiftTime {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d) :
    C(Icc a b, Icc c d) :=
  ⟨fun u => ⟨e + u, by rw [← ha]; exact add_le_add_right u.property.1 e,
    by rw [← hb]; exact add_le_add_right u.property.2 e⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- Translate every row to elapsed time, as in the unit-scale transport of
`map_affineBridgeRescale_brownianBridgeLaw`. -/
def chGapShiftRows {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d)
    {n : ℕ} (p : Fin n → C(Icc c d, ℝ)) : Fin n → C(Icc a b, ℝ) :=
  fun i => (p i).comp (chGapShiftTime e ha hb)

private theorem ch_gap_map_shiftBridge {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (x y : ℝ) :
    (brownianBridgeLaw hcd x y standardWienerPathLaw : Measure C(Icc c d, ℝ)).map
      (fun p => p.comp (chGapShiftTime e ha hb)) =
    (brownianBridgeLaw hab x y standardWienerPathLaw : Measure C(Icc a b, ℝ)) := by
  have ha' : e + (1 : NNReal) * a = c := by simpa only [NNReal.coe_one, one_mul] using ha
  have hb' : e + (1 : NNReal) * b = d := by simpa only [NNReal.coe_one, one_mul] using hb
  cases ha'
  cases hb'
  have hm := map_affineBridgeRescale_brownianBridgeLaw hab 1 one_pos e 0 0 x y
    standardWienerPathLaw standardWienerPathLaw
    standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
  have hrescale : affineBridgeRescale (a := a) (b := b) 1 e 0 0 =
      (fun p => p.comp (chGapShiftTime e ha hb)) := by
    funext p
    ext u
    have hu : affineIntervalTime 1 e u = chGapShiftTime e ha hb u := by
      apply Subtype.ext
      change e + (1 : NNReal) * u.val = e + u.val
      rw [NNReal.coe_one, one_mul]
    simp only [affineBridgeRescale, ContinuousMap.coe_mk, NNReal.coe_one, Real.sqrt_one,
      inv_one, one_mul, zero_mul, add_zero]
    exact congrArg p hu
  rw [hrescale] at hm
  simpa only [NNReal.coe_one, Real.sqrt_one, inv_one, one_mul, zero_mul, add_zero] using hm

/-- Unit-scale time translation maps the physical independent bridge product
to the elapsed-time product, by `map_affineBridgeRescale_brownianBridgeLaw`. -/
theorem ch_gap_map_shiftRows {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (n : ℕ) (x y : Fin n → ℝ) :
    (Measure.pi fun i =>
      (brownianBridgeLaw hcd (x i) (y i) standardWienerPathLaw : Measure C(Icc c d, ℝ))).map
      (chGapShiftRows e ha hb) =
    Measure.pi (fun i =>
      (brownianBridgeLaw hab (x i) (y i) standardWienerPathLaw : Measure C(Icc a b, ℝ))) := by
  have hm : Measurable (fun p : C(Icc c d, ℝ) => p.comp (chGapShiftTime e ha hb)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval (chGapShiftTime e ha hb u)
  rw [show chGapShiftRows e ha hb =
    (fun p i => (p i).comp (chGapShiftTime e ha hb)) from rfl,
    Measure.pi_map_pi (fun _ => hm.aemeasurable)]
  congr 1
  funext i
  exact ch_gap_map_shiftBridge hab hcd e ha hb (x i) (y i)


/-- Unit-scale time translation carries the bridge product conditioned on the
pullback of a completed elapsed-time event to the corresponding conditioned
elapsed law, by `ch_map_cond_completed` and `ch_gap_map_shiftRows`. -/
theorem ch_gap_map_shiftRows_cond {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (n : ℕ) (x y : Fin n → ℝ)
    (D : Set (Fin n → C(Icc a b, ℝ)))
    (hD : NullMeasurableSet D (Measure.pi (fun i =>
      (brownianBridgeLaw hab (x i) (y i) standardWienerPathLaw : Measure C(Icc a b, ℝ))))) :
    (cond (Measure.pi (fun i =>
      (brownianBridgeLaw hcd (x i) (y i) standardWienerPathLaw : Measure C(Icc c d, ℝ))))
      (chGapShiftRows e ha hb ⁻¹' D)).map (chGapShiftRows e ha hb) =
    cond (Measure.pi (fun i =>
      (brownianBridgeLaw hab (x i) (y i) standardWienerPathLaw : Measure C(Icc a b, ℝ)))) D := by
  have hF : Measurable (chGapShiftRows (n := n) e ha hb) := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval (chGapShiftTime e ha hb u)).comp (measurable_pi_apply i)
  have hlaw := ch_gap_map_shiftRows hab hcd e ha hb n x y
  have h := ch_map_cond_completed _ (chGapShiftRows e ha hb) hF D (by rw [hlaw]; exact hD)
  rw [hlaw] at h
  exact h

end PathLaws.DL
