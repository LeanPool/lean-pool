/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralAcceptanceFullLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripBottomLowerTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripBridgeUpperTail

/-! # CH central good exterior event -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal

namespace PathLaws.DL

-- The density of the exterior tilt is bounded by the inverse normalizer.
private theorem exterior_tilt_event_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : Ω → ℝ≥0∞) (Z : ℝ≥0∞)
    (ha : ∀ x, a x ≤ 1) (S : Set Ω) (hS : MeasurableSet S) :
    μ.withDensity (fun x => Z⁻¹ * a x) S ≤ Z⁻¹ * μ S := by
  rw [withDensity_apply _ hS]
  calc
    (∫⁻ x in S, Z⁻¹ * a x ∂μ) ≤ ∫⁻ _x in S, Z⁻¹ ∂μ :=
      lintegral_mono fun x => by simpa using mul_le_mul_right (ha x) Z⁻¹
    _ = Z⁻¹ * μ S := setLIntegral_const _ _


-- The good acceptance event gives the denominator bound in (51), including
-- when the literal acceptance is only measurable in the completed law.
private theorem exterior_normalizer_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → ℝ≥0∞)
    (ha : AEMeasurable a μ) (hale : ∀ x, a x ≤ 1) (ε : ℝ≥0∞)
    (hε : 0 < ε) (hgood : ε < μ {x | ε < a x}) :
    ε ^ 2 < ∫⁻ x, a x ∂μ := by
  let b : Ω → ℝ≥0∞ := fun x => min (ha.mk a x) 1
  have hb : Measurable b := ha.measurable_mk.min measurable_const
  have hab : a =ᵐ[μ] b := by
    filter_upwards [ha.ae_eq_mk] with x hx
    simp only [b, ← hx, min_eq_left (hale x)]
  have hgood' : ε < μ {x | ε < b x} := by
    apply hgood.trans_eq
    apply measure_congr
    filter_upwards [hab] with x hx
    simp only [hx]
  have hε1 : ε < 1 := hgood.trans_le prob_le_one
  have hbound := (ch_central_acceptance_low_tail μ b hb
    (fun x => min_le_right _ _) ε hε hε1 hgood').1
  rw [lintegral_congr_ae hab]
  exact hbound



-- Pull a measurable exterior test back through the physical observation.
private theorem exterior_tilt_pullback_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (P μ : Measure Ω) (E : Ω → X)
    (hE : Measurable E) (a : X → ℝ≥0∞) (Z : ℝ≥0∞)
    (ha : ∀ x, a x ≤ 1)
    (htilt : P.map E = (μ.map E).withDensity (fun x => Z⁻¹ * a x))
    (S : Set X) (hS : MeasurableSet S) :
    P (E ⁻¹' S) ≤ Z⁻¹ * μ (E ⁻¹' S) := by
  rw [← Measure.map_apply hE hS, ← Measure.map_apply hE hS, htilt]
  exact exterior_tilt_event_le (μ.map E) a Z ha S hS

-- The two evaluations are measurable exterior observables and recover the
-- actual path values at the cuts under the physical observation map.
private theorem exterior_cut_evaluations (T : ℝ≥0) (hT : 3 ≤ (T : ℝ)) (n : ℕ) :
    let hs : (0 : ℝ) < 1 := by norm_num
    let hm : (1 : ℝ) < (T : ℝ) - 1 := by linarith
    let ht : (T : ℝ) - 1 < T := by linarith
    let s : Icc (0 : ℝ) (T : ℝ) := ⟨1, by constructor <;> linarith⟩
    let t : Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
    let F := chExteriorCentralObserve (n := n) hs hm ht
    ∀ i : Fin (n + 1),
      Measurable (fun ω : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) ×
        C(Icc ((T : ℝ) - 1) T, ℝ) => (ω i).1 ⟨1, hs.le, le_rfl⟩) ∧
      Measurable (fun ω : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) ×
        C(Icc ((T : ℝ) - 1) T, ℝ) => (ω i).2 ⟨(T : ℝ) - 1, le_rfl, ht.le⟩) ∧
      ∀ p, ((F p).1 i).1 ⟨1, hs.le, le_rfl⟩ = p i s ∧
        ((F p).1 i).2 ⟨(T : ℝ) - 1, le_rfl, ht.le⟩ = p i t := by
  intro hs hm ht s t F i
  refine ⟨(ContinuousMap.measurable_eval _).comp (measurable_fst.comp (measurable_pi_apply i)),
    (ContinuousMap.measurable_eval _).comp (measurable_snd.comp (measurable_pi_apply i)), ?_⟩
  intro p
  simp [F, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion, s, t]


-- The physical tilt transfers both extremal tests at both cuts. The fixed
-- positive-event threshold supplies the common inverse normalizer bound.
private theorem physical_cut_transfer (n : ℕ) (K : ℝ≥0) (M U : ℝ)
    (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U) :
    ∃ e : ℝ, 0 < e ∧ ∀ (T : ℝ≥0) (hT : 3 ≤ (T : ℝ)), (T : ℝ) ≤ U →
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
      let I := Icc (0 : ℝ) (T : ℝ)
      let s : I := ⟨1, by constructor <;> linarith⟩
      let t : I := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
      let hpos : (0 : ℝ) < T := by linarith
      let L := Fin (n + 1) → C(I, ℝ)
      let μ := Measure.pi fun i =>
        (brownianBridgeLaw hpos (x i) (y i) standardWienerPathLaw : Measure C(I, ℝ))
      let A : Set L := {p | (∀ u : I, ((u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u) →
        StrictMono (fun i => p i u)) ∧ ∀ u : I,
        ((u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u) → f u < p 0 u}
      let D : Set L := {p | (∀ u : I, StrictMono (fun i => p i u)) ∧ ∀ u : I, f u < p 0 u}
      ∀ (H : ℝ) (v : I), (v = s ∨ v = t) →
        (cond μ D) {p | H < p (Fin.last n) v} ≤
          (ENNReal.ofReal e ^ 2)⁻¹ * (cond μ A) {p | H < p (Fin.last n) v} ∧
        (cond μ D) {p | p 0 v ≤ -H} ≤
          (ENNReal.ofReal e ^ 2)⁻¹ * (cond μ A) {p | p 0 v ≤ -H} := by
  classical
  obtain ⟨ε₀, hε₀, hpositive⟩ := ch_central_acceptance_positive_event n K M U hK hM hU
  let e := ε₀ / 2
  have he : 0 < e := by dsimp [e]; positivity
  have he0 : e < ε₀ := by dsimp [e]; linarith
  refine ⟨e, he, ?_⟩
  intro T hT hTU f hf hCM x y hx hy hfx hfy hXY I s t hpos L μ A D H v hv
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  obtain ⟨hg0, hgT⟩ := ch_leastConcaveMajorant_endpoints hpos f g hg hfg hleast
  let G : C(I, ℝ) := ⟨fun u => g u, hLip.continuous⟩
  have hfg' : ∀ u : I, f u ≤ G u := fun u => hfg u u.property
  have hxg : G ⟨0, le_rfl, hpos.le⟩ < x 0 := by simpa [G, hg0] using hfx
  have hyg : G ⟨T, hpos.le, le_rfl⟩ < y 0 := by simpa [G, hgT] using hfy
  have hs : (0 : ℝ) < 1 := by norm_num
  have hm : (1 : ℝ) < (T : ℝ) - 1 := by linarith
  have ht : (T : ℝ) - 1 < T := by linarith
  let F := chExteriorCentralObserve (n := n) hs hm ht
  let E := fun p : L => (F p).1
  let B := (cond μ A).map E
  let a := fun ω : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ)-1) T, ℝ) =>
    (Measure.pi fun i : Fin (n + 1) =>
      (brownianBridgeLaw hm ((ω i).1 ⟨1, hs.le, le_rfl⟩)
        ((ω i).2 ⟨(T : ℝ)-1, le_rfl, ht.le⟩) standardWienerPathLaw :
          Measure C(Icc (1 : ℝ) ((T : ℝ)-1), ℝ)))
      {p | (∀ u, StrictMono (fun i => p i u)) ∧
        ∀ u : Icc (1 : ℝ) ((T : ℝ)-1), f u < p 0 u}
  have hE : Measurable E := measurable_fst.comp
    (ch_brownian_bridge_vector_exterior_central_split_law hs hm ht x y).1
  obtain ⟨_, ha, hZ, htilt⟩ := ch_exterior_central_actual_tilt T (by linarith) n x y hx hy
    (fun u => f u) G hfg' hxg hyg
  rw [hZ] at htilt
  let Z := ∫⁻ ω, a ω ∂B
  have htilt' : (cond μ D).map E = B.withDensity (fun ω => Z⁻¹ * a ω) := by
    simpa only [B, E, F, A, D, μ, a, I, Z, mem_ofPred_eq] using htilt
  have hApos : μ A ≠ 0 := by
    have hp := hpositive T hT hTU f hf ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hfx hfy hXY e he he0
    intro hz
    have hh : cond μ A = 0 := cond_eq_zero_of_meas_eq_zero hz
    change ENNReal.ofReal e < (cond μ A) _ at hp
    rw [hh] at hp
    simp at hp
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure hApos
  let : IsProbabilityMeasure B := inferInstance
  have ha' : AEMeasurable a B := by simpa only [B, E, F, A, μ, a, I, mem_ofPred_eq] using ha
  have hgoodN : NullMeasurableSet {ω | ENNReal.ofReal e < a ω} B :=
    (measurableSet_lt (measurable_const : Measurable (fun _ => ENNReal.ofReal e))
      ha'.measurable_mk).nullMeasurableSet.congr (by
      filter_upwards [ha'.ae_eq_mk] with ω hω
      simp only [hω])
  have hgood : ENNReal.ofReal e < B {ω | ENNReal.ofReal e < a ω} := by
    rw [show B = (cond μ A).map E from rfl, Measure.map_apply₀ hE.aemeasurable hgoodN]
    have hp := hpositive T hT hTU f hf ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hfx hfy hXY e he he0
    simpa [μ, A, E, F, a, I, s, t, chExteriorCentralObserve,
      ContinuousMap.inclusion, Set.inclusion] using hp
  have hale (ω) : a ω ≤ 1 := prob_le_one
  have hZlower : ENNReal.ofReal e ^ 2 < Z :=
    exterior_normalizer_lower B a ha' hale _ (ENNReal.ofReal_pos.mpr he) hgood
  have hZinv : Z⁻¹ ≤ (ENNReal.ofReal e ^ 2)⁻¹ := ENNReal.inv_le_inv.mpr hZlower.le
  have htransfer (S : Set _) (hS : MeasurableSet S) :
      (cond μ D) (E ⁻¹' S) ≤ (ENNReal.ofReal e ^ 2)⁻¹ * (cond μ A) (E ⁻¹' S) :=
    (exterior_tilt_pullback_le (cond μ D) (cond μ A) E hE a Z hale htilt' S hS).trans
      (mul_le_mul_left hZinv _)
  rcases hv with rfl | rfl
  all_goals
    have htop := exterior_cut_evaluations T hT n (Fin.last n)
    have hbottom := exterior_cut_evaluations T hT n 0
  · constructor
    · have hh := htransfer {ω | H < (ω (Fin.last n)).1 ⟨1, hs.le, le_rfl⟩}
        (measurableSet_lt measurable_const htop.1)
      simpa [E, F, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion, s, t] using hh
    · have hh := htransfer {ω | (ω 0).1 ⟨1, hs.le, le_rfl⟩ ≤ -H}
        (measurableSet_le hbottom.1 measurable_const)
      simpa [E, F, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion, s, t] using hh
  · constructor
    · have hh := htransfer {ω | H < (ω (Fin.last n)).2 ⟨(T : ℝ)-1, le_rfl, ht.le⟩}
        (measurableSet_lt measurable_const htop.2.1)
      simpa [E, F, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion, s, t] using hh
    · have hh := htransfer {ω | (ω 0).2 ⟨(T : ℝ)-1, le_rfl, ht.le⟩ ≤ -H}
        (measurableSet_le hbottom.2.1 measurable_const)
      simpa [E, F, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion, s, t] using hh

-- Choose the common height using the fixed positive bound from (51).
private theorem physical_cut_tails (n : ℕ) (K : ℝ≥0) (M U : ℝ)
    (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U) (b : ℝ) (hb : 0 < b) :
    ∃ H : ℝ, 0 < H ∧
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
      let I := Icc (0 : ℝ) (T : ℝ)
      let s : I := ⟨1, by constructor <;> linarith⟩
      let t : I := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
      let hpos : (0 : ℝ) < T := by linarith
      let L := Fin (n + 1) → C(I, ℝ)
      let μ := Measure.pi fun i =>
        (brownianBridgeLaw hpos (x i) (y i) standardWienerPathLaw : Measure C(I, ℝ))
      let D : Set L := {p | (∀ u : I, StrictMono (fun i => p i u)) ∧ ∀ u : I, f u < p 0 u}
      ∀ (v : I), (v = s ∨ v = t) →
        (cond μ D) {p | H < p (Fin.last n) v} < ENNReal.ofReal b ∧
        (cond μ D) {p | p 0 v ≤ -H} < ENNReal.ofReal b := by
  obtain ⟨e, he, htransfer⟩ := physical_cut_transfer n K M U hK hM hU
  let d := e ^ 2 * b
  have hd : 0 < d := mul_pos (pow_pos he _) hb
  have hUpos : 0 < U := by linarith
  obtain ⟨H₀, hH₀, hbottom⟩ := ch_strip_bridge_bottom_lower_tail n U M d hUpos hd
  obtain ⟨c, hc, htop⟩ := ch_strip_bridge_top_upper_tail n
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hd))
  let R := max (max r c⁻¹) 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hcR : c⁻¹ ≤ R := (le_max_right r c⁻¹).trans (le_max_left _ _)
  have hcR' : 1 ≤ c * R := by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hc).mp hcR
  have hdecay : Real.exp (-c * R ^ 2) < d := by
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) (hr R ((le_max_left r c⁻¹).trans (le_max_left _
      _)))
    nlinarith [mul_le_mul_of_nonneg_right hcR' hR.le]
  let H := max H₀ (M + (K : ℝ) * U + (((n + 1 : ℕ) : ℝ) + R) * Real.sqrt U)
  refine ⟨H, hH₀.trans_le (le_max_left _ _), ?_⟩
  intro T hT hTU f hf hCM x y hx hy hfx hfy hXY I s t hpos L μ D v hv
  let A : Set L := {p | (∀ u : I, ((u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u) →
      StrictMono (fun i => p i u)) ∧
    ∀ u : I, ((u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u) → f u < p 0 u}
  have hv' : v.val = 1 ∨ v.val = (T : ℝ) - 1 := by
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- Both strip tails can be tested at the larger uniform height.
  have hthreshold :
      M + (K : ℝ) * T + (((n + 1 : ℕ) : ℝ) + R) * Real.sqrt T ≤ H := by
    apply le_trans _ (le_max_right _ _)
    gcongr
  have hu : (cond μ A) {p | H < p (Fin.last n) v} < ENNReal.ofReal d := by
    have hsub : {p : L | H < p (Fin.last n) v} ⊆
        {p : L | M + (K : ℝ) * T + (((n + 1 : ℕ) : ℝ) + R) * Real.sqrt T < p (Fin.last n) v} :=
      fun _ hp => hthreshold.trans_lt hp
    refine (measure_mono hsub).trans_lt ?_
    exact (htop T hT K M R hR f hCM x y hx hy hfx hfy
      ((le_max_left _ _).trans hXY.2.2) ((le_max_right _ _).trans hXY.2.2) v hv').trans
      (ENNReal.ofReal_lt_ofReal_iff hd |>.2 hdecay)
  have hl : (cond μ A) {p | p 0 v ≤ -H} < ENNReal.ofReal d := by
    have hsub : {p : L | p 0 v ≤ -H} ⊆ {p : L | p 0 v ≤ -H₀} :=
      fun p hp => show p 0 v ≤ -H₀ from
        (show p 0 v ≤ -H from hp).trans (neg_le_neg (show H₀ ≤ H from le_max_left _ _))
    refine (measure_mono hsub).trans_lt ?_
    exact hbottom T hT hTU K f hCM x y hx hy hfx hfy
      (hXY.1.trans (min_le_left _ _)) (hXY.1.trans (min_le_right _ _)) v hv'
  -- Cancel the fixed inverse normalizer against the strip error budget.
  let q := ENNReal.ofReal e ^ 2
  have hq : q ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr he).ne'
  have hqtop : q ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hscale : q⁻¹ * ENNReal.ofReal d = ENNReal.ofReal b := by
    rw [show d = e ^ 2 * b from rfl, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow he.le, ← mul_assoc, ENNReal.inv_mul_cancel hq hqtop, one_mul]
  have hsmall {p : ℝ≥0∞} (hp : p < ENNReal.ofReal d) : q⁻¹ * p < ENNReal.ofReal b := by
    rw [← hscale]
    simpa only [mul_comm] using
      ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hqtop) (ENNReal.inv_ne_top.mpr hq) hp
  obtain ⟨hu', hl'⟩ := htransfer T hT hTU f hf hCM x y hx hy hfx hfy hXY H v hv
  exact ⟨hu'.trans_lt (hsmall hu), hl'.trans_lt (hsmall hl)⟩

/-- Corwin–Hammond Proposition 5.6, (52). A common positive acceptance cutoff
and height cap give a high-probability event in the completed exterior law.
The central bridges use the observed heights at both inner cuts. -/
theorem ch_central_good_exterior_event
    (n : ℕ) (K : ℝ≥0) (M U : ℝ) (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U)
    (error : ℝ) (herror : 0 < error) :
    ∃ η H : ℝ, 0 < η ∧ 0 < H ∧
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
      let hm : (1 : ℝ) < (T : ℝ) - 1 := by linarith
      let ht : (T : ℝ) - 1 < T := by linarith
      let hpos : (0 : ℝ) < T := by linarith
      let I := Icc (0 : ℝ) (T : ℝ)
      let J := Icc (1 : ℝ) ((T : ℝ) - 1)
      let X := Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ) - 1) T, ℝ)
      let E := fun p => (chExteriorCentralObserve (n := n) hs hm ht p).1
      let μ := Measure.pi fun i : Fin (n + 1) =>
        (brownianBridgeLaw hpos (x i) (y i) standardWienerPathLaw : Measure C(I, ℝ))
      let D : Set (Fin (n + 1) → C(I, ℝ)) :=
        {p | (∀ u : I, StrictMono (fun i => p i u)) ∧ ∀ u : I, f u < p 0 u}
      let P := (cond μ D).map E
      let left := fun (ω : X) i => (ω i).1 ⟨1, hs.le, le_rfl⟩
      let right := fun (ω : X) i => (ω i).2 ⟨(T : ℝ) - 1, le_rfl, ht.le⟩
      let a := fun ω : X =>
        (Measure.pi fun i =>
          (brownianBridgeLaw hm (left ω i) (right ω i) standardWienerPathLaw : Measure C(J, ℝ)))
          {p | (∀ u : J, StrictMono (fun i => p i u)) ∧ ∀ u : J, f u < p 0 u}
      let Good : Set X :=
        {ω | ENNReal.ofReal η < a ω ∧ ∀ i, |left ω i| ≤ H ∧ |right ω i| ≤ H}
      NullMeasurableSet Good P ∧ 1 - ENNReal.ofReal error < P Good := by
  classical
  -- Reserve a fraction of the error for each of the four tails and (50).
  let b := min error 1 / 6
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨H, hH, hcuts⟩ := physical_cut_tails n K M U hK hM hU b hb
  obtain ⟨ε₀, hε₀, haccept⟩ := ch_central_acceptance_full_law n K M U hK hM hU
  let ε := min ε₀ b / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₀' : ε < ε₀ := by dsimp [ε]; linarith [min_le_left ε₀ b]
  have hεb : ε < b := by dsimp [ε]; linarith [min_le_right ε₀ b]
  refine ⟨ε ^ 3, H, pow_pos hε _, hH, ?_⟩
  intro T hT hTU f hf hCM x y hx hy hfx hfy hXY hs hm ht hpos I J X E μ D P left right a Good
  let s : I := ⟨1, by constructor <;> linarith⟩
  let t : I := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
  have hleft i := (exterior_cut_evaluations T hT n i).1
  have hright i := (exterior_cut_evaluations T hT n i).2.1
  have hcuts_eq p i := (exterior_cut_evaluations T hT n i).2.2 p
  have hlE (p : Fin (n + 1) → C(I, ℝ)) i : left (E p) i = p i s := (hcuts_eq p i).1
  have hrE (p : Fin (n + 1) → C(I, ℝ)) i : right (E p) i = p i t := (hcuts_eq p i).2
  have hE : Measurable E := measurable_fst.comp
    (ch_brownian_bridge_vector_exterior_central_split_law hs hm ht x y).1
  let S : Set I := {u | (u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u}
  let A : Set (Fin (n + 1) → C(I, ℝ)) :=
    {p | (∀ u ∈ S, StrictMono (fun i => p i u)) ∧ ∀ u ∈ S, f u < p 0 u}
  let B := (cond μ A).map E
  -- The continuous majorant agrees with the wall at the endpoints.
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  obtain ⟨hg0, hgT⟩ := ch_leastConcaveMajorant_endpoints hpos f g hg hfg hleast
  let G : C(I, ℝ) := ⟨fun u => g u, hLip.continuous⟩
  have hfg' (u : I) : f u ≤ G u := hfg u u.property
  have hxg : G ⟨0, le_rfl, hpos.le⟩ < x 0 := by simpa [G, hg0] using hfx
  have hyg : G ⟨T, hpos.le, le_rfl⟩ < y 0 := by simpa [G, hgT] using hfy
  have hS : IsCompact S := by
    apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_le continuous_subtype_val continuous_const).union
      (isClosed_le continuous_const continuous_subtype_val)
  obtain ⟨_, hAnull, _, _, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T hpos n x y hx hy S hS (fun u => f u) G hfg' hxg hyg
  obtain ⟨_, _, _, hDpos, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T hpos n x y hx hy univ isCompact_univ (fun u => f u) G hfg' hxg hyg
  have hDpos' : 0 < μ D := by simpa only [mem_univ, forall_const] using hDpos
  let : IsProbabilityMeasure (cond μ D) := cond_isProbabilityMeasure hDpos'.ne'
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2
    inferInstance
  -- The accepted physical tilt transports strip almost-sure statements.
  obtain ⟨_, ha, _, htilt⟩ := ch_exterior_central_actual_tilt T (by linarith) n x y hx hy
    (fun u => f u) G hfg' hxg hyg
  have hAnull' : NullMeasurableSet A μ := hAnull
  have haB : AEMeasurable a B := ha
  have hPB : P ≪ B := by
    change (cond μ D).map E ≪ B
    rw [htilt]
    exact withDensity_absolutelyContinuous _ _
  have horder (eval : X → Fin (n + 1) → ℝ) (v : I) (hv : v ∈ S)
      (hmEval : ∀ i, Measurable (fun ω => eval ω i))
      (heval : ∀ p i, eval (E p) i = p i v) :
      ∀ᵐ ω ∂P, StrictMono (eval ω) := by
    have hmOrder : MeasurableSet {ω | StrictMono (eval ω)} := by
      change MeasurableSet {ω | ∀ i j, i < j → eval ω i < eval ω j}
      simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt (hmEval i) (hmEval j)
    apply hPB.ae_le
    apply (ae_map_iff hE.aemeasurable hmOrder).2
    filter_upwards [ae_cond_mem₀ hAnull'] with p hp
    intro i j hij
    rw [heval, heval]
    exact hp.1 v hv hij
  have hol := horder left s (Or.inl le_rfl) hleft hlE
  have hor := horder right t (Or.inr le_rfl) hright hrE
  -- Read both measurable exterior tests through the physical observation.
  have hcut (eval : X → Fin (n + 1) → ℝ) (v : I) (hv : v = s ∨ v = t)
      (hmEval : ∀ i, Measurable (fun ω => eval ω i))
      (heval : ∀ p i, eval (E p) i = p i v) :
      P {ω | H < eval ω (Fin.last n)} < ENNReal.ofReal b ∧
      P {ω | eval ω 0 ≤ -H} < ENNReal.ofReal b := by
    obtain ⟨hu, hl⟩ := hcuts T hT hTU f hf ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hfx hfy hXY v hv
    change (cond μ D).map E _ < _ ∧ (cond μ D).map E _ < _
    rw [Measure.map_apply hE (measurableSet_lt measurable_const (hmEval _)),
      Measure.map_apply hE (measurableSet_le (hmEval _) measurable_const)]
    simpa only [preimage_ofPred_eq, heval] using And.intro hu hl
  obtain ⟨hul, hll⟩ := hcut left s (Or.inl rfl) hleft hlE
  obtain ⟨hur, hlr⟩ := hcut right t (Or.inr rfl) hright hrE
  -- The bad acceptance test is the exact non-strict test of (50).
  let Bad := {ω : X | a ω ≤ ENNReal.ofReal (ε ^ 3)}
  have haP := haB.mono_ac hPB
  have hBad : NullMeasurableSet Bad P :=
    (measurableSet_le haP.measurable_mk
      (measurable_const : Measurable (fun _ : X => ENNReal.ofReal (ε ^ 3)))).nullMeasurableSet.congr
        (by
      filter_upwards [haP.ae_eq_mk] with ω hω
      simp only [Bad, mem_ofPred_eq, hω])
  have hlow : P Bad < ENNReal.ofReal b := by
    change (cond μ D).map E Bad < _
    rw [Measure.map_apply₀ hE.aemeasurable hBad]
    have h := haccept ε hε hε₀' T hT hTU f hf ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hfx hfy hXY
    exact (show (cond μ D) (E ⁻¹' Bad) < ENNReal.ofReal ε by
      change (cond μ D) {p | a (E p) ≤ ENNReal.ofReal (ε ^ 3)} < ENNReal.ofReal ε
      simpa only [a, hlE, hrE] using h).trans
      ((ENNReal.ofReal_lt_ofReal_iff hb).2 hεb)
  -- Literal measurability uses the completed acceptance test and Borel heights.
  have hcap : MeasurableSet {ω : X | ∀ i, |left ω i| ≤ H ∧ |right ω i| ≤ H} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le (hleft i).abs measurable_const).inter
        (measurableSet_le (hright i).abs measurable_const)
  have hGood : NullMeasurableSet Good P := by
    have h := hBad.compl.inter hcap.nullMeasurableSet
    simpa only [Bad, Good, Set.compl_ofPred, not_le, Set.ofPred_and] using h
  refine ⟨hGood, ?_⟩
  -- Under strict order the bottom and top tests control every row.
  let Fail := (((Bad ∪ {ω | H < left ω (Fin.last n)}) ∪ {ω | left ω 0 ≤ -H}) ∪
    {ω | H < right ω (Fin.last n)}) ∪ {ω | right ω 0 ≤ -H}
  have hsub : ∀ᵐ ω ∂P, ω ∈ Goodᶜ → ω ∈ Fail := by
    filter_upwards [hol, hor] with ω hl hr hω
    by_contra hn
    simp only [Fail, mem_union, mem_ofPred_eq, not_or, not_lt, not_le, Bad] at hn
    apply hω
    refine ⟨hn.1.1.1.1, fun i => ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩⟩
    · exact hn.1.1.2.le.trans (hl.monotone (Fin.zero_le i))
    · exact (hl.monotone (Fin.le_last i)).trans hn.1.1.1.2
    · exact hn.2.le.trans (hr.monotone (Fin.zero_le i))
    · exact (hr.monotone (Fin.le_last i)).trans hn.1.2
  -- Sum the five bounds and take the complement in the probability law.
  have hfail : P Fail ≤ ENNReal.ofReal (b + b + b + b + b) := by
    simp only [ENNReal.ofReal_add (by positivity : 0 ≤ b + b + b + b) hb.le,
      ENNReal.ofReal_add (by positivity : 0 ≤ b + b + b) hb.le,
      ENNReal.ofReal_add (by positivity : 0 ≤ b + b) hb.le, ENNReal.ofReal_add hb.le hb.le]
    exact (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add hlow.le hul.le)) hll.le)) hur.le)) hlr.le)
  have hcompl : P Goodᶜ < ENNReal.ofReal (min error 1) :=
    (measure_mono_ae hsub).trans_lt (hfail.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (lt_min herror
      zero_lt_one)).2 (by
      dsimp [b]
      linarith only [lt_min herror (zero_lt_one : (0 : ℝ) < 1)])))
  have htotal := measure_add_measure_compl₀ hGood
  rw [measure_univ] at htotal
  have hadd := ENNReal.add_lt_add_left (measure_ne_top P Good) hcompl
  rw [htotal] at hadd
  have hmin : ENNReal.ofReal (min error 1) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (min_le_right error 1)
  exact (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (min_le_left error 1)) 1).trans_lt
    ((ENNReal.sub_lt_iff_lt_right ENNReal.ofReal_ne_top hmin).2 hadd)

end PathLaws.DL
