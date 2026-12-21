/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralAcceptancePositiveEvent
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralAcceptanceLowTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHExteriorCentralActualTilt

/-! # CH central acceptance full law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- Completed-measure version of `ch_central_acceptance_low_tail` for the
section weights in Corwin–Hammond Lemma 5.17, (50)–(51). -/
theorem ch_central_acceptance_completed_low_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → ℝ≥0∞) (ha : AEMeasurable a μ) (ha_le : ∀ x, a x ≤ 1)
    (ε : ℝ≥0∞) (hε0 : 0 < ε) (hgood : ε < μ {x | ε < a x}) :
    let Z := ∫⁻ x, a x ∂μ
    let P := μ.withDensity (fun x => Z⁻¹ * a x)
    NullMeasurableSet {x | a x ≤ ε ^ 3} P ∧
      P {x | a x ≤ ε ^ 3} < ε := by
  -- Clamp a measurable representative without changing the literal weight almost everywhere.
  let b : Ω → ℝ≥0∞ := fun x => min (ha.mk a x) 1
  have hb : Measurable b := ha.measurable_mk.min measurable_const
  have hab : a =ᵐ[μ] b := by
    filter_upwards [ha.ae_eq_mk] with x hx
    simp only [b, ← hx, min_eq_left (ha_le x)]
  have hgood' : ε < μ {x | ε < b x} := by
    apply hgood.trans_eq
    apply measure_congr
    filter_upwards [hab] with x hx
    simp only [hx]
  have hε1 : ε < 1 := hgood.trans_le prob_le_one
  -- Lemma 5.16's good mass supplies the strict low-tail estimate for the representative.
  obtain ⟨_, _, htail⟩ := ch_central_acceptance_low_tail μ b hb
    (fun x => min_le_right _ _) ε hε0 hε1 hgood'
  have hint : (∫⁻ x, a x ∂μ) = ∫⁻ x, b x ∂μ := lintegral_congr_ae hab
  -- The normalizer and tilted measure agree for the two versions of the weight.
  have hdensity : μ.withDensity (fun x => (∫⁻ x, a x ∂μ)⁻¹ * a x) =
      μ.withDensity (fun x => (∫⁻ x, b x ∂μ)⁻¹ * b x) := by
    rw [hint]
    apply withDensity_congr_ae
    filter_upwards [hab] with x hx
    rw [hx]
  let P := μ.withDensity (fun x => (∫⁻ x, a x ∂μ)⁻¹ * a x)
  -- Absolute continuity transfers the literal threshold event to the tilted law.
  have habP : a =ᵐ[P] b := (withDensity_absolutelyContinuous _ _).ae_le hab
  have hevent : {x | a x ≤ ε ^ 3} =ᵐ[P] {x | b x ≤ ε ^ 3} := by
    filter_upwards [habP] with x hx
    simp only [hx]
  have hmeas : MeasurableSet {x | b x ≤ ε ^ 3} := measurableSet_le hb measurable_const
  refine ⟨hmeas.nullMeasurableSet.congr hevent.symm, ?_⟩
  rw [measure_congr hevent]
  change (μ.withDensity (fun x => (∫⁻ x, a x ∂μ)⁻¹ * a x)) _ < ε
  rw [hdensity]
  exact htail


/-- Corwin–Hammond Lemma 5.17, (50): the literal central acceptance at the
inner cuts has a uniformly small lower tail under the full conditioned law. -/
theorem ch_central_acceptance_full_law
    (n : ℕ) (K : ℝ≥0) (M U : ℝ) (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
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
      let J := Icc (1 : ℝ) ((T : ℝ) - 1)
      let s : I := ⟨1, by constructor <;> linarith⟩
      let t : I := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
      let hpos : (0 : ℝ) < T := by linarith
      let hmid : (1 : ℝ) < (T : ℝ) - 1 := by linarith
      let L := Fin (n + 1) → C(I, ℝ)
      let μ := Measure.pi fun i =>
        (brownianBridgeLaw hpos (x i) (y i) standardWienerPathLaw : Measure C(I, ℝ))
      let D : Set L := {p | (∀ u : I, StrictMono (fun i => p i u)) ∧ ∀ u : I, f u < p 0 u}
      let aPhys := fun p : L =>
        (Measure.pi fun i =>
          (brownianBridgeLaw hmid (p i s) (p i t) standardWienerPathLaw : Measure C(J, ℝ)))
          {b | (∀ u : J, StrictMono (fun i => b i u)) ∧ ∀ u : J, f u < b 0 u}
      (cond μ D) {p | aPhys p ≤ ENNReal.ofReal (ε ^ 3)} < ENNReal.ofReal ε := by
  classical
  obtain ⟨ε₀, hε₀, hpositive⟩ := ch_central_acceptance_positive_event n K M U hK hM hU
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall T hT hTU f hf hCM x y hx hy hfx hfy hXY I J s t hpos hmid L μ D aPhys
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  -- Endpoint contact makes the Lipschitz majorant admissible for the tilt.
  obtain ⟨hg0, hgT⟩ := ch_leastConcaveMajorant_endpoints hpos f g hg hfg hleast
  let G : C(I, ℝ) := ⟨fun u => g u, hLip.continuous⟩
  have hfg' : ∀ u : I, f u ≤ G u := fun u => hfg u u.property
  have hxg : G ⟨0, le_rfl, hpos.le⟩ < x 0 := by simpa [G, hg0] using hfx
  have hyg : G ⟨T, hpos.le, le_rfl⟩ < y 0 := by simpa [G, hgT] using hfy
  have hs : (0 : ℝ) < 1 := by norm_num
  have htT : (T : ℝ) - 1 < T := by linarith
  let F := chExteriorCentralObserve (n := n) hs hmid htT
  let E := fun p : L => (F p).1
  let A : Set L := {p | (∀ u : I, ((u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u) →
      StrictMono (fun i => p i u)) ∧
    ∀ u : I, ((u : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ u) → f u < p 0 u}
  let B := (cond μ A).map E
  let a := fun ω : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ)-1) T, ℝ) =>
    (Measure.pi fun i : Fin (n + 1) =>
    (brownianBridgeLaw hmid ((ω i).1 ⟨1, hs.le, le_rfl⟩)
      ((ω i).2 ⟨(T : ℝ)-1, le_rfl, htT.le⟩) standardWienerPathLaw : Measure C(J, ℝ)))
    {p | (∀ u : J, StrictMono (fun i => p i u)) ∧ ∀ u : J, f u < p 0 u}
  have hE : Measurable E := measurable_fst.comp
    (ch_brownian_bridge_vector_exterior_central_split_law hs hmid htT x y).1
  -- Both central bridge pins are the observed inner-cut heights.
  have haPhys (p : L) : aPhys p = a (E p) := by
    simp [aPhys, a, E, F, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion, s, t]
  obtain ⟨hZpos, ha, hZ, htilt⟩ := ch_exterior_central_actual_tilt T (by linarith) n x y hx hy
    (fun u => f u) G hfg' hxg hyg
  rw [hZ] at htilt
  let Z := ∫⁻ ω, a ω ∂B
  have htilt' : (cond μ D).map E = B.withDensity (fun ω => Z⁻¹ * a ω) := by
    simpa only [B, E, F, A, D, μ, a, I, J, Z, mem_ofPred_eq] using htilt
  -- The positive event makes the strip-conditioned measure a probability law.
  have hApos : μ A ≠ 0 := by
    have hp := hpositive T hT hTU f hf ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hfx hfy hXY ε hε hεsmall
    intro hz
    have hh : cond μ A = 0 := cond_eq_zero_of_meas_eq_zero hz
    change ENNReal.ofReal ε < (cond μ A) _ at hp
    rw [hh] at hp
    simp at hp
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure hApos
  let : IsProbabilityMeasure B := inferInstance
  have ha' : AEMeasurable a B := by simpa only [B, E, F, A, μ, a, I, J, mem_ofPred_eq] using ha
  have hgoodN : NullMeasurableSet {ω | ENNReal.ofReal ε < a ω} B :=
    (measurableSet_lt (measurable_const : Measurable (fun _ => ENNReal.ofReal ε))
      ha'.measurable_mk).nullMeasurableSet.congr (by
      filter_upwards [ha'.ae_eq_mk] with ω hω
      simp only [hω])
  -- Pull the measurable exterior good event back to the physical strip law.
  have hgood : ENNReal.ofReal ε < B {ω | ENNReal.ofReal ε < a ω} := by
    rw [show B = (cond μ A).map E from rfl, Measure.map_apply₀ hE.aemeasurable hgoodN]
    change ENNReal.ofReal ε < (cond μ A) {p | ENNReal.ofReal ε < a (E p)}
    have hp := hpositive T hT hTU f hf ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hfx hfy hXY ε hε hεsmall
    simpa only [μ, A, aPhys, I, J, s, t, hpos, hmid, haPhys] using hp
  have hale (ω) : a ω ≤ 1 := by
    dsimp only [a]
    exact prob_le_one
  -- Apply (51) to the exterior law and pull the completed bad event back.
  obtain ⟨hbadN, hbad⟩ := ch_central_acceptance_completed_low_tail B a ha' hale
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε) hgood
  have hbadN' : NullMeasurableSet {ω | a ω ≤ (ENNReal.ofReal ε) ^ 3} ((cond μ D).map E) := by
    rw [htilt']
    exact hbadN
  have hbad' : (cond μ D) {p | aPhys p ≤ (ENNReal.ofReal ε) ^ 3} < ENNReal.ofReal ε := by
    have heq := Measure.map_apply₀ (μ := cond μ D) hE.aemeasurable hbadN'
    rw [htilt'] at heq
    have := hbad
    rw [heq] at this
    change (cond μ D) {p | a (E p) ≤ (ENNReal.ofReal ε) ^ 3} < ENNReal.ofReal ε at this
    simpa only [haPhys] using this
  rwa [ENNReal.ofReal_pow hε.le]


/-- Corwin–Hammond Proposition 5.6, (31), on bounded-duration interval pairs:
for each error tolerance one positive acceptance threshold works uniformly. -/
theorem ch_central_acceptance_uniform_threshold
    (n : ℕ) (K : ℝ≥0) (M U : ℝ) (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U)
    (η : ℝ) (hη : 0 < η) :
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
      let I := Icc (0 : ℝ) (T : ℝ)
      let J := Icc (1 : ℝ) ((T : ℝ) - 1)
      let s : I := ⟨1, by constructor <;> linarith⟩
      let t : I := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
      let hpos : (0 : ℝ) < T := by linarith
      let hmid : (1 : ℝ) < (T : ℝ) - 1 := by linarith
      let L := Fin (n + 1) → C(I, ℝ)
      let μ := Measure.pi fun i =>
        (brownianBridgeLaw hpos (x i) (y i) standardWienerPathLaw : Measure C(I, ℝ))
      let D : Set L := {p | (∀ u : I, StrictMono (fun i => p i u)) ∧ ∀ u : I, f u < p 0 u}
      let aPhys := fun p : L =>
        (Measure.pi fun i =>
          (brownianBridgeLaw hmid (p i s) (p i t) standardWienerPathLaw : Measure C(J, ℝ)))
          {b | (∀ u : J, StrictMono (fun i => b i u)) ∧ ∀ u : J, f u < b 0 u}
      (cond μ D) {p | aPhys p < ENNReal.ofReal δ} < ENNReal.ofReal η := by
  obtain ⟨ε₀, hε₀, hfull⟩ := ch_central_acceptance_full_law n K M U hK hM hU
  -- Choose the threshold before introducing any interval, wall, or pins.
  let ε := min ε₀ η / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₀' : ε < ε₀ := by dsimp [ε]; linarith [min_le_left ε₀ η]
  have hεη : ε < η := by dsimp [ε]; linarith [min_le_right ε₀ η]
  refine ⟨ε ^ 3, pow_pos hε _, ?_⟩
  intro T hT hTU f hf hCM x y hx hy hfx hfy hXY I J s t hpos hmid L μ D aPhys
  have htail := hfull ε hε hε₀' T hT hTU f hf hCM x y hx hy hfx hfy hXY
  have hsubset : {p : L | aPhys p < ENNReal.ofReal (ε ^ 3)} ⊆
      {p : L | aPhys p ≤ ENNReal.ofReal (ε ^ 3)} := by
    intro p hp
    exact (show aPhys p < ENNReal.ofReal (ε ^ 3) from hp).le
  exact (measure_mono hsubset).trans_lt (htail.trans
    ((ENNReal.ofReal_lt_ofReal_iff hη).2 hεη))

end PathLaws.DL
