/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHScalarCappedBridgeMonotone
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHConstantCeilingBridgeMinimum
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonSingletonSubwindow
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeMonotone
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHExteriorCentralActualTilt
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripNoWallCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Comparison

/-! # CH melon rank lower step -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PathLaws.DL

open BrownianBridgeGibbs AvoidingWalk

-- Use the accepted chord translation and reflect the centered bridge.
private theorem bridge_reflect (T : ℝ≥0) (hT : (0 : ℝ) < T) (a b : ℝ) :
    (brownianBridgeLaw hT a b standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map
      (fun p => -p) = brownianBridgeLaw hT (-a) (-b) standardWienerPathLaw := by
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let z : NonnegativePath := ContinuousMap.const _ 0
  let chord := brownianBridgePath hT a b z
  let chord' := brownianBridgePath hT (-a) (-b) z
  have hchord : chord' = -chord := by
    ext t
    change 0 - (t.val - 0) / (T - 0) * 0 + -a + (t.val - 0) / (T - 0) * (-b - -a) =
      -(0 - (t.val - 0) / (T - 0) * 0 + a + (t.val - 0) / (T - 0) * (b - a))
    ring
  have hneg : μ.map (fun p => -p) = μ := ch_centered_bridge_negation T hT
  rw [← ch_centered_bridge_add_chord_law hT a b,
    ← ch_centered_bridge_add_chord_law hT (-a) (-b)]
  change (μ.map (fun p => p + chord)).map (fun p => -p) = μ.map (fun p => p + chord')
  rw [hchord]
  conv_rhs => rw [← hneg, Measure.map_map (by fun_prop) (by fun_prop)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [add_comm]

-- Time normalization commutes with height reflection, without changing T.
private theorem unit_bridge_reflect (T : ℝ≥0) (hT : (0 : ℝ) < T) (a b : ℝ) :
    (unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (a, b)) :
      Measure C(Icc (0 : ℝ) 1, ℝ)).map (fun p => -p) =
    unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (-a, -b)) := by
  have hmap := map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT a b
  have hmap' := map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT (-a) (-b)
  simp only [sub_zero] at hmap hmap'
  rw [← hmap, ← hmap', ← bridge_reflect T hT a b]
  rw [Measure.map_map (by fun_prop) (continuous_bridgeTimeChange hT).measurable,
    Measure.map_map (continuous_bridgeTimeChange hT).measurable (by fun_prop)]
  congr 1

-- Push the physical ceiling law to a reflected lower-wall law on the unit
-- interval. Surjectivity of the clock preserves both all-times and crossing events.
private theorem reflected_unit_crossing (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b c : ℝ) (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
      brownianBridgeLaw hT a b standardWienerPathLaw
    let ν : Measure C(Icc (0 : ℝ) 1, ℝ) :=
      unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (-a, -b))
    (cond μ {p | ∀ t, p t < g t}) {p | ∃ t, p t < c} =
    (cond ν {p | ∀ t, -(bridgeTimeChange hT g) t < p t})
      {p | ∃ t, -c < p t} := by
  intro μ ν
  let H : C(Icc (0 : ℝ) (T : ℝ), ℝ) → C(Icc (0 : ℝ) 1, ℝ) :=
    fun p => -(bridgeTimeChange hT p)
  let E : Set C(Icc (0 : ℝ) 1, ℝ) :=
    {p | ∀ t, -(bridgeTimeChange hT g) t < p t}
  let D : Set C(Icc (0 : ℝ) 1, ℝ) := {p | ∃ t, -c < p t}
  have hH : Measurable H := (continuous_bridgeTimeChange hT).measurable.neg
  have hE : MeasurableSet E := (isOpen_strict_wall (-(bridgeTimeChange hT g))).measurableSet
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simp only [D, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt continuous_const (continuous_eval_const t)
  have hmap : μ.map H = ν := by
    change μ.map ((fun p : C(Icc (0 : ℝ) 1, ℝ) => -p) ∘ bridgeTimeChange hT) = ν
    rw [← Measure.map_map (by fun_prop) (continuous_bridgeTimeChange hT).measurable]
    rw [map_bridgeTimeChange_brownianBridgeLaw]
    simpa only [sub_zero] using unit_bridge_reflect T hT a b
  have hpreE : H ⁻¹' E = {p | ∀ t, p t < g t} := by
    ext p
    change (∀ t, -(bridgeTimeChange hT g) t < -(bridgeTimeChange hT p) t) ↔ _
    simp only [neg_lt_neg_iff]
    exact ((unitTime_surjective hT).forall (p := fun t => p t < g t)).symm
  have hpreD : H ⁻¹' D = {p | ∃ t, p t < c} := by
    ext p
    change (∃ t, -c < -(bridgeTimeChange hT p) t) ↔ _
    simp only [neg_lt_neg_iff]
    exact ((unitTime_surjective hT).exists (p := fun t => p t < c)).symm
  have hc := map_cond_preimage μ H hH E hE
  rw [hmap, hpreE] at hc
  rw [← hc, Measure.map_apply hH hD, hpreD]

-- Evaluating a singleton product transports its conditioning exactly. This is
-- the product-to-scalar step in the unit-clock coupling used in Lemma 5.2.
/-- Lean derivation using `map_cond_preimage` and `measurePreserving_piUnique`.
Singleton evaluation transports a conditioned product law to its scalar law. -/
theorem singleton_cond_map {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E : Set X) (hE : MeasurableSet E) :
    (cond (Measure.pi (fun _ : Fin 1 => μ))
      {z : Fin 1 → X | z 0 ∈ E}).map (fun z => z 0) = cond μ E := by
  let e : (Fin 1 → X) → X := fun z => z 0
  have he : Measurable e := measurable_pi_apply 0
  have hm : (Measure.pi (fun _ : Fin 1 => μ)).map e = μ := by
    have h := (measurePreserving_piUnique (fun _ : Fin 1 => μ)).map_eq
    have heq : (MeasurableEquiv.piUnique (fun _ : Fin 1 => X) :
        (Fin 1 → X) → X) = e := by
      funext z
      have hd : (default : Fin 1) = 0 := Subsingleton.elim _ _
      change z default = z 0
      rw [hd]
    rw [heq] at h
    exact h
  change (cond (Measure.pi (fun _ : Fin 1 => μ)) (e ⁻¹' E)).map e = _
  rw [map_cond_preimage _ e he E hE, hm]

-- Project a singleton ordered coupling; reflected crossing is increasing.
private theorem singleton_crossing_of_coupling
    (μ ν : Measure C(Icc (0 : ℝ) 1, ℝ))
 (E F : Set C(Icc (0 : ℝ) 1, ℝ))
    (hE : MeasurableSet E) (hF : MeasurableSet F) (c : ℝ)
    (Q : ProbabilityMeasure ((Fin 1 → C(Icc (0 : ℝ) 1, ℝ)) ×
      (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))))
    (hfst : (Q.map Prod.fst : Measure _) = cond (Measure.pi (fun _ : Fin 1 => μ))
      {z | z 0 ∈ E})
    (hsnd : (Q.map Prod.snd : Measure _) = cond (Measure.pi (fun _ : Fin 1 => ν))
      {z | z 0 ∈ F})
    (hord : (Q : Measure ((Fin 1 → C(Icc (0 : ℝ) 1, ℝ)) ×
      (Fin 1 → C(Icc (0 : ℝ) 1, ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1) :
    (cond μ E) {p | ∃ t, c < p t} ≤ (cond ν F) {p | ∃ t, c < p t} := by
  let C : Set C(Icc (0 : ℝ) 1, ℝ) := {p | ∃ t, c < p t}
  have hC : MeasurableSet C := by
    apply IsOpen.measurableSet
    simp only [C, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt continuous_const (continuous_eval_const t)
  let ρ : Measure ((Fin 1 → C(Icc (0 : ℝ) 1, ℝ)) ×
      (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))) := Q
  have horder : ∀ᵐ z ∂ρ, ∀ i t, z.1 i t ≤ z.2 i t := by
    apply (ae_iff_measure_eq
      (isClosed_interpolated_order 1 1).measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using hord
  have h₁ : (ρ.map Prod.fst).map (fun z => z 0) = cond μ E := by
    change ((Q.map Prod.fst : Measure (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))).map
      (fun z => z 0)) = _
    rw [hfst, singleton_cond_map μ E hE]
  have h₂ : (ρ.map Prod.snd).map (fun z => z 0) = cond ν F := by
    change ((Q.map Prod.snd : Measure (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))).map
      (fun z => z 0)) = _
    rw [hsnd, singleton_cond_map ν F hF]
  change (cond μ E) C ≤ (cond ν F) C
  rw [← h₁, ← h₂, Measure.map_apply (measurable_pi_apply 0) hC,
    Measure.map_apply (measurable_pi_apply 0) hC,
    Measure.map_apply measurable_fst ((measurable_pi_apply 0) hC),
    Measure.map_apply measurable_snd ((measurable_pi_apply 0) hC)]
  apply measure_mono_ae
  filter_upwards [horder] with z hz h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.trans_le (hz 0 t)⟩

-- Lemma 5.2's endpoint and wall comparisons, on the unit clock. The kernel
-- still carries the physical duration T; only the time parameter is changed.
private theorem unit_one_wall_crossing (T : ℝ) (hT : 0 < T)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (a b A B c : ℝ)
    (hfa : f 0 < a) (hfb : f T < b) (hgA : g 0 < A) (hgB : g T < B)
    (ha : a ≤ A) (hb : b ≤ B) (hfg : ∀ t ∈ Icc 0 T, f t ≤ g t) :
    let μ := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (a, b))
    let ν := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (A, B))
    let E := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ u,
      bridgeTimeChange hT (⟨fun t => f t.val, hf.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) u < p u}
    let F := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ u,
      bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) u < p u}
    (cond μ E) {p | ∃ t, c < p t} ≤ (cond ν F) {p | ∃ t, c < p t} := by
  intro μ ν E F
  let x : Fin 1 → ℝ := fun _ => a
  let y : Fin 1 → ℝ := fun _ => b
  let X : Fin 1 → ℝ := fun _ => A
  let Y : Fin 1 → ℝ := fun _ => B
  let : Subsingleton (Fin 1) := ⟨fun i j => Fin.ext (by
    have hi := i.isLt
    have hj := j.isLt
    omega)⟩
  obtain ⟨Q, h₁, h₂, ho⟩ := brownian_strip_avoiding_bridge_ordered_coupling
    T hT 0 1 0 (by norm_num) f g hf hg x y X Y
    (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    (fun _ => hfa) (fun _ => hfb) (fun _ => hgA) (fun _ => hgB)
    (fun _ => ha) (fun _ => hb) hfg
  have hE : MeasurableSet E := (isOpen_strict_wall _).measurableSet
  have hF : MeasurableSet F := (isOpen_strict_wall _).measurableSet
  have hstrip (u : Icc (0 : ℝ) 1) : u ∈ stripGapSet 1 0 := Or.inl u.property.2
  have h₁' : (Q.map Prod.fst : Measure _) = cond (Measure.pi (fun _ : Fin 1 => μ))
      {z | z 0 ∈ E} := by
    convert h₁ using 1
    congr 1
    ext z
    constructor
    · intro hz u _
      exact ⟨fun i => by simpa only [Subsingleton.elim i 0] using hz u,
        Subsingleton.strictMono _⟩
    · intro hz u
      exact (hz u (hstrip u)).1 0
  have h₂' : (Q.map Prod.snd : Measure _) = cond (Measure.pi (fun _ : Fin 1 => ν))
      {z | z 0 ∈ F} := by
    convert h₂ using 1
    congr 1
    ext z
    constructor
    · intro hz u _
      exact ⟨fun i => by simpa only [Subsingleton.elim i 0] using hz u,
        Subsingleton.strictMono _⟩
    · intro hz u
      exact (hz u (hstrip u)).1 0
  exact singleton_crossing_of_coupling μ ν E F hE hF c Q h₁' h₂' ho

/-- Lean derivation projecting
`brownian_avoiding_bridge_ordered_coupling_no_wall_to_wall` onto its
singleton paths. The two marginals are the free law and the lower-wall law. -/
theorem unit_no_wall_singleton_coupling (T : ℝ) (hT : 0 < T)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 T)) (a b A B : ℝ)
    (hgA : g 0 < A) (hgB : g T < B) (ha : a ≤ A) (hb : b ≤ B) :
    let μ := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (a, b))
    let ν := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (A, B))
    let F := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ u,
      bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) u < p u}
    ∃ ρ : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)),
      ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = cond ν F ∧
      ∀ᵐ z ∂ρ, ∀ t, z.1 t ≤ z.2 t := by
  intro μ ν F
  let : IsMarkovKernel (unitBridgeKernel standardWienerPathLaw) :=
    BrownianBridgeGibbs.isMarkovKernel_unitBridgeKernel standardWienerPathLaw
  let x : Fin 1 → ℝ := fun _ => a
  let y : Fin 1 → ℝ := fun _ => b
  let X : Fin 1 → ℝ := fun _ => A
  let Y : Fin 1 → ℝ := fun _ => B
  let : Subsingleton (Fin 1) := ⟨fun i j => Fin.ext (by
    have hi := i.isLt
    have hj := j.isLt
    omega)⟩
  obtain ⟨Q, h₁, h₂, ho⟩ := brownian_avoiding_bridge_ordered_coupling_no_wall_to_wall
    T hT 0 g hg x y X Y
    (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    (fun _ => hgA) (fun _ => hgB) (fun _ => ha) (fun _ => hb)
  have hF : MeasurableSet F := (isOpen_strict_wall _).measurableSet
  have h₁' : (Q.map Prod.fst : Measure _) = cond (Measure.pi (fun _ : Fin 1 => μ))
      {z | z 0 ∈ (univ : Set C(Icc (0 : ℝ) 1, ℝ))} := by
    convert h₁ using 1
    congr 1
    ext z
    simp only [mem_ofPred_eq, mem_univ, true_iff]
    intro u
    exact Subsingleton.strictMono _
  have h₂' : (Q.map Prod.snd : Measure _) = cond (Measure.pi (fun _ : Fin 1 => ν))
      {z | z 0 ∈ F} := by
    convert h₂ using 1
    congr 1
    ext z
    constructor
    · intro hz
      exact ⟨fun i u => by simpa only [Subsingleton.elim i 0] using hz u,
        fun _ => Subsingleton.strictMono _⟩
    · intro hz u
      exact hz.1 0 u
  -- Evaluate the two product marginals at the sole row.
  let ρ : Measure ((Fin 1 → C(Icc (0 : ℝ) 1, ℝ)) ×
      (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))) := Q
  let e := fun (z : (Fin 1 → C(Icc (0 : ℝ) 1, ℝ)) ×
      (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))) => (z.1 0, z.2 0)
  have heval : Measurable (fun z : Fin 1 → C(Icc (0 : ℝ) 1, ℝ) => z 0) :=
    measurable_pi_apply 0
  have he : Measurable e :=
    (heval.comp measurable_fst).prodMk (heval.comp measurable_snd)
  have hμ : (ρ.map Prod.fst).map (fun z => z 0) = μ := by
    change (Q.map Prod.fst : Measure (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))).map (fun z => z 0) = μ
    rw [h₁', singleton_cond_map μ univ MeasurableSet.univ, ProbabilityTheory.cond_univ]
  have hν : (ρ.map Prod.snd).map (fun z => z 0) = cond ν F := by
    change (Q.map Prod.snd : Measure (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))).map (fun z => z 0) = cond ν F
    rw [h₂', singleton_cond_map ν F hF]
  have horder : ∀ᵐ z ∂ρ, ∀ i t, z.1 i t ≤ z.2 i t := by
    apply (ae_iff_measure_eq
      (isClosed_interpolated_order 1 1).measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using ho
  refine ⟨ρ.map e, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst he]
    rw [Measure.map_map heval measurable_fst] at hμ
    exact hμ
  · rw [Measure.map_map measurable_snd he]
    rw [Measure.map_map heval measurable_snd] at hν
    exact hν
  · exact (ae_map_iff he.aemeasurable order_closed.measurableSet).2
      (horder.mono fun z hz => hz 0)

-- The reflected crossing event increases along the singleton ordered paths.
private theorem unit_no_wall_crossing (T : ℝ) (hT : 0 < T)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 T)) (a b A B c : ℝ)
    (hgA : g 0 < A) (hgB : g T < B) (ha : a ≤ A) (hb : b ≤ B) :
    let μ := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (a, b))
    let ν := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (A, B))
    let F := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ u,
      bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) u < p u}
    μ {p | ∃ t, c < p t} ≤ (cond ν F) {p | ∃ t, c < p t} := by
  intro μ ν F
  obtain ⟨ρ, hμ, hν, horder⟩ :=
    unit_no_wall_singleton_coupling T hT g hg a b A B hgA hgB ha hb
  change ρ.map Prod.fst = μ at hμ
  change ρ.map Prod.snd = cond ν F at hν
  let D : Set C(Icc (0 : ℝ) 1, ℝ) := {p | ∃ t, c < p t}
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simp only [D, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt continuous_const (continuous_eval_const t)
  change μ D ≤ (cond ν F) D
  rw [← hμ, ← hν, Measure.map_apply measurable_fst hD, Measure.map_apply measurable_snd hD]
  apply measure_mono_ae
  filter_upwards [horder] with z hz h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.trans_le (hz t)⟩

/-- The final comparison in Corwin–Hammond Lemma 5.2 (Lemma 2.6).
Reflect height to impose the constant ceiling at the same reference pins. -/
theorem fixed_pins_free_to_ceiling_crossing (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x q c : ℝ) (hx : x < q) :
    (brownianBridgeLaw hT (-q) (-q) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∃ t, p t < c} ≤
    (cond (brownianBridgeLaw hT (-q) (-q) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∀ t, p t < -x})
      {p | ∃ t, p t < c} := by
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT (-q) (-q) standardWienerPathLaw
  let ν : Measure C(Icc (0 : ℝ) 1, ℝ) :=
    unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (q, q))
  let H : C(Icc (0 : ℝ) (T : ℝ), ℝ) → C(Icc (0 : ℝ) 1, ℝ) :=
    fun p => -(bridgeTimeChange hT p)
  let D : Set C(Icc (0 : ℝ) 1, ℝ) := {p | ∃ t, -c < p t}
  have hH : Measurable H := (continuous_bridgeTimeChange hT).measurable.neg
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simp only [D, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt continuous_const (continuous_eval_const t)
  have hmap : μ.map H = ν := by
    change μ.map ((fun p : C(Icc (0 : ℝ) 1, ℝ) => -p) ∘ bridgeTimeChange hT) = ν
    rw [← Measure.map_map (by fun_prop) (continuous_bridgeTimeChange hT).measurable]
    rw [map_bridgeTimeChange_brownianBridgeLaw]
    simpa only [sub_zero, neg_neg] using unit_bridge_reflect T hT (-q) (-q)
  have hpre : H ⁻¹' D = {p | ∃ t, p t < c} := by
    ext p
    change (∃ t, -c < -(bridgeTimeChange hT p) t) ↔ _
    simp only [neg_lt_neg_iff]
    exact ((unitTime_surjective hT).exists (p := fun t => p t < c)).symm
  have hfree : μ {p | ∃ t, p t < c} = ν D := by
    rw [← hmap, Measure.map_apply hH hD, hpre]
  have hc := unit_no_wall_crossing T hT (fun _ => x) continuousOn_const
    q q q q (-c) hx hx le_rfl le_rfl
  change μ {p | ∃ t, p t < c} ≤
    (cond (brownianBridgeLaw hT (-q) (-q) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ∀ t, p t < (ContinuousMap.const _ (-x)) t}) {p | ∃ t, p t < c}
  rw [hfree, reflected_unit_crossing T hT (-q) (-q) c (ContinuousMap.const _ (-x))]
  change ν D ≤ (cond (unitBridgeKernel standardWienerPathLaw
    (⟨(T : ℝ), hT⟩, (q, q))) {p | ∀ t, x < p t}) D at hc
  simpa [D, ν, bridgeTimeChange] using hc

/-- The free bridge comparisons in Corwin–Hammond Lemma 5.2. Lower the
pins by Lemma 2.7, then impose the constant ceiling by Lemma 2.6. -/
theorem free_to_ceiling_crossing (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b x q c : ℝ) (ha : -q ≤ a) (hb : -q ≤ b) (hx : x < q) :
    (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∃ t, p t < c} ≤
    (cond (brownianBridgeLaw hT (-q) (-q) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∀ t, p t < -x})
      {p | ∃ t, p t < c} := by
  let D : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) := {p | ∃ t, p t < c}
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simp only [D, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hlower : IsLowerSet D := by
    rintro p r hpr ⟨t, ht⟩
    exact ⟨t, (hpr t).trans_lt ht⟩
  -- Lemma 2.7 lowers both free bridge pins.
  have hpins := brownianBridgeLaw_lower_le hT standardWienerPathLaw ha hb hD hlower
  -- Lemma 2.6 imposes the ceiling at those fixed pins.
  exact hpins.trans (fixed_pins_free_to_ceiling_crossing T hT x q c hx)

-- Reflect the endpoint and ceiling monotonicity in Lemma 5.2 back to the
-- physical clock. Both bridges retain the same duration T.
private theorem ceiling_crossing_mono (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b a' b' c : ℝ) (g g' : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (ha : a' ≤ a) (hb : b' ≤ b) (hg : ∀ t, g' t ≤ g t)
    (hga : a < g ⟨0, le_rfl, hT.le⟩) (hgb : b < g ⟨T, hT.le, le_rfl⟩)
    (hg'a : a' < g' ⟨0, le_rfl, hT.le⟩) (hg'b : b' < g' ⟨T, hT.le, le_rfl⟩) :
    (cond (brownianBridgeLaw hT a b standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ∀ t, p t < g t}) {p | ∃ t, p t < c} ≤
    (cond (brownianBridgeLaw hT a' b' standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ∀ t, p t < g' t}) {p | ∃ t, p t < c} := by
  let f : ℝ → ℝ := fun t => -g (projIcc (0 : ℝ) (T : ℝ) hT.le t)
  let f' : ℝ → ℝ := fun t => -g' (projIcc (0 : ℝ) (T : ℝ) hT.le t)
  have hf : ContinuousOn f (Icc 0 T) := (g.continuous.comp continuous_projIcc).neg.continuousOn
  have hf' : ContinuousOn f' (Icc 0 T) := (g'.continuous.comp continuous_projIcc).neg.continuousOn
  have hf0 : f 0 < -a := by simpa [f] using neg_lt_neg hga
  have hfT : f T < -b := by simpa [f] using neg_lt_neg hgb
  have hf'0 : f' 0 < -a' := by simpa [f'] using neg_lt_neg hg'a
  have hf'T : f' T < -b' := by simpa [f'] using neg_lt_neg hg'b
  have hff : ∀ t ∈ Icc (0 : ℝ) T, f t ≤ f' t := by
    intro t _ht
    exact neg_le_neg (hg (projIcc (0 : ℝ) (T : ℝ) hT.le t))
  have h := unit_one_wall_crossing T hT f f' hf hf' (-a) (-b) (-a') (-b') (-c)
    hf0 hfT hf'0 hf'T (neg_le_neg ha) (neg_le_neg hb) hff
  rw [reflected_unit_crossing T hT a b c g, reflected_unit_crossing T hT a' b' c g']
  convert h using 1 <;> congr 3 <;> ext p <;>
    simp [f, f', bridgeTimeChange, ContinuousMap.comp_apply]

/-- The affine bridge law `map_affineBridgeRescale_brownianBridgeLaw` translates the clock without
changing endpoint heights or variance. -/
theorem bridge_time_translate {L R C D : ℝ} (hLR : L < R) (hCD : C < D)
    (e a b : ℝ) (hC : e + L = C) (hD : e + R = D) :
    (brownianBridgeLaw hCD a b standardWienerPathLaw : Measure C(Icc C D, ℝ)).map
      (fun p : C(Icc C D, ℝ) =>
        (⟨fun t : Icc L R => p ⟨e + t.val, by constructor <;> linarith [t.property.1,
                                                t.property.2]⟩,
          by fun_prop⟩ : C(Icc L R, ℝ))) =
      brownianBridgeLaw hLR a b standardWienerPathLaw := by
  have hC' : e + (1 : ℝ≥0) * L = C := by simpa only [NNReal.coe_one, one_mul] using hC
  have hD' : e + (1 : ℝ≥0) * R = D := by simpa only [NNReal.coe_one, one_mul] using hD
  cases hC'
  cases hD'
  have hm := map_affineBridgeRescale_brownianBridgeLaw hLR 1 one_pos e 0 0 a b
    standardWienerPathLaw standardWienerPathLaw
    standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
  have hf : affineBridgeRescale (a := L) (b := R) 1 e 0 0 =
      (fun p => ⟨fun t : Icc L R => p ⟨e + t.val,
        by constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩) := by
    funext p
    ext t
    simp only [affineBridgeRescale, ContinuousMap.coe_mk, NNReal.coe_one, Real.sqrt_one,
      inv_one, one_mul, zero_mul, add_zero]
    congr 1
    apply Subtype.ext
    change e + (1 : ℝ≥0) * t.val = e + t.val
    rw [NNReal.coe_one, one_mul]
  rw [hf] at hm
  simpa only [NNReal.coe_one, Real.sqrt_one, inv_one, one_mul, zero_mul, add_zero, zero_add] using
    hm

-- Translate the ceiling comparison to an arbitrary interval of equal duration.
private theorem interval_ceiling_crossing_mono {L R : ℝ} (h : L < R)
    (a b a' b' c : ℝ) (g g' : C(Icc L R, ℝ))
    (ha : a' ≤ a) (hb : b' ≤ b) (hg : ∀ t, g' t ≤ g t)
    (hga : a < g ⟨L, le_rfl, h.le⟩) (hgb : b < g ⟨R, h.le, le_rfl⟩)
    (hg'a : a' < g' ⟨L, le_rfl, h.le⟩) (hg'b : b' < g' ⟨R, h.le, le_rfl⟩) :
    (cond (brownianBridgeLaw h a b standardWienerPathLaw : Measure C(Icc L R, ℝ))
      {p | ∀ t, p t < g t}) {p | ∃ t, p t < c} ≤
    (cond (brownianBridgeLaw h a' b' standardWienerPathLaw : Measure C(Icc L R, ℝ))
      {p | ∀ t, p t < g' t}) {p | ∃ t, p t < c} := by
  let T : ℝ≥0 := ⟨R - L, sub_nonneg.mpr h.le⟩
  have hT : (0 : ℝ) < T := sub_pos.mpr h
  let j : C(Icc (0 : ℝ) (T : ℝ), Icc L R) := ⟨fun t =>
    ⟨L + t.val, by linarith [t.property.1], by have ht : t.val ≤ R - L := t.property.2; linarith⟩,
    by fun_prop⟩
  let k : C(Icc L R, Icc (0 : ℝ) (T : ℝ)) := ⟨fun t =>
    ⟨-L + t.val, by linarith [t.property.1], by change -L + t.val ≤ R - L; linarith [t.property.2]⟩,
    by fun_prop⟩
  have hjk (t : Icc L R) : j (k t) = t := by ext; simp [j, k]
  have hkj (t : Icc (0 : ℝ) (T : ℝ)) : k (j t) = t := by ext; simp [j, k]
  let H : C(Icc (0 : ℝ) (T : ℝ), ℝ) → C(Icc L R, ℝ) := fun p => p.comp k
  have hH : Measurable H := (ContinuousMap.continuous_precomp k).measurable
  let C : Set C(Icc L R, ℝ) := {p | ∃ t, p t < c}
  have hC : MeasurableSet C := by
    apply IsOpen.measurableSet
    simp only [C, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hpreC : H ⁻¹' C = {p | ∃ t, p t < c} := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨k t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨j t, by simpa only [H, ContinuousMap.comp_apply, hkj] using ht⟩
  have htransfer (x y : ℝ) (w : C(Icc L R, ℝ)) :
      (cond (brownianBridgeLaw h x y standardWienerPathLaw : Measure C(Icc L R, ℝ))
        {p | ∀ t, p t < w t}) C =
      (cond (brownianBridgeLaw hT x y standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
        {p | ∀ t, p t < w (j t)}) {p | ∃ t, p t < c} := by
    let E : Set C(Icc L R, ℝ) := {p | ∀ t, p t < w t}
    have hE : MeasurableSet E := (isOpen_strict_ceiling w).measurableSet
    have hpreE : H ⁻¹' E = {p | ∀ t, p t < w (j t)} := by
      ext p
      constructor
      · intro hp t
        have ht := hp (j t)
        simpa only [H, ContinuousMap.comp_apply, hkj] using ht
      · intro hp t
        have ht := hp (k t)
        simpa only [H, ContinuousMap.comp_apply, hjk] using ht
    have hmap : (brownianBridgeLaw hT x y standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map H =
        brownianBridgeLaw h x y standardWienerPathLaw := by
      exact bridge_time_translate h hT (-L) x y (by ring) (by change -L + R = R - L; ring)
    have hc := map_cond_preimage (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) H hH E hE
    rw [hpreE, hmap] at hc
    rw [← hc, Measure.map_apply hH hC, hpreC]
  rw [htransfer a b g, htransfer a' b' g']
  have hjend : j ⟨T, hT.le, le_rfl⟩ = ⟨R, h.le, le_rfl⟩ := by
    apply Subtype.ext
    change L + (R - L) = R
    ring
  apply ceiling_crossing_mono T hT a b a' b' c (g.comp j) (g'.comp j) ha hb
    (fun t => hg (j t))
  · simpa [j] using hga
  · simpa only [ContinuousMap.comp_apply, hjend] using hgb
  · simpa [j] using hg'a
  · simpa only [ContinuousMap.comp_apply, hjend] using hg'b

-- The first comparison in Lemma 5.2: a decreasing crossing event has greater
-- mass when the lower wall is removed and the ceiling is kept fixed.
private theorem crossing_remove_lower_wall {L R : ℝ} (hLR : L < R)
    (a b c : ℝ) (f g : C(Icc L R, ℝ))
    (hpos : 0 < (brownianBridgeLaw hLR a b standardWienerPathLaw :
      Measure C(Icc L R, ℝ)) {p | ∀ t, f t < p t ∧ p t < g t}) :
    (cond (brownianBridgeLaw hLR a b standardWienerPathLaw : Measure C(Icc L R, ℝ))
      {p | ∀ t, f t < p t ∧ p t < g t}) {p | ∃ t, p t < c} ≤
    (cond (brownianBridgeLaw hLR a b standardWienerPathLaw : Measure C(Icc L R, ℝ))
      {p | ∀ t, p t < g t}) {p | ∃ t, p t < c} := by
  let C : Set C(Icc L R, ℝ) := {p | ∃ t, p t < c}
  have hC : MeasurableSet C := by
    apply IsOpen.measurableSet
    simp only [C, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  obtain ⟨Q, hfst, hsnd, hord⟩ := ch_scalar_bridge_remove_lower_wall hLR a b f g hpos
  let ρ : Measure (C(Icc L R, ℝ) × C(Icc L R, ℝ)) := Q
  have hfst' : ρ.map Prod.fst = _ := hfst
  have hsnd' : ρ.map Prod.snd = _ := hsnd
  have hae : ∀ᵐ z ∂ρ, ∀ t, z.1 t ≤ z.2 t := by
    apply (ae_iff_measure_eq order_closed.measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using hord
  change (ProbabilityTheory.cond _ _) C ≤ (ProbabilityTheory.cond _ _) C
  rw [← hsnd', ← hfst', Measure.map_apply measurable_snd hC,
    Measure.map_apply measurable_fst hC]
  apply measure_mono_ae
  filter_upwards [hae] with z hz hzC
  obtain ⟨t, ht⟩ := hzC
  exact ⟨t, (hz t).trans_lt ht⟩

/-- Corwin–Hammond Lemma 5.2: on a good two-wall fiber, remove the lower wall, lower the pins and
ceiling, and apply `ch_constant_ceiling_bridge_minimum_tail`. -/
theorem two_wall_reference_crossing (A x b u a d : ℝ) (hA : 0 < A)
    (hgap : Real.sqrt A ≤ b - x) (hu : 0 < u)
    (f g : C(Icc (-A) A, ℝ)) (ha : -b ≤ a) (hd : -b ≤ d)
    (hg : ∀ t, -x ≤ g t)
    (hpos : let h : -A < A := by linarith
      0 < (brownianBridgeLaw h a d standardWienerPathLaw : Measure C(Icc (-A) A, ℝ))
        {p | ∀ t, f t < p t ∧ p t < g t}) :
    let h : -A < A := by linarith
    (cond (brownianBridgeLaw h a d standardWienerPathLaw : Measure C(Icc (-A) A, ℝ))
      {p | ∀ t, f t < p t ∧ p t < g t}).real {p | ∃ t, p t < -b - u} ≤
        Real.exp 2 * Real.exp (-(u ^ 2) / A) := by
  let h : -A < A := by linarith
  let μ : Measure C(Icc (-A) A, ℝ) := brownianBridgeLaw h a d standardWienerPathLaw
  let ν : Measure C(Icc (-A) A, ℝ) := brownianBridgeLaw h (-b) (-b) standardWienerPathLaw
  let E := {p : C(Icc (-A) A, ℝ) | ∀ t, f t < p t ∧ p t < g t}
  let F := {p : C(Icc (-A) A, ℝ) | ∀ t, p t < g t}
  let G := {p : C(Icc (-A) A, ℝ) | ∀ t, p t < -x}
  let C := {p : C(Icc (-A) A, ℝ) | ∃ t, p t < -b - u}
  have href := ch_constant_ceiling_bridge_minimum_tail A x b u hA hgap hu
  have hgap0 : 0 < b - x := (Real.sqrt_pos.2 hA).trans_le hgap
  -- Positive acceptance yields the strict actual endpoint clearances.
  obtain ⟨p, hp, hpL, hpR⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_mono Measure.restrict_le_self (Provider.brownianBridgeLaw_endpoints_ae
      standardWienerPathLaw standardWienerPathLaw_isBrownian h a d))
  have hga : a < g ⟨-A, le_rfl, h.le⟩ := by
    have hh := (hp ⟨-A, le_rfl, h.le⟩).2
    simpa only [hpL] using hh
  have hgd : d < g ⟨A, h.le, le_rfl⟩ := by
    have hh := (hp ⟨A, h.le, le_rfl⟩).2
    simpa only [hpR] using hh
  -- Lemma 2.6 removes the lower wall while retaining the ceiling and pins.
  have h₁ : (cond μ E) C ≤ (cond μ F) C :=
    crossing_remove_lower_wall h a d (-b-u) f g hpos
  -- Lemma 2.7 lowers the pins under the same ceiling.
  have h₂ : (cond μ F) C ≤ (cond ν F) C :=
    interval_ceiling_crossing_mono h a d (-b) (-b) (-b-u) g g ha hd (fun _ => le_rfl)
      hga hgd (ha.trans_lt hga) (hd.trans_lt hgd)
  -- Lemma 2.6 lowers the ceiling at the reference pins.
  have h₃ : (cond ν F) C ≤ (cond ν G) C :=
    interval_ceiling_crossing_mono h (-b) (-b) (-b) (-b) (-b-u) g
      (ContinuousMap.const _ (-x)) le_rfl le_rfl hg
      (ha.trans_lt hga) (hd.trans_lt hgd) (by simpa using neg_lt_neg hgap0)
      (by simpa using neg_lt_neg hgap0)
  let : IsProbabilityMeasure (cond ν G) := cond_isProbabilityMeasure href.1.ne'
  have hreal : (cond μ E).real C ≤ (cond ν G).real C :=
    ENNReal.toReal_mono (measure_ne_top _ _) (h₁.trans (h₂.trans h₃))
  exact hreal.trans href.2

end PathLaws.DL
