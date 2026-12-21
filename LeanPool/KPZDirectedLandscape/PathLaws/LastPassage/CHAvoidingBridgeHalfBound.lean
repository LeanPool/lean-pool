/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeMonotone
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeMidpointHalfBound

/-! The deterministic bridge-fiber estimate in Corwin–Hammond Lemma 5.1, (26). -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.DL

open BrownianBridgeGibbs

/-- The bridge evaluation at an interior physical time has no atoms, by
`hasGaussianLaw_brownianBridgePath_eval` and its covariance formula. -/
private theorem bridge_eval_atomless (T q x y : ℝ) (hT : 0 < T)
    (hq : 0 < q) (hqT : q < T) :
    NullSingletonClass ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
      (fun w => brownianBridgePath hT x y w ⟨q, ⟨hq.le, hqT.le⟩⟩)) := by
  let u : Set.Icc (0 : ℝ) T := ⟨q, ⟨hq.le, hqT.le⟩⟩
  let W := (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
  let Z := fun w => brownianBridgePath hT x y w u
  have h := hasGaussianLaw_brownianBridgePath_eval hT x y W
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal (fun _ : Fin 1 => u)
  have hg : HasGaussianLaw Z W := h.1.eval 0
  -- The variance is q(T-q)/T and is strictly positive in the interior.
  have hv : Var[Z; W] = q * (T - q) / T := by
    rw [← covariance_self hg.aemeasurable]
    have hc := h.2.2 0 0
    change cov[Z, Z; W] = _ at hc
    rw [hc]
    dsimp [u]
    simp only [sub_zero, min_self]
    field_simp
  change NullSingletonClass (W.map Z)
  rw [hg.map_eq_gaussianReal]
  apply nullSingletonClass_gaussianReal
  rw [hv]
  exact (Real.toNNReal_pos.mpr (div_pos (mul_pos hq (sub_pos.mpr hqT)) hT)).ne'

/-- The avoiding bridge has the half-height bound used immediately before
Corwin–Hammond Lemma 5.1, (26), via
`brownian_avoiding_bridge_ordered_coupling_no_wall_to_wall` and
`brownianBridge_midpoint_height_half`. -/
theorem brownian_avoiding_bridge_half_bound (T q x M X Y : ℝ)
    (hT : 0 < T) (hq : 0 < q) (hqT : q < T) (hhalf : 2 * q ≤ T)
    (hxy : -M ≤ x) (hX : x ≤ X) (hY : -M ≤ Y)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 T))
    (hgX : g 0 < X) (hgY : g T < Y) :
    let u : Set.Icc (0 : ℝ) 1 := ⟨q / T, ⟨div_nonneg hq.le hT.le,
      (div_le_one hT).2 hqT.le⟩⟩
    let B := {Z : Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i v, bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ)) v < Z i v) ∧ ∀ v, StrictMono (fun i => Z i v)}
    (1 / 2 : ℝ≥0∞) ≤
      (ProbabilityTheory.cond (Measure.pi fun _ : Fin 1 =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X, Y))) B)
        {Z | (x - M) / 2 < Z 0 u} := by
  classical
  intro u B
  let v : Set.Icc (0 : ℝ) T := ⟨q, ⟨hq.le, hqT.le⟩⟩
  let a : ℝ := (x - M) / 2
  let μ := (brownianBridgeLaw hT x (-M) standardWienerPathLaw :
    Measure C(Set.Icc (0 : ℝ) T, ℝ))
  -- Remove the midpoint atom from the free bridge estimate.
  have hatom : μ {p | p v = a} = 0 := by
    change (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
      (brownianBridgePath hT x (-M)) {p | p v = a} = 0
    have hs : MeasurableSet ({p : C(Set.Icc (0 : ℝ) T, ℝ) | p v = a}) := by
      simpa only [Set.preimage, Set.mem_singleton_iff] using
        (measurableSet_singleton a).preimage (ContinuousMap.measurable_eval v)
    rw [Measure.map_apply (measurable_brownianBridgePath hT x (-M)) hs]
    have hn := bridge_eval_atomless T q x (-M) hT hq hqT
    have hm : Measurable (fun w => brownianBridgePath hT x (-M) w v) :=
      (ContinuousMap.measurable_eval v).comp (measurable_brownianBridgePath hT x (-M))
    have hz := @measure_singleton _ _ _ hn a
    rw [Measure.map_apply hm (measurableSet_singleton a)] at hz
    exact hz
  have hfree : (1 / 2 : ℝ≥0∞) ≤ μ {p | a < p v} := by
    have hh := brownianBridge_midpoint_height_half hT hxy v (by dsimp [v]; linarith)
    have heq : {p : C(Set.Icc (0 : ℝ) T, ℝ) | a ≤ p v} =
        {p | a < p v} ∪ {p | p v = a} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor <;> intro h
      · rcases lt_or_eq_of_le h with h | h
        · exact Or.inl h
        · exact Or.inr h.symm
      · rcases h with h | h
        · exact h.le
        · exact h.ge
    change (1 / 2 : ℝ≥0∞) ≤ μ {p | a ≤ p v} at hh
    rw [heq] at hh
    have hb := measure_union_le (μ := μ) {p | a < p v} {p | p v = a}
    rw [hatom, add_zero] at hb
    exact hh.trans hb
  -- For one row the order-only event is the whole product space.
  have hmono (f : Fin 1 → ℝ) : StrictMono f := by
    intro i j hij
    exact False.elim (by have := i.isLt; have := j.isLt; omega)
  obtain ⟨Q, hfirst, hsecond, horder⟩ :=
    brownian_avoiding_bridge_ordered_coupling_no_wall_to_wall T hT 0 g hg
      (fun _ => x) (fun _ => -M) (fun _ => X) (fun _ => Y)
      (hmono _) (hmono _) (hmono _) (hmono _)
      (fun _ => hgX) (fun _ => hgY) (fun _ => hX) (fun _ => hY)
  have hE : {Z : Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => Z i u)} = Set.univ := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun _ => hmono _
  rw [hE, ProbabilityTheory.cond_univ] at hfirst
  -- Project the free product law to its only row, retaining physical time.
  let K := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x, -M))
  have hproj : Measure.map (fun Z : Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ) => Z 0)
      (Measure.pi fun _ : Fin 1 => K) = K :=
    (measurePreserving_eval (fun _ : Fin 1 => K) 0).map_eq
  have huv : bridgeUnitTime hT u = v := by
    apply Subtype.ext
    dsimp [bridgeUnitTime, u, v]
    field_simp
    ring
  have hunit : (1 / 2 : ℝ≥0∞) ≤ K {p | a < p u} := by
    have hk : μ.map (bridgeTimeChange hT) = K := by
      simpa only [sub_zero] using map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT x
        (-M)
    rw [← hk]
    rw [Measure.map_apply (continuous_bridgeTimeChange hT).measurable
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval u))]
    convert hfree using 1
    congr 1
    ext p
    change (a < p (bridgeUnitTime hT u)) ↔ (a < p v)
    rw [huv]
  -- The ordered coupling transfers the strict event to the avoiding marginal.
  have hm : MeasurableSet {Z : Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ) | a < Z 0 u} :=
    measurableSet_lt measurable_const ((ContinuousMap.measurable_eval u).comp (measurable_pi_apply
      0))
  have hrow : (1 / 2 : ℝ≥0∞) ≤
      (Measure.pi fun _ : Fin 1 => K) {Z | a < Z 0 u} := by
    rw [← hproj, Measure.map_apply (measurable_pi_apply (0 : Fin 1))
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval u))] at hunit
    exact hunit
  have hae : ∀ᵐ z ∂(Q : Measure ((Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin 1 → C(Set.Icc (0 : ℝ) 1,
    ℝ)))), ∀ i t, z.1 i t ≤ z.2 i t := by
    apply (ae_iff_measure_eq (PathLaws.AvoidingWalk.isClosed_interpolated_order 1
      1).measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using horder
  calc
    (1 / 2 : ℝ≥0∞) ≤ (Measure.pi fun _ : Fin 1 => K) {Z | a < Z 0 u} := hrow
    _ = (Q : Measure ((Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ)))) {z | a
      < z.1 0 u} := by
      rw [← hfirst]
      change (Measure.map Prod.fst (Q : Measure ((Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin 1
        → C(Set.Icc (0 : ℝ) 1, ℝ))))) _ = _
      rw [Measure.map_apply measurable_fst hm]
      rfl
    _ ≤ (Q : Measure ((Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ)))) {z | a
      < z.2 0 u} := by
      apply measure_mono_ae
      filter_upwards [hae] with z hz hz'
      exact hz'.trans_le (hz 0 u)
    _ = (cond (Measure.pi fun _ : Fin 1 =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X, Y))) B)
        {Z | a < Z 0 u} := by
      rw [← hsecond]
      change _ = (Measure.map Prod.snd (Q : Measure ((Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin 1
        → C(Set.Icc (0 : ℝ) 1, ℝ))))) _
      rw [Measure.map_apply measurable_snd hm]
      rfl

end PathLaws.DL
