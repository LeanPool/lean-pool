/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonBridgeAcceptance
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.UpdateAux
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Measurable families of unit-window bridge laws. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PathLaws.DL

/-- Normalize the measure of each measurable section of the joint event. A
zero acceptance mass gives the zero measure by the literal inverse convention;
the bound below reuses the conditional-probability mass bound. -/
noncomputable def normalizedSectionKernel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (K : Kernel α β) [IsSFiniteKernel K]
    (E : Set (α × β)) (hE : MeasurableSet E) : Kernel α β where
  toFun x := (K x (Prod.mk x ⁻¹' E))⁻¹ • (K x).restrict (Prod.mk x ⁻¹' E)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    -- The denominator is the measurable acceptance mass of the section.
    have acceptance : Measurable fun x => K x (Prod.mk x ⁻¹' E) :=
      Kernel.measurable_kernel_prodMk_left (κ := K) hE
    -- The numerator is the acceptance mass intersected with the test set.
    have acceptedTest := Kernel.measurable_kernel_prodMk_left (κ := K)
      ((measurable_snd hS).inter hE)
    simp only [smul_apply, Measure.restrict_apply hS, smul_eq_mul]
    convert acceptance.inv.mul acceptedTest using 1
    rfl

private theorem normalizedSectionKernel_univ {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (K : Kernel α β) [IsFiniteKernel K]
    (E : Set (α × β)) (hE : MeasurableSet E) (x : α) :
    normalizedSectionKernel K E hE x univ ≤ 1 := by
  -- The normalized section is the conditional measure on the acceptance event.
  change ProbabilityTheory.cond (K x) (Prod.mk x ⁻¹' E) univ ≤ 1
  exact MeasureTheory.prob_le_one

open BrownianBridgeGibbs

local notation "𝓦" => C(ℝ≥0, ℝ)
local notation "𝓤" => C(Icc (0 : ℝ) 1, ℝ)

/-- Independent unit-window bridges with common duration and varying endpoints.
Source: `unitBridgeKernel` and Corwin–Hammond, Definition 2.3. -/
noncomputable def rescaledMelonFreeBridgeKernel (k : ℕ) :
    Kernel ({l : ℝ // 0 < l} × ((Fin k → ℝ) × (Fin k → ℝ))) (Fin k → 𝓤) :=
  sampleKernel ⟨Measure.pi (fun _ : Fin k => (standardWienerPathLaw : Measure 𝓦)),
    inferInstance⟩
    (fun p w i => unitBridgeSample p.1 (p.2.1 i) (p.2.2 i) (w i)) (by
      apply Measurable.of_eval
      intro i
      change Measurable (fun c : ({l : ℝ // 0 < l} × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin k → 𝓦)
        => unitBridgeSample c.1.1 (c.1.2.1 i) (c.1.2.2 i) (c.2 i))
      exact continuous_unitBridgeSample.measurable.comp (show Measurable (fun c : ({l : ℝ // 0 < l}
        × ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin k → 𝓦) => ( (c.1.1, (c.1.2.1 i, c.1.2.2 i)),
        c.2 i)) from by fun_prop))

/-- The free family is the product of the actual unit-bridge laws.
Source: `Measure.pi_map_pi` and `unitBridgeKernel`. -/
theorem rescaledMelonFreeBridgeKernel_apply (k : ℕ)
    (p : {l : ℝ // 0 < l} × ((Fin k → ℝ) × (Fin k → ℝ))) :
    rescaledMelonFreeBridgeKernel k p =
      Measure.pi (fun i => unitBridgeKernel standardWienerPathLaw (p.1, (p.2.1 i, p.2.2 i))) := by
  -- The coordinatewise sampling map sends the product Wiener law to the product bridge law.
  change (Measure.pi (fun _ : Fin k => (standardWienerPathLaw : Measure 𝓦))).map
    (fun w i => unitBridgeSample p.1 (p.2.1 i) (p.2.2 i) (w i)) = _
  let (i : Fin k) : SigmaFinite ((standardWienerPathLaw : Measure 𝓦).map
      (unitBridgeSample p.1 (p.2.1 i) (p.2.2 i))) := by
    change SigmaFinite (unitBridgeKernel standardWienerPathLaw (p.1, (p.2.1 i, p.2.2 i)))
    infer_instance
  convert (Measure.pi_map_pi (μ := fun _ : Fin k => (standardWienerPathLaw : Measure 𝓦)) (fun i
    => (continuous_unitBridgeSample.comp (show Continuous (fun w : 𝓦 => ((p.1, (p.2.1 i, p.2.2 i)),
    w)) from by fun_prop)).measurable.aemeasurable)) using 1
  · rfl
  · apply congrArg Measure.pi
    funext i
    rfl

/-- Joint measurability of the varying lower-wall and strict-order event. The
fixed-wall compact-projection idea comes from `measurableSet_normalizedBridge_avoiding`;
the varying-wall projection here is a Lean derivation of the measurability
assertion used before Corwin–Hammond (57). -/
theorem measurableSet_joint_normalizedBridge_avoiding (k : ℕ) :
    MeasurableSet {p : 𝓤 × (Fin k → 𝓤) |
      (∀ i u, p.1 u < p.2 i u) ∧ ∀ u, StrictMono (fun i => p.2 i u)} := by
  -- Failed wall inequalities are closed; project their compact time coordinate,
  -- extending the fixed-wall projection idea to a varying wall.
  have hc : IsClosed {q : (𝓤 × (Fin k → 𝓤)) × Icc (0 : ℝ) 1 |
      ∃ i, q.1.2 i q.2 ≤ q.1.1 q.2} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le (by fun_prop) (by fun_prop)
  have hp := isClosedMap_fst_of_compactSpace _ hc
  have he : {p : 𝓤 × (Fin k → 𝓤) | ∀ i u, p.1 u < p.2 i u} =
      (Prod.fst  '' {q : (𝓤 × (Fin k → 𝓤)) × Icc (0 : ℝ) 1 |
        ∃ i, q.1.2 i q.2 ≤ q.1.1 q.2})ᶜ := by
    ext p
    constructor
    · intro h ⟨⟨z, u⟩, ⟨i, hi⟩, heq⟩
      change z = p at heq
      subst z
      exact (h i u).not_ge hi
    · intro h i u
      by_contra hn
      exact h ⟨(p, u), ⟨i, le_of_not_gt hn⟩, rfl⟩
  -- Intersect with the existing strict row-order event.
  exact (he ▸ hp.measurableSet.compl).inter
    (measurableSet_ordered_paths.preimage measurable_snd)


/-- The probability kernel of independent bridges. Source: `isMarkovKernel_sampleKernel`. -/
instance rescaledMelonFreeBridgeKernel_markov (k : ℕ) :
    IsMarkovKernel (rescaledMelonFreeBridgeKernel k) := by
  unfold rescaledMelonFreeBridgeKernel
  exact isMarkovKernel_sampleKernel _ _ _

/-- The joint proper-block acceptance event, with the lower wall included in
its parameters. Source: Corwin–Hammond Definition 2.3. -/
def rescaledMelonProperBridgeEvent (k : ℕ) :
    Set ((({l : ℝ // 0 < l} × ((Fin k → ℝ) × (Fin k → ℝ))) × 𝓤) ×
      (Fin k → 𝓤)) :=
  {p | (∀ i u, p.1.2 u < p.2 i u) ∧ ∀ u, StrictMono (fun i => p.2 i u)}

/-- Proper-block acceptance is jointly Borel. Source:
`measurableSet_joint_normalizedBridge_avoiding`. -/
theorem measurableSet_rescaledMelonProperBridgeEvent (k : ℕ) :
    MeasurableSet (rescaledMelonProperBridgeEvent k) := by
  -- Forget the endpoints and duration, retaining the wall and sampled rows.
  exact (measurableSet_joint_normalizedBridge_avoiding k).preimage
    (measurable_fst.snd.prodMk measurable_snd)

local notation "BridgeParams(" k ")" => ({l : ℝ // 0 < l} × ((Fin k → ℝ) × (Fin k → ℝ)))

/-- The bridge law of Corwin–Hammond Definition 2.3 with the sampled rows
conditioned on order and avoidance of the given lower wall. -/
noncomputable def rescaledMelonProperBridgeKernel (k : ℕ) :
    Kernel (BridgeParams(k) × 𝓤) (Fin k → 𝓤) :=
  normalizedSectionKernel ((rescaledMelonFreeBridgeKernel k).comap Prod.fst measurable_fst)
    (rescaledMelonProperBridgeEvent k) (measurableSet_rescaledMelonProperBridgeEvent k)

instance rescaledMelonProperBridgeKernel_finite (k : ℕ) :
    IsFiniteKernel (rescaledMelonProperBridgeKernel k) :=
  ⟨⟨1, ENNReal.one_lt_top, fun p => normalizedSectionKernel_univ _ _ _ p⟩⟩

/-- The full-block bridge law conditions on order throughout the unit window.
The absent lower wall is the full-block convention of Corwin–Hammond Lemma 2.5;
the conditional bridge normalization itself is Definition 2.3. -/
noncomputable def rescaledMelonFullBridgeKernel (k : ℕ) :
    Kernel (BridgeParams(k)) (Fin k → 𝓤) :=
  normalizedSectionKernel (rescaledMelonFreeBridgeKernel k)
    {p | ∀ u, StrictMono (fun i => p.2 i u)}
    (measurableSet_ordered_paths.preimage measurable_snd)

instance rescaledMelonFullBridgeKernel_finite (k : ℕ) :
    IsFiniteKernel (rescaledMelonFullBridgeKernel k) :=
  ⟨⟨1, ENNReal.one_lt_top, fun p => normalizedSectionKernel_univ _ _ _ p⟩⟩

/-- The proper boundary kernel gives the literal proper-block bridge
restriction at the stopping window, as used in Corwin–Hammond equation (57). -/
theorem rescaledMelonProperBridgeKernel_eq_windowLaw {N k : ℕ} (hk : k ≤ N + 1)
    {A B : ℝ} (X : Fin (N + 1) → C(Icc A B, ℝ))
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B}) (hb : k < N + 1) :
    let q := ⟨p.val, p.property.1, p.property.2.1.le, p.property.2.2⟩
    let rows := fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) q
    let x := fun i => rows i ⟨0, by norm_num⟩
    let y := fun i => rows i ⟨1, by norm_num⟩
    let wall := rescaledMelonAffineReadout (X (rescaledMelonLowerRow hb).val) q
    rescaledMelonProperBridgeKernel k ((⟨p.val.2 - p.val.1, sub_pos.mpr p.property.2.1⟩,
      (x, y)), wall) = rescaledMelonTopBlockBridgeLaw hk X p := by
  -- Evaluate the free product at the endpoints and substitute the proper event.
  simp only [rescaledMelonProperBridgeKernel, normalizedSectionKernel, Kernel.coe_mk,
    Kernel.comap_apply, rescaledMelonFreeBridgeKernel_apply, rescaledMelonTopBlockBridgeLaw,
    rescaledMelonProperBridgeEvent, dite_eq_left hb]
  rfl

/-- The full boundary kernel gives the literal wall-free bridge restriction
at the stopping window, as used in Corwin–Hammond equation (57). -/
theorem rescaledMelonFullBridgeKernel_eq_windowLaw {N k : ℕ} (hk : k ≤ N + 1)
    {A B : ℝ} (X : Fin (N + 1) → C(Icc A B, ℝ))
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B}) (hb : ¬ k < N + 1) :
    let q := ⟨p.val, p.property.1, p.property.2.1.le, p.property.2.2⟩
    let rows := fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) q
    let x := fun i => rows i ⟨0, by norm_num⟩
    let y := fun i => rows i ⟨1, by norm_num⟩
    rescaledMelonFullBridgeKernel k (⟨p.val.2 - p.val.1, sub_pos.mpr p.property.2.1⟩,
      (x, y)) = rescaledMelonTopBlockBridgeLaw hk X p := by
  -- The normalized restriction uses only the order event on the full block.
  simp only [rescaledMelonFullBridgeKernel, normalizedSectionKernel, Kernel.coe_mk,
    rescaledMelonFreeBridgeKernel_apply, rescaledMelonTopBlockBridgeLaw, dite_eq_right hb]
  rfl

/-- On an ordered outer window the acceptance mass is positive, so the
literal normalized bridge restriction in Corwin–Hammond (57) has mass one. -/
theorem rescaledMelonTopBlockBridgeLaw_isProbability_of_ordered {N k : ℕ}
    (hk : k ≤ N + 1) (hkpos : 0 < k) {A B : ℝ}
    (X : Fin (N + 1) → C(Icc A B, ℝ))
    (hX : ∀ y, StrictMono fun i : Fin (N + 1) => X i.rev y)
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B}) :
    IsProbabilityMeasure (rescaledMelonTopBlockBridgeLaw hk X p) := by
  let q : {r : ℝ × ℝ // A ≤ r.1 ∧ r.1 ≤ r.2 ∧ r.2 ≤ B} :=
    ⟨p.val, p.property.1, p.property.2.1.le, p.property.2.2⟩
  let T : ℝ≥0 := ⟨p.val.2 - p.val.1, sub_nonneg.mpr p.property.2.1.le⟩
  have hT : (0 : ℝ) < T := sub_pos.mpr p.property.2.1
  -- Positive acceptance identifies each literal restriction with ProbabilityTheory.cond.
  unfold rescaledMelonTopBlockBridgeLaw
  dsimp only
  by_cases hb : k < N + 1
  · simp only [dite_eq_left hb]
    apply ProbabilityTheory.cond_isProbabilityMeasure
    exact ne_of_gt (rescaledMelonTopBlock_proper_normalized_acceptance_pos
      hk hkpos hb X hX q T hT)
  · simp only [dite_eq_right hb]
    apply ProbabilityTheory.cond_isProbabilityMeasure
    exact ne_of_gt (rescaledMelonTopBlock_full_normalized_acceptance_pos
      hk X hX q T hT)

end PathLaws.DL
