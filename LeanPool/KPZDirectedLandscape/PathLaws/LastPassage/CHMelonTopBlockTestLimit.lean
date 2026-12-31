/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonBridgeAcceptance
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodFullRepresentation
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeSpatialScale
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit

/-! Weak convergence of finite exterior and interior tests. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal

namespace PathLaws.DL

open BrownianBridgeGibbs

/-- The literal interior test weighted by finitely many exterior evaluations
converges under weak convergence of the full path laws. This is the left-hand
side of the bounded-test transfer in Corwin–Hammond, Proposition 3.7. -/
theorem tendsto_topBlock_exterior_interior_test
    (Q : ℕ → ProbabilityMeasure LineEnsemble) (P : ProbabilityMeasure LineEnsemble)
    (hQ : Tendsto Q atTop (𝓝 P)) (m : ℕ) (a b : ℝ)
    (F : Finset (ExteriorIndex 0 m a b))
    (φ : (F → ℝ) →ᵇ ℝ) (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    (∀ n, Integrable (fun L => φ (fun p => L p.val.val.1 p.val.val.2) *
      f (interiorRestriction 0 m a b L)) (Q n : Measure LineEnsemble)) ∧
    Integrable (fun L => φ (fun p => L p.val.val.1 p.val.val.2) *
      f (interiorRestriction 0 m a b L)) (P : Measure LineEnsemble) ∧
    Tendsto (fun n => ∫ L, φ (fun p => L p.val.val.1 p.val.val.2) *
      f (interiorRestriction 0 m a b L) ∂(Q n : Measure LineEnsemble)) atTop
      (𝓝 (∫ L, φ (fun p => L p.val.val.1 p.val.val.2) *
        f (interiorRestriction 0 m a b L) ∂(P : Measure LineEnsemble))) := by
  -- Each observed coordinate and each compact restriction varies continuously.
  let O : LineEnsemble → (F → ℝ) := fun L p => L p.val.val.1 p.val.val.2
  have hO : Continuous O := by
    apply continuous_pi
    intro p
    exact (continuous_eval_const _).comp (continuous_apply _)
  let Y : LineEnsemble → (Fin (m + 1) → C(Set.Icc a b, ℝ)) :=
    interiorRestriction 0 m a b
  have hY : Continuous Y := by
    apply continuous_pi
    intro i
    have hc := (ContinuousMap.continuous_precomp (⟨Subtype.val, continuous_subtypeVal⟩ : C(Set.Icc
      a b, ℝ))).comp (continuous_apply i.val : Continuous (fun L : LineEnsemble => L i.val))
    convert hc using 1
    funext L
    ext t
    simp [Y, interiorRestriction]
  let G := φ.compContinuous ⟨O, hO⟩ * f.compContinuous ⟨Y, hY⟩
  -- Apply the bounded-continuous characterization of weak convergence.
  refine ⟨fun n => ?_, ?_, ?_⟩
  · exact G.integrable (μ := (Q n : Measure LineEnsemble))
  · exact G.integrable (μ := (P : Measure LineEnsemble))
  · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ G


/-- The finite weighted-test continuity input for the top-block argument.
Corwin–Hammond Corollary 2.10 gives positive acceptance at the strictly
ordered limiting pins above the wall. Corollary 2.9 gives eventual stability
of acceptance on the shared bridge-noise sample: accepted paths have a
positive compact gap, while rejected paths have a strict violation somewhere.
The accepted test and the constant-one test therefore converge before their
ratio is taken, yielding the normalized accepted expectation without tracking
the first accepted index. This is the bridge-expectation continuity step of
Corwin–Hammond (58), here applied through the accepted positivity and shared-
noise stability inputs. The clock, height, row and event transports below are
Lean derivations of the corresponding representations. -/
theorem tendsto_topBlock_scaled_unit_test {m : ℕ}
    (d : {l : ℝ≥0 // 0 < l})
    (x y : Fin (m + 1) → ℝ) (xs ys : ℕ → Fin (m + 1) → ℝ)
    (wall : C(Set.Icc (0 : ℝ) 1, ℝ))
    (walls : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y))
    (hw : Tendsto walls atTop (𝓝 wall))
    (hxo : StrictAnti x) (hyo : StrictAnti y)
    (hxw : ∀ i, wall ⟨0, by norm_num⟩ < x i)
    (hyw : ∀ i, wall ⟨1, by norm_num⟩ < y i)
    (f : (Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) →ᵇ ℝ) :
    let r := Real.sqrt 2
    let X := fun v : Fin (m + 1) → ℝ => fun i => v i.rev / r
    let W := fun w : C(Set.Icc (0 : ℝ) 1, ℝ) => r⁻¹ • w
    let Q := fun (u v : Fin (m + 1) → ℝ) =>
      Measure.pi fun i => BrownianBridgeGibbs.unitBridgeKernel
        standardWienerPathLaw (⟨(d.val : ℝ), by exact_mod_cast d.property⟩, (u i, v i))
    let E := fun w : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      {z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
        (∀ i u, w u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}
    let K := fun u v w => ((Q u v) (E w))⁻¹ • (Q u v).restrict (E w)
    Tendsto (fun n => ∫ z, f (fun i => r • z i.rev) ∂K (X (xs n)) (X (ys n)) (W (walls n))) atTop
      (𝓝 (∫ z, f (fun i => r • z i.rev) ∂K (X x) (X y) (W wall))) := by
  intro r X W Q E K
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hX : Continuous X := by
    apply continuous_pi
    intro i
    exact (continuous_apply i.rev : Continuous (fun v : Fin (m + 1) → ℝ => v i.rev)).div_const r
  have hW : Continuous W := by
    dsimp [W]
    fun_prop
  have hxo' : StrictMono (X x) := by
    intro i j hij
    exact div_lt_div_of_pos_right (hxo (Fin.rev_lt_rev.mpr hij)) hr
  have hyo' : StrictMono (X y) := by
    intro i j hij
    exact div_lt_div_of_pos_right (hyo (Fin.rev_lt_rev.mpr hij)) hr
  have hwallx (i : Fin (m + 1)) : W wall ⟨0, by norm_num⟩ < X x i := by
    simpa [W, X, div_eq_mul_inv, mul_comm] using div_lt_div_of_pos_right (hxw i.rev) hr
  have hwally (i : Fin (m + 1)) : W wall ⟨1, by norm_num⟩ < X y i := by
    simpa [W, X, div_eq_mul_inv, mul_comm] using div_lt_div_of_pos_right (hyw i.rev) hr
  -- Corollary 2.10 is supplied by the accepted positive-mass bridge input.
  have hp : 0 < Q (X x) (X y) (E (W wall)) := by
    exact normalized_ordered_bridge_above_wall_pos (Nat.succ_pos m) d.val
      (by exact_mod_cast d.property) (X x) (X y) hxo' hyo' (W wall)
      (hwallx ⟨0, Nat.succ_pos m⟩) (hwally ⟨0, Nat.succ_pos m⟩)
  -- Reverse rows and restore physical heights to express the requested test.
  let S : (Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) →
      (Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) := fun z i => r • z i.rev
  have hS : Continuous S := by
    apply continuous_pi
    intro i
    exact (continuous_apply i.rev : Continuous (fun z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1,
      ℝ) => z i.rev)).const_smul r
  have h := tendsto_rescaledMelon_proper_unit_expectation d (fun _ => d)
    (X x) (X y) (fun n => X (xs n)) (fun n => X (ys n)) (W wall) (fun n => W (walls n))
    tendsto_const_nhds (hX.continuousAt.tendsto.comp hx) (hX.continuousAt.tendsto.comp hy)
    (hW.continuousAt.tendsto.comp hw) hxo' hyo' hwallx hwally
    (fun z => f (S z)) (f.continuous.comp hS) ‖f‖ (fun z => f.norm_coe_le_norm (S z)) hp
  exact h.2.2


/-- The common trajectory law for Corwin–Hammond Proposition 3.7 carries the
same full sequence of path laws and a simultaneously ordered limiting sample.
Source: `exists_full_almostSure_representation`. -/
theorem exists_topBlock_ordered_representation
    (Q : ℕ → ProbabilityMeasure LineEnsemble) (P : ProbabilityMeasure LineEnsemble)
    (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble),
      ∀ t : ℝ, StrictAnti (fun i : ℕ => L i t)) :
    ∃ μ : Measure (ℕ → LineEnsemble), IsProbabilityMeasure μ ∧
      μ.map (fun x => x 0) = (P : Measure LineEnsemble) ∧
      (∀ n, μ.map (fun x => x (n + 1)) = (Q n : Measure LineEnsemble)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => x (n + 1)) atTop (𝓝 (x 0)) ∧
        ∀ t : ℝ, StrictAnti (fun i : ℕ => x 0 i t) := by
  let : TopologicalSpace.SeparableSpace LineEnsemble := inferInstance
  let : TopologicalSpace.IsCompletelyMetrizableSpace LineEnsemble := inferInstance
  let : PolishSpace LineEnsemble := inferInstance
  -- Represent all laws on a single probability space with almost-sure convergence.
  obtain ⟨μ, hμ, hP, hQ', hconv⟩ := PathLaws.exists_full_almostSure_representation hQ
  refine ⟨μ, hμ, hP, hQ', ?_⟩
  -- The limit marginal transfers simultaneous strict order to that space.
  have horder : ∀ᵐ x ∂μ, ∀ t : ℝ, StrictAnti (fun i : ℕ => x 0 i t) := by
    apply ae_of_ae_map (p := fun L : LineEnsemble => ∀ t : ℝ, StrictAnti (fun i : ℕ => L i t)) (show
      Measurable (fun x : ℕ → LineEnsemble => x 0) from measurable_pi_apply 0).aemeasurable
    rw [hP]
    exact hstrict
  filter_upwards [hconv, horder] with x hx hs
  exact ⟨hx, hs⟩


/-- Derive the physical bridge height-scaling identity from the path formula
and pushforward composition. This is the arbitrary-interval Lean derivation
of the variance-two representation used in DOV Definition D:bridge-rep. -/
theorem map_physical_bridge_variance_two {a b : ℝ} (hab : a < b) (x y : ℝ) :
    (brownianBridgeLaw hab (x / Real.sqrt 2) (y / Real.sqrt 2)
      standardWienerPathLaw : Measure C(Set.Icc a b, ℝ)).map
        (fun p => Real.sqrt 2 • p) =
    (brownianBridgeLaw hab x y (scaledPathLaw 2 standardWienerPathLaw) :
      Measure C(Set.Icc a b, ℝ)) := by
  let r := Real.sqrt 2
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt (2 : ℝ) = r := rfl
  -- The bridge path formula is affine in the Brownian noise and both pins.
  have hp (w : C(ℝ≥0, ℝ)) :
      r • brownianBridgePath hab (x / r) (y / r) w =
        brownianBridgePath hab x y (r • w) := by
    ext u
    change r * (w ⟨u.val - a, sub_nonneg.mpr u.property.1⟩ -
      (u.val - a) / (b - a) * w ⟨b - a, sub_nonneg.mpr hab.le⟩ +
      x / r + (u.val - a) / (b - a) * (y / r - x / r)) =
      r * w ⟨u.val - a, sub_nonneg.mpr u.property.1⟩ -
      (u.val - a) / (b - a) * (r * w ⟨b - a, sub_nonneg.mpr hab.le⟩) +
      x + (u.val - a) / (b - a) * (y - x)
    field_simp [hr.ne']
  -- Push forward the Wiener law through these two equal path constructions.
  change ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
    (brownianBridgePath hab (x / r) (y / r))).map (fun p => r • p) =
    ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
      (fun w => Real.sqrt (2 : ℝ) • w)).map (brownianBridgePath hab x y)
  rw [Measure.map_map (by fun_prop) (measurable_brownianBridgePath hab _ _),
    Measure.map_map (measurable_brownianBridgePath hab x y) (by fun_prop)]
  congr 1
  funext w
  simpa only [Function.comp_apply, hs] using hp w


/-- The inverse affine clock, represented by Mathlib's interval homeomorphism.
It is used for event transport and restoration of physical test paths. -/
noncomputable def topBlockInverseClock {a b : ℝ} (hab : a < b) :
    C(Set.Icc a b, Set.Icc (0 : ℝ) 1) :=
  ⟨fun t => (iccHomeoI a b hab) t, (iccHomeoI a b hab).continuous⟩

/-- Derive the inverse-clock identity from Mathlib's affine interval
homeomorphism coordinate formula. -/
theorem bridgeUnitTime_topBlockInverseClock {a b : ℝ} (hab : a < b)
    (t : Set.Icc a b) : bridgeUnitTime hab (topBlockInverseClock hab t) = t := by
  apply Subtype.ext
  change a + (b - a) * ((iccHomeoI a b hab) t).val = t.val
  rw [iccHomeoI_apply_coe]
  field_simp [(sub_pos.mpr hab).ne']
  ring


/-- Derive the equivalence between the physical descending lower-wall event
and its increasing unit-clock representation by the affine clock, positive
height factor and row reversal. The event is the one in Corwin–Hammond
Definition 2.3. -/
theorem topBlock_physical_event_iff_unit {m : ℕ} {a b : ℝ} (hab : a < b)
    (wall : C(Set.Icc a b, ℝ)) (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) :
    ((∀ i t, wall t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ↔
      ((∀ (i : Fin (m + 1)) u, (Real.sqrt 2)⁻¹ * bridgeTimeChange hab wall u <
          (Real.sqrt 2)⁻¹ * bridgeTimeChange hab (z i.rev) u) ∧
        ∀ u, StrictMono (fun i : Fin (m + 1) => (Real.sqrt 2)⁻¹ * bridgeTimeChange hab (z i.rev) u))
          := by
  have hr : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  -- The shared inverse affine clock proves the unit clock is onto.
  have honto : Function.Surjective (bridgeUnitTime hab) := by
    intro t
    exact ⟨topBlockInverseClock hab t, bridgeUnitTime_topBlockInverseClock hab t⟩
  constructor
  · rintro ⟨hwall, hord⟩
    constructor
    · intro i u
      exact mul_lt_mul_of_pos_left (hwall i.rev (bridgeUnitTime hab u)) hr
    · intro u i j hij
      exact mul_lt_mul_of_pos_left (hord (bridgeUnitTime hab u)
        (Fin.rev_lt_rev.mpr hij)) hr
  · rintro ⟨hwall, hord⟩
    constructor
    · intro i t
      obtain ⟨u, rfl⟩ := honto t
      have h := hwall i.rev u
      simpa only [Fin.rev_rev, bridgeTimeChange, ContinuousMap.comp_apply] using
        (mul_lt_mul_iff_right₀ hr).mp h
    · intro t i j hij
      obtain ⟨u, rfl⟩ := honto t
      have h := hord u (Fin.rev_lt_rev.mpr hij)
      simpa only [Fin.rev_rev, bridgeTimeChange, ContinuousMap.comp_apply] using
        (mul_lt_mul_iff_right₀ hr).mp h


/-- Derive the physical-to-unit bridge law transport by composing the physical
height normalization with the affine-clock bridge identity. The unit law keeps
the physical duration `b - a`. -/
theorem map_physical_variance_two_bridge_to_unit {a b : ℝ} (hab : a < b) (x y : ℝ) :
    (brownianBridgeLaw hab x y (scaledPathLaw 2 standardWienerPathLaw) :
      Measure C(Set.Icc a b, ℝ)).map
        (fun p => (Real.sqrt 2)⁻¹ • bridgeTimeChange hab p) =
      unitBridgeKernel standardWienerPathLaw
        (⟨b - a, sub_pos.mpr hab⟩, (x / Real.sqrt 2, y / Real.sqrt 2)) := by
  let r := Real.sqrt 2
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  let S : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) := fun p => r • p
  let T : C(Set.Icc a b, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun p => r⁻¹ • bridgeTimeChange hab p
  have hS : Measurable S := (continuous_id.const_smul r).measurable
  have hT : Measurable T := ((continuous_bridgeTimeChange hab).const_smul r⁻¹).measurable
  have hcomp : T ∘ S = bridgeTimeChange hab := by
    funext p
    ext u
    simp only [Function.comp_apply, T, S, bridgeTimeChange, smul_apply,
      ContinuousMap.comp_apply, smul_eq_mul]
    simp [hr]
  -- Undo the height scaling before applying the affine clock to each path.
  rw [← map_physical_bridge_variance_two hab x y,
    Measure.map_map hT hS, hcomp]
  exact map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hab _ _


/-- Derive the free product transport coordinatewise from the one-bridge law,
the finite product map and reversal of row labels. -/
theorem map_physical_topBlock_free_to_unit {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))).map
      (fun z (i : Fin (m + 1)) => (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)) =
    Measure.pi (fun (i : Fin (m + 1)) => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))) := by
  let μ : Fin (m + 1) → Measure C(Set.Icc a b, ℝ) := fun i =>
    brownianBridgeLaw hab (x i) (y i) (scaledPathLaw 2 standardWienerPathLaw)
  let T : C(Set.Icc a b, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun p => (Real.sqrt 2)⁻¹ • bridgeTimeChange hab p
  have hT : Measurable T := ((continuous_bridgeTimeChange hab).const_smul (Real.sqrt
    2)⁻¹).measurable
  have hrev : (Measure.pi μ).map (fun z (i : Fin (m + 1)) => z i.rev) =
      Measure.pi (fun (i : Fin (m + 1)) => μ i.rev) := by
    have h := Measure.pi_map_piCongrLeft (Fin.revPerm : Fin (m + 1) ≃ Fin (m + 1))
      (fun i => μ i.rev)
    have heq : (fun i => μ ((Fin.revPerm : Fin (m + 1) ≃ Fin (m + 1)) i).rev) = μ := by
      funext i
      simp [Fin.revPerm]
    rw [heq] at h
    convert h using 1
    congr 1
    funext z i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin (m + 1) => C(Set.Icc a b, ℝ))
      (Fin.revPerm : Fin (m + 1) ≃ Fin (m + 1)) z i.rev).symm
  have hR : Measurable (fun z : Fin (m + 1) → C(Set.Icc a b, ℝ) =>
      fun (i : Fin (m + 1)) => z i.rev) := Measurable.of_eval fun i => measurable_pi_apply i.rev
  have hPi : Measurable (fun z : Fin (m + 1) → C(Set.Icc a b, ℝ) =>
      fun (i : Fin (m + 1)) => T (z i)) := Measurable.of_eval fun i => hT.comp (measurable_pi_apply
        i)
  -- Reindex first, then map the same scalar normalization in each coordinate.
  change (Measure.pi μ).map ((fun z (i : Fin (m + 1)) => T (z i)) ∘ (fun z (i : Fin (m + 1))
    => z i.rev)) = _
  rw [← Measure.map_map hPi hR, hrev,
    Measure.pi_map_pi (fun _ => hT.aemeasurable)]
  congr 1
  funext i
  exact map_physical_variance_two_bridge_to_unit hab (x i.rev) (y i.rev)


/-- Derive the conditioned-law transport from the free product transport, the
event preimage identity and `map_cond_preimage`. The acceptance mass, including
the zero-mass case, is preserved. The event is the lower-wall event of
Corwin–Hammond Definition 2.3. -/
theorem map_physical_topBlock_normalized_to_unit {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (wall : C(Set.Icc a b, ℝ)) :
    let G := Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      (∀ i t, wall t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
    let T := fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) (i : Fin (m + 1)) =>
      (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
    let B := {z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab wall) u < z i u) ∧
        ∀ u, StrictMono (fun i => z i u)}
    let H := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))
    (((G A)⁻¹ • G.restrict A).map T) = (H B)⁻¹ • H.restrict B := by
  intro G A T B H
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  have hB : MeasurableSet B := measurableSet_normalizedBridge_avoiding _
  have hA : A = T ⁻¹' B := by
    ext z
    simpa only [A, B, T, Set.mem_ofPred_eq, Set.mem_preimage,
      smul_apply, smul_eq_mul] using
      (topBlock_physical_event_iff_unit hab wall z)
  have hG : G.map T = H := map_physical_topBlock_free_to_unit hab x y
  have hmass : G A = H B := by
    rw [hA, ← Measure.map_apply hT hB, hG]
  -- Apply the accepted conditioning transport to the verified preimage.
  simpa only [ProbabilityTheory.cond, hA, hG] using
    (map_cond_preimage G T hT B hB)


/-- Derive restoration of the physical block by composing the inverse affine
clock identity with inverse height scaling and the involutive row reversal;
the height convention is DOV Definition D:bridge-rep. -/
theorem topBlock_restore_physical {m : ℕ} {a b : ℝ} (hab : a < b)
    (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) :
    (fun (i : Fin (m + 1)) => Real.sqrt 2 •
      (((Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev.rev)).comp
        (topBlockInverseClock hab))) = z := by
  have hr : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  funext i
  ext t
  simp only [Fin.rev_rev, smul_apply, ContinuousMap.comp_apply,
    bridgeTimeChange, smul_eq_mul, bridgeUnitTime_topBlockInverseClock]
  simp [hr]


/-- Derive equality of bounded physical-test expectations by changing variables
through the conditioned-law transport and the inverse-clock path restoration. -/
theorem physical_topBlock_test_eq_unit {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (wall : C(Set.Icc a b, ℝ))
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    let G := Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      (∀ i t, wall t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
    let B := {z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab wall) u < z i u) ∧
        ∀ u, StrictMono (fun i => z i u)}
    let H := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))
    (∫ z, f z ∂((G A)⁻¹ • G.restrict A)) =
      ∫ z, f (fun i => Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab))
        ∂((H B)⁻¹ • H.restrict B) := by
  intro G A B H
  let T := fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) (i : Fin (m + 1)) =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
  let S := fun (z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) (i : Fin (m + 1)) =>
    Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  have hS : Continuous S := by
    apply continuous_pi
    intro i
    exact ((ContinuousMap.continuous_precomp (topBlockInverseClock hab)).comp
      (continuous_apply i.rev : Continuous (fun z : Fin (m + 1) →
        C(Set.Icc (0 : ℝ) 1, ℝ) => z i.rev))).const_smul (Real.sqrt 2)
  have hST (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) : S (T z) = z :=
    topBlock_restore_physical hab z
  have hm : ((G A)⁻¹ • G.restrict A).map T = (H B)⁻¹ • H.restrict B :=
    map_physical_topBlock_normalized_to_unit hab x y wall
  -- Change variables through the normalized-kernel transport and restore paths.
  rw [← hm]
  change (∫ z, f z ∂((G A)⁻¹ • G.restrict A)) =
    ∫ z, (f ∘ S) z ∂(((G A)⁻¹ • G.restrict A).map T)
  rw [integral_map hT.aemeasurable (f.continuous.comp hS).aestronglyMeasurable]
  simp only [Function.comp_apply, hST]


/-- Derive the physical-interval expectation limit from the finite weighted-test
continuity input and the physical-to-unit test transport. This is the bounded
test form used in Corwin–Hammond Proposition 3.7. -/
theorem tendsto_physical_topBlock_test {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (xs ys : ℕ → Fin (m + 1) → ℝ)
    (wall : C(Set.Icc a b, ℝ)) (walls : ℕ → C(Set.Icc a b, ℝ))
    (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y))
    (hw : Tendsto walls atTop (𝓝 wall))
    (hxo : StrictAnti x) (hyo : StrictAnti y)
    (hxw : ∀ i, wall ⟨a, le_rfl, hab.le⟩ < x i)
    (hyw : ∀ i, wall ⟨b, hab.le, le_rfl⟩ < y i)
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    let G := fun u v : Fin (m + 1) → ℝ => Measure.pi fun i =>
      (brownianBridgeLaw hab (u i) (v i) (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Set.Icc a b, ℝ))
    let A := fun w : C(Set.Icc a b, ℝ) =>
      {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
        (∀ i t, w t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
    let K := fun u v w => ((G u v) (A w))⁻¹ • (G u v).restrict (A w)
    Tendsto (fun n => ∫ z, f z ∂K (xs n) (ys n) (walls n)) atTop
      (𝓝 (∫ z, f z ∂K x y wall)) := by
  intro G A K
  let d : {l : ℝ≥0 // 0 < l} := ⟨⟨b - a, (sub_pos.mpr hab).le⟩, by
    exact_mod_cast sub_pos.mpr hab⟩
  let U : (Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) →
      (Fin (m + 1) → C(Set.Icc a b, ℝ)) :=
    fun z i => (z i).comp (topBlockInverseClock hab)
  have hU : Continuous U := by
    apply continuous_pi
    intro i
    exact (ContinuousMap.continuous_precomp (topBlockInverseClock hab)).comp
      (continuous_apply i : Continuous (fun z : Fin (m + 1) →
        C(Set.Icc (0 : ℝ) 1, ℝ) => z i))
  let fU := f.compContinuous ⟨U, hU⟩
  have hleft : ∀ i, bridgeTimeChange hab wall ⟨0, by norm_num⟩ < x i := by
    intro i
    simpa [bridgeTimeChange, bridgeUnitTime] using hxw i
  have hright : ∀ i, bridgeTimeChange hab wall ⟨1, by norm_num⟩ < y i := by
    intro i
    simpa [bridgeTimeChange, bridgeUnitTime] using hyw i
  -- Apply the unit criterion to the same physical pins and clocked walls.
  have h := tendsto_topBlock_scaled_unit_test d x y xs ys
    (bridgeTimeChange hab wall) (fun n => bridgeTimeChange hab (walls n)) hx hy
    ((continuous_bridgeTimeChange hab).continuousAt.tendsto.comp hw)
    hxo hyo hleft hright fU
  -- The normalized-kernel identity restores the test on the physical interval.
  have heq (u v : Fin (m + 1) → ℝ) (w : C(Set.Icc a b, ℝ)) :
      (∫ z, f z ∂K u v w) =
        ∫ z, fU (fun i => Real.sqrt 2 • z i.rev) ∂
          (((Measure.pi fun (i : Fin (m + 1)) => unitBridgeKernel standardWienerPathLaw
            (⟨b - a, sub_pos.mpr hab⟩, (u i.rev / Real.sqrt 2, v i.rev / Real.sqrt 2)))
            {z | (∀ i t, ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab w) t < z i t) ∧
              ∀ t, StrictMono (fun i => z i t)})⁻¹ •
            (Measure.pi fun (i : Fin (m + 1)) => unitBridgeKernel standardWienerPathLaw
              (⟨b - a, sub_pos.mpr hab⟩, (u i.rev / Real.sqrt 2, v i.rev / Real.sqrt 2))).restrict
              {z | (∀ i t, ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab w) t < z i t) ∧
                ∀ t, StrictMono (fun i => z i t)}) := by
    have ht := physical_topBlock_test_eq_unit hab u v w f
    simpa [K, G, A, fU, U] using ht
  simp_rw [heq]
  exact h

end PathLaws.DL
