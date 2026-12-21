/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonTopBlockTestLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeMonotone
import Mathlib.Topology.Order.ProjIcc

/-! Strict-pin continuous-wall physical transport in the no-wall-to-wall case
of Dauvergne–Virág Lemma 2.5, followed by the comparison used before the
weak-pin limit and Gibbs integration in Lemma 6.1. This module supplies the
fixed-fiber coupling and its arbitrary-row order comparison. The weak-pin
limit, Gibbs integration, and rank-k increment step remain downstream. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws.DL
open BrownianBridgeGibbs

/-- The order-only counterpart of `map_physical_topBlock_normalized_to_unit`:
the variance-two product conditioned on strict order maps to the unit-clock
order-only law, with reversed rows and scaled endpoints. -/
theorem map_physical_topBlock_order_only_to_unit {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) :
    let G := Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      ∀ t, StrictAnti (fun i => z i t)}
    let T := fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) (i : Fin (m + 1)) =>
      (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
    let B := {z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => z i u)}
    let H := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))
    (cond G A).map T = cond H B := by
  intro G A T B H
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  have hB : MeasurableSet B := measurableSet_ordered_paths
  have hr : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  have hA : A = T ⁻¹' B := by
    ext z
    constructor
    · intro hz u i j hij
      exact mul_lt_mul_of_pos_left (hz (bridgeUnitTime hab u) (Fin.rev_lt_rev.mpr hij)) hr
    · intro hz t i j hij
      have h := hz (topBlockInverseClock hab t) (Fin.rev_lt_rev.mpr hij)
      simpa only [T, ContinuousMap.smul_apply, smul_eq_mul, Fin.rev_rev,
        bridgeTimeChange, ContinuousMap.comp_apply, bridgeUnitTime_topBlockInverseClock] using
        (mul_lt_mul_iff_right₀ hr).mp h
  have hG : G.map T = H := map_physical_topBlock_free_to_unit hab x y
  -- Conditioning commutes with the measurable normalization and its event preimage.
  simpa only [hA, hG] using (map_cond_preimage G T hT B hB)

/-- The order-only transport in `map_physical_topBlock_order_only_to_unit`
also holds in the reverse direction, using the inverse clock and height scale. -/
theorem map_unit_topBlock_order_only_to_physical {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) :
    let G := Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      ∀ t, StrictAnti (fun i => z i t)}
    let B := {z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => z i u)}
    let H := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))
    (cond H B).map (fun z i => Real.sqrt 2 • (z i.rev).comp
      (topBlockInverseClock hab)) = cond G A := by
  intro G A B H
  let T := fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) (i : Fin (m + 1)) =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
  let S := fun (z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) (i : Fin (m + 1)) =>
    Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  have hS : Measurable S := Measurable.of_eval fun i =>
    (((ContinuousMap.continuous_precomp (topBlockInverseClock hab)).const_smul
      (Real.sqrt 2)).measurable).comp (measurable_pi_apply i.rev)
  have hinv : S ∘ T = id := by
    funext z
    exact topBlock_restore_physical hab z
  -- Restore the already transported conditioned law by the inverse map.
  change (cond H B).map S = cond G A
  rw [← map_physical_topBlock_order_only_to_unit hab x y,
    Measure.map_map hS hT, hinv, Measure.map_id]

/-- Inverse-clock and height restoration for the conditioned lower-wall law
of `map_physical_topBlock_normalized_to_unit`. -/
theorem map_unit_topBlock_wall_to_physical {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (wall : C(Set.Icc a b, ℝ)) :
    let G := Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      (∀ i t, wall t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
    let B := {z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab wall) u < z i u) ∧
        ∀ u, StrictMono (fun i => z i u)}
    let H := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))
    (cond H B).map (fun z i => Real.sqrt 2 • (z i.rev).comp
      (topBlockInverseClock hab)) = cond G A := by
  intro G A B H
  let T := fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) (i : Fin (m + 1)) =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
  let S := fun (z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) (i : Fin (m + 1)) =>
    Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  have hS : Measurable S := Measurable.of_eval fun i =>
    (((ContinuousMap.continuous_precomp (topBlockInverseClock hab)).const_smul
      (Real.sqrt 2)).measurable).comp (measurable_pi_apply i.rev)
  have hinv : S ∘ T = id := by
    funext z
    exact topBlock_restore_physical hab z
  -- The accepted normalized wall restriction maps back to the physical restriction.
  have hmap : (cond G A).map T = cond H B :=
    map_physical_topBlock_normalized_to_unit hab x y wall
  change (cond H B).map S = cond G A
  rw [← hmap, Measure.map_map hS hT, hinv, Measure.map_id]

/-- Translation of the physical wall to duration `b - a`; its unit-clock
image is the wall used by `map_unit_topBlock_wall_to_physical`. -/
theorem translated_scaled_wall {a b : ℝ} (hab : a < b) (wall : C(Set.Icc a b, ℝ)) :
    ∃ w : C(Set.Icc (0 : ℝ) (b-a), ℝ),
      bridgeTimeChange (sub_pos.mpr hab) w = (Real.sqrt 2)⁻¹ • bridgeTimeChange hab wall ∧
      w ⟨0, ⟨le_rfl, (sub_pos.mpr hab).le⟩⟩ = wall ⟨a, ⟨le_rfl, hab.le⟩⟩ / Real.sqrt 2 ∧
      w ⟨b-a, ⟨(sub_pos.mpr hab).le, le_rfl⟩⟩ = wall ⟨b, ⟨hab.le, le_rfl⟩⟩ / Real.sqrt 2 := by
  let clock : C(Set.Icc (0 : ℝ) (b-a), Set.Icc a b) :=
    ⟨fun t => ⟨a+t, by constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩
  let w := (Real.sqrt 2)⁻¹ • wall.comp clock
  refine ⟨w, ?_, ?_, ?_⟩
  · ext u
    simp only [w, bridgeTimeChange, ContinuousMap.comp_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    congr 2
    apply Subtype.ext
    simp only [clock, ContinuousMap.coe_mk, bridgeUnitTime]
    ring
  · simp [w, clock, div_eq_mul_inv, mul_comm]
  · simp [w, clock, div_eq_mul_inv, mul_comm]


/-- Strict-pin continuous-wall transport in the no-wall-to-wall case of
DV Lemma 2.5: the fixed-fiber no-wall and wall-conditioned laws are coupled
in order after translating and scaling the physical wall and pins. This is
the comparison input used before the weak-pin limit and Gibbs integration in
DV Lemma 6.1; those steps remain downstream. -/
theorem normalized_physical_wall_coupling {m : ℕ} {a b : ℝ} (hab : a < b) (wall : C(Set.Icc a b, ℝ))
    (x y X Y : Fin (m + 1) → ℝ)
    (hx : StrictAnti x) (hy : StrictAnti y) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hXw : ∀ i, wall ⟨a, ⟨le_rfl, hab.le⟩⟩ < X i)
    (hYw : ∀ i, wall ⟨b, ⟨hab.le, le_rfl⟩⟩ < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    let E := {Z : Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ) | ∀ u, StrictMono (fun (i : Fin (m+1)) => Z i
      u)}
    let B := {Z : Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab wall) u < Z i u) ∧
      ∀ u, StrictMono (fun (i : Fin (m+1)) => Z i u)}
    ∃ Q : ProbabilityMeasure ((Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (Q.map Prod.fst : Measure _) = ProbabilityTheory.cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨b-a, sub_pos.mpr hab⟩,
          (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))) E ∧
      (Q.map Prod.snd : Measure _) = ProbabilityTheory.cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨b-a, sub_pos.mpr hab⟩,
          (X i.rev / Real.sqrt 2, Y i.rev / Real.sqrt 2))) B ∧
      (Q : Measure ((Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin (m+1) → C(Set.Icc (0 : ℝ) 1,
        ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro E B
  -- Translate and scale the wall on the physical-duration interval.
  obtain ⟨w, hw, hw0, hwT⟩ := translated_scaled_wall hab wall
  let g := IccExtend (sub_pos.mpr hab).le w
  have hg : ContinuousOn g (Set.Icc 0 (b-a)) :=
    (continuous_IccExtend_iff.mpr w.continuous).continuousOn
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hg0 : g 0 = wall ⟨a, ⟨le_rfl, hab.le⟩⟩ / Real.sqrt 2 := by
    simpa [g, IccExtend_left] using hw0
  have hgT : g (b-a) = wall ⟨b, ⟨hab.le, le_rfl⟩⟩ / Real.sqrt 2 := by
    simpa [g, IccExtend_right] using hwT
  have hgwall : (⟨fun t => g t.val, hg.domRestrict⟩ : C(Set.Icc (0 : ℝ) (b-a), ℝ)) = w := by
    ext t
    exact IccExtend_of_mem (sub_pos.mpr hab).le w t.property
  -- Reversal changes descending pins into ascending pins, preserving their margins.
  have hx' : StrictMono (fun (i : Fin (m+1)) => x i.rev / Real.sqrt 2) := fun i j hij =>
    div_lt_div_of_pos_right (hx (Fin.rev_lt_rev.mpr hij)) hr
  have hy' : StrictMono (fun (i : Fin (m+1)) => y i.rev / Real.sqrt 2) := fun i j hij =>
    div_lt_div_of_pos_right (hy (Fin.rev_lt_rev.mpr hij)) hr
  have hX' : StrictMono (fun (i : Fin (m+1)) => X i.rev / Real.sqrt 2) := fun i j hij =>
    div_lt_div_of_pos_right (hX (Fin.rev_lt_rev.mpr hij)) hr
  have hY' : StrictMono (fun (i : Fin (m+1)) => Y i.rev / Real.sqrt 2) := fun i j hij =>
    div_lt_div_of_pos_right (hY (Fin.rev_lt_rev.mpr hij)) hr
  -- Apply the full-interval coupling with duration b - a and the translated wall.
  obtain ⟨Q, h1, h2, ho⟩ := brownian_avoiding_bridge_ordered_coupling_no_wall_to_wall
    (b-a) (sub_pos.mpr hab) m g hg _ _ _ _ hx' hy' hX' hY'
    (fun i => by rw [hg0]; exact div_lt_div_of_pos_right (hXw i.rev) hr)
    (fun i => by rw [hgT]; exact div_lt_div_of_pos_right (hYw i.rev) hr)
    (fun i => div_le_div_of_nonneg_right (hxx i.rev) hr.le)
    (fun i => div_le_div_of_nonneg_right (hyy i.rev) hr.le)
  refine ⟨Q, h1, ?_, ho⟩
  simpa only [hgwall, hw] using h2


/-- Physical strict-pin continuous-wall no-wall-to-wall coupling for the
case of DV Lemma 2.5 used in Lemma 6.1. Its arbitrary-row pathwise order is
the finite-pin comparison supplied before the weak-pin limit and Gibbs
integration, both of which remain downstream. -/
theorem physical_wall_ordered_coupling {m : ℕ} {a b : ℝ} (hab : a < b) (wall : C(Set.Icc a b, ℝ))
    (x y X Y : Fin (m + 1) → ℝ)
    (hx : StrictAnti x) (hy : StrictAnti y) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hXw : ∀ i, wall ⟨a, ⟨le_rfl, hab.le⟩⟩ < X i)
    (hYw : ∀ i, wall ⟨b, ⟨hab.le, le_rfl⟩⟩ < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    let A := {z : Fin (m+1) → C(Set.Icc a b, ℝ) | ∀ t, StrictAnti (fun i => z i t)}
    let B := {z : Fin (m+1) → C(Set.Icc a b, ℝ) |
      (∀ i t, wall t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
    ∃ Q : ProbabilityMeasure ((Fin (m+1) → C(Set.Icc a b, ℝ)) ×
      (Fin (m+1) → C(Set.Icc a b, ℝ))),
      (Q.map Prod.fst : Measure _) = ProbabilityTheory.cond (Measure.pi fun i =>
        (brownianBridgeLaw hab (x i) (y i) (scaledPathLaw 2 standardWienerPathLaw) : Measure _)) A ∧
      (Q.map Prod.snd : Measure _) = ProbabilityTheory.cond (Measure.pi fun i =>
        (brownianBridgeLaw hab (X i) (Y i) (scaledPathLaw 2 standardWienerPathLaw) : Measure _)) B ∧
      (Q : Measure ((Fin (m+1) → C(Set.Icc a b, ℝ)) × (Fin (m+1) → C(Set.Icc a b, ℝ))))
        {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro A B
  obtain ⟨Q, h1, h2, ho⟩ := normalized_physical_wall_coupling hab wall x y X Y
    hx hy hX hY hXw hYw hxx hyy
  -- Restore both coordinates with the same inverse clock and height scale.
  let S := fun (z : Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) (i : Fin (m+1)) =>
    Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab)
  have hS : Measurable S := Measurable.of_eval fun i =>
    (((ContinuousMap.continuous_precomp (topBlockInverseClock hab)).const_smul
      (Real.sqrt 2)).measurable).comp (measurable_pi_apply i.rev)
  let F := fun (z : (Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin (m+1) → C(Set.Icc (0 : ℝ) 1,
    ℝ))) => (S z.1, S z.2)
  have hF : Measurable F := (hS.comp measurable_fst).prodMk (hS.comp measurable_snd)
  let R := Q.map F
  refine ⟨R, ?_, ?_, ?_⟩
  -- Projecting the mapped coupling gives the two exact conditioned marginals.
  · change (Measure.map Prod.fst ((Q : Measure ((Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin (m+1)
    → C(Set.Icc (0 : ℝ) 1, ℝ)))).map F)) = _
    rw [Measure.map_map measurable_fst hF]
    change (Q : Measure ((Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin (m+1) → C(Set.Icc (0 : ℝ) 1,
      ℝ)))).map (S ∘ Prod.fst) = _
    rw [← Measure.map_map hS measurable_fst, ← ProbabilityMeasure.toMeasure_map,
      h1, map_unit_topBlock_order_only_to_physical]
  · change (Measure.map Prod.snd ((Q : Measure ((Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin (m+1)
    → C(Set.Icc (0 : ℝ) 1, ℝ)))).map F)) = _
    rw [Measure.map_map measurable_snd hF]
    change (Q : Measure ((Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin (m+1) → C(Set.Icc (0 : ℝ) 1,
      ℝ)))).map (S ∘ Prod.snd) = _
    rw [← Measure.map_map hS measurable_snd, ← ProbabilityMeasure.toMeasure_map,
      h2, map_unit_topBlock_wall_to_physical]
  -- Positive scaling preserves the order at every reversed row and inverse-clock time.
  · have hc : IsClosed {z : (Fin (m+1) → C(Set.Icc a b, ℝ)) ×
        (Fin (m+1) → C(Set.Icc a b, ℝ)) | ∀ i t, z.1 i t ≤ z.2 i t} := by
      simp only [ofPred_forall]
      apply isClosed_iInter fun i => isClosed_iInter fun t => ?_
      exact isClosed_le (((continuous_eval_const t).comp (continuous_apply i)).comp continuous_fst)
        (((continuous_eval_const t).comp (continuous_apply i)).comp continuous_snd)
    change (Measure.map F (Q : Measure ((Fin (m+1) → C(Set.Icc (0 : ℝ) 1, ℝ)) × (Fin (m+1)
      → C(Set.Icc (0 : ℝ) 1, ℝ))))) _ = 1
    rw [Measure.map_apply hF hc.measurableSet]
    apply le_antisymm prob_le_one ?_
    rw [← ho]
    apply measure_mono
    intro z hz i t
    exact mul_le_mul_of_nonneg_left (hz i.rev (topBlockInverseClock hab t)) (Real.sqrt_nonneg 2)


/-- Fixed-time top-row readout corollary of the arbitrary-row comparison in
`physical_wall_ordered_coupling`, for the pre-limit comparison step in DV
Lemma 6.1. The rank-k increment step and the subsequent weak-pin limit and
Gibbs integration remain downstream. -/
theorem physical_wall_top_readout_le {m : ℕ} {a b : ℝ} (hab : a < b) (wall : C(Set.Icc a b, ℝ))
    (x y X Y : Fin (m + 1) → ℝ)
    (hx : StrictAnti x) (hy : StrictAnti y) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hXw : ∀ i, wall ⟨a, ⟨le_rfl, hab.le⟩⟩ < X i)
    (hYw : ∀ i, wall ⟨b, ⟨hab.le, le_rfl⟩⟩ < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i)
    (t : Set.Icc a b) (c : ℝ) :
    let A := {z : Fin (m+1) → C(Set.Icc a b, ℝ) | ∀ t, StrictAnti (fun i => z i t)}
    let B := {z : Fin (m+1) → C(Set.Icc a b, ℝ) |
      (∀ i t, wall t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
    (ProbabilityTheory.cond (Measure.pi fun i =>
      (brownianBridgeLaw hab (x i) (y i) (scaledPathLaw 2 standardWienerPathLaw) : Measure _)) A)
      {z | c < z 0 t} ≤
    (ProbabilityTheory.cond (Measure.pi fun i =>
      (brownianBridgeLaw hab (X i) (Y i) (scaledPathLaw 2 standardWienerPathLaw) : Measure _)) B)
      {z | c < z 0 t} := by
  intro A B
  obtain ⟨Q, h1, h2, ho⟩ := physical_wall_ordered_coupling hab wall x y X Y
    hx hy hX hY hXw hYw hxx hyy
  -- The order event has full measure and the top readout is measurable.
  let ρ : Measure ((Fin (m+1) → C(Set.Icc a b, ℝ)) × (Fin (m+1) → C(Set.Icc a b, ℝ))) := Q
  have hc : IsClosed {z : (Fin (m+1) → C(Set.Icc a b, ℝ)) ×
      (Fin (m+1) → C(Set.Icc a b, ℝ)) | ∀ i t, z.1 i t ≤ z.2 i t} := by
    simp only [ofPred_forall]
    apply isClosed_iInter fun i => isClosed_iInter fun t => ?_
    exact isClosed_le (((continuous_eval_const t).comp (continuous_apply i)).comp continuous_fst)
      (((continuous_eval_const t).comp (continuous_apply i)).comp continuous_snd)
  have hord : ∀ᵐ z ∂ρ, ∀ i t, z.1 i t ≤ z.2 i t := by
    apply (ae_iff_measure_eq hc.measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using ho
  let D : Set (Fin (m+1) → C(Set.Icc a b, ℝ)) := {z | c < z 0 t}
  have hD : MeasurableSet D := (isOpen_lt continuous_const
    ((continuous_eval_const t).comp (continuous_apply 0))).measurableSet
  change ρ.map Prod.fst = _ at h1
  change ρ.map Prod.snd = _ at h2
  rw [← h1, ← h2, Measure.map_apply measurable_fst hD, Measure.map_apply measurable_snd hD]
  -- Inclusion of the two readout events holds on the order event.
  apply measure_mono_ae
  filter_upwards [hord] with z hz h
  exact h.trans_le (hz 0 t)

end PathLaws.DL
