/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.Independence.InfinitePi

/-! Measurability, translation, and independence for the layered model. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

theorem measurable_layeredTime (L : ℕ) (i j y w : ℤ) :
    Measurable (fun ω : Config 1 => layeredTime L i j ω y w) :=
  Measurable.iInf fun p => Measurable.iInf fun _ => (measurable_walkCost p).coe_nnreal_ennreal

private theorem found_layer_shift {L : ℕ} (hL : 1 ≤ L) (k h : ℤ)
    (d : (latticeGraph 1).Dart) :
    let a := vtx (k * L) h
    let d' := (latticeShift a).toHom.mapDart d
    layerOf L ⟨d'.edge, d'.edge_mem⟩ = layerOf L ⟨d.edge, d.edge_mem⟩ + k ∧
      (IsJoiningVertical L ⟨d'.edge, d'.edge_mem⟩ ↔ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩) := by
  have hn : (L : ℤ) ≠ 0 := by omega
  have hm : min (d.fst.1 + k * L) (d.snd.1 + k * L) = min d.fst.1 d.snd.1 + k * L := by
    omega
  change min (d.fst.1 + k * L) (d.snd.1 + k * L) / (L : ℤ) =
      min d.fst.1 d.snd.1 / (L : ℤ) + k ∧
    ((d.fst.1 + k * L = d.snd.1 + k * L ∧ (L : ℤ) ∣ min (d.fst.1 + k * L) (d.snd.1 + k * L)) ↔
      (d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1))
  have hdvd : (L : ℤ) ∣ k * L := dvd_mul_left _ _
  constructor
  · rw [hm, Int.add_mul_ediv_right _ _ hn]
  · rw [hm, dvd_add_left hdvd, add_right_cancel_iff]

private theorem found_layeredWalk_map_shift {L : ℕ} (hL : 1 ≤ L) (i j k h : ℤ)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    IsLayeredWalk L (i + k) (j + k) (p.map (latticeShift (vtx (k * L) h)).toHom) ↔
      IsLayeredWalk L i j p := by
  simp only [IsLayeredWalk, Walk.darts_map, List.forall_mem_map, List.pairwise_map,
    (found_layer_shift hL k h _).1, (found_layer_shift hL k h _).2,
    add_le_add_iff_right, add_lt_add_iff_right]

private theorem found_cutSite_shift (L : ℕ) (i k h y : ℤ) :
    latticeShift (vtx (k * L) h) (cutSite L i y) = cutSite L (i + k) (y + h) := by
  apply Prod.ext
  · change i * (L : ℤ) + k * L = (i + k) * L
    rw [add_mul]
  · rfl

theorem layeredTime_translate {L : ℕ} (hL : 1 ≤ L) (i j k h y w : ℤ) (ω : Config 1) :
    layeredTime L (i + k) (j + k) ω (y + h) (w + h) =
      layeredTime L i j (CurvatureVariance.Infra.FPP.translate (vtx (k * L) h) ω) y w := by
  unfold layeredTime
  rw [← found_cutSite_shift L i k h y, ← found_cutSite_shift L j k h w]
  let a := vtx (k * L) h
  refine le_antisymm (le_iInf₂ fun p hp => ?_) (le_iInf₂ fun q hq => ?_)
  · rw [← walkCost_map_latticeShift a]
    exact iInf₂_le (p.map (latticeShift a).toHom) ((found_layeredWalk_map_shift hL i j k h p).mpr
      hp)
  · obtain ⟨p, hp⟩ := (walkShiftEquiv a (cutSite L i y) (cutSite L j w)).surjective q
    change p.map (latticeShift a).toHom = q at hp
    subst q
    rw [walkCost_map_latticeShift]
    exact iInf₂_le p ((found_layeredWalk_map_shift hL i j k h p).mp hq)

theorem iIndepFun_layerRestrict (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (L : ℕ) :
    iIndepFun (fun (i : ℤ) (ω : Config 1) => fun e : {e : Edge 1 // InLayer L i e} => ω e.val) P :=
        by
  let S : ℤ → Type := fun i => {e : Edge 1 // InLayer L i e}
  let edge : (i : ℤ) × S i → Edge 1 := fun k => k.2
  have hinj : Function.Injective edge := by
    rintro ⟨i, e⟩ ⟨j, f⟩ heq
    have hval : e.val = f.val := heq
    have hij : i = j := e.property.2.symm.trans ((congrArg (layerOf L) hval).trans f.property.2)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hval)
  have hflat : Measurable (fun ω : Config 1 => fun k => ω (edge k)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmeas (i : ℤ) : Measurable (fun (ω : Config 1) (e : S i) => ω e.val) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP,
    iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
  change (Measure.infinitePi fun _ : Edge 1 => F).map
    ((MeasurableEquiv.piCurry (fun (i : ℤ) (_ : S i) => ℝ≥0)) ∘ (fun ω k => ω (edge k))) =
    Measure.infinitePi (fun i => (Measure.infinitePi fun _ : Edge 1 => F).map
      (fun ω (e : S i) => ω e.val))
  rw [← Measure.map_map (MeasurableEquiv.measurable _) hflat,
    Measure.map_infinitePi_infinitePi_of_inj hinj,
    Measure.infinitePi_map_piCurry (fun (i : ℤ) (_ : S i) => F)]
  congr 1
  funext i
  exact (Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Edge 1 => F) (f := fun e : S i => e.val) Subtype.val_injective).symm

end FPPCurvature
