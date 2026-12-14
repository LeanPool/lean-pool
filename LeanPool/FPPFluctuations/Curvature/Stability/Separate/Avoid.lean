/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Witness
public import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

/-! The minimum over countably many walks and the threshold over walks avoiding a box. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph MeasureTheory Set
open scoped NNReal ENNReal

/-- An infimum of available real values, with zero used when the extended infimum is infinite. -/
noncomputable def separateInf {ι : Type} (avail : ι → Config 1 → Prop)
    (val : ι → Config 1 → ℝ) (ω : Config 1) : ℝ := by
  classical
  exact (⨅ k, if avail k ω then (val k ω : EReal) else ⊤).toReal

theorem separate_inf_measurable {ι : Type} [Countable ι] (avail : ι → Config 1 → Prop)
    (val : ι → Config 1 → ℝ) (ha : ∀ k, MeasurableSet {ω | avail k ω})
    (hv : ∀ k, Measurable (val k)) : Measurable (separateInf avail val) := by
  classical
  unfold separateInf
  exact (Measurable.iInf fun k => (hv k).coe_real_ereal.piecewise (ha k)
    measurable_const).ereal_toReal

theorem separate_inf_bounds {ι : Type} {avail : ι → Config 1 → Prop} {val : ι → Config 1 → ℝ}
    {ω : Config 1} {U : ℝ} (hU : ∀ k, avail k ω → U ≤ val k ω)
    {k : ι} (hk : avail k ω) : U ≤ separateInf avail val ω ∧ separateInf avail val ω ≤ val k ω := by
  classical
  unfold separateInf
  let Z : EReal := ⨅ j, if avail j ω then (val j ω : EReal) else ⊤
  have hlo : (U : EReal) ≤ Z := by
    refine le_iInf fun j => ?_
    split_ifs with hj
    · exact EReal.coe_le_coe_iff.mpr (hU j hj)
    · exact le_top
  have hhi : Z ≤ (val k ω : EReal) := by
    simpa only [hk, ite_true] using (iInf_le (fun j => if avail j ω then (val j ω : EReal) else ⊤)
      k)
  have ht : Z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi
  have hb : Z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo
  change U ≤ Z.toReal ∧ Z.toReal ≤ val k ω
  rw [← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff (x := Z.toReal), EReal.coe_toReal ht hb]
  exact ⟨hlo, hhi⟩

theorem separate_inf_congr {ι : Type} {avail : ι → Config 1 → Prop} {val : ι → Config 1 → ℝ}
    {ω ω' : Config 1} (ha : ∀ k, avail k ω ↔ avail k ω')
    (hv : ∀ k, avail k ω → val k ω = val k ω') :
    separateInf avail val ω = separateInf avail val ω' := by
  classical
  unfold separateInf
  congr 1
  apply iInf_congr
  intro k
  by_cases hk : avail k ω
  · rw [ite_eq_left hk, ite_eq_left ((ha k).mp hk), hv k hk]
  · rw [ite_eq_right hk, ite_eq_right (mt (ha k).mpr hk)]

theorem separate_walkCost_mono {ω ω' : Config 1} (hle : ω ≤ ω') {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) : walkCost ω π ≤ walkCost ω' π := by
  induction π with
  | nil => rfl
  | cons h q ih =>
    rw [Infra.FPP.walkCost_cons, Infra.FPP.walkCost_cons]
    exact add_le_add (hle _) ih

/-- Cost change on replacing one segment, with the other segments evaluated at lower weights. -/
theorem separate_replacement_le (μ : PtNorm 1) (t g : ℝ) {ω ω' : Config 1} (hle : ω' ≤ ω)
    {x u v y : Vertex 1} (p : (latticeGraph 1).Walk x u) (q q' : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v y) :
    reducedCost μ t g ω' (p.append (q'.append r)) ≤
      reducedCost μ t g ω (p.append (q.append r)) - walkCost ω q + walkCost ω' q' := by
  have hp : (walkCost ω' p : ℝ) ≤ walkCost ω p := by exact_mod_cast separate_walkCost_mono hle p
  have hr : (walkCost ω' r : ℝ) ≤ walkCost ω r := by exact_mod_cast separate_walkCost_mono hle r
  simp only [reducedCost, Infra.FPP.walkCost_append, NNReal.coe_add]
  linarith only [hp, hr]

/-- The box is avoided if every visit between its faces lies outside its transverse window. -/
theorem separate_darts_avoid_bandBox {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {b : ℤ} {s : ℕ} {t h w : ℝ}
    (hfar : ∀ z ∈ π.support, b ≤ z.1 → z.1 ≤ b + s → w < |lineOffset t h z|) :
    ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ bandBox t h b s w := by
  intro d hd he
  have hm : d.fst ∈ d.edge := Sym2.mem_mk_left _ _
  have hx := he.1.1 d.fst hm
  exact (hfar _ (π.dart_fst_mem_support_of_mem_darts hd) hx.1 hx.2).not_ge (he.2 _ hm)

/-- Integrate a box-conditional bound to a bound conditional on the outside of a larger set. -/
theorem separate_condOutside_le_of_subset (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {S T : Set (Edge 1)} (hST : S ⊆ T) {A : Set (Config 1)} (hA : MeasurableSet A)
    {p : ℝ≥0∞}
    (hp : ∀ᵐ ω ∂Measure.infinitePi (fun _ : Edge 1 => F),
      condOutside (fun _ : Edge 1 => F) S A ω ≤ p) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : Edge 1 => F), condOutside (fun _ : Edge 1 => F) T A ω ≤ p :=
      by
  filter_upwards [ae_ae_refill (fun _ : Edge 1 => F) T hp] with ω hω
  rw [← condOutside_tower (fun _ : Edge 1 => F) hST hA]
  calc
    _ ≤ ∫⁻ _ω, p ∂Measure.infinitePi (fun _ : Edge 1 => F) := lintegral_mono_ae hω
    _ = p := by simp

end FPPCurvature
