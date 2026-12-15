/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Flat.Endpoints
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Flat.Basic
import LeanPool.FPPFluctuations.Shift.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.SlabVersion
import Mathlib.MeasureTheory.Integral.Prod

/-! # A measurable near-minimum across one slab and its expected cost -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set ProbabilityTheory
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Tube

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem flat_pt_add (s a t b : ℝ) : pt s a + pt t b = pt (s + t) (a + b) := by
  rw [← tube_pt_eta (pt s a + pt t b)]
  congr 1

private theorem flat_longitudinal_covariance (X : Setting.{u} 1) (M t n a y : ℝ) (ω : X.Ω) :
    X.slabTime M (e1Slab t n) ω (pt t a) (pt (t + n) y) =
      stripDist M (X.ρ (X.act (Gain.shiftBy (pt t 0)) ω)) n (pt 0 a) (pt n y) := by
  have hv : pt t 0 = t • (e₁ : Pt 1) := by
    rw [← tube_pt_eta (t • (e₁ : Pt 1))]
    simp [trv]
  let g := AffineIsometryEquiv.constVAdd ℝ (Pt 1) (pt t 0)
  have hfaces : g '' (e1Slab 0 n).faces = (e1Slab t n).faces := by
    simp only [Slab.faces, e1Slab, zero_smul, Set.image_image]
    congr 1
    funext x
    simp [g, hv]
  have hset : g '' (e1Slab 0 n).set = (e1Slab t n).set := by
    simp only [Slab.set, e1Slab, zero_smul, Set.image_image]
    congr 1
    funext x
    simp [g, hv]
  have hd : (e1Slab 0 n).density M (X.ρ (X.act (Gain.shiftBy (pt t 0)) ω)) =
      (e1Slab t n).density M (X.ρ ω) ∘ g := by
    funext x
    have hi : Metric.infDist (g x) (e1Slab t n).faces = Metric.infDist x (e1Slab 0 n).faces := by
      rw [← hfaces]
      exact Metric.infDist_image g.isometry
    simp only [Slab.density, Function.comp_apply, hi, Gain.ρ_act_shiftBy]
    simp [g, add_comm]
  change (e1Slab t n).passTime M (X.ρ ω) (pt t a) (pt (t + n) y) = _
  unfold stripDist Slab.passTime
  rw [hd, Gain.restrictedPassageTime_comp_affineIsometryEquiv, hset]
  have hg (s z : ℝ) : g (pt s z) = pt (t + s) z := by
    change pt t 0 + pt s z = _
    rw [flat_pt_add, zero_add]
  rw [hg, hg, add_zero]

private theorem flat_rat_inf_eq (X : Setting.{u} 1) {M n t : ℝ} (a : ℚ)
    (ω : X.Ω) {f : ℝ → ℝ} (hf : Continuous f)
    (heq : ∀ y, f y = X.slabTime M (e1Slab t n) ω (pt t a) (pt (t + n) y))
    (h₀ : ∀ y, 0 ≤ f y) :
    (⨅ y : ℚ, f y) = flatRV X M n a (X.act (Gain.shiftBy (pt t 0)) ω) := by
  have hR : BddBelow (range f) := ⟨0, by rintro _ ⟨y, rfl⟩; exact h₀ y⟩
  have hRat : BddBelow (range fun y : ℚ => f y) := ⟨0, by rintro _ ⟨y, rfl⟩; exact h₀ y⟩
  let e : ℝ ≃ terminal n :=
    { toFun := fun y => ⟨pt n y, rfl⟩
      invFun := fun z => trv z
      left_inv := tube_trv_pt n
      right_inv := fun z => Subtype.ext (by
        change pt n (trv z) = (z : Pt 1)
        exact (congrArg (fun l => pt l (trv z)) z.property.symm).trans (tube_pt_eta z)) }
  change (⨅ y : ℚ, f y) = ⨅ z : terminal n, stripDist M _ n (pt 0 a) z
  rw [← e.iInf_comp]
  have hg : (fun y : ℝ => stripDist M (X.ρ (X.act (Gain.shiftBy (pt t 0)) ω)) n (pt 0 a) (e y)) =
    f := by
    funext y
    exact (flat_longitudinal_covariance X M t n a y ω).symm.trans (heq y).symm
  rw [hg]
  refine le_antisymm (le_ciInf ?_) (le_ciInf fun y => ciInf_le hR (y : ℝ))
  exact isClosed_property Rat.denseRange_cast (isClosed_le continuous_const hf) (fun y =>
    ciInf_le hRat y)

theorem flat_integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) {B : ℝ}
    (h : ∀ᵐ ω ∂P, 0 ≤ f ω ∧ f ω ≤ B) : Integrable f P := by
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  filter_upwards [h] with ω hω
  simpa only [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2

theorem flat_expectation_at_random_height {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℚ} {G : Ω → ℚ → ℝ}
    (hA : Measurable A) (hG : Measurable G) (hind : IndepFun A G P) {B E : ℝ}
    (hb : ∀ ω a, 0 ≤ G ω a ∧ G ω a ≤ B) (hE : ∀ a, (∫ ω, G ω a ∂P) = E) :
    (∫ ω, G ω (A ω) ∂P) = E := by
  let f : ℚ × (ℚ → ℝ) → ℝ := fun p => max 0 (min B (p.2 p.1))
  have hB : 0 ≤ B := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (hb ω 0).1.trans (hb ω 0).2
  have hf : Measurable f := measurable_from_prod_countable_right fun a =>
    measurable_const.max (measurable_const.min (measurable_pi_apply a))
  have hfb (p) : 0 ≤ f p ∧ f p ≤ B := ⟨le_max_left _ _, max_le hB (min_le_left _ _)⟩
  have hf_eq (a : ℚ) (ω : Ω) : f (a, G ω) = G ω a := by
    dsimp [f]
    rw [min_eq_right (hb ω a).2, max_eq_right (hb ω a).1]
  let : IsProbabilityMeasure (P.map A) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2
    inferInstance
  let : IsProbabilityMeasure (P.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2
    inferInstance
  simp_rw [← hf_eq]
  rw [← integral_map (hA.prodMk hG).aemeasurable hf.aestronglyMeasurable,
    hind.map_prod_eq_prod_map_map hA.aemeasurable hG.aemeasurable,
    integral_prod f (flat_integrable_bounded hf.aemeasurable (ae_of_all _ hfb))]
  have hinner (a : ℚ) : (∫ g, f (a, g) ∂P.map G) = E := by
    rw [integral_map hG.aemeasurable (show AEStronglyMeasurable (fun g => f (a, g)) (P.map G) from
      (hf.comp measurable_prodMk_left).aestronglyMeasurable)]
    simpa only [hf_eq] using hE a
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

/-- For every first-face rational height the slab has a measurable near-minimizing last-face
height. The measurable versions depend only on the slab and preserve the expected minimum cost. -/
theorem flat_exists_slab_step (X : Setting.{u} 1) {m M n δ : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 1 ≤ n) (hδ : 0 < δ) (t : ℝ) :
    ∃ G : X.Ω → ℚ → ℝ, ∃ J : X.Ω → ℚ → ℚ,
      Measurable[X.info (e1Slab t n).set] G ∧ Measurable[X.info (e1Slab t n).set] J ∧
      (∀ ω a, 0 ≤ G ω a ∧ G ω a ≤ M * n + 2 * δ) ∧
      (∀ a, (∫ ω, G ω a ∂X.P) = ∫ ω, flatRV X M n 0 ω ∂X.P) ∧
      ∀ᵐ ω ∂X.P, ∀ a : ℚ,
        X.slabTime M (e1Slab t n) ω (pt t a) (pt (t + n) (J ω a)) ≤ G ω a + δ := by
  classical
  let sl : Slab 1 := e1Slab t n
  have hM : X.IsUpperBound M := fun ω x => (hX ω x).2
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hM₀ : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure X.P
    exact hm.le.trans ((hX ω 0).1.trans (hX ω 0).2)
  obtain ⟨V, _, hVc, hVm, hV⟩ := Infra.Slab.exists_slabTime_version X hM sl
  let B := M * n + 2 * δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let g (ω : X.Ω) (a : ℚ) (y : ℝ) := max 0 (min B (V ω (pt t a, pt (t + n) y)))
  have hg₀ (ω : X.Ω) (a : ℚ) (y : ℝ) : 0 ≤ g ω a y := le_max_left _ _
  have hgB (ω : X.Ω) (a : ℚ) (y : ℝ) : g ω a y ≤ B := max_le hB (min_le_left _ _)
  have hgm (a : ℚ) (y : ℝ) : Measurable[X.info sl.set] fun ω => g ω a y :=
    measurable_const.max (measurable_const.min ((measurable_pi_apply _).comp hVm))
  let G (ω : X.Ω) (a : ℚ) := ⨅ y : ℚ, g ω a y
  have hG₀ (ω : X.Ω) (a : ℚ) : 0 ≤ G ω a := le_ciInf (fun _ => hg₀ _ _ _)
  have hGle (ω : X.Ω) (a y : ℚ) : G ω a ≤ g ω a y :=
    ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact hg₀ _ _ _⟩ y
  have hGm : Measurable[X.info sl.set] G := by
    let : MeasurableSpace X.Ω := X.info sl.set
    exact Measurable.of_eval fun a => Measurable.iInf (fun y : ℚ => hgm a y)
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have hchoose (a : ℚ) (ω : X.Ω) : ∃ k, g ω a (e k) < G ω a + δ := by
    obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt (f := fun y : ℚ => g ω a y) (show G ω a < G ω a + δ by
    linarith)
    obtain ⟨k, rfl⟩ := he y
    exact ⟨k, hy⟩
  let J (ω : X.Ω) (a : ℚ) := e (Nat.find (hchoose a ω))
  have hJm : Measurable[X.info sl.set] J := by
    let : MeasurableSpace X.Ω := X.info sl.set
    exact Measurable.of_eval fun a =>
      (measurable_of_countable e).comp (measurable_find (hchoose a) fun k =>
        measurableSet_lt (hgm a (e k)) (hGm.eval.add_const δ))
  have hstart (y : ℝ) : pt t y ∈ sl.set := Gain.mem_e1Slab_set.mpr ⟨le_rfl, le_add_of_nonneg_right
  hn₀.le⟩
  have hend (y : ℝ) : pt (t + n) y ∈ sl.set := Gain.mem_e1Slab_set.mpr ⟨le_add_of_nonneg_right
  hn₀.le, le_rfl⟩
  have hcost₀ (ω : X.Ω) (a y : ℝ) : 0 ≤ X.slabTime M sl ω (pt t a) (pt (t + n) y) :=
    Infra.Slab.slabTime_nonneg X _ _ _ _ _
  have hcost_diag (ω : X.Ω) (a : ℝ) : X.slabTime M sl ω (pt t a) (pt (t + n) a) ≤ M * n := by
    refine (Infra.Slab.slabTime_le_mul_dist X hM sl ω (hstart a) (hend a)).trans ?_
    have h := (tube_dist_bounds (pt t a) (pt (t + n) a)).2.2
    simp only [tube_lon_pt, tube_trv_pt, sub_self, abs_zero, add_zero] at h
    rw [show t - (t + n) = -n by ring, abs_neg, abs_of_pos hn₀] at h
    exact mul_le_mul_of_nonneg_left h hM₀
  have hG_ae (a : ℚ) : ∀ᵐ ω ∂X.P, G ω a = flatRV X M n a (X.act (Gain.shiftBy (pt t 0)) ω) := by
    filter_upwards [hV] with ω hω
    let f (y : ℝ) := V ω (pt t a, pt (t + n) y)
    have hp : Isometry (pt (t + n)) := isometry_iff_dist_eq.mpr fun y z =>
      (tube_dist_same_lon (t + n) y z).trans (Real.dist_eq y z).symm
    have hf : Continuous f := (hVc ω).comp (continuous_const.prodMk hp.continuous)
    have heq (y : ℝ) : f y = X.slabTime M sl ω (pt t a) (pt (t + n) y) :=
      hω _ (hstart _) _ (hend _)
    have h₀ (y : ℝ) : 0 ≤ f y := heq y ▸ hcost₀ ω a y
    have hdiag : f a ≤ M * n := heq a ▸ hcost_diag ω a
    have hbelow : BddBelow (range fun y : ℚ => f y) := ⟨0, by rintro _ ⟨y, rfl⟩; exact h₀ y⟩
    rw [← flat_rat_inf_eq X a ω hf heq h₀]
    refine le_antisymm (le_ciInf fun y => (hGle ω a y).trans ?_) (le_ciInf fun y => ?_)
    · exact max_le (h₀ _) (min_le_right _ _)
    · refine le_trans (le_min ?_ (ciInf_le hbelow y)) (le_max_right _ _)
      exact (ciInf_le hbelow a).trans (hdiag.trans (le_add_of_nonneg_right (by positivity)))
  refine ⟨G, J, hGm, hJm, fun ω a => ⟨hG₀ ω a, (hGle ω a a).trans (hgB ω a a)⟩, ?_, ?_⟩
  · intro a
    have hmp := X.measurePreserving_act _ (Gain.isProperRigidMotion_shiftBy (pt t 0))
    rw [integral_congr_ae (hG_ae a)]
    have hf := (measurable_flatRV X hm hX n a hn).aestronglyMeasurable
    have hi := integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hf)
    rw [hmp.map_eq] at hi
    exact hi.symm.trans (identDistrib_flatRV X hm hX n a hn).integral_eq
  · filter_upwards [hV] with ω hω a
    have hc : g ω a (J ω a) < G ω a + δ := Nat.find_spec (hchoose a ω)
    have hd : G ω a ≤ M * n := (hGle ω a a).trans (by
      dsimp [g]
      rw [hω _ (hstart _) _ (hend _)]
      exact max_le (by positivity) ((min_le_right _ _).trans (hcost_diag ω a)))
    have hh := hω _ (hstart a) _ (hend (J ω a : ℚ))
    rw [show g ω a (J ω a) = max 0 (min B (X.slabTime M sl ω (pt t a) (pt (t + n) (J ω a)))) by
      unfold g; rw [hh]] at hc
    have hlt : min B (X.slabTime M sl ω (pt t a) (pt (t + n) (J ω a))) < B := by
      exact (lt_of_le_of_lt (le_max_right _ _) hc).trans (by dsimp [B]; linarith)
    have hc' := (min_lt_iff.mp hlt).resolve_left (lt_irrefl _)
    rw [min_eq_right hc'.le, max_eq_right (hcost₀ _ _ _)] at hc
    exact hc.le

end FPPFluctuations.Flat
