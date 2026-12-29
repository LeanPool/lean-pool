/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Pressure.Paths
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Cells.Amp.Locality
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean
import Mathlib.Topology.Order.IsLUB
import Mathlib.Data.Fintype.Order

/-! # Independent slab versions and the law of a pressure step -/

public section

open IsotropicVariance IsotropicVariance.Paper Set MeasureTheory ProbabilityTheory Filter
  TopologicalSpace
open FPPFluctuations.Strip FPPFluctuations.Cells FPPFluctuations.Tube
open IsotropicVariance.Infra.TimeConstant
open scoped ENNReal

namespace FPPFluctuations.Arr

universe u

private theorem pressure_measurable_step_version (W A a h B c t : ℝ) (j j' : ℤ)
    (hh : 0 < h) :
    ∃ F : (Pt 1 × Pt 1 → ℝ) → ℝ, Measurable F ∧
      ∀ f, Continuous f → F f = pressureStep f W A a h B c t j j' := by
  classical
  by_cases hcut : |((j' - j : ℤ) : ℝ)| * h * W ≤ B * a
  · let I := Icc (-h / 2) (h / 2)
    let J := pressureCell h (j' - j)
    obtain ⟨S, hSc, hSd⟩ := exists_countable_dense (I × J)
    let : Countable S := hSc.to_subtype
    let e : I × J → Pt 1 × Pt 1 := fun z =>
      (pt t ((z.1.val + h * j) * W), pt (t + a) ((z.2.val + h * j) * W))
    have he : Continuous e := (continuous_pressure_endpoints W h t a j).comp
      (continuous_subtypeVal.comp continuous_fst |>.prodMk
        (continuous_subtypeVal.comp continuous_snd))
    refine ⟨fun f => ⨅ p : S, (f (e p.val) - a) / A,
      Measurable.iInf (fun p => ((show Measurable (fun f : Pt 1 × Pt 1 → ℝ => f (e p.val))
        from measurable_pi_apply _).sub_const a).div_const A), ?_⟩
    intro f hf
    rw [pressureStep, ite_eq_left hcut]
    let F (z : I × J) := (f (e z) - a) / A
    have hc : Continuous F := ((hf.comp he).sub continuous_const).div_const A
    have hb : BddBelow (range F) := by
      have hi : IsCompact I := isCompact_Icc
      have hj : IsCompact J := isCompact_Icc
      let : CompactSpace I := isCompact_iff_compactSpace.mp hi
      let : CompactSpace J := isCompact_iff_compactSpace.mp hj
      exact (isCompact_range hc).bddBelow
    let : Nonempty I := (nonempty_Icc.mpr (by linarith only [hh])).to_subtype
    let : Nonempty J := (pressureCell_nonempty hh.le (j' - j)).to_subtype
    exact (hSd.ciInf hc hb).trans (ciInf_prod hb)
  · exact ⟨fun _ => c * |((j' - j : ℤ) : ℝ)| * h * W / A, measurable_const,
      fun f _ => (ite_eq_right hcut : pressureStep f W A a h B c t j j' = _).symm⟩

/-- Slab-local versions of all steps, independent within each color. -/
theorem exists_pressure_slab_versions (X : Setting.{u} 1) {m M W A a h B c R : ℝ} {k b : ℕ}
    (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hW : 0 ≤ W) (ha : 1 ≤ a) (hh : 0 < h) (hw : h * W ≤ a)
    (hB : 0 ≤ B) (hR : R = (M * (B + 2) + 1) / m + 3)
    (hb : 0 < b) (hbR : 2 * R + 1 < (b : ℝ)) :
    ∃ (color : Fin k → Fin b) (Y : Fin k → ℤ → ℤ → X.Ω → ℝ),
      (∀ i j j', Measurable (Y i j j')) ∧
      (∀ (d : Fin b) (js : Fin (k + 1) → ℤ),
        iIndepFun (fun i : {i // color i = d} => Y i.val (js i.val.castSucc) (js i.val.succ)) X.P) ∧
      ∀ᵐ ω ∂X.P, ∀ i j j', Y i j j' ω =
        pressureStep (fun p => X.passTime ω p.1 p.2) W A a h B c ((i : ℝ) * a) j j' := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨color, V, hVm, hVc, hi, hV⟩ :=
    amp_exists_slab_versions X (fun ω x => (hρ ω x).2) (n := k) hb ha₀ hbR
  choose F hFm hF using fun (i : Fin k) (j j' : ℤ) =>
    pressure_measurable_step_version W A a h B c ((i : ℝ) * a) j j' hh
  let Y (i : Fin k) (j j' : ℤ) (ω : X.Ω) := F i j j' (V i ω)
  refine ⟨color, Y, fun i j j' => (hFm i j j').comp (hVm i), ?_, ?_⟩
  · intro d js
    exact (hi d).comp (fun i => F i.val (js i.val.castSucc) (js i.val.succ))
      (fun i => hFm i.val _ _)
  · filter_upwards [hV] with ω hω
    intro i j j'
    have hM : 0 ≤ M := hm.le.trans ((hρ ω 0).1.trans (hρ ω 0).2)
    have hR₀ : 0 ≤ R := by rw [hR]; positivity
    have hRa : 0 ≤ R * a := mul_nonneg hR₀ ha₀.le
    let t := (i : ℝ) * a
    change F i j j' (V i ω) = _
    rw [hF i j j' _ (hVc i ω)]
    simp only [pressureStep]
    split_ifs with hcut
    swap
    · rfl
    congr 1
    funext x
    congr 1
    funext y
    let p := pt t ((x.val + h * j) * W)
    let q := pt (t + a) ((y.val + h * j) * W)
    have hp : p ∈ (ampSlab R a t).set := by
      rw [amp_slab_set]
      change t - R * a ≤ t ∧ t ≤ t + a + R * a
      exact ⟨by linarith only [hRa], by linarith only [hRa, ha]⟩
    have hq : q ∈ (ampSlab R a t).set := by
      rw [amp_slab_set]
      change t - R * a ≤ t + a ∧ t + a ≤ t + a + R * a
      exact ⟨by linarith only [hRa, ha], by linarith only [hRa]⟩
    have hx : x.val + h * j ∈ pressureCell h j := by
      have hl := x.property.1
      have hu := x.property.2
      constructor <;> linarith only [hl, hu]
    have hy : y.val + h * j ∈ pressureCell h j' := by
      have hl := y.property.1
      have hu := y.property.2
      change h * ((j' - j : ℤ) : ℝ) - h / 2 ≤ y.val at hl
      change y.val ≤ h * ((j' - j : ℤ) : ℝ) + h / 2 at hu
      push_cast at hl hu
      constructor <;> linarith only [hl, hu]
    have hd := pressureCell_dist_le (t := t) ha₀.le hW hx hy hw hcut
    change (V i ω (p, q) - a) / A = (X.passTime ω p q - a) / A
    rw [hω i p hp q hq, amp_slabTime_eq X hm hρ hB hR ha ω (x := p) (y := q)
      (tube_lon_pt _ _) (tube_lon_pt _ _) (by simpa only [dist_comm q p] using hd)]

private theorem pressure_translate_pt (t v s x : ℝ) :
    AffineIsometryEquiv.constVAdd ℝ (Pt 1) (pt t v) (pt s x) = pt (t + s) (v + x) := by
  change pt t v + pt s x = _
  rw [← tube_pt_eta (pt t v + pt s x)]
  congr 1

/-- Every step at a given displacement has the moment of the corresponding
step from the initial cell at time zero. -/
theorem lintegral_pressure_step_eq (X : Setting.{u} 1) {W L A r h B c : ℝ}
    (hW : W = arrW L A) (t : ℝ) (j j' : ℤ) (lam : ℝ)
    (hm : AEMeasurable (fun ω => pressureStep (fun p => X.passTime ω p.1 p.2)
      W A (r * L) h B c t j j') X.P) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * pressureStep (fun p => X.passTime ω p.1 p.2)
      W A (r * L) h B c t j j')) ∂X.P) =
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * cellMinTrunc X L A r h B c (j' - j) ω)) ∂X.P := by
  let g := AffineIsometryEquiv.constVAdd ℝ (Pt 1) (pt t (h * j * W))
  have hg := isProperRigidMotion_translation (pt t (h * j * W))
  have hmp := X.measurePreserving_act g hg
  let f (ω : X.Ω) := ENNReal.ofReal (Real.exp (-lam *
    pressureStep (fun p => X.passTime ω p.1 p.2) W A (r * L) h B c t j j'))
  have hf : AEMeasurable f (X.P.map (X.act g)) := by
    rw [hmp.map_eq]
    exact (hm.const_mul _).exp.ennreal_ofReal
  change (∫⁻ ω, f ω ∂X.P) = _
  rw [← hmp.map_eq, lintegral_map' hf hmp.aemeasurable, hmp.map_eq]
  apply lintegral_congr
  intro ω
  have heq : pressureStep (fun p => X.passTime (X.act g ω) p.1 p.2)
      W A (r * L) h B c t j j' = cellMinTrunc X L A r h B c (j' - j) ω := by
    unfold pressureStep cellMinTrunc
    rw [← hW, mul_assoc B r L]
    split_ifs
    · unfold cellMinPrelim
      congr 1
      funext x
      congr 1
      funext y
      simp only [prelimReal, zero_mul, sub_zero, ← hW]
      have hp (s z : ℝ) : g (pt s (z * W)) = pt (t + s) ((z + h * j) * W) := by
        dsimp only [g]
        rw [pressure_translate_pt]
        congr 1
        ring
      have H := setting_passTime_covariant X g hg ω
        (pt 0 ((x : ℝ) * W)) (pt (r * L) ((y : ℝ) * W))
      simpa only [hp, add_zero] using congrArg (fun z : ℝ => (z - r * L) / A) H
    · rfl
  exact congrArg (fun z => ENNReal.ofReal (Real.exp (-lam * z))) heq

end FPPFluctuations.Arr
