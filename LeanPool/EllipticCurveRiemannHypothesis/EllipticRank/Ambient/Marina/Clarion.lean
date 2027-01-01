/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Tilt
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Faces
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Marginal

/-! # Scopes as cells -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits

open Wind Set Spectrum MeasureTheory Momentum
open scoped ENNReal

namespace Earshot

variable {ι : Type} [Fintype ι] {S : Scene} (a : Chart S ι) (k : Sector ι) (b : Band)

open scoped Classical in
local notation "R" => Frame.slab (frame a) b
open scoped Classical in
local notation "coneΛ" => Λ (Space ι)

open scoped Classical in
/-- Angular filter in a slab. -/
def scope : Set (frame a).M := R ∩ mom ι ⁻¹' interior k.cone

open scoped Classical in
lemma cell : IsCell (scope a k b) := by
  have finite (s : Finset (Face ι)) :
      IsCell (R ∩ {x | ∀ f ∈ s, f (mom ι x) < 0}) := by
    induction s using Finset.induction_on with
    | empty => simpa using (frame a).slab_cell b
    | insert f s _ ih =>
      have less := ih.inter_half (dual ι f) 0 (fun h => False.elim
        (not_lt_of_ge b.pos.le (by simpa using h.1.1)))
      convert less using 1
      ext x
      have hd : x ∈ half (dual ι f) 0 ↔ f (mom ι x) < 0 :=
        Iff.of_eq (congrArg (· < (0 : ℝ)) (dual_inner ..))
      change (x ∈ R ∧ ∀ g ∈ insert f s, g (mom ι x) < 0) ↔
        (x ∈ R ∧ ∀ g ∈ s, g (mom ι x) < 0) ∧ x ∈ half (dual ι f) 0
      rw [hd, Finset.forall_mem_insert]
      tauto
  convert finite k.faces using 1
  ext x
  exact and_congr_right fun _ => Sector.interior_cone_faces

-- Same slicing strategy as Apex.Mist.Flux `through`, with mass instead of moment.
open scoped Classical in
lemma slice (j : Set (Slope ι)) (hj : MeasurableSet j) :
    (frame a).mass (R ∩ (slope ∘ mom ι) ⁻¹' j) = b.mu * (angular ι).real j := by
  let f := (Ioo b.a b.b).indicator (fun _ => (1:ℝ≥0∞))
  let γ := (∫⁻ r, ENNReal.ofReal ((r^2)⁻¹) * f r).toReal
  have integral (s : Set (Slope ι)) (hs : MeasurableSet s) :
      (frame a).mass (R ∩ (slope ∘ mom ι) ⁻¹' s) = γ * (angular ι).real s := by
    let Y : Set (Space ι) := R ∩ (slope ∘ mom ι) ⁻¹' s
    change (coneΛ Y).toReal = _
    have m : MeasurableSet Y := ((frame a).slab_cell b).isOpen.measurableSet.inter
      (hs.preimage (measurable_slope.comp (mom ι).continuous.measurable))
    let g := s.indicator (fun _ => (1:ℝ≥0∞))
    have e : coneΛ Y = ∫⁻ p, f (mom ι p none) * g (slope (mom ι p)) ∂coneΛ := by
      rw [show coneΛ Y = ∫⁻ p, Y.indicator (fun _ => 1) p ∂coneΛ by rw [lintegral_indicator m,
        setLIntegral_const,one_mul]]
      refine lintegral_congr fun p => ?_
      rw [show Y = (fun p : Space ι => mom ι p none) ⁻¹' Ioo b.a b.b ∩ _ from rfl]
      simp only [f,g,indicator,mem_inter_iff,mem_preimage,Function.comp_apply]
      split_ifs <;> simp_all only [zero_mul,one_mul] <;> tauto
    rw [e,lambda_mul (f:=f) (g:=g) (Measurable.indicator measurable_const measurableSet_Ioo)
      (fun _ h => indicator_of_notMem (fun u : (_ : ℝ) ∈ Ioo b.a b.b => (b.pos.trans u.1).not_ge h)
          _)
      (Measurable.indicator measurable_const hs), ENNReal.toReal_mul]
    rw [show ∫⁻ p, g p ∂angular ι = angular ι s by unfold g; rw [lintegral_indicator hs,
      setLIntegral_const,one_mul]]
    rfl
  have : b.mu = γ := by
    simpa [Frame.mass_slab] using integral _ MeasurableSet.univ
  rw [this]
  exact integral j hj

open scoped Classical in
lemma mass : (frame a).mass (scope a k b) ≤ k.mass * b.mu := by
  rw [mul_comm, Sector.mass, ← slice a b k k.compact.measurableSet]
  apply measureReal_mono
  · intro x hx
    exact ⟨hx.1, (Sector.cone_iff (b.pos.trans hx.1.1)).mp (interior_subset hx.2)⟩
  · exact ((measure_mono inter_subset_left).trans_lt
      (by rw [Frame.measure_slab]; exact ENNReal.ofReal_lt_top)).ne

end Earshot

end OAI.NumberTheory.EllipticRank.Casting
