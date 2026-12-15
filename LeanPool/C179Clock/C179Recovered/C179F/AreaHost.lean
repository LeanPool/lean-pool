/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.MeasurableField

/-! # Area Host

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open MeasureTheory MeasureTheory.Measure Set C179 UpperHalfPlane
open scoped UpperHalfPlane
noncomputable section
/-- Indices for upper and lower height factors, their weights, and the phases. -/
abbrev Alphabet := (HC ⊕ HC) ⊕ (HC ⊕ ℕ)
/-- Evaluate the field generators attached to the moving centers and horizontal coordinate. -/
def alphabet (w : Cell → ℍ) (x : ℝ) : Alphabet → ℂ :=
  Sum.elim (Sum.elim (hi w x) (lo w x)) (Sum.elim (weight w) phase)
theorem range_alphabet (w : Cell → ℍ) (x : ℝ) : range (alphabet w x) = samples w x := by
  simp [alphabet,Sum.elim_range,samples,Set.union_assoc]
/-- Construct the upper-half-plane port with the given horizontal coordinate and positive height.
-/
def port (x t : ℝ) (ht : 0 < t) : ℍ := ⟨⟨x,t⟩,ht⟩
/-- The sign-chart and dyadic root inputs for the distances from a port to all centers. -/
def Shell (w : Cell → ℍ) (u : ℍ) : Prop :=
  Nonempty (SignChart (fun k => dist u (w k)) 1) ∧ ∀ r, RootInput (fun k => dist u (w k)) (2^r)
/-- Joint (not iterated) a.e. host statement. An arbitrary law for the source
environment and arbitrary measurable moving centres may be supplied. -/
theorem joint_sites {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (w : Z → Cell → ℍ)
    (wr : ∀ i, Measurable (fun z => (w z i).re)) (wi : ∀ i, Measurable (fun z => (w z i).im)) :
    ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ),
      transverse (w p.1.1) p.1.2 ∧ Transcendental (constants (w p.1.1) p.1.2) (p.2:ℂ) := by
  let V (i : Alphabet) (p : Z × ℝ) := alphabet (w p.1) p.2 i
  have mv (i : Alphabet) : Measurable (V i) := by
    have mk (a b : Z × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b) :
        Measurable (fun p => (⟨a p,b p⟩ : ℂ)) := by
      simp only [Complex.mk_eq_add_mul_I]
      exact (Complex.continuous_ofReal.measurable.comp ha).add
        ((Complex.continuous_ofReal.measurable.comp hb).mul measurable_const)
    rcases i with (a|a)|(a|a)
    · cases a with
      | inl k => exact mk _ _ ((wi k).comp measurable_fst).neg
                    (continuous_abs.measurable.comp (measurable_snd.sub ((wr k).comp
                      measurable_fst)))
      | inr k => exact mk _ _ ((wi k).comp measurable_fst)
                    (continuous_abs.measurable.comp (measurable_snd.sub ((wr k).comp
                      measurable_fst)))
    · cases a with
      | inl k => exact mk _ _ ((wi k).comp measurable_fst).neg
                    (continuous_abs.measurable.comp (measurable_snd.sub ((wr k).comp
                      measurable_fst))).neg
      | inr k => exact mk _ _ ((wi k).comp measurable_fst)
                    (continuous_abs.measurable.comp (measurable_snd.sub ((wr k).comp
                      measurable_fst))).neg
    · cases a with
      | inl k => exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul ((wi
        k).comp measurable_fst))).inv
      | inr k => exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul ((wi
        k).comp measurable_fst))).inv
    · exact measurable_const
  have hg := (ae_prod_iff_ae_ae (μ:=μ.prod (volume : Measure ℝ)) (honest_meas V mv)).mpr
    (Filter.Eventually.of_forall fun p : Z × ℝ => ae_honest (fun i => V i p))
  have mt : MeasurableSet {p : Z × ℝ | transverse (w p.1) p.2} := by
    simp only [transverse,ofPred_and,ofPred_forall]
    apply MeasurableSet.inter
    · apply MeasurableSet.iInter; intro k
      exact (measurableSet_eq_fun measurable_snd ((wr k).comp measurable_fst)).compl
    · apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j
      have h1 : MeasurableSet {p : Z × ℝ | (w p.1 i).re=(w p.1 j).re} := measurableSet_eq_fun ((wr
        i).comp (measurable_fst (β:=ℝ))) ((wr j).comp measurable_fst)
      have h2 : MeasurableSet {p : Z × ℝ | 2*p.2=(w p.1 i).re+(w p.1 j).re} := measurableSet_eq_fun
        ((measurable_const (a:=(2:ℝ))).mul (measurable_snd (α:=Z)))
        (((wr i).comp measurable_fst).add ((wr j).comp measurable_fst))
      convert h1.union h2.compl using 1; ext; simp; tauto
  have tx : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), transverse (w p.1) p.2 :=
    (ae_prod_iff_ae_ae mt).mpr (Filter.Eventually.of_forall fun z => ae_transverse (w z))
  have tt := (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ:=μ.prod (volume : Measure ℝ))
    (ν:=(volume : Measure ℝ))).ae tx
  filter_upwards [hg,tt] with p got hx
  refine ⟨hx,?_⟩
  have H := honest_trans (alphabet (w p.1.1) p.1.2) got
  rwa [range_alphabet] at H
theorem joint_shell {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (w : Z → Cell → ℍ)
    (wr : ∀ i, Measurable (fun z => (w z i).re)) (wi : ∀ i, Measurable (fun z => (w z i).im)) :
    ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ),
      ∀ ht : 0<p.2, Function.Injective (w p.1.1) → Shell (w p.1.1) (port p.1.2 p.2 ht) := by
  filter_upwards [joint_sites μ w wr wi] with p h
  intro ht hw
  exact specialized (port p.1.2 p.2 ht) _ hw h.1 h.2
end
end C179F
