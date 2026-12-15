/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109GapWitnesses
public import LeanPool.WeightedClockIdentifiability.Headline.C109ExteriorEmbedding

/-! Transfer each literal two-amplitude reading gap to the ambient forest
boundary, and clear its valid determinant denominators there. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109PhysicalReadout C109SubdivisionTransfer C109LocalWitnessLift
open CXS6106n.RationalCertificateClearing
open CXS6106n.Connected43GuardExpressions
open CXS6106n.MatrixObservations CXS6106n.SparseDeterminants
open CXS61.PhysicalResponse

namespace C109ExteriorGapWitness

variable {n N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {src dst : E → Fin (N + 1)}

omit [Fintype E] in
private theorem multiplier_eq (s : Control n ↪ E) (d : Control n → ℝ) :
    C109ExteriorEmbedding.liftMultiplier s (fun e ↦ 1 + d e) =
      fun e ↦ 1 + lift s d e := by
  funext e
  by_cases he : e ∈ Set.range s
  · obtain ⟨i,rfl⟩ := he
    rw [lift_apply,C109ExteriorEmbedding.liftMultiplier_selected _ s.injective]
  have h : ∀ k, s k ≠ e := fun k hk ↦ he ⟨k,hk⟩
  rw [lift_off s d he, C109ExteriorEmbedding.liftMultiplier_unselected _ _ _ h]
  simp

omit [DecidableEq E] in
/-- At a forest-boundary assignment every positive selected setting has
the same normalized law at the sensor as its isolated witness. -/
theorem ambient_readings (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst)
    (f r : Control n → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) :
    ∃ F R : E → ℝ, ∀ d : Control n → ℝ, (∀ i, 0 < 1 + d i) →
      IsUnit (normalized (controlledGenerator src dst F R
        (fun e ↦ 1 + lift p.edge d e))) ∧
      CXS6106n.ConnectedEdgeResponse.reading src dst F R 1 (lift p.edge d) =
        observe (isolated n f r hf hr) d := by
  classical
  obtain ⟨F,R,_,_,_,hu⟩ := C109ExteriorEmbedding.layout_boundary src dst hc p f r hf hr
  refine ⟨F,R,fun d hd ↦ ?_⟩
  have h := (hu (fun i ↦ 1 + d i) hd).2
  rw [multiplier_eq] at h
  refine ⟨h.1,?_⟩
  have hLift : lift (Function.Embedding.refl (Control n)) d = d := by
    funext e
    exact lift_apply (Function.Embedding.refl _) d e
  unfold observe CXS6106n.ConnectedEdgeResponse.reading
  change 1 * _ = 1 * CXS61.PartialStationarity.law
    (rateGenerator (C109SubdivisionGraph.coreTail n) (C109SubdivisionGraph.coreHead n)
      (fun k ↦ (1 + lift (Function.Embedding.refl (Control n)) d k) * f k)
      (fun k ↦ (1 + lift (Function.Embedding.refl (Control n)) d k) * r k)) 0
  rw [hLift,h.2]
  rfl

/-- Use the same increment on the singleton or pair indexed by the gap. -/
def setting (g : C109GenericChart.Gap n) (d : ℝ) : Control n → ℝ :=
  match g with
  | .inl i => singletonIncrement i d
  | .inr ij => pairIncrement ij.val.1 ij.val.2 d

private theorem setting_pos (g : C109GenericChart.Gap n) (d : ℝ) (hd : 0 ≤ d) :
    ∀ i, 0 < 1 + setting g d i := by
  rcases g with a | a <;> intro i <;>
    simp only [setting,singletonIncrement,pairIncrement] <;> split_ifs <;> linarith

/-- The isolated gap witnesses furnish an exact witness at the full topology. -/
theorem witness (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst) (g : C109GenericChart.Gap n) :
    ∃ z : E × Bool → ℝ,
      MvPolynomial.eval z (C109GenericChart.factor p (.inl g)) ≠ 0 := by
  have localWitness : ∃ f r : Control n → ℝ, ∃ (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e),
      let x := isolated n f r hf hr
      response (A x) (B x) (setting g 1) ≠ response (A x) (B x) (setting g 2) := by
    rcases g with i | ⟨⟨i,j⟩,hne⟩
    · obtain ⟨s,a,_,ha,_⟩ := C109GapWitnesses.scope_for_pair i i
      obtain ⟨f,r,hf,hr,_,hn⟩ := C109GapWitnesses.positive_witness s (.inl a)
      have hh := (C109GapWitnesses.gap_iff s _ (.inl a)).mp hn
      exact ⟨f,r,hf,hr,by simpa only [C109GapWitnesses.increments,ha,setting] using hh⟩
    · obtain ⟨s,a,b,ha,hb⟩ := C109GapWitnesses.scope_for_pair i j
      have hne' : a ≠ b := fun h ↦ hne (ha.symm.trans (h ▸ hb))
      let pr : C109GapWitnesses.Probe := .inr ⟨(a,b),hne'⟩
      obtain ⟨f,r,hf,hr,_,hn⟩ := C109GapWitnesses.positive_witness s pr
      have hh := (C109GapWitnesses.gap_iff s _ pr).mp hn
      exact ⟨f,r,hf,hr,by simpa only [pr,C109GapWitnesses.increments,ha,hb,setting] using hh⟩
  obtain ⟨f,r,hf,hr,hgap⟩ := localWitness
  let x := isolated n f r hf hr
  have hpos₁ := setting_pos g 1 (by norm_num)
  have hpos₂ := setting_pos g 2 (by norm_num)
  have hraw : observe x (setting g 1) ≠ observe x (setting g 2) := by
    intro he
    apply hgap
    rw [← observe_response x _ hpos₁,← observe_response x _ hpos₂,he]
  obtain ⟨F,R,hu⟩ := ambient_readings p hc f r hf hr
  have hx₁ := hu (setting g 1) hpos₁
  have hx₂ := hu (setting g 2) hpos₂
  refine ⟨rateAssignment F R,?_⟩
  apply (RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mpr
  have spec :
      (C109GenericChart.gap p g).ValidAt (rateAssignment F R) ∧
      observe x (setting g 1) - observe x (setting g 2) =
        (C109GenericChart.gap p g).evaluate (rateAssignment F R) := by
    rcases g with i | ⟨⟨i,j⟩,hne⟩
    · simp only [setting,C109GenericChart.lift_single] at hx₁ hx₂
      have h := singletonDifference_spec_of_normalized_unit src dst F R (p.edge i) 1 hx₁.1 hx₂.1
      refine ⟨h.1,?_⟩
      simpa only [C109GenericChart.gap, one_mul,hx₁.2,hx₂.2,setting] using h.2
    · simp only [setting,C109GenericChart.lift_pair] at hx₁ hx₂
      have h :=
        pairDifference_spec_of_normalized_unit src dst F R (p.edge i) (p.edge j) 1 hx₁.1 hx₂.1
      refine ⟨h.1,?_⟩
      simpa only [C109GenericChart.gap, one_mul,hx₁.2,hx₂.2,setting] using h.2
  exact ⟨RationalExpression.validAt_safety _ _ spec.1, spec.2 ▸ sub_ne_zero.mpr hraw⟩

end C109ExteriorGapWitness

end
