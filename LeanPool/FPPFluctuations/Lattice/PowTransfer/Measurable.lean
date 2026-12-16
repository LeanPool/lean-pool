/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
import LeanPool.FPPFluctuations.Lattice.PowRare.Weight
import LeanPool.FPPFluctuations.Lattice.PowTest.Certificate
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Joint measurability of the contact charge at a random allowance (power.tex, lines 381–387). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

theorem powTransfer_measurableSet_contact (K : StripCompetition)
    (h : ℝ × Config 1 → ℝ) (hh : Measurable h) (p : Vertex 1) :
    MeasurableSet {z : ℝ × Config 1 | K.IsContact z.2 z.1 (h z) p} := by
  let d (x y : Vertex 1) (z : ℝ × Config 1) := stripTime 0 K.N z.2 x y
  have hd (x y : Vertex 1) : Measurable (d x y) :=
    (measurable_stripTime _ _ _ _).comp measurable_snd
  have ht (x : Vertex 1) : Measurable (fun z : ℝ × Config 1 => K.V z.2 x) := by
    exact Measurable.iInf fun j : ℤ =>
      (hd x (vtx K.N j)).coe_ereal_ennreal.add measurable_const
  have hLag (g : ℝ) : Measurable (fun z : ℝ × Config 1 => ((g + z.1 : ℝ) : EReal)) :=
    (measurable_const.add measurable_fst).coe_real_ereal
  have hA₁ (x : Vertex 1) : Measurable (fun z : ℝ × Config 1 => K.A₁ z.2 x) := by
    exact Measurable.iInf fun i : ℤ => Measurable.iInf_Prop (i ∈ K.I₁) <|
      (measurable_const (a := (K.G₁ i : EReal))).add (hd (vtx 0 i) x).coe_ereal_ennreal
  have hA₂ (x : Vertex 1) : Measurable (fun z : ℝ × Config 1 => K.A₂ z.2 z.1 x) := by
    exact Measurable.iInf fun i : ℤ => Measurable.iInf_Prop (i ∈ K.I₂) <|
      (hLag (K.G₂ i)).add (hd (vtx 0 i) x).coe_ereal_ennreal
  have hU₁ : Measurable (fun z : ℝ × Config 1 => famMin K.N z.2 K.I₁ K.G₁ K.F) := by
    exact Measurable.iInf fun i : ℤ => Measurable.iInf_Prop (i ∈ K.I₁) <|
      Measurable.iInf fun j : ℤ =>
        ((measurable_const (a := (K.G₁ i : EReal))).add
          (hd (vtx 0 i) (vtx K.N j)).coe_ereal_ennreal).add (measurable_const (a :=
            (K.F j : EReal)))
  have hU₂ : Measurable (fun z : ℝ × Config 1 =>
      famMin K.N z.2 K.I₂ (fun i => K.G₂ i + z.1) K.F) := by
    exact Measurable.iInf fun i : ℤ => Measurable.iInf_Prop (i ∈ K.I₂) <|
      Measurable.iInf fun j : ℤ =>
        ((hLag (K.G₂ i)).add (hd (vtx 0 i) (vtx K.N j)).coe_ereal_ennreal).add measurable_const
  have hmD : Measurable (fun z : ℝ × Config 1 => K.D z.2 z.1 p) := (hA₁ p).min (hA₂ p)
  have hmU : Measurable (fun z : ℝ × Config 1 => K.U z.2 z.1) := hU₁.min hU₂
  have h₁ : MeasurableSet {z : ℝ × Config 1 | ∃ x : Vertex 1,
      d p x z ≤ ENNReal.ofReal (h z) ∧ K.A₁ z.2 x < K.A₂ z.2 z.1 x} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_le (hd p x) hh.ennreal_ofReal).inter (measurableSet_lt (hA₁ x) (hA₂ x))
  have h₂ : MeasurableSet {z : ℝ × Config 1 | ∃ x : Vertex 1,
      d p x z ≤ ENNReal.ofReal (h z) ∧ K.A₂ z.2 z.1 x < K.A₁ z.2 x} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_le (hd p x) hh.ennreal_ofReal).inter (measurableSet_lt (hA₂ x) (hA₁ x))
  exact (measurableSet_le (hmD.add (ht p)) (hmU.add hh.coe_real_ereal)).inter (h₁.inter h₂)

theorem powTransfer_measurableSet_regular (μ : PtNorm 1) (n : ℕ) (x : Vertex 1)
    (K : ℕ) (A a l : ℝ) : MeasurableSet {ω | PowRegularFrom μ n x K A a l ω} := by
  rw [show {ω | PowRegularFrom μ n x K A a l ω} =
      ⋂ r : ℕ, {ω | powDyadic r → l ≤ r → PowLocalTest μ n x r K A (powDelta a r) ω} by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, PowRegularFrom]]
  · apply MeasurableSet.iInter
    intro r
    by_cases hr : powDyadic r ∧ l ≤ r
    · simpa only [hr.1, hr.2, true_implies] using
        measurableSet_powLocalTest μ n x r K A (powDelta a r)
    · simp only [← and_imp, hr, false_implies, ofPred_true, MeasurableSet.univ]

theorem powTransfer_measurable_lossCharge (μ : PtNorm 1) (n m K : ℕ) (A a : ℝ)
    (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) (G : Set (Config 1)) (hG : MeasurableSet G) :
    Measurable (fun z : ℝ × Config 1 => powLossCharge μ n m K A a I J g₁ g₂ f G z.1 z.2) := by
  classical
  refine measurable_const.mul (Measurable.tsum fun x => ?_)
  have hh : Measurable (fun z : ℝ × Config 1 => powMoveCharge n m x z.2) :=
    (powRare_measurable_moveCharge n m x).comp measurable_snd
  have hc := powTransfer_measurableSet_contact (powCompetition n I J g₁ g₂ f) _ hh x
  have hreg : MeasurableSet {z : ℝ × Config 1 |
      PowRegularFrom μ n x K A a ((m : ℝ) / 100) z.2} :=
    measurable_snd (powTransfer_measurableSet_regular μ n x K A a ((m : ℝ) / 100))
  exact (hh.ennreal_ofReal.mul ((measurable_const.ite hreg measurable_const).add
    (measurable_const.ite (measurable_snd hG) measurable_const))).ite hc measurable_const

end FPPLattice
