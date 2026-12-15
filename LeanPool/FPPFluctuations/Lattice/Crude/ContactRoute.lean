/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Joint measurability of contacts and a route through each contact center. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

namespace StripCompetition

variable (K : StripCompetition)

theorem crude_measurableSet_isContact (h : ℝ) (p : Vertex 1) :
    MeasurableSet {z : ℝ × Config 1 | K.IsContact z.2 z.1 h p} := by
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
      d p x z ≤ ENNReal.ofReal h ∧ K.A₁ z.2 x < K.A₂ z.2 z.1 x} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_le (hd p x) measurable_const).inter (measurableSet_lt (hA₁ x) (hA₂ x))
  have h₂ : MeasurableSet {z : ℝ × Config 1 | ∃ x : Vertex 1,
      d p x z ≤ ENNReal.ofReal h ∧ K.A₂ z.2 z.1 x < K.A₁ z.2 x} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_le (hd p x) measurable_const).inter (measurableSet_lt (hA₂ x) (hA₁ x))
  exact (measurableSet_le (hmD.add (ht p)) (hmU.add measurable_const)).inter (h₁.inter h₂)

private theorem crude_contact_center {ω : Config 1} {c h : ℝ} {p : Vertex 1}
    (hp : K.IsContact ω c h p) : InStrip 0 K.N p := by
  by_contra hp'
  obtain ⟨_, ⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩ := hp
  have same {z : Vertex 1} (hz : stripTime 0 K.N ω p z ≤ ENNReal.ofReal h) : p = z := by
    by_contra hn
    rw [stripTime_eq_top_of_not_inStrip _ _ _ hn (fun h => hp' h.1)] at hz
    exact ENNReal.ofReal_lt_top.not_ge hz
  rw [← same hx] at h₁
  rw [← same hy] at h₂
  exact h₁.not_gt h₂

theorem crude_contact_route (hN : 2 ≤ K.N) (ω : Config 1) {c h : ℝ} (hh : 0 ≤ h)
    {p : Vertex 1} (hp : K.IsContact ω c h p)
    (hg : ∀ u v : Vertex 1, InStrip 0 K.N u → InStrip 0 K.N v →
      ∃ γ : (latticeGraph 1).Walk u v, IsStripWalk 0 K.N γ ∧ γ.IsPath ∧
        (walkCost ω γ : ℝ≥0∞) = stripTime 0 K.N ω u v)
    (ht : ∀ u : Vertex 1, InStrip 0 K.N u → ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk u (vtx K.N j),
      IsStripWalk 0 K.N γ ∧ γ.IsPath ∧
        termCost K.N ω K.F u = (((walkCost ω γ : ℝ) + K.F j : ℝ) : EReal)) :
    ∃ i ∈ K.I₁, ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx K.N j),
      IsStripWalk 0 K.N γ ∧ p ∈ γ.support ∧
        (((walkCost ω γ : ℝ) + K.F j : ℝ) : EReal) ≤
          termCost K.N ω K.F (vtx 0 i) + ((3 * h : ℝ) : EReal) := by
  have hp' := K.crude_contact_center hp
  obtain ⟨hnear, ⟨x, hd, hx⟩, _⟩ := hp
  have hx' : InStrip 0 K.N x := by
    by_cases h : p = x
    · exact h ▸ hp'
    · by_contra hx'
      rw [stripTime_eq_top_of_not_inStrip _ _ _ h (fun H => hx' H.2)] at hd
      exact ENNReal.ofReal_lt_top.not_ge hd
  obtain ⟨i, hi, _, hA⟩ := exists_famArrival_eq_offer_of_lt_top K.N ω K.G₁ x (hx.trans_le le_top)
  have hi' := crude_inStrip_vtx_left (by omega : 0 ≤ K.N) i
  obtain ⟨α, hsα, _, hα⟩ := hg _ _ hi' hx'
  obtain ⟨β, hsβ, _, hβ⟩ := hg _ _ hx' hp'
  obtain ⟨j, δ, hsδ, _, hδ⟩ := ht p hp'
  obtain ⟨k, η, hsη, _, hη⟩ := ht (vtx 0 i) hi'
  let γ := (α.append β).append δ
  have hpγ : p ∈ γ.support := by
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr δ.start_mem_support)
  refine ⟨i, hi, j, γ, (hsα.append hsβ).append hsδ, hpγ, ?_⟩
  have hd' : (stripTime 0 K.N ω p x : EReal) ≤ (h : EReal) := by
    simpa only [EReal.coe_ennreal_ofReal, max_eq_left hh] using
      EReal.coe_ennreal_strictMono.monotone hd
  have hβr : (((walkCost ω β : ℝ)) : EReal) ≤ (h : EReal) := by
    rw [← EReal.coe_nnreal_eq_coe_real, hβ, stripTime_symm]
    exact hd'
  have hD := (K.D_le_D_add ω c p x).trans (add_le_add_right hd' _)
  rw [show K.D ω c x = K.A₁ ω x from min_eq_left hx.le] at hD
  change K.A₁ ω x = _ at hA
  rw [← hα, EReal.coe_nnreal_eq_coe_real] at hA
  have htest : K.U ω c ≤ (K.G₁ i : EReal) + termCost K.N ω K.F (vtx 0 i) := by
    refine (min_le_left _ _).trans ((iInf₂_le i hi).trans ((iInf_le _ k).trans ?_))
    rw [hη, EReal.coe_add, ← add_assoc, ← EReal.coe_nnreal_eq_coe_real]
    exact add_le_add_left (add_le_add_right
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ _ _ hsη)) _) _
  have hroute : (K.G₁ i : EReal) + (((walkCost ω γ : ℝ) + K.F j : ℝ) : EReal) ≤
      (K.G₁ i : EReal) + termCost K.N ω K.F (vtx 0 i) + ((3 * h : ℝ) : EReal) := by
    calc
      _ = K.A₁ ω x + (((walkCost ω β : ℝ)) : EReal) + K.V ω p := by
        rw [hA, show K.V ω p = _ from hδ]
        simp only [γ, walkCost_append, NNReal.coe_add, EReal.coe_add]
        ac_rfl
      _ ≤ (K.D ω c p + (h : EReal)) + (h : EReal) + K.V ω p :=
        add_le_add_left (add_le_add hD hβr) _
      _ = K.D ω c p + K.V ω p + ((h : EReal) + (h : EReal)) := by ac_rfl
      _ ≤ (K.U ω c + (h : EReal)) + ((h : EReal) + (h : EReal)) :=
        add_le_add_left hnear _
      _ = K.U ω c + ((3 * h : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add, ← EReal.coe_add]
        congr 2
        ring
      _ ≤ _ := add_le_add_left htest _
  rw [hη, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hroute
  rw [hη, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [hroute]

end StripCompetition
end FPPLattice
