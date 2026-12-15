/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Max

/-! Triangle inequalities and route bounds for arrival and terminal costs. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

private theorem contact_iInf_add_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i + (a : EReal)) = (⨅ i, f i) + (a : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le f i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mp
  refine le_iInf fun i => ?_
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mpr
  exact iInf_le _ i

/-- A family's arrival is bounded above by each of its offered routes. -/
theorem famArrival_le_offer (N : ℤ) (ω : Config 1) {I : Finset ℤ} (G : ℤ → ℝ)
    {i : ℤ} (hi : i ∈ I) (x : Vertex 1) :
    famArrival N ω I G x ≤ (G i : EReal) + (stripTime 0 N ω (vtx 0 i) x : EReal) :=
  iInf₂_le i hi

/-- A nonempty finite family has a minimizing offer, including at unreachable vertices. -/
theorem exists_famArrival_eq_offer (N : ℤ) (ω : Config 1) {I : Finset ℤ} (hI : I.Nonempty)
    (G : ℤ → ℝ) (x : Vertex 1) :
    ∃ i ∈ I, famArrival N ω I G x = (G i : EReal) + (stripTime 0 N ω (vtx 0 i) x : EReal) := by
  obtain ⟨i, hi, hmin⟩ :=
    I.exists_min_image (fun j => (G j : EReal) + (stripTime 0 N ω (vtx 0 j) x : EReal)) hI
  exact ⟨i, hi, le_antisymm (famArrival_le_offer N ω G hi x) (le_iInf₂ hmin)⟩

private theorem famArrival_empty (N : ℤ) (ω : Config 1) (G : ℤ → ℝ) (x : Vertex 1) :
    famArrival N ω ∅ G x = ⊤ := by simp [famArrival]

/-- Every family's arrival is bounded below, including for the empty family. -/
theorem famArrival_ne_bot (N : ℤ) (ω : Config 1) (I : Finset ℤ) (G : ℤ → ℝ)
    (x : Vertex 1) : famArrival N ω I G x ≠ ⊥ := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [famArrival_empty]
    exact top_ne_bot
  obtain ⟨i, _, hi⟩ := exists_famArrival_eq_offer N ω hI G x
  rw [hi]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, (EReal.bot_lt_coe_ennreal _).ne'⟩

/-- A finite family arrival has a minimizing offer with finite passage time. -/
theorem exists_famArrival_eq_offer_of_lt_top (N : ℤ) (ω : Config 1) {I : Finset ℤ}
    (G : ℤ → ℝ) (x : Vertex 1) (hx : famArrival N ω I G x < ⊤) :
    ∃ i ∈ I, stripTime 0 N ω (vtx 0 i) x < ⊤ ∧
      famArrival N ω I G x = (G i : EReal) + (stripTime 0 N ω (vtx 0 i) x : EReal) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [famArrival_empty] at hx
    exact (lt_irrefl _ hx).elim
  obtain ⟨i, hi, heq⟩ := exists_famArrival_eq_offer N ω hI G x
  refine ⟨i, hi, lt_top_iff_ne_top.mpr fun ht => hx.ne ?_, heq⟩
  rw [heq, ht, EReal.coe_ennreal_top, EReal.coe_add_top]

/-- Arrival times satisfy the strip triangle bound, even for disconnected vertices. -/
theorem famArrival_le_add (N : ℤ) (ω : Config 1) (I : Finset ℤ) (G : ℤ → ℝ)
    (x y : Vertex 1) :
    famArrival N ω I G y ≤ famArrival N ω I G x + (stripTime 0 N ω x y : EReal) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [famArrival_empty N ω G x, EReal.top_add_of_ne_bot (EReal.bot_lt_coe_ennreal _).ne']
    exact le_top
  obtain ⟨i, hi, heq⟩ := exists_famArrival_eq_offer N ω hI G x
  calc
    famArrival N ω I G y ≤ (G i : EReal) + (stripTime 0 N ω (vtx 0 i) y : EReal) :=
      famArrival_le_offer N ω G hi y
    _ ≤ (G i : EReal) + ((stripTime 0 N ω (vtx 0 i) x + stripTime 0 N ω x y : ℝ≥0∞) : EReal) :=
      add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_triangle _ _ _ _ _ _)) _
    _ = _ := by rw [heq, EReal.coe_ennreal_add, add_assoc]

/-- Terminal costs satisfy the strip triangle bound when the connecting passage time is finite. -/
theorem termCost_le_add (N : ℤ) (ω : Config 1) (F : ℤ → ℝ) {x y : Vertex 1}
    (hxy : stripTime 0 N ω x y < ⊤) :
    termCost N ω F x ≤ (stripTime 0 N ω x y : EReal) + termCost N ω F y := by
  let r := (stripTime 0 N ω x y).toReal
  have hr : (r : EReal) = (stripTime 0 N ω x y : EReal) :=
    EReal.coe_ennreal_toReal hxy.ne
  unfold termCost
  rw [← hr, add_comm (r : EReal), ← contact_iInf_add_coe]
  refine le_iInf fun j => (iInf_le _ j).trans ?_
  calc
    (stripTime 0 N ω x (vtx N j) : EReal) + (F j : EReal)
        ≤ ((stripTime 0 N ω x y + stripTime 0 N ω y (vtx N j) : ℝ≥0∞) : EReal) +
          (F j : EReal) :=
      add_le_add_left
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_triangle _ _ _ _ _ _)) _
    _ = _ := by rw [EReal.coe_ennreal_add, ← hr, add_assoc, add_comm (r : EReal)]

/-- A finite family arrival can be continued to the terminal face. -/
theorem famMin_le_famArrival_add_termCost (N : ℤ) (ω : Config 1) (I : Finset ℤ)
    (G F : ℤ → ℝ) (x : Vertex 1) (hx : famArrival N ω I G x < ⊤) :
    famMin N ω I G F ≤ famArrival N ω I G x + termCost N ω F x := by
  obtain ⟨i, hi, hd, heq⟩ := exists_famArrival_eq_offer_of_lt_top N ω G x hx
  let a := (G i : ℝ) + (stripTime 0 N ω (vtx 0 i) x).toReal
  have ha : (a : EReal) = famArrival N ω I G x := by
    rw [heq, show a = G i + (stripTime 0 N ω (vtx 0 i) x).toReal from rfl,
      EReal.coe_add, EReal.coe_ennreal_toReal hd.ne]
  unfold termCost
  rw [← ha, add_comm (a : EReal), ← contact_iInf_add_coe]
  refine le_iInf fun j => ?_
  have hroute : famMin N ω I G F ≤
      (G i : EReal) + (stripTime 0 N ω (vtx 0 i) (vtx N j) : EReal) + (F j : EReal) :=
    (iInf₂_le i hi : famMin N ω I G F ≤ _).trans (iInf_le _ j)
  calc
    famMin N ω I G F ≤ _ := hroute
    _ ≤ (G i : EReal) +
          ((stripTime 0 N ω (vtx 0 i) x + stripTime 0 N ω x (vtx N j) : ℝ≥0∞) : EReal) +
          (F j : EReal) :=
      add_le_add_left
        (add_le_add_right
          (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_triangle _ _ _ _ _ _)) _) _
    _ = _ := by
      rw [EReal.coe_ennreal_add, ← add_assoc, ← heq, ← ha, add_assoc, add_comm (a : EReal)]

/-- Adding a common real lag to the offers translates the separate minimum. -/
theorem famMin_add_lag (N : ℤ) (ω : Config 1) (I : Finset ℤ) (G F : ℤ → ℝ) (c : ℝ) :
    famMin N ω I (fun i => G i + c) F = famMin N ω I G F + (c : EReal) := by
  unfold famMin
  simp_rw [← contact_iInf_add_coe]
  refine iInf_congr fun i => iInf_congr fun _ => iInf_congr fun j => ?_
  rw [EReal.coe_add]
  ac_rfl

namespace StripCompetition

variable (K : StripCompetition)

/-- `D + V ≥ U` on the strip (lattice.tex l.232). -/
theorem U_le_D_add_V (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (h₂ : K.I₂.Nonempty) (ω : Config 1)
    (c : ℝ) {x : Vertex 1} (hx : InStrip 0 K.N x) : K.U ω c ≤ K.D ω c x + K.V ω x := by
  have arrival_lt_top {I : Finset ℤ} (hI : I.Nonempty) (G : ℤ → ℝ) :
      famArrival K.N ω I G x < ⊤ := by
    obtain ⟨i, hi⟩ := hI
    refine (famArrival_le_offer K.N ω G hi x).trans_lt (EReal.add_lt_top (EReal.coe_ne_top _) ?_)
    exact EReal.coe_ennreal_eq_top_iff.not.mpr
      (stripTime_lt_top (by simpa only [zero_add] using hN) ω
        (show InStrip 0 K.N (vtx 0 i) from ⟨le_rfl, (by change 0 ≤ K.N; omega)⟩) hx).ne
  unfold D U A₁ A₂ V
  rcases le_total (famArrival K.N ω K.I₁ K.G₁ x)
      (famArrival K.N ω K.I₂ (fun i => K.G₂ i + c) x) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans
      (famMin_le_famArrival_add_termCost _ _ _ _ _ _ (arrival_lt_top h₁ _))
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans
      (famMin_le_famArrival_add_termCost _ _ _ _ _ _ (arrival_lt_top h₂ _))

/-- Lipschitz bounds of `D` and `V` in `d` (lattice.tex l.243). -/
theorem D_le_D_add (ω : Config 1) (c : ℝ) (x y : Vertex 1) :
    K.D ω c y ≤ K.D ω c x + ((stripTime 0 K.N ω x y : ℝ≥0∞) : EReal) := by
  unfold D A₁ A₂
  rcases le_total (famArrival K.N ω K.I₁ K.G₁ x)
      (famArrival K.N ω K.I₂ (fun i => K.G₂ i + c) x) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (famArrival_le_add _ _ _ _ _ _)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (famArrival_le_add _ _ _ _ _ _)

theorem V_le_V_add (hN : 2 ≤ K.N) (ω : Config 1) {x y : Vertex 1} (hx : InStrip 0 K.N x)
    (hy : InStrip 0 K.N y) :
    K.V ω x ≤ ((stripTime 0 K.N ω x y : ℝ≥0∞) : EReal) + K.V ω y :=
  termCost_le_add _ _ _ (stripTime_lt_top (by simpa only [zero_add] using hN) ω hx hy)

end StripCompetition
end FPPLattice
