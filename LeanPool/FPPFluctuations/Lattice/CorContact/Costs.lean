/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Max

/-! Finite arrivals, triangle inequalities, and the endpoint representation of the best cost. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The infimum of complete routes from one family, written using their two endpoints. -/
noncomputable def corFamilyBest (k N : ℤ) (I : Set ℤ) (G f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) : EReal :=
  ⨅ i : I, ⨅ j : ℤ, ((G i + c : ℝ) : EReal) +
    (corTime k 0 N ω (corVtx k 0 i) (corVtx k N j) : EReal) + (f j : EReal)

private theorem cor_contact_iInf_add_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i + (a : EReal)) = (⨅ i, f i) + (a : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le f i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mp
  refine le_iInf fun i => ?_
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mpr
  exact iInf_le _ i

/-- A family's arrival is bounded above by each of its offered routes. -/
theorem corArrival_le_offer (k N : ℤ) (ω : Config 1) {I : Finset ℤ} (G : ℤ → ℝ) (c : ℝ)
    {i : ℤ} (hi : i ∈ I) (x : Vertex 1) :
    corArrival k N (↑I) G c ω x ≤ ((G i + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 i) x :
      EReal) :=
  iInf_le (fun j : (↑I : Set ℤ) => ((G j + c : ℝ) : EReal) +
    (corTime k 0 N ω (corVtx k 0 j) x : EReal)) ⟨i, hi⟩

/-- A nonempty finite family has a minimizing offer, including at unreachable vertices. -/
theorem exists_corArrival_eq_offer (k N : ℤ) (ω : Config 1) {I : Finset ℤ} (hI : I.Nonempty)
    (G : ℤ → ℝ) (c : ℝ) (x : Vertex 1) :
    ∃ i ∈ I, corArrival k N (↑I) G c ω x = ((G i + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0
      i) x : EReal) := by
  obtain ⟨i, hi, hmin⟩ :=
    I.exists_min_image (fun j => ((G j + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 j) x :
      EReal)) hI
  exact ⟨i, hi, le_antisymm (corArrival_le_offer k N ω G c hi x) (le_iInf fun j =>
    hmin j j.property)⟩

private theorem corArrival_empty (k N : ℤ) (ω : Config 1) (G : ℤ → ℝ) (c : ℝ) (x : Vertex 1) :
    corArrival k N ∅ G c ω x = ⊤ := by simp [corArrival]

/-- A finite family arrival has a minimizing offer with finite passage time. -/
theorem exists_corArrival_eq_offer_of_lt_top (k N : ℤ) (ω : Config 1) {I : Finset ℤ}
    (G : ℤ → ℝ) (c : ℝ) (x : Vertex 1) (hx : corArrival k N (↑I) G c ω x < ⊤) :
    ∃ i ∈ I, corTime k 0 N ω (corVtx k 0 i) x < ⊤ ∧
      corArrival k N (↑I) G c ω x = ((G i + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 i) x :
        EReal) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [Finset.coe_empty, corArrival_empty] at hx
    exact (lt_irrefl _ hx).elim
  obtain ⟨i, hi, heq⟩ := exists_corArrival_eq_offer k N ω hI G c x
  refine ⟨i, hi, lt_top_iff_ne_top.mpr fun ht => hx.ne ?_, heq⟩
  rw [heq, ht, EReal.coe_ennreal_top, EReal.coe_add_top]

/-- Arrival times satisfy the strip triangle bound, even for disconnected vertices. -/
theorem corArrival_le_add (k N : ℤ) (ω : Config 1) (I : Finset ℤ) (G : ℤ → ℝ) (c : ℝ)
    (x y : Vertex 1) :
    corArrival k N (↑I) G c ω y ≤ corArrival k N (↑I) G c ω x + (corTime k 0 N ω x y : EReal) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [Finset.coe_empty, corArrival_empty k N ω G c x, EReal.top_add_of_ne_bot
    (EReal.bot_lt_coe_ennreal _).ne']
    exact le_top
  obtain ⟨i, hi, heq⟩ := exists_corArrival_eq_offer k N ω hI G c x
  calc
    corArrival k N (↑I) G c ω y ≤ ((G i + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 i) y :
      EReal) :=
      corArrival_le_offer k N ω G c hi y
    _ ≤ ((G i + c : ℝ) : EReal) + ((corTime k 0 N ω (corVtx k 0 i) x + corTime k 0 N ω x y : ℝ≥0∞)
      : EReal) :=
      add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_triangle (corStripEdges
        k 0 N) ω _ _ _)) _
    _ = _ := by rw [heq, EReal.coe_ennreal_add, add_assoc]

/-- Terminal costs satisfy the strip triangle bound when the connecting passage time is finite. -/
theorem corExit_le_add (k N : ℤ) (ω : Config 1) (F : ℤ → ℝ) {x y : Vertex 1}
    (hxy : corTime k 0 N ω x y < ⊤) :
    corExit k N F ω x ≤ (corTime k 0 N ω x y : EReal) + corExit k N F ω y := by
  let r := (corTime k 0 N ω x y).toReal
  have hr : (r : EReal) = (corTime k 0 N ω x y : EReal) :=
    EReal.coe_ennreal_toReal hxy.ne
  unfold corExit
  rw [← hr, add_comm (r : EReal), ← cor_contact_iInf_add_coe]
  refine le_iInf fun j => (iInf_le _ j).trans ?_
  calc
    (corTime k 0 N ω x (corVtx k N j) : EReal) + (F j : EReal)
        ≤ ((corTime k 0 N ω x y + corTime k 0 N ω y (corVtx k N j) : ℝ≥0∞) : EReal) +
          (F j : EReal) :=
      add_le_add_left
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_triangle (corStripEdges k 0 N) ω _ _
          _)) _
    _ = _ := by rw [EReal.coe_ennreal_add, ← hr, add_assoc, add_comm (r : EReal)]

/-- A finite family arrival can be continued to the terminal face. -/
theorem corFamilyBest_le_corArrival_add_corExit (k N : ℤ) (ω : Config 1) (I : Finset ℤ)
    (G F : ℤ → ℝ) (c : ℝ) (x : Vertex 1) (hx : corArrival k N (↑I) G c ω x < ⊤) :
    corFamilyBest k N (↑I) G F c ω ≤ corArrival k N (↑I) G c ω x + corExit k N F ω x := by
  obtain ⟨i, hi, hd, heq⟩ := exists_corArrival_eq_offer_of_lt_top k N ω G c x hx
  let a := (G i + c) + (corTime k 0 N ω (corVtx k 0 i) x).toReal
  have ha : (a : EReal) = corArrival k N (↑I) G c ω x := by
    rw [heq, show a = (G i + c) + (corTime k 0 N ω (corVtx k 0 i) x).toReal from rfl,
      EReal.coe_add, EReal.coe_ennreal_toReal hd.ne]
  unfold corExit
  rw [← ha, add_comm (a : EReal), ← cor_contact_iInf_add_coe]
  refine le_iInf fun j => ?_
  have hroute : corFamilyBest k N (↑I) G F c ω ≤
      ((G i + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 i) (corVtx k N j) : EReal) + (F j :
        EReal) :=
    (iInf_le _ (⟨i, hi⟩ : (↑I : Set ℤ)) : corFamilyBest k N (↑I) G F c ω ≤ _).trans (iInf_le _ j)
  calc
    corFamilyBest k N (↑I) G F c ω ≤ _ := hroute
    _ ≤ ((G i + c : ℝ) : EReal) +
          ((corTime k 0 N ω (corVtx k 0 i) x + corTime k 0 N ω x (corVtx k N j) : ℝ≥0∞) : EReal) +
          (F j : EReal) :=
      add_le_add_left
        (add_le_add_right
          (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_triangle (corStripEdges k 0 N) ω _ _
            _)) _) _
    _ = _ := by
      rw [EReal.coe_ennreal_add, ← add_assoc, ← heq, ← ha, add_assoc, add_comm (a : EReal)]

/-- Adding a common real lag to the offers translates the separate minimum. -/
theorem corFamilyBest_add_lag (k N : ℤ) (ω : Config 1) (I : Finset ℤ) (G F : ℤ → ℝ) (c : ℝ) :
    corFamilyBest k N (↑I) G F c ω = corFamilyBest k N (↑I) G F 0 ω + (c : EReal) := by
  unfold corFamilyBest
  simp_rw [← cor_contact_iInf_add_coe]
  refine iInf_congr fun i => iInf_congr fun j => ?_
  rw [add_zero, EReal.coe_add]
  ac_rfl


theorem corOrderedOffers_nonempty {S T : Finset ℤ} {G H : ℤ → ℝ} {v : ℝ}
    (h : corOrderedOffers S T G H v) : S.Nonempty ∧ T.Nonempty := by
  rcases h with ⟨i, j, hij, rfl, rfl, _⟩ | ⟨i, j, _, rfl, rfl⟩
  · have hi : (Finset.Icc i j).Nonempty := ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
    exact ⟨hi, hi⟩
  · exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩

theorem corArrivalMin_le_add (k N : ℤ) (S T : Finset ℤ) (G H : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x y : Vertex 1) :
    corArrivalMin k N (↑S) (↑T) G H c ω y ≤
      corArrivalMin k N (↑S) (↑T) G H c ω x + (corTime k 0 N ω x y : EReal) := by
  unfold corArrivalMin
  rcases le_total (corArrival k N (↑S) G 0 ω x) (corArrival k N (↑T) H c ω x) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (corArrival_le_add k N ω S G 0 x y)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (corArrival_le_add k N ω T H c x y)

theorem corFamilyBest_empty (k N : ℤ) (G f : ℤ → ℝ) (c : ℝ) (ω : Config 1) :
    corFamilyBest k N ∅ G f c ω = ⊤ := by simp [corFamilyBest]

private theorem corFamilyBest_le_arrival_add_exit (k N : ℤ) (ω : Config 1)
    (I : Finset ℤ) (G f : ℤ → ℝ) (c : ℝ) (x : Vertex 1)
    (hx : corExit k N f ω x ≠ ⊥) :
    corFamilyBest k N (↑I) G f c ω ≤
      corArrival k N (↑I) G c ω x + corExit k N f ω x := by
  by_cases ha : corArrival k N (↑I) G c ω x = ⊤
  · rw [ha, EReal.top_add_of_ne_bot hx]
    exact le_top
  · exact corFamilyBest_le_corArrival_add_corExit k N ω I G f c x (lt_top_iff_ne_top.mpr ha)

theorem corBest_eq_min_familyBest (k N : ℤ) (hN : 0 ≤ N) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (c : ℝ) (ω : Config 1)
    (hExit : ∀ x : Vertex 1, corInStrip k 0 N x → corExit k N f ω x ≠ ⊥) :
    corBest k N (↑S) (↑T) G H f c ω =
      min (corFamilyBest k N (↑S) G f 0 ω) (corFamilyBest k N (↑T) H f c ω) := by
  apply le_antisymm
  · have htest (i : ℤ) (g : ℝ)
        (hi : corArrivalMin k N (↑S) (↑T) G H c ω (corVtx k 0 i) ≤ (g : EReal)) (j : ℤ) :
        corBest k N (↑S) (↑T) G H f c ω ≤ (g : EReal) +
          (corTime k 0 N ω (corVtx k 0 i) (corVtx k N j) : EReal) + (f j : EReal) := by
      have hs : corInStrip k 0 N (corVtx k 0 i) := by
        simpa only [corInStrip, corColumn_corVtx, true_and, le_refl] using hN
      refine (iInf_le _ (⟨_, hs⟩ : {x : Vertex 1 // corInStrip k 0 N x})).trans ?_
      rw [add_assoc]
      exact add_le_add hi (iInf_le _ j)
    have hself (i : ℤ) : corTime k 0 N ω (corVtx k 0 i) (corVtx k 0 i) = 0 :=
      le_antisymm ((corTimeIn_le_walkCost ω (corWalkIn.nil _ _)).trans_eq (by simp [walkCost]))
        bot_le
    refine le_min (le_iInf fun i => le_iInf fun j => htest i (G i + 0) ?_ j)
      (le_iInf fun i => le_iInf fun j => htest i (H i + c) ?_ j)
    · exact (min_le_left _ _).trans ((corArrival_le_offer k N ω G 0 i.property _).trans_eq
        (by rw [hself, EReal.coe_ennreal_zero, add_zero]))
    · exact (min_le_right _ _).trans ((corArrival_le_offer k N ω H c i.property _).trans_eq
        (by rw [hself, EReal.coe_ennreal_zero, add_zero]))
  · refine le_iInf fun x => ?_
    have he := hExit x x.property
    change _ ≤ min (corArrival k N (↑S) G 0 ω x) (corArrival k N (↑T) H c ω x) +
      corExit k N f ω x
    rcases le_total (corArrival k N (↑S) G 0 ω x) (corArrival k N (↑T) H c ω x) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (corFamilyBest_le_arrival_add_exit k N ω S G f 0 x he)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (corFamilyBest_le_arrival_add_exit k N ω T H f c x he)

theorem exists_corFamilyBest_eq_route {k N : ℤ} (ω : Config 1) {I : Finset ℤ}
    (hI : I.Nonempty) (G f : ℤ → ℝ) (c : ℝ)
    (hExit : ∀ i ∈ I, ∃ (j : ℤ) (γ : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
      γ.IsPath ∧ corWalkIn (corStripEdges k 0 N) γ ∧
        corExit k N f ω (corVtx k 0 i) = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) :
    ∃ i ∈ I, ∃ (j : ℤ) (γ : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
      γ.IsPath ∧ corWalkIn (corStripEdges k 0 N) γ ∧
        corFamilyBest k N (↑I) G f c ω =
          (((G i + c) + (walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  let V (i : ℤ) := (G i + c) + (corExit k N f ω (corVtx k 0 i)).toReal
  obtain ⟨i, hi, hmin⟩ := I.exists_min_image V hI
  obtain ⟨j, γ, hp, hs, he⟩ := hExit i hi
  have hcoll (t : (↑I : Set ℤ)) :
      (⨅ l : ℤ, ((G t + c : ℝ) : EReal) +
        (corTime k 0 N ω (corVtx k 0 t) (corVtx k N l) : EReal) + (f l : EReal)) =
        (V t : EReal) := by
    obtain ⟨_, _, _, _, hδ⟩ := hExit t t.property
    simp only [add_assoc]
    simp_rw [add_comm (((G t + c : ℝ) : EReal)), cor_contact_iInf_add_coe]
    rw [add_comm]
    change ((G t + c : ℝ) : EReal) + corExit k N f ω (corVtx k 0 t) = (V t : EReal)
    dsimp only [V]
    rw [hδ, EReal.toReal_coe, ← EReal.coe_add]
  have hval : corFamilyBest k N (↑I) G f c ω = (V i : EReal) := by
    refine le_antisymm ((iInf_le _ (⟨i, hi⟩ : (↑I : Set ℤ))).trans (hcoll ⟨i, hi⟩).le) ?_
    refine le_iInf fun t => ?_
    rw [hcoll]
    exact EReal.coe_le_coe_iff.mpr (hmin t t.property)
  refine ⟨i, hi, j, γ, hp, hs, ?_⟩
  simpa only [V, he, EReal.toReal_coe, ← add_assoc] using hval

end FPPLattice
