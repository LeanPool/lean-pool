/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity

/-! Real corridor distances and stability of the route criterion under bounded changes. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The passage time on the strip, viewed as a real number. -/
noncomputable def corEraseDist (k N : ℤ) (ω : Config 1) (x y : Vertex 1) : ℝ :=
  (corTime k 0 N ω x y).toReal

theorem corErase_dist_coe {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    {x y : Vertex 1} (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) :
    (corEraseDist k N ω x y : EReal) = (corTime k 0 N ω x y : EReal) :=
  EReal.coe_ennreal_toReal (corTime_lt_top hk (by simpa using hN) ω hx hy).ne

theorem corErase_dist_le_add {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    {ω ξ : Config 1} {x y : Vertex 1} (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y)
    {M : ℝ} (hM : 0 ≤ M)
    (h : corTime k 0 N ξ x y ≤ corTime k 0 N ω x y + ENNReal.ofReal M) :
    corEraseDist k N ξ x y ≤ corEraseDist k N ω x y + M := by
  apply EReal.coe_le_coe_iff.mp
  have hcoe : (ENNReal.ofReal M : EReal) = (M : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hM]
  rw [EReal.coe_add, corErase_dist_coe hk hN ξ hx hy, corErase_dist_coe hk hN ω hx hy,
    ← hcoe, ← EReal.coe_ennreal_add]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr h

theorem corErase_dist_self (k N : ℤ) (ω : Config 1) (x : Vertex 1) :
    corEraseDist k N ω x x = 0 := by
  have ht : corTime k 0 N ω x x = 0 :=
    le_antisymm ((corTimeIn_le_walkCost ω (corWalkIn.nil _ _)).trans_eq (by simp [walkCost])) bot_le
  rw [corEraseDist, ht, ENNReal.toReal_zero]

theorem corErase_arrival_le_offer {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    {I : Finset ℤ} (G : ℤ → ℝ) (c : ℝ) {i : ℤ} (hi : i ∈ I)
    {x : Vertex 1} (hx : corInStrip k 0 N x) :
    corArrival k N (↑I) G c ω x ≤
      ((G i + c + corEraseDist k N ω (corVtx k 0 i) x : ℝ) : EReal) := by
  rw [EReal.coe_add, corErase_dist_coe hk hN ω (cor_contact_inStrip_left (by omega) i) hx]
  exact corArrival_le_offer k N ω G c hi x

theorem corErase_exists_arrival_eq_offer {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    {I : Finset ℤ} (hI : I.Nonempty) (G : ℤ → ℝ) (c : ℝ)
    {x : Vertex 1} (hx : corInStrip k 0 N x) :
    ∃ i ∈ I, corArrival k N (↑I) G c ω x =
      ((G i + c + corEraseDist k N ω (corVtx k 0 i) x : ℝ) : EReal) := by
  obtain ⟨i, hi, he⟩ := exists_corArrival_eq_offer k N ω hI G c x
  refine ⟨i, hi, ?_⟩
  rw [EReal.coe_add, corErase_dist_coe hk hN ω (cor_contact_inStrip_left (by omega) i) hx, he]

private theorem corErase_iInf_add_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i + (a : EReal)) = (⨅ i, f i) + (a : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le f i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mp
  refine le_iInf fun i => ?_
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mpr
  exact iInf_le _ i

private theorem corErase_iInf_le_add {ι : Sort*} {f g : ι → EReal} {a : ℝ}
    (h : ∀ i, f i ≤ g i + (a : EReal)) :
    iInf f ≤ iInf g + (a : EReal) :=
  (iInf_mono h).trans_eq (corErase_iInf_add_coe g a)

private theorem corErase_min_le_add {x y u v : EReal} {a : ℝ}
    (hx : x ≤ u + (a : EReal)) (hy : y ≤ v + (a : EReal)) :
    min x y ≤ min u v + (a : EReal) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hx
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hy

private theorem corErase_arrival_le_add_of_change {k N : ℤ} {ω ξ : Config 1}
    {M : ℝ} (hd : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y →
      (corTime k 0 N ξ x y : EReal) ≤ (corTime k 0 N ω x y : EReal) + (M : EReal))
    (hN : 0 ≤ N) (I : Finset ℤ) (G : ℤ → ℝ) (c : ℝ)
    {x : Vertex 1} (hx : corInStrip k 0 N x) :
    corArrival k N (↑I) G c ξ x ≤ corArrival k N (↑I) G c ω x + (M : EReal) := by
  apply corErase_iInf_le_add
  intro i
  rw [add_assoc]
  exact add_le_add_right (hd _ _ (cor_contact_inStrip_left hN _) hx) _

/-- Every route through a specified vertex changes in either direction by at most
twice the uniform bound on the change of a strip distance. -/
theorem corErase_route_le_add_of_change {k N : ℤ} {ω ξ : Config 1}
    {M : ℝ} (hd : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y →
      (corTime k 0 N ξ x y : EReal) ≤ (corTime k 0 N ω x y : EReal) + (M : EReal))
    (hN : 0 ≤ N) (S T : Finset ℤ) (G H f : ℤ → ℝ) (c : ℝ)
    {x : Vertex 1} (hx : corInStrip k 0 N x) :
    corArrivalMin k N (↑S) (↑T) G H c ξ x + corExit k N f ξ x ≤
      corArrivalMin k N (↑S) (↑T) G H c ω x + corExit k N f ω x + ((2 * M : ℝ) : EReal) := by
  have ha := corErase_min_le_add
    (corErase_arrival_le_add_of_change hd hN S G 0 hx)
    (corErase_arrival_le_add_of_change hd hN T H c hx)
  have he : corExit k N f ξ x ≤ corExit k N f ω x + (M : EReal) := by
    apply corErase_iInf_le_add
    intro j
    rw [add_right_comm]
    exact add_le_add_left (hd _ _ hx (cor_contact_inStrip_right hN j)) _
  have hh := add_le_add ha he
  rw [show (2 * M : ℝ) = M + M by ring, EReal.coe_add]
  exact hh.trans_eq (add_add_add_comm _ _ _ _)

theorem corErase_route_condition_of_change {k N : ℤ} (hN : 0 ≤ N) {ω ξ : Config 1}
    {M : ℝ} (hd : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y →
      (corTime k 0 N ξ x y : EReal) ≤ (corTime k 0 N ω x y : EReal) + (M : EReal))
    (hd' : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y →
      (corTime k 0 N ω x y : EReal) ≤ (corTime k 0 N ξ x y : EReal) + (M : EReal))
    {S T : Finset ℤ} {G H f : ℤ → ℝ} {c h b : ℝ} {p : Vertex 1}
    (hp : corContact k N S T G H f h c ω p) (hb : h + 4 * M ≤ b) :
    corArrivalMin k N (↑S) (↑T) G H c ξ p + corExit k N f ξ p ≤
      corBest k N (↑S) (↑T) G H f c ξ + (b : EReal) := by
  have hu : corBest k N (↑S) (↑T) G H f c ω ≤
      corBest k N (↑S) (↑T) G H f c ξ + ((2 * M : ℝ) : EReal) := by
    exact corErase_iInf_le_add fun x : {x : Vertex 1 // corInStrip k 0 N x} =>
      corErase_route_le_add_of_change hd' hN S T G H f c x.prop
  refine (corErase_route_le_add_of_change hd hN S T G H f c hp.1).trans
    ((add_le_add_left hp.2.1 _).trans ((add_le_add_left (add_le_add_left hu _) _).trans ?_))
  rw [add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr (by linarith)) _

end FPPLattice
