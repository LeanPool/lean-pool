/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Contact.Prefixes
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Strict minimizing prefixes, their replacement along near-optimal routes,
and the obstruction to meeting a vertical ray at a regular center. -/

public section

open scoped ENNReal NNReal
open SimpleGraph

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem powTransfer_famMin_le_termCost (n : ℕ) (ω : Config 1)
    {I : Finset ℤ} (G f : ℤ → ℝ) {k : ℤ} (hk : k ∈ I) :
    famMin n ω I G f ≤ (G k : EReal) + termCost n ω f (vtx 0 k) := by
  have h : famArrival n ω I G (vtx 0 k) ≤ (G k : EReal) := by
    simpa only [stripTime_self, EReal.coe_ennreal_zero, add_zero] using
      famArrival_le_offer (n : ℤ) ω G hk (vtx 0 k)
  exact (famMin_le_famArrival_add_termCost (n : ℤ) ω I G f (vtx 0 k)
    (h.trans_lt (EReal.coe_lt_top _))).trans (add_le_add_left h _)

theorem powTransfer_nearTerminal {n : ℕ} {ω : Config 1} {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ}
    {lag : ℝ} (move : Bool) {k y : ℤ} (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y))
    (hk : k ∈ (if move then I else J)) (hγ : IsStripWalk 0 n γ)
    (hcost : (((if move then g₁ k else g₂ k + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3) :
    PowNearTerminal n ω f k y γ 3 := by
  classical
  let G := fun i => if move then g₁ i else g₂ i + lag
  have hU : (powCompetition n I J g₁ g₂ f).U ω lag ≤
      (G k : EReal) + termCost n ω f (vtx 0 k) := by
    refine le_trans ?_ (powTransfer_famMin_le_termCost n ω G f hk)
    cases move
    · exact min_le_right _ _
    · exact min_le_left _ _
  refine ⟨hγ, (EReal.addLECancellable_coe (G k)).add_le_add_iff_left.mp ?_⟩
  rw [← add_assoc, ← EReal.coe_add]
  exact (by simpa only [G, add_assoc, EReal.coe_add] using hcost :
    (G k : EReal) + ((walkCost ω γ : ℝ) + f y : ℝ) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3).trans (add_le_add_left hU _)

private theorem powTransfer_stripTime_le_real_cost {n : ℕ} {u v : Vertex 1}
    (ω : Config 1) (γ : (latticeGraph 1).Walk u v) (hγ : IsStripWalk 0 n γ) :
    (stripTime 0 n ω u v : EReal) ≤ ((walkCost ω γ : ℝ) : EReal) := by
  rw [← EReal.coe_nnreal_eq_coe_real]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost 0 n ω γ hγ)

theorem powTransfer_strict_prefix {n : ℕ} (ω : Config 1)
    (C : StripCompetition) (hCN : C.N = n) (lag : ℝ) (move : Bool)
    (hne : (if move then C.I₁ else C.I₂).Nonempty) {x : Vertex 1} (hx : InStrip 0 n x)
    (hstrict : if move then C.A₁ ω x < C.A₂ ω lag x else C.A₂ ω lag x < C.A₁ ω x)
    (hgeo : ∀ u v : Vertex 1, InStrip 0 n u → InStrip 0 n v →
      ∃ γ : (latticeGraph 1).Walk u v, IsStripWalk 0 n γ ∧
        (walkCost ω γ : ℝ≥0∞) = stripTime 0 n ω u v) :
    let G := fun k => if move then C.G₁ k else C.G₂ k + lag
    ∃ k ∈ (if move then C.I₁ else C.I₂), ∃ p : (latticeGraph 1).Walk (vtx 0 k) x,
      IsStripWalk 0 n p ∧
      ((G k + (walkCost ω p : ℝ) : ℝ) : EReal) = C.D ω lag x ∧
      (if move then (G k : EReal) < C.A₂ ω lag (vtx 0 k)
        else (G k : EReal) < C.A₁ ω (vtx 0 k)) ∧
      ∀ z ∈ p.support, if move then C.A₁ ω z < C.A₂ ω lag z
        else C.A₂ ω lag z < C.A₁ ω z := by
  classical
  dsimp only
  let I := if move then C.I₁ else C.I₂
  let G := fun k => if move then C.G₁ k else C.G₂ k + lag
  have hA (z : Vertex 1) : famArrival n ω I G z =
      if move then C.A₁ ω z else C.A₂ ω lag z := by
    cases move <;> simp only [I, G, Bool.false_eq_true, ite_false,
      ite_true, StripCompetition.A₁, StripCompetition.A₂, hCN]
  obtain ⟨k, hk, hmin⟩ := exists_famArrival_eq_offer (n : ℤ) ω hne G x
  obtain ⟨p, hp, hcost⟩ := hgeo _ _ (crude_inStrip_vtx_left (by omega) k) hx
  have hval : (G k : EReal) + (walkCost ω p : ℝ≥0∞) =
      famArrival n ω I G x := by rw [hmin, hcost]
  have hstart : (G k : EReal) ≤ famArrival n ω I G (vtx 0 k) := by
    have hh := famArrival_le_add (n : ℤ) ω I G (vtx 0 k) x
    rw [← hval, ← hcost, ← EReal.coe_ennreal_toReal ENNReal.coe_ne_top] at hh
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp hh
  have hval' : ((G k + (walkCost ω p : ℝ) : ℝ) : EReal) = C.D ω lag x := by
    rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real, hval, hA, StripCompetition.D]
    cases move
    · exact (min_eq_right (show C.A₂ ω lag x < C.A₁ ω x from hstrict).le).symm
    · exact (min_eq_left (show C.A₁ ω x < C.A₂ ω lag x from hstrict).le).symm
  have hs : ∀ z ∈ p.support, if move then C.A₁ ω z < C.A₂ ω lag z
      else C.A₂ ω lag z < C.A₁ ω z := by
    intro z hz
    rw [hA] at hval
    have hpC : IsStripWalk 0 C.N p := hCN ▸ hp
    cases move
    · exact C.A₂_lt_A₁_of_mem_support ω lag hk p hpC hval hstrict hz
    · exact C.A₁_lt_A₂_of_mem_support ω lag hk p hpC hval hstrict hz
  refine ⟨k, hk, p, hp, hval', ?_, hs⟩
  rw [hA] at hstart
  have hs' := hs _ p.start_mem_support
  cases move
  · exact hstart.trans_lt hs'
  · exact hstart.trans_lt hs'

theorem powTransfer_competition_le_route {n : ℕ} (ω : Config 1)
    {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} (lag : ℝ) (move : Bool) {i y : ℤ}
    (hi : i ∈ (if move then I else J))
    (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (hγ : IsStripWalk 0 n γ)
    {x : Vertex 1} (hx : x ∈ γ.support) :
    (powCompetition n I J g₁ g₂ f).D ω lag x + (powCompetition n I J g₁ g₂ f).V ω x ≤
      (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) := by
  classical
  let C := powCompetition n I J g₁ g₂ f
  let G := fun k => if move then g₁ k else g₂ k + lag
  let pre := γ.takeUntil x hx
  let post := γ.dropUntil x hx
  have hpre : IsStripWalk 0 n pre := fun d hd => hγ d (γ.darts_takeUntil_subset_darts hx hd)
  have hpost : IsStripWalk 0 n post := fun d hd => hγ d (γ.darts_dropUntil_subset_darts hx hd)
  have hD : C.D ω lag x ≤ ((G i + (walkCost ω pre : ℝ) : ℝ) : EReal) := by
    rw [EReal.coe_add]
    refine le_trans ?_ (add_le_add_right (powTransfer_stripTime_le_real_cost ω pre hpre) _)
    refine le_trans ?_ (famArrival_le_offer (n : ℤ) ω G hi x)
    cases move
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hV : C.V ω x ≤ (((walkCost ω post : ℝ) + f y : ℝ) : EReal) :=
    (iInf_le _ y).trans (by
      rw [EReal.coe_add]
      exact add_le_add_left (powTransfer_stripTime_le_real_cost ω post hpost) _)
  have hcost : walkCost ω pre + walkCost ω post = walkCost ω γ := by
    rw [← walkCost_append]
    exact congrArg (walkCost ω) (γ.take_spec hx)
  refine (add_le_add hD hV).trans_eq ?_
  rw [← EReal.coe_add]
  congr 1
  rw [← hcost, NNReal.coe_add]
  dsimp only [G]
  ring

theorem powTransfer_replacePrefix {n : ℕ} (ω : Config 1)
    {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} (lag : ℝ) (move : Bool) {i k y : ℤ}
    (hi : i ∈ (if move then I else J))
    (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (hγ : IsStripWalk 0 n γ)
    {x : Vertex 1} (hx : x ∈ γ.support)
    (p : (latticeGraph 1).Walk (vtx 0 k) x) (hp : IsStripWalk 0 n p)
    (hmin : (((if move then g₁ k else g₂ k + lag) + (walkCost ω p : ℝ) : ℝ) : EReal) =
      (powCompetition n I J g₁ g₂ f).D ω lag x) :
    let q := p.append (γ.dropUntil x hx)
    IsStripWalk 0 n q ∧
    (p.length ≤ q.length ∧ q.getVert p.length = x) ∧
    (((if move then g₁ k else g₂ k + lag) + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤
      (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) := by
  classical
  let C := powCompetition n I J g₁ g₂ f
  let G := fun k => if move then g₁ k else g₂ k + lag
  let pre := γ.takeUntil x hx
  let post := γ.dropUntil x hx
  have hpre : IsStripWalk 0 n pre := fun d hd => hγ d (γ.darts_takeUntil_subset_darts hx hd)
  have hpost : IsStripWalk 0 n post := fun d hd => hγ d (γ.darts_dropUntil_subset_darts hx hd)
  have hD : C.D ω lag x ≤ ((G i + (walkCost ω pre : ℝ) : ℝ) : EReal) := by
    rw [EReal.coe_add]
    refine le_trans ?_ (add_le_add_right (powTransfer_stripTime_le_real_cost ω pre hpre) _)
    refine le_trans ?_ (famArrival_le_offer (n : ℤ) ω G hi x)
    cases move
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hcmp : G k + (walkCost ω p : ℝ) ≤ G i + (walkCost ω pre : ℝ) :=
    EReal.coe_le_coe_iff.mp (hmin.le.trans hD)
  have hcost : walkCost ω pre + walkCost ω post = walkCost ω γ := by
    rw [← walkCost_append]
    exact congrArg (walkCost ω) (γ.take_spec hx)
  refine ⟨hp.append hpost, ⟨by simp only [Walk.length_append, Nat.le_add_right],
    by rw [Walk.getVert_append, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, Walk.getVert_zero]⟩,
      ?_⟩
  apply EReal.coe_le_coe_iff.mpr
  rw [walkCost_append, ← hcost, NNReal.coe_add, NNReal.coe_add]
  change G k + (_ + _) + f y ≤ G i + (_ + _) + f y
  linarith only [hcmp]

theorem powTransfer_forward_excludes {u v : Vertex 1} {γ : (latticeGraph 1).Walk u v}
    {j m : ℕ} (hm : 8 ≤ m) (hfor : PowForwardAt γ j m)
    {z : Vertex 1} (hz : z ∈ γ.support)
    (hcol : |z.1 - (γ.getVert j).1| ≤ 1) (hvert : (m : ℤ) - 1 ≤ |z.2 0 - (γ.getVert j).2 0|) :
    False := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hh := hfor i hi
  have hcol' : |((γ.getVert i).1 : ℝ) - (γ.getVert j).1| ≤ 1 := by exact_mod_cast hcol
  have hvert' : (m : ℝ) - 1 ≤ |((γ.getVert i).2 0 : ℝ) - (γ.getVert j).2 0| := by
    exact_mod_cast hvert
  let d := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
  have hd₁ : |d.fst| ≤ 1 := by
    rcases le_total i j with hij | hji
    · simp only [d, max_eq_right hij, min_eq_left hij]
      change |((γ.getVert j).1 : ℝ) - (γ.getVert i).1| ≤ 1
      rwa [abs_sub_comm]
    · simp only [d, max_eq_left hji, min_eq_right hji]
      exact hcol'
  have hd₂ : (m : ℝ) - 1 ≤ |d.snd 0| := by
    rcases le_total i j with hij | hji
    · simp only [d, max_eq_right hij, min_eq_left hij]
      change (m : ℝ) - 1 ≤ |((γ.getVert j).2 0 : ℝ) - (γ.getVert i).2 0|
      rwa [abs_sub_comm]
    · simp only [d, max_eq_left hji, min_eq_right hji]
      exact hvert'
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hn := hd₂.trans (stripCompare_abs_snd_le_norm d)
  have hf : ‖d‖ / 3 ≤ d.fst := hh (by change (m : ℝ) / 4 ≤ ‖d‖; linarith only [hm', hn])
  linarith only [hd₁, le_abs_self d.fst, hm', hn, hf]

end FPPLattice
