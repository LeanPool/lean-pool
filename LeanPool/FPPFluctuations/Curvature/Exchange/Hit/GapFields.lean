/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The portions between marked row segments read the field carrying the pasted shell tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Agreement on every dart gives equality of the reduced costs of the walk. -/
theorem hit_reducedCost_eq_on_darts (μ : PtNorm 1) (t : ℝ) (ω ω' : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (heq : ∀ a ∈ p.darts, ω ⟨a.edge, a.edge_mem⟩ = ω' ⟨a.edge, a.edge_mem⟩) :
    reducedCost μ t (deriv (slopeCost μ) t) ω p =
      reducedCost μ t (deriv (slopeCost μ) t) ω' p := by
  unfold reducedCost
  congr 2
  apply CurvatureVariance.Infra.FPP.walkCost_congr
  intro x hx
  rw [Walk.edges_eq_map_darts, List.mem_map] at hx
  obtain ⟨a, ha, he⟩ := hx
  have he' : (⟨a.edge, a.edge_mem⟩ : Edge 1) = x := Subtype.ext he
  exact he' ▸ heq a ha

/-- A box-free ordinary piece outside the option layer has the same cost as in the field
obtained by pasting the completed field on the hole layers into the old assignment. -/
theorem hit_gap_cost_eq_shell_field {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hL : 1 ≤ k ^ 19) (hh : h ≤ 1) {s : ℤ} (hs : h * r = (s : ℝ) * (k ^ 19 : ℕ))
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hno : ∀ i, ¬ VisitsBox (k ^ 19) (box i) p)
    (haway : ∀ a ∈ p.darts, ¬ IsJoiningVertical (k ^ 19) ⟨a.edge, a.edge_mem⟩ ∧
      layerOf (k ^ 19) ⟨a.edge, a.edge_mem⟩ ≠ (pairSite o ō e).1)
    (κ : OptionKind) :
    let L := k ^ 19
    let d := respShift μ k t
    let oe := pairSite o ō e
    let A := siteShift L d o ō
    let X := siteVertex L d o
    let C := scaledBox t r (scaleW μ r t) 1 D X
    let H := scaledBox t r (scaleW μ r t) h D X
    let ω := assignment C A e f (completion H A z' ζ)
    let old := assignment C A e f z
    let fields : Config 1 := fun x => if layerOf L x = oe.1
      then κ.field L t d oe.1 (primaryField ω) (auxField ω) x
      else if (oe.1 : ℤ) - s ≤ layerOf L x ∧ layerOf L x < oe.1 + s
        then primaryField ω x else primaryField old x
    reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) p =
      reducedCost μ t (deriv (slopeCost μ) t) fields p := by
  dsimp only
  apply hit_reducedCost_eq_on_darts
  intro a ha
  obtain ⟨hjoin, hne⟩ := haway a ha
  rw [ite_eq_right hne]
  split
  · rfl
  · rename_i hband
    exact (hit_primary_eq_of_no_box hF p hno a ha).trans
      (hit_assignment_eq_off_hole_layers t r (scaleW μ r t) h D (k ^ 19) (respShift μ k t) o ō
        e f z ζ hL (Nat.cast_nonneg r) hh (s := s) hs
        (WeightKind.primary, ⟨a.edge, a.edge_mem⟩) hjoin hband)

/-- The middle walk already reads the central layer of the field with the option modification. -/
theorem hit_mid_cost_eq_shell_field (μ : PtNorm 1) (t : ℝ) (L d : ℕ) {i : ℤ}
    (κ : OptionKind) (ω aux fallback : Config 1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i (i + 1) p) :
    reducedCost μ t (deriv (slopeCost μ) t) (κ.field L t d i ω aux) p =
    reducedCost μ t (deriv (slopeCost μ) t)
      (fun x => if layerOf L x = i then κ.field L t d i ω aux x else fallback x) p := by
  apply hit_reducedCost_eq_on_darts
  intro a ha
  obtain ⟨_, hlo, hhi⟩ := hp.1 a ha
  exact (ite_eq_left (show layerOf L ⟨a.edge, a.edge_mem⟩ = i by omega)).symm

end FPPCurvature
