/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Excursion
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks

/-! Clipping a walk at the first and last edges of the support of the decrease. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

theorem approach_clip_to_changed_edges (μ : PtNorm 1) (t : ℝ) {L ρ b : ℕ} {κ y i j : ℤ}
    {ω ω' : Config 1}
    (hout : ∀ e ∉ bandEdges μ t L ρ b κ y 1, ω' e = ω e)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p) :
    reducedCost μ t (deriv (slopeCost μ) t) ω' p =
        reducedCost μ t (deriv (slopeCost μ) t) ω p ∨
    ∃ (x z : Vertex 1) (a : (latticeGraph 1).Walk u x)
      (m : (latticeGraph 1).Walk x z) (r : (latticeGraph 1).Walk z v),
      p = a.append (m.append r) ∧ ¬m.Nil ∧
      x ∈ bandRegion μ t L ρ b κ y 1 ∧ z ∈ bandRegion μ t L ρ b κ y 1 ∧
      IsLayeredWalk L κ (κ + b) m ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω' a =
        reducedCost μ t (deriv (slopeCost μ) t) ω a ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω' r =
        reducedCost μ t (deriv (slopeCost μ) t) ω r := by
  let P (d : (latticeGraph 1).Dart) :=
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandEdges μ t L ρ b κ y 1
  by_cases hex : ∃ d ∈ p.darts, P d
  · right
    obtain ⟨x, w, exw, a, q, hpq, hx, ha⟩ := approach_split_first_dart p P hex
    have haEq := approach_reducedCost_eq_of_no_changed_dart μ t hout a ha
    by_cases hmore : ∃ d ∈ q.darts, P d
    · obtain ⟨s, z, esz, c, r, hq, hz, hr⟩ := approach_split_last_dart q P hmore
      let m : (latticeGraph 1).Walk x z := (c.append (Walk.nil.cons esz)).cons exw
      have hp' : p = a.append (m.append r) := by
        rw [hpq, hq]
        simp only [m, Walk.cons_append]
        rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      have hmOld : IsLayeredWalk L i j m := approach_layered_sublist hp (by
        rw [hp', Walk.darts_append, Walk.darts_append]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
      have hmL : IsLayeredWalk L κ (κ + b) m := by
        refine ⟨fun d hd => ⟨(hmOld.1 d hd).1, ?_, ?_⟩, hmOld.2⟩
        · have hord := hmOld.2
          dsimp only [m] at hord
          rw [List.pairwise_map, Walk.darts_cons, List.pairwise_cons] at hord
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hx.2.1
          · exact hx.2.1.trans (hord.1 _ hd)
        · let e : (latticeGraph 1).Dart := ⟨(s, z), esz⟩
          have hd' : d ∈ ((Walk.cons exw c).darts ++ [e]) := by
            simpa only [m, Walk.darts_cons, Walk.darts_append, Walk.darts_nil, List.cons_append]
              using hd
          rcases List.mem_append.mp hd' with hd'' | hd''
          · have hm' : IsLayeredWalk L i j ((Walk.cons exw c).append (Walk.nil.cons esz)) := hmOld
            exact (approach_dart_layers_ordered hm' hd'' (show e ∈ (Walk.nil.cons esz).darts
              from List.mem_cons_self)).trans_lt hz.2.2.1
          · obtain rfl := List.mem_singleton.mp hd''
            exact hz.2.2.1
      exact ⟨x, z, a, m, r, hp', Walk.not_nil_cons,
        hx.2.2.2 x (Sym2.mem_mk_left _ _), hz.2.2.2 z (Sym2.mem_mk_right _ _),
        hmL, haEq, approach_reducedCost_eq_of_no_changed_dart μ t hout r
          hr⟩
    · let m : (latticeGraph 1).Walk x w := Walk.nil.cons exw
      have hp' : p = a.append (m.append q) := hpq
      have hm : IsLayeredWalk L κ (κ + b) m := by
        refine ⟨?_, ?_⟩
        · intro d hd
          have hd' : d ∈ [⟨(x, w), exw⟩] := hd
          obtain rfl := List.mem_singleton.mp hd'
          exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
        · simp only [m, Walk.darts_cons, Walk.darts_nil, List.map_cons, List.map_nil,
            List.pairwise_singleton]
      exact ⟨x, w, a, m, q, hp', Walk.not_nil_cons,
        hx.2.2.2 x (Sym2.mem_mk_left _ _), hx.2.2.2 w (Sym2.mem_mk_right _ _),
        hm, haEq, approach_reducedCost_eq_of_no_changed_dart μ t hout q
          (fun d hd hh => hmore ⟨d, hd, hh⟩)⟩
  · exact Or.inl (approach_reducedCost_eq_of_no_changed_dart μ t hout p
      (fun d hd hh => hex ⟨d, hd, hh⟩))

end FPPCurvature
