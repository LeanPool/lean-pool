/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Order.Lattice
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours

/-!
# Helpers for `detourCost_law`

The bond with base end `u` and orientation `vertical` is the image of the horizontal bond at the
origin under the grid
automorphism `x ↦ u + x` (horizontal) or `x ↦ u + (-x₂, x₁)` (vertical). It carries the four routes
of the horizontal bond
at the origin onto the four routes of the bond, route by route, so `W_b` is `W_0` evaluated on the
weights read through
the induced injection of edges. Weights that are independent with a common law are invariant in law
under any injection
of the edge set into itself, since their joint law is the infinite product measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-! ### The grid map carrying the origin bond to the bond at `u` -/

/-- The quarter turn when `vertical`, the identity otherwise. -/
def bondTurn (vertical : Bool) : ℤ × ℤ → ℤ × ℤ := cond vertical quarterTurn id

/-- The map `x ↦ u + bondTurn vertical x` carrying the horizontal bond at the origin to the bond of
`u`.
-/
def bondMap (u : ℤ × ℤ) (vertical : Bool) (x : ℤ × ℤ) : ℤ × ℤ := u + bondTurn vertical x

theorem bondMap_injective (u : ℤ × ℤ) (vertical : Bool) : Function.Injective (bondMap u vertical)
  := by
  intro x y h
  cases vertical <;>
    simp only [bondMap, bondTurn, quarterTurn, Bool.cond_true, Bool.cond_false, id, add_right_inj,
      Prod.ext_iff,
      neg_inj] at h ⊢ <;> omega

theorem gridAdj_bondMap (u : ℤ × ℤ) (vertical : Bool) (a b : ℤ × ℤ) :
    grid.Adj (bondMap u vertical a) (bondMap u vertical b) ↔ grid.Adj a b := by
  cases vertical
  · exact gridAdj_add_left u a b
  · exact (gridAdj_add_left u _ _).trans (gridAdj_quarterTurn a b)

/-- `bondMap` as a graph homomorphism of the grid. -/
def bondHom (u : ℤ × ℤ) (vertical : Bool) : grid →g grid :=
  ⟨bondMap u vertical, fun h => (gridAdj_bondMap u vertical _ _).2 h⟩

/-- The injection of the edge set induced by `bondMap`. -/
def edgeMap (u : ℤ × ℤ) (vertical : Bool) : Edge → Edge := (bondHom u vertical).mapEdgeSet

theorem edgeMap_injective (u : ℤ × ℤ) (vertical : Bool) : Function.Injective (edgeMap u vertical) :=
  SimpleGraph.Hom.mapEdgeSet.injective _ (bondMap_injective u vertical)

theorem edgeMap_val (u : ℤ × ℤ) (vertical : Bool) (a b : ℤ × ℤ) (h : grid.Adj a b) :
    (edgeMap u vertical ⟨s(a, b), h⟩).val =
      s(u + bondTurn vertical a, u + bondTurn vertical b) := by
  simp [edgeMap, bondHom, bondMap]

/-! ### Route costs transport along `edgeMap` -/

theorem chainCost_edgeMap (ω : Config) (u : ℤ × ℤ) (vertical : Bool) :
    ∀ (vs ws : List (ℤ × ℤ)) (_hws : ws = vs.map (bondTurn vertical)) (h : vs.IsChain grid.Adj)
      (h' : ws.IsChain grid.Adj),
      chainCost ω u ws h' = chainCost (fun e => ω (edgeMap u vertical e)) 0 vs h := by
  intro vs
  induction vs with
  | nil => intro ws hws h h'; subst hws; rfl
  | cons a vs ih =>
    intro ws hws h h'
    subst hws
    cases vs with
    | nil => rfl
    | cons b vs =>
      simp only [List.map_cons, chainCost]
      refine congrArg₂ (· + ·) (congrArg ω (Subtype.ext ?_)) (ih _ rfl h.of_cons h'.of_cons)
      rw [edgeMap_val]
      simp

theorem routeCost_edgeMap (ω : Config) (u : ℤ × ℤ) (vertical : Bool) (i : Fin 4) :
    routeCost ω u (detourRoute vertical i) =
      routeCost (fun e => ω (edgeMap u vertical e)) 0 (detourRoute false i) := by
  refine chainCost_edgeMap ω u vertical _ _ ?_ _ _
  cases vertical <;> simp [detourRoute, Route.rotate, bondTurn]

/-- `W_b` at `u` is `W_0` read through the injection `edgeMap u vertical`. -/
theorem detourCost_edgeMap (ω : Config) (u : ℤ × ℤ) (vertical : Bool) :
    detourCost ω u vertical = detourCost (fun e => ω (edgeMap u vertical e)) 0 false := by
  exact Finset.inf'_congr _ rfl fun i _ => routeCost_edgeMap ω u vertical i

/-! ### Measurability -/

theorem measurable_chainCost (u : ℤ × ℤ) :
    ∀ (vs : List (ℤ × ℤ)) (h : vs.IsChain grid.Adj), Measurable fun ω : Config => chainCost ω u vs h
  | [], _ => measurable_const
  | [_], _ => measurable_const
  | _ :: b :: vs, h =>
    (measurable_pi_apply _).add (measurable_chainCost u (b :: vs) h.of_cons)

theorem measurable_detourCost (u : ℤ × ℤ) (vertical : Bool) :
    Measurable fun ω : Config => detourCost ω u vertical := by
  have : (fun ω : Config => detourCost ω u vertical) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 4 => fun ω : Config => routeCost ω u (detourRoute vertical i)) := by
    funext ω
    simp [detourCost, Finset.inf'_apply]
  rw [this]
  exact Finset.inf'_induction (p := fun f : Config → ℝ≥0 => Measurable f) Finset.univ_nonempty _
    (fun _ h₁ _ h₂ => h₁.inf h₂) fun i _ => measurable_chainCost u _ _

/-! ### Invariance of independent identically distributed weights under injections -/

theorem map_comp_eq_of_injective (P : Measure Config) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {φ : Edge → Edge} (hφ : Function.Injective φ) :
    P.map (fun (ω : Config) e => ω (φ e)) = P := by
  have hP : P = Measure.infinitePi fun _ : Edge => F := by
    have h := hPF.1.map_fun_eq_infinitePi_map fun e => measurable_pi_apply e
    simp only [(hPF.2 _).map_eq] at h
    simpa using h
  conv_lhs => rw [hP]
  rw [Measure.map_infinitePi_infinitePi_of_inj hφ]
  exact hP.symm

/-- The detour cost `W_b` has the same law at every bond: the statement of `detourCost_law` with the
weaker hypotheses it uses.
-/
theorem map_detourCost_eq (P : Measure Config) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (u : ℤ × ℤ) (vertical : Bool) :
    P.map (fun ω => detourCost ω u vertical) = P.map (fun ω => detourCost ω 0 false) := by
  have hshift : Measurable fun (ω : Config) e => ω (edgeMap u vertical e) :=
    Measurable.of_eval fun e => measurable_pi_apply _
  have h1 : (fun ω : Config => detourCost ω u vertical) =
      (fun ω : Config => detourCost ω 0 false) ∘ fun (ω : Config) e => ω (edgeMap u vertical e) :=
        by
    funext ω
    exact detourCost_edgeMap ω u vertical
  rw [h1, ← Measure.map_map (measurable_detourCost 0 false) hshift,
    map_comp_eq_of_injective P F hPF (edgeMap_injective u vertical)]

end AhlbergHoffman.Strict.Improvement
