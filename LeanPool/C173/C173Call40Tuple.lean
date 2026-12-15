/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call17WickSlots

/-! # The occurrence tuples and finite contraction choices of C173 Eq. (25) -/

@[expose] public section
namespace C173.Call40
open Lean.Grind

/-- The two endpoint quartics, the bulk transformed quartic, the bulk trace
quadratic, and the bulk sextic of the literal action. -/
inductive VertexKind
  | endpointZero | endpointHorizon | force | trace | sextic
deriving DecidableEq

/-- The occurrence list of the vertex; true marks its transformed leg.
The repeated false elements are occurrences, not a set of leg labels. -/
def VertexKind.legTypes : VertexKind → List Bool
  | .endpointZero | .endpointHorizon => [false, false, false, false]
  | .force => [false, false, false, true]
  | .trace => [false, false]
  | .sextic => [false, false, false, false, false, false]

/-- Exactly one spatial name per vertex, including the transformed force
vertex. Pairs may repeat, because Wick's chooseOne deletes an occurrence. -/
def tupleLegs {c : Nat} (k : Fin c → VertexKind) : List (Fin c × Bool) :=
  (List.finRange c).flatMap fun i => (k i).legTypes.map (fun a => (i,a))

/-- Endpoint vertices are evaluated at their literal dates; bulk vertices keep
the corresponding slot of the ordered physical time tuple. -/
def VertexKind.date {T : Type} (zero horizon bulk : T) : VertexKind → T
  | .endpointZero => zero
  | .endpointHorizon => horizon
  | _ => bulk

/-- A quartic or trace vertex has weight one and a sextic weight two. -/
def VertexKind.cost : VertexKind → Nat
  | .sextic => 2
  | _ => 1

/-- The graph-pattern central bag has at most the weighted Taylor order. -/
theorem vertex_count_le_order (r s j : Nat) (h : r + 2*s = j) : r+s ≤ j := by omega

/-- One slot of an expanded contraction: a mean on an occurrence, or a chosen
basis summand of a covariance between two occurrences. -/
inductive Factor (L D : Type)
  | mean (a : L)
  | pair (a b : L) (d : D)

/-- The explicit finite expansion of a Wick polynomial, including product
multiplicities and independent basis choices for each paired occurrence. -/
def wickTerms {L D : Type} (ds : L → L → List D) :
    Nat → List L → List (List (Factor L D))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n+1, a :: as =>
      ((wickTerms ds n as).map fun t => Factor.mean a :: t) ++
      (Call17.chooseOne as).flatMap fun p =>
        (ds a p.1).flatMap fun d =>
          (wickTerms ds n p.2).map fun t => Factor.pair a p.1 d :: t

/-- Evaluate a selected monomial using the mean and the chosen covariance
summands. -/
def termValue {L D R : Type} [CommRing R] (m : L → R) (cov : L → L → D → R) :
    List (Factor L D) → R
  | [] => 1
  | .mean a :: t => m a * termValue m cov t
  | .pair a b d :: t => cov a b d * termValue m cov t

private theorem sum_maps_mul {X R : Type} [CommRing R] (xs : List X) (f : X → R)
    (c : R) : (xs.map (fun a => c * f a)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem sum_maps_right_mul {X R : Type} [CommRing R] (xs : List X) (f : X → R)
    (c : R) : (xs.map (fun a => f a * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem sum_append_ring {R : Type} [CommRing R] (xs ys : List R) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append, List.sum_nil]; grind
  | cons a as ih => simp only [List.cons_append, List.sum_cons, ih]; grind

private theorem sum_flatMap_value {X Y R : Type} [CommRing R] (xs : List X) (g : X → List Y)
    (f : Y → R) :
    ((xs.flatMap g).map f).sum = (xs.map (fun a => ((g a).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, sum_append_ring, List.map_cons, List.sum_cons, ih]

/-- The finite terms evaluate to the verified Wick recursion with covariance
given by the advertised finite list of basis summands. No injectivity or
distinctness assumption is made on occurrence labels or pair-basis choices. -/
theorem wickTerms_value {L D R : Type} [CommRing R] (ds : L → L → List D)
    (m : L → R) (cov : L → L → D → R) (n : Nat) (xs : List L) :
    ((wickTerms ds n xs).map (termValue m cov)).sum =
      Call17.wickFuel m (fun a b => ((ds a b).map (cov a b)).sum) n xs := by
  induction n generalizing xs with
  | zero => cases xs <;> simp only [wickTerms, termValue, Call17.wickFuel, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> grind
  | succ n ih =>
    cases xs with
    | nil => simp only [wickTerms, termValue, Call17.wickFuel, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; grind
    | cons a as =>
      simp only [wickTerms, List.map_append, sum_append_ring, List.map_map,
        Function.comp_def, termValue, Call17.wickFuel]
      rw [sum_maps_mul, ih, sum_flatMap_value]
      congr 1
      congr 1
      apply List.map_congr_left
      intro p _
      rw [sum_flatMap_value]
      simp only [List.map_map, Function.comp_def, termValue, sum_maps_mul, ih]
      rw [sum_maps_right_mul]

/-- Direct representation of quotient, deleted, and positive walk choices.
Walk k always denotes length k+1. -/
inductive CovBasis
  | identity | allOnes | walk (k : Nat)
deriving DecidableEq

end C173.Call40
