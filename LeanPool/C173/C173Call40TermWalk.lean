/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call40Tuple
public import LeanPool.C173.GraphJetWalks

@[expose] public section

/-! # Extracting the private graph walk for each positive Wick basis slot -/

namespace C173.Call40

open C173.Call04

/-- Positive covariance choices, in occurrence order; the integer is the
number of private internal vertices, not the total number of edges. -/
def positiveArms {c : Nat} (ts : List (Factor (Fin c × Bool) CovBasis)) :
    List (Fin c × Fin c × Nat) :=
  ts.filterMap fun
    | .pair a b (.walk k) => some (a.1, b.1, k)
    | _ => none

/-- Identity constraints retain only the endpoint centers of identity pair
slots, and never identify their clock or occurrence positions. -/
def identityPairs {c : Nat} (ts : List (Factor (Fin c × Bool) CovBasis)) :
    List (Fin c × Fin c) :=
  ts.filterMap fun
    | .pair a b .identity => some (a.1,b.1)
    | _ => none

/-- Relation generating exactly the center identifications of this term. -/
def identityRel {c : Nat} (ts : List (Factor (Fin c × Bool) CovBasis))
    (a b : Fin c) : Prop :=
  (a,b) ∈ identityPairs ts

/-- Numbering the center quotient gives a bijection between arbitrary maps
on numbered centers and original site maps satisfying the identity factors. -/
def termCenterMatching {c v : Nat} {U : Type}
    (t : List (Factor (Fin c × Bool) CovBasis))
    (m : Matching (Quot (identityRel t)) (Fin v)) :
    Matching (Fin v → U) {f : Fin c → U // ∀ i j, identityRel t i j → f i = f j} where
  toFun f := (quotientMatching (identityRel t)).toFun (f ∘ m.toFun)
  invFun f := (quotientMatching (identityRel t)).invFun f ∘ m.invFun
  left f := by
    rw [(quotientMatching (identityRel t)).left]
    funext i
    exact congrArg f (m.right i)
  right f := by
    have hf :
        ((quotientMatching (identityRel t)).invFun f ∘ m.invFun) ∘ m.toFun =
        (quotientMatching (identityRel t)).invFun f := by
      funext i
      exact congrArg ((quotientMatching (identityRel t)).invFun f) (m.left i)
    rw [hf, (quotientMatching (identityRel t)).right]

/-- Build the Call 04 diagram for a single decorated Wick term, after indexing
the quotient centers by Fin v. In particular no type of private vertex is
shared by the positive arms. -/
def termDiagram {c v : Nat} (q : Fin c → Fin v)
    (ts : List (Factor (Fin c × Bool) CovBasis)) : Diagram v (positiveArms ts).length where
  src e := q ((positiveArms ts).get e).1
  dst e := q ((positiveArms ts).get e).2.1
  k e := ((positiveArms ts).get e).2.2

/-- Read the count associated to each decorated Wick term. This requires no
assumption about distinct times, transformed leg labels, or disjoint graph images. -/
theorem term_walk_count_cancel {c v w : Nat} {U V : Type}
    (q : Fin c → Fin v) (term : List (Factor (Fin c × Bool) CovBasis))
    (G : U → U → Prop) (H : V → V → Prop) (hG : Simple G) (hH : Simple H)
    (hGW : Agree G H w) (hw : 2 ≤ w) (hv : v ≤ w+1) :
    walkCount (termDiagram q term) G = walkCount (termDiagram q term) H :=
  walk_contraction_cancel (termDiagram q term) G H hG hH hGW hw hv

/-- All decorated terms of the same literal occurrence tuple may now be
weighted by the same arbitrary functions of their respective walk counts.
The caller supplies the per-term numbering of quotient centers. -/
theorem term_walk_weighted_list_cancel {c w : Nat} {R U V : Type}
    (terms : List (List (Factor (Fin c × Bool) CovBasis)))
    (v : List (Factor (Fin c × Bool) CovBasis) → Nat)
    (q : (t : List (Factor (Fin c × Bool) CovBasis)) → Fin c → Fin (v t))
    (weight : List (Factor (Fin c × Bool) CovBasis) → Nat → R)
    (G : U → U → Prop) (H : V → V → Prop) (hG : Simple G) (hH : Simple H)
    (hGW : Agree G H w) (hw : 2 ≤ w) (hv : ∀ t ∈ terms, v t ≤ w+1) :
    terms.map (fun t => weight t (walkCount (termDiagram (q t) t) G)) =
      terms.map (fun t => weight t (walkCount (termDiagram (q t) t) H)) := by
  apply List.map_congr_left
  intro a ha
  rw [term_walk_count_cancel (q a) a G H hG hH hGW hw (hv a ha)]

end C173.Call40
