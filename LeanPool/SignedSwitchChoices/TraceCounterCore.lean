/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Alternating trail partitions for the two Bereg–Ito examples

The vertex labels are Fin n. A simple graph is enumerated without
repetitions using strictly increasing pairs of endpoints. The order
of the enumeration is immaterial. Edge colours always refer to the
difference with a specified target.
-/

@[expose] public section
namespace TraceCounter

/-- A pair of vertex labels from the same set of n vertices. -/
abbrev Edge (n : Nat) := Fin n × Fin n
/-- A graph represented by a list of endpoint pairs on n labeled vertices. -/
abbrev Graph (n : Nat) := List (Edge n)
variable {n : Nat}

/-- Represent an undirected edge by its two endpoints in nondecreasing order. -/
def edge (a b : Fin n) : Edge n :=
  if a.val ≤ b.val then (a,b) else (b,a)

theorem edge_comm (a b : Fin n) : edge a b = edge b a := by
  by_cases h : a = b
  · subst b
    rfl
  · have ne : a.val ≠ b.val := fun e => h (Fin.ext e)
    unfold edge
    split <;> split <;> first | rfl | omega

/-- The edge list has no repetitions and each pair has strictly increasing endpoints. -/
abbrev Simple (G : Graph n) : Prop :=
  G.Nodup ∧ ∀ e ∈ G, e.1.val < e.2.val

/-- Count the list entries with v as at least one endpoint. -/
def degree (G : Graph n) (v : Fin n) : Nat :=
  (G.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length

/-- The two graphs have equal degrees at every vertex label. -/
abbrev SameDegrees (G H : Graph n) : Prop := ∀ v, degree G v = degree H v

/-- The edges of G absent from the target H, listed in their order in G. -/
def red (G H : Graph n) : Graph n := G.filter (fun e => decide (e ∉ H))
/-- The edges of the target H absent from G, listed in their order in H. -/
def blue (G H : Graph n) : Graph n := red H G
/-- The discrepancy list consisting of the red edges followed by the blue edges. -/
def diff (G H : Graph n) : Graph n := red G H ++ blue G H

/-- The red and blue discrepancy degrees agree at each vertex. -/
abbrev Balanced (G H : Graph n) : Prop :=
  ∀ v, degree (red G H) v = degree (blue G H) v

/-- A single legal two-edge switch, on four distinct vertices.
The permutation specifies the whole result, including untouched edges. -/
abbrev Switch (G G' : Graph n) (a b c d : Fin n) : Prop :=
  [a,b,c,d].Nodup ∧
  edge a b ∈ G ∧ edge c d ∈ G ∧ edge a c ∉ G ∧ edge b d ∉ G ∧
  List.Perm G' (edge a c :: edge b d :: (G.erase (edge a b)).erase (edge c d))

/-- The hypotheses on the initial and target graphs and the switch. -/
abbrev Instance (G G' H : Graph n) (a b c d : Fin n) : Prop :=
  Simple G ∧ Simple G' ∧ Simple H ∧ SameDegrees G H ∧ Switch G G' a b c d

/-- Degree preservation and the red-blue balance are checked separately. -/
abbrev Checks (G G' H : Graph n) : Prop :=
  SameDegrees G G' ∧ SameDegrees G' H ∧ Balanced G H ∧ Balanced G' H

/-- Edges ab and cd are red, and the pairs ac and bd are absent from both G and H. -/
abbrev RedWhite (G H : Graph n) (a b c d : Fin n) : Prop :=
  edge a b ∈ red G H ∧ edge c d ∈ red G H ∧
  edge a c ∉ G ∧ edge a c ∉ H ∧ edge b d ∉ G ∧ edge b d ∉ H

/-- Visit the vertices in the list, then take the last step to z. -/
def chain (a : Fin n) (z : Fin n) : List (Fin n) → Graph n
  | [] => [edge a z]
  | b :: rest => edge a b :: chain b z rest

/-- A starting vertex and a possibly repeating list of intermediate
vertices. The final return to the start is implicit, giving at least
one step. No vertex-disjointness or simplicity of the vertex list is
imposed by this representation. -/
structure Walk (n : Nat) where
  /-- The vertex at which the closed walk starts and ends. -/
  start : Fin n
  /-- The intermediate vertices in order, with repetitions permitted. -/
  via : List (Fin n)
  deriving DecidableEq

/-- The edge list of the walk, including the final step back to its start. -/
def Walk.edges (W : Walk n) : Graph n := chain W.start W.start W.via

/-- Consume one red-blue pair at a time. A single edge left over fails.
The opposite phase is allowed by reversing the roles of the colours.
The first and last steps therefore also have opposite colours. -/
def pairs (R B : Graph n) : Graph n → Bool
  | [] => true
  | [_] => false
  | e :: f :: rest => decide (e ∈ R) && decide (f ∈ B) && pairs R B rest

/-- The closed walk has no repeated edge and alternates cyclically between red and blue. -/
abbrev Trail (G H : Graph n) (W : Walk n) : Prop :=
  W.edges.Nodup ∧
  (pairs (red G H) (blue G H) W.edges = true ∨
   pairs (blue G H) (red G H) W.edges = true)

/-- Every discrepancy edge is used once, and only such edges are used.
Order and orientation of the individual closed trails are unrestricted. -/
abbrev Partition (G H : Graph n) (P : List (Walk n)) : Prop :=
  (∀ W ∈ P, Trail G H W) ∧
  (P.flatMap Walk.edges).Nodup ∧
  List.Perm (P.flatMap Walk.edges) (diff G H)

/-- Some walk in the list traverses both specified edges. -/
def Together (P : List (Walk n)) (e f : Edge n) : Prop :=
  ∃ W ∈ P, e ∈ W.edges ∧ f ∈ W.edges

/-- The quantifiers run over all lists of closed walks on Fin n,
with no imposed bound on their lengths or their number. -/
def Attained (G H : Graph n) (p : Nat) : Prop :=
  ∃ P, Partition G H P ∧ P.length = p

/-- The largest attainable number of trails in a partition of the discrepancy edges is p. -/
def Maximum (G H : Graph n) (p : Nat) : Prop :=
  Attained G H p ∧ ∀ P, Partition G H P → P.length ≤ p

/-- The smallest attainable number of trails in a partition of the discrepancy edges is p. -/
def Minimum (G H : Graph n) (p : Nat) : Prop :=
  Attained G H p ∧ ∀ P, Partition G H P → p ≤ P.length

/-- Half the length of the discrepancy list, rounded down. -/
def half (G H : Graph n) : Nat := (diff G H).length / 2
/-- The integer obtained by subtracting p from the rounded-down half of the discrepancy count. -/
def potential (G H : Graph n) (p : Nat) : Int := (half G H : Int) - (p : Int)

/-- The potential for count q after the change is at least the old potential for p minus one. -/
abbrev Step (G G' H : Graph n) (p q : Nat) : Prop :=
  potential G H p - 1 ≤ potential G' H q

/-- The potential falls by at most one for every pair of attained maximum trail counts. -/
def MaxStep (G G' H : Graph n) : Prop :=
  ∀ p q, Maximum G H p → Maximum G' H q → Step G G' H p q

/-- The potential falls by at most one for every pair of attained minimum trail counts. -/
def MinStep (G G' H : Graph n) : Prop :=
  ∀ p q, Minimum G H p → Minimum G' H q → Step G G' H p q

/-- The strengthened claim in Case 1, when the two new red edges
belong to one trail in a maximizing partition after the switch. -/
def GainClaim (n : Nat) : Prop :=
  ∀ (G G' H : Graph n) (a b c d : Fin n) (p q : Nat),
    Instance G G' H a b c d → RedWhite G H a b c d →
    Maximum G H p → Maximum G' H q →
    (∃ P, Partition G' H P ∧ P.length = q ∧ Together P (edge a c) (edge b d)) →
    q + 1 ≤ p

/-- Equation (1) with the minimum reading of the conflicting definition. -/
def MinimumClaim (n : Nat) : Prop :=
  ∀ (G G' H : Graph n) (a b c d : Fin n),
    Instance G G' H a b c d → MinStep G G' H

end TraceCounter
