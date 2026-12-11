/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.GraphJetWidth

@[expose] public section

/-! Cardinal and sum-level consequences of the concrete C173 diagram decomposition.
Lean stock 4.36.0, no external graph library. -/
namespace C173.Call04

/-- Finite enumeration of *all* private positions, with finite branching
and a possibly different length on each arm. -/
def tips {c p} (D : Diagram c p) : List (Tip D) :=
  (List.finRange p).flatMap fun e =>
    (List.finRange (D.k e)).map fun i => ⟨e, i.val, i.isLt⟩

theorem mem_tips {c p} (D : Diagram c p) (t : Tip D) : t ∈ tips D := by
  rcases t with ⟨e, i, hi⟩
  exact List.mem_flatMap.mpr ⟨e, List.mem_finRange e,
    List.mem_map.mpr ⟨⟨i,hi⟩, List.mem_finRange _, rfl⟩⟩

/-- Finite vertex set, without deciding cardinalities or identifying vertices
that happen to have the same target image. -/
def Listed (A : Type) : Prop := ∃ s : List A, ∀ a, a ∈ s

theorem vtx_listed {c p} (D : Diagram c p) : Listed (Vtx D) := by
  refine ⟨((List.finRange c).map Sum.inl) ++ ((tips D).map Sum.inr), ?_⟩
  intro x
  cases x with
  | inl _ => simp
  | inr t => simp [mem_tips D t]

theorem node_listed {c p} (D : Diagram c p) : Listed (Node D) := by
  refine ⟨none :: (tips D).map some, ?_⟩
  intro x
  cases x with
  | none => simp
  | some t => simp [mem_tips D t]

/-- Reach a fixed common bag along parent edges while staying in the bags
containing this vertex; in a rooted tree this is the running-intersection property. -/
inductive UpHits {B V : Type} (root : B) (par : B → B) (bags : B → List V) (x : V) :
    B → B → Prop
  | refl {b} (hx : x ∈ bags b) : UpHits root par bags x b b
  | step {b t} (hx : x ∈ bags b) (hn : b ≠ root)
      (h : UpHits root par bags x (par b) t) : UpHits root par bags x b t

/-- Rooted finite presentation of treewidth ≤w for a relation. Finite nodes,
a unique descending parent edge off the root, vertex/edge coverage and
running intersection are explicit, rather than folded into a diagram oracle. -/
structure RootedTD {V : Type} (A : V → V → Prop) (w : Nat) where
  /-- The type indexing decomposition bags. -/
  B : Type
  finite : Listed B
  /-- The distinguished root bag. -/
  root : B
  /-- The parent-bag map. -/
  par : B → B
  par_root : par root = root
  /-- A natural-valued level that decreases along nonroot parent edges. -/
  level : B → Nat
  descent : ∀ b, b ≠ root → level (par b) < level b
  /-- The finite vertex list in each decomposition bag. -/
  bags : B → List V
  small : ∀ b, (bags b).length ≤ w+1
  /-- The designated uppermost bag for each covered vertex. -/
  topBag : V → B
  covers : ∀ x, x ∈ bags (topBag x)
  edge : ∀ x y, A x y → ∃ b, x ∈ bags b ∧ y ∈ bags b
  connected : ∀ x b, x ∈ bags b → UpHits root par bags x b (topBag x)

theorem occ_up {c p} (D : Diagram c p) {x b t} (h : OccChain D x b t) :
    UpHits none (parent D) (bag D) x b t := by
  induction h with
  | refl hx => exact .refl hx
  | step hx hn _ ih => exact .step hx hn ih

/-- Actual decomposition with no obligation left for its caller about bags,
edges, loops, parallel arms or connectedness. -/
def realizedTD {c p} (D : Diagram c p) {w} (hw : 2 ≤ w) (hc : c ≤ w+1) :
    RootedTD (Adj D) w where
  B := Node D
  finite := node_listed D
  root := none
  par := parent D
  par_root := rfl
  level := depth D
  descent b h := by cases b with
                    | none => exact False.elim (h rfl)
                    | some s => exact parent_decreases D s
  bags := bag D
  small := (width_certificate D w hw hc).1
  topBag := top D
  covers := mem_top D
  edge _ _ := adj_bag D
  connected x b h := occ_up D (running_intersection D x b h)

/-- Cardinal presentation. For finite A this is exactly the set containing
its usual cardinal number. This interface avoids any dependency on Mathlib's
Fintype or SimpleGraph; it counts maps, not injective embeddings. -/
def SizeSet (A : Type) (n : Nat) : Prop :=
  ∃ enc : A → Fin n, ∃ dec : Fin n → A, (∀ a, dec (enc a) = a) ∧ (∀ i, enc (dec i) = i)

/-- Select the unique finite cardinal where it exists; yields zero for an
infinite type. All uses here concern maps between finite sets. -/
noncomputable def readSize (s : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, s n then Classical.choose h else 0

/-- Count the satisfying vertex maps into the target. -/
noncomputable def countHom {V U : Type} (A : V → V → Prop) (r : U → U → Prop) : Nat :=
  readSize (SizeSet {f : V → U // ∀ x y, A x y → r (f x) (f y)})

/-- A zero raw map count for an impossible loop: Fin 0 has no indices. -/
theorem readSize_empty {A : Type} (hempty : A → False) : readSize (SizeSet A) = 0 := by
  classical
  have hz : SizeSet A 0 :=
    ⟨fun a => (hempty a).elim, fun i => Fin.elim0 i,
      fun a => (hempty a).elim, fun i => Fin.elim0 i⟩
  have h : ∃ n, SizeSet A n := ⟨0,hz⟩
  simp only [readSize, dite_eq_left h]
  obtain ⟨_, dec, _, _⟩ := Classical.choose_spec h
  cases hc : Classical.choose h with
  | zero => rfl
  | succ n =>
    exact (hempty (dec ⟨0, by omega⟩)).elim

/-- Symmetric loopless target relations are finite simple graphs once the
target vertex type is finite. -/
structure Simple {U : Type} (r : U → U → Prop) : Prop where
  symm : ∀ x y, r x y → r y x
  irrefl : ∀ x, ¬r x x

/-- This is precisely the uniform hom-count agreement assumption over
finite simple source graphs with a width-w decomposition, in rooted form. -/
def Agree {U W : Type} (G : U → U → Prop) (H : W → W → Prop) (w : Nat) : Prop :=
  ∀ (V : Type) (A : V → V → Prop), Listed V → Simple A → RootedTD A w →
    countHom A G = countHom A H

theorem pattern_simple {c p} (D : Diagram c p) : Simple (Adj D) where
  symm _ _ h := ⟨Ne.symm h.1, h.2.symm⟩
  irrefl _ h := h.1 rfl

theorem raw_to_simple_count {c p U} (D : Diagram c p) (r : U → U → Prop)
    (hr : Simple r) (hl : ¬∃ x, Edge D x x) : countHom (Edge D) r = countHom (Adj D) r := by
  have hfun : (fun f : Vtx D → U => ∀ x y, Edge D x y → r (f x) (f y)) =
      (fun f : Vtx D → U => ∀ x y, Adj D x y → r (f x) (f y)) := by
    funext f
    exact propext (hom_raw_iff D r hr.symm hl f)
  exact congrArg (fun P : (Vtx D → U) → Prop => readSize (SizeSet (Subtype P))) hfun

/-- The full positive-walk term after identity quotient and deletion of J
factors cancels, even when there are direct loops; no width premise on
the resulting pattern is delegated back to the caller. -/
theorem raw_contraction_cancel {c p U W w} (D : Diagram c p) (G : U → U → Prop)
    (H : W → W → Prop) (hG : Simple G) (hH : Simple H) (ha : Agree G H w)
    (hw : 2 ≤ w) (hc : c ≤ w+1) : countHom (Edge D) G = countHom (Edge D) H := by
  classical
  by_cases hl : ∃ x, Edge D x x
  · apply Eq.trans (readSize_empty fun f => no_hom_of_loop D G hG.irrefl hl f.val f.property)
    exact (readSize_empty fun f => no_hom_of_loop D H hH.irrefl hl f.val f.property).symm
  · rw [raw_to_simple_count D G hG hl, raw_to_simple_count D H hH hl]
    exact ha _ _ (vtx_listed D) (pattern_simple D) (realizedTD D hw hc)

/-- A literal positive-walk summand appearing after choosing one factor
from each interpolated Wick covariance. r,s are numbers of action vertices;
the number of quotient centers is no greater than their original number. -/
structure Summand (j : Nat) where
  /-- The number of action vertices of cost one. -/
  r : Nat
  /-- The number of action vertices of cost two. -/
  s : Nat
  cost : r + 2*s = j
  /-- The number of quotient centers in this summand. -/
  centers : Nat
  quotient_bound : centers ≤ r+s
  /-- The number of attached walk arms. -/
  arms : Nat
  /-- The literal attached-walk diagram of this summand. -/
  diagram : Diagram centers arms

/-- Evaluate a list of common scalar weights on their respective graph counts
and add the terms. General add/scale parameters allow realization with real
coefficients including zeros, signs, times and observation-path factors. -/
noncomputable def coeffSum {U β : Type} {j : Nat} (G : U → U → Prop)
    (add : β → β → β) (z : β) (ts : List (Summand j × (Nat → β))) : β :=
  ts.foldr (fun t b => add (t.2 (countHom (Edge t.1.diagram) G)) b) z

/-- Sum-level equality for all order-j diagrams, including j=0 and graphs
with infinitely many possible kernel interpolation coefficients across time.
Apply pointwise at each time tuple before taking the finite integrals. -/
theorem finite_coefficient_cancel {U W β : Type} {j w : Nat}
    (G : U → U → Prop) (H : W → W → Prop) (hG : Simple G) (hH : Simple H)
    (ha : Agree G H w) (hw : 2 ≤ w) (hj : j ≤ w+1)
    (add : β → β → β) (z : β) (ts : List (Summand j × (Nat → β))) :
    coeffSum G add z ts = coeffSum H add z ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hcenter := t.1.quotient_bound
    have hcost := t.1.cost
    have he := raw_contraction_cancel t.1.diagram G H hG hH ha hw (by omega)
    exact (congrArg (fun n => add (t.2 n) (coeffSum G add z ts)) he).trans
      (congrArg (add (t.2 (countHom (Edge t.1.diagram) H))) ih)

end C173.Call04
