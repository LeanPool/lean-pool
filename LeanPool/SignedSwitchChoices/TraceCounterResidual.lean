/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCore

/-!
# Balance after removing a partial family of alternating trails

Count incidences first in the order of the traversed edges. A red-blue
pair cancels at its middle vertex, even if the walk visits that vertex
again. Only the conversion from traversed edges to set deletion needs
the absence of repetitions across the entire family.
-/

namespace TraceCounter

variable {n : Nat}

private def commonPart (A B : Graph n) : Graph n :=
  A.filter (fun e => decide (e ∈ B))

private theorem incAppend (A B : Graph n) (v : Fin n) :
    degree (A ++ B) v = degree A v + degree B v := by
  simp only [degree, List.filter_append, List.length_append]

private theorem incPerm {A B : Graph n} (hp : List.Perm A B) (v : Fin n) :
    degree A v = degree B v :=
  (hp.filter (fun e : Edge n => decide (e.1 = v ∨ e.2 = v))).length_eq

private theorem commonAppend (A B C : Graph n) :
    commonPart (A ++ B) C = commonPart A C ++ commonPart B C := by
  simp only [commonPart, List.filter_append]

private theorem commonSymm {A B : Graph n} (ha : A.Nodup) (hb : B.Nodup)
    (v : Fin n) : degree (commonPart A B) v = degree (commonPart B A) v := by
  have h₁ : (commonPart A B).Nodup := List.Nodup.sublist List.filter_sublist ha
  have h₂ : (commonPart B A).Nodup := List.Nodup.sublist List.filter_sublist hb
  apply incPerm
  apply (List.perm_ext_iff_of_nodup h₁ h₂).mpr
  intro e
  simp only [commonPart, List.mem_filter, decide_eq_true_iff]
  exact and_comm

private theorem incSplit (A B : Graph n) (v : Fin n) :
    degree (commonPart A B) v + degree (red A B) v = degree A v := by
  have perm : List.Perm (commonPart A B ++ red A B) A := by
    simpa only [commonPart, red, decide_not] using
      List.filter_append_perm (fun e => decide (e ∈ B)) A
  rw [← incAppend]
  exact incPerm perm v

private theorem initialBalance {G H : Graph n} (hg : Simple G) (hh : Simple H)
    (hd : SameDegrees G H) (v : Fin n) :
    degree (red G H) v = degree (blue G H) v := by
  have a := incSplit G H v
  have b := incSplit H G v
  rw [commonSymm hg.1 hh.1 v, hd v] at a
  exact Nat.add_left_cancel (a.trans b.symm)

private def hit (a v : Fin n) : Nat := if a = v then 1 else 0

private theorem incCons (e : Edge n) (L : Graph n) (v : Fin n)
    (he : e.1.val < e.2.val) :
    degree (e :: L) v = hit e.1 v + hit e.2 v + degree L v := by
  have ne : e.1 ≠ e.2 := by
    intro eq
    rw [eq] at he
    exact (Nat.lt_irrefl _) he
  by_cases h₁ : e.1 = v
  · have h₂ : e.2 ≠ v := fun h => ne (h₁.trans h.symm)
    simp [degree, hit, h₁, h₂, Nat.add_comm]
  · by_cases h₂ : e.2 = v <;>
      simp [degree, hit, h₁, h₂, Nat.add_comm]

private theorem incEdge (a b v : Fin n) (L : Graph n)
    (he : (edge a b).1.val < (edge a b).2.val) :
    degree (edge a b :: L) v = hit a v + hit b v + degree L v := by
  rw [incCons _ _ _ he]
  unfold edge
  split
  · rfl
  · exact congrArg (fun i => i + degree L v) (Nat.add_comm (hit b v) (hit a v))

private theorem redParts {G H : Graph n} {e : Edge n} (he : e ∈ red G H) :
    e ∈ G ∧ e ∉ H := by
  simpa [red] using he

private theorem onlyRed {G H : Graph n} {e : Edge n} (he : e ∈ red G H) :
    e ∉ red H G := fun h => (redParts he).2 (redParts h).1

/-- A red-blue step transports the endpoint discrepancy from a to c. -/
private theorem stepPair {G H : Graph n} (hg : Simple G) (hh : Simple H)
    (v z a b c : Fin n) (T : Graph n)
    (hp : pairs (red G H) (red H G) (edge a b :: edge b c :: T) = true)
    (ih : pairs (red G H) (red H G) T = true →
      degree (commonPart T (red G H)) v + hit z v =
      degree (commonPart T (red H G)) v + hit c v) :
    degree (commonPart (edge a b :: edge b c :: T) (red G H)) v + hit z v =
    degree (commonPart (edge a b :: edge b c :: T) (red H G)) v + hit a v := by
  have parts : edge a b ∈ red G H ∧ edge b c ∈ red H G ∧
      pairs (red G H) (red H G) T = true := by
    simpa only [pairs, Bool.and_eq_true, decide_eq_true_iff, and_assoc] using hp
  obtain ⟨he,hf,ht⟩ := parts
  have le := hg.2 _ (redParts he).1
  have lf := hh.2 _ (redParts hf).1
  have left : commonPart (edge a b :: edge b c :: T) (red G H) =
      edge a b :: commonPart T (red G H) := by
    simp only [commonPart, List.filter_cons, decide_eq_true_iff, he, onlyRed hf,
      ↓reduceIte]
  have right : commonPart (edge a b :: edge b c :: T) (red H G) =
      edge b c :: commonPart T (red H G) := by
    simp only [commonPart, List.filter_cons, decide_eq_true_iff, hf, onlyRed he,
      ↓reduceIte]
  have tail := ih ht
  rw [left, right, incEdge a b v _ le, incEdge b c v _ lf]
  omega

/-- An open even chain starting in red and ending in blue may be
unbalanced only at its endpoints. The list records interior vertices. -/
private def openPhase (G H : Graph n) (v z : Fin n) (L : List (Fin n)) : Prop :=
  ∀ a : Fin n, pairs (red G H) (red H G) (chain a z L) = true →
    degree (commonPart (chain a z L) (red G H)) v + hit z v =
    degree (commonPart (chain a z L) (red H G)) v + hit a v

private theorem phaseInduction {G H : Graph n} (hg : Simple G) (hh : Simple H)
    (v z : Fin n) (L : List (Fin n)) :
    openPhase G H v z L ∧ ∀ b, openPhase G H v z (b :: L) := by
  induction L with
  | nil =>
    constructor
    · intro a hp
      simp [chain, pairs] at hp
    · intro b a hp
      exact stepPair hg hh v z a b z [] hp (fun _ => rfl)
  | cons c L ih =>
    refine ⟨ih.2 c, ?_⟩
    intro b a hp
    exact stepPair hg hh v z a b c (chain c z L) hp (ih.1 c)

private theorem oneClosed {G H : Graph n} {W : Walk n} (hg : Simple G)
    (hh : Simple H) (hW : Trail G H W) (v : Fin n) :
    degree (commonPart W.edges (red G H)) v =
    degree (commonPart W.edges (blue G H)) v := by
  rcases hW.2 with h | h
  · exact Nat.add_right_cancel ((phaseInduction hg hh v W.start W.via).1 W.start h)
  · exact (Nat.add_right_cancel ((phaseInduction hh hg v W.start W.via).1 W.start h)).symm

private theorem allClosed {G H : Graph n} {P : List (Walk n)} (hg : Simple G)
    (hh : Simple H) (hP : ∀ W ∈ P, Trail G H W) (v : Fin n) :
    degree (commonPart (P.flatMap Walk.edges) (red G H)) v =
    degree (commonPart (P.flatMap Walk.edges) (blue G H)) v := by
  induction P with
  | nil => rfl
  | cons W P ih =>
    have head := oneClosed hg hh (hP W (by simp)) v
    have tail := ih (fun Q hQ => hP Q (List.mem_cons_of_mem W hQ))
    rw [List.flatMap_cons, commonAppend, commonAppend, incAppend, incAppend, head, tail]

/-- Removing any edge-disjoint family of closed alternating trails
from the symmetric difference preserves equality of the colour degrees. -/
public theorem residualBalance {G H : Graph n} {P : List (Walk n)}
    (hG : Simple G) (hH : Simple H) (hd : SameDegrees G H)
    (hP : ∀ W ∈ P, Trail G H W) (hu : (P.flatMap Walk.edges).Nodup) :
    ∀ v, degree (red (red G H) (P.flatMap Walk.edges)) v =
      degree (red (blue G H) (P.flatMap Walk.edges)) v := by
  intro v
  have r : (red G H).Nodup := List.Nodup.sublist List.filter_sublist hG.1
  have b : (blue G H).Nodup := List.Nodup.sublist List.filter_sublist hH.1
  have left := incSplit (red G H) (P.flatMap Walk.edges) v
  have right := incSplit (blue G H) (P.flatMap Walk.edges) v
  rw [commonSymm r hu v, allClosed hG hH hP v, initialBalance hG hH hd v] at left
  rw [commonSymm b hu v] at right
  exact Nat.add_left_cancel (left.trans right.symm)

end TraceCounter
