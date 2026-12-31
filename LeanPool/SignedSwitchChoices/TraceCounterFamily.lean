/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterBounds

/-!
A family of edge-disjoint alternating closed trails is extendible.
We first isolate the finite maximization argument from the proof
that a nonempty balanced remainder contains a trail.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G H R B X Y : Graph n} {P : List (Walk n)}

/-- A partial partition, with possibly unused discrepancy edges. -/
def Family (G H : Graph n) (P : List (Walk n)) : Prop :=
  (∀ W ∈ P, Trail G H W) ∧ (P.flatMap Walk.edges).Nodup ∧
  P.flatMap Walk.edges ⊆ diff G H

theorem pairSubset {E : Graph n} (h : pairs R B E = true) : E ⊆ R ++ B := by
  induction E using pairs.induct with
  | case1 => simp
  | case2 => simp [pairs] at h
  | case3 e f rest ih =>
    simp [pairs] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_left _ h.1.1
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_right _ h.1.2
    exact ih h.2 hv

theorem pairMono {E : Graph n} (s : R ⊆ X) (t : B ⊆ Y) (h : pairs R B E = true) :
    pairs X Y E = true := by
  induction E using pairs.induct with
  | case1 => rfl
  | case2 => simp [pairs] at h
  | case3 e f rest ih =>
    simp [pairs] at h ⊢
    exact ⟨⟨s h.1.1, t h.1.2⟩, ih h.2⟩

theorem trailSubset {W : Walk n} (h : Trail G H W) : W.edges ⊆ diff G H := by
  rcases h.2 with h|h
  · exact pairSubset h
  intro x hx
  exact List.mem_append.mpr (Or.symm (List.mem_append.mp (pairSubset h hx)))

theorem familyOf (tr : ∀ W ∈ P, Trail G H W)
    (nd : (P.flatMap Walk.edges).Nodup) : Family G H P := by
  refine ⟨tr,nd,?_⟩
  intro e he
  obtain ⟨W,hw,hw'⟩ := List.mem_flatMap.mp he
  exact trailSubset (tr W hw) hw'

theorem familyBound (h : Family G H P) : P.length ≤ (diff G H).length := by
  have k := h.2.1.length_le_of_subset h.2.2
  suffices ∀ Q : List (Walk n), Q.length ≤ (Q.flatMap Walk.edges).length from
    Nat.le_trans (this P) k
  intro Q
  induction Q with
  | nil => simp
  | cons W Q ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append,
      Walk.edges, chain_length]
    omega

private theorem boundedMax {P : Nat → Prop} (m : Nat) (ex : ∃ k, P k)
    (hb : ∀ k, P k → k ≤ m) : ∃ p, P p ∧ ∀ q, P q → q ≤ p := by
  induction m with
  | zero =>
    obtain ⟨p,hp⟩ := ex
    exact ⟨p, hp, fun q hq => Nat.le_trans (hb q hq) (Nat.zero_le p)⟩
  | succ m ih =>
    by_cases t : P (m+1)
    · exact ⟨m+1,t,hb⟩
    apply ih
    intro k hk
    have nn : k ≠ m+1 := by rintro rfl; exact t hk
    specialize hb k hk
    omega

theorem longestFamily (G H : Graph n) :
    ∃ P, Family G H P ∧ ∀ Q, Family G H Q → Q.length ≤ P.length := by
  let hit (k : Nat) : Prop := ∃ P, Family G H P ∧ P.length = k
  have h : hit 0 := ⟨[], by simp [Family], rfl⟩
  have b : ∀ k, hit k → k ≤ (diff G H).length := by
    rintro k ⟨P,hP,rfl⟩
    exact familyBound hP
  obtain ⟨p,⟨P,hP,rfl⟩,m⟩ := boundedMax (diff G H).length ⟨_,h⟩ b
  exact ⟨P,hP,fun Q hQ => m Q.length ⟨Q,hQ,rfl⟩⟩

theorem simpleRed (h : Simple G) (H : Graph n) : Simple (red G H) :=
  ⟨List.filter_sublist.nodup h.1,fun e he => h.2 e (List.mem_filter.mp he).1⟩

end TraceCounter
