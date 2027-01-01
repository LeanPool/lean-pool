/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCross
public import LeanPool.SignedSwitchChoices.TraceCounterComplete
public import LeanPool.SignedSwitchChoices.TraceCounterSegmentSplice

/-!
# A minimal alternating trail has a vertex occurring exactly once

Here minimality is among the trails whose edge sets are contained
in the given trail. No simplicity assumption on its vertex list is
made. The closing return is excluded when counting occurrences.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H : Graph n} {W : Walk n}

/-- W is an alternating closed trail with no shorter such trail using only edges of W. -/
def MinimalTrail (G H : Graph n) (W : Walk n) : Prop :=
  Trail G H W ∧ ∀ V : Walk n, Trail G H V → V.edges ⊆ W.edges →
    W.edges.length ≤ V.edges.length

theorem minimalParity (h : MinimalTrail G H W) {i j : Nat}
    (hi : i < W.edges.length) (hj : j < W.edges.length)
    (eq : walkAt W i = walkAt W j) (par : i % 2 = j % 2) : i = j := by
  by_cases a : i < j
  · obtain ⟨V,t,s,len⟩ := evenSegment h.1 a (Nat.le_of_lt hj) eq par
    have z := h.2 V t s
    omega
  by_cases b : j < i
  · obtain ⟨V,t,s,len⟩ := evenSegment h.1 b (Nat.le_of_lt hi) eq.symm par.symm
    have z := h.2 V t s
    omega
  omega

theorem minimalAtMostTwo (h : MinimalTrail G H W) {i j k : Nat}
    (hi : i < W.edges.length) (hj : j < W.edges.length) (hk : k < W.edges.length)
    (a : walkAt W i = walkAt W j) (b : walkAt W i = walkAt W k) :
    i = j ∨ i = k ∨ j = k := by
  by_cases x : i%2 = j%2
  · exact Or.inl (minimalParity h hi hj a x)
  by_cases y : i%2 = k%2
  · exact Or.inr (Or.inl (minimalParity h hi hk b y))
  exact Or.inr (Or.inr (minimalParity h hj hk (a.symm.trans b) (by omega)))

theorem minimalNoCross (h : MinimalTrail G H W) {a b c d : Nat}
    (ab : a < b) (bc : b < c) (cd : c < d) (dm : d < W.edges.length)
    (ac : walkAt W a = walkAt W c) (bd : walkAt W b = walkAt W d) : False := by
  have u : a%2 ≠ c%2 := by
    intro p
    have z := minimalParity h (by omega) (by omega) ac p
    omega
  have v : b%2 ≠ d%2 := by
    intro p
    have z := minimalParity h (by omega) dm bd p
    omega
  obtain ⟨V,t,s,len⟩ := crossingSegment h.1 ab bc cd (Nat.le_of_lt dm) ac bd u v
  have z := h.2 V t s
  omega

theorem minimalSingle (sg : Simple G) (sh : Simple H) (h : MinimalTrail G H W) :
    ∃ i, i < W.edges.length ∧ ∀ j, j < W.edges.length → walkAt W i = walkAt W j → i = j := by
  rcases crossingOrSingleTrail sg sh h.1 with t | ⟨a,b,c,d,ab,bc,cd,dm,ac,bd⟩
  · exact t
  · exact False.elim (minimalNoCross h ab bc cd dm ac bd)

end TraceCounter
