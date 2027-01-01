/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterInduction
public import LeanPool.SignedSwitchChoices.TraceCounterPivot

/-!
# Exact distance under simple two-edge switches

An implementation of the maximum-circuit formula of Will, Erdős,
Király and Miklós, and Bereg and Ito. Vertices are labelled.
Reordering the edge list incurs no cost.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H : Graph n} {W : Walk n} {P : List (Walk n)} {p k : Nat}

private theorem singleUpper (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hp : Partition G H [W]) (h : Maximum G H 1)
    (ih : Smaller n (diff G H).length) :
    ∃ k, Reaches G H k ∧ k + 1 ≤ half G H := by
  have t := oneMinimal sg sh hd h hp
  have u : W.edges.Perm (diff G H) := by simpa using hp.2.2
  have size := u.length_eq
  have bound := four_le t.1
  by_cases short : (diff G H).length = 4
  · refine ⟨1,fourStep sg sh hd short,?_⟩
    unfold half
    omega
  obtain ⟨a,b,c,d,hn,off,col⟩ := pivotThree sg sh t.1 (by omega)
    (minimalSingle sg sh t) (fun _ _ => minimalParity t)
  have ad : edge a d ∉ diff G H := fun e => off (u.mem_iff.mpr e)
  exact eitherUpper sg sh hd hn ad col (by omega) ih

private theorem optimalUpper (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (ih : Smaller n (diff G H).length) :
    ∃ k, Reaches G H k ∧ k + p ≤ half G H := by
  obtain ⟨Q,q,rfl⟩ := m.1
  cases Q with
  | nil =>
    have size := q.2.2.length_eq.symm
    exact ⟨0, emptyStep sg sh size, Nat.zero_le _⟩
  | cons W Q =>
    cases Q with
    | nil => exact singleUpper sg sh hd q m ih
    | cons V P => exact manyUpper sg sh hd q ih

private theorem allShorter (n bound : Nat) : Smaller n bound := by
  induction bound with
  | zero =>
    intro G H P small
    omega
  | succ d ih =>
    intro G H P small sg sh hd hp
    have short : Smaller n (diff G H).length := by
      intro X Y Q lt
      exact ih (X := X) (Y := Y) (Q := Q) (by omega)
    obtain ⟨q,m⟩ := maximumExists sg sh hd
    obtain ⟨k,r,le⟩ := optimalUpper sg sh hd m short
    have top := m.2 P hp
    exact ⟨k,r,by omega⟩

/-- Any partition gives an upper bound on distance. -/
theorem pathUpper (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hp : Partition G H P) : ∃ k, Reaches G H k ∧ k + P.length ≤ half G H :=
  allShorter n ((diff G H).length+1) (Nat.lt_succ_self _) sg sh hd hp

/-- The endpoint lists may enumerate the edges in any order. -/
def Distance (G H : Graph n) (k : Nat) : Prop :=
  Reaches G H k ∧ ∀ j, Reaches G H j → k ≤ j

/-- The switch distance is exactly r-p. The additive form certifies
that no natural-number subtraction has truncated. -/
theorem exactDistance (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) : ∃ k, Distance G H k ∧ k + p = half G H := by
  obtain ⟨P,hp,rfl⟩ := m.1
  obtain ⟨k,r,u⟩ := pathUpper sg sh hd hp
  have lo := r.lower sg sh hd m
  unfold potential at lo
  refine ⟨k,⟨r,?_⟩,by omega⟩
  intro j s
  have low := s.lower sg sh hd m
  unfold potential at low
  omega

theorem distanceIff (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (k : Nat) :
    Distance G H k ↔ k + p = half G H := by
  obtain ⟨j,d,e⟩ := exactDistance sg sh hd m
  constructor
  · intro t
    have a := t.2 _ d.1
    have b := d.2 _ t.1
    omega
  · intro h
    rwa [show k = j by omega]

/-- The full formula with both extrema attained. -/
theorem distanceFormula (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H) :
    ∃ p k, Maximum G H p ∧ Distance G H k ∧ (k : Int) = potential G H p := by
  obtain ⟨p,h⟩ := maximumExists sg sh hd
  obtain ⟨k,d,e⟩ := exactDistance sg sh hd h
  refine ⟨p,k,h,d,?_⟩
  unfold potential
  omega

/-- If the graphs differ as edge sets, a shortest path can end at
the given enumeration of the target without a final reordering. -/
theorem shortestPath (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (ne : ¬ G.Perm H) (m : Maximum G H p) :
    ∃ k, SwitchPath G H k ∧ k + p = half G H ∧
      ∀ j, SwitchPath G H j → k ≤ j := by
  obtain ⟨k,d,e⟩ := exactDistance sg sh hd m
  have pos : 0 < k := by
    cases k with
    | zero => exact False.elim (ne (reachesZero.mp d.1))
    | succ => omega
  exact ⟨k, d.1.toPath pos,e,fun j s => d.2 j (Reaches.ofPath s)⟩

end TraceCounter
