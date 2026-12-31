/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterPeelCore

/-!
# Splitting a partition at a prescribed trail

A prefix of any alternating-trail partition can be flipped in its
entirety. The two graph differences along the resulting factorization
are partitioned by the prefix and suffix respectively.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G H T U V : Graph n} {W : Walk n} {P Q : List (Walk n)}

theorem peelTrail (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (tw : Trail G H W) :
    let T := flip G W.edges
    Simple T ∧ SameDegrees G T ∧ SameDegrees T H ∧ Partition G T [W] ∧
    (diff T H).Perm (red (diff G H) W.edges) := by
  have f : Family G H [W] := familyOf (by simpa using tw) (by simpa using tw.1)
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    peelFamily sg sh hd f

private theorem peelComplement (nd : (U ++ V).Nodup) (q : (U ++ V).Perm T) :
    (red T U).Perm V := by
  obtain ⟨_,nv,dis⟩ := List.nodup_append.mp nd
  unfold red
  apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (q.nodup nd)) nv).mpr
  intro e
  rw [List.mem_filter, decide_eq_true_iff, ← q.mem_iff, List.mem_append]
  exact ⟨fun h => h.1.resolve_left h.2,
    fun h => ⟨Or.inr h, fun left => dis e left e h rfl⟩⟩

/-- Includes empty prefixes, empty suffixes and the empty partition. -/
theorem peelPartitionAppend (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hp : Partition G H (P ++ Q)) :
    let T := flip G (P.flatMap Walk.edges)
    Simple T ∧ SameDegrees G T ∧ SameDegrees T H ∧
    Partition G T P ∧ Partition T H Q := by
  have nd := hp.2.1
  have q := hp.2.2
  rw [List.flatMap_append] at nd q
  have parts := List.nodup_append.mp nd
  have f : Family G H P :=
    familyOf (fun W hw => hp.1 W (List.mem_append_left _ hw)) parts.1
  obtain ⟨st,gt,th,prefixPart,rem⟩ := peelFamily sg sh hd f
  have suffixPerm := (peelComplement nd q).symm.trans rem.symm
  refine ⟨st,gt,th,prefixPart,?_,parts.2.1,suffixPerm⟩
  intro W hw
  apply keepTrail (hp.1 W (List.mem_append_right _ hw))
  intro e he
  exact suffixPerm.mem_iff.mp (List.mem_flatMap.mpr ⟨W,hw,he⟩)

theorem peelPartition (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hp : Partition G H (W :: P)) :
    let T := flip G W.edges
    Simple T ∧ SameDegrees G T ∧ SameDegrees T H ∧
    Partition G T [W] ∧ Partition T H P := by
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    peelPartitionAppend (P := [W]) (Q := P) sg sh hd hp

private theorem pairedLength {R B E : Graph n} (h : pairs R B E = true) :
    E.length % 2 = 0 := by
  induction E using pairs.induct with
  | case1 => rfl
  | case2 => simp [pairs] at h
  | case3 a b rest ih =>
    simp [pairs] at h
    have tail := ih h.2
    simp only [List.length_cons]
    omega

/-- No rounding loss occurs when averaging the edge counts, since
the first trail consists of complete pairs. -/
theorem peelHalf (hp : Partition G H (W :: P)) (hW : Partition G T [W])
    (hP : Partition T H P) : half G H = half G T + half T H := by
  have even : W.edges.length % 2 = 0 := by
    rcases (hp.1 W (List.mem_cons_self ..)).2 with h | h <;> exact pairedLength h
  unfold half
  rw [← hp.2.2.length_eq, ← hW.2.2.length_eq, ← hP.2.2.length_eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  omega

end TraceCounter
