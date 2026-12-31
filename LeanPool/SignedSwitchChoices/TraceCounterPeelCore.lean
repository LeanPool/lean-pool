/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterFlip

/-!
# Flipping a family of alternating trails

A family is allowed to leave some discrepancy edges unused. After
flipping its edges, the other discrepancies are precisely the unused
ones, with their old colours. Equality of degrees follows from balance
of this residual discrepancy.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G H U : Graph n} {W : Walk n} {P : List (Walk n)}

private theorem peelDegreePerm (q : G.Perm H) (v : Fin n) :
    degree G v = degree H v :=
  (q.filter (fun e : Edge n => decide (e.1 = v ∨ e.2 = v))).length_eq

private def commonEdges (G H : Graph n) : Graph n :=
  G.filter (fun e => decide (e ∈ H))

private theorem degreeParts (G H : Graph n) (v : Fin n) :
    degree (commonEdges G H) v + degree (red G H) v = degree G v := by
  have perm : (commonEdges G H ++ red G H).Perm G := by
    simpa only [commonEdges, red, decide_not] using
      List.filter_append_perm (fun e => decide (e ∈ H)) G
  simpa only [degree, List.filter_append, List.length_append] using peelDegreePerm perm v

/-- Converse of balancedOfDegrees. Common edges contribute the same
degrees on both sides even when the edge lists are ordered differently. -/
theorem degreesOfBalanced (sg : Simple G) (sh : Simple H) (bal : Balanced G H) :
    SameDegrees G H := by
  have perm : (commonEdges G H).Perm (commonEdges H G) := by
    unfold commonEdges
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup sg.1)
      (List.filter_sublist.nodup sh.1)).mpr
    intro e
    simp only [List.mem_filter, decide_eq_true_iff]
    exact and_comm
  intro v
  have left := degreeParts G H v
  rw [peelDegreePerm perm v, bal v] at left
  exact left.symm.trans (degreeParts H G v)

theorem trailSwap (h : Trail G H W) : Trail H G W :=
  ⟨h.1, Or.symm h.2⟩

theorem simpleFamilyEdges (sg : Simple G) (sh : Simple H) (f : Family G H P) :
    Simple (P.flatMap Walk.edges) :=
  ⟨f.2.1, fun e he => (simpleDiff sg sh).2 e (f.2.2 he)⟩

/-- Symmetric difference with the flipped graph recovers precisely the
family. Its old colouring is forced by the unchanged source graph. -/
theorem familyFlipPartition (sg : Simple G) (f : Family G H P) :
    Partition G (flip G (P.flatMap Walk.edges)) P := by
  let U := P.flatMap Walk.edges
  have q : U.Perm (diff G (flip G U)) := (flipDiff sg.1 f.2.1).symm
  refine ⟨?_, f.2.1, q⟩
  intro T ht
  have sub : T.edges ⊆ diff (flip G U) G := by
    intro e he
    have mem := q.mem_iff.mp (List.mem_flatMap.mpr ⟨T,ht,he⟩)
    exact (discrepancy e).mpr (Or.symm ((discrepancy e).mp mem))
  exact trailSwap (keepTrail (trailSwap (f.1 T ht)) sub)

/-- Toggling only discrepancies deletes them from the two colour lists. -/
theorem flipResidue (sg : Simple G) (sh : Simple H) (su : Simple U)
    (sub : U ⊆ diff G H) :
    (red (flip G U) H).Perm (red (red G H) U) ∧
    (blue (flip G U) H).Perm (red (blue G H) U) := by
  have st := simpleFlip sg su
  have condition (e : Edge n) : e ∈ U → (e ∈ G ∧ e ∉ H) ∨ (e ∈ H ∧ e ∉ G) :=
    fun he => (discrepancy e).mp (sub he)
  constructor
  · apply (List.perm_ext_iff_of_nodup (simpleRed st H).1
      (simpleRed (simpleRed sg H) U).1).mpr
    intro e
    have cond := condition e
    by_cases g : e ∈ G <;> by_cases h : e ∈ H <;> by_cases u : e ∈ U <;>
      simp [red, flipMem, g, h, u] at cond ⊢
  · unfold blue
    apply (List.perm_ext_iff_of_nodup (simpleRed sh (flip G U)).1
      (simpleRed (simpleRed sh G) U).1).mpr
    intro e
    have cond := condition e
    by_cases g : e ∈ G <;> by_cases h : e ∈ H <;> by_cases u : e ∈ U <;>
      simp [red, flipMem, g, h, u] at cond ⊢

private theorem peelRedAppend (A B U : Graph n) :
    red (A ++ B) U = red A U ++ red B U := by
  simp only [red, List.filter_append]

/-- Interpolate through any partial family, including the empty one. -/
theorem peelFamily (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (f : Family G H P) :
    let T := flip G (P.flatMap Walk.edges)
    Simple T ∧ SameDegrees G T ∧ SameDegrees T H ∧ Partition G T P ∧
    (diff T H).Perm (red (diff G H) (P.flatMap Walk.edges)) := by
  let U := P.flatMap Walk.edges
  have su : Simple U := simpleFamilyEdges sg sh f
  have st := simpleFlip sg su
  obtain ⟨r,b⟩ := flipResidue sg sh su f.2.2
  have bal : Balanced (flip G U) H := by
    intro v
    rw [peelDegreePerm r, peelDegreePerm b]
    exact residualBalance sg sh hd f.1 f.2.1 v
  have same := degreesOfBalanced st sh bal
  refine ⟨st, fun v => (hd v).trans (same v).symm, same, familyFlipPartition sg f, ?_⟩
  unfold diff
  rw [peelRedAppend]
  exact r.append b

end TraceCounter
