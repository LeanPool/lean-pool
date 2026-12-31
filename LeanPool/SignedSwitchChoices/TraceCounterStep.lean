/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterKeep
public import LeanPool.SignedSwitchChoices.TraceCounterComplete
public import LeanPool.SignedSwitchChoices.TraceCounterSwitch

/-!
# A one-step potential bound without pairing assumptions

The old and new differences are taken against the same target.
When two distinct newly gained discrepancy edges share a trail
of an optimal partition, the potential cannot decrease.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H : Graph n} {P : List (Walk n)} {a b c d : Fin n}
  {p q : Nat} {e f : Edge n}

/-- A multiple hit among the new edges prevents a strict decrease.
The partition after the switch need not even be maximizing here. -/
theorem sharedPotential (h : Instance G G' H a b c d)
    (m : Maximum G H p) (hp : Partition G' H P)
    (he : e ∈ red (diff G' H) (diff G H)) (hf : f ∈ red (diff G' H) (diff G H))
    (ne : e ≠ f) (t : Together P e f) :
    potential G H p ≤ potential G' H P.length := by
  obtain ⟨Q,fam,count,edges⟩ := keepTogether hp he hf ne t
  obtain ⟨le,eq⟩ := compareFamily h.1 h.2.2.1 h.2.2.2.1 m fam
  have size := switchDiffSize h
  have halfSize := switchHalfSize h
  have sub : [e,f] ⊆ red (diff G' H) (diff G H) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact he
    · rw [List.mem_singleton.mp hu]
      exact hf
  have nd : [e,f].Nodup := by simp [ne]
  have two : 2 ≤ (red (diff G' H) (diff G H)).length := nd.length_le_of_subset sub
  unfold potential
  by_cases k : Q.length = p
  · specialize eq k
    omega
  · omega

/-- Lemma 6 with the maximum-partition definition of page 627. -/
theorem lemmaSix (h : Instance G G' H a b c d) : MaxStep G G' H := by
  intro p q m t
  obtain ⟨P,hp,rfl⟩ := t.1
  obtain ⟨Q,fam,count,edges⟩ := keepFamily (G := G) hp
  obtain ⟨le,eq⟩ := compareFamily h.1 h.2.2.1 h.2.2.2.1 m fam
  have size := switchDiffSize h
  apply (switchStepIff h p P.length).mpr
  by_cases k : Q.length = p
  · specialize eq k
    omega
  · omega

/-- Explicit witnesses rule out an empty-extremum interpretation. -/
theorem attainedStep (h : Instance G G' H a b c d) :
    ∃ p q, Maximum G H p ∧ Maximum G' H q ∧ Step G G' H p q := by
  obtain ⟨p,hp⟩ := maximumExists h.1 h.2.2.1 h.2.2.2.1
  obtain ⟨q,hq⟩ := maximumExists h.2.1 h.2.2.1 (switchChecks h).2.1
  exact ⟨p,q,hp,hq,lemmaSix h p q hp hq⟩

end TraceCounter
