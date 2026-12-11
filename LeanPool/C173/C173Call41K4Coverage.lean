/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41K4Signature

/-! The exact four physical slots at each original center force a complete
row to use one of the six signatures, with no identity factors. -/

@[expose] public section
namespace C173.Call41

open Call35 (Atom Color Row usedLabels quarticCenters coloredRows staticK4Signatures)

/-- Count all identity factors, including self-pairs. -/
def identityCount (r : Row (Fin 4)) : Nat :=
  r.countP (fun a ↦ match a with | .pair .identity _ _ => true | _ => false)

/-- Count identity self-pairs consuming two occurrences of the same label. -/
def selfIdentityCount (v : Fin 4) (r : Row (Fin 4)) : Nat :=
  r.countP (fun a ↦ a == .pair .identity v v)

/-- List one partner for each adjacency factor incident to a given label. -/
def incidentPartners (v : Fin 4) (r : Row (Fin 4)) : List (Fin 4) :=
  r.filterMap (fun a ↦ match a with
    | .pair .adjacency i j => if i = v then some j else if j = v then some i else none
    | _ => none)

/-- The center's adjacency requirements and identity self-pairs use
disjoint occurrences of that center in the original physical row. -/
theorem incident_capacity (v : Fin 4) (r : Row (Fin 4)) :
    (incidentPartners v r).length + 2 * selfIdentityCount v r ≤ (usedLabels r).count v := by
  induction r with
  | nil => exact Nat.le_refl 0
  | cons a r ih =>
    cases a with
    | mean i =>
      by_cases hi : i = v <;>
        simp [incidentPartners, selfIdentityCount, usedLabels, hi] at ih ⊢ <;> omega
    | pair k i j =>
      cases k with
      | identity =>
        by_cases hi : i = v <;> by_cases hj : j = v <;>
          simp [incidentPartners, selfIdentityCount, usedLabels, hi, hj] at ih ⊢ <;> omega
      | adjacency =>
        by_cases hi : i = v <;> by_cases hj : j = v <;>
          simp [incidentPartners, selfIdentityCount, usedLabels, hi, hj] at ih ⊢ <;> omega
      | free =>
        by_cases hi : i = v <;> by_cases hj : j = v <;>
          simp [incidentPartners, selfIdentityCount, usedLabels, hi, hj] at ih ⊢ <;> omega

private theorem partner_present (r : Row (Fin 4)) (v w : Fin 4) (hvw : v ≠ w)
    (h : originalEdge r v w) : w ∈ incidentPartners v r := by
  apply List.mem_filterMap.2
  rcases h with h | h
  · exact ⟨_,h,by simp⟩
  · exact ⟨_,h,by simp [Ne.symm hvw]⟩

private theorem originalEdge_symm (r : Row (Fin 4)) (i j : Fin 4) :
    originalEdge r i j ↔ originalEdge r j i := by unfold originalEdge; exact or_comm

private theorem literalK4_original_ne (r : Row (Fin 4)) (h : literalK4 r)
    (i j : Fin 4) (hn : i ≠ j) : originalEdge r i j := by
  rcases Nat.lt_trichotomy i.val j.val with hlt | he | hgt
  · exact h.2.2 i j hlt
  · exact (hn (Fin.ext he)).elim
  · exact (originalEdge_symm r i j).2 (h.2.2 j i hgt)

private theorem three_partners (r : Row (Fin 4)) (h : literalK4 r) (v : Fin 4) :
    3 ≤ (incidentPartners v r).length := by
  let others := (List.finRange 4).filter (fun w ↦ decide (w ≠ v))
  have hn : ∀ v : Fin 4, ((List.finRange 4).filter (fun w ↦ decide (w ≠ v))).Nodup := by
    decide
  have hl : ∀ v : Fin 4, ((List.finRange 4).filter (fun w ↦ decide (w ≠ v))).length = 3 := by
    decide
  rw [← hl v]
  apply List.Nodup.length_le_of_subset (hn v)
  intro w hw
  have hne := of_decide_eq_true (List.mem_filter.1 hw).2
  exact partner_present r v w (Ne.symm hne) (literalK4_original_ne r h v w (Ne.symm hne))

/-- All four appearances of each center are the literal quartic list. -/
theorem quarticCenters_four_counts : ∀ v : Fin 4, (quarticCenters 4).count v = 4 := by decide

/-- A complete generated row cannot use any identity: distinct ones fail
the row test, and a self-pair would need five legs at its center. -/
theorem complete_generated_no_identity {r : Row (Fin 4)}
    (hr : r ∈ coloredRows 16 (quarticCenters 4)) (hk : literalK4 r) (i j : Fin 4) :
    Atom.pair .identity i j ∉ r := by
  intro he
  have hij := hk.1 i j he
  subst j
  have ha := incident_capacity i r
  have hb := three_partners r hk i
  have hc := (Call35.coloredRows_preserve_occurrences hr).count_eq i
  have hd := quarticCenters_four_counts i
  have hs : 0 < selfIdentityCount i r := by
    apply List.countP_pos_iff.2
    exact ⟨_,he,by simp⟩
  omega

/-- List each adjacency factor with its endpoints in the fixed increasing
order. Its multiplicity is the actual repeated adjacency count. -/
def literalAdjEdges (r : Row (Fin 4)) : List (Fin 4 × Fin 4) :=
  r.filterMap fun a ↦ match a with
  | .pair .adjacency i j => if i < j then some (i,j) else some (j,i)
  | _ => none

private theorem literalAdjEdges_length (r : Row (Fin 4)) :
    (literalAdjEdges r).length = (rowSignature r).2.1 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | mean i => exact ih
    | pair k i j =>
      cases k with
      | identity => exact ih
      | adjacency =>
        by_cases h : i < j <;> simp [literalAdjEdges, rowSignature, h] at ih ⊢ <;> omega
      | free => exact ih

private theorem has_all_six_edges (r : Row (Fin 4)) (h : literalK4 r) :
    6 ≤ (rowSignature r).2.1 := by
  have hp : initialEdges.Nodup := by decide
  have hc : initialEdges.length = 6 := rfl
  have hm : ∀ i j : Fin 4, (i,j) ∈ initialEdges ↔ i < j := by decide
  rw [← literalAdjEdges_length, ← hc]
  apply List.Nodup.length_le_of_subset hp
  rintro ⟨i,j⟩ hij
  have hlt := (hm i j).1 hij
  have hgt : ¬j < i := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
  apply List.mem_filterMap.2
  rcases h.2.2 i j hlt with ha | ha
  · exact ⟨_,ha,by simp [hlt]⟩
  · exact ⟨_,ha,by simp [hgt]⟩

private theorem length_count_balance (r : Row (Fin 4)) :
    (usedLabels r).length = (rowSignature r).1 +
      2 * ((rowSignature r).2.1 + (rowSignature r).2.2 + identityCount r) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | mean i => simp [usedLabels, rowSignature, identityCount] at ih ⊢; omega
    | pair k i j =>
      cases k <;> simp [usedLabels, rowSignature, identityCount] at ih ⊢ <;> omega

private theorem identityCount_zero_of_complete {r : Row (Fin 4)}
    (hr : r ∈ coloredRows 16 (quarticCenters 4)) (hk : literalK4 r) :
    identityCount r = 0 := by
  by_cases hp : identityCount r = 0
  · exact hp
  have hh : 0 < identityCount r := by omega
  exfalso
  obtain ⟨a,ha,hb⟩ := List.countP_pos_iff.1 hh
  cases a with
  | mean => cases hb
  | pair k i j =>
    cases k with
    | identity => exact complete_generated_no_identity hr hk i j ha
    | adjacency => cases hb
    | free => cases hb

/-- The six printed signatures exhaust the complete literal quartic rows.
This is a structural proof rather than an unbudgeted count or a heuristic
capacity check. -/
theorem complete_generated_signature {r : Row (Fin 4)}
    (hr : r ∈ coloredRows 16 (quarticCenters 4)) (hk : literalK4 r) :
    rowSignature r ∈ staticK4Signatures := by
  have ha := has_all_six_edges r hk
  have hi := identityCount_zero_of_complete hr hk
  have hl := (Call35.coloredRows_preserve_occurrences hr).length_eq
  change (usedLabels r).length = 16 at hl
  have hb := length_count_balance r
  rw [hl,hi] at hb
  rcases hs : rowSignature r with ⟨m,a,c⟩
  rw [hs] at ha hb
  dsimp at ha hb
  simp only [staticK4Signatures, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

end C173.Call41
