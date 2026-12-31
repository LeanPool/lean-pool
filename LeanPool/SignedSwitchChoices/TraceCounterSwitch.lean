/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCore

/-!
# Degree preservation and discrepancy accounting for one switch

The four switched pairs are recovered as a permutation of the difference
of discrepancies. Lists are compared up to permutation throughout, so no
sorting hypothesis beyond the endpoint convention in Simple is needed.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H : Graph n} {a b c d : Fin n}

private theorem redMemExact (e : Edge n) :
    e ∈ red G H ↔ e ∈ G ∧ e ∉ H := by
  simp [red]

private theorem diffMemExact (e : Edge n) :
    e ∈ diff G H ↔ (e ∈ G ∧ e ∉ H) ∨ (e ∈ H ∧ e ∉ G) := by
  simp [diff, blue, red]

theorem diffNodup (hg : G.Nodup) (hh : H.Nodup) : (diff G H).Nodup := by
  unfold diff blue red
  refine List.nodup_append.mpr
    ⟨List.filter_sublist.nodup hg, List.filter_sublist.nodup hh, ?_⟩
  intro e he f hf eq
  subst f
  exact ((redMemExact (G := G) (H := H) e).mp he).2
    ((redMemExact (G := H) (H := G) e).mp hf).1

theorem simpleDiff (hg : Simple G) (hh : Simple H) : Simple (diff G H) := by
  refine ⟨diffNodup hg.1 hh.1, ?_⟩
  intro e he
  rcases (diffMemExact e).mp he with t | t
  · exact hg.2 e t.1
  · exact hh.2 e t.1

private def commonPart (G H : Graph n) : Graph n :=
  G.filter (fun e => decide (e ∈ H))

private theorem splitRed (hg : G.Nodup) (H : Graph n) :
    G.Perm (red G H ++ commonPart G H) := by
  have nd : (red G H ++ commonPart G H).Nodup := by
    unfold red commonPart
    refine List.nodup_append.mpr
      ⟨List.filter_sublist.nodup hg, List.filter_sublist.nodup hg, ?_⟩
    intro e he f hf eq
    subst f
    exact ((redMemExact (G := G) (H := H) e).mp he).2
      (of_decide_eq_true (List.mem_filter.mp hf).2)
  apply (List.perm_ext_iff_of_nodup hg nd).mpr
  intro e
  by_cases h : e ∈ H <;> simp [red, commonPart, h]

private theorem commonSwap (hg : G.Nodup) (hh : H.Nodup) :
    (commonPart G H).Perm (commonPart H G) := by
  unfold commonPart
  apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hg)
    (List.filter_sublist.nodup hh)).mpr
  intro e
  simp [and_comm]

private theorem degreePermute (p : G.Perm H) (v : Fin n) :
    degree G v = degree H v :=
  (p.filter (fun e : Edge n => decide (e.1 = v ∨ e.2 = v))).length_eq

private theorem degreeAppendExact (G H : Graph n) (v : Fin n) :
    degree (G ++ H) v = degree G v + degree H v := by
  simp only [degree, List.filter_append, List.length_append]

/-- Cancelling the common edges preserves the equality at every vertex. -/
theorem balancedOfDegrees (hg : Simple G) (hh : Simple H) (h : SameDegrees G H) :
    Balanced G H := by
  intro v
  have left := degreePermute (splitRed hg.1 H) v
  have right := degreePermute (splitRed hh.1 G) v
  rw [degreeAppendExact, degreePermute (commonSwap hg.1 hh.1) v] at left
  rw [degreeAppendExact] at right
  have equal := h v
  unfold blue
  omega

/-- The identity holds for arbitrary duplicate-free lists, before
requiring a degree constraint or specifying any switched pairs. -/
theorem diffSizeIdentity (hg : G.Nodup) (hh : H.Nodup) :
    G.length + (diff G H).length = H.length + 2 * (red G H).length := by
  have left := (splitRed hg H).length_eq
  have right := (splitRed hh G).length_eq
  have equal := (commonSwap hg hh).length_eq
  rw [List.length_append] at left right
  rw [diff, List.length_append, blue]
  omega

private theorem incidentEnds (a b v : Fin n) :
    ((edge a b).1 = v ∨ (edge a b).2 = v) ↔ a = v ∨ b = v := by
  unfold edge
  split
  · rfl
  · exact or_comm

private theorem switchDistinct (h : [a,b,c,d].Nodup) :
    a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ b ≠ d ∧ b ≠ c := by
  obtain ⟨na, h⟩ := List.nodup_cons.mp h
  obtain ⟨nb, h⟩ := List.nodup_cons.mp h
  have nc := (List.nodup_cons.mp h).1
  exact ⟨fun e => na (by simp [e]), fun e => nc (by simp [e]),
    fun e => na (by simp [e]), fun e => nb (by simp [e]), fun e => nb (by simp [e])⟩

/-- Both graphs have the same residual list after the two pairs
distinguished by the switch are moved to the front. -/
theorem switchSplit (s : Switch G G' a b c d) :
    ∃ R : Graph n, G.Perm (edge a b :: edge c d :: R) ∧
      G'.Perm (edge a c :: edge b d :: R) := by
  obtain ⟨hn,hab,hcd,_,_,p⟩ := s
  obtain ⟨_,_,ac,_,bc⟩ := switchDistinct hn
  have ne : edge c d ≠ edge a b := by
    intro eq
    have hc := (incidentEnds c d c).mpr (.inl rfl)
    rw [eq,incidentEnds] at hc
    exact hc.elim ac bc
  have after : edge c d ∈ G.erase (edge a b) := (List.mem_erase_of_ne ne).mpr hcd
  exact ⟨_,(List.perm_cons_erase hab).trans
    (List.Perm.cons _ (List.perm_cons_erase after)),p⟩

private theorem degreeWithEdge (ab : a ≠ b) (R : Graph n) (v : Fin n) :
    degree (edge a b :: R) v =
      degree R v + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  unfold degree
  rw [List.filter_cons]
  by_cases ha : a = v
  · have hb : b ≠ v := fun e => ab (ha.trans e.symm)
    simp [incidentEnds, ha, hb]
  · by_cases hb : b = v <;> simp [incidentEnds, ha, hb]

theorem switchDegrees (s : Switch G G' a b c d) : SameDegrees G G' := by
  obtain ⟨R,p,q⟩ := switchSplit s
  obtain ⟨ab,cd,ac,bd,_⟩ := switchDistinct s.1
  intro v
  rw [degreePermute p v, degreePermute q v]
  rw [degreeWithEdge ab, degreeWithEdge cd, degreeWithEdge ac, degreeWithEdge bd]
  omega

theorem switchChecks (h : Instance G G' H a b c d) : Checks G G' H := by
  obtain ⟨hg,hg',hh,old,s⟩ := h
  have same := switchDegrees s
  have newEq : SameDegrees G' H := fun v => (same v).symm.trans (old v)
  exact ⟨same,newEq,balancedOfDegrees hg hh old,balancedOfDegrees hg' hh newEq⟩

private theorem redFront {R : Graph n} {x y u v : Edge n}
    (p : G.Perm (x :: y :: R)) (q : H.Perm (u :: v :: R))
    (nx : x ∉ H) (ny : y ∉ H) : (red G H).Perm [x,y] := by
  have clean : R.filter (fun e => decide (e ∉ H)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have mem : e ∈ H := q.mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    simp [mem]
  unfold red
  have perm := p.filter (fun e => decide (e ∉ H))
  simpa only [List.filter_cons, decide_eq_true_eq, nx, ny, not_false_eq_true,
    ite_true, clean] using perm

/-- The actual difference before and after a legal switch consists
of the two removed pairs followed, up to permutation, by the two added ones. -/
theorem switchPairs (hg : Simple G) (s : Switch G G' a b c d) :
    (diff G G').Perm [edge a b, edge c d, edge a c, edge b d] := by
  obtain ⟨R,p,q⟩ := switchSplit s
  obtain ⟨_,hab,hcd,nac,nbd,_⟩ := s
  obtain ⟨first,tail⟩ := List.nodup_cons.mp (p.nodup hg.1)
  have second := (List.nodup_cons.mp tail).1
  have absent (e : Edge n) (inG : e ∈ G) (away : e ∉ R) : e ∉ G' := by
    intro he
    rcases List.mem_cons.mp (q.mem_iff.mp he) with ac | rest
    · exact nac (ac ▸ inG)
    rcases List.mem_cons.mp rest with bd | hr
    · exact nbd (bd ▸ inG)
    · exact away hr
  have lost := redFront p q
    (absent _ hab (fun h => first (List.mem_cons_of_mem _ h))) (absent _ hcd second)
  have gained := redFront q p nac nbd
  exact lost.append gained

/-- Taking symmetric differences against the same target twice cancels
the target. This lemma is purely set-theoretic on duplicate-free edge lists. -/
theorem diffCancelTarget (hg : G.Nodup) (hg' : G'.Nodup) (hh : H.Nodup) :
    (diff (diff G' H) (diff G H)).Perm (diff G G') := by
  apply (List.perm_ext_iff_of_nodup (diffNodup (diffNodup hg' hh) (diffNodup hg hh))
    (diffNodup hg hg')).mpr
  intro e
  by_cases g : e ∈ G <;> by_cases g' : e ∈ G' <;> by_cases t : e ∈ H <;>
    simp [diffMemExact, g, g', t]

theorem switchToggle (h : Instance G G' H a b c d) :
    (diff (diff G' H) (diff G H)).Perm [edge a b,edge c d,edge a c,edge b d] :=
  (diffCancelTarget h.1.1 h.2.1.1 h.2.2.1.1).trans (switchPairs h.1 h.2.2.2.2)

/-- With W = D' \ D, this is |D'| + 4 = |D| + 2 |W|. -/
theorem switchDiffSize (h : Instance G G' H a b c d) :
    (diff G' H).length + 4 =
      (diff G H).length + 2 * (red (diff G' H) (diff G H)).length := by
  have size := diffSizeIdentity (diffNodup h.2.1.1 h.2.2.1.1)
    (diffNodup h.1.1 h.2.2.1.1)
  rw [(switchToggle h).length_eq] at size
  exact size

/-- The half-size identity in additive form avoids truncated subtraction. -/
theorem switchHalfSize (h : Instance G G' H a b c d) :
    half G' H + 2 = half G H + (red (diff G' H) (diff G H)).length := by
  have size := switchDiffSize h
  unfold half
  omega

/-- Only this natural-number inequality remains after accounting for W. -/
theorem switchStepIff (h : Instance G G' H a b c d) (p q : Nat) :
    Step G G' H p q ↔ q + 1 ≤ p + (red (diff G' H) (diff G H)).length := by
  have size := switchHalfSize h
  unfold Step potential
  omega

end TraceCounter
