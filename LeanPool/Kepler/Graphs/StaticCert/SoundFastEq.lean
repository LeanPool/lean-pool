/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundMirror

/-!
# Sound Fast Eq

Stage M3.4: Exact Equivalence Between Fast Kernel Checkers (`Checker.lean`) and
  Reference Definitions (`Defs.lean`), plus `ArchTree` & `StaticCertMap` Lemmas
  (`Kepler.Graphs.StaticCert.SoundFastEq`).
  True Standard Three: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

/-! ## §1 `ArchTree` & `StaticCertMap` Lemmas -/

theorem archTree_toListAux_append (t : ArchTree) (acc : List (List (List ℕ))) :
    t.toListAux acc = t.toListAux [] ++ acc := by
  induction t generalizing acc with
  | empty => rfl
  | leaf g => rfl
  | node l r ihl ihr =>
    simp only [ArchTree.toListAux]
    rw [ihl (r.toListAux acc), ihr acc, ihl (r.toListAux []), List.append_assoc]

theorem archTree_getAt_mem {d : ℕ} {t : ArchTree} {idx : ℕ} {a : List (List ℕ)}
    (h : t.getAt d idx = some a) : a ∈ t.toListAux [] := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf g =>
      simp only [ArchTree.getAt, Option.some.injEq] at h
      subst h; simp [ArchTree.toListAux]
    | empty | node _ _ => simp [ArchTree.getAt] at h
  | succ d ih =>
    cases t with
    | node l r =>
      simp only [ArchTree.getAt] at h
      rw [ArchTree.toListAux, archTree_toListAux_append, List.mem_append]
      split at h
      · exact Or.inl (ih h)
      · exact Or.inr (ih h)
    | empty | leaf _ => simp [ArchTree.getAt] at h

private theorem StaticCertMap.getAux_empty (fuel k : ℕ) :
    StaticCertMap.getAux fuel .empty k = none := by
  cases fuel <;> rfl

theorem StaticCertMap.getAux_setAux_mem {fuel : ℕ} {m : StaticCertMap} {k k' : ℕ} {P Q : PeelState}
    (h : (m.setAux fuel k P).getAux fuel k' = some Q) :
    Q = P ∨ m.getAux fuel k' = some Q := by
  induction fuel generalizing m k k' with
  | zero => simp [StaticCertMap.getAux] at h
  | succ f ih =>
    cases m with
    | empty =>
      simp only [StaticCertMap.setAux] at h
      split at h
      · simp only [StaticCertMap.getAux] at h
        split at h
        · cases h; exact Or.inl rfl
        · split at h <;> rw [StaticCertMap.getAux_empty] at h <;> cases h
      · split at h <;> simp only [StaticCertMap.getAux] at h
        · split at h
          · cases h
          · split at h
            · rcases ih h with rfl | h0
              · exact Or.inl rfl
              · rw [StaticCertMap.getAux_empty] at h0
                cases h0
            · rw [StaticCertMap.getAux_empty] at h; cases h
        · split at h
          · cases h
          · split at h
            · rw [StaticCertMap.getAux_empty] at h; cases h
            · rcases ih h with rfl | h0
              · exact Or.inl rfl
              · rw [StaticCertMap.getAux_empty] at h0
                cases h0
    | node v l r =>
      simp only [StaticCertMap.setAux] at h
      split at h
      · simp only [StaticCertMap.getAux] at h ⊢
        split_ifs at h ⊢ <;> first | (cases h; exact Or.inl rfl) | exact Or.inr h
      · split at h <;> simp only [StaticCertMap.getAux] at h ⊢ <;> split_ifs at h ⊢ <;>
          first | exact Or.inr h | exact ih h

theorem StaticCertMap.get_set_mem {m : StaticCertMap} {k k' : ℕ} {P Q : PeelState}
    (h : (m.set k P).get k' = some Q) : Q = P ∨ m.get k' = some Q :=
  StaticCertMap.getAux_setAux_mem h

theorem StaticCertMap.get_ofList_mem {entries : List (ℕ × PeelState)} {k : ℕ} {Q : PeelState}
    (h : (StaticCertMap.ofList entries).get k = some Q) : ∃ e ∈ entries, e.2 = Q := by
  induction entries with
  | nil =>
    simp only [StaticCertMap.ofList, StaticCertMap.get] at h
    rw [StaticCertMap.getAux_empty] at h; cases h
  | cons e rest ih =>
    rcases StaticCertMap.get_set_mem h with rfl | hr
    · exact ⟨e, List.mem_cons_self, rfl⟩
    · obtain ⟨e', he', rfl⟩ := ih hr; exact ⟨e', List.mem_cons_of_mem _ he', rfl⟩

/-! ## §2 `staticPeelSuccsFast = staticPeelSuccs` -/

private theorem faceHasEdgeAux_iff (first u v : ℕ) (xs : List ℕ) (hne : xs ≠ []) :
    faceHasEdgeAux first u v xs = true ↔
      ∃ e ∈ xs.zip (xs.drop 1 ++ [first]), (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [faceHasEdgeAux, List.drop_succ_cons, List.drop_zero, List.nil_append,
        List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, exists_eq_left]
      simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
    | cons b tl =>
      simp only [faceHasEdgeAux, List.drop_succ_cons, List.drop_zero, List.cons_append,
        List.zip_cons_cons, List.mem_cons]
      have hih := ih (List.cons_ne_nil b tl)
      simp only [List.drop_succ_cons, List.drop_zero] at hih
      split
      · rename_i hhit
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hhit
        exact ⟨fun _ => ⟨(a, b), Or.inl rfl, hhit⟩, fun _ => rfl⟩
      · rename_i hmiss
        rw [hih]
        constructor
        · rintro ⟨e, he, hp⟩; exact ⟨e, Or.inr he, hp⟩
        · rintro ⟨e, rfl | he, hp⟩
          · exfalso
            apply hmiss
            simpa only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] using hp
          · exact ⟨e, he, hp⟩

theorem faceHasEdgeFast_eq (f : List ℕ) (u v : ℕ) : faceHasEdgeFast f u v = faceHasEdge f u v := by
  apply Bool.eq_iff_iff.mpr
  have href : faceHasEdge f u v = true ↔
      ∃ e ∈ listPairsNat f, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
    simp [faceHasEdge, List.any_eq_true]
  rw [href]
  match f with
  | [] => simp [faceHasEdgeFast, listPairsNat]
  | [a] =>
    simp only [faceHasEdgeFast, faceHasEdgeAux, listPairsNat, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton, exists_eq_left]
    simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  | [a, b] =>
    simp only [faceHasEdgeFast, faceHasEdgeAux, listPairsNat]
    simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  | [a, b, c] | [a, b, c, d] | [a, b, c, d, e] | [a, b, c, d, e, g] =>
    simp only [faceHasEdgeFast, listPairsNat, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons,
      List.take_zero, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
    grind
  | a :: b :: c :: d :: e :: g :: h :: rest =>
    have haux := faceHasEdgeAux_iff a u v (a :: b :: c :: d :: e :: g :: h :: rest)
      (List.cons_ne_nil _ _)
    simpa [faceHasEdgeFast, listPairsNat] using haux

theorem hasEdgeFast_eq (P : PeelState) (u v : ℕ) : hasEdgeFast P u v = hasEdge P u v := by
  unfold hasEdgeFast hasEdge
  induction P.finals with
  | nil => rfl
  | cons f fs ih =>
    simp only [hasEdgeFastAux, List.any_cons, faceHasEdgeFast_eq]
    cases faceHasEdge f u v <;> simp [ih]

theorem rotateFast_eq (l : List ℕ) (r : ℕ) : rotateFast l r = rotateList l r := by
  cases l with
  | nil => simp [rotateFast, rotateList]
  | cons a xs =>
    unfold rotateFast rotateList
    simp only [listLenAux_eq, Nat.zero_add, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, beq_iff_eq, ↓reduceIte, appendFast_eq, dropFast_eq, takeFast_eq]
    have hmod : Nat.mod r (xs.length + 1) = r % (xs.length + 1) := rfl
    rw [hmod]
    by_cases hk : Nat.beq (r % (xs.length + 1)) 0 = true
    · rw [ite_eq_left hk]
      have h0 : r % (xs.length + 1) = 0 := Nat.eq_of_beq_eq_true hk
      simp [h0]
    · rw [ite_eq_right hk]

theorem arcSliceFast_eq (C : List ℕ) (iStart iEnd : ℕ) :
    arcSliceFast C iStart iEnd = arcSlice C iStart iEnd := by
  cases C with
  | nil => simp [arcSliceFast, arcSlice, takeFast_eq, dropFast_eq]
  | cons a xs =>
    simp [arcSliceFast, arcSlice, appendFast_eq, takeFast_eq, dropFast_eq]

theorem freshRangeFastAux_eq (start n : ℕ) :
    freshRangeFastAux start n = freshRange start n := by
  unfold freshRange
  induction n generalizing start with
  | zero => rfl
  | succ k ih =>
    simp only [freshRangeFastAux, ih]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
    congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp]; omega

theorem freshRangeRevAux_eq (start n : ℕ) (acc : List ℕ) :
    freshRangeRevAux start n acc = (freshRange start n).reverse ++ acc := by
  rw [← freshRangeFastAux_eq]
  induction n generalizing start acc with
  | zero => simp [freshRangeRevAux, freshRangeFastAux]
  | succ k ih =>
    simp [freshRangeRevAux, freshRangeFastAux, ih]

theorem applyContactsFast_eq (C : List ℕ) (cs : List (ℕ × ℕ)) (lastCi nextV : ℕ)
    (faceAcc : List ℕ) (holesAcc : List (List ℕ)) :
    applyContactsFast C cs lastCi nextV faceAcc holesAcc =
      applyContacts C cs lastCi nextV faceAcc holesAcc := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨nextCi, p⟩
    simp only [applyContactsFast, applyContacts, freshRangeFastAux_eq, appendFast_eq,
      natGet_eq, arcSliceFast_eq, freshRangeRevAux_eq, List.append_nil]
    have hcond : (Nat.beq p 0 && Nat.beq nextCi (lastCi + 1)) = (p == 0 && nextCi == lastCi + 1) :=
      by
      apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq]
    rw [hcond]
    exact ih _ _ _ _

private theorem applyContactsFast_faceAcc_head (C : List ℕ) (cs : List (ℕ × ℕ))
    (lastCi nextV c0 c1 : ℕ) (tail0 : List ℕ) (holesAcc : List (List ℕ)) :
    ∃ rest, (applyContactsFast C cs lastCi nextV (c0 :: c1 :: tail0) holesAcc).2.2.1 = c0 :: c1 ::
      rest := by
  induction cs generalizing lastCi nextV tail0 holesAcc with
  | nil => exact ⟨tail0, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨nextCi, p⟩
    simp only [applyContactsFast, appendFast]
    exact ih _ _ _ _

theorem applyPeelSpecFastC_newFace_head (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec) :
    ∃ restNF, (applyPeelSpecFastC P C m holesRest c0 c1 sp).finals = (c0 :: c1 :: restNF) ::
      P.finals := by
  unfold applyPeelSpecFastC
  obtain ⟨rest, hrest⟩ := applyContactsFast_faceAcc_head C sp.contacts 1 P.nv c0 c1 [] []
  rcases hres : applyContactsFast C sp.contacts 1 P.nv [c0, c1] [] with ⟨lastCi, nextV, faceAcc,
    holesAcc⟩
  rw [hres] at hrest
  dsimp only at hrest ⊢
  subst hrest
  exact ⟨appendFast rest (freshRangeFastAux nextV sp.pClose), rfl⟩

theorem applyPeelSpecFastC_eq (P : PeelState) (holeIdx rot : ℕ) (sp : PeelSpec) :
    let h0 := match listGetOpt P.holes holeIdx with | some h => h | none => []
    let C := rotateFast h0 rot
    let m := listLenAux C 0
    let holesRest := eraseIdxFast P.holes holeIdx
    applyPeelSpecFastC P C m holesRest (natGet C 0) (natGet C 1) sp =
      applyPeelSpec P holeIdx rot sp := by
  dsimp only
  have hh0 : (match listGetOpt P.holes holeIdx with | some h => h | none => []) = P.holes.getD
    holeIdx [] := by
    rw [listGetOpt_eq, List.getD_eq_getElem?_getD]; cases P.holes[holeIdx]? <;> rfl
  rw [hh0, rotateFast_eq, listLenAux_eq, Nat.zero_add, eraseIdxFast_eq]
  unfold applyPeelSpecFastC applyPeelSpec
  rw [natGet_eq, natGet_eq, applyContactsFast_eq]
  simp only [freshRangeFastAux_eq, appendFast_eq, arcSliceFast_eq, freshRangeRevAux_eq,
    List.append_nil]
  have hcond : ∀ lastCi, (Nat.beq sp.pClose 0 && Nat.beq (rotateList (P.holes.getD holeIdx [])
    rot).length (lastCi + 1)) =
      (sp.pClose == 0 && (rotateList (P.holes.getD holeIdx []) rot).length == lastCi + 1) := fun _
        =>
    Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])
  simp only [hcond]

private theorem closeLoopFast_eq (P : PeelState) (C : List ℕ) (m lastCi count start : ℕ) (acc : List
  PeelSpec) :
    closeLoopFast P C m lastCi count start acc =
      ((List.range count).filterMap fun dp =>
        let p := start + dp
        if p == 0 && lastCi + 1 < m && hasEdge P (C.getD lastCi 0) (C.getD 0 0) then none
        else some (⟨[], p⟩ : PeelSpec)) ++ acc := by
  induction count generalizing start acc with
  | zero => simp [closeLoopFast]
  | succ k ih =>
    simp only [closeLoopFast, ih, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    have hcond : (Nat.beq start 0 && Nat.blt (lastCi + 1) m && hasEdgeFast P (natGet C lastCi)
      (natGet C 0)) =
        (start == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) := by
      rw [hasEdgeFast_eq, natGet_eq, natGet_eq]
      apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq, Nat.blt_eq]
    have htail : List.filterMap ((fun dp =>
        if start + dp == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)
          then none
        else some (⟨[], start + dp⟩ : PeelSpec)) ∘ Nat.succ) (List.range k) =
        List.filterMap (fun dp =>
        if start + 1 + dp == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0
          0) then none
        else some (⟨[], start + 1 + dp⟩ : PeelSpec)) (List.range k) := by
      congr 1; ext dp; simp only [Function.comp]
      have : start + (dp + 1) = start + 1 + dp := by omega
      rw [this]
    simp only [Nat.add_zero]
    rw [hcond, htail]
    split <;> simp

private theorem prependContact_eq (c : ℕ × ℕ) (sps tail : List PeelSpec) :
    prependContact c sps tail = (sps.map fun sp => (⟨c :: sp.contacts, sp.pClose⟩ : PeelSpec)) ++
      tail := by
  induction sps with
  | nil => rfl
  | cons sp rest ih => simp [prependContact, ih]

private theorem contPLoopFast_eq (P : PeelState) (C : List ℕ) (lastCi nextCi curLen curFresh : ℕ)
    (recF : ℕ → ℕ → ℕ → List PeelSpec → List PeelSpec)
    (recRef : ℕ → ℕ → ℕ → List PeelSpec)
    (hrec : ∀ a b c t, recF a b c t = recRef a b c ++ t)
    (count start : ℕ) (tail : List PeelSpec) :
    contPLoopFast P C lastCi nextCi curLen curFresh recF count start tail =
      ((List.range count).flatMap fun dp =>
        let p := start + dp
        if p == 0 && lastCi + 1 < nextCi && hasEdge P (C.getD lastCi 0) (C.getD nextCi 0) then []
        else (recRef nextCi (curLen + p + 1) (curFresh + p)).map fun sp => (⟨(nextCi, p) ::
          sp.contacts, sp.pClose⟩ : PeelSpec)) ++ tail := by
  induction count generalizing start tail with
  | zero => simp [contPLoopFast]
  | succ k ih =>
    simp only [contPLoopFast, ih, prependContact_eq, hrec, List.append_nil,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hcond : (Nat.beq start 0 && Nat.blt (lastCi + 1) nextCi && hasEdgeFast P (natGet C lastCi)
      (natGet C nextCi)) =
        (start == 0 && decide (lastCi + 1 < nextCi) && hasEdge P (C.getD lastCi 0) (C.getD nextCi
          0)) := by
      rw [hasEdgeFast_eq, natGet_eq, natGet_eq]
      apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq, Nat.blt_eq]
    have htail : List.flatMap (fun a =>
        if start + a.succ == 0 && decide (lastCi + 1 < nextCi) && hasEdge P (C.getD lastCi 0)
          (C.getD nextCi 0) then []
        else (recRef nextCi (curLen + (start + a.succ) + 1) (curFresh + (start + a.succ))).map fun
          sp => (⟨(nextCi, start + a.succ) :: sp.contacts, sp.pClose⟩ : PeelSpec)) (List.range k) =
        List.flatMap (fun dp =>
        if start + 1 + dp == 0 && decide (lastCi + 1 < nextCi) && hasEdge P (C.getD lastCi 0)
          (C.getD nextCi 0) then []
        else (recRef nextCi (curLen + (start + 1 + dp) + 1) (curFresh + (start + 1 + dp))).map fun
          sp => (⟨(nextCi, start + 1 + dp) :: sp.contacts, sp.pClose⟩ : PeelSpec)) (List.range k) :=
          by
      congr 1; ext dp
      have : start + dp.succ = start + 1 + dp := by omega
      rw [this]
    simp only [Nat.add_zero]
    rw [hcond, htail]
    split <;> simp [List.append_assoc]

private theorem contCiLoopFast_eq (P : PeelState) (C : List ℕ) (lastCi curLen curFresh maxP2 : ℕ)
    (recF : ℕ → ℕ → ℕ → List PeelSpec → List PeelSpec)
    (recRef : ℕ → ℕ → ℕ → List PeelSpec)
    (hrec : ∀ a b c t, recF a b c t = recRef a b c ++ t)
    (count start : ℕ) (tail : List PeelSpec) :
    contCiLoopFast P C lastCi curLen curFresh maxP2 recF count start tail =
      ((List.range count).flatMap fun dci =>
        let nextCi := start + dci
        (List.range (maxP2 + 1)).flatMap fun p =>
          if p == 0 && lastCi + 1 < nextCi && hasEdge P (C.getD lastCi 0) (C.getD nextCi 0) then []
          else (recRef nextCi (curLen + p + 1) (curFresh + p)).map fun sp => (⟨(nextCi, p) ::
            sp.contacts, sp.pClose⟩ : PeelSpec)) ++ tail := by
  induction count generalizing start tail with
  | zero => simp [contCiLoopFast]
  | succ k ih =>
    simp only [contCiLoopFast, ih, contPLoopFast_eq P C lastCi start curLen curFresh recF recRef
      hrec,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.zero_add, Nat.add_zero,
        List.append_assoc]
    refine congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (· ++ tail) ?_))
    congr 1; ext dci
    have : start + dci.succ = start + 1 + dci := by omega
    rw [this]

theorem validPeelSpecsFast_eq (maxFace maxVerts : ℕ) (P : PeelState) (C : List ℕ) (m : ℕ)
    (fuel lastCi curLen curFresh : ℕ) (tail : List PeelSpec) :
    validPeelSpecsFast maxFace maxVerts P C m fuel lastCi curLen curFresh tail =
      validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh ++ tail := by
  induction fuel generalizing lastCi curLen curFresh tail with
  | zero => simp [validPeelSpecsFast, validPeelSpecsAux]
  | succ f ih =>
    unfold validPeelSpecsFast validPeelSpecsAux
    have hmin : ∀ a b, natMin a b = if a ≤ b then a else b := fun a b => by
      by_cases h : a ≤ b
      <;> unfold natMin
      · rw [ite_eq_left (Nat.ble_eq.mpr h), ite_eq_left h]
      · have hb : Nat.ble a b = false := by
          cases h1 : Nat.ble a b
          · rfl
          · exact absurd (Nat.ble_eq.mp h1) h
        rw [ite_eq_right (by rw [hb]; simp), ite_eq_right h]
    have hc1 : (Nat.ble curLen maxFace && Nat.ble (P.nv + curFresh) maxVerts) =
        (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) := by
      apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
    have hc2 : (Nat.ble (curLen + 1) maxFace && Nat.ble (P.nv + curFresh) maxVerts && Nat.blt
      (lastCi + 1) m) =
        (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) && decide (lastCi + 1
          < m)) := by
      apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq, Nat.blt_eq]
    have hminP : (if Nat.blt curLen 3 then 3 - curLen else 0) = (if curLen < 3 then 3 - curLen else
      0) := by
      by_cases h : curLen < 3
      · rw [ite_eq_left (Nat.blt_eq.mpr h), ite_eq_left h]
      · have hb : Nat.blt curLen 3 = false := by
          cases h1 : Nat.blt curLen 3
          · rfl
          · exact absurd (Nat.blt_eq.mp h1) h
        rw [ite_eq_right (by rw [hb]; simp), ite_eq_right h]
    simp only [hmin, hc1, hc2, hminP]
    rw [contCiLoopFast_eq P C lastCi curLen curFresh _ _ (validPeelSpecsAux maxFace maxVerts P C m
      f) ih]
    dsimp only
    by_cases h1 : (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) = true
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
          (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts -
            (P.nv + curFresh))
      · rw [ite_eq_left (Nat.ble_eq.mpr hmp), ite_eq_left hmp, closeLoopFast_eq]
        by_cases h2 : (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) &&
          decide (lastCi + 1 < m)) = true
        · rw [ite_eq_left h2, ite_eq_left h2, List.append_assoc]
        · rw [ite_eq_right h2, ite_eq_right h2, List.append_nil]
      · have hbf : Nat.ble (if curLen < 3 then 3 - curLen else 0)
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts
              - (P.nv + curFresh)) = false := by
          cases hb : Nat.ble _ _
          · rfl
          · exact absurd (Nat.ble_eq.mp hb) hmp
        rw [ite_eq_right (by rw [hbf]; simp), ite_eq_right hmp]
        by_cases h2 : (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) &&
          decide (lastCi + 1 < m)) = true
        · rw [ite_eq_left h2, ite_eq_left h2, List.nil_append]
        · rw [ite_eq_right h2, ite_eq_right h2, List.nil_append, List.nil_append]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) && decide
        (lastCi + 1 < m)) = true
      · rw [ite_eq_left h2, ite_eq_left h2, List.nil_append]
      · rw [ite_eq_right h2, ite_eq_right h2, List.nil_append, List.nil_append]

theorem staticPeelSuccsFast_eq (maxFace maxVerts : ℕ) (P : PeelState) (holeIdx rot : ℕ) :
    staticPeelSuccsFast maxFace maxVerts P holeIdx rot = staticPeelSuccs maxFace maxVerts P holeIdx
      rot := by
  unfold staticPeelSuccsFast staticPeelSuccs
  dsimp only
  have hmap : ∀ (sps : List PeelSpec),
      mapApplyPeelFastC P
        (rotateFast (match listGetOpt P.holes holeIdx with | some h => h | none => []) rot)
        (listLenAux (rotateFast (match listGetOpt P.holes holeIdx with | some h => h | none => [])
          rot) 0)
        (eraseIdxFast P.holes holeIdx)
        (natGet (rotateFast (match listGetOpt P.holes holeIdx with | some h => h | none => []) rot)
          0)
        (natGet (rotateFast (match listGetOpt P.holes holeIdx with | some h => h | none => []) rot)
          1)
        sps =
      sps.map (applyPeelSpec P holeIdx rot) := by
    intro sps; induction sps with
    | nil => rfl
    | cons sp rest ih => simp only [mapApplyPeelFastC, List.map_cons, ih, applyPeelSpecFastC_eq]
  refine (hmap _).trans ?_
  congr 1
  have hh0 : (match listGetOpt P.holes holeIdx with | some h => h | none => []) = P.holes.getD
    holeIdx [] := by
    rw [listGetOpt_eq, List.getD_eq_getElem?_getD]; cases P.holes[holeIdx]? <;> rfl
  rw [validPeelSpecsFast_eq, List.append_nil, listLenAux_eq, Nat.zero_add, rotateFast_eq]
  unfold validPeelSpecs
  have hmatch : (match listGetOpt P.holes holeIdx with | some h => h | none => []) = P.holes.getD
    holeIdx [] := hh0
  cases hopt : listGetOpt P.holes holeIdx with
  | none =>
    have hnone : P.holes.getD holeIdx [] = [] := by
      rw [List.getD_eq_getElem?_getD, ← listGetOpt_eq, hopt]; rfl
    rw [hnone]
  | some h =>
    have hsome : P.holes.getD holeIdx [] = h := by
      rw [List.getD_eq_getElem?_getD, ← listGetOpt_eq, hopt]; rfl
    rw [hsome]

/-! ## §3 Fast Squander & Scan Functions Match Reference Definitions -/

theorem squanderFaceFast_eq (k : ℕ) : squanderFaceFast k = squanderFace k := by
  unfold squanderFaceFast squanderFace
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

theorem squanderVertexFast_eq (t q : ℕ) : squanderVertexFast t q = squanderVertex t q := by
  unfold squanderVertexFast squanderVertex
  match t, q with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, _ + 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, _ + 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, _ + 4
  | 3, 0 | 3, 1 | 3, 2 | 3, _ + 3
  | 4, 0 | 4, 1 | 4, _ + 2
  | 5, 0 | 5, 1 | 5, _ + 2
  | 6, 0 | 6, _ + 1
  | 7, 0 | 7, _ + 1
  | _ + 8, _ => rfl

theorem squanderVertexS7Fast_zero_eq (t q : ℕ) :
    squanderVertexS7Fast t q 0 0 = squanderVertexS7 t q 0 0 := by
  simpa [squanderVertexS7Fast, squanderVertexS7] using squanderVertexFast_eq t q

theorem faceSqSumAux_cons (f : List ℕ) (rest : List (List ℕ)) (acc : ℕ) :
    faceSqSumAux (f :: rest) acc = faceSqSumAux rest (acc + squanderFaceFast (listLenAux f 0)) := by
  match f with
  | [_, _, _] => simp [faceSqSumAux, listLenAux, squanderFaceFast]
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
  | [_, _, _, _, _, _] => rfl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem faceSqSumAux_eq (fs : List (List ℕ)) (acc : ℕ) :
    faceSqSumAux fs acc = acc + (fs.map fun f => squanderFace f.length).sum := by
  induction fs generalizing acc with
  | nil => simp [faceSqSumAux]
  | cons f rest ih =>
    rw [faceSqSumAux_cons, listLenAux_eq, Nat.zero_add, squanderFaceFast_eq, ih]
    simp only [List.map_cons, List.sum_cons]; omega

theorem faceSqSum_eq (fs : List (List ℕ)) :
    faceSqSum fs = (fs.map fun f => squanderFace f.length).sum := by
  simp [faceSqSum, faceSqSumAux_eq]

theorem vCountFinalsAux_cons (v : ℕ) (f : List ℕ) (rest : List (List ℕ)) (t q r5 r6 : ℕ) :
    vCountFinalsAux v (f :: rest) t q r5 r6 =
      if natContains v f then
        match listLenAux f 0 with
        | 3 => vCountFinalsAux v rest (t + 1) q r5 r6
        | 4 => vCountFinalsAux v rest t (q + 1) r5 r6
        | 5 => vCountFinalsAux v rest t q (r5 + 1) r6
        | 6 => vCountFinalsAux v rest t q r5 (r6 + 1)
        | _ => vCountFinalsAux v rest t q r5 r6
      else vCountFinalsAux v rest t q r5 r6 := by
  match f with
  | [a, b, c] =>
    have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c) = natContains v [a, b, c] :=
      Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
    simp [vCountFinalsAux, hm, listLenAux]
  | [a, b, c, d] =>
    have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) = natContains v [a, b, c,
      d] :=
      Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
    simp [vCountFinalsAux, hm, listLenAux]
  | [a, b, c, d, e] =>
    have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) =
      natContains v [a, b, c, d, e] :=
      Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
    simp [vCountFinalsAux, hm, listLenAux]
  | [a, b, c, d, e, g] =>
    have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v
      g) = natContains v [a, b, c, d, e, g] :=
      Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
    simp [vCountFinalsAux, hm, listLenAux]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem vCountFinalsAux_eq (v : ℕ) (fs : List (List ℕ)) (t q r5 r6 : ℕ) :
    vCountFinalsAux v fs t q r5 r6 =
      ⟨t + (fs.filter fun f => decide (v ∈ f ∧ f.length = 3)).length,
       q + (fs.filter fun f => decide (v ∈ f ∧ f.length = 4)).length,
       r5 + (fs.filter fun f => decide (v ∈ f ∧ f.length = 5)).length,
       r6 + (fs.filter fun f => decide (v ∈ f ∧ f.length = 6)).length⟩ := by
  induction fs generalizing t q r5 r6 with
  | nil => simp [vCountFinalsAux]
  | cons f rest ih =>
    rw [vCountFinalsAux_cons]
    by_cases hv : v ∈ f
    · rw [ite_eq_left ((natContains_eq v f).mpr hv), listLenAux_eq, Nat.zero_add]
      match hlen : f.length with
      | 3 => simp [ih, hv, hlen]; omega
      | 4 => simp [ih, hv, hlen]; omega
      | 5 => simp [ih, hv, hlen]; omega
      | 6 => simp [ih, hv, hlen]; omega
      | 0 | 1 | 2 | _ + 7 => simp [ih, hv, hlen]
    · have hfalse : natContains v f = false := by
        cases h : natContains v f
        · rfl
        · exact absurd ((natContains_eq v f).mp h) hv
      rw [ite_eq_right (by rw [hfalse]; simp), ih]; simp [hv]

theorem vCountHolesAux_cons (v : ℕ) (h : List ℕ) (rest : List (List ℕ)) (acc : ℕ) :
    vCountHolesAux v (h :: rest) acc =
      if natContains v h then vCountHolesAux v rest (acc + 1)
      else vCountHolesAux v rest acc := by
  match h with
  | [a, b, c] =>
    have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c) = natContains v [a, b, c] :=
      Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
    simp [vCountHolesAux, hm]
  | [a, b, c, d] =>
    have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) = natContains v [a, b, c,
      d] :=
      Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
    simp [vCountHolesAux, hm]
  | [a, b, c, d, e] =>
    have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) =
      natContains v [a, b, c, d, e] :=
      Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
    simp [vCountHolesAux, hm]
  | [a, b, c, d, e, g] =>
    have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v
      g) = natContains v [a, b, c, d, e, g] :=
      Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
    simp [vCountHolesAux, hm]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem vCountHolesAux_eq (v : ℕ) (hs : List (List ℕ)) (acc : ℕ) :
    vCountHolesAux v hs acc = acc + (hs.filter fun h => decide (v ∈ h)).length := by
  induction hs generalizing acc with
  | nil => simp [vCountHolesAux]
  | cons h rest ih =>
    rw [vCountHolesAux_cons]
    by_cases hv : v ∈ h
    · rw [ite_eq_left ((natContains_eq v h).mpr hv), ih]; simp [hv]; omega
    · have hf : natContains v h = false := by
        cases hb : natContains v h
        · rfl
        · exact absurd ((natContains_eq v h).mp hb) hv
      rw [ite_eq_right (by rw [hf]; simp), ih]; simp [hv]

theorem singleVScanFinals_eq (v : ℕ) (fs : List (List ℕ)) (fsq t q r5 r6 : ℕ) :
    singleVScanFinals v fs fsq t q r5 r6 =
      (faceSqSumAux fs fsq, vCountFinalsAux v fs t q r5 r6) := by
  induction fs generalizing fsq t q r5 r6 with
  | nil => rfl
  | cons f rest ih =>
    match f with
    | [a, b, c] =>
      simp only [singleVScanFinals, faceSqSumAux, vCountFinalsAux]
      split <;> exact ih _ _ _ _ _
    | [a, b, c, d] =>
      simp only [singleVScanFinals, faceSqSumAux, vCountFinalsAux]
      split <;> exact ih _ _ _ _ _
    | [a, b, c, d, e] =>
      simp only [singleVScanFinals, faceSqSumAux, vCountFinalsAux]
      split <;> exact ih _ _ _ _ _
    | [a, b, c, d, e, g] =>
      simp only [singleVScanFinals, faceSqSumAux, vCountFinalsAux]
      split <;> exact ih _ _ _ _ _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [singleVScanFinals, faceSqSumAux, vCountFinalsAux]
      split
      · generalize listLenAux _ 0 = k
        rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> exact ih _ _ _ _ _
      · exact ih _ _ _ _ _

theorem twoVScanFinals_eq (u v : ℕ) (fs : List (List ℕ)) (fsq tu qu r5u r6u tv qv r5v r6v : ℕ) :
    twoVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v =
      (faceSqSumAux fs fsq, vCountFinalsAux u fs tu qu r5u r6u, vCountFinalsAux v fs tv qv r5v r6v)
        := by
  induction fs generalizing fsq tu qu r5u r6u tv qv r5v r6v with
  | nil => rfl
  | cons f rest ih =>
    have hgen : ∀ (g : List ℕ),
        (let k := listLenAux g 0
         let fsq' := fsq + squanderFaceFast k
         let bu := natContains u g
         let bv := natContains v g
         twoVScanFinals u v rest fsq'
           (if bu && Nat.beq k 3 then tu + 1 else tu)
           (if bu && Nat.beq k 4 then qu + 1 else qu)
           (if bu && Nat.beq k 5 then r5u + 1 else r5u)
           (if bu && Nat.beq k 6 then r6u + 1 else r6u)
           (if bv && Nat.beq k 3 then tv + 1 else tv)
           (if bv && Nat.beq k 4 then qv + 1 else qv)
           (if bv && Nat.beq k 5 then r5v + 1 else r5v)
           (if bv && Nat.beq k 6 then r6v + 1 else r6v)) =
        (faceSqSumAux (g :: rest) fsq, vCountFinalsAux u (g :: rest) tu qu r5u r6u, vCountFinalsAux
          v (g :: rest) tv qv r5v r6v) := by
      intro g
      rw [faceSqSumAux_cons, vCountFinalsAux_cons, vCountFinalsAux_cons]
      dsimp only
      generalize listLenAux g 0 = k
      cases hbu : natContains u g <;> cases hbv : natContains v g <;>
        rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
        simp [ih]
    match f with
    | [a, b, c] =>
      simp only [twoVScanFinals, faceSqSumAux, vCountFinalsAux]
      by_cases hu : (Nat.beq u a || Nat.beq u b || Nat.beq u c) = true <;>
        by_cases hv : (Nat.beq v a || Nat.beq v b || Nat.beq v c) = true <;>
        simp only [hu, hv, ↓reduceIte, Bool.false_eq_true] <;> exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d] =>
      simp only [twoVScanFinals, faceSqSumAux, vCountFinalsAux]
      by_cases hu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d) = true <;>
        by_cases hv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) = true <;>
        simp only [hu, hv, ↓reduceIte, Bool.false_eq_true] <;> exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d, e] =>
      simp only [twoVScanFinals, faceSqSumAux, vCountFinalsAux]
      by_cases hu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e) = true
        <;>
        by_cases hv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) =
          true <;>
        simp only [hu, hv, ↓reduceIte, Bool.false_eq_true] <;> exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d, e, g] =>
      simp only [twoVScanFinals, faceSqSumAux, vCountFinalsAux]
      by_cases hu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e ||
        Nat.beq u g) = true <;>
        by_cases hv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e ||
          Nat.beq v g) = true <;>
        simp only [hu, hv, ↓reduceIte, Bool.false_eq_true] <;> exact ih _ _ _ _ _ _ _ _ _
    | [] => exact hgen []
    | [a] => exact hgen [a]
    | [a, b] => exact hgen [a, b]
    | a :: b :: c :: d :: e :: g :: h :: tl => exact hgen (a :: b :: c :: d :: e :: g :: h :: tl)

private theorem pairVScanFinals_gen {u v : ℕ} {f : List ℕ} {rest : List (List ℕ)}
    {fsq tu qu r5u r6u tv qv r5v r6v : ℕ} {res : ℕ × VCountP × VCountP}
    (hstep :
      (if natContains u f && natContains v f then none
       else
         let k := listLenAux f 0
         let fsq' := fsq + squanderFaceFast k
         if natContains u f then
           match k with
           | 3 => pairVScanFinals u v rest fsq' (tu + 1) qu r5u r6u tv qv r5v r6v
           | 4 => pairVScanFinals u v rest fsq' tu (qu + 1) r5u r6u tv qv r5v r6v
           | 5 => pairVScanFinals u v rest fsq' tu qu (r5u + 1) r6u tv qv r5v r6v
           | 6 => pairVScanFinals u v rest fsq' tu qu r5u (r6u + 1) tv qv r5v r6v
           | _ => pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv r5v r6v
         else if natContains v f then
           match k with
           | 3 => pairVScanFinals u v rest fsq' tu qu r5u r6u (tv + 1) qv r5v r6v
           | 4 => pairVScanFinals u v rest fsq' tu qu r5u r6u tv (qv + 1) r5v r6v
           | 5 => pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv (r5v + 1) r6v
           | 6 => pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv r5v (r6v + 1)
           | _ => pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv r5v r6v
         else
           pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv r5v r6v) = some res)
    (hfsq : faceSqSumAux (f :: rest) fsq = faceSqSumAux rest (fsq + squanderFaceFast (listLenAux f
      0)))
    (ih : ∀ fsq' tu' qu' r5u' r6u' tv' qv' r5v' r6v',
      pairVScanFinals u v rest fsq' tu' qu' r5u' r6u' tv' qv' r5v' r6v' = some res →
      (∀ x ∈ rest, ¬(u ∈ x ∧ v ∈ x)) ∧
      res = (faceSqSumAux rest fsq', vCountFinalsAux u rest tu' qu' r5u' r6u', vCountFinalsAux v
        rest tv' qv' r5v' r6v')) :
    (∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x)) ∧
    res = (faceSqSumAux (f :: rest) fsq, vCountFinalsAux u (f :: rest) tu qu r5u r6u,
      vCountFinalsAux v (f :: rest) tv qv r5v r6v) := by
  have hnotboth : ∀ (bu bv : Bool), natContains u f = bu → natContains v f = bv →
      ¬(bu = true ∧ bv = true) → (∀ x ∈ rest, ¬(u ∈ x ∧ v ∈ x)) →
      ∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x) := by
    intro bu bv hbu hbv hnb hr x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · rintro ⟨hu1, hv1⟩
      exact hnb ⟨hbu ▸ (natContains_eq u x).mpr hu1, hbv ▸ (natContains_eq v x).mpr hv1⟩
    · exact hr x hxr
  cases hcu : natContains u f <;> cases hcv : natContains v f <;> simp only [hcu, hcv,
    Bool.and_self,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hstep
  · obtain ⟨hr, hres⟩ := ih _ _ _ _ _ _ _ _ _ hstep
    refine ⟨hnotboth false false hcu hcv (by simp) hr, ?_⟩
    rw [hfsq, vCountFinalsAux_cons, vCountFinalsAux_cons]; simpa [hcu, hcv] using hres
  · generalize hk : listLenAux f 0 = k at hstep
    have hcase : ∀ tv' qv' r5v' r6v',
        pairVScanFinals u v rest (fsq + squanderFaceFast k) tu qu r5u r6u tv' qv' r5v' r6v' = some
          res →
        (∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x)) ∧
        res = (faceSqSumAux (f :: rest) fsq, vCountFinalsAux u (f :: rest) tu qu r5u r6u,
          vCountFinalsAux v rest tv' qv' r5v' r6v') := by
      intro tv' qv' r5v' r6v' hp
      obtain ⟨hr, hres⟩ := ih _ _ _ _ _ _ _ _ _ hp
      exact ⟨hnotboth false true hcu hcv (by simp) hr, by rw [hfsq, hk, vCountFinalsAux_cons]; simpa
        [hcu] using hres⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
      simpa [vCountFinalsAux_cons, hcu, hcv, hk] using hcase _ _ _ _ hstep
  · generalize hk : listLenAux f 0 = k at hstep
    have hcase : ∀ tu' qu' r5u' r6u',
        pairVScanFinals u v rest (fsq + squanderFaceFast k) tu' qu' r5u' r6u' tv qv r5v r6v = some
          res →
        (∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x)) ∧
        res = (faceSqSumAux (f :: rest) fsq, vCountFinalsAux u rest tu' qu' r5u' r6u',
          vCountFinalsAux v (f :: rest) tv qv r5v r6v) := by
      intro tu' qu' r5u' r6u' hp
      obtain ⟨hr, hres⟩ := ih _ _ _ _ _ _ _ _ _ hp
      exact ⟨hnotboth true false hcu hcv (by simp) hr, by rw [hfsq, hk, vCountFinalsAux_cons]; simpa
        [hcv] using hres⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
      simpa [vCountFinalsAux_cons, hcu, hcv, hk] using hcase _ _ _ _ hstep
  · cases hstep

theorem pairVScanFinals_eq {u v : ℕ} {fs : List (List ℕ)} {fsq tu qu r5u r6u tv qv r5v r6v : ℕ}
    {res : ℕ × VCountP × VCountP}
    (h : pairVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v = some res) :
    (∀ f ∈ fs, ¬(u ∈ f ∧ v ∈ f)) ∧
    res = (faceSqSumAux fs fsq, vCountFinalsAux u fs tu qu r5u r6u, vCountFinalsAux v fs tv qv r5v
      r6v) := by
  induction fs generalizing fsq tu qu r5u r6u tv qv r5v r6v with
  | nil =>
    simp only [pairVScanFinals, Option.some.injEq] at h
    exact ⟨fun _ hf => absurd hf (List.not_mem_nil), h.symm⟩
  | cons f rest ih =>
    have hnotboth : ∀ (bu bv : Bool), natContains u f = bu → natContains v f = bv →
        ¬(bu = true ∧ bv = true) → (∀ x ∈ rest, ¬(u ∈ x ∧ v ∈ x)) →
        ∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x) := by
      intro bu bv hbu hbv hnb hr x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · rintro ⟨hu1, hv1⟩
        exact hnb ⟨hbu ▸ (natContains_eq u x).mpr hu1, hbv ▸ (natContains_eq v x).mpr hv1⟩
      · exact hr x hxr
    match f with
    | [a, b, c] =>
      have hhu : (Nat.beq u a || Nat.beq u b || Nat.beq u c) = natContains u [a, b, c] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      have hhv : (Nat.beq v a || Nat.beq v b || Nat.beq v c) = natContains v [a, b, c] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      simp only [pairVScanFinals, hhu, hhv] at h
      cases hcu : natContains u [a, b, c] <;> cases hcv : natContains v [a, b, c] <;>
        simp only [hcu, hcv, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h <;>
        try contradiction
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false false hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false true hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth true false hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
    | [a, b, c, d] =>
      have hhu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d) = natContains u [a, b,
        c, d] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      have hhv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) = natContains v [a, b,
        c, d] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      simp only [pairVScanFinals, hhu, hhv] at h
      cases hcu : natContains u [a, b, c, d] <;> cases hcv : natContains v [a, b, c, d] <;>
        simp only [hcu, hcv, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h <;>
        try contradiction
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false false hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false true hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth true false hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
    | [a, b, c, d, e] =>
      have hhu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e) =
        natContains u [a, b, c, d, e] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      have hhv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) =
        natContains v [a, b, c, d, e] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      simp only [pairVScanFinals, hhu, hhv] at h
      cases hcu : natContains u [a, b, c, d, e] <;> cases hcv : natContains v [a, b, c, d, e] <;>
        simp only [hcu, hcv, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h <;>
        try contradiction
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false false hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false true hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth true false hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
    | [a, b, c, d, e, g] =>
      have hhu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e || Nat.beq
        u g) = natContains u [a, b, c, d, e, g] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      have hhv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq
        v g) = natContains v [a, b, c, d, e, g] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      simp only [pairVScanFinals, hhu, hhv] at h
      cases hcu : natContains u [a, b, c, d, e, g] <;> cases hcv : natContains v [a, b, c, d, e, g]
        <;>
        simp only [hcu, hcv, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h <;>
        try contradiction
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false false hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false true hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth true false hcu hcv (by simp) hr, by
          rw [vCountFinalsAux_cons, vCountFinalsAux_cons]
          simpa [faceSqSumAux, listLenAux, hcu, hcv] using hres⟩
    | [] => exact pairVScanFinals_gen h (faceSqSumAux_cons _ _ _) (fun _ _ _ _ _ _ _ _ _ hp => ih
      hp)
    | [a] =>
      exact pairVScanFinals_gen h (faceSqSumAux_cons _ _ _) (fun _ _ _ _ _ _ _ _ _ hp => ih hp)
    | [a, b] =>
      exact pairVScanFinals_gen h (faceSqSumAux_cons _ _ _) (fun _ _ _ _ _ _ _ _ _ hp => ih hp)
    | a :: b :: c :: d :: e :: g :: h' :: tl =>
      exact pairVScanFinals_gen h (faceSqSumAux_cons _ _ _) (fun _ _ _ _ _ _ _ _ _ hp => ih hp)

theorem pairVScanHoles_eq {u v : ℕ} {hs : List (List ℕ)} {hu0 hv0 : ℕ} {res : ℕ × ℕ}
    (h : pairVScanHoles u v hs hu0 hv0 = some res) :
    (∀ x ∈ hs, ¬(u ∈ x ∧ v ∈ x)) ∧ res = (vCountHolesAux u hs hu0, vCountHolesAux v hs hv0) := by
  induction hs generalizing hu0 hv0 with
  | nil =>
    simp only [pairVScanHoles, Option.some.injEq] at h
    exact ⟨fun _ hx => absurd hx (List.not_mem_nil), h.symm⟩
  | cons x rest ih =>
    simp only [pairVScanHoles] at h
    cases hcu : natContains u x <;> cases hcv : natContains v x <;>
      simp only [hcu, hcv, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h <;>
      try contradiction
    · obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun y hy => ?_, by rw [vCountHolesAux_cons, vCountHolesAux_cons]; simpa [hcu, hcv]
        using hres⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · rintro ⟨hu1, _⟩; exact Bool.noConfusion (hcu.symm.trans ((natContains_eq u y).mpr hu1))
      · exact hr y hyr
    · obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun y hy => ?_, by rw [vCountHolesAux_cons, vCountHolesAux_cons]; simpa [hcu, hcv]
        using hres⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · rintro ⟨hu1, _⟩; exact Bool.noConfusion (hcu.symm.trans ((natContains_eq u y).mpr hu1))
      · exact hr y hyr
    · obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun y hy => ?_, by rw [vCountHolesAux_cons, vCountHolesAux_cons]; simpa [hcu, hcv]
        using hres⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · rintro ⟨_, hv1⟩; exact Bool.noConfusion (hcv.symm.trans ((natContains_eq v y).mpr hv1))
      · exact hr y hyr

/-! ## §4 v3.1 GMP Bitmask, Packed Perm, Radix-65536 & Pre-Pruning Equivalence Lemmas -/

theorem pow16v_eq (n : ℕ) : pow16v n = 65536 ^ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => norm_num [pow16v]
  | k + 16 => simp [pow16v]

theorem pow4v_eq (n : ℕ) : pow4v n = 16 ^ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => norm_num [pow4v]
  | k + 17 => simp [pow4v]

theorem pow2_16_eq (n : ℕ) : vertexMaskBit n = 2 ^ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => norm_num [vertexMaskBit]
  | k + 16 => simp [vertexMaskBit]

private theorem testBit_natLor (a b k : ℕ) :
    Nat.testBit (Nat.lor a b) k = (Nat.testBit a k || Nat.testBit b k) :=
  show (a ||| b).testBit k = (a.testBit k || b.testBit k) from Nat.testBit_or a b k

private theorem testBit_pow2_256 {a b u v : ℕ} (hb : b < 16) (hv : v < 16) :
    Nat.testBit (adjacencyPairBit a b) (16 * u + v) = (Nat.beq a u && Nat.beq b v) := by
  unfold adjacencyPairBit
  rw [Nat.pow_eq, Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq]
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem testBit_buildAdjGmp {fs : List (List ℕ)} {acc u v : ℕ}
    (hfs : ∀ f ∈ fs, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16)
    (_hu : u < 16) (hv : v < 16) :
    Nat.testBit (buildAdjGmp fs acc) (16 * u + v) =
      (Nat.testBit acc (16 * u + v) || hasEdgeFastAux u v fs) := by
  induction fs generalizing acc with
  | nil => simp [buildAdjGmp, hasEdgeFastAux]
  | cons f rest ih =>
    have ⟨hlo, hhi, hlt⟩ := hfs f List.mem_cons_self
    have hrest := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have hor3 : ∀ (x y z : Bool), (x || y || z) = (x || if y = true then true else z) := by decide
    match f with
    | [a, b, c] =>
      have ha : a < 16 := hlt a (by simp)
      have hb : b < 16 := hlt b (by simp)
      have hc : c < 16 := hlt c (by simp)
      simp only [buildAdjGmp, hasEdgeFastAux, faceHasEdgeFast]
      rw [ih hrest]
      simp only [testBit_natLor, testBit_pow2_256 ha hv, testBit_pow2_256 hb hv, testBit_pow2_256 hc
        hv]
      have hface : ∀ (au bu cu av bv cv : Bool),
          ((au && bv) || ((bu && av) || ((bu && cv) || ((cu && bv) || ((cu && av) || (au && cv))))))
            =
          ((au && (bv || cv)) || (bu && (av || cv)) || (cu && (av || bv))) := by decide
      rw [hface]
      exact hor3 _ _ _
    | [a, b, c, d] =>
      have ha : a < 16 := hlt a (by simp)
      have hb : b < 16 := hlt b (by simp)
      have hc : c < 16 := hlt c (by simp)
      have hd : d < 16 := hlt d (by simp)
      simp only [buildAdjGmp, hasEdgeFastAux, faceHasEdgeFast]
      rw [ih hrest]
      simp only [testBit_natLor, testBit_pow2_256 ha hv, testBit_pow2_256 hb hv,
        testBit_pow2_256 hc hv, testBit_pow2_256 hd hv]
      have hface : ∀ (au bu cu du av bv cv dv : Bool),
          ((au && bv) || ((bu && av) || ((bu && cv) || ((cu && bv) || ((cu && dv) || ((du && cv) ||
            ((du && av) || (au && dv)))))))) =
          ((au && (bv || dv)) || (bu && (av || cv)) || (cu && (bv || dv)) || (du && (cv || av))) :=
            by
        decide
      rw [hface]
      exact hor3 _ _ _
    | [a, b, c, d, e] =>
      have ha : a < 16 := hlt a (by simp)
      have hb : b < 16 := hlt b (by simp)
      have hc : c < 16 := hlt c (by simp)
      have hd : d < 16 := hlt d (by simp)
      have he : e < 16 := hlt e (by simp)
      simp only [buildAdjGmp, hasEdgeFastAux, faceHasEdgeFast]
      rw [ih hrest]
      simp only [testBit_natLor, testBit_pow2_256 ha hv, testBit_pow2_256 hb hv,
        testBit_pow2_256 hc hv, testBit_pow2_256 hd hv, testBit_pow2_256 he hv]
      have hface : ∀ (au bu cu du eu av bv cv dv ev : Bool),
          ((au && bv) || ((bu && av) || ((bu && cv) || ((cu && bv) || ((cu && dv) || ((du && cv) ||
            ((du && ev) || ((eu && dv) || ((eu && av) || (au && ev)))))))))) =
          ((au && (bv || ev)) || (bu && (av || cv)) || (cu && (bv || dv)) || (du && (cv || ev)) ||
            (eu && (dv || av))) := by
        grind
      rw [hface]
      exact hor3 _ _ _
    | [a, b, c, d, e, g] =>
      have ha : a < 16 := hlt a (by simp)
      have hb : b < 16 := hlt b (by simp)
      have hc : c < 16 := hlt c (by simp)
      have hd : d < 16 := hlt d (by simp)
      have he : e < 16 := hlt e (by simp)
      have hg : g < 16 := hlt g (by simp)
      simp only [buildAdjGmp, hasEdgeFastAux, faceHasEdgeFast]
      rw [ih hrest]
      simp only [testBit_natLor, testBit_pow2_256 ha hv, testBit_pow2_256 hb hv,
        testBit_pow2_256 hc hv, testBit_pow2_256 hd hv, testBit_pow2_256 he hv, testBit_pow2_256 hg
          hv]
      have hface : ∀ (au bu cu du eu gu av bv cv dv ev gv : Bool),
          ((au && bv) || ((bu && av) || ((bu && cv) || ((cu && bv) || ((cu && dv) || ((du && cv) ||
            ((du && ev) || ((eu && dv) || ((eu && gv) || ((gu && ev) || ((gu && av) || (au &&
            gv)))))))))))) =
          ((au && (bv || gv)) || (bu && (av || cv)) || (cu && (bv || dv)) || (du && (cv || ev)) ||
            (eu && (dv || gv)) || (gu && (ev || av))) := by
        grind
      rw [hface]
      exact hor3 _ _ _
    | [] | [_] | [_, _] => simp at hlo hhi
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlo hhi; omega

theorem hasEdgeGmp_buildAdjGmp {P : PeelState} {u v : ℕ}
    (hfs : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16)
    (hu : u < 16) (hv : v < 16) :
    hasEdgeGmp (buildAdjGmp P.finals 0) u v = hasEdgeFast P u v := by
  unfold hasEdgeGmp hasEdgeFast
  rw [testBit_buildAdjGmp hfs hu hv, Nat.zero_testBit, Bool.false_or]

theorem natGet_eq_getElem {C : List ℕ} {i : ℕ} (hi : i < C.length) :
    natGet C i = C[i]'hi := by
  rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem natGet_lt_of_forall {C : List ℕ} {i : ℕ} (hC : ∀ x ∈ C, x < 16) (hi : i < C.length)
  :
    natGet C i < 16 := by
  rw [natGet_eq_getElem hi]
  exact hC _ (List.getElem_mem hi)

private theorem closeLoopGmp_eq {P : PeelState} {C : List ℕ} {m lastCi : ℕ}
    (hm : m = C.length) (hfs : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16)
    (hC : ∀ x ∈ C, x < 16) (count start : ℕ) (acc : List PeelSpec) :
    closeLoopGmp (buildAdjGmp P.finals 0) C m lastCi count start acc =
      closeLoopFast P C m lastCi count start acc := by
  induction count generalizing start acc with
  | zero => rfl
  | succ k ih =>
    simp only [closeLoopGmp, closeLoopFast, ih]
    by_cases hlt : lastCi + 1 < m
    · have h0 : 0 < C.length := by omega
      have hci : lastCi < C.length := by omega
      rw [hasEdgeGmp_buildAdjGmp hfs (natGet_lt_of_forall hC hci) (natGet_lt_of_forall hC h0)]
    · have hbf : Nat.blt (lastCi + 1) m = false := by
        cases h : Nat.blt (lastCi + 1) m
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      simp [hbf]

private theorem contPLoopGmp_eq {P : PeelState} {C : List ℕ} {lastCi nextCi curLen curFresh : ℕ}
    (hfs : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16)
    (hC : ∀ x ∈ C, x < 16) (hlc : lastCi < C.length) (hnc : nextCi < C.length)
    (recG recF : ℕ → ℕ → ℕ → List PeelSpec → List PeelSpec)
    (hrec : ∀ a b c t, a < C.length → recG a b c t = recF a b c t)
    (count start : ℕ) (tail : List PeelSpec) :
    contPLoopGmp (buildAdjGmp P.finals 0) C lastCi nextCi curLen curFresh recG count start tail =
      contPLoopFast P C lastCi nextCi curLen curFresh recF count start tail := by
  induction count generalizing start tail with
  | zero => rfl
  | succ k ih =>
    simp only [contPLoopGmp, contPLoopFast, ih]
    rw [hasEdgeGmp_buildAdjGmp hfs (natGet_lt_of_forall hC hlc) (natGet_lt_of_forall hC hnc)]
    rw [hrec nextCi _ _ [] hnc]

private theorem contCiLoopGmp_eq {P : PeelState} {C : List ℕ} {lastCi curLen curFresh maxP2 : ℕ}
    (hfs : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16)
    (hC : ∀ x ∈ C, x < 16) (hlc : lastCi < C.length)
    (recG recF : ℕ → ℕ → ℕ → List PeelSpec → List PeelSpec)
    (hrec : ∀ a b c t, a < C.length → recG a b c t = recF a b c t)
    (count start : ℕ) (hbound : start + count ≤ C.length) (tail : List PeelSpec) :
    contCiLoopGmp (buildAdjGmp P.finals 0) C lastCi curLen curFresh maxP2 recG count start tail =
      contCiLoopFast P C lastCi curLen curFresh maxP2 recF count start tail := by
  induction count generalizing start tail with
  | zero => rfl
  | succ k ih =>
    simp only [contCiLoopGmp, contCiLoopFast]
    rw [ih (start + 1) (by omega) tail]
    exact contPLoopGmp_eq hfs hC hlc (by omega) recG recF hrec (maxP2 + 1) 0 _

theorem validSpecsGmp_eq (maxFace maxVerts : ℕ) (P : PeelState) (C : List ℕ) (m : ℕ)
    (hm : m = C.length) (hfs : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16)
    (hC : ∀ x ∈ C, x < 16) (fuel lastCi curLen curFresh : ℕ) (hlc : lastCi < C.length)
    (tail : List PeelSpec) :
    validSpecsGmp maxFace maxVerts P.nv (buildAdjGmp P.finals 0) C m fuel lastCi curLen curFresh
      tail =
      validPeelSpecsFast maxFace maxVerts P C m fuel lastCi curLen curFresh tail := by
  induction fuel generalizing lastCi curLen curFresh tail with
  | zero => rfl
  | succ f ih =>
    simp only [validSpecsGmp, validPeelSpecsFast]
    have htail1 :
        (if Nat.ble (curLen + 1) maxFace && Nat.ble (P.nv + curFresh) maxVerts && Nat.blt (lastCi +
          1) m then
          contCiLoopGmp (buildAdjGmp P.finals 0) C lastCi curLen curFresh
            (natMin (maxFace - (curLen + 1)) (maxVerts - (P.nv + curFresh)))
            (validSpecsGmp maxFace maxVerts P.nv (buildAdjGmp P.finals 0) C m f)
            (m - (lastCi + 1)) (lastCi + 1) tail
         else tail) =
        (if Nat.ble (curLen + 1) maxFace && Nat.ble (P.nv + curFresh) maxVerts && Nat.blt (lastCi +
          1) m then
          contCiLoopFast P C lastCi curLen curFresh
            (natMin (maxFace - (curLen + 1)) (maxVerts - (P.nv + curFresh)))
            (validPeelSpecsFast maxFace maxVerts P C m f)
            (m - (lastCi + 1)) (lastCi + 1) tail
         else tail) := by
      split
      · rename_i hc
        have hlt : lastCi + 1 < m := by
          simp only [Bool.and_eq_true, Nat.blt_eq] at hc; exact hc.2
        exact contCiLoopGmp_eq hfs hC hlc _ _ (fun a b c t ha => ih a b c ha t)
          (m - (lastCi + 1)) (lastCi + 1) (by omega) tail
      · rfl
    rw [htail1]
    by_cases h1 : (Nat.ble curLen maxFace && Nat.ble (P.nv + curFresh) maxVerts) = true
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : Nat.ble (if Nat.blt curLen 3 then 3 - curLen else 0)
          (natMin (maxFace - curLen) (maxVerts - (P.nv + curFresh))) = true
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact closeLoopGmp_eq hm hfs hC _ _ _
      · rw [ite_eq_right h2, ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_right h1]

theorem specInfo_eq_extraLen (cs : List (ℕ × ℕ)) (lastCi acc : ℕ) :
    (specInfo cs lastCi acc).2 = acc + (cs.map fun x => x.2 + 1).sum := by
  induction cs generalizing lastCi acc with
  | nil => simp [specInfo]
  | cons x rest ih =>
    simp only [specInfo, ih, List.map_cons, List.sum_cons]; omega

theorem specInfo_fst_eq (cs : List (ℕ × ℕ)) (lastCi acc : ℕ) :
    (specInfo cs lastCi acc).1 = (cs.foldl (fun _ x => x.1) lastCi) := by
  induction cs generalizing lastCi acc with
  | nil => rfl
  | cons x rest ih => exact ih x.1 (acc + x.2 + 1)

theorem mem_validPeelSpecsAux_of_le {maxF1 maxF2 maxVerts : ℕ} {P : PeelState} {C : List ℕ} {m : ℕ}
    (hle : maxF2 ≤ maxF1) :
    ∀ {fuel1 fuel2 lastCi curLen curFresh : ℕ} {sp : PeelSpec},
      sp ∈ validPeelSpecsAux maxF1 maxVerts P C m fuel1 lastCi curLen curFresh →
      curLen + (specInfo sp.contacts 1 0).2 + sp.pClose ≤ maxF2 →
      sp.contacts.length < fuel2 →
      sp ∈ validPeelSpecsAux maxF2 maxVerts P C m fuel2 lastCi curLen curFresh := by
  intro fuel1
  induction fuel1 with
  | zero => intro _ _ _ _ _ h; simp [validPeelSpecsAux] at h
  | succ f1 ih =>
    intro fuel2 lastCi curLen curFresh sp hmem hlen hfuel2
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      unfold validPeelSpecsAux at hmem ⊢
      dsimp only at hmem ⊢
      rcases List.mem_append.mp hmem with hclose | hcont
      · apply List.mem_append_left
        by_cases hcond1 : (decide (curLen ≤ maxF1) && decide (P.nv + curFresh ≤ maxVerts)) = true
        · rw [ite_eq_left hcond1] at hclose
          have hcond2 : (decide (curLen ≤ maxF2) && decide (P.nv + curFresh ≤ maxVerts)) = true :=
            by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 ⊢
            exact ⟨by omega, hcond1.2⟩
          rw [ite_eq_left hcond2]
          by_cases hmp1 : (if curLen < 3 then 3 - curLen else 0) ≤
              (if maxF1 - curLen ≤ maxVerts - (P.nv + curFresh) then maxF1 - curLen else maxVerts -
                (P.nv + curFresh))
          · rw [ite_eq_left hmp1] at hclose
            simp only [List.mem_filterMap, List.mem_range] at hclose
            rcases hclose with ⟨dp, hdp, hsp_mem⟩
            set minP := if curLen < 3 then 3 - curLen else 0
            set p := minP + dp
            by_cases hnoedge : (p == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0)
              (C.getD 0 0)) = true
            · rw [ite_eq_left hnoedge] at hsp_mem; cases hsp_mem
            · rw [ite_eq_right hnoedge] at hsp_mem
              simp only [Option.some.injEq] at hsp_mem
              subst hsp_mem
              simp only [specInfo, Nat.add_zero] at hlen
              have hminP_def : minP = if curLen < 3 then 3 - curLen else 0 := rfl
              have hp_def : p = minP + dp := rfl
              have hmp2 : minP ≤
                  (if maxF2 - curLen ≤ maxVerts - (P.nv + curFresh) then maxF2 - curLen else
                    maxVerts - (P.nv + curFresh)) := by
                by_cases hlt3 : curLen < 3
                · simp only [ite_eq_left hlt3] at hmp1 hminP_def ⊢; split at hmp1 <;> split <;>
                  omega
                · simp only [ite_eq_right hlt3] at hmp1 hminP_def ⊢; split at hmp1 <;> split <;>
                  omega
              rw [ite_eq_left hmp2]
              simp only [List.mem_filterMap, List.mem_range]
              refine ⟨dp, ?_, ?_⟩
              · by_cases hlt3 : curLen < 3
                · simp only [ite_eq_left hlt3] at hdp hminP_def ⊢; split at hdp <;> split <;> omega
                · simp only [ite_eq_right hlt3] at hdp hminP_def ⊢; split at hdp <;> split <;> omega
              · exact ite_eq_right hnoedge
          · rw [ite_eq_right hmp1] at hclose; simp at hclose
        · rw [ite_eq_right hcond1] at hclose; simp at hclose
      · apply List.mem_append_right
        split at hcont
        · rename_i hcond1
          simp only [List.mem_flatMap, List.mem_range] at hcont
          rcases hcont with ⟨dci, hdci, p, hp, hsp_mem⟩
          split at hsp_mem
          · simp at hsp_mem
          · rename_i hnoedge
            simp only [List.mem_map] at hsp_mem
            rcases hsp_mem with ⟨sp', hsp'_mem, rfl⟩
            have hinfo : (specInfo ((lastCi + 1 + dci, p) :: sp'.contacts) 1 0).2 =
                p + 1 + (specInfo sp'.contacts 1 0).2 := by
              rw [specInfo_eq_extraLen, specInfo_eq_extraLen]; simp
            dsimp only at hlen
            rw [hinfo] at hlen
            have hcond2 : (decide (curLen + 1 ≤ maxF2) && decide (P.nv + curFresh ≤ maxVerts) &&
                decide (lastCi + 1 < m)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 ⊢
              exact ⟨⟨by omega, hcond1.1.2⟩, hcond1.2⟩
            rw [ite_eq_left hcond2]
            simp only [List.mem_flatMap, List.mem_range]
            refine ⟨dci, hdci, p, ?_, ?_⟩
            · split at hp <;> split <;> omega
            · rw [ite_eq_right hnoedge]
              simp only [List.mem_map]
              refine ⟨sp', ?_, rfl⟩
              exact ih hsp'_mem (by omega) (by simp at hfuel2; omega)
        · simp at hcont

theorem mem_validPeelSpecs_of_le {maxF1 maxF2 maxVerts : ℕ} {P : PeelState} {C : List ℕ}
    (hle : maxF2 ≤ maxF1) {sp : PeelSpec}
    (hsp : sp ∈ validPeelSpecs maxF1 maxVerts P C)
    (hlen : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose ≤ maxF2) :
    sp ∈ validPeelSpecs maxF2 maxVerts P C := by
  have hclen : sp.contacts.length ≤ (specInfo sp.contacts 1 0).2 := by
    rw [specInfo_eq_extraLen, Nat.zero_add]
    induction sp.contacts with
    | nil => simp
    | cons x rest ih => simp; omega
  exact mem_validPeelSpecsAux_of_le hle hsp hlen (by omega)

theorem isRotEqFast_eq (a b : List ℕ) : isRotEqFast a b = isRotEq a b := by
  have hle : ∀ (x y : ℕ) (xs ys : List ℕ), listEqNat (x :: xs) (y :: ys) = (Nat.beq x y && listEqNat
    xs ys) := by
    intro x y xs ys; simp only [listEqNat]; cases Nat.beq x y <;> simp
  have hnil : listEqNat [] [] = true := rfl
  have h3 : ∀ (x0 x1 x2 : Bool), (x0 || x1 || x2) =
      (if x2 = true then true else if x1 = true then true else if x0 = true then true else false) :=
        by decide
  have h4 : ∀ (x0 x1 x2 x3 : Bool), (x0 || x1 || x2 || x3) =
      (if x3 = true then true else if x2 = true then true else if x1 = true then true else if x0 =
        true then true else false) := by decide
  have h5 : ∀ (x0 x1 x2 x3 x4 : Bool), (x0 || x1 || x2 || x3 || x4) =
      (if x4 = true then true else if x3 = true then true else if x2 = true then true else if x1 =
        true then true else if x0 = true then true else false) := by decide
  have h6 : ∀ (x0 x1 x2 x3 x4 x5 : Bool), (x0 || x1 || x2 || x3 || x4 || x5) =
      (if x5 = true then true else if x4 = true then true else if x3 = true then true else if x2 =
        true then true else if x1 = true then true else if x0 = true then true else false) := by
        decide
  match a, b with
  | [a1, a2, a3], [b1, b2, b3] =>
    change ((Nat.beq a1 b1 && Nat.beq a2 b2 && Nat.beq a3 b3) ||
            (Nat.beq a1 b2 && Nat.beq a2 b3 && Nat.beq a3 b1) ||
            (Nat.beq a1 b3 && Nat.beq a2 b1 && Nat.beq a3 b2)) =
      isRotEqAux [a1, a2, a3] [b1, b2, b3] 3
    simp only [isRotEqAux, rotFast, hle, hnil, Bool.and_true, Bool.and_assoc]
    exact h3 _ _ _
  | [a1, a2, a3, a4], [b1, b2, b3, b4] =>
    change ((Nat.beq a1 b1 && Nat.beq a2 b2 && Nat.beq a3 b3 && Nat.beq a4 b4) ||
            (Nat.beq a1 b2 && Nat.beq a2 b3 && Nat.beq a3 b4 && Nat.beq a4 b1) ||
            (Nat.beq a1 b3 && Nat.beq a2 b4 && Nat.beq a3 b1 && Nat.beq a4 b2) ||
            (Nat.beq a1 b4 && Nat.beq a2 b1 && Nat.beq a3 b2 && Nat.beq a4 b3)) =
      isRotEqAux [a1, a2, a3, a4] [b1, b2, b3, b4] 4
    simp only [isRotEqAux, rotFast, hle, hnil, Bool.and_true, Bool.and_assoc]
    exact h4 _ _ _ _
  | [a1, a2, a3, a4, a5], [b1, b2, b3, b4, b5] =>
    change ((Nat.beq a1 b1 && Nat.beq a2 b2 && Nat.beq a3 b3 && Nat.beq a4 b4 && Nat.beq a5 b5) ||
            (Nat.beq a1 b2 && Nat.beq a2 b3 && Nat.beq a3 b4 && Nat.beq a4 b5 && Nat.beq a5 b1) ||
            (Nat.beq a1 b3 && Nat.beq a2 b4 && Nat.beq a3 b5 && Nat.beq a4 b1 && Nat.beq a5 b2) ||
            (Nat.beq a1 b4 && Nat.beq a2 b5 && Nat.beq a3 b1 && Nat.beq a4 b2 && Nat.beq a5 b3) ||
            (Nat.beq a1 b5 && Nat.beq a2 b1 && Nat.beq a3 b2 && Nat.beq a4 b3 && Nat.beq a5 b4)) =
      isRotEqAux [a1, a2, a3, a4, a5] [b1, b2, b3, b4, b5] 5
    simp only [isRotEqAux, rotFast, hle, hnil, Bool.and_true, Bool.and_assoc]
    exact h5 _ _ _ _ _
  | [a1, a2, a3, a4, a5, a6], [b1, b2, b3, b4, b5, b6] =>
    change ((Nat.beq a1 b1 && Nat.beq a2 b2 && Nat.beq a3 b3 && Nat.beq a4 b4 && Nat.beq a5 b5 &&
      Nat.beq a6 b6) ||
            (Nat.beq a1 b2 && Nat.beq a2 b3 && Nat.beq a3 b4 && Nat.beq a4 b5 && Nat.beq a5 b6 &&
              Nat.beq a6 b1) ||
            (Nat.beq a1 b3 && Nat.beq a2 b4 && Nat.beq a3 b5 && Nat.beq a4 b6 && Nat.beq a5 b1 &&
              Nat.beq a6 b2) ||
            (Nat.beq a1 b4 && Nat.beq a2 b5 && Nat.beq a3 b6 && Nat.beq a4 b1 && Nat.beq a5 b2 &&
              Nat.beq a6 b3) ||
            (Nat.beq a1 b5 && Nat.beq a2 b6 && Nat.beq a3 b1 && Nat.beq a4 b2 && Nat.beq a5 b3 &&
              Nat.beq a6 b4) ||
            (Nat.beq a1 b6 && Nat.beq a2 b1 && Nat.beq a3 b2 && Nat.beq a4 b3 && Nat.beq a5 b4 &&
              Nat.beq a6 b5)) =
      isRotEqAux [a1, a2, a3, a4, a5, a6] [b1, b2, b3, b4, b5, b6] 6
    simp only [isRotEqAux, rotFast, hle, hnil, Bool.and_true, Bool.and_assoc]
    exact h6 _ _ _ _ _ _
  | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _
  | [_, _, _], [] | [_, _, _], [_] | [_, _, _], [_, _] | [_, _, _], _ :: _ :: _ :: _ :: _
  | [_, _, _, _], [] | [_, _, _, _], [_] | [_, _, _, _], [_, _] | [_, _, _, _], [_, _, _]
  | [_, _, _, _], _ :: _ :: _ :: _ :: _ :: _
  | [_, _, _, _, _], [] | [_, _, _, _, _], [_] | [_, _, _, _, _], [_, _]
  | [_, _, _, _, _], [_, _, _] | [_, _, _, _, _], [_, _, _, _]
  | [_, _, _, _, _], _ :: _ :: _ :: _ :: _ :: _ :: _
  | [_, _, _, _, _, _], [] | [_, _, _, _, _, _], [_] | [_, _, _, _, _, _], [_, _]
  | [_, _, _, _, _, _], [_, _, _] | [_, _, _, _, _, _], [_, _, _, _]
  | [_, _, _, _, _, _], [_, _, _, _, _]
  | [_, _, _, _, _, _], _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem unpackNibbles4_length (n code : ℕ) : (unpackNibbles4 n code).length = n := by
  induction n generalizing code with
  | zero => rfl
  | succ k ih => simp [unpackNibbles4, ih]

theorem permBitsGet_eq (permBits n v : ℕ) (hv : v < n) :
    permBitsGet permBits v = natGet (unpackNibbles4 n permBits) v := by
  unfold permBitsGet
  rw [pow4v_eq]
  change (permBits / 16 ^ v) % 16 = natGet (unpackNibbles4 n permBits) v
  induction n generalizing permBits v with
  | zero => omega
  | succ k ih =>
    cases v with
    | zero => simp [unpackNibbles4, natGet]; rfl
    | succ v' =>
      simp only [unpackNibbles4, natGet]
      change (permBits / 16 ^ (v' + 1)) % 16 = natGet (unpackNibbles4 k (permBits / 16)) v'
      rw [← ih (permBits / 16) v' (by omega), Nat.div_div_eq_div_mul, ← pow_succ']

theorem isPermBitsAux_eq (bound mask n code : ℕ) :
    isPermBitsAux bound mask n code = natNodupMaskLt bound mask (unpackNibbles4 n code) := by
  induction n generalizing mask code with
  | zero => rfl
  | succ k ih =>
    simp only [isPermBitsAux, unpackNibbles4, natNodupMaskLt]
    by_cases h1 : Nat.ble bound (Nat.mod code 16) = true
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : Nat.beq (Nat.mod (Nat.div mask (vertexMaskBit (Nat.mod code 16))) 2) 1 = true
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]; exact ih _ _

theorem mapPermBits_cons (permBits x : ℕ) (xs : List ℕ) :
    mapPermBits permBits (x :: xs) = permBitsGet permBits x :: mapPermBits permBits xs := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem mapPermBits_eq (permBits n : ℕ) (f : List ℕ) (hf : ∀ v ∈ f, v < n) :
    mapPermBits permBits f = mapNatGet (unpackNibbles4 n permBits) f := by
  induction f with
  | nil => rfl
  | cons a rest ih =>
    rw [mapPermBits_cons, mapNatGet, permBitsGet_eq permBits n a (hf a List.mem_cons_self),
        ih (fun v hv => hf v (List.mem_cons_of_mem _ hv))]

theorem checkFacesMapBits_eq (permBits n : ℕ) (fs₂ : List (List ℕ)) (mir : Bool)
    (fs₁ : List (List ℕ)) (fm : List ℕ) (hfs₁ : ∀ f ∈ fs₁, ∀ v ∈ f, v < n) :
    checkFacesMapBits permBits fs₂ mir fs₁ fm =
      checkFacesMap (unpackNibbles4 n permBits) fs₂ mir fs₁ fm := by
  induction fs₁ generalizing fm with
  | nil => cases fm <;> rfl
  | cons f rest ih =>
    cases fm with
    | nil => rfl
    | cons idx restIdx =>
      simp only [checkFacesMapBits, checkFacesMap]
      cases listGetOpt fs₂ idx with
      | none => rfl
      | some f₂ =>
        dsimp only
        rw [isRotEqFast_eq, mapPermBits_eq permBits n f (hfs₁ f List.mem_cons_self),
            ih restIdx (fun g hg => hfs₁ g (List.mem_cons_of_mem _ hg))]

theorem checkPeelIsoBits_eq_checkPeelIso (P₁ P₂ : PeelState) (permBits : ℕ) (fmF fmH : List ℕ) (mir
  : Bool)
    (hF : ∀ f ∈ P₁.finals, ∀ v ∈ f, v < P₁.nv) (hH : ∀ h ∈ P₁.holes, ∀ v ∈ h, v < P₁.nv) :
    checkPeelIsoBits P₁ P₂ permBits fmF fmH mir =
      checkPeelIso P₁ P₂ (unpackNibbles4 P₁.nv permBits) fmF fmH mir := by
  unfold checkPeelIsoBits checkPeelIso isPermOfRange
  simp only [listLenAux_eq, Nat.zero_add, unpackNibbles4_length, Nat.beq_refl, Bool.true_and,
      isPermBitsAux_eq, checkFacesMapBits_eq permBits P₁.nv P₂.finals mir P₁.finals fmF hF,
      checkFacesMapBits_eq permBits P₁.nv P₂.holes mir P₁.holes fmH hH]

/-! ### Radix-65536 Packing (`scanFinalsGmp`, `getVCGmp`, `getDual16`) -/

/-- Pack an indexed sequence into a natural number with successive sixteen-bit slots. -/
def pack16Val (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack16Val a n + a n * 65536 ^ n

theorem pack16Val_lt {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i < n, a i < 65536) :
    pack16Val a n < 65536 ^ n := by
  induction n with
  | zero => simp [pack16Val]
  | succ k ih =>
    simp only [pack16Val, pow_succ]
    have hk := ih (fun i hi => ha i (by omega))
    have hak := ha k (by omega)
    nlinarith

theorem pack16Val_add_single {a : ℕ → ℕ} {n v d : ℕ} (hv : v < n) :
    pack16Val (fun i => if i = v then a i + d else a i) n = pack16Val a n + d * 65536 ^ v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [pack16Val]
    by_cases hkv : k = v
    · subst hkv
      have hsame : pack16Val (fun i => if i = k then a i + d else a i) k = pack16Val a k := by
        clear ih
        have hcongr : ∀ m ≤ k, pack16Val (fun i => if i = k then a i + d else a i) m = pack16Val a m
          := by
          intro m hm; induction m with
          | zero => rfl
          | succ j ihj => simp [pack16Val, ihj (by omega), show j ≠ k by omega]
        exact hcongr k le_rfl
      rw [hsame]; simp; ring
    · rw [ih (by omega)]; simp [hkv]; ring

theorem pack16Val_div_mod {a : ℕ → ℕ} {n v : ℕ} (hv : v < n) (ha : ∀ i < n, a i < 65536) :
    (pack16Val a n / 65536 ^ v) % 65536 = a v := by
  have hsplit : ∀ m, v < m → m ≤ n →
      ∃ hi, pack16Val a m = pack16Val a v + a v * 65536 ^ v + hi * 65536 ^ (v + 1) := by
    intro m hvm hmn
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hkv : k = v
      · subst hkv; exact ⟨0, by simp [pack16Val]⟩
      · obtain ⟨hi, hhi⟩ := ih (by omega) (by omega)
        have hpow : 65536 ^ k = 65536 ^ (k - (v + 1)) * 65536 ^ (v + 1) := by
          rw [← pow_add]; congr 1; omega
        refine ⟨hi + a k * 65536 ^ (k - (v + 1)), ?_⟩
        simp only [pack16Val, hhi, hpow]; ring
  obtain ⟨hi, hhi⟩ := hsplit n hv le_rfl
  have hlo : pack16Val a v < 65536 ^ v := pack16Val_lt (fun i h => ha i (by omega))
  have hav : a v < 65536 := ha v hv
  have hpos : 0 < 65536 ^ v := by positivity
  rw [hhi, show pack16Val a v + a v * 65536 ^ v + hi * 65536 ^ (v + 1) =
      pack16Val a v + 65536 ^ v * (a v + 65536 * hi) by rw [pow_succ]; ring]
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hav]

theorem getDual16_pack16Val {a : ℕ → ℕ} {v : ℕ} (hv : v < 16) (ha : ∀ i < 16, a i < 65536) :
    getDual16 (pack16Val a 16) v = a v := by
  unfold getDual16; rw [pow16v_eq]
  change (pack16Val a 16 / 65536 ^ v) % 65536 = a v
  exact pack16Val_div_mod hv ha

theorem getVCGmp_pack16Val {ft fq fr5 fr6 : ℕ → ℕ} {v : ℕ} (hv : v < 16)
    (ht : ∀ i < 16, ft i < 16) (hq : ∀ i < 16, fq i < 16)
    (hr5 : ∀ i < 16, fr5 i < 16) (hr6 : ∀ i < 16, fr6 i < 16) :
    getVCGmp (pack16Val (fun i => ft i + 16 * fq i + 256 * fr5 i + 4096 * fr6 i) 16) v =
      ⟨ft v, fq v, fr5 v, fr6 v⟩ := by
  unfold getVCGmp
  rw [pow16v_eq]
  have hx : Nat.mod (Nat.div (pack16Val (fun i => ft i + 16 * fq i + 256 * fr5 i + 4096 * fr6 i) 16)
    (65536 ^ v)) 65536 =
      ft v + 16 * fq v + 256 * fr5 v + 4096 * fr6 v :=
    pack16Val_div_mod hv (fun i hi => by
      have := ht i hi; have := hq i hi; have := hr5 i hi; have := hr6 i hi; omega)
  dsimp only
  rw [hx]
  have htv := ht v hv; have hqv := hq v hv; have hr5v := hr5 v hv; have hr6v := hr6 v hv
  set x := ft v + 16 * fq v + 256 * fr5 v + 4096 * fr6 v
  have h1 : Nat.mod x 16 = ft v := by change x % 16 = ft v; omega
  have h2 : Nat.mod (Nat.div x 16) 16 = fq v := by change (x / 16) % 16 = fq v; omega
  have h3 : Nat.mod (Nat.div x 256) 16 = fr5 v := by change (x / 256) % 16 = fr5 v; omega
  have h4 : Nat.div x 4096 = fr6 v := by change x / 4096 = fr6 v; omega
  rw [h1, h2, h3, h4]

theorem scanFinalsGmp_eq_pack {fs : List (List ℕ)} {fsq acc : ℕ}
    (hfs : ∀ f ∈ fs, 3 ≤ f.length ∧ f.length ≤ 6 ∧ f.Nodup ∧ ∀ x ∈ f, x < 16) :
    scanFinalsGmp fs fsq acc =
      (faceSqSumAux fs fsq,
       acc + pack16Val (fun v =>
         (vCountFinalsAux v fs 0 0 0 0).t +
         16 * (vCountFinalsAux v fs 0 0 0 0).q +
         256 * (vCountFinalsAux v fs 0 0 0 0).r5 +
         4096 * (vCountFinalsAux v fs 0 0 0 0).r6) 16) := by
  have hadd_f : ∀ (f : List ℕ),
      (∀ x ∈ f, x < 16) → f.Nodup →
      ∀ (d : ℕ) (base : ℕ → ℕ),
      pack16Val (fun v => base v + if v ∈ f then d else 0) 16 =
        pack16Val base 16 + d * (f.map fun x => 65536 ^ x).sum := by
    intro f hflt hnod d base
    induction f generalizing base with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnod
      have hx16 : x < 16 := hflt x List.mem_cons_self
      have hxs16 : ∀ y ∈ xs, y < 16 := fun y hy => hflt y (List.mem_cons_of_mem _ hy)
      have hfn : (fun v => base v + if v ∈ x :: xs then d else 0) =
          (fun v => (if v = x then base v + d else base v) + if v ∈ xs then d else 0) := by
        funext v
        by_cases hvx : v = x
        · subst hvx; simp [hnod.1]
        · simp [hvx]
      rw [hfn, ih hxs16 hnod.2, pack16Val_add_single hx16]
      simp only [List.map_cons, List.sum_cons]; ring
  induction fs generalizing fsq acc with
  | nil =>
    have hp0 : pack16Val (fun _ => 0) 16 = 0 := by decide
    simp [scanFinalsGmp, faceSqSumAux, vCountFinalsAux, hp0]
  | cons f rest ih =>
    have ⟨hlo, hhi, hnod, hlt⟩ := hfs f List.mem_cons_self
    have hrest := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have hstep : ∀ (k d : ℕ) (hk : f.length = k) (hd : d = match k with
      | 3 => 1
      | 4 => 16
      | 5 => 256
      | 6 => 4096
      | _ => 0),
        pack16Val (fun v =>
          (vCountFinalsAux v (f :: rest) 0 0 0 0).t +
          16 * (vCountFinalsAux v (f :: rest) 0 0 0 0).q +
          256 * (vCountFinalsAux v (f :: rest) 0 0 0 0).r5 +
          4096 * (vCountFinalsAux v (f :: rest) 0 0 0 0).r6) 16 =
        pack16Val (fun v =>
          (vCountFinalsAux v rest 0 0 0 0).t +
          16 * (vCountFinalsAux v rest 0 0 0 0).q +
          256 * (vCountFinalsAux v rest 0 0 0 0).r5 +
          4096 * (vCountFinalsAux v rest 0 0 0 0).r6) 16 +
        d * (f.map fun x => 65536 ^ x).sum := by
      intro k d hk hd
      have hfn : (fun v =>
          (vCountFinalsAux v (f :: rest) 0 0 0 0).t +
          16 * (vCountFinalsAux v (f :: rest) 0 0 0 0).q +
          256 * (vCountFinalsAux v (f :: rest) 0 0 0 0).r5 +
          4096 * (vCountFinalsAux v (f :: rest) 0 0 0 0).r6) =
        (fun v =>
          ((vCountFinalsAux v rest 0 0 0 0).t +
           16 * (vCountFinalsAux v rest 0 0 0 0).q +
           256 * (vCountFinalsAux v rest 0 0 0 0).r5 +
           4096 * (vCountFinalsAux v rest 0 0 0 0).r6) +
          if v ∈ f then d else 0) := by
        funext v
        rw [vCountFinalsAux_eq, vCountFinalsAux_eq]
        simp only [Nat.zero_add, List.filter_cons]
        by_cases hv : v ∈ f
        · have hcases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> (subst hd; simp [hv, hk]; omega)
        · simp [hv]
      rw [hfn]
      exact hadd_f f hlt hnod d _
    match f with
    | [a, b, c] =>
      simp only [scanFinalsGmp, faceSqSumAux]
      rw [ih hrest, hstep 3 1 rfl rfl]
      simp only [pow16v_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      congr 1; ring
    | [a, b, c, d] =>
      simp only [scanFinalsGmp, faceSqSumAux]
      rw [ih hrest, hstep 4 16 rfl rfl]
      simp only [pow16v_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      congr 1; ring
    | [a, b, c, d, e] =>
      simp only [scanFinalsGmp, faceSqSumAux]
      rw [ih hrest, hstep 5 256 rfl rfl]
      simp only [pow16v_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      congr 1; ring
    | [a, b, c, d, e, g] =>
      simp only [scanFinalsGmp, faceSqSumAux]
      rw [ih hrest, hstep 6 4096 rfl rfl]
      simp only [pow16v_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      congr 1; ring
    | [] | [_] | [_, _] => simp at hlo hhi
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlo hhi; omega

theorem scanFinalsGmp_eq {fs : List (List ℕ)}
    (hfs : ∀ f ∈ fs, 3 ≤ f.length ∧ f.length ≤ 6 ∧ f.Nodup ∧ ∀ x ∈ f, x < 16)
    (hbnd : ∀ v < 16,
      (vCountFinalsAux v fs 0 0 0 0).t < 16 ∧
      (vCountFinalsAux v fs 0 0 0 0).q < 16 ∧
      (vCountFinalsAux v fs 0 0 0 0).r5 < 16 ∧
      (vCountFinalsAux v fs 0 0 0 0).r6 < 16) :
    (scanFinalsGmp fs 0 0).1 = faceSqSum fs ∧
    ∀ v < 16, getVCGmp (scanFinalsGmp fs 0 0).2 v = vCountFinalsAux v fs 0 0 0 0 := by
  rw [scanFinalsGmp_eq_pack hfs, Nat.zero_add]
  refine ⟨rfl, fun v hv => ?_⟩
  exact getVCGmp_pack16Val hv (fun i hi => (hbnd i hi).1) (fun i hi => (hbnd i hi).2.1)
    (fun i hi => (hbnd i hi).2.2.1) (fun i hi => (hbnd i hi).2.2.2)


end Kepler.Graphs.StaticCert
