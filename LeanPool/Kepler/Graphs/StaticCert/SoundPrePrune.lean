/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundFastEq

/-!
# Sound Pre Prune

Pre-Pruning Hole/Face Occurrence Invariants & `validPeelSpecsAux` Bounds
  (`Kepler.Graphs.StaticCert.SoundPrePrune`).
  Split out from `SoundFastEq.lean` to keep every tracked module < 2,000 LOC.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Kepler.Graphs

/-! ### Pre-Pruning Lower Bounds on `applyPeelSpec` (`c0` & `c1`) -/

theorem applyContactsFast_invariants (C : List ℕ) (cs : List (ℕ × ℕ))
    (lastCi nextV : ℕ) (faceAcc : List ℕ) (holesAcc : List (List ℕ)) :
    let res := applyContactsFast C cs lastCi nextV faceAcc holesAcc
    res.1 = (specInfo cs lastCi 0).1 ∧
    res.2.2.1.length = faceAcc.length + (specInfo cs lastCi 0).2 ∧
    (∀ x ∈ faceAcc, x ∈ res.2.2.1) ∧
    (∀ h ∈ holesAcc, h ∈ res.2.2.2) := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => simp [applyContactsFast, specInfo]
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩
    simp only [applyContactsFast, specInfo]
    have hih := ih ci (nextV + p)
      (appendFast (appendFast faceAcc (freshRangeFastAux nextV p)) [natGet C ci])
      (if Nat.beq p 0 && Nat.beq ci (lastCi + 1) then holesAcc
       else appendFast holesAcc [appendFast (arcSliceFast C lastCi ci) (freshRangeRevAux nextV p
         [])])
    have hflen : (appendFast (appendFast faceAcc (freshRangeFastAux nextV p)) [natGet C ci]).length
      =
        faceAcc.length + p + 1 := by
      rw [appendFast_eq, appendFast_eq, freshRangeFastAux_eq]
      simp [freshRange, Nat.add_assoc]
    have hinfo_fst : ∀ a, (specInfo rest ci a).1 = (specInfo rest ci 0).1 := fun a => by
      rw [specInfo_fst_eq, specInfo_fst_eq]
    have hinfo_add : ∀ a, (specInfo rest ci a).2 = a + (specInfo rest ci 0).2 := by
      intro a; rw [specInfo_eq_extraLen, specInfo_eq_extraLen, Nat.zero_add]
    refine ⟨by rw [hinfo_fst]; exact hih.1, ?_, ?_, ?_⟩
    · rw [hih.2.1, hflen, hinfo_add (0 + p + 1)]; omega
    · intro x hx
      apply hih.2.2.1
      rw [appendFast_eq, appendFast_eq]
      exact List.mem_append_left _ (List.mem_append_left _ hx)
    · intro h hh
      apply hih.2.2.2
      split
      · exact hh
      · rw [appendFast_eq]; exact List.mem_append_left _ hh

theorem applyPeelSpecFastC_newFace_props (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec) :
    let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
    ∃ nf, child.finals = nf :: P.finals ∧
      nf.length = 2 + (specInfo sp.contacts 1 0).2 + sp.pClose ∧
      c0 ∈ nf ∧ c1 ∈ nf := by
  unfold applyPeelSpecFastC
  dsimp only
  have hinv := applyContactsFast_invariants C sp.contacts 1 P.nv [c0, c1] []
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [appendFast_eq, freshRangeFastAux_eq, List.length_append, hinv.2.1]
    simp [freshRange]
  · rw [appendFast_eq]; exact List.mem_append_left _ (hinv.2.2.1 c0 (by simp))
  · rw [appendFast_eq]; exact List.mem_append_left _ (hinv.2.2.1 c1 (by simp))

theorem mem_arcSliceFast_start {C : List ℕ} {iStart iEnd : ℕ}
    (hs : iStart < C.length) (_hle : iStart ≤ iEnd) :
    natGet C iStart ∈ arcSliceFast C iStart iEnd := by
  cases C with
  | nil => simp at hs
  | cons a rest =>
    rw [arcSliceFast_eq, natGet_eq_getElem hs]
    unfold arcSlice
    have htak1 : List.take 1 (a :: rest) = [a] := rfl
    rw [htak1]
    have hlt_ext : iStart < ((a :: rest) ++ [a]).length := by
      rw [List.length_append, List.length_singleton]; omega
    have htake : 0 < (((a :: rest) ++ [a]).drop iStart |>.take (iEnd - iStart + 1)).length := by
      rw [List.length_take, List.length_drop, List.length_append, List.length_singleton]; omega
    have hmem := List.getElem_mem htake
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero] at hmem
    have heq : ((a :: rest) ++ [a])[iStart]'hlt_ext = (a :: rest)[iStart]'hs :=
      List.getElem_append_left hs
    rw [← heq]
    exact hmem

theorem mem_arcSliceFast_end_wrap {C : List ℕ} {lastCi : ℕ}
    (hpos : 0 < C.length) (hlc : lastCi < C.length) :
    natGet C 0 ∈ arcSliceFast C lastCi C.length := by
  cases C with
  | nil => simp at hpos
  | cons a rest =>
    rw [arcSliceFast_eq, natGet_eq_getElem hpos]
    unfold arcSlice
    have htak1 : List.take 1 (a :: rest) = [a] := rfl
    rw [htak1]
    have hidx : (a :: rest).length - lastCi < (((a :: rest) ++ [a]).drop lastCi |>.take ((a ::
      rest).length - lastCi + 1)).length := by
      rw [List.length_take, List.length_drop, List.length_append, List.length_singleton]; omega
    have hmem := List.getElem_mem hidx
    simp only [List.getElem_take, List.getElem_drop] at hmem
    have hsum : lastCi + ((a :: rest).length - lastCi) = (a :: rest).length := by omega
    have hlen_ext : lastCi + ((a :: rest).length - lastCi) < ((a :: rest) ++ [a]).length := by
      rw [List.length_append, List.length_singleton]; omega
    have heq : ((a :: rest) ++ [a])[lastCi + ((a :: rest).length - lastCi)]'hlen_ext = (a ::
      rest)[0]'hpos := by
      have h1 : ((a :: rest) ++ [a])[lastCi + ((a :: rest).length - lastCi)]'hlen_ext =
          ((a :: rest) ++ [a])[(a :: rest).length]'(by
            rw [List.length_append, List.length_singleton]
            omega) := by
        congr 1
      rw [h1, List.getElem_append_right (le_refl _)]; simp
    rw [← heq]
    exact hmem

theorem applyPeelSpecFastC_c0_hOcc_ge (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (hm : m = C.length) (hpos : 0 < C.length) (hc0 : c0 = natGet C 0)
    (hlc : (specInfo sp.contacts 1 0).1 < C.length) :
    let lastCi := (specInfo sp.contacts 1 0).1
    let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))
    vCountHolesAux c0 holesRest 0 + (if c0Open then 1 else 0) ≤
      vCountHoles (applyPeelSpecFastC P C m holesRest c0 c1 sp) c0 := by
  unfold vCountHoles applyPeelSpecFastC
  dsimp only
  have hinv := applyContactsFast_invariants C sp.contacts 1 P.nv [c0, c1] []
  rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
  simp only [Nat.zero_add]
  rw [hinv.1]
  by_cases hcl : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = true
  · simp [hcl]
  · have hclf : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = false :=
      Bool.eq_false_iff.mpr hcl
    simp only [hclf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_left,
      appendFast_eq, List.filter_append, List.length_append]
    have hmem : c0 ∈ appendFast (arcSliceFast C (specInfo sp.contacts 1 0).1 m)
        (freshRangeRevAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 sp.pClose []) :=
          by
      rw [appendFast_eq, hm, hc0]
      exact List.mem_append_left _ (mem_arcSliceFast_end_wrap hpos hlc)
    simp [appendFast_eq] at hmem ⊢
    simp [hmem]

theorem applyPeelSpecFastC_c1_hOcc_ge (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (hm : m = C.length) (hm2 : 2 ≤ C.length) (hc1 : c1 = natGet C 1)
    (hfirst : ∀ ci p rest, sp.contacts = (ci, p) :: rest → 1 < ci ∧ ci < m) :
    vCountHolesAux c1 holesRest 0 + (if specC1Open m sp then 1 else 0) ≤
      vCountHoles (applyPeelSpecFastC P C m holesRest c0 c1 sp) c1 := by
  unfold vCountHoles applyPeelSpecFastC
  dsimp only
  rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
  simp only [Nat.zero_add]
  cases hcs : sp.contacts with
  | nil =>
    simp only [specC1Open, hcs, applyContactsFast]
    by_cases hcl : (Nat.beq sp.pClose 0 && Nat.beq m 2) = true
    · simp [hcl]
    · have hclf : (Nat.beq sp.pClose 0 && Nat.beq m 2) = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_left,
        appendFast_eq]
      have hmem : c1 ∈ appendFast (arcSliceFast C 1 m) (freshRangeRevAux P.nv sp.pClose []) := by
        rw [appendFast_eq, hc1]
        exact List.mem_append_left _ (mem_arcSliceFast_start (by omega) (by omega))
      simp [appendFast_eq] at hmem ⊢
      simp [hmem]
  | cons cp rest =>
    rcases cp with ⟨ci, p⟩
    have ⟨hci1, hcim⟩ := hfirst ci p rest hcs
    by_cases h20 : ci = 2 ∧ p = 0
    · rcases h20 with ⟨rfl, rfl⟩; simp [specC1Open, hcs]
    · have hopen : specC1Open m sp = true := by
        unfold specC1Open; rw [hcs]
        cases ci with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ n' =>
            cases n' with
            | zero =>
              cases p with
              | zero => exact absurd ⟨rfl, rfl⟩ h20
              | succ _ => rfl
            | succ _ => rfl
      have hnot20 : (Nat.beq p 0 && Nat.beq ci 2) = false := by
        cases hb : Nat.beq p 0 && Nat.beq ci 2
        · rfl
        · simp only [Bool.and_eq_true, Nat.beq_eq] at hb
          exact absurd ⟨hb.2, hb.1⟩ h20
      rw [hopen, ite_eq_left rfl]
      simp only [applyContactsFast, hnot20, Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_left]
      set sh := appendFast (arcSliceFast C 1 ci) (freshRangeRevAux P.nv p [])
      have hinv := applyContactsFast_invariants C rest ci (P.nv + p)
        (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv p)) [natGet C ci])
        (appendFast [] [sh])
      have hsh_in : sh ∈ (applyContactsFast C rest ci (P.nv + p)
          (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv p)) [natGet C ci])
          (appendFast [] [sh])).2.2.2 := hinv.2.2.2 sh (by simp [appendFast_eq])
      have hc1_sh : c1 ∈ sh := by
        dsimp only [sh]; rw [appendFast_eq, hc1]
        exact List.mem_append_left _ (mem_arcSliceFast_start (by omega) (by omega))
      refine List.length_pos_of_mem (List.mem_filter.mpr ⟨?_, decide_eq_true hc1_sh⟩)
      split
      · exact hsh_in
      · rw [appendFast_eq]; exact List.mem_append_left _ hsh_in

theorem mem_arcSliceFast_indices {C : List ℕ} {iStart iEnd v : ℕ}
    (hle : iStart ≤ iEnd) (hiEnd : iEnd ≤ C.length) (hv : v ∈ arcSliceFast C iStart iEnd) :
    (∃ (j : ℕ) (hj : j < C.length), iStart ≤ j ∧ j ≤ iEnd ∧ C[j]'hj = v) ∨
    (iEnd = C.length ∧ ∃ h0 : 0 < C.length, C[0]'h0 = v) := by
  rw [arcSliceFast_eq] at hv
  unfold arcSlice at hv
  cases C with
  | nil => simp at hv
  | cons a rest =>
    have htak1 : List.take 1 (a :: rest) = [a] := rfl
    rw [htak1] at hv
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
    rw [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hk
    rw [List.getElem_take, List.getElem_drop] at hget
    by_cases hlt : iStart + k < (a :: rest).length
    · left
      refine ⟨iStart + k, hlt, by omega, by omega, ?_⟩
      rw [List.getElem_append_left hlt] at hget
      exact hget
    · right
      have heq_len : iStart + k = (a :: rest).length := by omega
      refine ⟨by omega, by simp, ?_⟩
      have h1 : ((a :: rest) ++ [a])[iStart + k]'(by
            rw [List.length_append, List.length_singleton]
            omega) =
          ((a :: rest) ++ [a])[(a :: rest).length]'(by
            rw [List.length_append, List.length_singleton]
            omega) := by
        congr 1
      rw [h1, List.getElem_append_right (le_refl _)] at hget
      simpa using hget

theorem freshRangeRevAux_ge {lo start n : ℕ} {acc : List ℕ} {v : ℕ}
    (hlo : lo ≤ start) (hv : v ∈ freshRangeRevAux start n acc) (hacc : ∀ x ∈ acc, lo ≤ x) : lo ≤ v
      := by
  induction n generalizing start acc with
  | zero => exact hacc v hv
  | succ k ih =>
    simp only [freshRangeRevAux] at hv
    exact ih (by omega) hv (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hlo
      · exact hacc x hxr)

theorem applyContactsFast_subholes_mem (C : List ℕ) (nv0 lo : ℕ) (cs : List (ℕ × ℕ))
    (lastCi nextV : ℕ) (faceAcc : List ℕ) (holesAcc : List (List ℕ))
    (hlo : lo ≤ lastCi) (hnv : nv0 ≤ nextV)
    (hcs : ∀ c ∈ cs, lastCi < c.1 ∧ c.1 < C.length)
    (hpw : cs.Pairwise (fun a b => a.1 < b.1))
    (hacc : ∀ sh ∈ holesAcc, ∀ v ∈ sh, (∃ (j : ℕ) (hj : j < C.length), lo ≤ j ∧ C[j]'hj = v) ∨ nv0 ≤
      v) :
    (lo ≤ (applyContactsFast C cs lastCi nextV faceAcc holesAcc).1) ∧
    (nv0 ≤ (applyContactsFast C cs lastCi nextV faceAcc holesAcc).2.1) ∧
    ∀ sh ∈ (applyContactsFast C cs lastCi nextV faceAcc holesAcc).2.2.2,
      ∀ v ∈ sh, (∃ (j : ℕ) (hj : j < C.length), lo ≤ j ∧ C[j]'hj = v) ∨ nv0 ≤ v := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => exact ⟨hlo, hnv, hacc⟩
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩
    have ⟨hci_gt, hci_lt⟩ := hcs (ci, p) List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    simp only [applyContactsFast]
    refine ih ci (nextV + p) _ _ (by omega) (by omega)
      (fun c hc => ⟨hpw.1 c hc, (hcs c (List.mem_cons_of_mem _ hc)).2⟩) hpw.2 ?_
    intro sh hsh v hv
    split at hsh
    · exact hacc sh hsh v hv
    · rw [appendFast_eq] at hsh
      rcases List.mem_append.mp hsh with hsh1 | hsh2
      · exact hacc sh hsh1 v hv
      · rw [List.mem_singleton.mp hsh2, appendFast_eq] at hv
        rcases List.mem_append.mp hv with harc | hfr
        · rcases mem_arcSliceFast_indices (by omega) (by omega) harc with ⟨j, hj, hj1, _, rfl⟩ |
          ⟨heq, _⟩
          · exact Or.inl ⟨j, hj, by omega, rfl⟩
          · omega
        · exact Or.inr (freshRangeRevAux_ge hnv hfr (fun _ h => by cases h))

theorem validPeelSpecsAux_contacts_pw {maxFace maxVerts : ℕ} {P : PeelState} {C : List ℕ} {m : ℕ} :
    ∀ {fuel lastCi curLen curFresh : ℕ} {sp : PeelSpec},
      sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh →
      (∀ c ∈ sp.contacts, lastCi < c.1 ∧ c.1 < m) ∧ sp.contacts.Pairwise (fun a b => a.1 < b.1) :=
        by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [validPeelSpecsAux] at h
  | succ f ih =>
    intro lastCi curLen curFresh sp hmem
    unfold validPeelSpecsAux at hmem
    dsimp only at hmem
    rcases List.mem_append.mp hmem with hclose | hcont
    · by_cases hcond1 : (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) = true
      · rw [ite_eq_left hcond1] at hclose
        by_cases hmp1 : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts
              - (P.nv + curFresh))
        · rw [ite_eq_left hmp1] at hclose
          simp only [List.mem_filterMap, List.mem_range] at hclose
          rcases hclose with ⟨dp, _, hsp⟩
          set minP := if curLen < 3 then 3 - curLen else 0
          set p := minP + dp
          by_cases hnoedge : (p == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0)
            (C.getD 0 0)) = true
          · rw [ite_eq_left hnoedge] at hsp; cases hsp
          · rw [ite_eq_right hnoedge] at hsp
            simp only [Option.some.injEq] at hsp; subst hsp
            exact ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
        · rw [ite_eq_right hmp1] at hclose; simp at hclose
      · rw [ite_eq_right hcond1] at hclose; simp at hclose
    · split at hcont
      · simp only [List.mem_flatMap, List.mem_range] at hcont
        rcases hcont with ⟨dci, hdci, p, _, hsp⟩
        split at hsp
        · simp at hsp
        · simp only [List.mem_map] at hsp
          rcases hsp with ⟨sp', hsp', rfl⟩
          have hlt_next : lastCi + 1 + dci < m := by omega
          obtain ⟨hall, hpw⟩ := ih hsp'
          refine ⟨fun c hc => ?_, List.pairwise_cons.mpr ⟨fun c hc => (hall c hc).1, hpw⟩⟩
          rcases List.mem_cons.mp hc with rfl | hcr
          · exact ⟨by omega, hlt_next⟩
          · exact ⟨by have := (hall c hcr).1; omega, (hall c hcr).2⟩
      · simp at hcont

theorem applyPeelSpecFastC_c0_hOcc_eq_of_closed (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (_hm : m = C.length) (hpos : 0 < C.length) (hnd : C.Nodup)
    (hc0 : c0 = natGet C 0) (hc0_lt : c0 < P.nv)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hclosed : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = true) :
    vCountHoles (applyPeelSpecFastC P C m holesRest c0 c1 sp) c0 = vCountHolesAux c0 holesRest 0 :=
      by
  unfold vCountHoles applyPeelSpecFastC
  dsimp only
  have hinv := applyContactsFast_invariants C sp.contacts 1 P.nv [c0, c1] []
  rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
  simp only [Nat.zero_add]
  rw [hinv.1, ite_eq_left hclosed]
  have hsub := (applyContactsFast_subholes_mem C P.nv 1 sp.contacts 1 P.nv [c0, c1] []
    (le_refl 1) (le_refl P.nv) hcs hpw (fun _ h => by cases h)).2.2
  have hzero : (List.filter (fun h => decide (c0 ∈ h))
      (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.2).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro sh hsh hmem
    have hc0_in : c0 ∈ sh := of_decide_eq_true hmem
    rcases hsub sh hsh c0 hc0_in with ⟨j, hj, hj1, hget⟩ | hge
    · rw [hc0, natGet_eq_getElem hpos] at hget
      have := (List.Nodup.getElem_inj_iff hnd).mp hget
      omega
    · omega
  rw [hzero, Nat.add_zero]

theorem applyPeelSpecFastC_c1_hOcc_eq_of_closed (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (hm : m = C.length) (hm3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hc1 : c1 = natGet C 1) (hc1_lt : c1 < P.nv)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hclosed : specC1Open m sp = false) :
    vCountHoles (applyPeelSpecFastC P C m holesRest c0 c1 sp) c1 = vCountHolesAux c1 holesRest 0 :=
      by
  have hcons : ∃ rest, sp.contacts = (2, 0) :: rest := by
    unfold specC1Open at hclosed
    cases h : sp.contacts with
    | nil =>
      rw [h] at hclosed
      have hne : Nat.beq m 2 = false := by
        cases hb : Nat.beq m 2
        · rfl
        · have := Nat.beq_eq.mp hb
          omega
      simp [hne] at hclosed
    | cons cp rest =>
      rcases cp with ⟨ci, p⟩
      rw [h] at hclosed
      cases ci with
      | zero => simp at hclosed
      | succ n =>
        cases n with
        | zero => simp at hclosed
        | succ n' =>
          cases n' with
          | zero =>
            cases p with
            | zero => exact ⟨rest, rfl⟩
            | succ _ => simp at hclosed
          | succ _ => simp at hclosed
  obtain ⟨rest, hcs_eq⟩ := hcons
  rw [hcs_eq, List.pairwise_cons] at hpw
  have hrest_cs : ∀ c ∈ rest, 2 < c.1 ∧ c.1 < C.length := fun c hc =>
    ⟨hpw.1 c hc, (hcs c (hcs_eq ▸ List.mem_cons_of_mem _ hc)).2⟩
  unfold vCountHoles applyPeelSpecFastC
  dsimp only
  rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
  simp only [Nat.zero_add, hcs_eq, applyContactsFast]
  have hskip : (Nat.beq 0 0 && Nat.beq 2 (1 + 1)) = true := rfl
  simp only [hskip, ↓reduceIte, Nat.add_zero]
  have hsub_all := applyContactsFast_subholes_mem C P.nv 2 rest 2 P.nv
    (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []
    (le_refl 2) (le_refl P.nv) hrest_cs hpw.2 (fun _ h => by cases h)
  have hnot_in : ∀ sh ∈ (applyContactsFast C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []).2.2.2, c1 ∉ sh
        := by
    intro sh hsh hc1_in
    rcases hsub_all.2.2 sh hsh c1 hc1_in with ⟨j, hj, hj2, hget⟩ | hge
    · rw [hc1, natGet_eq_getElem (by omega)] at hget
      have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
    · omega
  have hlc_lt : (applyContactsFast C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []).1 < C.length :=
        by
    have hinv := applyContactsFast_invariants C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []
    rw [hinv.1, specInfo_fst_eq]
    have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ), init < C.length → (∀ c ∈ l, c.1 < C.length) →
        l.foldl (fun _ x => x.1) init < C.length := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons x xs ih => intro init _ hl; exact ih x.1 (hl x List.mem_cons_self) (fun c hc => hl c
        (List.mem_cons_of_mem _ hc))
    exact hfold rest 2 (by omega) (fun c hc => (hrest_cs c hc).2)
  have hnot_close : c1 ∉ appendFast (arcSliceFast C (applyContactsFast C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []).1 m)
      (freshRangeRevAux (applyContactsFast C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []).2.1 sp.pClose
        []) := by
    rw [appendFast_eq]
    intro hc1_in
    rcases List.mem_append.mp hc1_in with harc | hfr
    · rcases mem_arcSliceFast_indices (by omega) (by omega) harc with ⟨j, hj, hj_ge, _, hget⟩ | ⟨_,
      h0, hget⟩
      · rw [hc1, natGet_eq_getElem (by omega)] at hget
        have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
      · rw [hc1, natGet_eq_getElem (by omega)] at hget
        have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
    · have := freshRangeRevAux_ge hsub_all.2.1 hfr (fun _ h => by cases h); omega
  rw [Nat.add_eq_left, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro sh hsh hmem
  have hc1_in : c1 ∈ sh := of_decide_eq_true hmem
  split at hsh
  · exact hnot_in sh hsh hc1_in
  · rw [appendFast_eq] at hsh
    rcases List.mem_append.mp hsh with h1 | h2
    · exact hnot_in sh h1 hc1_in
    · rw [List.mem_singleton.mp h2] at hc1_in
      exact hnot_close hc1_in

theorem validPeelSpecsAux_contacts_bounds {maxFace maxVerts : ℕ} {P : PeelState} {C : List ℕ} {m :
  ℕ} :
    ∀ {fuel lastCi curLen curFresh : ℕ} {sp : PeelSpec},
      sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh →
      lastCi < m →
      (specInfo sp.contacts lastCi 0).1 < m ∧
      ∀ ci p rest, sp.contacts = (ci, p) :: rest → lastCi < ci ∧ ci < m := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [validPeelSpecsAux] at h
  | succ f ih =>
    intro lastCi curLen curFresh sp hmem hlc
    unfold validPeelSpecsAux at hmem
    dsimp only at hmem
    rcases List.mem_append.mp hmem with hclose | hcont
    · by_cases hcond1 : (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) = true
      · rw [ite_eq_left hcond1] at hclose
        by_cases hmp1 : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts
              - (P.nv + curFresh))
        · rw [ite_eq_left hmp1] at hclose
          simp only [List.mem_filterMap, List.mem_range] at hclose
          rcases hclose with ⟨dp, _, hsp⟩
          set minP := if curLen < 3 then 3 - curLen else 0
          set p := minP + dp
          by_cases hnoedge : (p == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0)
            (C.getD 0 0)) = true
          · rw [ite_eq_left hnoedge] at hsp; cases hsp
          · rw [ite_eq_right hnoedge] at hsp
            simp only [Option.some.injEq] at hsp; subst hsp
            exact ⟨hlc, fun _ _ _ h => by simp at h⟩
        · rw [ite_eq_right hmp1] at hclose; simp at hclose
      · rw [ite_eq_right hcond1] at hclose; simp at hclose
    · split at hcont
      · rename_i hcond
        simp only [List.mem_flatMap, List.mem_range] at hcont
        rcases hcont with ⟨dci, hdci, p, _, hsp⟩
        split at hsp
        · simp at hsp
        · simp only [List.mem_map] at hsp
          rcases hsp with ⟨sp', hsp', rfl⟩
          have hlt_next : lastCi + 1 + dci < m := by omega
          have hih := ih hsp' hlt_next
          refine ⟨?_, ?_⟩
          · rw [specInfo_fst_eq]; simp only [List.foldl_cons]
            rw [← specInfo_fst_eq]; exact hih.1
          · intro ci' p' rest' hcons
            injection hcons with hpair _
            injection hpair with hci_eq _
            subst hci_eq; exact ⟨by omega, hlt_next⟩
      · simp at hcont

theorem validPeelSpecsAux_len_le {maxF maxV : ℕ} {P : PeelState} {C : List ℕ}
    {fuel lastCi curLen curFresh : ℕ} {sp' : PeelSpec}
    (h : sp' ∈ validPeelSpecsAux maxF maxV P C C.length fuel lastCi curLen curFresh) :
    curLen + (specInfo sp'.contacts 1 0).2 + sp'.pClose ≤ maxF := by
  induction fuel generalizing lastCi curLen curFresh sp' with
  | zero => simp [validPeelSpecsAux] at h
  | succ f ih =>
    unfold validPeelSpecsAux at h; dsimp only at h
    rcases List.mem_append.mp h with hcl | hco
    · by_cases hc1 : (decide (curLen ≤ maxF) && decide (P.nv + curFresh ≤ maxV)) = true
      · rw [ite_eq_left hc1] at hcl
        by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxF - curLen ≤ maxV - (P.nv + curFresh) then maxF - curLen else maxV - (P.nv +
              curFresh))
        · rw [ite_eq_left hmp] at hcl
          simp only [List.mem_filterMap, List.mem_range] at hcl
          rcases hcl with ⟨dp, hdp, hfm⟩
          set minP := if curLen < 3 then 3 - curLen else 0
          by_cases hne : (minP + dp == 0 && decide (lastCi + 1 < C.length) && hasEdge P (C.getD
            lastCi 0) (C.getD 0 0)) = true
          · rw [ite_eq_left hne] at hfm; cases hfm
          · rw [ite_eq_right hne] at hfm; simp only [Option.some.injEq] at hfm; subst hfm
            simp only [specInfo]
            have hclm : curLen ≤ maxF := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1; exact hc1.1
            have hminP : minP = if curLen < 3 then 3 - curLen else 0 := rfl
            by_cases h3 : curLen < 3
            · simp only [ite_eq_left h3] at hmp hdp hminP ⊢
              by_cases hle : maxF - curLen ≤ maxV - (P.nv + curFresh)
              · simp only [ite_eq_left hle] at hmp hdp; omega
              · simp only [ite_eq_right hle] at hmp hdp; omega
            · simp only [ite_eq_right h3] at hmp hdp hminP ⊢
              by_cases hle : maxF - curLen ≤ maxV - (P.nv + curFresh)
              · simp only [ite_eq_left hle] at hmp hdp; omega
              · simp only [ite_eq_right hle] at hmp hdp; omega
        · rw [ite_eq_right hmp] at hcl; simp at hcl
      · rw [ite_eq_right hc1] at hcl; simp at hcl
    · split at hco
      · simp only [List.mem_flatMap, List.mem_range] at hco
        rcases hco with ⟨dci, _, p, _, hsm⟩
        split at hsm
        · simp at hsm
        · simp only [List.mem_map] at hsm
          rcases hsm with ⟨sp2, hsp2, rfl⟩
          have := ih hsp2
          have hinfo : (specInfo ((lastCi + 1 + dci, p) :: sp2.contacts) 1 0).2 =
              p + 1 + (specInfo sp2.contacts 1 0).2 := by
            rw [specInfo_eq_extraLen, specInfo_eq_extraLen]; simp
          dsimp only; rw [hinfo]; omega
      · simp at hco

theorem eraseIdxFast_subset {α : Type} (l : List α) (i : ℕ) :
    ∀ x ∈ eraseIdxFast l i, x ∈ l := by
  induction l generalizing i with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro x hx
    cases i with
    | zero => exact List.mem_cons_of_mem _ hx
    | succ k =>
      simp only [eraseIdxFast, List.mem_cons] at hx ⊢
      rcases hx with rfl | hxr
      · exact Or.inl rfl
      · exact Or.inr (ih k x hxr)

theorem vCountHolesAux_eraseIdx_le (v : ℕ) (hs : List (List ℕ)) (i : ℕ) :
    vCountHolesAux v (eraseIdxFast hs i) 0 ≤ vCountHolesAux v hs 0 := by
  rw [vCountHolesAux_eq, vCountHolesAux_eq]; simp only [Nat.zero_add]
  induction hs generalizing i with
  | nil => simp [eraseIdxFast]
  | cons h rest ih =>
    cases i with
    | zero => simp only [eraseIdxFast, List.filter_cons]; split <;> simp
    | succ k => simp only [eraseIdxFast, List.filter_cons]; have hle := ih k; split <;> simp <;>
      omega

theorem mem_arcSliceFast_end {C : List ℕ} {iStart iEnd : ℕ}
    (hle : iStart ≤ iEnd) (he : iEnd < C.length) :
    natGet C iEnd ∈ arcSliceFast C iStart iEnd := by
  cases C with
  | nil => simp at he
  | cons a rest =>
    rw [arcSliceFast_eq, natGet_eq_getElem he]
    unfold arcSlice
    have htak1 : List.take 1 (a :: rest) = [a] := rfl
    rw [htak1]
    have hlt_ext : iEnd < ((a :: rest) ++ [a]).length := by
      rw [List.length_append, List.length_singleton]; omega
    have hidx : iEnd - iStart < (((a :: rest) ++ [a]).drop iStart |>.take (iEnd - iStart +
      1)).length := by
      rw [List.length_take, List.length_drop, List.length_append, List.length_singleton]; omega
    have hmem := List.getElem_mem hidx
    simp only [List.getElem_take, List.getElem_drop] at hmem
    have heq : ((a :: rest) ++ [a])[iStart + (iEnd - iStart)]'(by omega) = (a :: rest)[iEnd]'he :=
      by
      have h1 : ((a :: rest) ++ [a])[iStart + (iEnd - iStart)]'(by omega) =
          ((a :: rest) ++ [a])[iEnd]'hlt_ext := by congr 1; omega
      rw [h1, List.getElem_append_left he]
    rw [← heq]; exact hmem

theorem freshRangeFastAux_ge {lo start n v : ℕ} (hlo : lo ≤ start)
    (hv : v ∈ freshRangeFastAux start n) : lo ≤ v := by
  rw [freshRangeFastAux_eq] at hv
  simp only [freshRange, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨k, _, rfl⟩; omega

theorem applyContactsFast_face_verts (C : List ℕ) (nv0 : ℕ) (cs : List (ℕ × ℕ))
    (lastCi nextV : ℕ) (faceAcc : List ℕ) (holesAcc : List (List ℕ))
    (hnv : nv0 ≤ nextV) (hcs : ∀ c ∈ cs, c.1 < C.length)
    (hfa : ∀ x ∈ faceAcc, x ∈ C ∨ nv0 ≤ x) :
    ∀ x ∈ (applyContactsFast C cs lastCi nextV faceAcc holesAcc).2.2.1, x ∈ C ∨ nv0 ≤ x := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => exact hfa
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩
    simp only [applyContactsFast]
    apply ih ci (nextV + p) _ _ (by omega) (fun c hc => hcs c (List.mem_cons_of_mem _ hc))
    intro x hx
    rw [appendFast_eq, appendFast_eq] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_append.mp h1 with hfa' | hfr
      · exact hfa x hfa'
      · exact Or.inr (freshRangeFastAux_ge hnv hfr)
    · rw [List.mem_singleton.mp h2]
      have hlt := hcs (ci, p) List.mem_cons_self
      rw [natGet_eq_getElem hlt]
      exact Or.inl (List.getElem_mem hlt)

theorem applyPeelSpecFastC_nonC_inv (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (hm : m = C.length) (hm3 : 3 ≤ C.length)
    (hc0 : c0 = natGet C 0) (hc1 : c1 = natGet C 1)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hlc : (specInfo sp.contacts 1 0).1 < C.length)
    {u : ℕ} (hult : u < P.nv) (huC : u ∉ C) :
    let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
    (∀ nf, child.finals = nf :: P.finals → u ∉ nf) ∧
    vCountFinals child u = vCountFinals P u ∧
    vCountHoles child u = vCountHolesAux u holesRest 0 ∧
    (∀ h ∈ child.holes, h ∈ holesRest ∨ u ∉ h) := by
  set child := applyPeelSpecFastC P C m holesRest c0 c1 sp
  have hinv := applyContactsFast_invariants C sp.contacts 1 P.nv [c0, c1] []
  have hsub := applyContactsFast_subholes_mem C P.nv 1 sp.contacts 1 P.nv [c0, c1] []
    (le_refl 1) (le_refl P.nv) hcs hpw (fun _ h => by cases h)
  have hu_nf : u ∉ appendFast (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.1
      (freshRangeFastAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 sp.pClose) := by
    rw [appendFast_eq]; intro hmem
    rcases List.mem_append.mp hmem with hf | hfr
    · have hv := applyContactsFast_face_verts C P.nv sp.contacts 1 P.nv [c0, c1] []
        (le_refl P.nv) (fun c hc => (hcs c hc).2) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rw [hc0, natGet_eq_getElem (by omega)]; exact Or.inl (List.getElem_mem _)
          · rw [hc1, natGet_eq_getElem (by omega)]; exact Or.inl (List.getElem_mem _)) u hf
      rcases hv with hC | hge
      · exact huC hC
      · omega
    · have := freshRangeFastAux_ge hsub.2.1 hfr; omega
  have hu_sub : ∀ sh ∈ (if (Nat.beq sp.pClose 0 && Nat.beq m (applyContactsFast C sp.contacts 1 P.nv
    [c0, c1] []).1.succ) = true then
      (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.2
    else appendFast (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.2
      [appendFast (arcSliceFast C (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).1 m)
        (freshRangeRevAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 sp.pClose [])]),
          u ∉ sh := by
    intro sh hsh huin
    have hnot1 : ∀ s ∈ (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.2, u ∉ s := fun s hs
      hu_s => by
      rcases hsub.2.2 s hs u hu_s with ⟨j, hj, _, rfl⟩ | hge
      · exact huC (List.getElem_mem hj)
      · omega
    split at hsh
    · exact hnot1 sh hsh huin
    · rw [appendFast_eq] at hsh
      rcases List.mem_append.mp hsh with h1 | h2
      · exact hnot1 sh h1 huin
      · rw [List.mem_singleton.mp h2, appendFast_eq] at huin
        rcases List.mem_append.mp huin with harc | hfr
        · rw [hinv.1, hm] at harc
          rcases mem_arcSliceFast_indices (by omega) (le_refl C.length) harc with ⟨j, hj, _, _, rfl⟩
            | ⟨_, h0, rfl⟩
          · exact huC (List.getElem_mem hj)
          · exact huC (List.getElem_mem h0)
        · have := freshRangeRevAux_ge hsub.2.1 hfr (fun _ h => by cases h); omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nf hfin
    have hfeq : nf = appendFast (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.1
        (freshRangeFastAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 sp.pClose) :=
      (List.cons.inj hfin).1.symm
    rw [hfeq]; exact hu_nf
  · unfold vCountFinals child applyPeelSpecFastC; dsimp only; rw [vCountFinalsAux_cons]
    have hnc : natContains u (appendFast (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.1
        (freshRangeFastAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 sp.pClose)) =
          false := by
      cases hb : natContains u (appendFast (applyContactsFast C sp.contacts 1 P.nv [c0, c1]
        []).2.2.1
          (freshRangeFastAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 sp.pClose))
      · rfl
      · exact absurd ((natContains_eq _ _).mp hb) hu_nf
    rw [hnc]; rfl
  · unfold vCountHoles child applyPeelSpecFastC; dsimp only
    rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
    simp only [Nat.zero_add]
    have hzero : (List.filter (fun (h : List ℕ) => decide (u ∈ h))
        (if (Nat.beq sp.pClose 0 && Nat.beq m (applyContactsFast C sp.contacts 1 P.nv [c0, c1]
          []).1.succ) = true then
          (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.2
        else appendFast (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.2
          [appendFast (arcSliceFast C (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).1 m)
            (freshRangeRevAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 sp.pClose
              [])])).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro sh hsh hmem; exact hu_sub sh hsh
        (of_decide_eq_true hmem)
    rw [hzero, Nat.add_zero]
  · intro h hh; unfold child applyPeelSpecFastC at hh; dsimp only at hh
    rw [appendFast_eq] at hh
    rcases List.mem_append.mp hh with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hu_sub h h2)

/-- Appending the hole on the left of the contact `hci` adds exactly one hole through that contact
vertex. -/
private theorem leftHole_filter_length (C : List ℕ) (nv0 : ℕ)
    (nextV : ℕ) (holesAcc : List (List ℕ)) (hci hp : ℕ)
    (hhci_lt : (hci, hp).1 < C.length) (prevCi : ℕ) :
    let v : ℕ := natGet C hci
    ∀ (_hvlt : v < nv0),
    ∀ (_hv_get : v = C[hci]),
    ∀ (_hv_not_acc : ∀ sh ∈ holesAcc, v ∉ sh),
    ∀ (_hfilt_acc : (List.filter (fun h ↦ decide (v ∈ h)) holesAcc).length = 0),
    let shL : List ℕ := appendFast (arcSliceFast C prevCi hci) (freshRangeRevAux nextV hp [])
    ∀ (_hv_shL : v ∈ shL),
    let holes1 : List (List ℕ) := if (hp.beq 0 && hci.beq (prevCi + 1)) = true then holesAcc
      else appendFast holesAcc [shL]
    (List.filter (fun h ↦ decide (v ∈ h)) holes1).length =
      if (!(hp.beq 0 && hci.beq (prevCi + 1))) = true then 1 else 0 := by
  intro v hvlt hv_get hv_not_acc hfilt_acc shL hv_shL holes1
  dsimp only [holes1]
  by_cases hcl : (Nat.beq hp 0 && Nat.beq hci (prevCi + 1)) = true
  · simp [hcl, hfilt_acc]
  · have hclf : (Nat.beq hp 0 && Nat.beq hci (prevCi + 1)) = false :=
      Bool.eq_false_iff.mpr hcl
    simp only [hclf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, appendFast_eq,
      List.filter_append, List.length_append, hfilt_acc, Nat.zero_add]; simp [hv_shL]

/-- Appending the hole on the right of the contact `hci` adds exactly one more hole through that
contact vertex. -/
private theorem rightHole_filter_length (C : List ℕ) (nv0 : ℕ)
    (nextV : ℕ) (holesAcc : List (List ℕ)) (hci hp : ℕ)
    (hhci_lt : (hci, hp).1 < C.length) (prevCi : ℕ) :
    let v : ℕ := natGet C hci
    ∀ (_hvlt : v < nv0),
    ∀ (_hv_get : v = C[hci]),
    ∀ (_hv_not_acc : ∀ sh ∈ holesAcc, v ∉ sh),
    ∀ (_hfilt_acc : (List.filter (fun h ↦ decide (v ∈ h)) holesAcc).length = 0),
    let shL : List ℕ := appendFast (arcSliceFast C prevCi hci) (freshRangeRevAux nextV hp [])
    ∀ (_hv_shL : v ∈ shL),
    let holes1 : List (List ℕ) := if (hp.beq 0 && hci.beq (prevCi + 1)) = true then holesAcc
      else appendFast holesAcc [shL]
    ∀ (_hfilt_h1 : (List.filter (fun h ↦ decide (v ∈ h)) holes1).length =
          if (!(hp.beq 0 && hci.beq (prevCi + 1))) = true then 1 else 0),
    ∀ (nextCi : ℕ),
    ∀ (nextP : ℕ),
    ∀ (_hnci_gt : hci < (nextCi, nextP).1),
    let shR : List ℕ := appendFast (arcSliceFast C hci nextCi) (freshRangeRevAux (nextV + hp)
      nextP [])
    ∀ (_hv_shR : v ∈ shR),
    let holes2 : List (List ℕ) := if (nextP.beq 0 && nextCi.beq (hci + 1)) = true then holes1 else
      appendFast holes1 [shR]
    (List.filter (fun h ↦ decide (v ∈ h)) holes2).length =
      (if (!(hp.beq 0 && hci.beq (prevCi + 1))) = true then 1 else 0) +
        if (!(nextP.beq 0 && nextCi.beq (hci + 1))) = true then 1 else 0 := by
  intro v hvlt hv_get hv_not_acc hfilt_acc shL hv_shL holes1 hfilt_h1 nextCi nextP hnci_gt shR
    hv_shR holes2
  dsimp only [holes2]
  by_cases hrc : (Nat.beq nextP 0 && Nat.beq nextCi (hci + 1)) = true
  · simp [hrc, hfilt_h1]
  · have hrcf : (Nat.beq nextP 0 && Nat.beq nextCi (hci + 1)) = false :=
    Bool.eq_false_iff.mpr hrc
    simp only [hrcf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, appendFast_eq,
      List.filter_append, List.length_append, hfilt_h1]; simp [hv_shR]

/-- The last contact index after processing the remaining contacts is a valid index of `C`. -/
private theorem applyContactsFast_fst_lt (C : List ℕ) (nextV hp : ℕ)
    (rest2 : List (ℕ × ℕ)) (nextCi nextP : ℕ) (hnci_lt : (nextCi, nextP).1 < C.length)
    (hr2_cs : ∀ c ∈ rest2, nextCi < c.1 ∧ c.1 < C.length) (face2 : List ℕ)
    (holes2 : List (List ℕ))
    (hinv2 : have res := applyContactsFast C rest2 nextCi (nextV + hp + nextP) face2 holes2;
        res.1 = (specInfo rest2 nextCi 0).1 ∧
          res.2.2.1.length = face2.length + (specInfo rest2 nextCi 0).2 ∧
            (∀ x ∈ face2, x ∈ res.2.2.1) ∧ ∀ h ∈ holes2, h ∈ res.2.2.2) :
    (applyContactsFast C rest2 nextCi (nextV + hp + nextP) face2 holes2).1 < C.length := by
  rw [hinv2.1, specInfo_fst_eq]
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ), init < C.length → (∀ c ∈ l, c.1 < C.length)
    →
      l.foldl (fun _ x => x.1) init < C.length := by
    intro l; induction l with
    | nil => intro init hi _; exact hi
    | cons x xs ihx => intro init _ hl; exact ihx x.1 (hl x List.mem_cons_self) (fun c hc =>
      hl c (List.mem_cons_of_mem _ hc))
  exact hfold rest2 nextCi hnci_lt (fun c hc => (hr2_cs c hc).2)

/-- The hole accumulator of `applyContactsFast` is only appended to. -/
private theorem applyContactsFast_holes_append (C : List ℕ) :
    ∀ (cs' : List (ℕ × ℕ)) (lc nv : ℕ) (fa : List ℕ) (ha : List (List ℕ)),
      (applyContactsFast C cs' lc nv fa ha).2.2.2 =
          ha ++ (applyContactsFast C cs' lc nv fa []).2.2.2 ∧
        (applyContactsFast C cs' lc nv fa ha).1 = (applyContactsFast C cs' lc nv fa []).1 ∧
          (applyContactsFast C cs' lc nv fa ha).2.1 = (applyContactsFast C cs' lc nv fa []).2.1 :=
            by
  intro cs'; induction cs' with
  | nil => intro _ _ _ ha; simp [applyContactsFast]
  | cons c' r' ihr =>
    intro lc nv fa ha; rcases c' with ⟨c1', p1'⟩; simp only [applyContactsFast]
    by_cases hskip : (Nat.beq p1' 0 && Nat.beq c1' (lc + 1)) = true
    · simp only [hskip, ↓reduceIte]; exact ihr c1' (nv + p1') _ ha
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      set fa' := appendFast (appendFast fa (freshRangeFastAux nv p1')) [natGet C c1']
      have h1 := ihr c1' (nv + p1') fa' (appendFast ha [appendFast (arcSliceFast C lc c1')
        (freshRangeRevAux nv p1' [])])
      have h2 := ihr c1' (nv + p1') fa' (appendFast [] [appendFast (arcSliceFast C lc c1')
        (freshRangeRevAux nv p1' [])])
      rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2]; simp [appendFast_eq,
        List.append_assoc]

theorem applyContactsFast_subholes_exact_contact
    (C : List ℕ) (m nv0 : ℕ) (hm : m = C.length) (hnd : C.Nodup) (pClose : ℕ)
    (cs : List (ℕ × ℕ)) (lastCi nextV : ℕ) (faceAcc : List ℕ) (holesAcc : List (List ℕ))
    (hnv : nv0 ≤ nextV)
    (hcs : ∀ c ∈ cs, lastCi < c.1 ∧ c.1 < C.length)
    (hpw : cs.Pairwise (fun a b => a.1 < b.1))
    (hacc : ∀ sh ∈ holesAcc, ∀ v ∈ sh, (∃ (j : ℕ) (hj : j < C.length), j ≤ lastCi ∧ C[j]'hj = v) ∨
      nv0 ≤ v) :
    ∀ (ci p : ℕ) (prevCi : ℕ) (rest : List (ℕ × ℕ)),
      (∀ (pref : List (ℕ × ℕ)), cs = pref ++ (ci, p) :: rest →
        prevCi = (specInfo pref lastCi 0).1 →
        natGet C ci < nv0 → 1 < ci →
        let res := applyContactsFast C cs lastCi nextV faceAcc holesAcc
        let subHoles :=
          if (Nat.beq pClose 0 && Nat.beq m (res.1 + 1)) = true then res.2.2.2
          else appendFast res.2.2.2 [appendFast (arcSliceFast C res.1 m) (freshRangeRevAux res.2.1
            pClose [])]
        let leftOpen := !(Nat.beq p 0 && Nat.beq ci (prevCi + 1))
        let rightOpen :=
          match rest with
          | [] => !(Nat.beq pClose 0 && Nat.beq m (ci + 1))
          | (nextCi, nextP) :: _ => !(Nat.beq nextP 0 && Nat.beq nextCi (ci + 1))
        natGet C ci ∈ res.2.2.1 ∧
        (subHoles.filter (fun h => decide (natGet C ci ∈ h))).length =
          (if leftOpen then 1 else 0) + (if rightOpen then 1 else 0)) := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => intro ci p prevCi rest pref hEq; exact absurd hEq (by cases pref <;> simp)
  | cons hd tl ih =>
    rcases hd with ⟨hci, hp⟩
    have ⟨hhci_gt, hhci_lt⟩ := hcs (hci, hp) List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    have htl_cs : ∀ c ∈ tl, hci < c.1 ∧ c.1 < C.length := fun c hc => ⟨hpw.1 c hc, (hcs c
      (List.mem_cons_of_mem _ hc)).2⟩
    intro ci p prevCi rest pref hEq hprev hvlt hci1
    cases pref with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; subst h3
      simp only [specInfo] at hprev; subst hprev
      set v := natGet C hci
      have hv_get : v = C[hci]'hhci_lt := natGet_eq_getElem hhci_lt
      have hv_not_acc : ∀ sh ∈ holesAcc, v ∉ sh := by
        intro sh hsh hvin
        rcases hacc sh hsh v hvin with ⟨j, hj, hjle, hget⟩ | hge
        · rw [hv_get] at hget; have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
        · omega
      have hfilt_acc : (holesAcc.filter (fun h => decide (v ∈ h))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro sh hsh hm'; exact hv_not_acc sh
          hsh (of_decide_eq_true hm')
      set face1 := appendFast (appendFast faceAcc (freshRangeFastAux nextV hp)) [v]
      have hv_f1 : v ∈ face1 := by
        dsimp only [face1]
        rw [appendFast_eq]
        exact List.mem_append_right _ (List.mem_singleton_self v)
      set shL := appendFast (arcSliceFast C prevCi hci) (freshRangeRevAux nextV hp [])
      have hv_shL : v ∈ shL := by
        dsimp only [shL]
        rw [appendFast_eq]
        exact List.mem_append_left _ (mem_arcSliceFast_end (by omega) hhci_lt)
      set holes1 := if (Nat.beq hp 0 && Nat.beq hci (prevCi + 1)) = true then holesAcc else
        appendFast holesAcc [shL]
      have hfilt_h1 : (holes1.filter (fun h => decide (v ∈ h))).length =
          if (!(Nat.beq hp 0 && Nat.beq hci (prevCi + 1))) = true then 1 else 0 := by
        exact leftHole_filter_length C nv0 nextV holesAcc hci hp
          hhci_lt prevCi hvlt hv_get hv_not_acc hfilt_acc hv_shL
      cases tl with
      | nil =>
        simp only [applyContactsFast]; refine ⟨hv_f1, ?_⟩
        by_cases hrc : (Nat.beq pClose 0 && Nat.beq m (hci + 1)) = true
        · simp only [hrc, ↓reduceIte]; change (holes1.filter (fun h => decide (v ∈ h))).length = _;
          rw [hfilt_h1]; simp
        · have hrcf : (Nat.beq pClose 0 && Nat.beq m (hci + 1)) = false := Bool.eq_false_iff.mpr hrc
          simp only [hrcf, Bool.false_eq_true, ↓reduceIte]
          change (List.filter (fun h => decide (v ∈ h)) (appendFast holes1 [appendFast (arcSliceFast
            C hci m) (freshRangeRevAux (nextV + hp) pClose [])])).length = _
          rw [appendFast_eq, List.filter_append, List.length_append, hfilt_h1]
          have hv_shR : v ∈ appendFast (arcSliceFast C hci m) (freshRangeRevAux (nextV + hp) pClose
            []) := by
            rw [appendFast_eq]; exact List.mem_append_left _ (mem_arcSliceFast_start hhci_lt (by
              omega))
          simp [hv_shR]
      | cons nxt rest2 =>
        rcases nxt with ⟨nextCi, nextP⟩
        have ⟨hnci_gt, hnci_lt⟩ := htl_cs (nextCi, nextP) List.mem_cons_self
        rw [List.pairwise_cons] at hpw
        have hr2_cs : ∀ c ∈ rest2, nextCi < c.1 ∧ c.1 < C.length := fun c hc => ⟨hpw.2.1 c hc,
          (htl_cs c (List.mem_cons_of_mem _ hc)).2⟩
        simp only [applyContactsFast]
        set face2 := appendFast (appendFast face1 (freshRangeFastAux (nextV + hp) nextP)) [natGet C
          nextCi]
        set shR := appendFast (arcSliceFast C hci nextCi) (freshRangeRevAux (nextV + hp) nextP [])
        have hv_shR : v ∈ shR := by
          dsimp only [shR]
          rw [appendFast_eq]
          exact List.mem_append_left _ (mem_arcSliceFast_start hhci_lt (by omega))
        set holes2 := if (Nat.beq nextP 0 && Nat.beq nextCi (hci + 1)) = true then holes1 else
          appendFast holes1 [shR]
        have hfilt_h2 : (holes2.filter (fun h => decide (v ∈ h))).length =
            (if (!(Nat.beq hp 0 && Nat.beq hci (prevCi + 1))) = true then 1 else 0) +
            (if (!(Nat.beq nextP 0 && Nat.beq nextCi (hci + 1))) = true then 1 else 0) := by
          exact rightHole_filter_length C nv0 nextV holesAcc hci
            hp hhci_lt prevCi hvlt hv_get hv_not_acc hfilt_acc hv_shL hfilt_h1 nextCi
            nextP hnci_gt hv_shR
        have hinv2 := applyContactsFast_invariants C rest2 nextCi (nextV + hp + nextP) face2 holes2
        have hsub2 := applyContactsFast_subholes_mem C nv0 nextCi rest2 nextCi (nextV + hp + nextP)
          face2 []
          (le_refl nextCi) (by omega) hr2_cs hpw.2.2 (fun _ h => by cases h)
        have happ_holes : ∀ (cs' : List (ℕ × ℕ)) (lc nv : ℕ) (fa : List ℕ) (ha : List (List ℕ)),
            (applyContactsFast C cs' lc nv fa ha).2.2.2 = ha ++ (applyContactsFast C cs' lc nv fa
              []).2.2.2 ∧
            (applyContactsFast C cs' lc nv fa ha).1 = (applyContactsFast C cs' lc nv fa []).1 ∧
            (applyContactsFast C cs' lc nv fa ha).2.1 = (applyContactsFast C cs' lc nv fa []).2.1 :=
              by
          exact applyContactsFast_holes_append C
        have ha2 := happ_holes rest2 nextCi (nextV + hp + nextP) face2 holes2
        have hzero_tail : ((applyContactsFast C rest2 nextCi (nextV + hp + nextP) face2
          []).2.2.2.filter (fun h => decide (v ∈ h))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro sh hsh hmem
          rcases hsub2.2.2 sh hsh v (of_decide_eq_true hmem) with ⟨j, hj, hjge, hget⟩ | hge
          · rw [hv_get] at hget; have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
          · omega
        have hlc2_lt : (applyContactsFast C rest2 nextCi (nextV + hp + nextP) face2 holes2).1 <
          C.length := by
          exact applyContactsFast_fst_lt C nextV hp rest2 nextCi nextP
            hnci_lt hr2_cs face2 holes2 hinv2
        have hnot_close : v ∉ appendFast (arcSliceFast C (applyContactsFast C rest2 nextCi (nextV +
          hp + nextP) face2 holes2).1 m)
            (freshRangeRevAux (applyContactsFast C rest2 nextCi (nextV + hp + nextP) face2
              holes2).2.1 pClose []) := by
          rw [appendFast_eq]; intro hvin
          rcases List.mem_append.mp hvin with harc | hfr
          · rw [hm] at harc
            rcases mem_arcSliceFast_indices (by omega) (le_refl C.length) harc with ⟨j, hj, hjge, _,
              hget⟩ | ⟨_, h0, hget⟩
            · rw [hv_get] at hget
              have := (List.Nodup.getElem_inj_iff hnd).mp hget
              rw [ha2.2.1] at hjge
              have := hsub2.1
              omega
            · rw [hv_get] at hget; have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
          · rw [ha2.2.2] at hfr; have := freshRangeRevAux_ge hsub2.2.1 hfr (fun _ h => by cases h);
            omega
        have hv_face2 : v ∈ face2 := by
          dsimp only [face2]
          rw [appendFast_eq, appendFast_eq]
          exact List.mem_append_left _ (List.mem_append_left _ hv_f1)
        refine ⟨hinv2.2.2.1 v hv_face2, ?_⟩
        change (List.filter (fun h => decide (v ∈ h))
            (if (Nat.beq pClose 0 && Nat.beq m ((applyContactsFast C rest2 nextCi (nextV + hp +
              nextP) face2 holes2).1 + 1)) = true then
              (applyContactsFast C rest2 nextCi (nextV + hp + nextP) face2 holes2).2.2.2
            else appendFast (applyContactsFast C rest2 nextCi (nextV + hp + nextP) face2
              holes2).2.2.2
              [appendFast (arcSliceFast C (applyContactsFast C rest2 nextCi (nextV + hp + nextP)
                face2 holes2).1 m)
                (freshRangeRevAux (applyContactsFast C rest2 nextCi (nextV + hp + nextP) face2
                  holes2).2.1 pClose [])])).length = _
        by_cases hcl_end : (Nat.beq pClose 0 && Nat.beq m ((applyContactsFast C rest2 nextCi (nextV
          + hp + nextP) face2 holes2).1 + 1)) = true
        · rw [ite_eq_left hcl_end, ha2.1, List.filter_append, List.length_append, hfilt_h2,
          hzero_tail, Nat.add_zero]
        · rw [ite_eq_right hcl_end, appendFast_eq, ha2.1, List.filter_append, List.length_append,
          List.filter_append, List.length_append, hfilt_h2, hzero_tail, Nat.add_zero]
          simp [hnot_close]
    | cons p0 pref' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, htl_eq⟩; simp only [specInfo] at hprev
      have hprev' : prevCi = (specInfo pref' hci 0).1 := by rw [hprev, specInfo_fst_eq,
        specInfo_fst_eq]
      simp only [applyContactsFast]
      exact ih hci (nextV + hp) _ _ (by omega) htl_cs hpw.2 (by
        intro sh hsh x hx; split at hsh
        · rcases hacc sh hsh x hx with ⟨j, hj, hjle, hget⟩ | hge
          · exact Or.inl ⟨j, hj, by omega, hget⟩
          · exact Or.inr hge
        · rw [appendFast_eq] at hsh
          rcases List.mem_append.mp hsh with h1 | h2
          · rcases hacc sh h1 x hx with ⟨j, hj, hjle, hget⟩ | hge
            · exact Or.inl ⟨j, hj, by omega, hget⟩
            · exact Or.inr hge
          · rw [List.mem_singleton.mp h2, appendFast_eq] at hx
            rcases List.mem_append.mp hx with harc | hfr
            · rcases mem_arcSliceFast_indices (by omega) (by omega) harc with ⟨j, hj, _, hjle, rfl⟩
              | ⟨heq, _⟩
              · exact Or.inl ⟨j, hj, hjle, rfl⟩
              · dsimp only at hhci_lt; omega
            · exact Or.inr (freshRangeRevAux_ge hnv hfr (fun _ h => by cases h)))
        ci p prevCi rest pref' htl_eq hprev' hvlt hci1

/-- Pack an indexed sequence into a natural number with successive four-bit slots. -/
def pack4Val (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack4Val a n + a n * 16 ^ n

theorem pack4Val_lt {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i < n, a i < 16) :
    pack4Val a n < 16 ^ n := by
  induction n with
  | zero => simp [pack4Val]
  | succ k ih =>
    simp only [pack4Val, Nat.pow_succ]
    have hk := ih (fun i hi => ha i (by omega))
    have hak := ha k (by omega)
    nlinarith

theorem pack4Val_add_single {a : ℕ → ℕ} {n v d : ℕ} (hv : v < n) :
    pack4Val (fun i => if i = v then a i + d else a i) n = pack4Val a n + d * 16 ^ v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [pack4Val]
    by_cases hkv : k = v
    · subst hkv
      have hsame : pack4Val (fun i => if i = k then a i + d else a i) k = pack4Val a k := by
        clear ih
        have hcongr : ∀ m ≤ k, pack4Val (fun i => if i = k then a i + d else a i) m = pack4Val a m
          := by
          intro m hm; induction m with
          | zero => rfl
          | succ j ihj => simp [pack4Val, ihj (by omega), show j ≠ k by omega]
        exact hcongr k le_rfl
      rw [hsame]; simp; ring
    · rw [ih (by omega)]; simp [hkv]; ring

theorem pack4Val_div_mod {a : ℕ → ℕ} {n v : ℕ} (hv : v < n) (ha : ∀ i < n, a i < 16) :
    (pack4Val a n / 16 ^ v) % 16 = a v := by
  have hsplit : ∀ m, v < m → m ≤ n →
      ∃ hi, pack4Val a m = pack4Val a v + a v * 16 ^ v + hi * 16 ^ (v + 1) := by
    intro m hvm hmn
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hkv : k = v
      · subst hkv; exact ⟨0, by simp [pack4Val]⟩
      · obtain ⟨hi, hhi⟩ := ih (by omega) (by omega)
        have hpow : 16 ^ k = 16 ^ (k - (v + 1)) * 16 ^ (v + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        refine ⟨hi + a k * 16 ^ (k - (v + 1)), ?_⟩
        simp only [pack4Val, hhi, hpow]; ring
  obtain ⟨hi, hhi⟩ := hsplit n hv le_rfl
  have hlo : pack4Val a v < 16 ^ v := pack4Val_lt (fun i h => ha i (by omega))
  have hav : a v < 16 := ha v hv
  have hpos : 0 < 16 ^ v := Nat.pow_pos (by decide)
  rw [hhi, show pack4Val a v + a v * 16 ^ v + hi * 16 ^ (v + 1) =
      pack4Val a v + 16 ^ v * (a v + 16 * hi) by rw [Nat.pow_succ]; ring]
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hav]

end Kepler.Graphs.StaticCert
