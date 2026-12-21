/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-`Init` Soundness Equivalence for `CheckerS7AzimFast.pruneAzimTauS7AFast` (v3.1)
  (`Kepler.Graphs.StaticCert.SoundS7AzimFast`).

  Reuses shared `PackedRep` / `azRep64` / `pruneAzimTauS7AClosed_imp` from `SoundS7AzimClosed`,
  and factors the open-hole stream equivalence per `kind` group (zero monolithic `simp +decide`
  proof term, keeping replay time & RSS minimal).
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimClosed

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 `azFinishFast` Equivalence (Open Path) -/
private theorem azCloseOneFast_eq (lo hi : Nat) (hasHi : Bool) (dShift aP aN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    azCloseOneFast lo hi hasHi dShift aP aN gp gn cont =
    azCloseOne lo hi hasHi dShift aP aN gp gn cont := by
  unfold azCloseOneFast azCloseOne
  dsimp only
  cases h0 : (Nat.beq (Nat.land aP azMask64) 0 && Nat.beq (Nat.add (Nat.land aN azMask64) dShift) 0) with
  | false =>
    cases Nat.ble (Nat.land aP azMask64) (Nat.add (Nat.land aN azMask64) dShift) <;>
      cases hasHi <;> rfl
  | true =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h0
    simp only [h0.1, h0.2, show Nat.ble 0 0 = true from rfl, show Nat.sub 0 0 = 0 from rfl,
      show Nat.mul 0 lo = 0 from Nat.zero_mul lo, az_nadd_zero, ↓reduceIte]
private theorem azCloseConstFast_eq (n lo hi : Nat) (hasHi : Bool) (dShift aP aN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    azCloseConstFast n lo hi hasHi dShift aP aN gp gn cont =
    azCloseConst n lo hi hasHi dShift aP aN gp gn cont := by
  induction n generalizing aP aN gp gn with
  | zero => rfl
  | succ n ih =>
    unfold azCloseConstFast azCloseConst
    dsimp only
    cases hg : (Nat.beq dShift 0 && Nat.beq aP 0 && Nat.beq aN 0) with
    | false =>
      rw [azCloseOneFast_eq]
      dsimp only
      congr 1; funext aP' aN' gp' gn'; exact ih _ _ _ _
    | true =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hg
      obtain ⟨⟨hd, hp⟩, hn⟩ := hg
      subst hd; subst hp; subst hn
      simp only [azCloseOne, show Nat.land 0 azMask64 = 0 from rfl, show Nat.shiftRight 0 64 = 0 from rfl,
        az_nadd_zero, show Nat.ble 0 0 = true from rfl, show Nat.sub 0 0 = 0 from rfl,
        show Nat.mul 0 lo = 0 from Nat.zero_mul lo, ↓reduceIte]
      have hzero : ∀ (m gp' gn' : Nat), azCloseConst m lo hi hasHi 0 0 0 gp' gn' cont = cont 0 0 gp' gn' := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro gp' gn'
          simp only [azCloseConst, azCloseOne, show Nat.land 0 azMask64 = 0 from rfl,
            show Nat.shiftRight 0 64 = 0 from rfl, az_nadd_zero, show Nat.ble 0 0 = true from rfl,
            show Nat.sub 0 0 = 0 from rfl, show Nat.mul 0 lo = 0 from Nat.zero_mul lo, ↓reduceIte]
          exact ihm gp' gn'
      exact (hzero n gp gn).symm
private theorem azCloseTauFFast_eq (dShift : Nat) (fs : List (List Nat)) (aP aN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    azCloseTauFFast dShift fs aP aN gp gn cont =
    azCloseTauF dShift fs aP aN gp gn cont := by
  induction fs generalizing aP aN gp gn with
  | nil => rfl
  | cons f fs ih =>
    unfold azCloseTauFFast azCloseTauF
    rw [azCloseOneFast_eq]
    congr 1; funext aP' aN' gp' gn'; exact ih _ _ _ _
private theorem azCloseFaceDartsFast_eq (isR : Bool) (fs : List (List Nat)) (aP aN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    azCloseFaceDartsFast isR fs aP aN gp gn cont =
    azCloseFaceDarts isR fs aP aN gp gn cont := by
  induction fs generalizing aP aN gp gn with
  | nil => rfl
  | cons f fs ih =>
    unfold azCloseFaceDartsFast azCloseFaceDarts
    dsimp only
    have hlo : Bool.rec 1150000 852000 (Nat.beq (listLenAux f 0) 3) =
        if Nat.beq (listLenAux f 0) 3 = true then 852000 else 1150000 := by
      cases Nat.beq (listLenAux f 0) 3 <;> rfl
    have hhi : Bool.rec (Bool.rec 3141593 1893000 (Nat.beq (listLenAux f 0) 3))
        (Bool.rec 3693000 2226000 (Nat.beq (listLenAux f 0) 3)) isR =
        if isR = true then if Nat.beq (listLenAux f 0) 3 = true then 2226000 else 3693000
        else if Nat.beq (listLenAux f 0) 3 = true then 1893000 else 3141593 := by
      cases isR <;> cases Nat.beq (listLenAux f 0) 3 <;> rfl
    rw [hlo, hhi, azCloseConstFast_eq]
    congr 1; funext aP' aN' gp' gn'; exact ih _ _ _ _
private theorem azFinishFast_eq (P : PeelState) (m : AzMeta) (D aP aN tP tN gp gn : Nat) :
    azFinishFast P m D aP aN tP tN gp gn = azFinish P m D aP aN tP tN gp gn := by
  unfold azFinishFast azFinish
  cases (Nat.ble (Nat.succ tP) azLim64 && Nat.ble (Nat.succ tN) azLim64)
  · rfl
  · dsimp only
    rw [azCloseTauFFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseFaceDartsFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseFaceDartsFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]

/-! ## §2 Packing Specifications for Darts, Dedup Tau, Finals, and Holes (Open Path) -/
private theorem azPackDarts_spec (sM : Nat) (us : List Nat) (col : Nat)
    (hcol : (col + us.length) * 64 ≤ sM)
    (fD fC : Nat → Nat) (dM aC cBound : Nat)
    (hrepD : PackedRep sM fD dM) (hrepC : PackedRep 9 fC aC)
    (hDbd : ∀ v, fD v < 2 ^ (col * 64))
    (hCbd : ∀ v, fC v ≤ cBound) (hcCap : cBound + us.length ≤ 511)
    (cont : Nat → Nat → Bool) :
    ∃ (gD gC : Nat → Nat) (dM' aC' : Nat),
      azPackDarts col sM us dM aC cont = cont dM' aC' ∧
      PackedRep sM (fun v => fD v + gD v) dM' ∧
      PackedRep 9 (fun v => fC v + gC v) aC' ∧
      (∀ v, fD v + gD v < 2 ^ ((col + us.length) * 64)) ∧
      (∀ v, fC v + gC v ≤ cBound + us.length) ∧
      ∀ (v base mult a0 t0 : Nat) (hit : Bool) (k : Nat → Nat → Bool → Bool),
        let c := Nat.mul mult azSC
        azAddFaceVertSlot v (Nat.add base 0) col mult us a0 t0 hit k =
        k (Nat.add a0 (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft base 6)))
          (Nat.add t0 (Nat.mul c (gC v)))
          (hit || Nat.blt 0 (gC v)) := by
  induction us generalizing col fD fC dM aC cBound with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, dM, aC, rfl,
      packedRep_ext hrepD fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrepC fun _ => (Nat.add_zero _).symm,
      by simpa using hDbd, by simpa using hCbd, fun _ _ _ _ _ _ _ => ?_⟩
    dsimp only; rw [azAddFaceVertSlot, az_nmul_zero, az_shl_zero, az_nadd_zero, az_nadd_zero, az_blt_zero_zero, Bool.or_false]
  | cons u us ih =>
    have hbit_lt : fD u + Nat.shiftLeft 1 (Nat.shiftLeft col 6) < 2 ^ ((col + 1) * 64) := by
      have h1 : fD u + 2 ^ (col * 64) < 2 ^ (col * 64 + 1) := az_two_pow_add_lt (hDbd u)
      have h2 : 2 ^ (col * 64 + 1) ≤ 2 ^ ((col + 1) * 64) := az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega)
      rw [az_shl_1_64_eq]; omega
    have hltS : fD u + Nat.shiftLeft 1 (Nat.shiftLeft col 6) < 2 ^ sM :=
      Nat.lt_of_lt_of_le hbit_lt (az_pow_le_pow (by simp only [List.length_cons] at hcol; omega))
    have hltC : fC u + 1 < 2 ^ 9 := by
      have := hCbd u; simp only [List.length_cons] at hcCap; omega
    have hrepD1 := packedRep_add hrepD u (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) hltS
    have hrepC1 := packedRep_add hrepC u 1 hltC
    have hDbd1 : ∀ v, (if v = u then fD v + Nat.shiftLeft 1 (Nat.shiftLeft col 6) else fD v) < 2 ^ ((col + 1) * 64) := by
      intro v; by_cases hvu : v = u
      · subst hvu; simpa using hbit_lt
      · simp only [hvu, ↓reduceIte]
        exact Nat.lt_of_lt_of_le (hDbd v) (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
    have hCbd1 : ∀ v, (if v = u then fC v + 1 else fC v) ≤ cBound + 1 := by
      intro v; by_cases hvu : v = u
      · subst hvu; simp only [↓reduceIte]; have := hCbd v; omega
      · simp only [hvu, ↓reduceIte]; have := hCbd v; omega
    have hcol' : (Nat.add col 1 + us.length) * 64 ≤ sM := by
      simp only [List.length_cons] at hcol; change (col + 1 + us.length) * 64 ≤ sM; omega
    have hcCap' : cBound + 1 + us.length ≤ 511 := by
      simp only [List.length_cons] at hcCap; omega
    obtain ⟨gD, gC, dM', aC', hstep, hrD', hrC', hDb', hCb', hk⟩ :=
      ih (Nat.add col 1) hcol'
        (fun v => if v = u then fD v + Nat.shiftLeft 1 (Nat.shiftLeft col 6) else fD v)
        (fun v => if v = u then fC v + 1 else fC v)
        (Nat.add dM (Nat.shiftLeft (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) (Nat.mul u sM)))
        (Nat.add aC (Nat.shiftLeft 1 (Nat.mul u 9)))
        (cBound + 1) hrepD1 hrepC1 hDbd1 hCbd1 hcCap'
    refine ⟨fun v => (if v = u then Nat.shiftLeft 1 (Nat.shiftLeft col 6) else 0) + gD v,
            fun v => (if v = u then 1 else 0) + gC v,
            dM', aC', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [azPackDarts, ← az_shl_u_add_col]; exact hstep
    · exact packedRep_ext hrD' fun v => by by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc]
    · exact packedRep_ext hrC' fun v => by by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc]
    · intro v; have := hDb' v
      have he : Nat.add col 1 + us.length = col + (u :: us).length := by simp [List.length_cons]; omega
      rw [he] at this; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega
    · intro v; have := hCb' v
      simp only [List.length_cons] at this ⊢; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega
    · intro v base mult a0 t0 hit k
      dsimp only
      have huv_eq : (Nat.beq u v = true) ↔ (v = u) := by rw [Nat.beq_eq]; exact eq_comm
      simp only [azAddFaceVertSlot]
      by_cases hvu : v = u
      · subst hvu
        have hbt : Nat.beq v v = true := Nat.beq_refl v
        simp only [hbt, ↓reduceIte, azAddSlot]
        rw [hk v base mult _ _ true k]
        congr 1
        · change a0 + (mult * azSC) <<< ((base + 0 + col) <<< 6) +
            (mult * azSC * gD v) <<< (base <<< 6) =
            a0 + (mult * azSC * (1 <<< (col <<< 6) + gD v)) <<< (base <<< 6)
          have h1 : (mult * azSC) <<< ((base + 0 + col) <<< 6) =
              (mult * azSC * (1 <<< (col <<< 6))) <<< (base <<< 6) := by
            simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_zero, Nat.add_mul, Nat.pow_add,
              Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, show (2 : Nat) ^ 6 = 64 from rfl]
          rw [h1]
          simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.add_assoc]
        · change t0 + mult * azSC + mult * azSC * gC v = t0 + mult * azSC * (1 + gC v)
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        · rw [show Nat.blt 0 (1 + gC v) = true from Nat.blt_eq.mpr (by omega), Bool.or_true, Bool.true_or]
      · have hbf : Nat.beq u v = false := by
          cases hh : Nat.beq u v
          · rfl
          · exact absurd (huv_eq.mp hh) hvu
        simp only [hbf, hvu, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact hk v base mult a0 t0 hit k
private theorem azAddFaceVertSlot_base (v base off col mult : Nat) (us : List Nat) (a0 t0 : Nat) (hit : Bool)
    (k : Nat → Nat → Bool → Bool) :
    azAddFaceVertSlot v (Nat.add base off) col mult us a0 t0 hit k =
    azAddFaceVertSlot v (Nat.add base 0) (Nat.add off col) mult us a0 t0 hit k := by
  induction us generalizing col a0 t0 hit with
  | nil => rfl
  | cons u us ih =>
    simp only [azAddFaceVertSlot, show Nat.add (Nat.add base off) col = Nat.add (Nat.add base 0) (Nat.add off col) by
      change base + off + col = base + 0 + (off + col); omega]
    have hstep : ∀ a' t' h',
        azAddFaceVertSlot v (Nat.add base off) (Nat.add col 1) mult us a' t' h' k =
        azAddFaceVertSlot v (Nat.add base 0) (Nat.add (Nat.add off col) 1) mult us a' t' h' k := by
      intro a' t' h'
      rw [ih (Nat.add col 1) a' t' h',
        show Nat.add off (Nat.add col 1) = Nat.add (Nat.add off col) 1 by change off + (col + 1) = off + col + 1; omega]
    cases Nat.beq u v <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact hstep _ _ _
private theorem azPackTauDedup_spec (col sT sTF : Nat) (isTri isTQ : Bool)
    (hcolT : (col + 1) * 64 ≤ sT) (hcolTF : (col + 1) * 64 ≤ sTF)
    (f : List Nat) (fT fTC fR fRC fQ fQC : Nat → Nat)
    (tM tC triM triC tqM tqC cBound : Nat)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hrR : PackedRep sTF fR triM) (hrRC : PackedRep 9 fRC triC)
    (hrQ : PackedRep sTF fQ tqM) (hrQC : PackedRep 9 fQC tqC)
    (hbT : ∀ v, fT v < 2 ^ (col * 64)) (hbR : ∀ v, fR v < 2 ^ (col * 64)) (hbQ : ∀ v, fQ v < 2 ^ (col * 64))
    (hcT : ∀ v, fTC v ≤ cBound) (hcR : ∀ v, fRC v ≤ cBound) (hcQ : ∀ v, fQC v ≤ cBound)
    (hcCap : cBound + 1 ≤ 511)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
    ∃ tM' tC' triM' triC' tqM' tqC',
      azPackTauDedup col sT sTF isTri isTQ f [] tM tC triM triC tqM tqC cont =
        cont tM' tC' triM' triC' tqM' tqC' ∧
      PackedRep sT (fun v => fT v + if natContains v f then bit else 0) tM' ∧
      PackedRep 9 (fun v => fTC v + if natContains v f then 1 else 0) tC' ∧
      PackedRep sTF (fun v => fR v + if isTri && natContains v f then bit else 0) triM' ∧
      PackedRep 9 (fun v => fRC v + if isTri && natContains v f then 1 else 0) triC' ∧
      PackedRep sTF (fun v => fQ v + if isTQ && natContains v f then bit else 0) tqM' ∧
      PackedRep 9 (fun v => fQC v + if isTQ && natContains v f then 1 else 0) tqC' ∧
      (∀ v, (fT v + if natContains v f then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
      (∀ v, (fR v + if isTri && natContains v f then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
      (∀ v, (fQ v + if isTQ && natContains v f then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
      (∀ v, (fTC v + if natContains v f then 1 else 0) ≤ cBound + 1) ∧
      (∀ v, (fRC v + if isTri && natContains v f then 1 else 0) ≤ cBound + 1) ∧
      (∀ v, (fQC v + if isTQ && natContains v f then 1 else 0) ≤ cBound + 1) := by
  dsimp only
  let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
  have hgen : ∀ (us seen : List Nat) (fT fTC fR fRC fQ fQC : Nat → Nat)
      (tM tC triM triC tqM tqC : Nat),
      PackedRep sT fT tM → PackedRep 9 fTC tC →
      PackedRep sTF fR triM → PackedRep 9 fRC triC →
      PackedRep sTF fQ tqM → PackedRep 9 fQC tqC →
      (∀ v, if natContains v seen then fT v < 2 ^ ((col + 1) * 64) else fT v < 2 ^ (col * 64)) →
      (∀ v, if natContains v seen then fR v < 2 ^ ((col + 1) * 64) else fR v < 2 ^ (col * 64)) →
      (∀ v, if natContains v seen then fQ v < 2 ^ ((col + 1) * 64) else fQ v < 2 ^ (col * 64)) →
      (∀ v, if natContains v seen then fTC v ≤ cBound + 1 else fTC v ≤ cBound) →
      (∀ v, if natContains v seen then fRC v ≤ cBound + 1 else fRC v ≤ cBound) →
      (∀ v, if natContains v seen then fQC v ≤ cBound + 1 else fQC v ≤ cBound) →
      ∃ tM' tC' triM' triC' tqM' tqC',
        azPackTauDedup col sT sTF isTri isTQ us seen tM tC triM triC tqM tqC cont =
          cont tM' tC' triM' triC' tqM' tqC' ∧
        PackedRep sT (fun v => fT v + if natContains v us && !natContains v seen then bit else 0) tM' ∧
        PackedRep 9 (fun v => fTC v + if natContains v us && !natContains v seen then 1 else 0) tC' ∧
        PackedRep sTF (fun v => fR v + if isTri && (natContains v us && !natContains v seen) then bit else 0) triM' ∧
        PackedRep 9 (fun v => fRC v + if isTri && (natContains v us && !natContains v seen) then 1 else 0) triC' ∧
        PackedRep sTF (fun v => fQ v + if isTQ && (natContains v us && !natContains v seen) then bit else 0) tqM' ∧
        PackedRep 9 (fun v => fQC v + if isTQ && (natContains v us && !natContains v seen) then 1 else 0) tqC' ∧
        (∀ v, (fT v + if natContains v us && !natContains v seen then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
        (∀ v, (fR v + if isTri && (natContains v us && !natContains v seen) then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
        (∀ v, (fQ v + if isTQ && (natContains v us && !natContains v seen) then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
        (∀ v, (fTC v + if natContains v us && !natContains v seen then 1 else 0) ≤ cBound + 1) ∧
        (∀ v, (fRC v + if isTri && (natContains v us && !natContains v seen) then 1 else 0) ≤ cBound + 1) ∧
        (∀ v, (fQC v + if isTQ && (natContains v us && !natContains v seen) then 1 else 0) ≤ cBound + 1) := by
    intro us; induction us with
    | nil =>
      intro seen fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC
        p1 p2 p3 p4 p5 p6 b1 b2 b3 c1 c2 c3
      refine ⟨tM, tC, triM, triC, tqM, tqC, rfl,
        packedRep_ext p1 fun _ => by simp [natContains],
        packedRep_ext p2 fun _ => by simp [natContains],
        packedRep_ext p3 fun _ => by simp [natContains],
        packedRep_ext p4 fun _ => by simp [natContains],
        packedRep_ext p5 fun _ => by simp [natContains],
        packedRep_ext p6 fun _ => by simp [natContains],
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro v
      · have h := b1 v; simp only [natContains, Bool.false_and, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
        · exact Nat.lt_of_lt_of_le h (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact h
      · have h := b2 v; simp only [natContains, Bool.false_and, Bool.and_false, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
        · exact Nat.lt_of_lt_of_le h (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact h
      · have h := b3 v; simp only [natContains, Bool.false_and, Bool.and_false, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
        · exact Nat.lt_of_lt_of_le h (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact h
      · have h := c1 v; simp only [natContains, Bool.false_and, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega
      · have h := c2 v; simp only [natContains, Bool.false_and, Bool.and_false, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega
      · have h := c3 v; simp only [natContains, Bool.false_and, Bool.and_false, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega
    | cons u us ih =>
      intro seen fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC
        p1 p2 p3 p4 p5 p6 b1 b2 b3 c1 c2 c3
      cases hs : natContains u seen with
      | true =>
        obtain ⟨tM', tC', triM', triC', tqM', tqC', hstep, r1, r2, r3, r4, r5, r6,
          q1, q2, q3, q4, q5, q6⟩ := ih seen fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC
            p1 p2 p3 p4 p5 p6 b1 b2 b3 c1 c2 c3
        have hinc : ∀ v, (natContains v (u :: us) && !natContains v seen) =
            (natContains v us && !natContains v seen) := by
          intro v; simp only [natContains]
          by_cases hvu : Nat.beq v u = true
          · have heq : v = u := Nat.beq_eq.mp hvu; subst heq; simp [hs]
          · simp [Bool.eq_false_iff.mpr hvu]
        refine ⟨tM', tC', triM', triC', tqM', tqC',
          by unfold azPackTauDedup; rw [hs]; exact hstep,
          packedRep_ext r1 fun v => by simp [hinc v],
          packedRep_ext r2 fun v => by simp [hinc v],
          packedRep_ext r3 fun v => by simp [hinc v],
          packedRep_ext r4 fun v => by simp [hinc v],
          packedRep_ext r5 fun v => by simp [hinc v],
          packedRep_ext r6 fun v => by simp [hinc v],
          fun v => by simpa [hinc v] using q1 v,
          fun v => by simpa [hinc v] using q2 v,
          fun v => by simpa [hinc v] using q3 v,
          fun v => by simpa [hinc v] using q4 v,
          fun v => by simpa [hinc v] using q5 v,
          fun v => by simpa [hinc v] using q6 v⟩
      | false =>
        have hbTu : fT u < 2 ^ (col * 64) := by have := b1 u; simp [hs] at this; exact this
        have hbRu : fR u < 2 ^ (col * 64) := by have := b2 u; simp [hs] at this; exact this
        have hbQu : fQ u < 2 ^ (col * 64) := by have := b3 u; simp [hs] at this; exact this
        have hcTu : fTC u ≤ cBound := by have := c1 u; simp [hs] at this; exact this
        have hcRu : fRC u ≤ cBound := by have := c2 u; simp [hs] at this; exact this
        have hcQu : fQC u ≤ cBound := by have := c3 u; simp [hs] at this; exact this
        have hstep_lt : ∀ x, x < 2 ^ (col * 64) → x + bit < 2 ^ ((col + 1) * 64) := fun x hx => by
          have h1 := az_two_pow_add_lt hx
          have h2 := az_pow_le_pow (show col * 64 + 1 ≤ (col + 1) * 64 by rw [Nat.add_mul, Nat.one_mul]; omega)
          dsimp only [bit]; rw [az_shl_1_64_eq]; omega
        have p1' := packedRep_add p1 u bit (Nat.lt_of_lt_of_le (hstep_lt _ hbTu) (az_pow_le_pow hcolT))
        have p2' := packedRep_add p2 u 1 (by omega : fTC u + 1 < 2 ^ 9)
        let fR1 := fun v => if isTri && decide (v = u) then fR v + bit else fR v
        let fRC1 := fun v => if isTri && decide (v = u) then fRC v + 1 else fRC v
        let fQ1 := fun v => if isTQ && decide (v = u) then fQ v + bit else fQ v
        let fQC1 := fun v => if isTQ && decide (v = u) then fQC v + 1 else fQC v
        let triM1 : Nat := Bool.rec triM (Nat.add triM (Nat.shiftLeft bit (Nat.mul u sTF))) isTri
        let triC1 : Nat := Bool.rec triC (Nat.add triC (Nat.shiftLeft 1 (Nat.mul u 9))) isTri
        let tqM1 : Nat := Bool.rec tqM (Nat.add tqM (Nat.shiftLeft bit (Nat.mul u sTF))) isTQ
        let tqC1 : Nat := Bool.rec tqC (Nat.add tqC (Nat.shiftLeft 1 (Nat.mul u 9))) isTQ
        have p3' : PackedRep sTF fR1 triM1 := by
          cases ht : isTri
          · simp only [triM1, ht]
            exact packedRep_ext p3 fun v => by simp [fR1, ht]
          · simp only [triM1, ht]
            exact packedRep_ext (packedRep_add p3 u bit (Nat.lt_of_lt_of_le (hstep_lt _ hbRu) (az_pow_le_pow hcolTF)))
              fun v => by by_cases hvu : v = u <;> simp [fR1, ht, hvu]
        have p4' : PackedRep 9 fRC1 triC1 := by
          cases ht : isTri
          · simp only [triC1, ht]
            exact packedRep_ext p4 fun v => by simp [fRC1, ht]
          · simp only [triC1, ht]
            exact packedRep_ext (packedRep_add p4 u 1 (by omega : fRC u + 1 < 2 ^ 9))
              fun v => by by_cases hvu : v = u <;> simp [fRC1, ht, hvu]
        have p5' : PackedRep sTF fQ1 tqM1 := by
          cases ht : isTQ
          · simp only [tqM1, ht]
            exact packedRep_ext p5 fun v => by simp [fQ1, ht]
          · simp only [tqM1, ht]
            exact packedRep_ext (packedRep_add p5 u bit (Nat.lt_of_lt_of_le (hstep_lt _ hbQu) (az_pow_le_pow hcolTF)))
              fun v => by by_cases hvu : v = u <;> simp [fQ1, ht, hvu]
        have p6' : PackedRep 9 fQC1 tqC1 := by
          cases ht : isTQ
          · simp only [tqC1, ht]
            exact packedRep_ext p6 fun v => by simp [fQC1, ht]
          · simp only [tqC1, ht]
            exact packedRep_ext (packedRep_add p6 u 1 (by omega : fQC u + 1 < 2 ^ 9))
              fun v => by by_cases hvu : v = u <;> simp [fQC1, ht, hvu]
        have hseen_step : ∀ v, natContains v (u :: seen) = (decide (v = u) || natContains v seen) := by
          intro v; simp only [natContains, az_beq_decide]
          by_cases h : v = u <;> simp [h, eq_comm]
        have b1' : ∀ v, if natContains v (u :: seen) then (if v = u then fT v + bit else fT v) < 2 ^ ((col + 1) * 64)
            else (if v = u then fT v + bit else fT v) < 2 ^ (col * 64) := by
          intro v; rw [hseen_step]; have := b1 v
          by_cases hvu : v = u
          · subst hvu; simp [hstep_lt _ hbTu]
          · simpa [hvu] using this
        have b2' : ∀ v, if natContains v (u :: seen) then fR1 v < 2 ^ ((col + 1) * 64) else fR1 v < 2 ^ (col * 64) := by
          intro v; rw [hseen_step]; have := b2 v
          by_cases hvu : v = u
          · subst hvu; cases isTri <;> simp [fR1]
            · exact Nat.lt_of_lt_of_le hbRu (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
            · exact hstep_lt _ hbRu
          · simpa [fR1, hvu] using this
        have b3' : ∀ v, if natContains v (u :: seen) then fQ1 v < 2 ^ ((col + 1) * 64) else fQ1 v < 2 ^ (col * 64) := by
          intro v; rw [hseen_step]; have := b3 v
          by_cases hvu : v = u
          · subst hvu; cases isTQ <;> simp [fQ1]
            · exact Nat.lt_of_lt_of_le hbQu (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
            · exact hstep_lt _ hbQu
          · simpa [fQ1, hvu] using this
        have c1' : ∀ v, if natContains v (u :: seen) then (if v = u then fTC v + 1 else fTC v) ≤ cBound + 1
            else (if v = u then fTC v + 1 else fTC v) ≤ cBound := by
          intro v; rw [hseen_step]; have := c1 v
          by_cases hvu : v = u; subst hvu; simp; omega; simpa [hvu] using this
        have c2' : ∀ v, if natContains v (u :: seen) then fRC1 v ≤ cBound + 1 else fRC1 v ≤ cBound := by
          intro v; rw [hseen_step]; have := c2 v
          by_cases hvu : v = u; subst hvu; cases isTri <;> simp [fRC1] <;> omega; simpa [fRC1, hvu] using this
        have c3' : ∀ v, if natContains v (u :: seen) then fQC1 v ≤ cBound + 1 else fQC1 v ≤ cBound := by
          intro v; rw [hseen_step]; have := c3 v
          by_cases hvu : v = u; subst hvu; cases isTQ <;> simp [fQC1] <;> omega; simpa [fQC1, hvu] using this
        obtain ⟨tM', tC', triM', triC', tqM', tqC', hstep, r1, r2, r3, r4, r5, r6,
          q1, q2, q3, q4, q5, q6⟩ := ih (u :: seen) _ _ fR1 fRC1 fQ1 fQC1
            (Nat.add tM (Nat.shiftLeft bit (Nat.mul u sT)))
            (Nat.add tC (Nat.shiftLeft 1 (Nat.mul u 9)))
            triM1 triC1 tqM1 tqC1 p1' p2' p3' p4' p5' p6' b1' b2' b3' c1' c2' c3'
        have hstep_eq : azPackTauDedup col sT sTF isTri isTQ (u :: us) seen tM tC triM triC tqM tqC cont =
            cont tM' tC' triM' triC' tqM' tqC' := by
          unfold azPackTauDedup; rw [hs]
          have h1 : Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) (Nat.shiftLeft col 6)) =
              Nat.shiftLeft bit (Nat.mul u sT) := (az_shl_u_add_col u sT col).symm
          have h2 : Nat.shiftLeft 1 (Nat.add (Nat.mul u sTF) (Nat.shiftLeft col 6)) =
              Nat.shiftLeft bit (Nat.mul u sTF) := (az_shl_u_add_col u sTF col).symm
          dsimp only [triM1, triC1, tqM1, tqC1] at hstep
          rw [h1, h2]; exact hstep
        have heq_inc : ∀ v, (if v = u then (1 : Nat) else 0) + (if natContains v us && !natContains v (u :: seen) then 1 else 0) =
            (if natContains v (u :: us) && !natContains v seen then 1 else 0) := by
          intro v; by_cases hvu : v = u
          · subst hvu; simp [natContains, Nat.beq_refl, hs]
          · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
            simp [hvu, natContains, hvf]
        have heq_incb : ∀ v, (if v = u then bit else 0) + (if natContains v us && !natContains v (u :: seen) then bit else 0) =
            (if natContains v (u :: us) && !natContains v seen then bit else 0) := by
          intro v; by_cases hvu : v = u
          · subst hvu; simp [natContains, Nat.beq_refl, hs]
          · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
            simp [hvu, natContains, hvf]
        have heq_f : ∀ (fl : Bool) (x : Nat) (v : Nat),
            ((if fl && decide (v = u) then x else 0) + (if fl && (natContains v us && !natContains v (u :: seen)) then x else 0)) =
            (if fl && (natContains v (u :: us) && !natContains v seen) then x else 0) := by
          intro fl x v; cases fl
          · simp
          · by_cases hvu : v = u
            · subst hvu; simp [natContains, Nat.beq_refl, hs]
            · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
              simp [hvu, natContains, hvf]
        refine ⟨tM', tC', triM', triC', tqM', tqC', hstep_eq,
          packedRep_ext r1 fun v => by rw [← heq_incb v]; by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r2 fun v => by rw [← heq_inc v]; by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r3 fun v => by rw [← heq_f isTri bit v]; simp only [fR1]; by_cases hvu : v = u <;> cases isTri <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r4 fun v => by rw [← heq_f isTri 1 v]; simp only [fRC1]; by_cases hvu : v = u <;> cases isTri <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r5 fun v => by rw [← heq_f isTQ bit v]; simp only [fQ1]; by_cases hvu : v = u <;> cases isTQ <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r6 fun v => by rw [← heq_f isTQ 1 v]; simp only [fQC1]; by_cases hvu : v = u <;> cases isTQ <;> simp [hvu, Nat.add_assoc],
          fun v => by have := q1 v; rw [← heq_incb v]; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q2 v; rw [← heq_f isTri bit v]; simp only [fR1] at this; by_cases hvu : v = u <;> cases isTri <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q3 v; rw [← heq_f isTQ bit v]; simp only [fQ1] at this; by_cases hvu : v = u <;> cases isTQ <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q4 v; rw [← heq_inc v]; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q5 v; rw [← heq_f isTri 1 v]; simp only [fRC1] at this; by_cases hvu : v = u <;> cases isTri <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q6 v; rw [← heq_f isTQ 1 v]; simp only [fQC1] at this; by_cases hvu : v = u <;> cases isTQ <;> simp [hvu] at this ⊢ <;> omega⟩
  obtain ⟨tM', tC', triM', triC', tqM', tqC', hstep, r1, r2, r3, r4, r5, r6, q1, q2, q3, q4, q5, q6⟩ :=
    hgen f [] fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC hrT hrTC hrR hrRC hrQ hrQC
      (by simpa [natContains] using hbT) (by simpa [natContains] using hbR) (by simpa [natContains] using hbQ)
      (by simpa [natContains] using hcT) (by simpa [natContains] using hcR) (by simpa [natContains] using hcQ)
  exact ⟨tM', tC', triM', triC', tqM', tqC', hstep,
    packedRep_ext r1 fun v => by simp [natContains, bit],
    packedRep_ext r2 fun v => by simp [natContains],
    packedRep_ext r3 fun v => by simp [natContains, bit],
    packedRep_ext r4 fun v => by simp [natContains],
    packedRep_ext r5 fun v => by simp [natContains, bit],
    packedRep_ext r6 fun v => by simp [natContains],
    fun v => by simpa [natContains, bit] using q1 v,
    fun v => by simpa [natContains, bit] using q2 v,
    fun v => by simpa [natContains, bit] using q3 v,
    fun v => by simpa [natContains] using q4 v,
    fun v => by simpa [natContains] using q5 v,
    fun v => by simpa [natContains] using q6 v⟩
private theorem azPackHoleTauDedup_spec (col sT : Nat) (hcolT : (col + 1) * 64 ≤ sT)
    (h : List Nat) (fT fTC : Nat → Nat) (tM tC cBound : Nat)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hbT : ∀ v, fT v < 2 ^ (col * 64)) (hcT : ∀ v, fTC v ≤ cBound) (hcCap : cBound + 1 ≤ 511)
    (cont : Nat → Nat → Bool) :
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
    ∃ tM' tC',
      azPackHoleTauDedup col sT h [] tM tC cont = cont tM' tC' ∧
      PackedRep sT (fun v => fT v + if natContains v h then bit else 0) tM' ∧
      PackedRep 9 (fun v => fTC v + if natContains v h then 1 else 0) tC' ∧
      (∀ v, (fT v + if natContains v h then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
      (∀ v, (fTC v + if natContains v h then 1 else 0) ≤ cBound + 1) := by
  dsimp only
  let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
  have hgen : ∀ (us seen : List Nat) (fT fTC : Nat → Nat) (tM tC : Nat),
      PackedRep sT fT tM → PackedRep 9 fTC tC →
      (∀ v, if natContains v seen then fT v < 2 ^ ((col + 1) * 64) else fT v < 2 ^ (col * 64)) →
      (∀ v, if natContains v seen then fTC v ≤ cBound + 1 else fTC v ≤ cBound) →
      ∃ tM' tC',
        azPackHoleTauDedup col sT us seen tM tC cont = cont tM' tC' ∧
        PackedRep sT (fun v => fT v + if natContains v us && !natContains v seen then bit else 0) tM' ∧
        PackedRep 9 (fun v => fTC v + if natContains v us && !natContains v seen then 1 else 0) tC' ∧
        (∀ v, (fT v + if natContains v us && !natContains v seen then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
        (∀ v, (fTC v + if natContains v us && !natContains v seen then 1 else 0) ≤ cBound + 1) := by
    intro us; induction us with
    | nil =>
      intro seen fT fTC tM tC p1 p2 b1 c1
      refine ⟨tM, tC, rfl,
        packedRep_ext p1 fun _ => by simp [natContains],
        packedRep_ext p2 fun _ => by simp [natContains], ?_, ?_⟩
      · intro v; have := b1 v; simp only [natContains, Bool.false_and, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at this
        · exact Nat.lt_of_lt_of_le this (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact this
      · intro v; have := c1 v; simp only [natContains, Bool.false_and, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at this ⊢ <;> omega
    | cons u us ih =>
      intro seen fT fTC tM tC p1 p2 b1 c1
      cases hs : natContains u seen with
      | true =>
        obtain ⟨tM', tC', hstep, r1, r2, q1, q2⟩ := ih seen fT fTC tM tC p1 p2 b1 c1
        have hinc : ∀ v, (natContains v (u :: us) && !natContains v seen) =
            (natContains v us && !natContains v seen) := by
          intro v; simp only [natContains]
          by_cases hvu : Nat.beq v u = true
          · have heq : v = u := Nat.beq_eq.mp hvu; subst heq; simp [hs]
          · simp [Bool.eq_false_iff.mpr hvu]
        exact ⟨tM', tC', by unfold azPackHoleTauDedup; rw [hs]; exact hstep,
          packedRep_ext r1 fun v => by simp [hinc v],
          packedRep_ext r2 fun v => by simp [hinc v],
          fun v => by simpa [hinc v] using q1 v,
          fun v => by simpa [hinc v] using q2 v⟩
      | false =>
        have hbTu : fT u < 2 ^ (col * 64) := by have := b1 u; simp [hs] at this; exact this
        have hcTu : fTC u ≤ cBound := by have := c1 u; simp [hs] at this; exact this
        have hstep_lt : fT u + bit < 2 ^ ((col + 1) * 64) := by
          have h1 := az_two_pow_add_lt hbTu
          have h2 := az_pow_le_pow (show col * 64 + 1 ≤ (col + 1) * 64 by rw [Nat.add_mul, Nat.one_mul]; omega)
          dsimp only [bit]; rw [az_shl_1_64_eq]; omega
        have p1' := packedRep_add p1 u bit (Nat.lt_of_lt_of_le hstep_lt (az_pow_le_pow hcolT))
        have p2' := packedRep_add p2 u 1 (by omega : fTC u + 1 < 2 ^ 9)
        have hseen_step : ∀ v, natContains v (u :: seen) = (decide (v = u) || natContains v seen) := by
          intro v; simp only [natContains, az_beq_decide]
          by_cases h : v = u <;> simp [h, eq_comm]
        have b1' : ∀ v, if natContains v (u :: seen) then (if v = u then fT v + bit else fT v) < 2 ^ ((col + 1) * 64)
            else (if v = u then fT v + bit else fT v) < 2 ^ (col * 64) := by
          intro v; rw [hseen_step]; have := b1 v
          by_cases hvu : v = u; subst hvu; simp [hstep_lt]; simpa [hvu] using this
        have c1' : ∀ v, if natContains v (u :: seen) then (if v = u then fTC v + 1 else fTC v) ≤ cBound + 1
            else (if v = u then fTC v + 1 else fTC v) ≤ cBound := by
          intro v; rw [hseen_step]; have := c1 v
          by_cases hvu : v = u; subst hvu; simp; omega; simpa [hvu] using this
        obtain ⟨tM', tC', hstep, r1, r2, q1, q2⟩ := ih (u :: seen) _ _
          (Nat.add tM (Nat.shiftLeft bit (Nat.mul u sT)))
          (Nat.add tC (Nat.shiftLeft 1 (Nat.mul u 9))) p1' p2' b1' c1'
        have hstep_eq : azPackHoleTauDedup col sT (u :: us) seen tM tC cont = cont tM' tC' := by
          unfold azPackHoleTauDedup; rw [hs]
          rw [show Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) (Nat.shiftLeft col 6)) =
            Nat.shiftLeft bit (Nat.mul u sT) from (az_shl_u_add_col u sT col).symm]
          exact hstep
        have heq_inc : ∀ v, (if v = u then (1 : Nat) else 0) + (if natContains v us && !natContains v (u :: seen) then 1 else 0) =
            (if natContains v (u :: us) && !natContains v seen then 1 else 0) := by
          intro v; by_cases hvu : v = u
          · subst hvu; simp [natContains, Nat.beq_refl, hs]
          · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
            simp [hvu, natContains, hvf]
        have heq_incb : ∀ v, (if v = u then bit else 0) + (if natContains v us && !natContains v (u :: seen) then bit else 0) =
            (if natContains v (u :: us) && !natContains v seen then bit else 0) := by
          intro v; by_cases hvu : v = u
          · subst hvu; simp [natContains, Nat.beq_refl, hs]
          · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
            simp [hvu, natContains, hvf]
        exact ⟨tM', tC', hstep_eq,
          packedRep_ext r1 fun v => by rw [← heq_incb v]; by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r2 fun v => by rw [← heq_inc v]; by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc],
          fun v => by have := q1 v; rw [← heq_incb v]; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q2 v; rw [← heq_inc v]; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega⟩
  obtain ⟨tM', tC', hstep, r1, r2, q1, q2⟩ := hgen h [] fT fTC tM tC hrT hrTC
    (by simpa [natContains] using hbT) (by simpa [natContains] using hcT)
  exact ⟨tM', tC', hstep,
    packedRep_ext r1 fun v => by simp [natContains, bit],
    packedRep_ext r2 fun v => by simp [natContains],
    fun v => by simpa [natContains, bit] using q1 v,
    fun v => by simpa [natContains] using q2 v⟩
private theorem tau_step_eq (flag : Bool) (col mult a0 t0 : Nat) (h0 : Bool)
    (dM dC : Nat) (k : Nat → Nat → Bool → Bool) :
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
    let c := Nat.mul mult azSC
    (if flag then
       let (a1, t1) := azAddSlot a0 t0 col c
       k (Nat.add a1 (Nat.mul c dM)) (Nat.add t1 (Nat.mul c dC)) (true || Nat.blt 0 dC)
     else
       k (Nat.add a0 (Nat.mul c dM)) (Nat.add t0 (Nat.mul c dC)) (h0 || Nat.blt 0 dC)) =
    k (Nat.add a0 (Nat.mul c (Nat.add (if flag then bit else 0) dM)))
      (Nat.add t0 (Nat.mul c (Nat.add (if flag then 1 else 0) dC)))
      (h0 || Nat.blt 0 (Nat.add (if flag then 1 else 0) dC)) := by
  dsimp only
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte, az_nzero_add]
  · simp only [↓reduceIte, azAddSlot, Bool.true_or]
    have h1 : Nat.add (Nat.add a0 (Nat.shiftLeft (Nat.mul mult azSC) (Nat.shiftLeft col 6))) (Nat.mul (Nat.mul mult azSC) dM) =
        Nat.add a0 (Nat.mul (Nat.mul mult azSC) (Nat.add (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) dM)) := by
      rw [← az_nat_mul_shiftLeft_one (Nat.mul mult azSC) (Nat.shiftLeft col 6), az_nadd_assoc]
      exact congrArg (Nat.add a0) (Nat.mul_add _ _ _).symm
    have h2 : Nat.add (Nat.add t0 (Nat.mul mult azSC)) (Nat.mul (Nat.mul mult azSC) dC) =
        Nat.add t0 (Nat.mul (Nat.mul mult azSC) (Nat.add 1 dC)) := by
      rw [az_nadd_assoc]; refine congrArg (Nat.add t0) ?_
      calc Nat.add (Nat.mul mult azSC) (Nat.mul (Nat.mul mult azSC) dC)
          = Nat.add (Nat.mul (Nat.mul mult azSC) 1) (Nat.mul (Nat.mul mult azSC) dC) := by rw [az_nmul_one]
        _ = Nat.mul (Nat.mul mult azSC) (Nat.add 1 dC) := (Nat.mul_add _ _ _).symm
    have h3 : Nat.blt 0 (Nat.add 1 dC) = true := Nat.blt_eq.mpr (by change 0 < 1 + dC; omega)
    rw [h1, h2, h3, Bool.or_true]
private theorem azPackFinals_spec (m : AzMeta) (sF sT sTF : Nat)
    (fs : List (List Nat)) (offs : List Nat) (fi acc : Nat)
    (hoffs : offs = (azBuildOff fs acc).2)
    (hcolF : (acc + (fs.map List.length).sum) * 64 ≤ sF)
    (hcolT : (fi + fs.length) * 64 ≤ sT)
    (hcolTF : (fi + fs.length) * 64 ≤ sTF)
    (fD fC fT fTC fR fRC fQ fQC : Nat → Nat)
    (fM aC tM tC triM triC tqM tqC cBound cTBound : Nat)
    (hrD : PackedRep sF fD fM) (hrC : PackedRep 9 fC aC)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hrR : PackedRep sTF fR triM) (hrRC : PackedRep 9 fRC triC)
    (hrQ : PackedRep sTF fQ tqM) (hrQC : PackedRep 9 fQC tqC)
    (hbD : ∀ v, fD v < 2 ^ (acc * 64))
    (hbT : ∀ v, fT v < 2 ^ (fi * 64)) (hbR : ∀ v, fR v < 2 ^ (fi * 64)) (hbQ : ∀ v, fQ v < 2 ^ (fi * 64))
    (hcC : ∀ v, fC v ≤ cBound) (hcCap : cBound + (fs.map List.length).sum ≤ 511)
    (hcT : ∀ v, fTC v ≤ cTBound) (hcR : ∀ v, fRC v ≤ cTBound) (hcQ : ∀ v, fQC v ≤ cTBound)
    (hcTCap : cTBound + fs.length ≤ 511)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    ∃ (gD gC gT gTC gR gRC gQ gQC : Nat → Nat) (fM' aC' tM' tC' triM' triC' tqM' tqC' : Nat),
      azPackFinals sF sT sTF fs offs fi fM aC tM tC triM triC tqM tqC cont =
        cont fM' aC' tM' tC' triM' triC' tqM' tqC' ∧
      PackedRep sF (fun v => fD v + gD v) fM' ∧
      PackedRep 9 (fun v => fC v + gC v) aC' ∧
      (∀ v, fC v + gC v ≤ cBound + (fs.map List.length).sum) ∧
      PackedRep sT (fun v => fT v + gT v) tM' ∧
      PackedRep 9 (fun v => fTC v + gTC v) tC' ∧
      (∀ v, fT v + gT v < 2 ^ ((fi + fs.length) * 64)) ∧
      (∀ v, fTC v + gTC v ≤ cTBound + fs.length) ∧
      PackedRep sTF (fun v => fR v + gR v) triM' ∧
      PackedRep 9 (fun v => fRC v + gRC v) triC' ∧
      PackedRep sTF (fun v => fQ v + gQ v) tqM' ∧
      PackedRep 9 (fun v => fQC v + gQC v) tqC' ∧
      ∀ (v mult aP aN tP tN gp gn : Nat) (hit : Bool)
        (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool),
        let c := Nat.mul mult azSC
        azAccumFinalsV m 0 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.afBase 6))) aN
            (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 1 v mult fs offs fi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.afBase 6))) tP
            (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 2 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rfBase 6))) aN
            (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 3 v mult fs offs fi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rfBase 6))) tP
            (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 4 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gT v))) aN (Nat.add tP (Nat.mul c (gTC v))) tN gp gn (hit || Nat.blt 0 (gTC v)) ∧
        azAccumFinalsV m 5 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gR v))) aN (Nat.add tP (Nat.mul c (gRC v))) tN gp gn (hit || Nat.blt 0 (gRC v)) ∧
        azAccumFinalsV m 6 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gQ v))) aN (Nat.add tP (Nat.mul c (gQC v))) tN gp gn (hit || Nat.blt 0 (gQC v)) := by
  induction fs generalizing offs fi acc fD fC fT fTC fR fRC fQ fQC fM aC tM tC triM triC tqM tqC cBound cTBound with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fM, aC, tM, tC, triM, triC, tqM, tqC, rfl,
      packedRep_ext hrD fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrC fun _ => (Nat.add_zero _).symm,
      by simpa using hcC,
      packedRep_ext hrT fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrTC fun _ => (Nat.add_zero _).symm,
      by simpa using hbT,
      by simpa using hcT,
      packedRep_ext hrR fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrRC fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrQ fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrQC fun _ => (Nat.add_zero _).symm,
      fun _ _ _ _ _ _ _ _ _ _ => by
        simp only [azAccumFinalsV, az_nmul_zero, az_shl_zero, az_nadd_zero, az_blt_zero_zero, Bool.or_false, and_self]⟩
  | cons f fs ih =>
    rw [azBuildOff_head] at hoffs; subst hoffs
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hcolF hcolT hcolTF hcCap hcTCap
    obtain ⟨gD1, gC1, fM1, aC1, hd_eq, hrD1, hrC1, hDb1, hCb1, hdk⟩ :=
      azPackDarts_spec sF f acc (by omega) fD fC fM aC cBound hrD hrC hbD hcC (by omega) _
    let isTri := Nat.beq (listLenAux f 0) 3
    let isTQ := Nat.ble (listLenAux f 0) 4
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft fi 6)
    obtain ⟨tM1, tC1, triM1, triC1, tqM1, tqC1, ht_eq, hrT1, hrTC1, hrR1, hrRC1, hrQ1, hrQC1,
      hbT1, hbR1, hbQ1, hcT1, hcR1, hcQ1⟩ :=
      azPackTauDedup_spec fi sT sTF isTri isTQ (by omega) (by omega) f
        fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC cTBound
        hrT hrTC hrR hrRC hrQ hrQC hbT hbR hbQ hcT hcR hcQ (by omega) _
    obtain ⟨gD2, gC2, gT2, gTC2, gR2, gRC2, gQ2, gQC2,
      fM', aC', tM', tC', triM', triC', tqM', tqC', hrest_eq,
      hrD', hrC', hCb', hrT', hrTC', hTb', hTCb', hrR', hrRC', hrQ', hrQC', hrestk⟩ :=
      ih _ (Nat.add fi 1) (acc + f.length) rfl
        (by rw [Nat.add_assoc]; exact hcolF)
        (by rw [show Nat.add fi 1 + fs.length = fi + (fs.length + 1) by change fi + 1 + fs.length = _; omega]; exact hcolT)
        (by rw [show Nat.add fi 1 + fs.length = fi + (fs.length + 1) by change fi + 1 + fs.length = _; omega]; exact hcolTF)
        _ _ _ _ _ _ _ _ fM1 aC1 tM1 tC1 triM1 triC1 tqM1 tqC1 (cBound + f.length) (cTBound + 1)
        hrD1 hrC1 hrT1 hrTC1 hrR1 hrRC1 hrQ1 hrQC1 hDb1 hbT1 hbR1 hbQ1
        hCb1 (by omega) hcT1 hcR1 hcQ1 (by omega)
    refine ⟨fun v => gD1 v + gD2 v, fun v => gC1 v + gC2 v,
      fun v => (if natContains v f then bit else 0) + gT2 v,
      fun v => (if natContains v f then 1 else 0) + gTC2 v,
      fun v => (if isTri && natContains v f then bit else 0) + gR2 v,
      fun v => (if isTri && natContains v f then 1 else 0) + gRC2 v,
      fun v => (if isTQ && natContains v f then bit else 0) + gQ2 v,
      fun v => (if isTQ && natContains v f then 1 else 0) + gQC2 v,
      fM', aC', tM', tC', triM', triC', tqM', tqC',
      by unfold azPackFinals; rw [hd_eq, ht_eq]; exact hrest_eq,
      packedRep_ext hrD' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrC' fun v => Nat.add_assoc _ _ _,
      fun v => by have := hCb' v; change fC v + (gC1 v + gC2 v) ≤ cBound + (f.length + (fs.map List.length).sum); omega,
      packedRep_ext hrT' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrTC' fun v => Nat.add_assoc _ _ _,
      fun v => by
        have := hTb' v
        rw [show Nat.add fi 1 + fs.length = fi + (fs.length + 1) by change fi + 1 + fs.length = _; omega] at this
        dsimp only [bit]
        change fT v + ((if natContains v f = true then Nat.shiftLeft 1 (fi.shiftLeft 6) else 0) + gT2 v) < 2 ^ ((fi + (fs.length + 1)) * 64)
        rw [← Nat.add_assoc]; exact this,
      fun v => by
        have := hTCb' v
        change fTC v + ((if natContains v f = true then 1 else 0) + gTC2 v) ≤ cTBound + (fs.length + 1)
        rw [← Nat.add_assoc, show cTBound + (fs.length + 1) = cTBound + 1 + fs.length by omega]
        exact this,
      packedRep_ext hrR' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrRC' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrQ' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrQC' fun v => Nat.add_assoc _ _ _,
      fun v mult aP aN tP tN gp gn hit k => ?_⟩
    have hcomb_shl : ∀ (base x y z : Nat),
        Nat.add (Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) y) (Nat.shiftLeft base 6)))
          (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) z) (Nat.shiftLeft base 6)) =
        Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) (y + z)) (Nat.shiftLeft base 6)) := by
      intro base x y z
      change x + (mult * azSC * y) <<< (base <<< 6) + (mult * azSC * z) <<< (base <<< 6) =
        x + (mult * azSC * (y + z)) <<< (base <<< 6)
      simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.add_mul, Nat.add_assoc]
    have hcomb_c : ∀ (x y z : Nat),
        Nat.add (Nat.add x (Nat.mul (Nat.mul mult azSC) y)) (Nat.mul (Nat.mul mult azSC) z) =
        Nat.add x (Nat.mul (Nat.mul mult azSC) (y + z)) := fun x y z => by
      change x + mult * azSC * y + mult * azSC * z = x + mult * azSC * (y + z)
      rw [Nat.mul_add, Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [azAccumFinalsV, show Nat.beq 0 4 = false from rfl, show Nat.beq 0 5 = false from rfl,
        show Nat.beq 0 6 = false from rfl, show Nat.beq 0 0 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.afBase mult aP tP hit _, (hrestk v mult _ aN _ tN gp gn _ k).1,
        hcomb_shl, hcomb_c, az_nat_blt_add_eq]; rfl
    · simp only [azAccumFinalsV, show Nat.beq 1 4 = false from rfl, show Nat.beq 1 5 = false from rfl,
        show Nat.beq 1 6 = false from rfl, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.afBase mult aN tN hit _, (hrestk v mult aP _ tP _ gp gn _ k).2.1,
        hcomb_shl, hcomb_c, az_nat_blt_add_eq]; rfl
    · simp only [azAccumFinalsV, show Nat.beq 2 4 = false from rfl, show Nat.beq 2 5 = false from rfl,
        show Nat.beq 2 6 = false from rfl, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl,
        show Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.rfBase mult aP tP hit _, (hrestk v mult _ aN _ tN gp gn _ k).2.2.1,
        hcomb_shl, hcomb_c, az_nat_blt_add_eq]; rfl
    · simp only [azAccumFinalsV, show Nat.beq 3 4 = false from rfl, show Nat.beq 3 5 = false from rfl,
        show Nat.beq 3 6 = false from rfl, show Nat.beq 3 0 = false from rfl, show Nat.beq 3 1 = false from rfl,
        show Nat.beq 3 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.rfBase mult aN tN hit _, (hrestk v mult aP _ tP _ gp gn _ k).2.2.2.1,
        hcomb_shl, hcomb_c, az_nat_blt_add_eq]; rfl
    · simp only [azAccumFinalsV, show Nat.beq 4 4 = true from rfl, ↓reduceIte]
      have heq := tau_step_eq (natContains v f) fi mult aP tP hit (gT2 v) (gTC2 v) (fun a t h => k a aN t tN gp gn h)
      cases hfT : natContains v f <;> simp only [hfT, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · rw [(hrestk v mult aP aN tP tN gp gn hit k).2.2.2.2.1]; simp
      · rw [(hrestk v mult _ aN _ tN gp gn true k).2.2.2.2.1]; exact heq
    · simp only [azAccumFinalsV, show Nat.beq 5 4 = false from rfl, show Nat.beq 5 5 = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      have heq := tau_step_eq (isTri && natContains v f) fi mult aP tP hit (gR2 v) (gRC2 v) (fun a t h => k a aN t tN gp gn h)
      cases hfR : isTri && natContains v f <;> simp only [hfR, isTri, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · rw [(hrestk v mult aP aN tP tN gp gn hit k).2.2.2.2.2.1]; simp
      · rw [(hrestk v mult _ aN _ tN gp gn true k).2.2.2.2.2.1]; exact heq
    · simp only [azAccumFinalsV, show Nat.beq 6 4 = false from rfl, show Nat.beq 6 5 = false from rfl,
        show Nat.beq 6 6 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      have heq := tau_step_eq (isTQ && natContains v f) fi mult aP tP hit (gQ2 v) (gQC2 v) (fun a t h => k a aN t tN gp gn h)
      cases hfQ : isTQ && natContains v f <;> simp only [hfQ, isTQ, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · rw [(hrestk v mult aP aN tP tN gp gn hit k).2.2.2.2.2.2]; simp
      · rw [(hrestk v mult _ aN _ tN gp gn true k).2.2.2.2.2.2]; exact heq
private theorem azPackHoles_spec (m : AzMeta) (nf sH sT : Nat) (hnf : m.nf = nf)
    (hs : List (List Nat)) (offs : List Nat) (hi acc : Nat)
    (hoffs : offs = (azBuildOff hs acc).2)
    (hcolH : (acc + (hs.map List.length).sum) * 64 ≤ sH)
    (hcolT : (nf + hi + hs.length) * 64 ≤ sT)
    (fD fC fT fTC : Nat → Nat) (hM aC tM tC cBound cTBound : Nat)
    (hrD : PackedRep sH fD hM) (hrC : PackedRep 9 fC aC)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hbD : ∀ v, fD v < 2 ^ (acc * 64)) (hbT : ∀ v, fT v < 2 ^ ((nf + hi) * 64))
    (hcC : ∀ v, fC v ≤ cBound) (hcCap : cBound + (hs.map List.length).sum ≤ 511)
    (hcT : ∀ v, fTC v ≤ cTBound) (hcTCap : cTBound + hs.length ≤ 511)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    ∃ (gD gC gT gTC : Nat → Nat) (hM' aC' tM' tC' : Nat),
      azPackHoles nf sH sT hs offs hi hM aC tM tC cont = cont hM' aC' tM' tC' ∧
      PackedRep sH (fun v => fD v + gD v) hM' ∧
      PackedRep 9 (fun v => fC v + gC v) aC' ∧
      PackedRep sT (fun v => fT v + gT v) tM' ∧
      PackedRep 9 (fun v => fTC v + gTC v) tC' ∧
      ∀ (v mult aP aN tP tN gp gn : Nat) (hit : Bool)
        (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool),
        let c := Nat.mul mult azSC
        azAccumHolesV m 0 v mult hs offs hi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.ahBase 6))) aN
            (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumHolesV m 1 v mult hs offs hi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.ahBase 6))) tP
            (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumHolesV m 2 v mult hs offs hi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rhBase 6))) aN
            (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumHolesV m 3 v mult hs offs hi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rhBase 6))) tP
            (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumHolesV m 4 v mult hs offs hi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gT v))) aN (Nat.add tP (Nat.mul c (gTC v))) tN gp gn (hit || Nat.blt 0 (gTC v)) := by
  induction hs generalizing offs hi acc fD fC fT fTC hM aC tM tC cBound cTBound with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, hM, aC, tM, tC, rfl,
      packedRep_ext hrD fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrC fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrT fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrTC fun _ => (Nat.add_zero _).symm,
      fun _ _ _ _ _ _ _ _ _ _ => by
        simp only [azAccumHolesV, az_nmul_zero, az_shl_zero, az_nadd_zero, az_blt_zero_zero, Bool.or_false, and_self]⟩
  | cons h hs ih =>
    rw [azBuildOff_head] at hoffs; subst hoffs
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hcolH hcolT hcCap hcTCap
    obtain ⟨gD1, gC1, hM1, aC1, hd_eq, hrD1, hrC1, hDb1, hCb1, hdk⟩ :=
      azPackDarts_spec sH h acc (by omega) fD fC hM aC cBound hrD hrC hbD hcC (by omega) _
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft (Nat.add nf hi) 6)
    obtain ⟨tM1, tC1, ht_eq, hrT1, hrTC1, hbT1, hcT1⟩ :=
      azPackHoleTauDedup_spec (Nat.add nf hi) sT
        (Nat.le_trans (Nat.mul_le_mul_right 64 (by change nf + hi + 1 ≤ _; omega)) hcolT) h fT fTC tM tC cTBound
        hrT hrTC hbT hcT (by omega) _
    obtain ⟨gD2, gC2, gT2, gTC2, hM', aC', tM', tC', hrest_eq, hrD', hrC', hrT', hrTC', hrestk⟩ :=
      ih _ (Nat.add hi 1) (acc + h.length) rfl
        (by rw [Nat.add_assoc]; exact hcolH)
        (by rw [show nf + Nat.add hi 1 + hs.length = nf + hi + (hs.length + 1) by change nf + (hi + 1) + hs.length = _; omega]; exact hcolT)
        _ _ _ _ hM1 aC1 tM1 tC1 (cBound + h.length) (cTBound + 1)
        hrD1 hrC1 hrT1 hrTC1 hDb1
        (fun v => by rw [show nf + Nat.add hi 1 = Nat.add nf hi + 1 by change nf + (hi + 1) = nf + hi + 1; omega]; exact hbT1 v)
        hCb1 (by omega) hcT1 (by omega)
    refine ⟨fun v => gD1 v + gD2 v, fun v => gC1 v + gC2 v,
      fun v => (if natContains v h then bit else 0) + gT2 v,
      fun v => (if natContains v h then 1 else 0) + gTC2 v,
      hM', aC', tM', tC',
      by unfold azPackHoles; rw [hd_eq, ht_eq]; exact hrest_eq,
      packedRep_ext hrD' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrC' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrT' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrTC' fun v => Nat.add_assoc _ _ _,
      fun v mult aP aN tP tN gp gn hit k => ?_⟩
    have hcomb_shl : ∀ (base x y z : Nat),
        Nat.add (Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) y) (Nat.shiftLeft base 6)))
          (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) z) (Nat.shiftLeft base 6)) =
        Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) (y + z)) (Nat.shiftLeft base 6)) := by
      intro base x y z
      change x + (mult * azSC * y) <<< (base <<< 6) + (mult * azSC * z) <<< (base <<< 6) =
        x + (mult * azSC * (y + z)) <<< (base <<< 6)
      simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.add_mul, Nat.add_assoc]
    have hcomb_c : ∀ (x y z : Nat),
        Nat.add (Nat.add x (Nat.mul (Nat.mul mult azSC) y)) (Nat.mul (Nat.mul mult azSC) z) =
        Nat.add x (Nat.mul (Nat.mul mult azSC) (y + z)) := fun x y z => by
      change x + mult * azSC * y + mult * azSC * z = x + mult * azSC * (y + z)
      rw [Nat.mul_add, Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [azAccumHolesV, show Nat.beq 0 4 = false from rfl, show Nat.beq 0 0 = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.ahBase mult aP tP hit _, (hrestk v mult _ aN _ tN gp gn _ k).1,
        hcomb_shl, hcomb_c, az_nat_blt_add_eq]; rfl
    · simp only [azAccumHolesV, show Nat.beq 1 4 = false from rfl, show Nat.beq 1 0 = false from rfl,
        show Nat.beq 1 1 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.ahBase mult aN tN hit _, (hrestk v mult aP _ tP _ gp gn _ k).2.1,
        hcomb_shl, hcomb_c, az_nat_blt_add_eq]; rfl
    · simp only [azAccumHolesV, show Nat.beq 2 4 = false from rfl, show Nat.beq 2 0 = false from rfl,
        show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.rhBase mult aP tP hit _, (hrestk v mult _ aN _ tN gp gn _ k).2.2.1,
        hcomb_shl, hcomb_c, az_nat_blt_add_eq]; rfl
    · simp only [azAccumHolesV, show Nat.beq 3 4 = false from rfl, show Nat.beq 3 0 = false from rfl,
        show Nat.beq 3 1 = false from rfl, show Nat.beq 3 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.rhBase mult aN tN hit _, (hrestk v mult aP _ tP _ gp gn _ k).2.2.2.1,
        hcomb_shl, hcomb_c, az_nat_blt_add_eq]; rfl
    · simp only [azAccumHolesV, show Nat.beq 4 4 = true from rfl, ↓reduceIte]
      have heq := tau_step_eq (natContains v h) (Nat.add m.nf hi) mult aP tP hit (gT2 v) (gTC2 v) (fun a t h => k a aN t tN gp gn h)
      cases hfT : natContains v h <;> simp only [hfT, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · rw [(hrestk v mult aP aN tP tN gp gn hit k).2.2.2.2]; simp
      · rw [(hrestk v mult _ aN _ tN gp gn true k).2.2.2.2]; dsimp only [bit]; rw [← hnf]; exact heq
private theorem azOpen_k0_6_eq (P : PeelState) (m : AzMeta)
    (sF sH sT sTF : Nat) (fD fH fC fT fTC fR fRC fQ fQC : Nat → Nat)
    (fM hM aC tM tC triM triC tqM tqC arg : Nat)
    (hF : azGetSlice fM arg sF (Nat.sub (Nat.shiftLeft 1 sF) 1) = fD arg)
    (hH : azGetSlice hM arg sH (Nat.sub (Nat.shiftLeft 1 sH) 1) = fH arg)
    (hC : azGetCnt aC arg = fC arg)
    (hT : azGetSlice tM arg sT (Nat.sub (Nat.shiftLeft 1 sT) 1) = fT arg)
    (hTC : azGetCnt tC arg = fTC arg)
    (hR : azGetSlice triM arg sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1) = fR arg)
    (hRC : azGetCnt triC arg = fRC arg)
    (hQ : azGetSlice tqM arg sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1) = fQ arg)
    (hQC : azGetCnt tqC arg = fQC arg)
    (kind mult aP aN tP tN gp gn : Nat) (hk : kind ≤ 6) (hm : Nat.beq mult 0 = false)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (ha0 : azAccumFinalsV m 0 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 0 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1
          (fun aP aN tP tN gp gn h2 => if h2 = true then cont aP aN tP tN (Nat.add gp (Nat.mul mult 6283185000000)) gn else false)) =
      (if Nat.blt 0 (fC arg) = true then cont (Nat.add aP (Nat.mul (Nat.mul mult azSC) (Nat.add (Nat.shiftLeft (fD arg) (Nat.shiftLeft m.afBase 6)) (Nat.shiftLeft (fH arg) (Nat.shiftLeft m.ahBase 6))))) aN (Nat.add tP (Nat.mul (Nat.mul mult azSC) (fC arg))) tN (Nat.add gp (Nat.mul mult 6283185000000)) gn else false))
    (ha1 : azAccumFinalsV m 1 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 1 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1
          (fun aP aN tP tN gp gn h2 => if h2 = true then cont aP aN tP tN gp (Nat.add gn (Nat.mul mult 6283186000000)) else false)) =
      (if Nat.blt 0 (fC arg) = true then cont aP (Nat.add aN (Nat.mul (Nat.mul mult azSC) (Nat.add (Nat.shiftLeft (fD arg) (Nat.shiftLeft m.afBase 6)) (Nat.shiftLeft (fH arg) (Nat.shiftLeft m.ahBase 6))))) tP (Nat.add tN (Nat.mul (Nat.mul mult azSC) (fC arg))) gp (Nat.add gn (Nat.mul mult 6283186000000)) else false))
    (ha2 : ∀ k2, azAccumFinalsV m 2 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 2 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k2) =
      k2 (Nat.add aP (Nat.mul (Nat.mul mult azSC) (Nat.add (Nat.shiftLeft (fD arg) (Nat.shiftLeft m.rfBase 6)) (Nat.shiftLeft (fH arg) (Nat.shiftLeft m.rhBase 6))))) aN (Nat.add tP (Nat.mul (Nat.mul mult azSC) (fC arg))) tN gp gn (Nat.blt 0 (fC arg)))
    (ha3 : ∀ k3, azAccumFinalsV m 3 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 3 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k3) =
      k3 aP (Nat.add aN (Nat.mul (Nat.mul mult azSC) (Nat.add (Nat.shiftLeft (fD arg) (Nat.shiftLeft m.rfBase 6)) (Nat.shiftLeft (fH arg) (Nat.shiftLeft m.rhBase 6))))) tP (Nat.add tN (Nat.mul (Nat.mul mult azSC) (fC arg))) gp gn (Nat.blt 0 (fC arg)))
    (ha4 : ∀ k4, azAccumFinalsV m 4 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 4 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k4) =
      k4 (Nat.add aP (Nat.mul (Nat.mul mult azSC) (fT arg))) aN (Nat.add tP (Nat.mul (Nat.mul mult azSC) (fTC arg))) tN gp gn (Nat.blt 0 (fTC arg)))
    (ha5 : ∀ k5, azAccumFinalsV m 5 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false k5 =
      k5 (Nat.add aP (Nat.mul (Nat.mul mult azSC) (fR arg))) aN (Nat.add tP (Nat.mul (Nat.mul mult azSC) (fRC arg))) tN gp gn (Nat.blt 0 (fRC arg)))
    (ha6 : ∀ k6, azAccumFinalsV m 6 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false k6 =
      k6 (Nat.add aP (Nat.mul (Nat.mul mult azSC) (fQ arg))) aN (Nat.add tP (Nat.mul (Nat.mul mult azSC) (fQC arg))) tN gp gn (Nat.blt 0 (fQC arg))) :
    let c := Nat.mul mult 1000000
    Bool.rec false
      (Bool.rec
        (Bool.rec
          (let hOcc := vCountHoles P arg; let vc := vCountFinals P arg
           Bool.rec
             (let tqe := azTQExcessS7 vc.t vc.q vc.r5 vc.r6
              Bool.rec false
                (let cnt := azGetCnt tqC arg
                 Bool.rec false
                   (cont (Nat.add aP (Nat.mul c (azGetSlice tqM arg sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1)))) aN (Nat.add tP (Nat.mul c cnt)) tN (Nat.add gp (Nat.mul mult (Nat.mul tqe 100000000))) gn)
                   (Nat.blt 0 cnt))
                (Nat.beq hOcc 0 && Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 tqe))
             (let te := azTriExcessS7 vc.t vc.q vc.r5 vc.r6
              Bool.rec false
                (let cnt := azGetCnt triC arg
                 Bool.rec false
                   (cont (Nat.add aP (Nat.mul c (azGetSlice triM arg sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1)))) aN (Nat.add tP (Nat.mul c cnt)) tN (Nat.add gp (Nat.mul mult (Nat.mul te 100000000))) gn)
                   (Nat.blt 0 cnt))
                (Nat.beq hOcc 0 && Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 te))
             (Nat.beq kind 5))
          (let vc := vCountFinals P arg; let hOcc := vCountHoles P arg; let wv := minVertexWeightS7 m.effMaxF vc hOcc
           Bool.rec false
             (cont (Nat.add aP (Nat.mul c (azGetSlice tM arg sT (Nat.sub (Nat.shiftLeft 1 sT) 1)))) aN (Nat.add tP (Nat.mul c (azGetCnt tC arg))) tN (Nat.add gp (Nat.mul mult (Nat.mul wv 100000000))) gn)
             (Nat.blt (placedFaceSq vc) wv))
          (Nat.beq kind 4))
        (let cnt := azGetCnt aC arg
         Bool.rec false
           (let fm := azGetSlice fM arg sF (Nat.sub (Nat.shiftLeft 1 sF) 1); let hm := azGetSlice hM arg sH (Nat.sub (Nat.shiftLeft 1 sH) 1)
            Bool.rec
              (let rm := Nat.add (Nat.shiftLeft fm (Nat.shiftLeft m.rfBase 6)) (Nat.shiftLeft hm (Nat.shiftLeft m.rhBase 6))
               Bool.rec
                 (cont (Nat.add aP (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.shiftLeft (Nat.add m.yBase arg) 6))) (Nat.add aN (Nat.mul c rm)) (Nat.add tP (Nat.mul mult 2120330)) (Nat.add tN (Nat.mul c cnt)) gp (Nat.add gn (Nat.mul mult 2042526000000)))
                 (cont (Nat.add aP (Nat.mul c rm)) (Nat.add aN (Nat.shiftLeft (Nat.mul mult 2120329) (Nat.shiftLeft (Nat.add m.yBase arg) 6))) (Nat.add tP (Nat.mul c cnt)) (Nat.add tN (Nat.mul mult 2120329)) (Nat.add gp (Nat.mul mult 2042527000000)) gn)
                 (Nat.beq kind 2))
              (let am := Nat.add (Nat.shiftLeft fm (Nat.shiftLeft m.afBase 6)) (Nat.shiftLeft hm (Nat.shiftLeft m.ahBase 6))
               Bool.rec
                 (cont aP (Nat.add aN (Nat.mul c am)) tP (Nat.add tN (Nat.mul c cnt)) gp (Nat.add gn (Nat.mul mult 6283186000000)))
                 (cont (Nat.add aP (Nat.mul c am)) aN (Nat.add tP (Nat.mul c cnt)) tN (Nat.add gp (Nat.mul mult 6283185000000)) gn)
                 (Nat.beq kind 0))
              (Nat.ble kind 1))
           (Nat.blt 0 cnt))
        (Nat.ble kind 3))
      (Nat.blt arg m.nv) =
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont := by
  dsimp only
  have hkc : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold azApplyRow; rw [hm]
    simp only [Nat.beq_refl, show Nat.beq 1 0 = false from rfl, show Nat.beq 2 0 = false from rfl,
      show Nat.beq 2 1 = false from rfl, show Nat.beq 3 0 = false from rfl, show Nat.beq 3 1 = false from rfl,
      show Nat.beq 3 2 = false from rfl, show Nat.beq 4 0 = false from rfl, show Nat.beq 4 1 = false from rfl,
      show Nat.beq 4 2 = false from rfl, show Nat.beq 4 3 = false from rfl, show Nat.beq 5 0 = false from rfl,
      show Nat.beq 5 1 = false from rfl, show Nat.beq 5 2 = false from rfl, show Nat.beq 5 3 = false from rfl,
      show Nat.beq 5 4 = false from rfl, show Nat.beq 6 0 = false from rfl, show Nat.beq 6 1 = false from rfl,
      show Nat.beq 6 2 = false from rfl, show Nat.beq 6 3 = false from rfl, show Nat.beq 6 4 = false from rfl,
      show Nat.beq 6 5 = false from rfl, show Nat.ble 0 3 = true from rfl, show Nat.ble 1 3 = true from rfl,
      show Nat.ble 2 3 = true from rfl, show Nat.ble 3 3 = true from rfl, show Nat.ble 4 3 = false from rfl,
      show Nat.ble 5 3 = false from rfl, show Nat.ble 6 3 = false from rfl, show Nat.ble 0 1 = true from rfl,
      show Nat.ble 1 1 = true from rfl, show Nat.ble 2 1 = false from rfl, show Nat.ble 3 1 = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    cases Nat.blt arg m.nv <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [hF, hH, hC, ha0]; cases Nat.blt 0 (fC arg) <;> rfl
  · rw [hF, hH, hC, ha1]; cases Nat.blt 0 (fC arg) <;> rfl
  · rw [hF, hH, hC, ha2]; cases Nat.blt 0 (fC arg) <;> rfl
  · rw [hF, hH, hC, ha3]; cases Nat.blt 0 (fC arg) <;> rfl
  · rw [hT, hTC, ha4]; cases Nat.blt (placedFaceSq (vCountFinals P arg)) (minVertexWeightS7 m.effMaxF (vCountFinals P arg) (vCountHoles P arg)) <;> rfl
  · rw [hR, hRC, ha5]; cases (Nat.beq (vCountHoles P arg) 0 && Nat.blt 0 (Nat.add (vCountFinals P arg).r5 (vCountFinals P arg).r6) && Nat.blt 0 (azTriExcessS7 (vCountFinals P arg).t (vCountFinals P arg).q (vCountFinals P arg).r5 (vCountFinals P arg).r6)) <;> cases Nat.blt 0 (fRC arg) <;> rfl
  · rw [hQ, hQC, ha6]; cases (Nat.beq (vCountHoles P arg) 0 && Nat.blt 0 (Nat.add (vCountFinals P arg).r5 (vCountFinals P arg).r6) && Nat.blt 0 (azTQExcessS7 (vCountFinals P arg).t (vCountFinals P arg).q (vCountFinals P arg).r5 (vCountFinals P arg).r6)) <;> cases Nat.blt 0 (fQC arg) <;> rfl
private theorem azOpen_k7_8_eq (P : PeelState) (m : AzMeta) (kind arg mult aP aN tP tN gp gn : Nat)
    (hk : kind = 7 ∨ kind = 8) (hm : Nat.beq mult 0 = false)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    Option.rec false (fun f =>
       let k := listLenAux f 0; let off := azGetNat m.fOff arg; let c := Nat.mul mult 1000000
       let rng := Nat.shiftLeft (Nat.mul c (azRep64 k)) (Nat.shiftLeft (Nat.add m.rfBase off) 6)
       let tr := Nat.mul c k
       Bool.rec
         (cont (Nat.add aP rng) (Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft arg 6))) (Nat.add tP tr) (Nat.add tN c) (Nat.add gp (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692878000000))) gn)
         (cont (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft arg 6))) (Nat.add aN rng) (Nat.add tP c) (Nat.add tN tr) gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692879000000))))
         (Nat.beq kind 7)) (azGetOpt P.finals arg) =
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont := by
  rcases hk with rfl | rfl <;>
    (unfold azApplyRow; rw [hm]
     simp only [show Nat.beq 7 0 = false from rfl, show Nat.beq 7 1 = false from rfl, show Nat.beq 7 2 = false from rfl,
       show Nat.beq 7 3 = false from rfl, show Nat.beq 7 4 = false from rfl, show Nat.beq 7 5 = false from rfl,
       show Nat.beq 7 6 = false from rfl, show Nat.beq 8 0 = false from rfl, show Nat.beq 8 1 = false from rfl,
       show Nat.beq 8 2 = false from rfl, show Nat.beq 8 3 = false from rfl, show Nat.beq 8 4 = false from rfl,
       show Nat.beq 8 5 = false from rfl, show Nat.beq 8 6 = false from rfl, show Nat.beq 8 7 = false from rfl,
       Nat.beq_refl, Bool.false_eq_true, ↓reduceIte]
     cases azGetOpt P.finals arg with
     | none => rfl
     | some f => simp only [azAddRangeP_eq_rep, azAddSlot, azSC])
private theorem azOpen_k9_18_eq (P : PeelState) (m : AzMeta) (kind arg mult aP aN tP tN gp gn : Nat)
    (hk1 : 9 ≤ kind) (hk2 : kind ≤ 18) (hm : Nat.beq mult 0 = false)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    let fi := Nat.shiftRight arg 3; let j := Nat.land arg 7
    Option.rec false (fun f =>
      let k := listLenAux f 0
      Bool.rec false
        (let off := azGetNat m.fOff fi; let ac := Nat.add (Nat.add m.afBase off) j; let c := Nat.mul mult 1000000
         Bool.rec
           (Bool.rec
             (Bool.rec
               (Bool.rec
                 (Bool.rec false
                   (let v := azGetNat f j; let vn := azGetNat f (Nat.mod (Nat.add j 1) k); let vp := azGetNat f (Nat.mod (Nat.add j (Nat.sub k 1)) k)
                    let e1 := Nat.add m.eBase (azEIdx v vn); let e2 := Nat.add m.eBase (azEIdx v vp); let c402 := Nat.mul mult 402000
                    cont (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))) (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.yBase vn) 6))) (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.yBase vp) 6))) (Nat.shiftLeft c402 (Nat.shiftLeft e1 6))) (Nat.shiftLeft c402 (Nat.shiftLeft e2 6)))
                      (Nat.add aN (Nat.shiftLeft (Nat.mul mult 315000) (Nat.shiftLeft (Nat.add m.yBase v) 6)))
                      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tP c) c402) c402) c402) c402) (Nat.add tN (Nat.mul mult 315000))
                      (Nat.add gp (Nat.mul mult 4215000000000)) gn)
                   (Nat.blt 3 k))
                 (Bool.rec false
                   (cont (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))) (Nat.add aN (Nat.shiftLeft (Nat.mul mult 453000) (Nat.shiftLeft ac 6)))
                     (Nat.add tP c) (Nat.add tN (Nat.mul mult 453000)) gp (Nat.add gn (Nat.mul mult 777000000000)))
                   (Nat.beq k 4))
                 (Nat.beq kind 17))
               (Bool.rec false
                 (cont (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))) (Nat.shiftLeft (Nat.mul mult 757300) (Nat.shiftLeft ac 6)))
                   aN (Nat.add (Nat.add tP c) (Nat.mul mult 757300)) tN (Nat.add gp (Nat.mul mult 1433000000000)) gn)
                 (Nat.beq k 4))
               (Nat.beq kind 16))
             (let v := azGetNat f j; let rc := Nat.add (Nat.add m.rfBase off) j
              Bool.rec
                (let chi := Bool.rec 1060169 638816 (Nat.beq k 3); let rhs := Bool.rec 2120338000000 1277632000000 (Nat.beq k 3); let cchi := Nat.mul mult chi
                 cont (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))) (Nat.shiftLeft cchi (Nat.shiftLeft (Nat.add m.yBase v) 6)))
                   (Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft rc 6))) (Nat.add (Nat.add tP c) cchi) (Nat.add tN c) (Nat.add gp (Nat.mul mult rhs)) gn)
                (let clo := Bool.rec 388079 287515 (Nat.beq k 3); let rhs := Bool.rec 776158000000 575030000000 (Nat.beq k 3); let cclo := Nat.mul mult clo
                 cont (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6)))
                   (Nat.add (Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft ac 6))) (Nat.shiftLeft cclo (Nat.shiftLeft (Nat.add m.yBase v) 6)))
                   (Nat.add tP c) (Nat.add (Nat.add tN c) cclo) gp (Nat.add gn (Nat.mul mult rhs)))
                (Nat.beq kind 14))
             (Nat.ble kind 15))
           (Bool.rec
             (Bool.rec false
               (let v := azGetNat f j; let vn := azGetNat f (Nat.mod (Nat.add j 1) k); let vp := azGetNat f (Nat.mod (Nat.add j (Nat.sub k 1)) k)
                let e1 := Nat.add m.eBase (azEIdx v vn); let e2 := Nat.add m.eBase (azEIdx v vp)
                Bool.rec
                  (let rc := Nat.add (Nat.add m.rfBase off) j; let c3639 := Nat.mul mult 363900
                   cont (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6))) (Nat.shiftLeft c3639 (Nat.shiftLeft (Nat.add m.yBase vn) 6))) (Nat.shiftLeft c3639 (Nat.shiftLeft (Nat.add m.yBase vp) 6))) (Nat.shiftLeft c3639 (Nat.shiftLeft e1 6))) (Nat.shiftLeft c3639 (Nat.shiftLeft e2 6)))
                     (Nat.add aN (Nat.shiftLeft (Nat.mul mult 600000) (Nat.shiftLeft (Nat.add m.yBase v) 6)))
                     (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tP c) c3639) c3639) c3639) c3639) (Nat.add tN (Nat.mul mult 600000))
                     (Nat.add gp (Nat.mul mult 2942000000000)) gn)
                  (let c180 := Nat.mul mult 180000; let c125 := Nat.mul mult 125000
                   cont (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6)))
                     (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add aN (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase v) 6))) (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase vn) 6))) (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase vp) 6))) (Nat.shiftLeft c125 (Nat.shiftLeft e1 6))) (Nat.shiftLeft c125 (Nat.shiftLeft e2 6)))
                     (Nat.add tP c) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tN c180) c180) c180) c125) c125)
                     gp (Nat.add gn (Nat.mul mult 1581000000000)))
                  (Nat.beq kind 12))
               (Nat.beq k 3))
             (Bool.rec false
               (let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                Bool.rec
                  (Bool.rec
                    (cont aP1 (Nat.add aN (Nat.shiftLeft (Nat.mul mult 507000) (Nat.shiftLeft ac 6))) (Nat.add tP c) (Nat.add tN (Nat.mul mult 507000)) gp (Nat.add gn (Nat.mul mult 724000000000)))
                    (cont aP1 (Nat.add aN (Nat.shiftLeft (Nat.mul mult 259000) (Nat.shiftLeft ac 6))) (Nat.add tP c) (Nat.add tN (Nat.mul mult 259000)) gp (Nat.add gn (Nat.mul mult 320000000000)))
                    (Nat.beq kind 10))
                  (cont (Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 626000) (Nat.shiftLeft ac 6))) aN (Nat.add (Nat.add tP c) (Nat.mul mult 626000)) tN (Nat.add gp (Nat.mul mult 770000000000)) gn)
                  (Nat.beq kind 9))
               (Nat.beq k 3))
             (Nat.ble kind 11))
           (Nat.ble kind 13))
        (Nat.blt j k)) (azGetOpt P.finals fi) =
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont := by
  dsimp only
  unfold azApplyRow; rw [hm]
  have hne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false := fun _ _ h => az_beq_false_of_ne h
  simp only [hne kind 0 (by omega), hne kind 1 (by omega), hne kind 2 (by omega), hne kind 3 (by omega),
    hne kind 4 (by omega), hne kind 5 (by omega), hne kind 6 (by omega), hne kind 7 (by omega),
    hne kind 8 (by omega), Nat.ble_eq.mpr hk1, Nat.ble_eq.mpr hk2, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  cases azGetOpt P.finals (Nat.shiftRight arg 3) with
  | none => rfl
  | some f =>
    dsimp only
    cases Nat.blt (Nat.land arg 7) (listLenAux f 0)
    · rfl
    · simp only [↓reduceIte, azAddSlot, azSC]
      have hkc : kind = 9 ∨ kind = 10 ∨ kind = 11 ∨ kind = 12 ∨ kind = 13 ∨
          kind = 14 ∨ kind = 15 ∨ kind = 16 ∨ kind = 17 ∨ kind = 18 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (cases Nat.beq (listLenAux f 0) 3 <;> rfl)
        | (cases Nat.beq (listLenAux f 0) 4 <;> rfl)
        | (cases Nat.blt 3 (listLenAux f 0) <;> rfl)
private theorem azOpen_k19_22_eq (P : PeelState) (m : AzMeta) (kind arg mult aP aN tP tN gp gn : Nat)
    (hk1 : 19 ≤ kind) (hk2 : kind ≤ 22) (hm : Nat.beq mult 0 = false)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    Bool.rec
      (Bool.rec
        (Bool.rec false
          (Bool.rec false
            (let c := Nat.mul mult 1000000
             cont aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (azRep64 m.nh)) (Nat.shiftLeft m.khBase 6)))
               tP (Nat.add tN (Nat.mul c m.nh)) gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub 15 m.nv) 1000000000000))))
            (Nat.blt 0 m.nh && Nat.ble m.nv 15))
          (Nat.beq kind 22))
        (let hi := Nat.shiftRight arg 4; let j := Nat.land arg 15
         Option.rec false (fun h => Bool.rec false
           (let off := azGetNat m.hOff hi; let v := azGetNat h j
            let ac := Nat.add (Nat.add m.ahBase off) j; let rc := Nat.add (Nat.add m.rhBase off) j
            let c := Nat.mul mult 1000000
            cont (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))) (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.shiftLeft (Nat.add m.yBase v) 6)))
              (Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft rc 6)))
              (Nat.add (Nat.add tP c) (Nat.mul mult 2120330)) (Nat.add tN c)
              (Nat.add gp (Nat.mul mult 4240660000000)) gn)
           (Nat.blt j (listLenAux h 0))) (azGetOpt P.holes hi))
        (Nat.beq kind 21))
      (Bool.rec
        (let hi := Nat.shiftRight arg 4; let j := Nat.land arg 15
         Option.rec false (fun h => Bool.rec false
           (let off := azGetNat m.hOff hi; let v := azGetNat h j
            let ac := Nat.add (Nat.add m.ahBase off) j; let rc := Nat.add (Nat.add m.rhBase off) j
            let c := Nat.mul mult 1000000
            cont (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6)))
              (Nat.add (Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft ac 6))) (Nat.shiftLeft (Nat.mul mult 287515) (Nat.shiftLeft (Nat.add m.yBase v) 6)))
              (Nat.add tP c) (Nat.add (Nat.add tN c) (Nat.mul mult 287515))
              gp (Nat.add gn (Nat.mul mult 575030000000)))
           (Nat.blt j (listLenAux h 0))) (azGetOpt P.holes hi))
        (Option.rec false (fun h =>
           let lh := listLenAux h 0; let off := azGetNat m.hOff arg; let c := Nat.mul mult 1000000
           cont (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft (Nat.add m.nf arg) 6))) (Nat.shiftLeft (Nat.mul mult 1102572) (Nat.shiftLeft (Nat.add m.khBase arg) 6)))
             (Nat.add aN (Nat.shiftLeft (Nat.mul c (azRep64 lh)) (Nat.shiftLeft (Nat.add m.rhBase off) 6)))
             (Nat.add (Nat.add tP c) (Nat.mul mult 1102572)) (Nat.add tN (Nat.mul c lh))
             gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub lh 2) 3692879000000))))
           (azGetOpt P.holes arg))
        (Nat.beq kind 19))
      (Nat.ble kind 20) =
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont := by
  have hne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false := fun _ _ h => az_beq_false_of_ne h
  have hkc : kind = 19 ∨ kind = 20 ∨ kind = 21 ∨ kind = 22 := by omega
  rcases hkc with rfl | rfl | rfl | rfl
  · unfold azApplyRow; rw [hm]
    simp only [hne 19 0 (by decide), hne 19 1 (by decide), hne 19 2 (by decide), hne 19 3 (by decide),
      hne 19 4 (by decide), hne 19 5 (by decide), hne 19 6 (by decide), hne 19 7 (by decide), hne 19 8 (by decide),
      show Nat.ble 9 19 = true from rfl, show Nat.ble 19 18 = false from rfl, show Nat.ble 19 20 = true from rfl,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.beq_refl]
    cases azGetOpt P.holes arg with
    | none => rfl
    | some h => simp only [azAddRangeP_eq_rep, azAddSlot, azSC, azTwoS0Hi]
  · unfold azApplyRow; rw [hm]
    simp only [hne 20 0 (by decide), hne 20 1 (by decide), hne 20 2 (by decide), hne 20 3 (by decide),
      hne 20 4 (by decide), hne 20 5 (by decide), hne 20 6 (by decide), hne 20 7 (by decide), hne 20 8 (by decide),
      show Nat.ble 9 20 = true from rfl, show Nat.ble 20 18 = false from rfl, show Nat.ble 20 20 = true from rfl,
      show Nat.beq 20 19 = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.beq_refl]
    cases azGetOpt P.holes (Nat.shiftRight arg 4) with
    | none => rfl
    | some h => simp only [az_bool_rec_eq_ite, azAddSlot, azSC]
  · unfold azApplyRow; rw [hm]
    simp only [hne 21 0 (by decide), hne 21 1 (by decide), hne 21 2 (by decide), hne 21 3 (by decide),
      hne 21 4 (by decide), hne 21 5 (by decide), hne 21 6 (by decide), hne 21 7 (by decide), hne 21 8 (by decide),
      show Nat.ble 9 21 = true from rfl, show Nat.ble 21 18 = false from rfl, show Nat.ble 21 20 = false from rfl,
      show Nat.beq 21 19 = false from rfl, show Nat.beq 21 20 = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.beq_refl]
    cases azGetOpt P.holes (Nat.shiftRight arg 4) with
    | none => rfl
    | some h => simp only [az_bool_rec_eq_ite, azAddSlot, azSC]
  · unfold azApplyRow; rw [hm]
    simp only [hne 22 0 (by decide), hne 22 1 (by decide), hne 22 2 (by decide), hne 22 3 (by decide),
      hne 22 4 (by decide), hne 22 5 (by decide), hne 22 6 (by decide), hne 22 7 (by decide), hne 22 8 (by decide),
      show Nat.ble 9 22 = true from rfl, show Nat.ble 22 18 = false from rfl, show Nat.ble 22 20 = false from rfl,
      show Nat.beq 22 19 = false from rfl, show Nat.beq 22 20 = false from rfl, show Nat.beq 22 21 = false from rfl,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.beq_refl]
    cases (Nat.blt 0 m.nh && Nat.ble m.nv 15) <;> simp only [↓reduceIte, Bool.false_eq_true, azAddRangeP_eq_rep, azSC]

/-! ## §3 Main Stream Equivalence & Public Theorem -/
private theorem azRunStreamFast_eq (P : PeelState) (m : AzMeta)
    (sF sH sT sTF : Nat)
    (fD fH fC fT fTC fR fRC fQ fQC : Nat → Nat)
    (fM hM aC tM tC triM triC tqM tqC : Nat)
    (hrF : PackedRep sF fD fM) (hrH : PackedRep sH fH hM)
    (hrC : PackedRep 9 fC aC) (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hrR : PackedRep sTF fR triM) (hrRC : PackedRep 9 fRC triC)
    (hrQ : PackedRep sTF fQ tqM) (hrQC : PackedRep 9 fQC tqC)
    (hacc : ∀ (v mult aP aN tP tN gp gn : Nat) (hit : Bool)
      (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool),
      let c := Nat.mul mult azSC
      let am := Nat.add (Nat.shiftLeft (fD v) (Nat.shiftLeft m.afBase 6)) (Nat.shiftLeft (fH v) (Nat.shiftLeft m.ahBase 6))
      let rm := Nat.add (Nat.shiftLeft (fD v) (Nat.shiftLeft m.rfBase 6)) (Nat.shiftLeft (fH v) (Nat.shiftLeft m.rhBase 6))
      (azAccumFinalsV m 0 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 0 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k (Nat.add aP (Nat.mul c am)) aN (Nat.add tP (Nat.mul c (fC v))) tN gp gn (hit || Nat.blt 0 (fC v))) ∧
      (azAccumFinalsV m 1 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 1 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k aP (Nat.add aN (Nat.mul c am)) tP (Nat.add tN (Nat.mul c (fC v))) gp gn (hit || Nat.blt 0 (fC v))) ∧
      (azAccumFinalsV m 2 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 2 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k (Nat.add aP (Nat.mul c rm)) aN (Nat.add tP (Nat.mul c (fC v))) tN gp gn (hit || Nat.blt 0 (fC v))) ∧
      (azAccumFinalsV m 3 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 3 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k aP (Nat.add aN (Nat.mul c rm)) tP (Nat.add tN (Nat.mul c (fC v))) gp gn (hit || Nat.blt 0 (fC v))) ∧
      (azAccumFinalsV m 4 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 4 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k (Nat.add aP (Nat.mul c (fT v))) aN (Nat.add tP (Nat.mul c (fTC v))) tN gp gn (hit || Nat.blt 0 (fTC v))) ∧
      (azAccumFinalsV m 5 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k =
       k (Nat.add aP (Nat.mul c (fR v))) aN (Nat.add tP (Nat.mul c (fRC v))) tN gp gn (hit || Nat.blt 0 (fRC v))) ∧
      (azAccumFinalsV m 6 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k =
       k (Nat.add aP (Nat.mul c (fQ v))) aN (Nat.add tP (Nat.mul c (fQC v))) tN gp gn (hit || Nat.blt 0 (fQC v))))
    (fuel D mb mMask : Nat) :
    ∀ stream aP aN tP tN gp gn,
      azRunStreamFast fuel P m
        sF (Nat.sub (Nat.shiftLeft 1 sF) 1)
        sH (Nat.sub (Nat.shiftLeft 1 sH) 1)
        sT (Nat.sub (Nat.shiftLeft 1 sT) 1)
        sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1)
        fM hM aC tM tC triM triC tqM tqC D mb mMask stream aP aN tP tN gp gn =
      azRunStream fuel P m D mb mMask stream aP aN tP tN gp gn := by
  induction fuel with
  | zero =>
    intro stream aP aN tP tN gp gn
    unfold azRunStreamFast azRunStream
    cases Nat.beq stream 0
    · rfl
    · exact azFinishFast_eq P m D aP aN tP tN gp gn
  | succ fuel ih =>
    intro stream aP aN tP tN gp gn
    unfold azRunStreamFast azRunStream
    cases hs : Nat.beq stream 0 with
    | true => exact azFinishFast_eq P m D aP aN tP tN gp gn
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize hkind_g : Nat.land stream 31 = kind
      generalize harg_g : Nat.land (Nat.shiftRight stream 5) 255 = arg
      generalize hmult_g : Nat.land (Nat.shiftRight (Nat.shiftRight stream 5) 8) mMask = mult
      generalize hs3_g : Nat.shiftRight (Nat.shiftRight (Nat.shiftRight stream 5) 8) mb = s3
      let cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
        fun aP' aN' tP' tN' gp' gn' => azRunStream fuel P m D mb mMask s3 aP' aN' tP' tN' gp' gn'
      have hih : ∀ aP' aN' tP' tN' gp' gn',
          azRunStreamFast fuel P m
            sF (Nat.sub (Nat.shiftLeft 1 sF) 1) sH (Nat.sub (Nat.shiftLeft 1 sH) 1)
            sT (Nat.sub (Nat.shiftLeft 1 sT) 1) sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1)
            fM hM aC tM tC triM triC tqM tqC D mb mMask s3 aP' aN' tP' tN' gp' gn' =
          cont aP' aN' tP' tN' gp' gn' := fun _ _ _ _ _ _ => ih _ _ _ _ _ _ _
      simp only [hih]
      cases hm : Nat.beq mult 0 with
      | true => unfold azApplyRow; rw [hm]; rfl
      | false =>
        by_cases h06 : kind ≤ 6
        · rw [Nat.ble_eq.mpr h06]; dsimp only
          have ha := hacc arg mult aP aN tP tN gp gn false
          exact azOpen_k0_6_eq P m sF sH sT sTF fD fH fC fT fTC fR fRC fQ fQC fM hM aC tM tC triM triC tqM tqC arg
            (packedRep_getSlice hrF arg) (packedRep_getSlice hrH arg) (packedRep_getCnt hrC arg)
            (packedRep_getSlice hrT arg) (packedRep_getCnt hrTC arg) (packedRep_getSlice hrR arg)
            (packedRep_getCnt hrRC arg) (packedRep_getSlice hrQ arg) (packedRep_getCnt hrQC arg)
            kind mult aP aN tP tN gp gn h06 hm cont
            (by simpa only [Bool.false_or] using (ha _).1)
            (by simpa only [Bool.false_or] using (ha _).2.1)
            (fun k2 => by simpa only [Bool.false_or] using (ha k2).2.2.1)
            (fun k3 => by simpa only [Bool.false_or] using (ha k3).2.2.2.1)
            (fun k4 => by simpa only [Bool.false_or] using (ha k4).2.2.2.2.1)
            (fun k5 => by simpa only [Bool.false_or] using (ha k5).2.2.2.2.2.1)
            (fun k6 => by simpa only [Bool.false_or] using (ha k6).2.2.2.2.2.2)
        · rw [az_ble_eq_false (show 6 < kind by omega)]; dsimp only
          by_cases h78 : kind ≤ 8
          · rw [Nat.ble_eq.mpr (show kind ≤ 18 by omega), Nat.ble_eq.mpr h78]; dsimp only
            exact azOpen_k7_8_eq P m kind arg mult aP aN tP tN gp gn (by omega) hm cont
          · by_cases h918 : kind ≤ 18
            · rw [Nat.ble_eq.mpr h918, az_ble_eq_false (show 8 < kind by omega)]; dsimp only
              exact azOpen_k9_18_eq P m kind arg mult aP aN tP tN gp gn (by omega) h918 hm cont
            · rw [az_ble_eq_false (show 18 < kind by omega)]; dsimp only
              by_cases h1922 : kind ≤ 22
              · exact azOpen_k19_22_eq P m kind arg mult aP aN tP tN gp gn (by omega) h1922 hm cont
              · have hne : ∀ n, n ≤ 22 → Nat.beq kind n = false := fun n hn => az_beq_false_of_ne (by omega)
                unfold azApplyRow; rw [hm]
                simp [az_ble_eq_false (show 18 < kind by omega), az_ble_eq_false (show 20 < kind by omega),
                  hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega), hne 4 (by omega),
                  hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), hne 8 (by omega),
                  hne 19 (by omega), hne 20 (by omega), hne 21 (by omega), hne 22 (by omega)]
private theorem azRing_contains_eq (f : List Nat) (off targetV : Nat)
    (h3 : 3 ≤ f.length) (h6 : f.length ≤ 6) (hoff : off ≤ 186) (hvf : ∀ v ∈ f, v < 15) :
    let r := Nat.shiftRight (azFaceEntry f off) 24
    Bool.casesOn (Nat.beq (Nat.land r 15) targetV)
      (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 4) 15) targetV)
        (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 8) 15) targetV)
          (Bool.casesOn (Nat.ble 4 f.length) false
            (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 12) 15) targetV)
              (Bool.casesOn (Nat.ble 5 f.length) false
                (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 16) 15) targetV)
                  (Bool.casesOn (Nat.ble 6 f.length) false
                    (Nat.beq (Nat.land (Nat.shiftRight r 20) 15) targetV))
                  true))
              true))
          true)
        true)
      true = natContains targetV f := by
  have hj : ∀ j (hj : j < f.length),
      Nat.land (Nat.shiftRight (Nat.shiftRight (azFaceEntry f off) 24) (j * 4)) 15 = f[j]'hj := fun j hj => by
    have h := azFaceEntry_v f off j h3 h6 hoff hvf hj
    rw [azGetNat_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
    rw [azShr_add, show 24 + j * 4 = Nat.add 24 (Nat.shiftLeft j 2) by change _ = 24 + j <<< 2; rw [Nat.shiftLeft_eq]]
    exact h
  have hbc : ∀ x : Nat, Nat.beq x targetV = decide (targetV = x) := fun x => by
    cases h : Nat.beq x targetV
    · have hne : targetV ≠ x := fun heq => by rw [heq, Nat.beq_refl] at h; cases h
      exact (decide_eq_false hne).symm
    · exact (decide_eq_true (Nat.beq_eq.mp h).symm).symm
  have hbc2 : ∀ x : Nat, Nat.beq targetV x = decide (targetV = x) := fun x => by
    cases h : Nat.beq targetV x
    · have hne : targetV ≠ x := fun heq => by rw [heq, Nat.beq_refl] at h; cases h
      exact (decide_eq_false hne).symm
    · exact (decide_eq_true (Nat.beq_eq.mp h)).symm
  have hbool : ∀ (x : Nat) (b : Bool), Bool.rec b true (Nat.beq x targetV) = (decide (targetV = x) || b) := fun x b => by
    rw [hbc]; cases decide (targetV = x) <;> rfl
  have hz : ∀ x : Nat, Nat.shiftRight x 0 = x := fun x => by rw [az_shr_eq_div_pow]; exact Nat.div_one x
  rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | htail⟩⟩⟩⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · have h0 := hj 0 (by simp); have h1 := hj 1 (by simp); have h2 := hj 2 (by simp)
    simp only [Nat.zero_mul, hz, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    dsimp only; rw [h0, h1, h2, hbool, hbool, show Nat.ble 4 [a,b,c].length = false from rfl, hbool, hbc]; simp [natContains, hbc2]
  · have h0 := hj 0 (by simp); have h1 := hj 1 (by simp); have h2 := hj 2 (by simp); have h3' := hj 3 (by simp)
    simp only [Nat.zero_mul, hz, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3'
    dsimp only; rw [h0, h1, h2, h3', hbool, hbool, hbool, show Nat.ble 4 [a,b,c,d].length = true from rfl, show Nat.ble 5 [a,b,c,d].length = false from rfl]
    simp only [hbc, natContains, hbc2, Bool.or_false, Bool.or_assoc]; cases decide (targetV = a) <;> cases decide (targetV = b) <;> cases decide (targetV = c) <;> cases decide (targetV = d) <;> rfl
  · have h0 := hj 0 (by simp); have h1 := hj 1 (by simp); have h2 := hj 2 (by simp); have h3' := hj 3 (by simp); have h4 := hj 4 (by simp)
    simp only [Nat.zero_mul, hz, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3' h4
    dsimp only; rw [h0, h1, h2, h3', h4, hbool, hbool, hbool, show Nat.ble 4 [a,b,c,d,e].length = true from rfl, show Nat.ble 5 [a,b,c,d,e].length = true from rfl, show Nat.ble 6 [a,b,c,d,e].length = false from rfl]
    simp only [hbool, hbc, natContains, hbc2, Bool.or_false, Bool.or_assoc]; cases decide (targetV = a) <;> cases decide (targetV = b) <;> cases decide (targetV = c) <;> cases decide (targetV = d) <;> cases decide (targetV = e) <;> rfl
  · have h0 := hj 0 (by simp); have h1 := hj 1 (by simp); have h2 := hj 2 (by simp); have h3' := hj 3 (by simp); have h4 := hj 4 (by simp); have h5 := hj 5 (by simp)
    simp only [Nat.zero_mul, hz, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3' h4 h5
    dsimp only; rw [h0, h1, h2, h3', h4, h5, hbool, hbool, hbool, show Nat.ble 4 [a,b,c,d,e,g].length = true from rfl, show Nat.ble 5 [a,b,c,d,e,g].length = true from rfl, show Nat.ble 6 [a,b,c,d,e,g].length = true from rfl, hbool, hbool, hbc]; simp [natContains]
  · simp [List.length_cons] at h6
private theorem azSumFaceMatchC_eq (m : AzMeta) (fs : List (List Nat)) (fFn : Nat → Nat)
    (offs : List Nat) (fi fTbl targetV mult aP aN tP tN gp gn : Nat) (isTQ hit : Bool)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool)
    (hkf : ∀ aP aN tP tN gp gn, k aP aN tP tN gp gn false = false)
    (hrFT : PackedRep 64 fFn fTbl)
    (hFT : ∀ i (hi : i < fs.length), fFn i = azFaceEntry (fs[i]'hi) (offs.getD i 0))
    (hbd : ∀ i (hi : i < fs.length), 3 ≤ (fs[i]'hi).length ∧ (fs[i]'hi).length ≤ 6 ∧ offs.getD i 0 ≤ 186 ∧ ∀ v ∈ fs[i]'hi, v < 15)
    (hlen : offs.length = fs.length)
    (acc cnt : Nat) :
    let c := Nat.mul mult 1000000
    Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
      (fun _ _ a n => Bool.casesOn (hit || Nat.blt 0 n) false (k (Nat.add aP a) aN (Nat.add tP (Nat.mul c n)) tN gp gn true))
      (fun _ ih fi' ft a n =>
        let fk := Nat.land ft 7
        let okK := Bool.casesOn isTQ (Nat.beq fk 3) (Nat.ble fk 4)
        let h := Bool.casesOn okK false
          (let r := Nat.shiftRight ft 24
           Bool.casesOn (Nat.beq (Nat.land r 15) targetV)
             (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 4) 15) targetV)
               (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 8) 15) targetV)
                 (Bool.casesOn (Nat.ble 4 fk) false
                   (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 12) 15) targetV)
                     (Bool.casesOn (Nat.ble 5 fk) false
                       (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 16) 15) targetV)
                         (Bool.casesOn (Nat.ble 6 fk) false
                           (Nat.beq (Nat.land (Nat.shiftRight r 20) 15) targetV))
                         true))
                     true))
                 true)
               true)
             true)
        Bool.casesOn h
          (ih (Nat.add fi' 1) (Nat.shiftRight ft 64) a n)
          (ih (Nat.add fi' 1) (Nat.shiftRight ft 64) (Nat.add a (Nat.shiftLeft c (Nat.shiftLeft fi' 6))) (Nat.add n 1)))
      fs.length fi fTbl acc cnt =
    azAccumFinalsV m (Bool.casesOn isTQ 5 6) targetV mult fs offs fi (Nat.add aP acc) aN (Nat.add tP (Nat.mul c cnt)) tN gp gn (hit || Nat.blt 0 cnt) k := by
  induction fs generalizing fFn offs fi fTbl aP aN tP tN hit acc cnt with
  | nil =>
    change Bool.rec (motive := fun _ => Bool) false (k (Nat.add aP acc) aN (Nat.add tP (Nat.mul (Nat.mul mult 1000000) cnt)) tN gp gn true) (hit || Nat.blt 0 cnt) = _
    cases hit <;> cases cnt <;> (unfold azAccumFinalsV; simp only [show Nat.blt 0 0 = false from rfl,
      show ∀ n, Nat.blt 0 (n + 1) = true from fun n => Nat.blt_eq.mpr (Nat.zero_lt_succ n),
      Bool.false_or, Bool.true_or, ↓reduceIte])
    · exact (hkf ..).symm
  | cons f fs ih =>
    cases offs with | nil => simp at hlen | cons off offs =>
      have h0 : Nat.land fTbl 64 = Nat.land fTbl 64 := rfl
      have hfe : Nat.land fTbl azMask64 = azFaceEntry f off := by
        have h0' := azFTbl_entry_eq hrFT 0
        change Nat.land (Nat.shiftRight fTbl 0) azMask64 = fFn 0 at h0'
        rw [show Nat.shiftRight fTbl 0 = fTbl by rw [az_shr_eq_div_pow]; exact Nat.div_one fTbl] at h0'
        rw [h0', hFT 0 (Nat.zero_lt_succ fs.length)]; rfl
      have hb0 := hbd 0 (Nat.zero_lt_succ fs.length); simp only [List.getElem_cons_zero, List.getD_cons_zero] at hb0
      have hfk : Nat.land fTbl 7 = f.length := by
        have h1 := congrArg (Nat.land · 7) hfe
        have hand : Nat.land (Nat.land fTbl azMask64) 7 = Nat.land fTbl 7 := by
          change (fTbl &&& (2 ^ 64 - 1)) &&& (2 ^ 3 - 1) = fTbl &&& (2 ^ 3 - 1)
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 64 = 2 ^ 3 * 2 ^ 61 by rfl, Nat.mod_mul_right_mod]
        rw [hand, azFaceEntry_len f off hb0.1 hb0.2.1] at h1; exact h1
      have hr_eq : ∀ s, s ≤ 24 → Nat.land (Nat.shiftRight fTbl (24 + s)) 15 = Nat.land (Nat.shiftRight (azFaceEntry f off) (24 + s)) 15 := fun s hs => by
        have h1 := congrArg (fun z => Nat.land (Nat.shiftRight z (24 + s)) 15) hfe
        change ((fTbl &&& (2 ^ 64 - 1)) >>> (24 + s)) &&& (2 ^ 4 - 1) = _ at h1
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
            show (2 : Nat) ^ 64 = 2 ^ (24 + s) * 2 ^ (64 - (24 + s)) by rw [← Nat.pow_add]; congr 1; omega,
            Nat.mod_mul_right_div_self,
            show (2 : Nat) ^ (64 - (24 + s)) = 2 ^ 4 * 2 ^ (60 - (24 + s)) by rw [← Nat.pow_add]; congr 1; omega,
            Nat.mod_mul_right_mod] at h1
        change (fTbl >>> (24 + s)) &&& (2 ^ 4 - 1) = _; rwa [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
      have hhit_eq : (let r := Nat.shiftRight fTbl 24
           Bool.casesOn (Nat.beq (Nat.land r 15) targetV) (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 4) 15) targetV)
             (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 8) 15) targetV) (Bool.casesOn (Nat.ble 4 (Nat.land fTbl 7)) false
               (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 12) 15) targetV) (Bool.casesOn (Nat.ble 5 (Nat.land fTbl 7)) false
                 (Bool.casesOn (Nat.beq (Nat.land (Nat.shiftRight r 16) 15) targetV) (Bool.casesOn (Nat.ble 6 (Nat.land fTbl 7)) false
                   (Nat.beq (Nat.land (Nat.shiftRight r 20) 15) targetV)) true)) true)) true) true) true) = natContains targetV f := by
        dsimp only; rw [hfk]
        have h0' : Nat.land (Nat.shiftRight fTbl 24) 15 = Nat.land (Nat.shiftRight (azFaceEntry f off) 24) 15 := by simpa using hr_eq 0 (by omega)
        have h1' : Nat.land (Nat.shiftRight (Nat.shiftRight fTbl 24) 4) 15 = Nat.land (Nat.shiftRight (Nat.shiftRight (azFaceEntry f off) 24) 4) 15 := by rw [azShr_add, azShr_add]; exact hr_eq 4 (by omega)
        have h2' : Nat.land (Nat.shiftRight (Nat.shiftRight fTbl 24) 8) 15 = Nat.land (Nat.shiftRight (Nat.shiftRight (azFaceEntry f off) 24) 8) 15 := by rw [azShr_add, azShr_add]; exact hr_eq 8 (by omega)
        have h3' : Nat.land (Nat.shiftRight (Nat.shiftRight fTbl 24) 12) 15 = Nat.land (Nat.shiftRight (Nat.shiftRight (azFaceEntry f off) 24) 12) 15 := by rw [azShr_add, azShr_add]; exact hr_eq 12 (by omega)
        have h4' : Nat.land (Nat.shiftRight (Nat.shiftRight fTbl 24) 16) 15 = Nat.land (Nat.shiftRight (Nat.shiftRight (azFaceEntry f off) 24) 16) 15 := by rw [azShr_add, azShr_add]; exact hr_eq 16 (by omega)
        have h5' : Nat.land (Nat.shiftRight (Nat.shiftRight fTbl 24) 20) 15 = Nat.land (Nat.shiftRight (Nat.shiftRight (azFaceEntry f off) 24) 20) 15 := by rw [azShr_add, azShr_add]; exact hr_eq 20 (by omega)
        rw [h0', h1', h2', h3', h4', h5']; exact azRing_contains_eq f off targetV hb0.1 hb0.2.1 hb0.2.2.1 hb0.2.2.2
      have hrFT' : PackedRep 64 (fun i => fFn (i + 1)) (Nat.shiftRight fTbl 64) :=
        ⟨fun i => hrFT.1 (i + 1), fun i => by
          rw [az_shr_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 64 + i * 64 = (i + 1) * 64 by omega]; exact hrFT.2 (i + 1)⟩
      have hFT' : ∀ i (hi : i < fs.length), fFn (i + 1) = azFaceEntry (fs[i]'hi) (offs.getD i 0) := fun i hi => hFT (i + 1) (by simp only [List.length_cons]; omega)
      have hbd' : ∀ i (hi : i < fs.length), 3 ≤ (fs[i]'hi).length ∧ (fs[i]'hi).length ≤ 6 ∧ offs.getD i 0 ≤ 186 ∧ ∀ v ∈ fs[i]'hi, v < 15 := fun i hi => hbd (i + 1) (by simp only [List.length_cons]; omega)
      have hlen' : offs.length = fs.length := by simp only [List.length_cons] at hlen; omega
      simp only [List.length_cons]
      have hok : Bool.rec (motive := fun _ => Bool) (Nat.beq (Nat.land fTbl 7) 3) (Nat.ble (Nat.land fTbl 7) 4) isTQ =
          Bool.rec (motive := fun _ => Bool) (Nat.beq f.length 3) (Nat.ble f.length 4) isTQ := by rw [hfk]
      have hih_f := fun (a n : Nat) => ih (fun i => fFn (i + 1)) offs (Nat.add fi 1) (Nat.shiftRight fTbl 64) aP aN tP tN hit hrFT' hFT' hbd' hlen' a n
      simp only [hok, hhit_eq]
      have hmode : azAccumFinalsV m (Bool.casesOn isTQ 5 6) targetV mult (f :: fs) (off :: offs) fi (Nat.add aP acc) aN (Nat.add tP (Nat.mul (Nat.mul mult 1000000) cnt)) tN gp gn (hit || Nat.blt 0 cnt) k =
          if (Bool.rec (motive := fun _ => Bool) (Nat.beq f.length 3) (Nat.ble f.length 4) isTQ && natContains targetV f) = true then
            azAccumFinalsV m (Bool.casesOn isTQ 5 6) targetV mult fs offs (Nat.add fi 1) (Nat.add aP (Nat.add acc (Nat.shiftLeft (Nat.mul mult 1000000) (Nat.shiftLeft fi 6)))) aN (Nat.add tP (Nat.mul (Nat.mul mult 1000000) (Nat.add cnt 1))) tN gp gn true k
          else
            azAccumFinalsV m (Bool.casesOn isTQ 5 6) targetV mult fs offs (Nat.add fi 1) (Nat.add aP acc) aN (Nat.add tP (Nat.mul (Nat.mul mult 1000000) cnt)) tN gp gn (hit || Nat.blt 0 cnt) k := by
        have haddA : ∀ a b c : Nat, Nat.add (Nat.add a b) c = Nat.add a (Nat.add b c) := Nat.add_assoc
        have hmul1 : ∀ a b : Nat, Nat.mul a (Nat.add b 1) = Nat.add (Nat.mul a b) a := fun a b => by change a * (b + 1) = a * b + a; rw [Nat.mul_add, Nat.mul_one]
        cases isTQ <;> (simp only [azAccumFinalsV, az_listLenAux_eq_len, Nat.zero_add, show Nat.beq 5 4 = false from rfl, show Nat.beq 5 5 = true from rfl, show Nat.beq 6 4 = false from rfl, show Nat.beq 6 5 = false from rfl, show Nat.beq 6 6 = true from rfl, Bool.false_eq_true, ↓reduceIte]; split <;> (simp only [azAddSlot, azSC]; try rw [hmul1]; try rw [haddA, haddA]; try rfl))
      rw [hmode]
      cases hq : Bool.rec (motive := fun _ => Bool) (Nat.beq f.length 3) (Nat.ble f.length 4) isTQ <;> cases natContains targetV f <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      · exact hih_f acc cnt
      · exact hih_f acc cnt
      · exact hih_f acc cnt
      · have hpos_eq : ∀ (condFn : Nat → Bool) d fi' ft a n, 0 < n →
            Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ a' n' => Bool.rec false (k (Nat.add aP a') aN (Nat.add tP (Nat.mul (Nat.mul mult 1000000) n')) tN gp gn true) (hit || Nat.blt 0 n'))
              (fun _ ih' fi' ft a' n' => Bool.rec (ih' (Nat.add fi' 1) (Nat.shiftRight ft 64) a' n') (ih' (Nat.add fi' 1) (Nat.shiftRight ft 64) (Nat.add a' (Nat.shiftLeft (Nat.mul mult 1000000) (Nat.shiftLeft fi' 6))) (Nat.add n' 1)) (condFn ft)) d fi' ft a n =
            Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ a' n' => Bool.rec false (k (Nat.add aP a') aN (Nat.add tP (Nat.mul (Nat.mul mult 1000000) n')) tN gp gn true) (true || Nat.blt 0 n'))
              (fun _ ih' fi' ft a' n' => Bool.rec (ih' (Nat.add fi' 1) (Nat.shiftRight ft 64) a' n') (ih' (Nat.add fi' 1) (Nat.shiftRight ft 64) (Nat.add a' (Nat.shiftLeft (Nat.mul mult 1000000) (Nat.shiftLeft fi' 6))) (Nat.add n' 1)) (condFn ft)) d fi' ft a n := fun condFn d => by
          induction d with
          | zero =>
            intro _ _ a n hn
            have hbe : (hit || Nat.blt 0 n) = (true || Nat.blt 0 n) := by rw [Nat.blt_eq.mpr hn, Bool.or_true, Bool.or_true]
            exact congrArg (Bool.rec (motive := fun _ => Bool) false (k (Nat.add aP a) aN (Nat.add tP (Nat.mul (Nat.mul mult 1000000) n)) tN gp gn true)) hbe
          | succ d ihd => intro fi' ft a n hn; dsimp only; cases condFn ft <;> (first | exact ihd _ _ _ _ hn | exact ihd _ _ _ _ (Nat.lt_trans hn (Nat.lt_succ_self _)))
        rw [hpos_eq _ fs.length (Nat.add fi 1) (Nat.shiftRight fTbl 64) _ (Nat.add cnt 1) (Nat.zero_lt_succ cnt)]
        exact ih (fun i => fFn (i + 1)) offs (Nat.add fi 1) (Nat.shiftRight fTbl 64) aP aN tP tN true hrFT' hFT' hbd' hlen' (Nat.add acc (Nat.shiftLeft (Nat.mul mult 1000000) (Nat.shiftLeft fi 6))) (Nat.add cnt 1)

theorem azValidFinals_elem {nv : Nat} {fs : List (List Nat)} (hvf : azValidFinals nv fs = true)
    (hnv : nv ≤ 15) (hnd : (fs.map List.length).sum ≤ 186) {i : Nat} (hi : i < fs.length) :
    3 ≤ (fs[i]'hi).length ∧ (fs[i]'hi).length ≤ 6 ∧ ((fs.take i).map List.length).sum ≤ 186 ∧ (∀ v ∈ fs[i]'hi, v < 15) := by
  induction fs generalizing i with
  | nil => simp at hi
  | cons f fs ih =>
    cases f with | nil => cases hvf | cons fx fxs =>
      simp only [azValidFinals, Bool.and_eq_true, Nat.ble_eq, az_listLenAux_eq_len, Nat.zero_add] at hvf
      simp only [List.map_cons, List.sum_cons] at hnd
      cases i with
      | zero =>
        refine ⟨hvf.1.1.1.1, hvf.1.1.1.2, by simp, fun v hv => ?_⟩
        have haux : ∀ l, azAllLt nv l = true → ∀ x ∈ l, x < nv := fun l => by
          induction l with | nil => intros _ _ hx; cases hx | cons y ys ih' =>
            intro h x hx; simp only [azAllLt, Bool.and_eq_true, Nat.blt_eq] at h
            rcases List.mem_cons.mp hx with rfl | hx'; exact h.1; exact ih' h.2 x hx'
        exact Nat.lt_of_lt_of_le (haux _ hvf.1.1.2 v hv) hnv
      | succ i' =>
        have h := ih hvf.2 (by omega) (i := i') (by simp only [List.length_cons] at hi; omega)
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
        have hsum_le : ((fs.take i').map List.length).sum ≤ (fs.map List.length).sum := by
          have heq : ((fs.take i').map List.length).sum + ((fs.drop i').map List.length).sum = (fs.map List.length).sum := by
            rw [← List.sum_append, ← List.map_append, List.take_append_drop]
          rw [← heq]; exact Nat.le_add_right _ _
        exact ⟨h.1, h.2.1, by omega, h.2.2.2⟩

theorem azStepVertC_eq (P : PeelState) (m : AzMeta) (sF sT : Nat) (fD fC fT fTC fFn ct cq cr5 cr6 : Nat → Nat)
    (fM aC tM tC fTbl vcPack : Nat) (hh : P.holes = []) (hnf : m.nf = P.finals.length) (hfoff : m.fOff = (azBuildOff P.finals 0).2)
    (hvf : azValidFinals P.nv P.finals = true) (hnv : P.nv ≤ 15) (hnd : (P.finals.map List.length).sum ≤ 186)
    (hrF : PackedRep sF fD fM) (hrC : PackedRep 9 fC aC) (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hrFT : PackedRep 64 fFn fTbl)
    (hFT : ∀ i (hi : i < P.finals.length), fFn i = azFaceEntry (P.finals[i]'hi) (m.fOff.getD i 0))
    (hrVC : VCPackRep ct cq cr5 cr6 vcPack) (hvc : ∀ v, vCountFinals P v = ⟨ct v, cq v, cr5 v, cr6 v⟩)
    (hacc : ∀ (v mult aP aN tP tN gp gn : Nat) (hit : Bool) (k : Nat → Nat → Nat → Nat → Nat → Nat →
        Bool → Bool),
      let c := Nat.mul mult azSC
      let am := Nat.shiftLeft (fD v) (Nat.shiftLeft m.afBase 6); let rm := Nat.shiftLeft (fD v) (Nat.shiftLeft m.rfBase 6)
      azAccumFinalsV m 0 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k (Nat.add aP (Nat.mul c am)) aN (Nat.add tP (Nat.mul c (fC v))) tN gp gn (hit || Nat.blt 0 (fC v)) ∧
      azAccumFinalsV m 1 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k aP (Nat.add aN (Nat.mul c am)) tP (Nat.add tN (Nat.mul c (fC v))) gp gn (hit || Nat.blt 0 (fC v)) ∧
      azAccumFinalsV m 2 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k (Nat.add aP (Nat.mul c rm)) aN (Nat.add tP (Nat.mul c (fC v))) tN gp gn (hit || Nat.blt 0 (fC v)) ∧
      azAccumFinalsV m 3 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k aP (Nat.add aN (Nat.mul c rm)) tP (Nat.add tN (Nat.mul c (fC v))) gp gn (hit || Nat.blt 0 (fC v)) ∧
      azAccumFinalsV m 4 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k (Nat.add aP (Nat.mul c (fT v))) aN (Nat.add tP (Nat.mul c (fTC v))) tN gp gn (hit || Nat.blt 0 (fTC v)))
    (kind arg mult aP aN tP tN gp gn : Nat) (hk : kind ≤ 6) (hm : Nat.beq mult 0 = false)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    azStepVertC m.nf m.nv sF (Nat.sub (Nat.shiftLeft 1 sF) 1) sT (Nat.sub (Nat.shiftLeft 1 sT) 1)
      fTbl vcPack (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.rfBase 6) (Nat.shiftLeft m.yBase 6)
      fM aC tM tC kind arg mult (Nat.mul mult 1000000) aP aN tP tN gp gn cont =
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont := by
  unfold azStepVertC
  have hkc : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 := by omega
  have hbd : ∀ i (hi : i < P.finals.length), 3 ≤ (P.finals[i]'hi).length ∧ (P.finals[i]'hi).length ≤ 6 ∧ m.fOff.getD i 0 ≤ 186 ∧ ∀ v ∈ P.finals[i]'hi, v < 15 := fun i hi => by
    have he := azValidFinals_elem hvf hnv hnd hi
    have ho : m.fOff.getD i 0 = ((P.finals.take i).map List.length).sum := by
      have hi' : i < m.fOff.length := by rw [hfoff, (azBuildOff_props P.finals 0).2]; exact hi
      rw [← azGetNat_eq_getD, hfoff, azBuildOff_getD P.finals 0 i hi, Nat.zero_add]
    exact ⟨he.1, he.2.1, ho ▸ he.2.2.1, he.2.2.2⟩
  have hfoL : m.fOff.length = P.finals.length := by rw [hfoff, (azBuildOff_props P.finals 0).2]
  have hne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false := fun _ _ h => az_beq_false_of_ne h
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [show Nat.ble 0 3 = true from rfl, show Nat.ble 2 0 = false from rfl, show Nat.beq 0 1 = false from rfl, packedRep_getSlice hrF, packedRep_getCnt hrC]
    unfold azApplyRow; rw [hm]; simp only [Nat.beq_refl, ↓reduceIte, hh, azAccumHolesV]
    cases Nat.blt arg m.nv <;> simp only [↓reduceIte, Bool.false_eq_true]
    rw [(hacc arg mult aP aN tP tN gp gn false _).1]; cases Nat.blt 0 (fC arg) <;> simp only [azSC, az_shl_mul_add, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · simp only [show Nat.ble 1 3 = true from rfl, show Nat.ble 2 1 = false from rfl, Nat.beq_refl, packedRep_getSlice hrF, packedRep_getCnt hrC]
    unfold azApplyRow; rw [hm]; simp only [Nat.beq_refl, hne 1 0 (by omega), Bool.false_eq_true, ↓reduceIte, hh, azAccumHolesV]
    cases Nat.blt arg m.nv <;> simp only [↓reduceIte, Bool.false_eq_true]
    rw [(hacc arg mult aP aN tP tN gp gn false _).2.1]; cases Nat.blt 0 (fC arg) <;> simp only [azSC, az_shl_mul_add, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · simp only [show Nat.ble 2 3 = true from rfl, show Nat.ble 2 2 = true from rfl, show Nat.beq 2 3 = false from rfl, packedRep_getSlice hrF, packedRep_getCnt hrC]
    unfold azApplyRow; rw [hm]; simp only [Nat.beq_refl, hne 2 0 (by omega), hne 2 1 (by omega), Bool.false_eq_true, ↓reduceIte, hh, azAccumHolesV]
    cases Nat.blt arg m.nv <;> simp only [↓reduceIte, Bool.false_eq_true]
    rw [(hacc arg mult aP aN tP tN gp gn false _).2.2.1]; cases Nat.blt 0 (fC arg) <;> simp only [azSC, az_shl_mul_add, azAddSlot, az_shl_add_mul, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · simp only [show Nat.ble 3 3 = true from rfl, show Nat.ble 2 3 = true from rfl, Nat.beq_refl, packedRep_getSlice hrF, packedRep_getCnt hrC]
    unfold azApplyRow; rw [hm]; simp only [Nat.beq_refl, hne 3 0 (by omega), hne 3 1 (by omega), hne 3 2 (by omega), Bool.false_eq_true, ↓reduceIte, hh, azAccumHolesV]
    cases Nat.blt arg m.nv <;> simp only [↓reduceIte, Bool.false_eq_true]
    rw [(hacc arg mult aP aN tP tN gp gn false _).2.2.2.1]; cases Nat.blt 0 (fC arg) <;> simp only [azSC, az_shl_mul_add, azAddSlot, az_shl_add_mul, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · simp only [show Nat.ble 4 3 = false from rfl, show Nat.ble 4 6 = true from rfl, Bool.true_and, Nat.beq_refl, azGetVCC_eq hrVC, packedRep_getSlice hrT, packedRep_getCnt hrTC, squanderVertexS7ExactFastK_eq_minW0 m.effMaxF]
    unfold azApplyRow; rw [hm]; simp only [Nat.beq_refl, hne 4 0 (by omega), hne 4 1 (by omega), hne 4 2 (by omega), hne 4 3 (by omega), Bool.false_eq_true, ↓reduceIte, hh, vCountHoles, vCountHolesAux, azAccumHolesV, hvc]
    cases Nat.blt arg m.nv; · rfl
    · simp only [↓reduceIte]
      cases hlt_w : Nat.blt (placedFaceSq ⟨ct arg, cq arg, cr5 arg, cr6 arg⟩) (minVertexWeightS7 m.effMaxF ⟨ct arg, cq arg, cr5 arg, cr6 arg⟩ 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(hacc arg mult aP aN tP tN gp gn false _).2.2.2.2]; simp only [azSC, Bool.false_or]
  · simp only [show Nat.ble 5 3 = false from rfl, show Nat.ble 5 6 = true from rfl, Bool.true_and, show Nat.beq 5 4 = false from rfl, Nat.beq_refl, azGetVCC_eq hrVC]
    unfold azApplyRow; rw [hm]; simp only [Nat.beq_refl, hne 5 0 (by omega), hne 5 1 (by omega), hne 5 2 (by omega), hne 5 3 (by omega), hne 5 4 (by omega), Bool.false_eq_true, ↓reduceIte, hh, vCountHoles, vCountHolesAux, Bool.true_and, hvc]
    cases Nat.blt arg m.nv; · rfl
    · simp only [↓reduceIte]
      cases Nat.blt 0 (Nat.add (cr5 arg) (cr6 arg)) && Nat.blt 0 (azTriExcessS7 (ct arg) (cq arg) (cr5 arg) (cr6 arg)); · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; unfold azSumFaceMatchC; rw [hnf]
        have hs := azSumFaceMatchC_eq m P.finals fFn m.fOff 0 fTbl arg mult aP aN tP tN gp gn false false (fun aP' aN' tP' tN' gp' gn' hit => if hit = true then cont aP' aN' tP' tN' (Nat.add gp' (Nat.mul mult (Nat.mul (azTriExcessS7 (ct arg) (cq arg) (cr5 arg) (cr6 arg)) 100000000))) gn' else false) (fun _ _ _ _ _ _ => rfl) hrFT hFT hbd hfoL 0 0
        simpa only [az_nadd_zero, az_nmul_zero, az_blt_zero_zero, Bool.false_or, ↓reduceIte] using hs
  · simp only [show Nat.ble 6 3 = false from rfl, show Nat.ble 6 6 = true from rfl, Bool.true_and, show Nat.beq 6 4 = false from rfl, show Nat.beq 6 5 = false from rfl, azGetVCC_eq hrVC]
    unfold azApplyRow; rw [hm]; simp only [Nat.beq_refl, hne 6 0 (by omega), hne 6 1 (by omega), hne 6 2 (by omega), hne 6 3 (by omega), hne 6 4 (by omega), hne 6 5 (by omega), Bool.false_eq_true, ↓reduceIte, hh, vCountHoles, vCountHolesAux, Bool.true_and, hvc]
    cases Nat.blt arg m.nv; · rfl
    · simp only [↓reduceIte]; unfold azSumFaceMatchC; rw [hnf]
      have hs := azSumFaceMatchC_eq m P.finals fFn m.fOff 0 fTbl arg mult aP aN tP tN gp gn true false (fun aP' aN' tP' tN' gp' gn' hit => if hit = true then cont aP' aN' tP' tN' (Nat.add gp' (Nat.mul mult (Nat.mul (azTQExcessS7 (ct arg) (cq arg) (cr5 arg) (cr6 arg)) 100000000))) gn' else false) (fun _ _ _ _ _ _ => rfl) hrFT hFT hbd hfoL 0 0
      cases Nat.blt 0 (Nat.add (cr5 arg) (cr6 arg)) && Nat.blt 0 (azTQExcessS7 (ct arg) (cq arg) (cr5 arg) (cr6 arg)); · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; simpa only [az_nadd_zero, az_nmul_zero, az_blt_zero_zero, Bool.false_or, ↓reduceIte] using hs
private theorem az_k7_8_eq (P : PeelState) (m : AzMeta) (fFn : Nat → Nat) (fTbl : Nat)
    (hvf : azValidFinals P.nv P.finals = true) (hnv : P.nv ≤ 15) (hnd : (P.finals.map List.length).sum ≤ 186)
    (hrFT : PackedRep 64 fFn fTbl)
    (hFT : ∀ i (hi : i < P.finals.length), fFn i = azFaceEntry (P.finals[i]'hi) ((P.finals.take i |>.map List.length).sum))
    (hfoff : m.fOff = (azBuildOff P.finals 0).2) (hnf : m.nf = P.finals.length)
    (kind arg mult aP aN tP tN gp gn : Nat) (hk : kind = 7 ∨ kind = 8)
    (hm : Nat.beq mult 0 = false) (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    azStepFace78C m.nf fTbl (Nat.shiftLeft m.rfBase 6) kind arg mult (Nat.mul mult 1000000) aP aN tP tN gp gn cont =
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont := by
  unfold azStepFace78C
  rcases hk with rfl | rfl <;>
    (unfold azApplyRow; rw [hm]; simp only [show Nat.beq 7 0 = false from rfl, show Nat.beq 7 1 = false from rfl,
       show Nat.beq 7 2 = false from rfl, show Nat.beq 7 3 = false from rfl, show Nat.beq 7 4 = false from rfl,
       show Nat.beq 7 5 = false from rfl, show Nat.beq 7 6 = false from rfl, show Nat.beq 7 7 = true from rfl,
       show Nat.beq 8 0 = false from rfl, show Nat.beq 8 1 = false from rfl, show Nat.beq 8 2 = false from rfl,
       show Nat.beq 8 3 = false from rfl, show Nat.beq 8 4 = false from rfl, show Nat.beq 8 5 = false from rfl,
       show Nat.beq 8 6 = false from rfl, show Nat.beq 8 7 = false from rfl, show Nat.beq 8 8 = true from rfl,
       show Nat.beq 7 8 = false from rfl, Bool.false_eq_true, ↓reduceIte, azGetOpt_eq_getElem, hnf])
  all_goals
    by_cases hlt : arg < P.finals.length
    · rw [Nat.blt_eq.mpr hlt, List.getElem?_eq_getElem hlt]
      simp only [azFTbl_entry_eq hrFT arg, hFT arg hlt, hfoff, azBuildOff_getD P.finals 0 arg hlt, Nat.zero_add, az_listLenAux_eq_len]
      have hlen := azValidFinals_elem hvf hnv hnd hlt
      rw [azFaceEntry_len _ _ hlen.1 hlen.2.1, azFaceEntry_off64 _ _ hlen.1 hlen.2.1 hlen.2.2.1, azAddRangeP_eq_rep, az_shl_add_mul]
      simp only [azAddSlot, azSC]
    · rw [show Nat.blt arg P.finals.length = false by cases hb : Nat.blt arg _; rfl; exact absurd (Nat.blt_eq.mp hb) hlt,
          List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
private theorem az_k9_15_eq (P : PeelState) (m : AzMeta) (fFn : Nat → Nat) (fTbl : Nat)
    (hvf : azValidFinals P.nv P.finals = true) (hnv : P.nv ≤ 15) (hnd : (P.finals.map List.length).sum ≤ 186) (hrFT : PackedRep 64 fFn fTbl)
    (hFT : ∀ i (hi : i < P.finals.length), fFn i = azFaceEntry (P.finals[i]'hi) ((P.finals.take i |>.map List.length).sum))
    (hFTz : ∀ j, P.finals.length ≤ j → fFn j = 0) (hfoff : m.fOff = (azBuildOff P.finals 0).2)
    (kind arg mult aP aN tP tN gp gn : Nat) (hk1 : 9 ≤ kind) (hk2 : kind ≤ 15) (hm : Nat.beq mult 0 = false) (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    azStepDart9_15C fTbl (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.rfBase 6) (Nat.shiftLeft m.yBase 6) (Nat.shiftLeft m.eBase 6)
      kind arg mult (Nat.mul mult 1000000) aP aN tP tN gp gn cont =
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont := by
  unfold azStepDart9_15C; dsimp only; let fi := Nat.shiftRight arg 3; let j := Nat.land arg 7
  rw [azFTbl_entry_eq hrFT fi]
  have hne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false := fun _ _ h => az_beq_false_of_ne h
  have hkc : kind = 9 ∨ kind = 10 ∨ kind = 11 ∨ kind = 12 ∨ kind = 13 ∨ kind = 14 ∨ kind = 15 := by omega
  by_cases hlt : fi < P.finals.length
  · have hlen := azValidFinals_elem hvf hnv hnd hlt
    rw [hFT fi hlt, azFaceEntry_len _ _ hlen.1 hlen.2.1, azFaceEntry_off64 _ _ hlen.1 hlen.2.1 hlen.2.2.1]
    unfold azApplyRow; rw [hm]
    simp only [hne kind 0 (by omega), hne kind 1 (by omega), hne kind 2 (by omega), hne kind 3 (by omega),
      hne kind 4 (by omega), hne kind 5 (by omega), hne kind 6 (by omega), hne kind 7 (by omega), hne kind 8 (by omega),
      Nat.ble_eq.mpr hk1, Nat.ble_eq.mpr (show kind ≤ 18 by omega), Bool.and_self, Bool.false_eq_true, ↓reduceIte, azGetOpt_eq_getElem]
    rw [show P.finals[Nat.shiftRight arg 3]? = some (P.finals[fi]'hlt) from List.getElem?_eq_getElem hlt, hfoff, azBuildOff_getD P.finals 0 fi hlt, Nat.zero_add]
    simp only [az_listLenAux_eq_len, Nat.zero_add]
    cases hj : Nat.blt j (P.finals[fi]'hlt).length; · rfl
    · have hjlt : j < (P.finals[fi]'hlt).length := Nat.blt_eq.mp hj
      have hring := azFaceEntry_ring (P.finals[fi]'hlt) ((P.finals.take fi).map List.length).sum (Nat.land arg 7) hlen.1 hlen.2.1 hlen.2.2.1 hlen.2.2.2 hjlt
      have hv_eq := azFaceEntry_v (P.finals[fi]'hlt) ((P.finals.take fi).map List.length).sum (Nat.land arg 7) hlen.1 hlen.2.1 hlen.2.2.1 hlen.2.2.2 hjlt
      dsimp only at hring; simp only [List.map_take] at hring hv_eq ⊢
      simp only [↓reduceIte, azAddSlot, azSC, az_shl_add_mul3, az_shl_add_mul, az_eIdx64_eq]
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Nat.beq_refl, ↓reduceIte]; cases Nat.beq (P.finals[fi]'hlt).length 3 <;> simp [← Nat.mul_add, Nat.add_assoc]
      · simp only [Nat.beq_refl, hne 10 9 (by omega), hne 10 14 (by omega), hne 10 12 (by omega), hne 10 13 (by omega), hne 10 15 (by omega), Bool.false_eq_true, ↓reduceIte]; cases Nat.beq (P.finals[fi]'hlt).length 3 <;> rfl
      · simp only [Nat.beq_refl, hne 11 9 (by omega), hne 11 10 (by omega), hne 11 14 (by omega), hne 11 12 (by omega), hne 11 13 (by omega), hne 11 15 (by omega), Bool.false_eq_true, ↓reduceIte]; cases Nat.beq (P.finals[fi]'hlt).length 3 <;> rfl
      · simp only [Nat.beq_refl, hne 12 9 (by omega), hne 12 10 (by omega), hne 12 11 (by omega), hne 12 14 (by omega), Bool.false_eq_true, ↓reduceIte, hring.1, hring.2.1, hring.2.2]
        cases Nat.beq (P.finals[fi]'hlt).length 3; · rfl
        · dsimp only; simp only [↓reduceIte]; congr 1; simp only [Nat.add_eq, Nat.mul_eq]; omega
      · simp only [Nat.beq_refl, hne 13 9 (by omega), hne 13 10 (by omega), hne 13 11 (by omega), hne 13 12 (by omega), hne 13 14 (by omega), Bool.false_eq_true, ↓reduceIte, hring.1, hring.2.1, hring.2.2]
        cases Nat.beq (P.finals[fi]'hlt).length 3; · rfl
        · dsimp only; simp only [↓reduceIte]; congr 1; simp only [Nat.add_eq, Nat.mul_eq]; omega
      · simp only [Nat.beq_refl, hne 14 9 (by omega), hne 14 10 (by omega), hne 14 11 (by omega), hne 14 12 (by omega), hne 14 13 (by omega), Bool.false_eq_true, ↓reduceIte, hv_eq]; cases Nat.beq (P.finals[fi]'hlt).length 3 <;> simp [Nat.add_assoc]
      · simp only [Nat.beq_refl, hne 15 9 (by omega), hne 15 10 (by omega), hne 15 11 (by omega), hne 15 12 (by omega), hne 15 13 (by omega), hne 15 14 (by omega), Bool.false_eq_true, ↓reduceIte, hv_eq]; cases Nat.beq (P.finals[fi]'hlt).length 3 <;> simp [Nat.add_assoc]
  · rw [hFTz fi (Nat.le_of_not_lt hlt), show Nat.land 0 7 = 0 from rfl, show Nat.blt j 0 = false from rfl]
    unfold azApplyRow; rw [hm]
    simp only [hne kind 0 (by omega), hne kind 1 (by omega), hne kind 2 (by omega), hne kind 3 (by omega), hne kind 4 (by omega),
      hne kind 5 (by omega), hne kind 6 (by omega), hne kind 7 (by omega), hne kind 8 (by omega), Nat.ble_eq.mpr hk1,
      Nat.ble_eq.mpr (show kind ≤ 18 by omega), Bool.and_self, Bool.false_eq_true, ↓reduceIte, azGetOpt_eq_getElem,
      show P.finals[Nat.shiftRight arg 3]? = none from List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
private theorem az_k16_18_eq (P : PeelState) (m : AzMeta) (fFn : Nat → Nat) (fTbl : Nat)
    (hvf : azValidFinals P.nv P.finals = true) (hnv : P.nv ≤ 15) (hnd : (P.finals.map List.length).sum ≤ 186) (hrFT : PackedRep 64 fFn fTbl)
    (hFT : ∀ i (hi : i < P.finals.length), fFn i = azFaceEntry (P.finals[i]'hi) ((P.finals.take i |>.map List.length).sum))
    (hFTz : ∀ j, P.finals.length ≤ j → fFn j = 0) (hfoff : m.fOff = (azBuildOff P.finals 0).2)
    (kind arg mult aP aN tP tN gp gn : Nat) (hk1 : 16 ≤ kind) (hk2 : kind ≤ 18) (hm : Nat.beq mult 0 = false) (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    azStepDart16_18C fTbl (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.yBase 6) (Nat.shiftLeft m.eBase 6)
      kind arg mult (Nat.mul mult 1000000) aP aN tP tN gp gn cont =
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont := by
  unfold azStepDart16_18C; dsimp only; let fi := Nat.shiftRight arg 3; let j := Nat.land arg 7
  rw [azFTbl_entry_eq hrFT fi]
  have hne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false := fun _ _ h => az_beq_false_of_ne h
  have hkc : kind = 16 ∨ kind = 17 ∨ kind = 18 := by omega
  by_cases hlt : fi < P.finals.length
  · have hlen := azValidFinals_elem hvf hnv hnd hlt
    rw [hFT fi hlt, azFaceEntry_len _ _ hlen.1 hlen.2.1, azFaceEntry_off64 _ _ hlen.1 hlen.2.1 hlen.2.2.1]
    unfold azApplyRow; rw [hm]
    simp only [hne kind 0 (by omega), hne kind 1 (by omega), hne kind 2 (by omega), hne kind 3 (by omega),
      hne kind 4 (by omega), hne kind 5 (by omega), hne kind 6 (by omega), hne kind 7 (by omega), hne kind 8 (by omega),
      Nat.ble_eq.mpr (show 9 ≤ kind by omega), Nat.ble_eq.mpr hk2, Bool.and_self, Bool.false_eq_true, ↓reduceIte, azGetOpt_eq_getElem]
    rw [show P.finals[Nat.shiftRight arg 3]? = some (P.finals[fi]'hlt) from List.getElem?_eq_getElem hlt, hfoff, azBuildOff_getD P.finals 0 fi hlt, Nat.zero_add]
    simp only [az_listLenAux_eq_len, Nat.zero_add]
    cases hj : Nat.blt j (P.finals[fi]'hlt).length; · rfl
    · have hjlt : j < (P.finals[fi]'hlt).length := Nat.blt_eq.mp hj
      have hring := azFaceEntry_ring (P.finals[fi]'hlt) ((P.finals.take fi).map List.length).sum (Nat.land arg 7) hlen.1 hlen.2.1 hlen.2.2.1 hlen.2.2.2 hjlt
      dsimp only at hring; simp only [List.map_take] at hring ⊢
      simp only [↓reduceIte, azAddSlot, azSC, az_shl_add_mul3, az_shl_add_mul, az_eIdx64_eq]
      rcases hkc with rfl | rfl | rfl
      · simp only [Nat.beq_refl, hne 16 9 (by omega), hne 16 10 (by omega), hne 16 11 (by omega), hne 16 12 (by omega), hne 16 13 (by omega), hne 16 14 (by omega), hne 16 15 (by omega), Bool.false_eq_true, ↓reduceIte]
        cases Nat.beq (P.finals[fi]'hlt).length 4; · rfl
        · dsimp only; simp only [↓reduceIte]; congr 1; simp only [Nat.add_eq, Nat.mul_eq]; omega
      · simp only [Nat.beq_refl, hne 17 9 (by omega), hne 17 10 (by omega), hne 17 11 (by omega), hne 17 12 (by omega), hne 17 13 (by omega), hne 17 14 (by omega), hne 17 15 (by omega), hne 17 16 (by omega), Bool.false_eq_true, ↓reduceIte]
        cases Nat.beq (P.finals[fi]'hlt).length 4 <;> rfl
      · simp only [hne 18 9 (by omega), hne 18 10 (by omega), hne 18 11 (by omega), hne 18 12 (by omega), hne 18 13 (by omega), hne 18 14 (by omega), hne 18 15 (by omega), hne 18 16 (by omega), hne 18 17 (by omega), Bool.false_eq_true, ↓reduceIte, hring.1, hring.2.1, hring.2.2]
        cases Nat.blt 3 (P.finals[fi]'hlt).length; · rfl
        · dsimp only; simp only [↓reduceIte]; congr 1; simp only [Nat.add_eq, Nat.mul_eq]; omega
  · rw [hFTz fi (Nat.le_of_not_lt hlt), show Nat.land 0 7 = 0 from rfl, show Nat.blt j 0 = false from rfl]
    unfold azApplyRow; rw [hm]
    simp only [hne kind 0 (by omega), hne kind 1 (by omega), hne kind 2 (by omega), hne kind 3 (by omega), hne kind 4 (by omega),
      hne kind 5 (by omega), hne kind 6 (by omega), hne kind 7 (by omega), hne kind 8 (by omega), Nat.ble_eq.mpr (show 9 ≤ kind by omega),
      Nat.ble_eq.mpr hk2, Bool.and_self, Bool.false_eq_true, ↓reduceIte, azGetOpt_eq_getElem,
      show P.finals[Nat.shiftRight arg 3]? = none from List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
private theorem az_kgt18_closed_false (P : PeelState) (m : AzMeta) (hh : P.holes = []) (hnh : m.nh = 0)
    (kind arg mult aP aN tP tN gp gn : Nat) (hk : 18 < kind) (hm : Nat.beq mult 0 = false)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    azApplyRow P m kind arg mult aP aN tP tN gp gn cont = false := by
  unfold azApplyRow; rw [hm]
  have hne : ∀ n, n ≤ 18 → Nat.beq kind n = false := fun n hn => az_beq_false_of_ne (by omega)
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega), hne 4 (by omega),
    hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), hne 8 (by omega), az_ble_eq_false hk, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hh, hnh, azGetOpt, show Nat.blt 0 0 = false from rfl, Bool.false_and]
  cases Nat.beq kind 19 <;> cases Nat.beq kind 20 <;> cases Nat.beq kind 21 <;> cases Nat.beq kind 22 <;> rfl
private theorem az_header_decode_eq (st mb : Nat) :
    let sh := Nat.add 13 mb
    let hd := Nat.land st (Nat.sub (Nat.shiftLeft 1 sh) 1)
    Nat.land hd 31 = Nat.land st 31 ∧
    Nat.land (Nat.shiftRight hd 5) 255 = Nat.land (Nat.shiftRight st 5) 255 ∧
    Nat.land (Nat.shiftRight hd 13) (Nat.sub (Nat.shiftLeft 1 mb) 1) = Nat.land (Nat.shiftRight (Nat.shiftRight st 5) 8) (Nat.sub (Nat.shiftLeft 1 mb) 1) ∧
    Nat.shiftRight st sh = Nat.shiftRight (Nat.shiftRight (Nat.shiftRight st 5) 8) mb := by
  dsimp only
  have hd_mod : Nat.land st (Nat.sub (Nat.shiftLeft 1 (Nat.add 13 mb)) 1) = st % 2 ^ (13 + mb) := az_nat_land_mask_eq_mod st (13 + mb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd_mod, show (31 : Nat) = Nat.sub (Nat.shiftLeft 1 5) 1 from rfl, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod,
        show 2 ^ (13 + mb) = 2 ^ 5 * 2 ^ (8 + mb) by rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_mod]
  · rw [hd_mod, show (255 : Nat) = Nat.sub (Nat.shiftLeft 1 8) 1 from rfl, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod,
        az_shr_eq_div_pow, az_shr_eq_div_pow, show 2 ^ (13 + mb) = 2 ^ 5 * 2 ^ (8 + mb) by rw [← Nat.pow_add]; congr 1; omega,
        Nat.mod_mul_right_div_self, show 2 ^ (8 + mb) = 2 ^ 8 * 2 ^ mb by rw [Nat.pow_add], Nat.mod_mul_right_mod]
  · rw [hd_mod, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod, az_shr_eq_div_pow, az_shr_eq_div_pow, az_shr_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 2 ^ (13 + mb) = 2 ^ 13 * 2 ^ mb by rw [Nat.pow_add], Nat.mod_mul_right_div_self, Nat.mod_mod]
  · rw [azShr_add, azShr_add]; congr 1; change 13 + mb = 5 + (8 + mb); omega

theorem azRunStreamClosed_eq (P : PeelState) (m : AzMeta) (sF sT : Nat) (fD fC fT fTC fFn ct cq cr5 cr6 : Nat → Nat)
    (fM aC tM tC fTbl vcPack : Nat) (hh : P.holes = []) (hnh : m.nh = 0) (hnhv : m.nhv = 0) (hnf : m.nf = P.finals.length)
    (hfoff : m.fOff = (azBuildOff P.finals 0).2) (hvf : azValidFinals P.nv P.finals = true) (hnv : P.nv ≤ 15)
    (hnd : (P.finals.map List.length).sum ≤ 186) (hrF : PackedRep sF fD fM) (hrC : PackedRep 9 fC aC)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC) (hrFT : PackedRep 64 fFn fTbl)
    (hFT : ∀ i (hi : i < P.finals.length), fFn i = azFaceEntry (P.finals[i]'hi) ((P.finals.take i |>.map List.length).sum))
    (hFTz : ∀ j, P.finals.length ≤ j → fFn j = 0) (hfTbl0 : P.finals = [] → fTbl = 0)
    (hrVC : VCPackRep ct cq cr5 cr6 vcPack) (hvc : ∀ v, vCountFinals P v = ⟨ct v, cq v, cr5 v, cr6 v⟩)
    (hacc : ∀ (v mult aP aN tP tN gp gn : Nat) (hit : Bool) (k : Nat → Nat → Nat → Nat → Nat → Nat →
        Bool → Bool),
      let c := Nat.mul mult azSC
      let am := Nat.shiftLeft (fD v) (Nat.shiftLeft m.afBase 6); let rm := Nat.shiftLeft (fD v) (Nat.shiftLeft m.rfBase 6)
      azAccumFinalsV m 0 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k (Nat.add aP (Nat.mul c am)) aN (Nat.add tP (Nat.mul c (fC v))) tN gp gn (hit || Nat.blt 0 (fC v)) ∧
      azAccumFinalsV m 1 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k aP (Nat.add aN (Nat.mul c am)) tP (Nat.add tN (Nat.mul c (fC v))) gp gn (hit || Nat.blt 0 (fC v)) ∧
      azAccumFinalsV m 2 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k (Nat.add aP (Nat.mul c rm)) aN (Nat.add tP (Nat.mul c (fC v))) tN gp gn (hit || Nat.blt 0 (fC v)) ∧
      azAccumFinalsV m 3 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k aP (Nat.add aN (Nat.mul c rm)) tP (Nat.add tN (Nat.mul c (fC v))) gp gn (hit || Nat.blt 0 (fC v)) ∧
      azAccumFinalsV m 4 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k = k (Nat.add aP (Nat.mul c (fT v))) aN (Nat.add tP (Nat.mul c (fTC v))) tN gp gn (hit || Nat.blt 0 (fTC v)))
    (fuel D mb mMask : Nat) (hmMask : mMask = Nat.sub (Nat.shiftLeft 1 mb) 1) (stream : Nat) :
    azRunStreamClosed m.nf m.nv sF (Nat.sub (Nat.shiftLeft 1 sF) 1) sT (Nat.sub (Nat.shiftLeft 1 sT) 1) fM aC tM tC fTbl vcPack
      (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.rfBase 6) (Nat.shiftLeft m.yBase 6) (Nat.shiftLeft m.eBase 6) D (Nat.mul D azSC) m.ne mb mMask fuel stream =
      azRunStream fuel P m D mb mMask stream 0 0 0 0 0 0 := by
  suffices hall : ∀ stream aP aN tP tN gp gn,
      let sh := Nat.add 13 mb; let hm := Nat.sub (Nat.shiftLeft 1 sh) 1
      Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
        (fun st aP aN tP tN gp gn => Bool.casesOn (Nat.beq st 0) false (azFinishClosed D (Nat.mul D azSC) m.nf m.nv m.ne fTbl aP aN tP tN gp gn))
        (fun _ ih st aP aN tP tN gp gn =>
          Bool.casesOn (Nat.beq st 0)
            (let hd := Nat.land st hm; let kind := Nat.land hd 31; let arg := Nat.land (Nat.shiftRight hd 5) 255; let mult := Nat.land (Nat.shiftRight hd 13) mMask
             Bool.casesOn (Nat.beq mult 0)
               (let c := Nat.mul mult 1000000; let k := ih (Nat.shiftRight st sh)
                Bool.casesOn (Nat.ble 9 kind && Nat.ble kind 15)
                  (Bool.casesOn (Nat.ble 7 kind && Nat.ble kind 8)
                    (Bool.casesOn (Nat.ble 16 kind && Nat.ble kind 18)
                      (azStepVertC m.nf m.nv sF (Nat.sub (Nat.shiftLeft 1 sF) 1) sT (Nat.sub (Nat.shiftLeft 1 sT) 1) fTbl vcPack (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.rfBase 6) (Nat.shiftLeft m.yBase 6) fM aC tM tC kind arg mult c aP aN tP tN gp gn k)
                      (azStepDart16_18C fTbl (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.yBase 6) (Nat.shiftLeft m.eBase 6) kind arg mult c aP aN tP tN gp gn k))
                    (azStepFace78C m.nf fTbl (Nat.shiftLeft m.rfBase 6) kind arg mult c aP aN tP tN gp gn k))
                  (azStepDart9_15C fTbl (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.rfBase 6) (Nat.shiftLeft m.yBase 6) (Nat.shiftLeft m.eBase 6) kind arg mult c aP aN tP tN gp gn k))
               false)
            (azFinishClosed D (Nat.mul D azSC) m.nf m.nv m.ne fTbl aP aN tP tN gp gn))
        fuel stream aP aN tP tN gp gn =
      azRunStream fuel P m D mb mMask stream aP aN tP tN gp gn by
    unfold azRunStreamClosed; exact hall stream 0 0 0 0 0 0
  dsimp only
  have hFT' : ∀ i (hi : i < P.finals.length), fFn i = azFaceEntry (P.finals[i]'hi) (m.fOff.getD i 0) := fun i hi => by
    have hi' : i < m.fOff.length := by rw [hfoff, (azBuildOff_props P.finals 0).2]; exact hi
    rw [← azGetNat_eq_getD, hfoff, azBuildOff_getD P.finals 0 i hi, Nat.zero_add]; exact hFT i hi
  have hlens : ∀ i (hi : i < P.finals.length), Nat.land (Nat.shiftRight fTbl (i * 64)) 7 = (P.finals[i]'hi).length := fun i hi => by
    have h1 := azFTbl_entry_eq hrFT i; rw [show Nat.shiftLeft i 6 = i * 64 by change i <<< 6 = _; rw [Nat.shiftLeft_eq]] at h1
    have h2 := congrArg (Nat.land · 7) h1
    have hand : Nat.land (Nat.land (Nat.shiftRight fTbl (i * 64)) azMask64) 7 = Nat.land (Nat.shiftRight fTbl (i * 64)) 7 := by
      change ((fTbl >>> (i * 64)) &&& (2 ^ 64 - 1)) &&& (2 ^ 3 - 1) = (fTbl >>> (i * 64)) &&& (2 ^ 3 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 64 = 2 ^ 3 * 2 ^ 61 by rfl, Nat.mod_mul_right_mod]
    rw [hand, hFT i hi] at h2; have hlen := azValidFinals_elem hvf hnv hnd hi; rwa [azFaceEntry_len _ _ hlen.1 hlen.2.1] at h2
  have hbounds : ∀ i (hi : i < P.finals.length), 3 ≤ (P.finals[i]'hi).length ∧ (P.finals[i]'hi).length ≤ 6 := fun i hi =>
    let e := azValidFinals_elem hvf hnv hnd hi; ⟨e.1, e.2.1⟩
  have hbD_eq : ∀ (hpos : 0 < P.finals.length),
      let fl := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft (Nat.sub P.finals.length 1) 6)) azMask64
      Nat.add (Nat.land (Nat.shiftRight fl 3) 16383) (Nat.shiftLeft (Nat.land fl 7) 6) = (P.finals.map List.length).sum * 64 := by
    intro hpos; dsimp only; let i := P.finals.length - 1; have hi : i < P.finals.length := by omega
    rw [show P.finals.length.sub 1 = i from rfl, azFTbl_entry_eq hrFT i, hFT i hi]; have he := azValidFinals_elem hvf hnv hnd hi
    rw [azFaceEntry_off64 _ _ he.1 he.2.1 he.2.2.1, azFaceEntry_len _ _ he.1 he.2.1]
    have hsplit : ((P.finals.take i).map List.length).sum + (P.finals[i]'hi).length = (P.finals.map List.length).sum := by
      have hdrop : P.finals.drop i = [P.finals[i]'hi] := by rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]
      have happ : P.finals = P.finals.take i ++ [P.finals[i]'hi] := by rw [← hdrop, List.take_append_drop]
      conv => rhs; rw [happ]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    change (((P.finals.take i).map List.length).sum <<< 6) + ((P.finals[i]'hi).length <<< 6) = _
    simp only [Nat.shiftLeft_eq]; omega
  have hfin : ∀ aP aN tP tN gp gn, azFinishClosed D (Nat.mul D azSC) m.nf m.nv m.ne fTbl aP aN tP tN gp gn = azFinish P m D aP aN tP tN gp gn :=
    fun aP aN tP tN gp gn => azFinishClosed_eq P m D fTbl aP aN tP tN gp gn hnh hnhv hnf hlens hbounds hfTbl0 hbD_eq
  let baseFn := fun (st aP aN tP tN gp gn : Nat) => Bool.rec (motive := fun _ => Bool) false (azFinishClosed D (Nat.mul D azSC) m.nf m.nv m.ne fTbl aP aN tP tN gp gn) (Nat.beq st 0)
  let stepFn := fun (ih : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (st aP aN tP tN gp gn : Nat) =>
    Bool.rec (motive := fun _ => Bool) (let hd := Nat.land st (Nat.sub (Nat.shiftLeft 1 (Nat.add 13 mb)) 1); let kind := Nat.land hd 31; let arg := Nat.land (Nat.shiftRight hd 5) 255; let mult := Nat.land (Nat.shiftRight hd 13) mMask
      Bool.rec (motive := fun _ => Bool) (let c := Nat.mul mult 1000000; let k := ih (Nat.shiftRight st (Nat.add 13 mb))
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
          (azStepVertC m.nf m.nv sF (Nat.sub (Nat.shiftLeft 1 sF) 1) sT (Nat.sub (Nat.shiftLeft 1 sT) 1) fTbl vcPack (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.rfBase 6) (Nat.shiftLeft m.yBase 6) fM aC tM tC kind arg mult c aP aN tP tN gp gn k)
          (azStepDart16_18C fTbl (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.yBase 6) (Nat.shiftLeft m.eBase 6) kind arg mult c aP aN tP tN gp gn k) (Nat.ble 16 kind && Nat.ble kind 18))
          (azStepFace78C m.nf fTbl (Nat.shiftLeft m.rfBase 6) kind arg mult c aP aN tP tN gp gn k) (Nat.ble 7 kind && Nat.ble kind 8))
          (azStepDart9_15C fTbl (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.rfBase 6) (Nat.shiftLeft m.yBase 6) (Nat.shiftLeft m.eBase 6) kind arg mult c aP aN tP tN gp gn k) (Nat.ble 9 kind && Nat.ble kind 15)) false (Nat.beq mult 0))
      (azFinishClosed D (Nat.mul D azSC) m.nf m.nv m.ne fTbl aP aN tP tN gp gn) (Nat.beq st 0)
  change ∀ stream aP aN tP tN gp gn, Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) baseFn (fun _ ih => stepFn ih) fuel stream aP aN tP tN gp gn = _
  induction fuel with
  | zero =>
    intro stream aP aN tP tN gp gn; unfold azRunStream
    cases hs : Nat.beq stream 0
    · change Bool.rec false _ (Nat.beq stream 0) = if false = true then _ else false; rw [hs]; rfl
    · change Bool.rec false _ (Nat.beq stream 0) = if true = true then _ else false; rw [hs]; exact hfin ..
  | succ fuel ih =>
    intro stream aP aN tP tN gp gn
    have hrec_eq : Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) baseFn (fun _ ih => stepFn ih) fuel (Nat.shiftRight stream (Nat.add 13 mb)) =
        fun aP' aN' tP' tN' gp' gn' => azRunStream fuel P m D mb mMask (Nat.shiftRight stream (Nat.add 13 mb)) aP' aN' tP' tN' gp' gn' :=
      funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => ih ..
    change stepFn (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) baseFn (fun _ ih => stepFn ih) fuel) stream aP aN tP tN gp gn = _
    dsimp only [stepFn]; unfold azRunStream; cases hs : Nat.beq stream 0 with
    | true => exact hfin ..
    | false =>
      have hdec := az_header_decode_eq stream mb
      dsimp only at hdec ⊢; rw [hrec_eq, hmMask, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2]
      generalize Nat.land stream 31 = kind; generalize Nat.land (Nat.shiftRight stream 5) 255 = arg
      generalize Nat.land (Nat.shiftRight (Nat.shiftRight stream 5) 8) (Nat.sub (Nat.shiftLeft 1 mb) 1) = mult
      generalize Nat.shiftRight (Nat.shiftRight (Nat.shiftRight stream 5) 8) mb = s3
      let cont := fun aP' aN' tP' tN' gp' gn' => azRunStream fuel P m D mb (Nat.sub (Nat.shiftLeft 1 mb) 1) s3 aP' aN' tP' tN' gp' gn'
      cases hm : Nat.beq mult 0 with | true => unfold azApplyRow; rw [hm]; rfl | false =>
        by_cases h915 : 9 ≤ kind ∧ kind ≤ 15
        · simp only [Nat.ble_eq.mpr h915.1, Nat.ble_eq.mpr h915.2, Bool.and_self]
          exact az_k9_15_eq P m fFn fTbl hvf hnv hnd hrFT hFT hFTz hfoff kind arg mult aP aN tP tN gp gn h915.1 h915.2 hm cont
        · have hb915 : (Nat.ble 9 kind && Nat.ble kind 15) = false := by cases h : (Nat.ble 9 kind && Nat.ble kind 15); rfl; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact absurd h h915
          simp only [hb915]
          by_cases h78 : 7 ≤ kind ∧ kind ≤ 8
          · simp only [Nat.ble_eq.mpr h78.1, Nat.ble_eq.mpr h78.2, Bool.and_self]
            exact az_k7_8_eq P m fFn fTbl hvf hnv hnd hrFT hFT hfoff hnf kind arg mult aP aN tP tN gp gn (by omega) hm cont
          · have hb78 : (Nat.ble 7 kind && Nat.ble kind 8) = false := by cases h : (Nat.ble 7 kind && Nat.ble kind 8); rfl; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact absurd h h78
            simp only [hb78]
            by_cases h1618 : 16 ≤ kind ∧ kind ≤ 18
            · simp only [Nat.ble_eq.mpr h1618.1, Nat.ble_eq.mpr h1618.2, Bool.and_self]
              exact az_k16_18_eq P m fFn fTbl hvf hnv hnd hrFT hFT hFTz hfoff kind arg mult aP aN tP tN gp gn h1618.1 h1618.2 hm cont
            · have hb1618 : (Nat.ble 16 kind && Nat.ble kind 18) = false := by cases h : (Nat.ble 16 kind && Nat.ble kind 18); rfl; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact absurd h h1618
              simp only [hb1618]
              by_cases h06 : kind ≤ 6
              · exact azStepVertC_eq P m sF sT fD fC fT fTC fFn ct cq cr5 cr6 fM aC tM tC fTbl vcPack hh hnf hfoff hvf hnv hnd hrF hrC hrT hrTC hrFT hFT' hrVC hvc hacc kind arg mult aP aN tP tN gp gn h06 hm cont
              · unfold azStepVertC
                rw [az_ble_eq_false (show 3 < kind by omega), az_ble_eq_false (show 6 < kind by omega), Bool.false_and]
                exact (az_kgt18_closed_false P m hh hnh kind arg mult aP aN tP tN gp gn (by omega) hm cont).symm

/-- Soundness of the closed-only fast checker (`P.holes = []`). -/
theorem pruneAzimTauS7AClosed_imp {maxFace : Nat} {P : PeelState} {D mb stream : Nat}
    (hh : P.holes = []) (hD : 0 < D) (hmb1 : 0 < mb) (hmb2 : mb ≤ 32)
    (hv : azValidState P = true)
    (h : pruneAzimTauS7AClosed maxFace P D mb stream = true) :
    azRunStream 1024 P (azBuildMeta maxFace P) D mb (Nat.sub (Nat.shiftLeft 1 mb) 1) stream 0 0 0 0 0 0 = true := by
  simp only [azValidState, Bool.and_eq_true, Nat.ble_eq, az_listLenAux_eq_len, Nat.zero_add] at hv
  obtain ⟨⟨⟨⟨⟨_, hnv_le⟩, hnf_le⟩, _⟩, hvf⟩, _⟩ := hv
  have hfin_bd : (P.finals.map List.length).sum ≤ 186 := by
    have haux : ∀ fs, azValidFinals P.nv fs = true → (fs.map List.length).sum ≤ fs.length * 6 := fun fs => by
      induction fs with | nil => intro _; simp | cons f rest ih =>
        intro hvf'; cases f with | nil => cases hvf' | cons x xs =>
          simp only [azValidFinals, Bool.and_eq_true, Nat.ble_eq, az_listLenAux_eq_len, Nat.zero_add, List.length_cons, List.map_cons, List.sum_cons] at hvf' ⊢; have := ih hvf'.2; omega
    have := haux P.finals hvf; omega
  obtain ⟨fFn, ct, cq, cr5, cr6, hs_nf, hs_nd, _, hrFT, _, hFT, hFTz, hrVC, hvc⟩ :=
    azScanFinalsC_spec P.nv P.finals 0 0 0 0 0 hvf hnv_le (by omega) (by omega) (fun _ => 0) (packedRep_zero 64) (fun _ _ => rfl)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ⟨fun _ => Nat.zero_le 255, packedRep_ext (packedRep_zero 32) fun _ => by simp⟩ (fun _ => Nat.zero_le _)
  simp only [Nat.zero_add] at hs_nf hs_nd hFT hFTz hvc
  let m := azBuildMeta maxFace P
  have hm_nf : m.nf = P.finals.length := by simp [m, azBuildMeta, az_listLenAux_eq_len]
  have hm_nh : m.nh = 0 := by simp [m, azBuildMeta, hh, listLenAux]
  have hm_nd : m.nd = (P.finals.map List.length).sum := by simp [m, azBuildMeta, (azBuildOff_props P.finals 0).1]
  have hm_nhv : m.nhv = 0 := by simp [m, azBuildMeta, hh, azBuildOff]
  have hm_foff : m.fOff = (azBuildOff P.finals 0).2 := rfl
  have hm_y : m.yBase = m.nf := by simp only [m, azBuildMeta, hh, listLenAux, az_nadd_zero]
  have hm_e : m.eBase = Nat.add m.nf m.nv := by simp only [m, azBuildMeta, hh, listLenAux, az_nadd_zero]
  have hm_af : m.afBase = Nat.add (Nat.add m.nf m.nv) m.ne := by simp only [m, azBuildMeta, hh, listLenAux, az_nadd_zero]
  have hm_rf : m.rfBase = Nat.add m.afBase m.nd := rfl
  let sF := Nat.shiftLeft m.nd 6; let sT := Nat.shiftLeft m.nf 6
  have hsF : sF = (P.finals.map List.length).sum * 64 := by change m.nd <<< 6 = _; rw [Nat.shiftLeft_eq, hm_nd]
  have hsT : sT = P.finals.length * 64 := by change m.nf <<< 6 = _; rw [Nat.shiftLeft_eq, hm_nf]
  obtain ⟨gD, gC, gT, gTC, hrF, hrC, hrT, hrTC, hfk⟩ :=
    azPackMasksC_spec P.nv sF sT P.finals 0 0 hvf hnv_le (by rw [hsF]; omega) (by rw [hsT]; omega)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0 0 0 0 0
      (packedRep_zero sF) (packedRep_zero 9) (packedRep_zero sT) (packedRep_zero 9)
      (fun _ => Nat.two_pow_pos 0) (fun _ => Nat.two_pow_pos 0)
      (fun _ => Nat.le_refl 0) (by omega) (fun _ => Nat.le_refl 0) (by omega)
  simp only [Nat.zero_add] at hrF hrC hrT hrTC
  unfold pruneAzimTauS7AClosed at h
  rw [azScanFinalsU_eq P.finals 0 0 0 0 0, azPackMasksU_eq] at h
  dsimp only at h; rw [hs_nf, hs_nd] at h
  have hm_ne : m.ne = (P.nv.mul (P.nv.sub 1)).div 2 := rfl
  have hm_nv : m.nv = P.nv := rfl
  rw [show ((((P.finals.length.add P.nv).add ((P.nv.mul (P.nv.sub 1)).div 2)).add (P.finals.map List.length).sum).shiftLeft 6) = m.rfBase.shiftLeft 6 by rw [← hm_nf, ← hm_nv, show (m.nv.mul (m.nv.sub 1)).div 2 = m.ne from hm_ne.symm, ← hm_nd, ← hm_af, ← hm_rf],
      show (((P.finals.length.add P.nv).add ((P.nv.mul (P.nv.sub 1)).div 2)).shiftLeft 6) = m.afBase.shiftLeft 6 by rw [← hm_nf, ← hm_nv, show (m.nv.mul (m.nv.sub 1)).div 2 = m.ne from hm_ne.symm, ← hm_af],
      show ((P.finals.length.add P.nv).shiftLeft 6) = m.eBase.shiftLeft 6 by rw [← hm_nf, ← hm_nv, ← hm_e],
      show P.finals.length.shiftLeft 6 = m.yBase.shiftLeft 6 by rw [← hm_nf, ← hm_y],
      show P.finals.length = m.nf from hm_nf.symm, show P.nv = m.nv from hm_nv.symm,
      show (P.finals.map List.length).sum = m.nd from hm_nd.symm,
      show (m.nv.mul (m.nv.sub 1)).div 2 = m.ne from hm_ne.symm] at h
  let pm := azPackMasksC sF sT P.finals 0 0 0 0 0 0
  let sf := azScanFinalsC P.finals 0 0 0 0 0
  have hstep : azRunStreamClosed m.nf m.nv sF (Nat.sub (Nat.shiftLeft 1 sF) 1) sT (Nat.sub (Nat.shiftLeft 1 sT) 1) pm.1 pm.2.1 pm.2.2.1 pm.2.2.2 sf.2.2.2.1 sf.2.2.2.2
      (Nat.shiftLeft m.afBase 6) (Nat.shiftLeft m.rfBase 6) (Nat.shiftLeft m.yBase 6) (Nat.shiftLeft m.eBase 6) D (Nat.mul D azSC) m.ne mb (Nat.sub (Nat.shiftLeft 1 mb) 1) 1024 stream =
      azRunStream 1024 P m D mb (Nat.sub (Nat.shiftLeft 1 mb) 1) stream 0 0 0 0 0 0 :=
    azRunStreamClosed_eq P m sF sT gD gC gT gTC fFn ct cq cr5 cr6 pm.1 pm.2.1 pm.2.2.1 pm.2.2.2 sf.2.2.2.1 sf.2.2.2.2
      hh hm_nh hm_nhv hm_nf hm_foff hvf hnv_le hfin_bd hrF hrC hrT hrTC hrFT hFT hFTz (fun hnil => by simp [hnil, sf, azScanFinalsC]) hrVC (fun v => (hvc v).symm)
      (fun v mult aP aN tP tN gp gn hit k => by
        have fk := hfk m v mult aP aN tP tN gp gn hit k; rw [← hm_foff] at fk
        have hm_shl : ∀ (b x : Nat), Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) x) (Nat.shiftLeft b 6) = Nat.mul (Nat.mul mult azSC) (Nat.shiftLeft x (Nat.shiftLeft b 6)) := fun b x => by
          change (mult * azSC * x) <<< (b <<< 6) = mult * azSC * (x <<< (b <<< 6)); simp only [Nat.shiftLeft_eq, Nat.mul_assoc]
        simpa only [hm_shl] using fk)
      1024 D mb (Nat.sub (Nat.shiftLeft 1 mb) 1) rfl stream
  dsimp only [sF, sT, pm, sf] at hstep
  rw [hm_y] at h hstep; rw [← hstep]; exact h

/-- Exact kernel equivalence: `pruneAzimTauS7AFast = true → pruneAzimTauS7A = true`. -/
theorem pruneAzimTauS7AFast_imp {maxFace : Nat} {P : PeelState} {payload : Nat}
    (h : pruneAzimTauS7AFast maxFace P payload = true) :
    pruneAzimTauS7A maxFace P payload = true := by
  unfold pruneAzimTauS7AFast at h
  unfold pruneAzimTauS7A
  dsimp only at h ⊢
  let cond := Nat.blt 0 (Nat.land payload 4294967295) &&
    Nat.blt 0 (Nat.land (Nat.shiftRight payload 32) 63) &&
    Nat.ble (Nat.land (Nat.shiftRight payload 32) 63) 32 &&
    azValidState P
  cases hc : cond with
  | false =>
    change Bool.rec false _ cond = true at h
    rw [hc] at h; cases h
  | true =>
    change Bool.rec false _ cond = true at h
    change (if cond = true then _ else false) = true
    rw [hc] at h ⊢
    simp only [cond, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨hD, hmb1⟩, hmb2⟩, hv⟩ := hc
    cases hh : P.holes with
    | nil =>
      rw [hh] at h
      exact pruneAzimTauS7AClosed_imp hh hD hmb1 hmb2 hv h
    | cons _ _ =>
      rw [hh] at h
      simp only [azValidState, Bool.and_eq_true, Nat.ble_eq, az_listLenAux_eq_len, Nat.zero_add] at hv
      obtain ⟨⟨⟨⟨⟨_, _⟩, hnf_le⟩, hnh_le⟩, hvf⟩, hvh⟩ := hv
      rw [← hh] at h
      have hnd_eq : (azBuildMeta maxFace P).nd = (P.finals.map List.length).sum := by simp [azBuildMeta, (azBuildOff_props P.finals 0).1]
      have hnhv_eq : (azBuildMeta maxFace P).nhv = (P.holes.map List.length).sum := by simp [azBuildMeta, (azBuildOff_props P.holes 0).1]
      have hnf_eq : (azBuildMeta maxFace P).nf = P.finals.length := by simp [azBuildMeta, az_listLenAux_eq_len]
      have hnh_eq : (azBuildMeta maxFace P).nh = P.holes.length := by simp [azBuildMeta, az_listLenAux_eq_len]
      have hfin_bd : (P.finals.map List.length).sum ≤ 186 := by
        have haux : ∀ fs, azValidFinals P.nv fs = true → (fs.map List.length).sum ≤ fs.length * 6 := fun fs => by
          induction fs with | nil => intro _; simp | cons f rest ih =>
            intro hvf'; cases f with | nil => cases hvf' | cons x xs =>
              simp only [azValidFinals, Bool.and_eq_true, Nat.ble_eq, az_listLenAux_eq_len, Nat.zero_add, List.length_cons, List.map_cons, List.sum_cons] at hvf' ⊢; have := ih hvf'.2; omega
        have := haux P.finals hvf; omega
      have hhol_bd : (P.holes.map List.length).sum ≤ 225 := by
        have haux : ∀ hs, azValidHoles P.nv hs = true → (hs.map List.length).sum ≤ hs.length * 15 := fun hs => by
          induction hs with | nil => intro _; simp | cons h0 rest ih =>
            intro hvh'; simp only [azValidHoles, Bool.and_eq_true, Nat.ble_eq, az_listLenAux_eq_len, Nat.zero_add, List.map_cons, List.sum_cons, List.length_cons] at hvh' ⊢; have := ih hvh'.2; omega
        have := haux P.holes hvh; omega
      let m := azBuildMeta maxFace P; let sF := Nat.shiftLeft m.nd 6; let sH := Nat.shiftLeft m.nhv 6
      let sT := Nat.shiftLeft (Nat.add m.nf m.nh) 6; let sTF := Nat.shiftLeft m.nf 6
      have hsF : sF = (P.finals.map List.length).sum * 64 := by dsimp only [sF, m]; change m.nd <<< 6 = _; rw [Nat.shiftLeft_eq, hnd_eq]
      have hsH : sH = (P.holes.map List.length).sum * 64 := by dsimp only [sH, m]; change m.nhv <<< 6 = _; rw [Nat.shiftLeft_eq, hnhv_eq]
      have hsT : sT = (P.finals.length + P.holes.length) * 64 := by dsimp only [sT, m]; change (m.nf + m.nh) <<< 6 = _; rw [Nat.shiftLeft_eq, hnf_eq, hnh_eq]
      have hsTF : sTF = P.finals.length * 64 := by
        dsimp only [sTF, m]; change m.nf <<< 6 = _; rw [Nat.shiftLeft_eq, hnf_eq]
      obtain ⟨gD, gC, gT, gTC, gR, gRC, gQ, gQC, fM, aC1, tM1, tC1, triM, triC, tqM, tqC,
        hpf_eq, hrF, hrC1, hCb1, hrT1, hrTC1, hTb1, hTCb1, hrR, hrRC, hrQ, hrQC, hfk⟩ :=
        azPackFinals_spec m sF sT sTF P.finals m.fOff 0 0 rfl
          (by rw [hsF]; omega) (by rw [hsT]; omega) (by rw [hsTF]; omega)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          0 0 0 0 0 0 0 0 0 0
          (packedRep_zero sF) (packedRep_zero 9) (packedRep_zero sT) (packedRep_zero 9)
          (packedRep_zero sTF) (packedRep_zero 9) (packedRep_zero sTF) (packedRep_zero 9)
          (fun _ => Nat.two_pow_pos 0) (fun _ => Nat.two_pow_pos 0) (fun _ => Nat.two_pow_pos 0) (fun _ => Nat.two_pow_pos 0)
          (fun _ => Nat.le_refl 0) (by omega)
          (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) (by omega) _
      obtain ⟨gH, gHC, gHT, gHTC, hM, aC, tM, tC, hph_eq, hrH, hrC, hrT, hrTC, hhk⟩ :=
        azPackHoles_spec m m.nf sH sT rfl P.holes m.hOff 0 0 rfl
          (by rw [hsH]; omega) (by rw [hsT, hnf_eq]; omega)
          (fun _ => 0) (fun v => 0 + gC v) (fun v => 0 + gT v) (fun v => 0 + gTC v)
          0 aC1 tM1 tC1 (0 + (P.finals.map List.length).sum) (0 + P.finals.length)
          (packedRep_zero sH) hrC1 hrT1 hrTC1
          (fun _ => Nat.two_pow_pos 0) (by rw [hnf_eq]; simpa using hTb1)
          hCb1 (by omega) hTCb1 (by omega) _
      simp only [Nat.zero_add] at hrF hrH hrC hrT hrTC hrR hrRC hrQ hrQC
      unfold pruneAzimTauS7AOpen at h; dsimp only at h; rw [hpf_eq, hph_eq] at h
      rw [azRunStreamFast_eq P m sF sH sT sTF
        gD gH (fun v => gC v + gHC v) (fun v => gT v + gHT v) (fun v => gTC v + gHTC v)
        gR gRC gQ gQC fM hM aC tM tC triM triC tqM tqC
        hrF hrH hrC hrT hrTC hrR hrRC hrQ hrQC _] at h
      · rw [hh] at h; simpa only [↓reduceIte] using h
      · intro v mult aP aN tP tN gp gn hit k
        have hcomb_2 : ∀ (b1 b2 x y z : Nat),
            Nat.add (Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) y) (Nat.shiftLeft b1 6)))
              (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) z) (Nat.shiftLeft b2 6)) =
            Nat.add x (Nat.mul (Nat.mul mult azSC) (Nat.add (Nat.shiftLeft y (Nat.shiftLeft b1 6)) (Nat.shiftLeft z (Nat.shiftLeft b2 6)))) := fun b1 b2 x y z => by
          change x + (mult * azSC * y) <<< (b1 <<< 6) + (mult * azSC * z) <<< (b2 <<< 6) = x + mult * azSC * (y <<< (b1 <<< 6) + z <<< (b2 <<< 6))
          simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        have hcomb_c : ∀ (x y z : Nat),
            Nat.add (Nat.add x (Nat.mul (Nat.mul mult azSC) y)) (Nat.mul (Nat.mul mult azSC) z) =
            Nat.add x (Nat.mul (Nat.mul mult azSC) (y + z)) := fun x y z => by
          change x + mult * azSC * y + mult * azSC * z = x + mult * azSC * (y + z); rw [Nat.mul_add, Nat.add_assoc]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [(hfk v mult aP aN tP tN gp gn hit _).1, (hhk v mult _ aN _ tN gp gn _ k).1, hcomb_2, hcomb_c, az_nat_blt_add_eq]; rfl
        · rw [(hfk v mult aP aN tP tN gp gn hit _).2.1, (hhk v mult aP _ tP _ gp gn _ k).2.1, hcomb_2, hcomb_c, az_nat_blt_add_eq]; rfl
        · rw [(hfk v mult aP aN tP tN gp gn hit _).2.2.1, (hhk v mult _ aN _ tN gp gn _ k).2.2.1, hcomb_2, hcomb_c, az_nat_blt_add_eq]; rfl
        · rw [(hfk v mult aP aN tP tN gp gn hit _).2.2.2.1, (hhk v mult aP _ tP _ gp gn _ k).2.2.2.1, hcomb_2, hcomb_c, az_nat_blt_add_eq]; rfl
        · rw [(hfk v mult aP aN tP tN gp gn hit _).2.2.2.2.1, (hhk v mult _ aN _ tN gp gn _ k).2.2.2.2, hcomb_c, hcomb_c, az_nat_blt_add_eq]; rfl
        · exact (hfk v mult aP aN tP tN gp gn hit k).2.2.2.2.2.1
        · exact (hfk v mult aP aN tP tN gp gn hit k).2.2.2.2.2.2

end Kepler.Graphs.StaticCert
