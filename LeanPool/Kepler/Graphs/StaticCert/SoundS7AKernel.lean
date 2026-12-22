/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib Soundness Equivalence Between `CheckerS7AKernel` and `CheckerS7ASpec`
  (`Kepler.Graphs.StaticCert.SoundS7AKernel`).

  Run-time equivalence & soundness bridges between `CheckerS7AKernel` and `CheckerS7ASpec`
  (`runSplitS7AFast_imp` and fast-pruning theorems; top-level `checkPackedStaticDagS7AK_imp` in `SoundS7A.lean`).
  with ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7A
public import LeanPool.Kepler.Graphs.StaticCert.SoundS7Kernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Bit-Extraction & Scan Equivalences -/

theorem getVCGmp_bit_eq (vc v : Nat) :
    let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
    (⟨Nat.land x 15, Nat.land (Nat.shiftRight x 4) 15,
      Nat.land (Nat.shiftRight x 8) 15, Nat.shiftRight x 12⟩ : VCountP) = getVCGmp vc v := by
  dsimp only
  have hx : Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535 = Nat.mod (Nat.div vc (pow16v v)) 65536 := by
    rw [pow16v_eq_shift, shiftRight_eq_div_shift, land_65535_eq_mod65536]
  rw [hx]
  unfold getVCGmp
  rw [land_15_eq_mod16, land_15_eq_mod16, land_15_eq_mod16,
    shiftRight_eq_div_shift, shiftRight_eq_div_shift, shiftRight_eq_div_shift]
  rfl

private theorem permBitsGetK_eq_spec (b v : Nat) : permBitsGetK b v = permBitsGet b v := by
  unfold permBitsGetK permBitsGet
  rw [pow4v_eq_shift, shiftRight_eq_div_shift, land_15_eq_mod16]

theorem noListContainsBothK_eq (u v : Nat) (ls : List (List Nat)) :
    noListContainsBothK u v ls = noListContainsBoth u v ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change Bool.casesOn (natContainsK u l) (noListContainsBothK u v ls)
      (Bool.casesOn (natContainsK v l) (noListContainsBothK u v ls) false) =
      if (natContains u l && natContains v l) = true then false else noListContainsBoth u v ls
    rw [natContainsK_eq, natContainsK_eq, ih]
    cases natContains u l <;> cases natContains v l <;> rfl

theorem scanFinalsGmpAdjAuxK_eq (vcl : Nat) (fs : List (List Nat)) (fsq acc adj : Nat) :
    scanFinalsGmpAdjAuxK vcl fs fsq acc adj = scanFinalsGmpAdjAux vcl fs fsq acc adj := by
  have hbor : ∀ (b1 b2 : Bool), Bool.rec b2 true b1 = (b1 || b2) := fun b1 b2 => by
    cases b1 <;> cases b2 <;> rfl
  induction fs generalizing fsq acc adj with
  | nil => rfl
  | cons f fs ih =>
    match f with
    | [a, b, c] =>
      refine (ih _ _ _).trans ?_; change scanFinalsGmpAdjAux vcl fs _ _ _ = scanFinalsGmpAdjAux vcl fs _ _ _
      rw [pow16v_eq_shift a, pow16v_eq_shift b, pow16v_eq_shift c, pow2_16_eq_shift a, pow2_16_eq_shift b, pow2_16_eq_shift c]
      congr 1; simp only [hbor, Bool.or_assoc, bool_rec_eq_ite]
    | [a, b, c, d] =>
      refine (ih _ _ _).trans ?_; change scanFinalsGmpAdjAux vcl fs _ _ _ = scanFinalsGmpAdjAux vcl fs _ _ _
      rw [pow16v_eq_shift a, pow16v_eq_shift b, pow16v_eq_shift c, pow16v_eq_shift d,
        pow2_16_eq_shift a, pow2_16_eq_shift b, pow2_16_eq_shift c, pow2_16_eq_shift d, shiftLeft_eq_mul_shift]
      congr 1; · (have hm : ∀ x, Nat.mul x (Nat.shiftLeft 1 4) = 16 * x := fun x => Nat.mul_comm x 16; rw [hm]; congr 1; simp only [Nat.add_eq]; omega)
      · simp only [hbor, Bool.or_assoc, bool_rec_eq_ite]
    | [a, b, c, d, e] =>
      refine (ih _ _ _).trans ?_; change scanFinalsGmpAdjAux vcl fs _ _ _ = scanFinalsGmpAdjAux vcl fs _ _ _
      rw [pow16v_eq_shift a, pow16v_eq_shift b, pow16v_eq_shift c, pow16v_eq_shift d, pow16v_eq_shift e,
        pow2_16_eq_shift a, pow2_16_eq_shift b, pow2_16_eq_shift c, pow2_16_eq_shift d, pow2_16_eq_shift e, shiftLeft_eq_mul_shift]
      congr 1; · (have hm : ∀ x, Nat.mul x (Nat.shiftLeft 1 8) = 256 * x := fun x => Nat.mul_comm x 256; rw [hm]; congr 1; simp only [Nat.add_eq]; omega)
      · simp only [hbor, Bool.or_assoc, bool_rec_eq_ite]
    | [a, b, c, d, e, g] =>
      refine (ih _ _ _).trans ?_; change scanFinalsGmpAdjAux vcl fs _ _ _ = scanFinalsGmpAdjAux vcl fs _ _ _
      rw [pow16v_eq_shift a, pow16v_eq_shift b, pow16v_eq_shift c, pow16v_eq_shift d, pow16v_eq_shift e, pow16v_eq_shift g,
        pow2_16_eq_shift a, pow2_16_eq_shift b, pow2_16_eq_shift c, pow2_16_eq_shift d, pow2_16_eq_shift e, pow2_16_eq_shift g, shiftLeft_eq_mul_shift]
      congr 1; · (have hm : ∀ x, Nat.mul x (Nat.shiftLeft 1 12) = 4096 * x := fun x => Nat.mul_comm x 4096; rw [hm]; congr 1; simp only [Nat.add_eq]; omega)
      · simp only [hbor, Bool.or_assoc, bool_rec_eq_ite]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      refine (ih _ _ _).trans ?_; change scanFinalsGmpAdjAux vcl fs _ _ _ = scanFinalsGmpAdjAux vcl fs _ _ _; rw [listLenK_eq, squanderFaceFastK_eq]; rfl

theorem scanFinalsGmpAdjK_eq (vcl : Nat) (fs : List (List Nat)) :
    scanFinalsGmpAdjK vcl fs = scanFinalsGmpAdj vcl fs := by
  unfold scanFinalsGmpAdjK scanFinalsGmpAdj
  cases Nat.ble 16 vcl
  · exact scanFinalsGmpAdjAuxK_eq vcl fs 0 0 0
  · simp only [↓reduceIte, scanFinalsGmpK_eq]

theorem scanHole1GmpK_eq (vs : List Nat) (acc : Nat) :
    scanHole1GmpK vs acc = scanHole1Gmp vs acc := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v vs ih =>
    refine (ih _).trans ?_
    change scanHole1Gmp vs _ = scanHole1Gmp vs _
    rw [pow4v_eq_shift v]; rfl

theorem scanHolesGmpK_eq (hs : List (List Nat)) (acc : Nat) :
    scanHolesGmpK hs acc = scanHolesGmp hs acc := by
  induction hs generalizing acc with
  | nil => rfl
  | cons h hs ih =>
    match h with
    | [a, b, c] => refine (ih _).trans ?_; change scanHolesGmp hs _ = scanHolesGmp hs _; rw [pow4v_eq_shift a, pow4v_eq_shift b, pow4v_eq_shift c]; rfl
    | [a, b, c, d] => refine (ih _).trans ?_; change scanHolesGmp hs _ = scanHolesGmp hs _; rw [pow4v_eq_shift a, pow4v_eq_shift b, pow4v_eq_shift c, pow4v_eq_shift d]; rfl
    | [a, b, c, d, e] => refine (ih _).trans ?_; change scanHolesGmp hs _ = scanHolesGmp hs _; rw [pow4v_eq_shift a, pow4v_eq_shift b, pow4v_eq_shift c, pow4v_eq_shift d, pow4v_eq_shift e]; rfl
    | [a, b, c, d, e, g] => refine (ih _).trans ?_; change scanHolesGmp hs _ = scanHolesGmp hs _; rw [pow4v_eq_shift a, pow4v_eq_shift b, pow4v_eq_shift c, pow4v_eq_shift d, pow4v_eq_shift e, pow4v_eq_shift g]; rfl
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => refine (ih _).trans ?_; change scanHolesGmp hs _ = scanHolesGmp hs _; rw [scanHole1GmpK_eq]

/-! ## §2 Contact Info & Contact Pre-Pruner Equivalence -/

private def toCVertInfo (x : CVertInfoK) : CVertInfo :=
  ⟨x.ok, ⟨x.t, x.q, x.r5, x.r6⟩, x.hRest, x.boost⟩

private theorem buildCInfoListK_eq (nv vc hRestGmp vclExc adjVcl : Nat) (vclOk : Bool) (vs : List Nat) :
    (buildCInfoListK nv vc hRestGmp vclExc adjVcl vclOk vs).map toCVertInfo =
      buildCInfoList nv vc hRestGmp vclExc adjVcl vclOk vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change toCVertInfo _ :: (buildCInfoListK nv vc hRestGmp vclExc adjVcl vclOk vs).map toCVertInfo =
      _ :: buildCInfoList nv vc hRestGmp vclExc adjVcl vclOk vs
    rw [ih]
    congr 1
    rw [nat_ble_eq_not_blt v nv]
    cases Nat.blt v nv
    · rfl
    · simp only [Bool.not_true, ↓reduceIte, toCVertInfo, permBitsGetK_eq_spec]
      have hvc := getVCGmp_bit_eq vc v
      dsimp only at hvc
      rw [hvc]
      unfold adjBitZeroK adjBitZero
      cases vclOk <;> cases Nat.beq (Nat.land (Nat.shiftRight adjVcl v) 1) 0 <;> rfl

private theorem getCInfoK_eq (xs : List CVertInfoK) (n : Nat) :
    toCVertInfo (getCInfoK xs n) = getCInfo (xs.map toCVertInfo) n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change toCVertInfo (Bool.casesOn (Nat.beq (m + 1) 0) (getCInfoK xs (Nat.sub (m + 1) 1)) x) =
        getCInfo (xs.map toCVertInfo) m
      exact ih m

private theorem checkContactsKilledS7AK_eq (cInfos : List CVertInfoK) (m pClose k fsqk effk : Nat)
    (cs : List (Nat × Nat)) (prevCi : Nat) :
    checkContactsKilledS7AK cInfos m pClose k fsqk effk cs prevCi =
      checkContactsKilledS7A (cInfos.map toCVertInfo) m pClose k fsqk effk prevCi cs := by
  induction cs generalizing prevCi with
  | nil => rfl
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩
    have hstepK : checkContactsKilledS7AK cInfos m pClose k fsqk effk ((ci, p) :: rest) prevCi =
        (let leftClosed := Bool.casesOn (Nat.beq p 0) false (Nat.beq ci (Nat.add prevCi 1))
         let rightClosed := List.casesOn rest (Bool.casesOn (Nat.beq pClose 0) false (Nat.beq m (Nat.add ci 1)))
           (fun nxt _ => Bool.casesOn (Nat.beq nxt.2 0) false (Nat.beq nxt.1 (Nat.add ci 1)))
         let info := getCInfoK cInfos (Nat.sub ci 2)
         Bool.casesOn info.ok (checkContactsKilledS7AK cInfos m pClose k fsqk effk rest ci)
           (let h1 := Bool.casesOn leftClosed (Nat.add info.hRest 1) info.hRest
            let newH := Bool.casesOn rightClosed (Nat.add h1 1) h1
            let fsqB := Nat.add fsqk info.boost
            let killed := Bool.casesOn (Nat.beq k 3) (Bool.casesOn (Nat.beq k 4) (Bool.casesOn (Nat.beq k 5)
              (checkPruneKnownS7K effk fsqB info.t info.q info.r5 (Nat.add info.r6 1) newH)
              (checkPruneKnownS7K effk fsqB info.t info.q (Nat.add info.r5 1) info.r6 newH))
              (checkPruneKnownS7K effk fsqB info.t (Nat.add info.q 1) info.r5 info.r6 newH))
              (checkPruneKnownS7K effk fsqB (Nat.add info.t 1) info.q info.r5 info.r6 newH)
            Bool.casesOn killed (checkContactsKilledS7AK cInfos m pClose k fsqk effk rest ci) true)) := rfl
    rw [hstepK]; dsimp only; unfold checkContactsKilledS7A; dsimp only; rw [ih, ← getCInfoK_eq]
    generalize getCInfoK cInfos (ci - 2) = info
    have hinfo_ok : (toCVertInfo info).ok = info.ok := rfl
    rw [hinfo_ok]
    cases info.ok
    · rfl
    · simp only [↓reduceIte, checkPruneKnownS7K_eq]; dsimp only [toCVertInfo]
      have hlc : Bool.rec false (Nat.beq ci (Nat.add prevCi 1)) (Nat.beq p 0) = (Nat.beq p 0 && Nat.beq ci (prevCi + 1)) := by
        cases Nat.beq p 0 <;> cases Nat.beq ci (prevCi + 1) <;> rfl
      have hrc : (List.rec (Bool.rec false (Nat.beq m (Nat.add ci 1)) (Nat.beq pClose 0))
          (fun nxt _ _ => Bool.rec false (Nat.beq nxt.1 (Nat.add ci 1)) (Nat.beq nxt.2 0)) rest) =
          match rest with | [] => (Nat.beq pClose 0 && Nat.beq m (ci + 1)) | (nextCi, nextP) :: _ => (Nat.beq nextP 0 && Nat.beq nextCi (ci + 1)) := by
        cases rest with
        | nil => cases Nat.beq pClose 0 <;> cases Nat.beq m (ci + 1) <;> rfl
        | cons nxt _ => rcases nxt with ⟨nci, np⟩; cases Nat.beq np 0 <;> cases Nat.beq nci (ci + 1) <;> rfl
      rw [hlc, hrc]
      have hnewH : ∀ (lc rc : Bool) (h0 : Nat), Bool.rec (Nat.add (Bool.rec (Nat.add h0 1) h0 lc) 1) (Bool.rec (Nat.add h0 1) h0 lc) rc =
          h0 + (if (!lc) = true then 1 else 0) + (if (!rc) = true then 1 else 0) := fun lc rc h0 => by cases lc <;> cases rc <;> rfl
      have hmatch_neg : (match rest with | [] => !(Nat.beq pClose 0 && Nat.beq m (ci + 1)) | (nextCi, nextP) :: _ => !(Nat.beq nextP 0 && Nat.beq nextCi (ci + 1))) =
          !(match rest with | [] => Nat.beq pClose 0 && Nat.beq m (ci + 1) | (nextCi, nextP) :: _ => Nat.beq nextP 0 && Nat.beq nextCi (ci + 1)) := by cases rest <;> rfl
      have hk_eq : ∀ (nh : Nat), Bool.rec (Bool.rec (Bool.rec
          (checkPruneKnownS7 effk (Nat.add fsqk info.boost) ⟨info.t, info.q, info.r5, Nat.add info.r6 1⟩ nh)
          (checkPruneKnownS7 effk (Nat.add fsqk info.boost) ⟨info.t, info.q, Nat.add info.r5 1, info.r6⟩ nh) (Nat.beq k 5))
          (checkPruneKnownS7 effk (Nat.add fsqk info.boost) ⟨info.t, Nat.add info.q 1, info.r5, info.r6⟩ nh) (Nat.beq k 4))
          (checkPruneKnownS7 effk (Nat.add fsqk info.boost) ⟨Nat.add info.t 1, info.q, info.r5, info.r6⟩ nh) (Nat.beq k 3) =
          checkPruneKnownS7 effk (fsqk + info.boost) (addFaceToVCount k ⟨info.t, info.q, info.r5, info.r6⟩) nh := fun nh => by
        match k with | 3 | 4 | 5 | 0 | 1 | 2 | _ + 6 => rfl
      rw [hnewH, hk_eq, ← hmatch_neg]; exact bool_rec_eq_ite _ _ _

private theorem pushSpecsPrePrunedS7AK_eq (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 fsqP : Nat) (cInfos : List CVertInfoK)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
     k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o : Bool)
    (sps : List PeelSpec) (st : List StaticDagFrame) :
    pushSpecsPrePrunedS7AK maxFace P C m holesRest c0 c1 fsqP cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
      k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st =
    pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP (cInfos.map toCVertInfo)
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
      k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st := by
  induction sps with
  | nil => rfl
  | cons sp sps ih =>
    have hstepK : pushSpecsPrePrunedS7AK maxFace P C m holesRest c0 c1 fsqP cInfos
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o (sp :: sps) st =
        (let info := specInfoK sp.contacts 1 0; let lastCi := info.1; let extraLen := info.2; let k := Nat.add (Nat.add 2 extraLen) sp.pClose
         let c0Closed := Bool.casesOn (Nat.beq sp.pClose 0) false (Nat.beq m (Nat.add lastCi 1)); let c1Open := specC1OpenK m sp
         let killed01 := Bool.casesOn (Nat.beq k 3) (Bool.casesOn (Nat.beq k 4) (Bool.casesOn (Nat.beq k 5)
           (Bool.casesOn (Nat.beq k 6) false (Bool.casesOn (Bool.casesOn c0Closed k6_0o k6_0c) (Bool.casesOn c1Open k6_1c k6_1o) true))
           (Bool.casesOn (Bool.casesOn c0Closed k5_0o k5_0c) (Bool.casesOn c1Open k5_1c k5_1o) true))
           (Bool.casesOn (Bool.casesOn c0Closed k4_0o k4_0c) (Bool.casesOn c1Open k4_1c k4_1o) true))
           (Bool.casesOn (Bool.casesOn c0Closed k3_0o k3_0c) (Bool.casesOn c1Open k3_1c k3_1o) true)
         let tail := pushSpecsPrePrunedS7AK maxFace P C m holesRest c0 c1 fsqP cInfos
           k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st
         Bool.casesOn killed01 (let killedCt := List.casesOn sp.contacts false fun _ _ =>
           let fsqk := Nat.add fsqP (squanderFaceFastK k); checkContactsKilledS7AK cInfos m sp.pClose k fsqk (effSplitMaxFaceS7K maxFace fsqk) sp.contacts 1
           Bool.casesOn killedCt (let child := applyPeelSpecFastCK P C m holesRest c0 c1 sp
             List.casesOn child.holes (Bool.casesOn (Nat.ble child.nv 12) (Bool.casesOn (Nat.ble 16 child.nv) (.todo child :: tail) tail) tail) (fun _ _ => .todo child :: tail)) tail) tail) := rfl
    have hstepS : pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP (cInfos.map toCVertInfo)
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o (sp :: sps) st =
        (let (lastCi, extraLen) := specInfo sp.contacts 1 0; let k := 2 + extraLen + sp.pClose
         let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1)); let c1Open := specC1Open m sp
         let killed01 := match k with
           | 3 => (if c0Open then k3_0o else k3_0c) || (if c1Open then k3_1o else k3_1c)
           | 4 => (if c0Open then k4_0o else k4_0c) || (if c1Open then k4_1o else k4_1c)
           | 5 => (if c0Open then k5_0o else k5_0c) || (if c1Open then k5_1o else k5_1c)
           | 6 => (if c0Open then k6_0o else k6_0c) || (if c1Open then k6_1o else k6_1c)
           | _ => false
         let tail := pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP (cInfos.map toCVertInfo)
           k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st
         if killed01 then tail else
           let killedCt := match sp.contacts with
             | [] => false
             | _ => let fsqk := fsqP + squanderFaceFast k; checkContactsKilledS7A (cInfos.map toCVertInfo) m sp.pClose k fsqk (effSplitMaxFaceS7 maxFace fsqk) 1 sp.contacts
           if killedCt then tail else
             let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
             if (match child.holes with | [] => Nat.blt child.nv 13 || Nat.blt 15 child.nv | _ => false) then tail else .todo child :: tail) := rfl
    rw [hstepK, hstepS]; dsimp only
    rw [specInfoK_eq, specC1OpenK_eq, applyPeelSpecFastCK_eq, ih]
    cases hinfo : specInfo sp.contacts 1 0 with
    | mk lastCi extraLen =>
      dsimp only
      have hc0 : Bool.rec false (Nat.beq m (Nat.add lastCi 1)) (Nat.beq sp.pClose 0) =
          (Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1)) := by
        cases Nat.beq sp.pClose 0 <;> cases Nat.beq m (lastCi + 1) <;> rfl
      have hsel : ∀ (c0Cl c1Op a0c a0o a1c a1o : Bool),
          Bool.rec (Bool.rec a1c a1o c1Op) true (Bool.rec a0o a0c c0Cl) =
          ((if (!c0Cl) = true then a0o else a0c) || (if c1Op = true then a1o else a1c)) := fun c0Cl c1Op a0c a0o a1c a1o => by
        cases c0Cl <;> cases c1Op <;> cases a0c <;> cases a0o <;> cases a1c <;> cases a1o <;> rfl
      have hkill :
          Bool.rec (Bool.rec (Bool.rec (Bool.rec false
            (Bool.rec (Bool.rec k6_1c k6_1o (specC1Open m sp)) true (Bool.rec k6_0o k6_0c (Bool.rec false (Nat.beq m (Nat.add lastCi 1)) (Nat.beq sp.pClose 0))))
            (Nat.beq (Nat.add (Nat.add 2 extraLen) sp.pClose) 6))
            (Bool.rec (Bool.rec k5_1c k5_1o (specC1Open m sp)) true (Bool.rec k5_0o k5_0c (Bool.rec false (Nat.beq m (Nat.add lastCi 1)) (Nat.beq sp.pClose 0))))
            (Nat.beq (Nat.add (Nat.add 2 extraLen) sp.pClose) 5))
            (Bool.rec (Bool.rec k4_1c k4_1o (specC1Open m sp)) true (Bool.rec k4_0o k4_0c (Bool.rec false (Nat.beq m (Nat.add lastCi 1)) (Nat.beq sp.pClose 0))))
            (Nat.beq (Nat.add (Nat.add 2 extraLen) sp.pClose) 4))
            (Bool.rec (Bool.rec k3_1c k3_1o (specC1Open m sp)) true (Bool.rec k3_0o k3_0c (Bool.rec false (Nat.beq m (Nat.add lastCi 1)) (Nat.beq sp.pClose 0))))
            (Nat.beq (Nat.add (Nat.add 2 extraLen) sp.pClose) 3) =
          match 2 + extraLen + sp.pClose with
          | 3 => (if (!(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))) = true then k3_0o else k3_0c) || (if specC1Open m sp = true then k3_1o else k3_1c)
          | 4 => (if (!(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))) = true then k4_0o else k4_0c) || (if specC1Open m sp = true then k4_1o else k4_1c)
          | 5 => (if (!(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))) = true then k5_0o else k5_0c) || (if specC1Open m sp = true then k5_1o else k5_1c)
          | 6 => (if (!(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))) = true then k6_0o else k6_0c) || (if specC1Open m sp = true then k6_1o else k6_1c)
          | _ => false := by
        rw [hc0]
        have hkv : Nat.add (Nat.add 2 extraLen) sp.pClose = 2 + extraLen + sp.pClose := rfl
        rw [hkv]
        match 2 + extraLen + sp.pClose with
        | 0 | 1 | 2 | _ + 7 => rfl
        | 3 | 4 | 5 | 6 => exact hsel _ _ _ _ _ _
      rw [hkill]
      cases (match 2 + extraLen + sp.pClose with
          | 3 => (if (!(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))) = true then k3_0o else k3_0c) || (if specC1Open m sp = true then k3_1o else k3_1c)
          | 4 => (if (!(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))) = true then k4_0o else k4_0c) || (if specC1Open m sp = true then k4_1o else k4_1c)
          | 5 => (if (!(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))) = true then k5_0o else k5_0c) || (if specC1Open m sp = true then k5_1o else k5_1c)
          | 6 => (if (!(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))) = true then k6_0o else k6_0c) || (if specC1Open m sp = true then k6_1o else k6_1c)
          | _ => false)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hct : List.rec false (fun _ _ _ => checkContactsKilledS7AK cInfos m sp.pClose (Nat.add (Nat.add 2 extraLen) sp.pClose)
              (Nat.add fsqP (squanderFaceFastK (Nat.add (Nat.add 2 extraLen) sp.pClose))) (effSplitMaxFaceS7K maxFace (Nat.add fsqP (squanderFaceFastK (Nat.add (Nat.add 2 extraLen) sp.pClose)))) sp.contacts 1) sp.contacts =
            match sp.contacts with | [] => false | _ => checkContactsKilledS7A (cInfos.map toCVertInfo) m sp.pClose (2 + extraLen + sp.pClose) (fsqP + squanderFaceFast (2 + extraLen + sp.pClose)) (effSplitMaxFaceS7 maxFace (fsqP + squanderFaceFast (2 + extraLen + sp.pClose))) 1 sp.contacts := by
          cases sp.contacts with | nil => rfl | cons _ _ => dsimp only; rw [squanderFaceFastK_eq, effSplitMaxFaceS7K_eq, checkContactsKilledS7AK_eq]; rfl
        rw [hct]
        cases (match sp.contacts with | [] => false | _ => checkContactsKilledS7A (cInfos.map toCVertInfo) m sp.pClose (2 + extraLen + sp.pClose) (fsqP + squanderFaceFast (2 + extraLen + sp.pClose)) (effSplitMaxFaceS7 maxFace (fsqP + squanderFaceFast (2 + extraLen + sp.pClose))) 1 sp.contacts)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          generalize applyPeelSpecFastC P C m holesRest c0 c1 sp = child
          cases child.holes with
          | cons _ _ => rfl
          | nil =>
            have h12 : Nat.ble child.nv 12 = Nat.blt child.nv 13 := by
              cases h1 : Nat.ble child.nv 12 <;> cases h2 : Nat.blt child.nv 13
              · rfl
              · have := Nat.blt_eq.mp h2; rw [Nat.ble_eq.mpr (by omega : child.nv ≤ 12)] at h1; cases h1
              · have := Nat.ble_eq.mp h1; rw [Nat.blt_eq.mpr (by omega : child.nv < 13)] at h2; cases h2
              · rfl
            rw [h12, nat_ble_succ_eq_blt 15 child.nv]
            cases Nat.blt child.nv 13 <;> cases Nat.blt 15 child.nv <;> rfl
        · rfl
      · rfl

/-! ## §3 `outKillS7AK`, `runSplitS7AK`, Step, & Loop Equivalences -/

private theorem outKillS7AK_eq (maxFace fsqP : Nat) (vclOk : Bool) (vclExc : Nat)
    (veffOk : Bool) (veffCnt : VCountP) (veffH veffPl : Nat)
    (pairOk : Bool) (veff2Cnt : VCountP) (veff2H veff2Pl : Nat) (k : Nat)
    (hpair : pairOk = true → veffOk = true) :
    outKillS7AK maxFace fsqP vclOk vclExc veffOk veffCnt.t veffCnt.q veffCnt.r5 veffCnt.r6 veffH veffPl
      pairOk veff2Cnt.t veff2Cnt.q veff2Cnt.r5 veff2Cnt.r6 veff2H veff2Pl k =
    outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl k := by
  unfold outKillS7AK outKillS7A squanderTarget; dsimp only
  rw [squanderFaceFastK_eq, effSplitMaxFaceS7K_eq, minVertexWeightS7K_eq, minVertexWeightS7K_eq]
  have hp_false : veffOk = false → pairOk = false := fun hv => by
    cases hp' : pairOk; rfl; exact absurd (hpair hp') (by rw [hv]; decide)
  cases vclOk
  · dsimp only
    cases hve : veffOk
    · rw [hp_false hve]; rfl
    · simp only [↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_or]
      cases Nat.ble (15410 + veffPl) (fsqP + squanderFaceFast k + minVertexWeightS7 (effSplitMaxFaceS7 maxFace (fsqP + squanderFaceFast k)) veffCnt veffH)
      · cases pairOk <;> rfl
      · rfl
  · dsimp only
    cases Nat.ble 15410 (Nat.add fsqP (squanderFaceFast k) + vclExc)
    · cases hve : veffOk
      · rw [hp_false hve]; rfl
      · simp only [↓reduceIte, Bool.true_and, Bool.false_or]
        cases Nat.ble (15410 + veffPl) (fsqP + squanderFaceFast k + minVertexWeightS7 (effSplitMaxFaceS7 maxFace (fsqP + squanderFaceFast k)) veffCnt veffH)
        · cases pairOk <;> rfl
        · rfl
    · rfl

private noncomputable def kRowK (maxFace fsqP effMaxF : Nat) (vclOk : Bool) (vclExc : Nat)
    (veffOk : Bool) (veffCnt : VCountP) (veffH veffPl : Nat)
    (pairOk : Bool) (veff2Cnt : VCountP) (veff2H veff2Pl b0 b1 hRest0 hRest1 : Nat)
    (c0Ok c1Ok : Bool) (cnt0 cnt1 : VCountP) (k dsq dt dq dr5 dr6 : Nat) :
    Bool × Bool × Bool × Bool × Bool :=
  Bool.casesOn (Nat.ble k effMaxF) (false, false, false, false, false)
    (Bool.casesOn (outKillS7AK maxFace fsqP vclOk vclExc veffOk veffCnt.t veffCnt.q veffCnt.r5 veffCnt.r6 veffH veffPl
        pairOk veff2Cnt.t veff2Cnt.q veff2Cnt.r5 veff2Cnt.r6 veff2H veff2Pl k)
      (let fsqK := Nat.add fsqP dsq
       let effK := effSplitMaxFaceS7K maxFace fsqK
       let fsq0 := Nat.add fsqK b0
       let fsq1 := Nat.add fsqK b1
       (Bool.casesOn c0Ok false (checkPruneKnownS7K effK fsq0 (Nat.add cnt0.t dt) (Nat.add cnt0.q
           dq) (Nat.add cnt0.r5 dr5) (Nat.add cnt0.r6 dr6) hRest0),
        Bool.casesOn c0Ok false (checkPruneKnownS7K effK fsq0 (Nat.add cnt0.t dt) (Nat.add cnt0.q dq) (Nat.add cnt0.r5 dr5) (Nat.add cnt0.r6 dr6) (Nat.add hRest0 1)),
        Bool.casesOn c1Ok false (checkPruneKnownS7K effK fsq1 (Nat.add cnt1.t dt) (Nat.add cnt1.q dq) (Nat.add cnt1.r5 dr5) (Nat.add cnt1.r6 dr6) hRest1),
        Bool.casesOn c1Ok false (checkPruneKnownS7K effK fsq1 (Nat.add cnt1.t dt) (Nat.add cnt1.q dq) (Nat.add cnt1.r5 dr5) (Nat.add cnt1.r6 dr6) (Nat.add hRest1 1)), false))
      (true, true, true, true, true))

private def kRowS (maxFace fsqP effMaxF : Nat) (vclOk : Bool) (vclExc : Nat)
    (veffOk : Bool) (veffCnt : VCountP) (veffH veffPl : Nat)
    (pairOk : Bool) (veff2Cnt : VCountP) (veff2H veff2Pl b0 b1 hRest0 hRest1 : Nat)
    (c0Ok c1Ok : Bool) (cnt0 cnt1 : VCountP) (k dsq dt dq dr5 dr6 : Nat) :
    Bool × Bool × Bool × Bool × Bool :=
  if Nat.ble k effMaxF then
    if outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl k then
      (true, true, true, true, true)
    else
      let fsqK := fsqP + dsq
      let effK := effSplitMaxFaceS7 maxFace fsqK
      (c0Ok && checkPruneKnownS7 effK (fsqK + b0) ⟨cnt0.t + dt, cnt0.q + dq, cnt0.r5 + dr5, cnt0.r6 + dr6⟩ hRest0,
       c0Ok && checkPruneKnownS7 effK (fsqK + b0) ⟨cnt0.t + dt, cnt0.q + dq, cnt0.r5 + dr5, cnt0.r6 + dr6⟩ (hRest0 + 1),
       c1Ok && checkPruneKnownS7 effK (fsqK + b1) ⟨cnt1.t + dt, cnt1.q + dq, cnt1.r5 + dr5, cnt1.r6 + dr6⟩ hRest1,
       c1Ok && checkPruneKnownS7 effK (fsqK + b1) ⟨cnt1.t + dt, cnt1.q + dq, cnt1.r5 + dr5, cnt1.r6 + dr6⟩ (hRest1 + 1), false)
  else (false, false, false, false, false)

private theorem kRowS7AK_eq (maxFace fsqP effMaxF : Nat) (vclOk : Bool) (vclExc : Nat)
    (veffOk : Bool) (veffCnt : VCountP) (veffH veffPl : Nat)
    (pairOk : Bool) (veff2Cnt : VCountP) (veff2H veff2Pl b0 b1 hRest0 hRest1 : Nat)
    (c0Ok c1Ok : Bool) (cnt0 cnt1 : VCountP) (k dsq dt dq dr5 dr6 : Nat)
    (hpair : pairOk = true → veffOk = true) :
    kRowK maxFace fsqP effMaxF vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl
      b0 b1 hRest0 hRest1 c0Ok c1Ok cnt0 cnt1 k dsq dt dq dr5 dr6 =
    kRowS maxFace fsqP effMaxF vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl
      b0 b1 hRest0 hRest1 c0Ok c1Ok cnt0 cnt1 k dsq dt dq dr5 dr6 := by
  unfold kRowK kRowS; dsimp only
  rw [outKillS7AK_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hpair, effSplitMaxFaceS7K_eq]
  simp only [checkPruneKnownS7K_eq]
  cases Nat.ble k effMaxF
  · rfl
  · cases outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hband : ∀ (a b : Bool), Bool.rec false b a = (a && b) := fun a b => by cases a <;> cases b <;> rfl
      simp only [hband]; rfl
    · rfl

private theorem runSplitS7AK_body_eq_expanded (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 vcl veff veff2 fsqP vc adjVcl effMaxF hRestGmp : Nat)
    (vclOk veffOk pairOk : Bool) (tailFrames : List StaticDagFrame)
    (hpair_imp : pairOk = true → veffOk = true) :
    (let vclExc := Bool.rec 0 (let xv := Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535
        let tv := Nat.land xv 15; let qv := Nat.land (Nat.shiftRight xv 4) 15; let r5v := Nat.land (Nat.shiftRight xv 8) 15; let r6v := Nat.shiftRight xv 12
        Nat.sub (squanderVertexS7ExactK tv qv r5v r6v) (Nat.add (Nat.add (Nat.mul 2058 qv) (Nat.mul 4819 r5v)) (Nat.mul 7120 r6v))) vclOk
     let veffData : Nat × Nat × Nat × Nat × Nat × Nat := Bool.rec (0, 0, 0, 0, 0, 0)
       (let xe := Nat.land (Nat.shiftRight vc (Nat.mul 16 veff)) 65535
        let te := Nat.land xe 15; let qe := Nat.land (Nat.shiftRight xe 4) 15; let r5e := Nat.land (Nat.shiftRight xe 8) 15; let r6e := Nat.shiftRight xe 12
        (te, qe, r5e, r6e, permBitsGetK hRestGmp veff, Nat.add (Nat.add (Nat.mul 2058 qe) (Nat.mul 4819 r5e)) (Nat.mul 7120 r6e))) veffOk
     let u2 := Nat.sub veff2 1
     let v2Data : Nat × Nat × Nat × Nat × Nat × Nat := Bool.rec (0, 0, 0, 0, 0, 0)
       (let x2 := Nat.land (Nat.shiftRight vc (Nat.mul 16 u2)) 65535
        let t2 := Nat.land x2 15; let q2 := Nat.land (Nat.shiftRight x2 4) 15; let r52 := Nat.land (Nat.shiftRight x2 8) 15; let r62 := Nat.shiftRight x2 12
        (t2, q2, r52, r62, permBitsGetK hRestGmp u2, Nat.add (Nat.add (Nat.mul 2058 q2) (Nat.mul 4819 r52)) (Nat.mul 7120 r62))) pairOk
     let c0Ok := Nat.ble (Nat.add c0 1) P.nv; let c1Ok := Nat.ble (Nat.add c1 1) P.nv
     let x0 := Nat.land (Nat.shiftRight vc (Nat.mul 16 c0)) 65535; let t0 := Nat.land x0 15; let q0 := Nat.land (Nat.shiftRight x0 4) 15; let r50 := Nat.land (Nat.shiftRight x0 8) 15; let r60 := Nat.shiftRight x0 12
     let x1 := Nat.land (Nat.shiftRight vc (Nat.mul 16 c1)) 65535; let t1 := Nat.land x1 15; let q1 := Nat.land (Nat.shiftRight x1 4) 15; let r51 := Nat.land (Nat.shiftRight x1 8) 15; let r61 := Nat.shiftRight x1 12
     let hRest0 := permBitsGetK hRestGmp c0; let hRest1 := permBitsGetK hRestGmp c1
     let b0 := Bool.rec 0 (Bool.rec 0 vclExc (adjBitZeroK adjVcl c0)) vclOk; let b1 := Bool.rec 0 (Bool.rec 0 vclExc (adjBitZeroK adjVcl c1)) vclOk
     let k3_0c := Bool.rec false (checkPruneKnownS7K effMaxF (Nat.add fsqP b0) (Nat.add t0 1) q0 r50 r60 hRest0) c0Ok
     let k3_0o := Bool.rec false (checkPruneKnownS7K effMaxF (Nat.add fsqP b0) (Nat.add t0 1) q0 r50 r60 (Nat.add hRest0 1)) c0Ok
     let k3_1c := Bool.rec false (checkPruneKnownS7K effMaxF (Nat.add fsqP b1) (Nat.add t1 1) q1 r51 r61 hRest1) c1Ok
     let k3_1o := Bool.rec false (checkPruneKnownS7K effMaxF (Nat.add fsqP b1) (Nat.add t1 1) q1 r51 r61 (Nat.add hRest1 1)) c1Ok
     let veffCnt : VCountP := ⟨veffData.1, veffData.2.1, veffData.2.2.1, veffData.2.2.2.1⟩
     let veff2Cnt : VCountP := ⟨v2Data.1, v2Data.2.1, v2Data.2.2.1, v2Data.2.2.2.1⟩
     let k4 := kRowK maxFace fsqP effMaxF vclOk vclExc veffOk veffCnt veffData.2.2.2.2.1 veffData.2.2.2.2.2 pairOk veff2Cnt v2Data.2.2.2.2.1 v2Data.2.2.2.2.2 b0 b1 hRest0 hRest1 c0Ok c1Ok ⟨t0, q0, r50, r60⟩ ⟨t1, q1, r51, r61⟩ 4 2058 0 1 0 0
     let k5 := kRowK maxFace fsqP effMaxF vclOk vclExc veffOk veffCnt veffData.2.2.2.2.1 veffData.2.2.2.2.2 pairOk veff2Cnt v2Data.2.2.2.2.1 v2Data.2.2.2.2.2 b0 b1 hRest0 hRest1 c0Ok c1Ok ⟨t0, q0, r50, r60⟩ ⟨t1, q1, r51, r61⟩ 5 4819 0 0 1 0
     let k6 := kRowK maxFace fsqP effMaxF vclOk vclExc veffOk veffCnt veffData.2.2.2.2.1 veffData.2.2.2.2.2 pairOk veff2Cnt v2Data.2.2.2.2.1 v2Data.2.2.2.2.2 b0 b1 hRest0 hRest1 c0Ok c1Ok ⟨t0, q0, r50, r60⟩ ⟨t1, q1, r51, r61⟩ 6 7120 0 0 0 1
     let eff1 := Bool.rec effMaxF (Bool.rec 6 5 (Bool.rec (Bool.rec (Bool.rec false k6.2.2.2.1 k6.2.2.1) true (Bool.rec false k6.2.1 k6.1)) true k6.2.2.2.2)) (Nat.beq effMaxF 6)
     let eff2 := Bool.rec eff1 (Bool.rec 5 4 (Bool.rec (Bool.rec (Bool.rec false k5.2.2.2.1 k5.2.2.1) true (Bool.rec false k5.2.1 k5.1)) true k5.2.2.2.2)) (Nat.beq eff1 5)
     let eff3 := Bool.rec eff2 (Bool.rec 4 3 (Bool.rec (Bool.rec (Bool.rec false k4.2.2.2.1 k4.2.2.1) true (Bool.rec false k4.2.1 k4.1)) true k4.2.2.2.2)) (Nat.beq eff2 4)
     let both3 := Bool.rec (Bool.rec false k3_1o k3_1c) true (Bool.rec false k3_0o k3_0c)
     Bool.rec (some (pushSpecsPrePrunedS7AK maxFace P C m holesRest c0 c1 fsqP (buildCInfoListK P.nv vc hRestGmp vclExc adjVcl vclOk (dropK 2 C))
         k3_0c k3_0o k3_1c k3_1o k4.1 k4.2.1 k4.2.2.1 k4.2.2.2.1 k5.1 k5.2.1 k5.2.2.1 k5.2.2.2.1 k6.1 k6.2.1 k6.2.2.1 k6.2.2.2.1
         (validSpecsGmpK eff3 15 P.nv (buildAdjGmpK P.finals 0) C m eff3 1 2 0 []) tailFrames)) (some tailFrames) (Bool.rec false both3 (Nat.beq eff3 3))) =
    (let vclExc := if vclOk then let cv := getVCGmp vc vcl; squanderVertexS7Exact cv.t cv.q cv.r5 cv.r6 - placedFaceSq cv else 0
     let veffCnt := if veffOk then getVCGmp vc veff else ⟨0, 0, 0, 0⟩; let veffH := if veffOk then permBitsGet hRestGmp veff else 0; let veffPl := if veffOk then placedFaceSq veffCnt else 0
     let u2 := veff2 - 1; let veff2Cnt := if pairOk then getVCGmp vc u2 else ⟨0, 0, 0, 0⟩; let veff2H := if pairOk then permBitsGet hRestGmp u2 else 0; let veff2Pl := if pairOk then placedFaceSq veff2Cnt else 0
     let c0Ok := Nat.blt c0 P.nv; let c1Ok := Nat.blt c1 P.nv; let cnt0 := getVCGmp vc c0; let cnt1 := getVCGmp vc c1
     let hRest0 := permBitsGet hRestGmp c0; let hRest1 := permBitsGet hRestGmp c1
     let b0 := if vclOk && adjBitZero adjVcl c0 then vclExc else 0; let b1 := if vclOk && adjBitZero adjVcl c1 then vclExc else 0
     let k3_0c := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5, cnt0.r6⟩ hRest0
     let k3_0o := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5, cnt0.r6⟩ (hRest0 + 1)
     let k3_1c := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5, cnt1.r6⟩ hRest1
     let k3_1o := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5, cnt1.r6⟩ (hRest1 + 1)
     let row4 := kRowS maxFace fsqP effMaxF vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl b0 b1 hRest0 hRest1 c0Ok c1Ok cnt0 cnt1 4 2058 0 1 0 0
     let row5 := kRowS maxFace fsqP effMaxF vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl b0 b1 hRest0 hRest1 c0Ok c1Ok cnt0 cnt1 5 4819 0 0 1 0
     let row6 := kRowS maxFace fsqP effMaxF vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl b0 b1 hRest0 hRest1 c0Ok c1Ok cnt0 cnt1 6 7120 0 0 0 1
     let eff1 := if Nat.beq effMaxF 6 && (row6.2.2.2.2 || (row6.1 && row6.2.1) || (row6.2.2.1 && row6.2.2.2.1)) then 5 else effMaxF
     let eff2 := if Nat.beq eff1 5 && (row5.2.2.2.2 || (row5.1 && row5.2.1) || (row5.2.2.1 && row5.2.2.2.1)) then 4 else eff1
     let eff3 := if Nat.beq eff2 4 && (row4.2.2.2.2 || (row4.1 && row4.2.1) || (row4.2.2.1 && row4.2.2.2.1)) then 3 else eff2
     if Nat.beq eff3 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o)) then some tailFrames
     else some (pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP (buildCInfoList P.nv vc hRestGmp vclExc adjVcl vclOk (dropFast 2 C))
       k3_0c k3_0o k3_1c k3_1o row4.1 row4.2.1 row4.2.2.1 row4.2.2.2.1 row5.1 row5.2.1 row5.2.2.1 row5.2.2.2.1 row6.1 row6.2.1 row6.2.2.1 row6.2.2.2.1
       (validSpecsGmp eff3 15 P.nv (buildAdjGmp P.finals 0) C m eff3 1 2 0 []) tailFrames)) := by
  dsimp only
  have hvclExc : Bool.rec 0
      (Nat.sub (squanderVertexS7ExactK (Nat.land (Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535) 15)
        (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535) 4) 15)
        (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535) 8) 15)
        (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535) 12))
        (Nat.add (Nat.add (Nat.mul 2058 (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535) 4) 15))
          (Nat.mul 4819 (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535) 8) 15)))
          (Nat.mul 7120 (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535) 12)))) vclOk =
      (if vclOk = true then let cv := getVCGmp vc vcl; squanderVertexS7Exact cv.t cv.q cv.r5 cv.r6 - placedFaceSq cv else 0) := by
    have hvc := getVCGmp_bit_eq vc vcl; dsimp only at hvc
    rw [squanderVertexS7ExactK_eq]; cases vclOk; rfl; simp only [↓reduceIte, ← hvc, placedFaceSq]; rfl
  have hvc_t : ∀ v, Nat.land (Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535) 15 = (getVCGmp vc v).t := fun v => by
    have h := getVCGmp_bit_eq vc v; dsimp only at h; rw [← h]
  have hvc_q : ∀ v, Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535) 4) 15 = (getVCGmp vc v).q := fun v => by
    have h := getVCGmp_bit_eq vc v; dsimp only at h; rw [← h]
  have hvc_r5 : ∀ v, Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535) 8) 15 = (getVCGmp vc v).r5 := fun v => by
    have h := getVCGmp_bit_eq vc v; dsimp only at h; rw [← h]
  have hvc_r6 : ∀ v, Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535) 12 = (getVCGmp vc v).r6 := fun v => by
    have h := getVCGmp_bit_eq vc v; dsimp only at h; rw [← h]
  have hdata : ∀ (w : Nat) (cond : Bool), Bool.rec (0, 0, 0, 0, 0, 0) ((getVCGmp vc w).t, (getVCGmp vc w).q, (getVCGmp vc w).r5, (getVCGmp vc w).r6, permBitsGetK hRestGmp w,
      Nat.add (Nat.add (Nat.mul 2058 (getVCGmp vc w).q) (Nat.mul 4819 (getVCGmp vc w).r5)) (Nat.mul 7120 (getVCGmp vc w).r6)) cond =
      (let c := if cond = true then getVCGmp vc w else ⟨0, 0, 0, 0⟩
       (c.t, c.q, c.r5, c.r6, if cond = true then permBitsGet hRestGmp w else 0, if cond = true then placedFaceSq c else 0)) := fun w cond => by
    rw [permBitsGetK_eq_spec]; cases cond; rfl; rfl
  have hb : ∀ v ve : Nat, Bool.rec 0 (Bool.rec 0 ve (adjBitZeroK adjVcl v)) vclOk =
      if (vclOk && adjBitZero adjVcl v) = true then ve else 0 := fun v ve => by
    unfold adjBitZeroK adjBitZero; cases vclOk <;> cases Nat.beq (Nat.land (Nat.shiftRight adjVcl v) 1) 0 <;> rfl
  simp only [hvclExc]
  simp only [hvc_t, hvc_q, hvc_r5, hvc_r6]
  simp only [hdata]
  simp only [nat_ble_succ_eq_blt, permBitsGetK_eq_spec, hb]
  have hpl_c : ∀ (b : Bool) (c0 d : VCountP), (if b = true then placedFaceSq (if b = true then c0 else d) else 0) = if b = true then placedFaceSq c0 else 0 := fun b _ _ => by cases b <;> rfl
  simp only [hpl_c]
  rw [kRowS7AK_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 4 2058 0 1 0 0 hpair_imp,
      kRowS7AK_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5 4819 0 0 1 0 hpair_imp,
      kRowS7AK_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 6 7120 0 0 0 1 hpair_imp]
  have hband : ∀ (a b : Bool), Bool.rec false b a = (a && b) := fun a b => by cases a <;> cases b <;> rfl
  have hbor : ∀ (a b : Bool), Bool.rec b true a = (a || b) := fun a b => by cases a <;> cases b <;> rfl
  have hite_k_sub : ∀ (a b x : Nat) (bt : Bool), Bool.rec x (Bool.rec a b bt) (Nat.beq x a) =
      if (Nat.beq x a && bt) = true then b else x := by
    intro a b x bt; cases hx : Nat.beq x a; rfl; have := Nat.eq_of_beq_eq_true hx; subst this; cases bt <;> rfl
  have htail_ite : ∀ (b : Bool) (x y : Option (List StaticDagFrame)), Bool.rec y x b = if b = true then x else y := by
    intro b x y; cases b <;> rfl
  simp only [checkPruneKnownS7K_eq, hband, hbor, Bool.or_assoc, hite_k_sub, htail_ite,
    buildAdjGmpK_eq, validSpecsGmpK_eq, dropK_eq, pushSpecsPrePrunedS7AK_eq, buildCInfoListK_eq]
  rfl

private theorem runSplitS7AK_body_eq (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 vcl veff veff2 fsqP vc adjVcl effMaxF hRestGmp : Nat)
    (vclOk veffOk pairOk : Bool) (tailFrames : List StaticDagFrame)
    (hpair_imp : pairOk = true → veffOk = true) :
    runSplitS7AKBody maxFace P C m holesRest c0 c1 vcl veff veff2 fsqP vc adjVcl effMaxF hRestGmp
      vclOk veffOk pairOk tailFrames =
    runSplitS7ABody maxFace P C m holesRest c0 c1 vcl veff veff2 fsqP vc adjVcl effMaxF hRestGmp
      vclOk veffOk pairOk tailFrames := by
  exact runSplitS7AK_body_eq_expanded maxFace P C m holesRest c0 c1 vcl veff veff2 fsqP vc
    adjVcl effMaxF hRestGmp vclOk veffOk pairOk tailFrames hpair_imp

theorem runSplitS7AK_eq (maxFace : Nat) (P : PeelState) (holeIdx rot vcl veff veff2 : Nat)
    (tailFrames : List StaticDagFrame) :
    runSplitS7AK maxFace P holeIdx rot vcl veff veff2 tailFrames =
      runSplitS7A maxFace P holeIdx rot vcl veff veff2 tailFrames := by
  unfold runSplitS7AK runSplitS7A
  rw [listLenK_eq, nat_ble_eq_not_blt holeIdx (listLenAux P.holes 0)]
  cases hlt : Nat.blt holeIdx (listLenAux P.holes 0)
  · change none = none
    rfl
  · simp only [Bool.not_true, ↓reduceIte, listGetOptK_eq, rotateFastK_eq, listLenK_eq, natGetK_eq,
      eraseIdxK_eq, scanFinalsGmpAdjK_eq, scanHolesGmpK_eq]
    have hopt_match : runSplitS7A.match_1 (fun _ => List Nat) (listGetOpt P.holes holeIdx) (fun h => h) (fun _ => []) =
        Option.rec (motive := fun _ => List Nat) [] (fun h => h) (listGetOpt P.holes holeIdx) := by
      unfold runSplitS7A.match_1; cases listGetOpt P.holes holeIdx <;> rfl
    rw [hopt_match]
    generalize Option.rec (motive := fun _ => List Nat) [] (fun h => h) (listGetOpt P.holes holeIdx) = h0
    generalize rotateFast h0 rot = C
    generalize listLenAux C 0 = m
    generalize natGet C 0 = c0
    generalize natGet C 1 = c1
    generalize eraseIdxFast P.holes holeIdx = holesRest
    generalize scanFinalsGmpAdj vcl P.finals = scanned
    generalize hRG : scanHolesGmp holesRest 0 = hRestGmp
    have hvclOk :
        Bool.rec (Bool.rec (Nat.beq (permBitsGetK hRestGmp vcl) 0) false (natContainsK vcl C)) false (Nat.ble P.nv vcl) =
        (Nat.blt vcl P.nv && !natContains vcl C && Nat.beq (permBitsGet hRestGmp vcl) 0) := by
      rw [nat_ble_eq_not_blt, natContainsK_eq, permBitsGetK_eq_spec]
      cases Nat.blt vcl P.nv <;> cases natContains vcl C <;> cases Nat.beq (permBitsGet hRestGmp vcl) 0 <;> rfl
    have hveffOk :
        Bool.rec (Bool.rec true false (natContainsK veff C)) false (Nat.ble P.nv veff) =
        (Nat.blt veff P.nv && !natContains veff C) := by
      rw [nat_ble_eq_not_blt, natContainsK_eq]
      cases Nat.blt veff P.nv <;> cases natContains veff C <;> rfl
    have hpairOk : ∀ (veffOk : Bool),
        Bool.rec
          (Bool.rec false
            (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (noListContainsBothK veff (Nat.sub veff2 1) holesRest) (noListContainsBothK veff (Nat.sub veff2 1) P.finals))
              false (natContainsK (Nat.sub veff2 1) C)) false (Nat.beq veff (Nat.sub veff2 1)))
              false (Nat.ble P.nv (Nat.sub veff2 1))) veffOk)
          false (Nat.beq veff2 0) =
        (if Nat.beq veff2 0 = true then false
         else veffOk && Nat.blt (veff2 - 1) P.nv && !Nat.beq veff (veff2 - 1) && !natContains (veff2 - 1) C &&
              noListContainsBoth veff (veff2 - 1) P.finals && noListContainsBoth veff (veff2 - 1) holesRest) := by
      intro veffOk
      rw [nat_ble_eq_not_blt, natContainsK_eq, noListContainsBothK_eq, noListContainsBothK_eq]
      cases Nat.beq veff2 0
      · cases veffOk <;> cases Nat.blt (veff2 - 1) P.nv <;> cases Nat.beq veff (veff2 - 1) <;>
          cases natContains (veff2 - 1) C <;> cases noListContainsBoth veff (veff2 - 1) P.finals <;>
          cases noListContainsBoth veff (veff2 - 1) holesRest <;> rfl
      · rfl
    have hpair_imp :
        (if Nat.beq veff2 0 = true then false
         else (Nat.blt veff P.nv && !natContains veff C) && Nat.blt (veff2 - 1) P.nv && !Nat.beq veff (veff2 - 1) &&
              !natContains (veff2 - 1) C && noListContainsBoth veff (veff2 - 1) P.finals &&
              noListContainsBoth veff (veff2 - 1) holesRest) = true →
        (Nat.blt veff P.nv && !natContains veff C) = true := fun hp => by
      cases h0 : Nat.beq veff2 0 <;> cases h1 : (Nat.blt veff P.nv && !natContains veff C) <;> simp_all
    simp only [effSplitMaxFaceS7K_eq, hvclOk, hveffOk, hpairOk]
    exact runSplitS7AK_body_eq maxFace P C m holesRest c0 c1 vcl veff veff2 scanned.1 scanned.2.1 scanned.2.2
      (effSplitMaxFaceS7 maxFace scanned.1) hRestGmp
      (Nat.blt vcl P.nv && !natContains vcl C && Nat.beq (permBitsGet hRestGmp vcl) 0)
      (Nat.blt veff P.nv && !natContains veff C)
      (if Nat.beq veff2 0 = true then false
       else (Nat.blt veff P.nv && !natContains veff C) && Nat.blt (veff2 - 1) P.nv &&
         !Nat.beq veff (veff2 - 1) && !natContains (veff2 - 1) C &&
         noListContainsBoth veff (veff2 - 1) P.finals && noListContainsBoth veff (veff2 - 1) holesRest)
      tailFrames hpair_imp

theorem shiftRight_13_eq (n : Nat) : Nat.shiftRight n 13 = Nat.div (Nat.div (Nat.div n 16) 16) 32 := by
  rw [shiftRight_eq_div_shift]; change n / 8192 = ((n / 16) / 16) / 32
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

theorem shiftRight_18_eq (n : Nat) : Nat.shiftRight n 18 = Nat.div (Nat.div (Nat.div (Nat.div n 16) 16) 32) 32 := by
  rw [shiftRight_eq_div_shift]; change n / 262144 = (((n / 16) / 16) / 32) / 32
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

theorem shiftRight_23_eq (n : Nat) :
    Nat.shiftRight n 23 = Nat.div (Nat.div (Nat.div (Nat.div (Nat.div n 16) 16) 32) 32) 32 := by
  rw [shiftRight_eq_div_shift]; change n / 8388608 = ((((n / 16) / 16) / 32) / 32) / 32
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

/-! ## §5 Incremental State Invariant & Fast Engine Equivalence (`CheckerS7AKernel`) -/

theorem listLenS7AK_eq {α : Type} (xs : List α) (acc : Nat) : listLenS7AK xs acc = listLenAux xs acc := by
  induction xs generalizing acc with | nil => rfl | cons _ _ ih => exact ih (acc + 1)

theorem natGetS7AK_eq (xs : List Nat) (n : Nat) : natGetS7AK xs n = natGet xs n := by
  induction xs generalizing n with | nil => rfl | cons _ _ ih => cases n with | zero => rfl | succ k => exact ih k

theorem listGetOptS7AK_eq {α : Type} (xs : List α) (n : Nat) : listGetOptS7AK xs n = listGetOpt xs n := by
  induction xs generalizing n with | nil => rfl | cons _ _ ih => cases n with | zero => rfl | succ k => exact ih k

theorem natContainsS7AK_eq (x : Nat) (xs : List Nat) : natContainsS7AK x xs = natContains x xs := by
  induction xs with | nil => rfl | cons y ys ih =>
    have hstep : natContainsS7AK x (y :: ys) = Bool.rec (natContainsS7AK x ys) true (Nat.beq x y) := rfl
    rw [hstep]; unfold natContains
    cases Nat.beq x y with | false => exact ih | true => rfl

theorem appendS7AK_eq {α : Type} (xs ys : List α) : appendS7AK xs ys = appendFast xs ys := by
  induction xs with | nil => rfl | cons x _ ih => exact congrArg (x :: ·) ih

theorem dropS7AK_eq {α : Type} (n : Nat) (xs : List α) : dropS7AK n xs = dropFast n xs := by
  induction n generalizing xs with | zero => rfl | succ _ ih => cases xs with | nil => rfl | cons _ _ => exact ih _

theorem takeS7AK_eq {α : Type} (n : Nat) (xs : List α) : takeS7AK n xs = takeFast n xs := by
  induction n generalizing xs with | zero => rfl | succ _ ih => cases xs with | nil => rfl | cons x _ => exact congrArg (x :: ·) (ih _)

theorem eraseIdxS7AK_eq {α : Type} (xs : List α) (n : Nat) : eraseIdxS7AK xs n = eraseIdxFast xs n := by
  induction xs generalizing n with | nil => rfl | cons x _ ih => cases n with | zero => rfl | succ k => exact congrArg (x :: ·) (ih k)

theorem rotateFastS7AK_eq (l : List Nat) (r : Nat) :
    rotateFastS7AK l r = rotateFast l r := by
  cases l with
  | nil => rfl
  | cons x xs =>
    unfold rotateFastS7AK rotateFast
    dsimp only
    rw [listLenS7AK_eq]
    cases Nat.beq (Nat.mod r (listLenAux (x :: xs) 0)) 0 with
    | true => rfl
    | false => rw [appendS7AK_eq, dropS7AK_eq, takeS7AK_eq]; rfl

theorem natMinS7AK_eq (a b : Nat) : natMinS7AK a b = natMin a b := by
  unfold natMinS7AK natMin; cases Nat.ble a b <;> rfl

private theorem shiftLeft_2_eq_mul4 (v : Nat) : Nat.shiftLeft v 2 = Nat.mul 4 v := by
  rw [nat_shiftLeft_eq]; change v * 4 = 4 * v; exact Nat.mul_comm v 4

theorem shiftLeft_4_eq_mul16 (v : Nat) : Nat.shiftLeft v 4 = Nat.mul 16 v := by
  rw [nat_shiftLeft_eq]; change v * 16 = 16 * v; exact Nat.mul_comm v 16

private theorem shiftLeft_5_eq_mul32 (v : Nat) : Nat.shiftLeft v 5 = Nat.mul 32 v := by
  rw [nat_shiftLeft_eq]; change v * 32 = 32 * v; exact Nat.mul_comm v 32

theorem permBitsGetS7AK_eq (b v : Nat) : permBitsGetS7AK b v = permBitsGet b v := by
  unfold permBitsGetS7AK permBitsGet
  rw [shiftLeft_2_eq_mul4, shiftRight_eq_div_shift, land_15_eq_mod16, pow4v_eq_shift, nat_shiftLeft_eq]

theorem squanderFaceFastS7AK_eq (k : Nat) : squanderFaceFastS7AK k = squanderFaceFast k := by
  unfold squanderFaceFastS7AK squanderFaceFast
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

theorem hasEdgeGmpS7AK_eq (adj u v : Nat) : hasEdgeGmpS7AK adj u v = hasEdgeGmp adj u v := by
  unfold hasEdgeGmpS7AK hasEdgeGmp
  rw [shiftLeft_4_eq_mul16, shiftRight_eq_div_shift, land_1_eq_mod2, nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq]
  change ((adj.div (2 ^ (16 * u + v))).mod 2).beq 1 = decide ((adj.div (2 ^ (16 * u + v))).mod 2 = 1)
  cases h : (adj / 2 ^ (16 * u + v)) % 2 with
  | zero =>
    have hd : (adj.div (2 ^ (16 * u + v))).mod 2 = 0 := h
    rw [hd]; rfl
  | succ k =>
    have hlt : (adj / 2 ^ (16 * u + v)) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk
    have hd : (adj.div (2 ^ (16 * u + v))).mod 2 = 1 := h
    rw [hd]; rfl

private theorem scanHole1GmpS7AK_eq (vs : List Nat) (acc : Nat) :
    scanHole1GmpS7AK vs acc = scanHole1Gmp vs acc := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v rest ih =>
    have hstep : scanHole1GmpS7AK (v :: rest) acc = scanHole1GmpS7AK rest (Nat.add acc (Nat.shiftLeft 1 (Nat.shiftLeft v 2))) := rfl
    rw [hstep, shiftLeft_2_eq_mul4, ← pow4v_eq_shift]; exact ih _

theorem scanHolesGmpS7AK_eq (hs : List (List Nat)) (acc : Nat) :
    scanHolesGmpS7AK hs acc = scanHolesGmp hs acc := by
  induction hs generalizing acc with
  | nil => rfl
  | cons h rest ih =>
    rcases h with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | tl⟩⟩⟩⟩⟩⟩
    · exact ih acc
    · exact (ih _).trans (by rw [scanHole1GmpS7AK_eq]; rfl)
    · exact (ih _).trans (by rw [scanHole1GmpS7AK_eq]; rfl)
    · change scanHolesGmpS7AK rest _ = scanHolesGmp rest _
      simp only [shiftLeft_2_eq_mul4]; rw [← pow4v_eq_shift a, ← pow4v_eq_shift b, ← pow4v_eq_shift c]; exact ih _
    · change scanHolesGmpS7AK rest _ = scanHolesGmp rest _
      simp only [shiftLeft_2_eq_mul4]; rw [← pow4v_eq_shift a, ← pow4v_eq_shift b, ← pow4v_eq_shift c, ← pow4v_eq_shift d]; exact ih _
    · change scanHolesGmpS7AK rest _ = scanHolesGmp rest _
      simp only [shiftLeft_2_eq_mul4]; rw [← pow4v_eq_shift a, ← pow4v_eq_shift b, ← pow4v_eq_shift c, ← pow4v_eq_shift d, ← pow4v_eq_shift e]; exact ih _
    · change scanHolesGmpS7AK rest _ = scanHolesGmp rest _
      simp only [shiftLeft_2_eq_mul4]; rw [← pow4v_eq_shift a, ← pow4v_eq_shift b, ← pow4v_eq_shift c, ← pow4v_eq_shift d, ← pow4v_eq_shift e, ← pow4v_eq_shift g]; exact ih _
    · exact (ih _).trans (by rw [scanHole1GmpS7AK_eq]; rfl)

private theorem cGet4S7A_pack_aux (vs : List Nat) (sh acc : Nat) (hdiv : sh % 4 = 0)
    (hall : ∀ v ∈ vs, v < 16) (hacc : acc < 2 ^ sh) (cBits : Nat)
    (hp : packC4CheckedS7A vs sh acc = some cBits) :
    cBits < 2 ^ (sh + 4 * vs.length) ∧
    (∀ i, i < sh / 4 → (cBits / 2 ^ (4 * i)) % 16 = (acc / 2 ^ (4 * i)) % 16) ∧
    (∀ i, cGet4S7A cBits (sh / 4 + i) = natGet vs i) := by
  induction vs generalizing sh acc with
  | nil =>
    injection hp with heq; subst heq
    refine ⟨hacc, fun _ _ => rfl, fun i => ?_⟩
    unfold cGet4S7A natGet; rw [shiftLeft_2_eq_mul4, shiftRight_eq_div_shift, land_15_eq_mod16, nat_shiftLeft_eq, Nat.one_mul]
    have hlt : acc < 2 ^ (4 * (sh / 4 + i)) := Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega))
    change (acc / 2 ^ (4 * (sh / 4 + i))) % 16 = 0; rw [Nat.div_eq_of_lt hlt]
  | cons v rest ih =>
    unfold packC4CheckedS7A at hp; have hv16 : v < 16 := hall v (by simp)
    have hble : Nat.ble 16 v = false := by cases hb : Nat.ble 16 v; rfl; have := Nat.ble_eq.mp hb; omega
    have hp' : packC4CheckedS7A rest (sh + 4) (acc + v * 2 ^ sh) = some cBits := by
      change Bool.rec (packC4CheckedS7A rest (Nat.add sh 4) (Nat.add acc (Nat.shiftLeft v sh))) none (Nat.ble 16 v) = some cBits at hp
      rw [hble, nat_shiftLeft_eq] at hp; exact hp
    have hacc' : acc + v * 2 ^ sh < 2 ^ (sh + 4) := by
      have : v * 2 ^ sh + acc < 16 * 2 ^ sh := by
        calc v * 2 ^ sh + acc < v * 2 ^ sh + 2 ^ sh := Nat.add_lt_add_left hacc _
          _ = (v + 1) * 2 ^ sh := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 16 * 2 ^ sh := Nat.mul_le_mul_right _ hv16
      have hp16 : 2 ^ (sh + 4) = 16 * 2 ^ sh := by rw [Nat.pow_add, Nat.mul_comm]
      omega
    rcases ih (sh + 4) (acc + v * 2 ^ sh) (by omega) (fun u hu => hall u (by simp [hu])) hacc' hp' with ⟨hc_lt, hlow, htail⟩
    refine ⟨(show sh + 4 * (v :: rest).length = sh + 4 + 4 * rest.length by simp [List.length]; omega) ▸ hc_lt, fun i hi => ?_, fun i => ?_⟩
    · have h1 := hlow i (by omega)
      have hdiv_add : (acc + v * 2 ^ sh) / 2 ^ (4 * i) = acc / 2 ^ (4 * i) + v * 2 ^ (sh - 4 * i) := by
        have hsp : 2 ^ sh = 2 ^ (4 * i) * 2 ^ (sh - 4 * i) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hsp, Nat.mul_left_comm v (2 ^ (4 * i)) _, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
      have h2 : 2 ^ (sh - 4 * i) = 16 * 2 ^ (sh - 4 * i - 4) := by
        have h2_eq : 2 ^ (sh - 4 * i) = 2 ^ (4 + (sh - 4 * i - 4)) := congrArg (2 ^ ·) (by omega)
        rw [h2_eq, Nat.pow_add]
      rw [h1, hdiv_add, h2, ← Nat.mul_assoc, Nat.mul_comm v 16, Nat.mul_assoc 16 v _, Nat.add_mul_mod_self_left]
    · cases i with
      | zero =>
        have h1 := hlow (sh / 4) (by omega); have h4s : 4 * (sh / 4) = sh := by omega
        rw [h4s, Nat.add_mul_div_right acc v (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hacc, Nat.zero_add, Nat.mod_eq_of_lt hv16] at h1
        unfold cGet4S7A natGet; rw [shiftLeft_2_eq_mul4, shiftRight_eq_div_shift, land_15_eq_mod16, nat_shiftLeft_eq, Nat.one_mul, Nat.add_zero]
        change (cBits / 2 ^ (4 * (sh / 4))) % 16 = v; rw [h4s]; exact h1
      | succ i' => unfold natGet; rw [show sh / 4 + (i' + 1) = (sh + 4) / 4 + i' by omega]; exact htail i'

theorem cGet4S7A_packC4CheckedS7A_eq (C : List Nat) (cBits : Nat)
    (hp : packC4CheckedS7A C 0 0 = some cBits) :
    (∀ v ∈ C, v < 16) ∧ (∀ i, cGet4S7A cBits i = natGet C i) := by
  have hall : ∀ (vs : List Nat) (sh acc : Nat), packC4CheckedS7A vs sh acc = some cBits → ∀ v ∈ vs, v < 16 := by
    intro vs; induction vs with
    | nil => intro _ _ _ _ hv; cases hv
    | cons v rest ih =>
      intro sh acc hpack u hu; change Bool.rec (packC4CheckedS7A rest (Nat.add sh 4) (Nat.add acc (Nat.shiftLeft v sh))) none (Nat.ble 16 v) = some cBits at hpack
      cases hb : Nat.ble 16 v with
      | true => rw [hb] at hpack; cases hpack
      | false =>
        rw [hb] at hpack; dsimp only at hpack
        have hv16 : v < 16 := Nat.lt_of_not_le fun h => by rw [Nat.ble_eq.mpr h] at hb; cases hb
        rcases List.mem_cons.mp hu with rfl | hmem; exact hv16; exact ih (sh + 4) _ hpack u hmem
  exact ⟨hall C 0 0 hp, fun i => by simpa using (cGet4S7A_pack_aux C 0 0 rfl (hall C 0 0 hp) (by decide) cBits hp).2.2 i⟩

private theorem arcSliceExtS7A_eq (C : List Nat) (iStart iEnd : Nat) (hpos : 0 < C.length ∨ 0 < iStart) :
    arcSliceExtS7A (appendFast C [natGet C 0]) iStart iEnd = arcSliceFast C iStart iEnd := by
  unfold arcSliceExtS7A; rw [takeS7AK_eq, dropS7AK_eq]
  cases C with
  | nil =>
    rcases hpos with h0 | hi; cases h0
    cases iStart with
    | zero => cases hi
    | succ k =>
      unfold arcSliceFast; have hd : dropFast (k + 1) (appendFast [] [natGet [] 0]) = [] := by change dropFast k [] = []; cases k <;> rfl
      rw [hd]; cases (iEnd - (k + 1) + 1) <;> rfl
  | cons _ _ => unfold arcSliceFast; rfl

private theorem appendFast_nil_s7a (xs : List Nat) : appendFast xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

private theorem applyContactsExtS7A_eq (C : List Nat) (cBits : Nat)
    (hc : ∀ i, cGet4S7A cBits i = natGet C i) (cs : List (Nat × Nat))
    (lastCi nextV : Nat) (faceAcc : List Nat) (holesAcc : List (List Nat))
    (hpos : 1 ≤ lastCi) (hinc : ∀ cp ∈ cs, lastCi < cp.1) (hord : cs.Pairwise (fun a b => a.1 < b.1)) :
    applyContactsExtS7A (appendFast C [natGet C 0]) cBits cs lastCi nextV faceAcc holesAcc =
      applyContactsFast C cs lastCi nextV faceAcc holesAcc := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => rfl
  | cons cp rest ih =>
    rcases cp with ⟨nextCi, p⟩
    have hlt : lastCi < nextCi := hinc (nextCi, p) (by simp)
    have hord' : rest.Pairwise (fun a b => a.1 < b.1) := (List.pairwise_cons.mp hord).2
    have hinc' : ∀ cp' ∈ rest, nextCi < cp'.1 := (List.pairwise_cons.mp hord).1
    have hstep1 : applyContactsExtS7A (appendFast C [natGet C 0]) cBits ((nextCi, p) :: rest) lastCi nextV faceAcc holesAcc =
        let vNext := cGet4S7A cBits nextCi
        let faceAcc' := Bool.rec (appendS7AK (appendS7AK faceAcc (freshRangeK p nextV)) [vNext])
          (appendS7AK faceAcc [vNext]) (Nat.beq p 0)
        let holesAcc' := Bool.rec (appendS7AK holesAcc [appendS7AK (arcSliceExtS7A (appendFast C [natGet C 0]) lastCi nextCi) (freshRangeRevK p nextV [])])
          (Bool.rec (appendS7AK holesAcc [arcSliceExtS7A (appendFast C [natGet C 0]) lastCi nextCi]) holesAcc (Nat.beq nextCi (Nat.add lastCi 1)))
          (Nat.beq p 0)
        applyContactsExtS7A (appendFast C [natGet C 0]) cBits rest nextCi (Nat.add nextV p) faceAcc' holesAcc' := rfl
    have hstep2 : applyContactsFast C ((nextCi, p) :: rest) lastCi nextV faceAcc holesAcc =
        applyContactsFast C rest nextCi (nextV + p)
          (appendFast (appendFast faceAcc (freshRangeFastAux nextV p)) [natGet C nextCi])
          (if Nat.beq p 0 && Nat.beq nextCi (lastCi + 1) then holesAcc
           else appendFast holesAcc [appendFast (arcSliceFast C lastCi nextCi) (freshRangeRevAux nextV p [])]) := rfl
    rw [hstep1, hstep2]; dsimp only
    rw [hc nextCi, arcSliceExtS7A_eq C lastCi nextCi (Or.inr (by omega)), freshRangeK_eq, freshRangeRevK_eq]
    simp only [appendS7AK_eq]
    have hface : Bool.rec (appendFast (appendFast faceAcc (freshRangeFastAux nextV p)) [natGet C nextCi])
        (appendFast faceAcc [natGet C nextCi]) (Nat.beq p 0) =
        appendFast (appendFast faceAcc (freshRangeFastAux nextV p)) [natGet C nextCi] := by
      cases hp0 : Nat.beq p 0; rfl
      have := Nat.eq_of_beq_eq_true hp0; subst this; simp [freshRangeFastAux, appendFast_nil_s7a]
    have hholes : Bool.rec (appendFast holesAcc [appendFast (arcSliceFast C lastCi nextCi) (freshRangeRevAux nextV p [])])
        (Bool.rec (appendFast holesAcc [arcSliceFast C lastCi nextCi]) holesAcc (Nat.beq nextCi (Nat.add lastCi 1))) (Nat.beq p 0) =
        (if (Nat.beq p 0 && Nat.beq nextCi (lastCi + 1)) = true then holesAcc
         else appendFast holesAcc [appendFast (arcSliceFast C lastCi nextCi) (freshRangeRevAux nextV p [])]) := by
      cases hp0 : Nat.beq p 0; rfl
      have := Nat.eq_of_beq_eq_true hp0; subst this; cases Nat.beq nextCi (lastCi + 1) <;> simp [freshRangeRevAux, appendFast_nil_s7a]
    rw [hface, hholes]
    exact ih nextCi (nextV + p) _ _ (by omega) hinc' hord'

theorem applyPeelSpecExtS7A_eq (P : PeelState) (C : List Nat) (cBits m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat) (contacts : List (Nat × Nat)) (pClose : Nat)
    (hc : ∀ i, cGet4S7A cBits i = natGet C i) (hc0 : c0 = natGet C 0) (hc1 : c1 = natGet C 1)
    (hm : m = listLenAux C 0)
    (hinc : ∀ cp ∈ contacts, 1 < cp.1) (hord : contacts.Pairwise (fun a b => a.1 < b.1)) :
    applyPeelSpecExtS7A P (appendFast C [c0]) cBits m holesRest c0 c1 contacts pClose =
      applyPeelSpecFastC P C m holesRest c0 c1 ⟨contacts, pClose⟩ := by
  unfold applyPeelSpecExtS7A applyPeelSpecFastC; subst hc0; subst hc1; subst hm
  rw [freshRangeK_eq, freshRangeRevK_eq]
  have hite_f : ∀ fa nv', Bool.rec (appendFast fa (freshRangeFastAux nv' pClose)) fa (Nat.beq pClose 0) =
      if Nat.beq pClose 0 = true then fa else appendFast fa (freshRangeFastAux nv' pClose) := fun _ _ => by cases Nat.beq pClose 0 <;> rfl
  cases contacts with
  | nil =>
    dsimp only; rw [arcSliceExtS7A_eq C 1 (listLenAux C 0) (Or.inr (by decide))]; simp only [appendS7AK_eq]; rw [hite_f]
    have hs : Bool.rec [appendFast (arcSliceFast C 1 (listLenAux C 0)) (freshRangeRevAux P.nv pClose [])]
        (Bool.rec [arcSliceFast C 1 (listLenAux C 0)] [] (Nat.beq (listLenAux C 0) 2)) (Nat.beq pClose 0) =
        (if (Nat.beq pClose 0 && Nat.beq (listLenAux C 0) 2) = true then []
         else if Nat.beq pClose 0 = true then [arcSliceFast C 1 (listLenAux C 0)]
         else [appendFast (arcSliceFast C 1 (listLenAux C 0)) (freshRangeRevAux P.nv pClose [])]) := by
      cases Nat.beq pClose 0 <;> cases Nat.beq (listLenAux C 0) 2 <;> rfl
    rw [hs]; cases hpc : Nat.beq pClose 0; rfl
    have hp0 := Nat.eq_of_beq_eq_true hpc; subst hp0
    cases hlen : Nat.beq (listLenAux C 0) 2 <;> simp [applyContactsFast, freshRangeFastAux, freshRangeRevAux, appendFast_nil_s7a, hlen] <;> try rfl
  | cons hd tl =>
    dsimp only; rw [applyContactsExtS7A_eq C cBits hc (hd :: tl) 1 P.nv [natGet C 0, natGet C 1] [] (by decide) hinc hord]
    have hlast_le : ∀ (cs' : List (Nat × Nat)) (lc nv : Nat) (fa : List Nat) (ha : List (List Nat)),
        1 ≤ lc → (∀ cp ∈ cs', lc < cp.1) → cs'.Pairwise (fun a b => a.1 < b.1) → 1 ≤ (applyContactsFast C cs' lc nv fa ha).1 := fun cs' => by
      induction cs' with | nil => exact fun _ _ _ _ h _ _ => h | cons cp' _ ih' =>
        intro lc nv fa ha _ hi ho; rcases cp' with ⟨nci, pp⟩
        exact ih' nci (nv + pp) _ _ (by have := hi (nci, pp) (by simp); omega) (List.pairwise_cons.mp ho).1 (List.pairwise_cons.mp ho).2
    have hlast := hlast_le (hd :: tl) 1 P.nv [natGet C 0, natGet C 1] [] (by decide) hinc hord
    generalize applyContactsFast C (hd :: tl) 1 P.nv [natGet C 0, natGet C 1] [] = r at hlast ⊢
    rcases r with ⟨lastCi, nextV, faceAcc, holesAcc⟩; dsimp only at hlast ⊢
    rw [arcSliceExtS7A_eq C lastCi (listLenAux C 0) (Or.inr hlast)]; simp only [appendS7AK_eq]; rw [freshRangeK_eq, freshRangeRevK_eq] at *; rw [hite_f]
    have hs : Bool.rec (appendFast holesAcc [appendFast (arcSliceFast C lastCi (listLenAux C 0)) (freshRangeRevAux nextV pClose [])])
        (Bool.rec (appendFast holesAcc [arcSliceFast C lastCi (listLenAux C 0)]) holesAcc (Nat.beq (listLenAux C 0) (Nat.add lastCi 1))) (Nat.beq pClose 0) =
        (if (Nat.beq pClose 0 && Nat.beq (listLenAux C 0) (lastCi + 1)) = true then holesAcc
         else if Nat.beq pClose 0 = true then appendFast holesAcc [arcSliceFast C lastCi (listLenAux C 0)]
         else appendFast holesAcc [appendFast (arcSliceFast C lastCi (listLenAux C 0)) (freshRangeRevAux nextV pClose [])]) := by
      cases Nat.beq pClose 0 <;> cases Nat.beq (listLenAux C 0) (Nat.add lastCi 1) <;> rfl
    have hf0 : appendFast faceAcc (freshRangeFastAux nextV pClose) =
        if Nat.beq pClose 0 = true then faceAcc else appendFast faceAcc (freshRangeFastAux nextV pClose) := by
      cases h0 : Nat.beq pClose 0; rfl; have hp0 := Nat.eq_of_beq_eq_true h0; subst hp0; exact appendFast_nil_s7a faceAcc
    rw [hs, ← hf0]; cases hpc : Nat.beq pClose 0; rfl
    have hp0 := Nat.eq_of_beq_eq_true hpc; subst hp0
    cases Nat.beq (listLenAux C 0) (lastCi + 1) <;> simp [freshRangeFastAux, freshRangeRevAux, appendFast_nil_s7a]

private theorem isRotEq3S7A_eq (a b c x y z : Nat) : isRotEq3S7A a b c x y z = isRotEqFast [a, b, c] [x, y, z] := by
  have hr : isRotEqFast [a, b, c] [x, y, z] =
      ((Nat.beq a x && Nat.beq b y && Nat.beq c z) || (Nat.beq a y && Nat.beq b z && Nat.beq c x) ||
       (Nat.beq a z && Nat.beq b x && Nat.beq c y)) := rfl
  have hb3 : ∀ u v w : Bool, Bool.rec false (Bool.rec false w v) u = (u && v && w) := fun u v w => by cases u <;> cases v <;> cases w <;> rfl
  rw [hr]; unfold isRotEq3S7A; simp only [hb3]
  cases (Nat.beq a x && Nat.beq b y && Nat.beq c z) <;> cases (Nat.beq a y && Nat.beq b z && Nat.beq c x) <;> cases (Nat.beq a z && Nat.beq b x && Nat.beq c y) <;> rfl

private theorem isRotEq4S7A_eq (a b c d x y z w : Nat) : isRotEq4S7A a b c d x y z w = isRotEqFast [a, b, c, d] [x, y, z, w] := by
  have hr : isRotEqFast [a, b, c, d] [x, y, z, w] =
      ((Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w) || (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d x) ||
       (Nat.beq a z && Nat.beq b w && Nat.beq c x && Nat.beq d y) || (Nat.beq a w && Nat.beq b x && Nat.beq c y && Nat.beq d z)) := rfl
  have hb4 : ∀ u v p q : Bool, Bool.rec false (Bool.rec false (Bool.rec false q p) v) u = (u && v && p && q) := fun u v p q => by cases u <;> cases v <;> cases p <;> cases q <;> rfl
  rw [hr]; unfold isRotEq4S7A; simp only [hb4]
  cases (Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w) <;> cases (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d x) <;>
    cases (Nat.beq a z && Nat.beq b w && Nat.beq c x && Nat.beq d y) <;> cases (Nat.beq a w && Nat.beq b x && Nat.beq c y && Nat.beq d z) <;> rfl

private theorem isRotEq5S7A_eq (a b c d e x y z w u : Nat) :
    isRotEq5S7A a b c d e x y z w u = isRotEqFast [a, b, c, d, e] [x, y, z, w, u] := by
  have hr : isRotEqFast [a, b, c, d, e] [x, y, z, w, u] =
      ((Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w && Nat.beq e u) ||
       (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d u && Nat.beq e x) ||
       (Nat.beq a z && Nat.beq b w && Nat.beq c u && Nat.beq d x && Nat.beq e y) ||
       (Nat.beq a w && Nat.beq b u && Nat.beq c x && Nat.beq d y && Nat.beq e z) ||
       (Nat.beq a u && Nat.beq b x && Nat.beq c y && Nat.beq d z && Nat.beq e w)) := rfl
  have hb5 : ∀ p1 p2 p3 p4 p5 : Bool, Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false p5 p4) p3) p2) p1 = (p1 && p2 && p3 && p4 && p5) := by
    intro p1 p2 p3 p4 p5; cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> rfl
  rw [hr]; unfold isRotEq5S7A; simp only [hb5]
  cases (Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w && Nat.beq e u) <;>
    cases (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d u && Nat.beq e x) <;>
    cases (Nat.beq a z && Nat.beq b w && Nat.beq c u && Nat.beq d x && Nat.beq e y) <;>
    cases (Nat.beq a w && Nat.beq b u && Nat.beq c x && Nat.beq d y && Nat.beq e z) <;>
    cases (Nat.beq a u && Nat.beq b x && Nat.beq c y && Nat.beq d z && Nat.beq e w) <;> rfl

private theorem isRotEq6S7A_eq (a b c d e f x y z w u v : Nat) :
    isRotEq6S7A a b c d e f x y z w u v = isRotEqFast [a, b, c, d, e, f] [x, y, z, w, u, v] := by
  have hr : isRotEqFast [a, b, c, d, e, f] [x, y, z, w, u, v] =
      ((Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w && Nat.beq e u && Nat.beq f v) ||
       (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d u && Nat.beq e v && Nat.beq f x) ||
       (Nat.beq a z && Nat.beq b w && Nat.beq c u && Nat.beq d v && Nat.beq e x && Nat.beq f y) ||
       (Nat.beq a w && Nat.beq b u && Nat.beq c v && Nat.beq d x && Nat.beq e y && Nat.beq f z) ||
       (Nat.beq a u && Nat.beq b v && Nat.beq c x && Nat.beq d y && Nat.beq e z && Nat.beq f w) ||
       (Nat.beq a v && Nat.beq b x && Nat.beq c y && Nat.beq d z && Nat.beq e w && Nat.beq f u)) := rfl
  have hb6 : ∀ p1 p2 p3 p4 p5 p6 : Bool, Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false p6 p5) p4) p3) p2) p1 = (p1 && p2 && p3 && p4 && p5 && p6) := by
    intro p1 p2 p3 p4 p5 p6; cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> rfl
  rw [hr]; unfold isRotEq6S7A; simp only [hb6]
  cases (Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w && Nat.beq e u && Nat.beq f v) <;>
    cases (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d u && Nat.beq e v && Nat.beq f x) <;>
    cases (Nat.beq a z && Nat.beq b w && Nat.beq c u && Nat.beq d v && Nat.beq e x && Nat.beq f y) <;>
    cases (Nat.beq a w && Nat.beq b u && Nat.beq c v && Nat.beq d x && Nat.beq e y && Nat.beq f z) <;>
    cases (Nat.beq a u && Nat.beq b v && Nat.beq c x && Nat.beq d y && Nat.beq e z && Nat.beq f w) <;>
    cases (Nat.beq a v && Nat.beq b x && Nat.beq c y && Nat.beq d z && Nat.beq e w && Nat.beq f u) <;> rfl

private theorem checkFacesMapBitsS7A_imp (permBits : Nat) (fs2 : List (List Nat)) (mir : Bool)
    (fs1 : List (List Nat)) (idxs : List Nat)
    (h : checkFacesMapBitsS7A permBits fs2 mir fs1 idxs = true) :
    checkFacesMapBits permBits fs2 mir fs1 idxs = true := by
  induction fs1 generalizing idxs with
  | nil => cases idxs <;> first | rfl | cases h
  | cons f1 rest1 ih =>
    cases idxs with
    | nil => cases h
    | cons idx restIdx =>
      unfold checkFacesMapBitsS7A at h; dsimp only at h
      rw [listGetOptS7AK_eq] at h; unfold checkFacesMapBits
      cases hget : listGetOpt fs2 idx with
      | none => rw [hget] at h; cases h
      | some f2 =>
        rw [hget] at h; dsimp only at h ⊢
        have hok_split : ∀ (b c : Bool), Bool.rec false c b = true → b = true ∧ c = true := fun b c hb => by cases b <;> cases c <;> simp_all
        obtain ⟨hok, hrest⟩ := hok_split _ _ h
        have hfb_imp : isRotEqFastK (mapPermBitsK permBits f1) (Bool.rec f2 (revFastK f2) mir) = true →
            isRotEqFast (mapPermBits permBits f1) (if mir = true then revFast f2 else f2) = true := fun hfb => by
          rw [revFastK_eq, mapPermBitsK_eq, bool_rec_eq_ite] at hfb; exact isRotEqFastK_imp_isRotEqFast _ _ hfb
        have hspec : isRotEqFast (mapPermBits permBits f1) (if mir = true then revFast f2 else f2) = true := by
          rcases f1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
          · cases hok
          · cases hok
          · cases hok
          · rcases f2 with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> try cases hok
            dsimp only at hok; simp only [permBitsGetS7AK_eq, isRotEq3S7A_eq] at hok
            have hmp : mapPermBits permBits [a, b, c] = [permBitsGet permBits a, permBitsGet permBits b, permBitsGet permBits c] := rfl
            rw [hmp]; cases mir <;> exact hok
          · rcases f2 with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | _⟩⟩⟩⟩ <;> try cases hok
            dsimp only at hok; simp only [permBitsGetS7AK_eq, isRotEq4S7A_eq] at hok
            have hmp : mapPermBits permBits [a, b, c, d] = [permBitsGet permBits a, permBitsGet permBits b, permBitsGet permBits c, permBitsGet permBits d] := rfl
            rw [hmp]; cases mir <;> exact hok
          · rcases f2 with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | _⟩⟩⟩⟩⟩ <;> try cases hok
            dsimp only at hok; simp only [permBitsGetS7AK_eq, isRotEq5S7A_eq] at hok
            have hmp : mapPermBits permBits [a, b, c, d, e] = [permBitsGet permBits a, permBitsGet permBits b, permBitsGet permBits c, permBitsGet permBits d, permBitsGet permBits e] := rfl
            rw [hmp]; cases mir <;> exact hok
          · rcases f2 with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨v, _ | _⟩⟩⟩⟩⟩⟩ <;> try cases hok
            dsimp only at hok; simp only [permBitsGetS7AK_eq, isRotEq6S7A_eq] at hok
            have hmp : mapPermBits permBits [a, b, c, d, e, g] = [permBitsGet permBits a, permBitsGet permBits b, permBitsGet permBits c, permBitsGet permBits d, permBitsGet permBits e, permBitsGet permBits g] := rfl
            rw [hmp]; cases mir <;> exact hok
          · exact hfb_imp hok
        rw [hspec]; exact ih restIdx hrest

private theorem isNodupNibbles4S7A_aux (n mask code : Nat)
    (h : isNodupNibbles4S7A n mask code = true) :
    (∀ y ∈ unpackNibbles4 n code, Nat.testBit mask y = false) ∧ listNodupNat (unpackNibbles4 n code) = true := by
  induction n generalizing mask code with
  | zero => exact ⟨(fun _ hy => by cases hy), rfl⟩
  | succ k ih =>
    unfold isNodupNibbles4S7A at h; dsimp only at h
    have hbit : Nat.beq (Nat.land mask (Nat.shiftLeft 1 (Nat.land code 15))) 0 = true := by
      cases hb : Nat.beq (Nat.land mask (Nat.shiftLeft 1 (Nat.land code 15))) 0; change Bool.rec false _ (Nat.beq _ 0) = true at h; rw [hb] at h; cases h; rfl
    have htb_m : Nat.testBit mask (Nat.land code 15) = false := by
      have hbit' := hbit; rw [land_pow2_eq_zero_iff, nat_shiftLeft_eq, Nat.one_mul] at hbit'; rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hdec : decide ((mask / 2 ^ (Nat.land code 15)) % 2 = 1) with
      | false => rfl
      | true => have hm1 : (mask.div (2 ^ (Nat.land code 15))).mod 2 = 1 := of_decide_eq_true hdec; rw [show Nat.beq ((mask.div (2 ^ (Nat.land code 15))).mod 2) 1 = true by rw [hm1]; rfl] at hbit'; cases hbit'
    have hrec := ih _ _ (by change Bool.rec false _ (Nat.beq _ 0) = true at h; rw [hbit] at h; exact h)
    have hrest_tb : ∀ y ∈ unpackNibbles4 k (Nat.div code 16), Nat.testBit mask y = false ∧ y ≠ Nat.land code 15 := fun y hy => by
      rw [← shiftRight_4_eq_div16] at hy; have h1 := hrec.1 y hy
      rw [show Nat.add mask (Nat.shiftLeft 1 (Nat.land code 15)) = mask + 2 ^ (Nat.land code 15) by rw [nat_shiftLeft_eq, Nat.one_mul]; rfl,
        testBit_add_two_pow_of_false mask (Nat.land code 15) y htb_m] at h1
      cases hm : Nat.testBit mask y <;> cases hd : decide (y = Nat.land code 15) <;> simp_all
    refine ⟨fun y hy => ?_, ?_⟩
    · unfold unpackNibbles4 at hy; rcases List.mem_cons.mp hy with rfl | hy'; rw [← land_15_eq_mod16]; exact htb_m; exact (hrest_tb y hy').1
    · unfold unpackNibbles4 listNodupNat
      have hnot : natContains (code % 16) (unpackNibbles4 k (code / 16)) = false := by
        cases hc : natContains (code % 16) (unpackNibbles4 k (code / 16)); rfl; exfalso
        have hmem : ∀ (l : List Nat), natContains (code % 16) l = true → code % 16 ∈ l := fun l => by
          induction l with | nil => intro h0; cases h0 | cons z zs ihz =>
            intro h0; unfold natContains at h0; cases hz : Nat.beq (code % 16) z
            · rw [hz] at h0; exact List.mem_cons_of_mem z (ihz h0)
            · have hzeq := Nat.eq_of_beq_eq_true hz; subst hzeq; exact List.mem_cons_self
        exact (hrest_tb _ (hmem _ hc)).2 (by rw [land_15_eq_mod16]; rfl)
      change (if natContains (code.mod 16) (unpackNibbles4 k (code.div 16)) = true then false else listNodupNat (unpackNibbles4 k (code.div 16))) = true
      rw [show natContains (code.mod 16) (unpackNibbles4 k (code.div 16)) = false from hnot, ← shiftRight_4_eq_div16]; exact hrec.2

theorem checkArchLeafS7AFast_imp (arch : ArchTree) (archDepth : Nat) (P : PeelState)
    (archIdx permBits : Nat) (fmF : List Nat) (mir : Bool)
    (hcode : permBits < 2 ^ (4 * P.nv))
    (h : checkArchLeafS7AFast arch archDepth P archIdx permBits fmF mir = true) :
    checkArchLeaf arch archDepth P archIdx (unpackNibbles4 P.nv permBits) fmF mir = true := by
  unfold checkArchLeafS7AFast at h; unfold checkArchLeaf
  cases hholes : P.holes with
  | cons _ _ => rw [hholes] at h; cases h
  | nil =>
    rw [hholes] at h; dsimp only at h ⊢; rw [archGetAtK_eq] at h
    cases hget : arch.getAt archDepth archIdx with
    | none => rw [hget] at h; cases h
    | some a =>
      rw [hget] at h; dsimp only at h ⊢
      have hsp : ∀ b c : Bool, Bool.rec false c b = true → b = true ∧ c = true := fun b c hb => by cases b <;> cases c <;> simp_all
      obtain ⟨hnd, h⟩ := hsp _ _ h
      rw [listLenS7AK_eq, listLenS7AK_eq, isPermOfRangeK_eq] at h
      obtain ⟨h1, h⟩ := hsp _ _ h; obtain ⟨h2, h⟩ := hsp _ _ h
      have hlen : listLenAux (unpackNibbles4 P.nv permBits) 0 = P.nv := by rw [listLenAux_eq_len, Nat.zero_add, unpackNibbles4_len]
      have hnodup := (isNodupNibbles4S7A_aux P.nv 0 permBits hnd).2
      have hfaces := checkFacesMapBits_imp_checkFacesMap P.nv permBits hcode a mir P.finals fmF
        (checkFacesMapBitsS7A_imp permBits a mir P.finals fmF h)
      simp [hlen, hnodup, h1, h2, hfaces]

theorem checkPeelIsoBitsS7AFast_imp (P1 P2 : PeelState) (permBits : Nat) (fmF fmH : List Nat) (mir : Bool)
    (h : checkPeelIsoBitsS7AFast P1 P2 permBits fmF fmH mir = true) :
    checkPeelIsoBits P1 P2 permBits fmF fmH mir = true := by
  unfold checkPeelIsoBitsS7AFast at h; unfold checkPeelIsoBits; dsimp only at h ⊢
  rw [isPermBitsK_eq, listLenS7AK_eq, listLenS7AK_eq, isPermOfRangeK_eq,
      listLenS7AK_eq, listLenS7AK_eq, isPermOfRangeK_eq] at h
  have hsp : ∀ b c : Bool, Bool.rec false c b = true → b = true ∧ c = true := fun b c hb => by cases b <;> cases c <;> simp_all
  obtain ⟨h1, h⟩ := hsp _ _ h; obtain ⟨h2, h⟩ := hsp _ _ h; obtain ⟨h3, h⟩ := hsp _ _ h
  obtain ⟨h4, h⟩ := hsp _ _ h; obtain ⟨h5, h⟩ := hsp _ _ h; obtain ⟨h6, h⟩ := hsp _ _ h; obtain ⟨h7, h8⟩ := hsp _ _ h
  simp only [h1, h2, h3, h4, h5, h6, checkFacesMapBitsS7A_imp _ _ _ _ _ h7, checkFacesMapBitsS7A_imp _ _ _ _ _ h8, Bool.true_and]

/-! ## §5b Incremental State Invariant, Fast Pruning & Split/Loop/Dag Soundness -/

/-- Convert one optimized replay frame to the certificate specification's frame representation. -/
def frameToSpec : DagFrameS7A → StaticDagFrame
  | .todo P _ _ _ _ _ => .todo P
  | .todoSlow P => .todo P
  | .commit slot P => .commit slot P

/-- Convert the optimized replay stack to the specification's frame representation. -/
def mapFrameToSpec (fs : List DagFrameS7A) : List StaticDagFrame :=
  fs.map frameToSpec

theorem mapFrameToSpec_append (a b : List DagFrameS7A) :
    mapFrameToSpec (appendFast a b) = appendFast (mapFrameToSpec a) (mapFrameToSpec b) := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact congrArg (frameToSpec x :: ·) ih

theorem mapFrameToSpec_mapTodoSlow (fs : List StaticDagFrame) :
    mapFrameToSpec (mapTodoSlowS7A fs) = fs := by
  induction fs with
  | nil => rfl
  | cons fr xs ih =>
    cases fr with
    | todo P => exact congrArg (StaticDagFrame.todo P :: ·) ih
    | commit s P => exact congrArg (StaticDagFrame.commit s P :: ·) ih

/-- Relate the packed face count, score, incidence data, adjacency and face mask to the explicit
faces. -/
def StateInvList (nv : Nat) (fs : List (List Nat)) (nf fsq vc adj fmask : Nat) : Prop :=
  nv < 16 ∧
  nf = fs.length ∧ nf < 32 ∧
  AllFacesValid36 fs ∧
  fsq = faceSqSum fs ∧
  vc < 2 ^ 256 ∧
  vc = (scanFinalsGmp fs 0 0).2 ∧
  (∀ v, getVCGmp vc v = vCountFinalsAux v fs 0 0 0 0) ∧
  adj = buildAdjGmp fs 0 ∧
  (∀ v i, i < 32 → Nat.testBit fmask (32 * v + i) = true → v < 16 ∧ i < nf) ∧
  (∀ u v, u < 16 → v < 16 → fmaskDisjointS7A fmask u v = noListContainsBoth u v fs)

/-- Relate the packed replay data to the explicit faces of the peeling state. -/
def StateInv (P : PeelState) (nf fsq vc adj fmask : Nat) : Prop :=
  StateInvList P.nv P.finals nf fsq vc adj fmask

/-- Require the packed-state invariant of each applicable frame on the replay stack. -/
def FramesInv (frames : List DagFrameS7A) : Prop :=
  ∀ fr ∈ frames, match fr with
    | .todo P nf fsq vc adj fmask => StateInv P nf fsq vc adj fmask
    | _ => True

theorem framesInv_append {a b : List DagFrameS7A} (ha : FramesInv a) (hb : FramesInv b) :
    FramesInv (appendFast a b) := by
  intro fr hfr
  rcases mem_appendFast_iff.mp hfr with h1 | h2
  · exact ha fr h1
  · exact hb fr h2

theorem framesInv_mapTodoSlow (fs : List StaticDagFrame) :
    FramesInv (mapTodoSlowS7A fs) := by
  intro fr hfr
  induction fs with
  | nil => cases hfr
  | cons f xs ih =>
    cases f with
    | todo P =>
      change fr ∈ DagFrameS7A.todoSlow P :: mapTodoSlowS7A xs at hfr
      rcases List.mem_cons.mp hfr with rfl | h
      · trivial
      · exact ih h
    | commit s P =>
      change fr ∈ DagFrameS7A.commit s P :: mapTodoSlowS7A xs at hfr
      rcases List.mem_cons.mp hfr with rfl | h
      · trivial
      · exact ih h

private theorem addEdgeAdjS7A_eq (adj u v : Nat) :
    addEdgeAdjS7A adj u v =
      Nat.lor adj (Nat.lor (adjacencyPairBit u v) (adjacencyPairBit v u)) := by
  unfold addEdgeAdjS7A
  rw [shiftLeft_4_eq_mul16, shiftLeft_4_eq_mul16, pow2_256_eq_shift, pow2_256_eq_shift, nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul, Nat.one_mul]

private theorem shiftLeft_lor_nat (x y s : Nat) :
    Nat.shiftLeft (Nat.lor x y) s = Nat.lor (Nat.shiftLeft x s) (Nat.shiftLeft y s) := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((x ||| y) <<< s).testBit i = ((x <<< s) ||| (y <<< s)).testBit i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h : i ≥ s
  · simp [h, Nat.testBit_or]
  · simp [h]

private theorem shiftLeft_1_row_bit (u v : Nat) :
    Nat.shiftLeft (Nat.shiftLeft 1 v) (Nat.mul 16 u) = adjacencyPairBit u v := by
  rw [pow2_256_eq_shift, nat_shiftLeft_eq, nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm v]; rfl

private theorem fmaskDisjointS7A_iff (fm a b : Nat) :
    fmaskDisjointS7A fm a b = true ↔
      ∀ i < 32, !(Nat.testBit fm (32 * a + i) && Nat.testBit fm (32 * b + i)) = true := by
  unfold fmaskDisjointS7A; dsimp only
  rw [shiftLeft_5_eq_mul32, shiftLeft_5_eq_mul32, land_4294967295_eq_mod, land_4294967295_eq_mod, shiftRight_eq_div_shift, shiftRight_eq_div_shift,
    nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul, Nat.one_mul]
  have hmask : ∀ z i, ((fm / 2 ^ (32 * z)) % 2 ^ 32).testBit i =
      (decide (i < 32) && Nat.testBit fm (32 * z + i)) := fun z i => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hz_tb : ∀ n, Nat.beq n 0 = true ↔ ∀ i, Nat.testBit n i = false := fun n => by
    rw [Nat.beq_eq]
    exact ⟨fun h i => by subst h; exact Nat.zero_testBit i,
      fun h => Nat.eq_of_testBit_eq fun i => by rw [h i, Nat.zero_testBit]⟩
  change Nat.beq (Nat.land ((fm / 2 ^ (32 * a)) % 2 ^ 32) ((fm / 2 ^ (32 * b)) % 2 ^ 32)) 0 = true ↔ _
  rw [hz_tb]; constructor
  · intro h i hi
    have := h i
    change ((fm / 2 ^ (32 * a)) % 2 ^ 32 &&& (fm / 2 ^ (32 * b)) % 2 ^ 32).testBit i = false at this
    rw [Nat.testBit_and, hmask a i, hmask b i, decide_eq_true hi, Bool.true_and, Bool.true_and] at this
    simp [this]
  · intro h i
    change ((fm / 2 ^ (32 * a)) % 2 ^ 32 &&& (fm / 2 ^ (32 * b)) % 2 ^ 32).testBit i = false
    rw [Nat.testBit_and, hmask a i, hmask b i]
    by_cases hi : i < 32
    · have := h i hi; simp only [decide_eq_true hi, Bool.true_and, Bool.not_eq_true'] at this ⊢
      rcases Bool.and_eq_false_iff.mp this with ha | hb
      · simp [ha]
      · simp [hb]
    · simp [decide_eq_false hi]

private theorem addFaceVerts_fmask_ok (vs : List Nat) (fs : List (List Nat)) (nf fmask : Nat)
    (hnf : nf < 31) (h16 : ∀ v ∈ vs, v < 16)
    (hf_bnd : ∀ v i, i < 32 → Nat.testBit fmask (32 * v + i) = true → v < 16 ∧ i < nf)
    (hf_disj : ∀ u v, u < 16 → v < 16 → fmaskDisjointS7A fmask u v = noListContainsBoth u v fs) :
    let addM := vs.foldr (fun v acc => Nat.lor (Nat.shiftLeft (Nat.shiftLeft 1 nf) (32 * v)) acc) 0
    let fmask' := Nat.lor fmask addM
    (∀ v i, i < 32 → Nat.testBit fmask' (32 * v + i) = true → v < 16 ∧ i < nf + 1) ∧
    (∀ u v, u < 16 → v < 16 → fmaskDisjointS7A fmask' u v = noListContainsBoth u v (vs :: fs)) := by
  intro addM fmask'
  have hadd_tb : ∀ w, Nat.testBit addM w = true ↔ ∃ v ∈ vs, w = 32 * v + nf := fun w => by
    induction vs with
    | nil => simp [addM]
    | cons a rest ih =>
      have h1 : Nat.testBit (Nat.shiftLeft (Nat.shiftLeft 1 nf) (32 * a)) w = true ↔ w = 32 * a + nf := by
        rw [nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul, ← Nat.pow_add, Nat.testBit_two_pow, decide_eq_true_eq, Nat.add_comm nf]; exact eq_comm
      dsimp only [addM] at ih ⊢; simp only [List.foldr_cons, testBit_lor_nat, Bool.or_eq_true, h1, ih (fun v hv => h16 v (List.mem_cons_of_mem _ hv))]
      exact ⟨fun h => by rcases h with rfl | ⟨v, hv, hw⟩; exact ⟨a, List.mem_cons_self, rfl⟩; exact ⟨v, List.mem_cons_of_mem _ hv, hw⟩,
        fun ⟨v, hv, hw⟩ => by rcases List.mem_cons.mp hv with rfl | hr; exact Or.inl hw; exact Or.inr ⟨v, hr, hw⟩⟩
  have hfm'_tb : ∀ v i, i < 32 → Nat.testBit fmask' (32 * v + i) = true → v < 16 ∧ i < nf + 1 := fun v i hi32 htb => by
    rw [testBit_lor_nat, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · have hb := hf_bnd v i hi32 h1; exact ⟨hb.1, by omega⟩
    · rcases (hadd_tb _).mp h2 with ⟨u, hu, heq⟩; have hu16 := h16 u hu; exact ⟨by omega, by omega⟩
  have hmem_nc : ∀ x l, natContains x l = true ↔ x ∈ l := fun x l => by
    induction l with | nil => simp [natContains] | cons y _ ih =>
      unfold natContains; cases hb : Nat.beq x y; simp [ih, show x ≠ y from fun h => by subst h; simp at hb]; simp [Nat.eq_of_beq_eq_true hb]
  have hadd_mem : ∀ z i, i < 32 → addM.testBit (32 * z + i) = true → z ∈ vs ∧ i = nf := fun z i hi32 ht => by
    rcases (hadd_tb _).mp ht with ⟨w, hw, heq⟩; have hw16 := h16 w hw; exact ⟨(show z = w by omega) ▸ hw, by omega⟩
  refine ⟨hfm'_tb, fun u v hu16 hv16 => Bool.eq_iff_iff.mpr ?_⟩
  rw [fmaskDisjointS7A_iff fmask' u v, (show noListContainsBoth u v (vs :: fs) = true ↔ !(natContains u vs && natContains v vs) = true ∧ noListContainsBoth u v fs = true by
      change (if (natContains u vs && natContains v vs) = true then false else noListContainsBoth u v fs) = true ↔ _; cases natContains u vs <;> cases natContains v vs <;> simp),
    ← hf_disj u v hu16 hv16, fmaskDisjointS7A_iff fmask u v]
  constructor
  · intro h; refine ⟨?_, fun i hi => ?_⟩
    · by_cases hboth : (natContains u vs && natContains v vs) = true
      · rcases Bool.and_eq_true_iff.mp hboth with ⟨huc, hvc⟩; have hnf := h nf (by omega)
        have htu : fmask'.testBit (32 * u + nf) = true := by dsimp only [fmask']; rw [testBit_lor_nat, Bool.or_eq_true]; exact Or.inr ((hadd_tb _).mpr ⟨u, (hmem_nc u vs).mp huc, rfl⟩)
        have htv : fmask'.testBit (32 * v + nf) = true := by dsimp only [fmask']; rw [testBit_lor_nat, Bool.or_eq_true]; exact Or.inr ((hadd_tb _).mpr ⟨v, (hmem_nc v vs).mp hvc, rfl⟩)
        rw [htu, htv] at hnf; cases hnf
      · cases hb : (natContains u vs && natContains v vs) <;> simp_all
    · have hnf := h i hi; dsimp only [fmask'] at hnf; rw [testBit_lor_nat, testBit_lor_nat] at hnf
      cases hfu : fmask.testBit (32 * u + i) <;> cases hfv : fmask.testBit (32 * v + i) <;> simp_all
  · rintro ⟨hno, hold⟩ i hi
    change !(fmask'.testBit (32 * u + i) && fmask'.testBit (32 * v + i)) = true; dsimp only [fmask']; rw [testBit_lor_nat, testBit_lor_nat]
    by_cases hinf : i = nf
    · rw [hinf, Bool.eq_false_iff.mpr fun ht => absurd (hf_bnd u nf (by omega) ht).2 (by omega),
        Bool.eq_false_iff.mpr fun ht => absurd (hf_bnd v nf (by omega) ht).2 (by omega), Bool.false_or, Bool.false_or]
      cases htu : addM.testBit (32 * u + nf) <;> cases htv : addM.testBit (32 * v + nf) <;> try rfl
      exfalso; rw [(hmem_nc u vs).mpr (hadd_mem u nf (by omega) htu).1, (hmem_nc v vs).mpr (hadd_mem v nf (by omega) htv).1] at hno; cases hno
    · rw [Bool.eq_false_iff.mpr fun ht => hinf (hadd_mem u i hi ht).2, Bool.eq_false_iff.mpr fun ht => hinf (hadd_mem v i hi ht).2, Bool.or_false, Bool.or_false]; exact hold i hi

private theorem lor_shiftRight4_zero_lt16 {x y : Nat}
    (h : Nat.beq (Nat.shiftRight (Nat.lor x y) 4) 0 = true) : x < 16 ∧ y < 16 := by
  have hz : Nat.shiftRight (Nat.lor x y) 4 = 0 := Nat.eq_of_beq_eq_true h
  have hdist : Nat.shiftRight (Nat.lor x y) 4 = Nat.lor (Nat.shiftRight x 4) (Nat.shiftRight y 4) := by
    apply Nat.eq_of_testBit_eq; intro i
    change ((x ||| y) >>> 4).testBit i = ((x >>> 4) ||| (y >>> 4)).testBit i
    simp [Nat.testBit_shiftRight, Nat.testBit_or]
  rw [hdist] at hz
  have hzero : ∀ a b, Nat.lor a b = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have htb : ∀ z, (∀ i, Nat.testBit z i = false) → z = 0 := fun z hz =>
      Nat.eq_of_testBit_eq (fun i => by rw [hz i, Nat.zero_testBit])
    refine ⟨htb a (fun i => ?_), htb b (fun i => ?_)⟩
    · have := congrArg (·.testBit i) hab; rw [testBit_lor_nat] at this
      cases ha : a.testBit i <;> simp_all
    · have := congrArg (·.testBit i) hab; rw [testBit_lor_nat] at this
      cases hb : b.testBit i <;> simp_all
  rcases hzero _ _ hz with ⟨hx, hy⟩
  rw [shiftRight_4_eq_div16] at hx hy
  exact ⟨(Nat.div_eq_zero_iff.mp hx).resolve_left (by decide), (Nat.div_eq_zero_iff.mp hy).resolve_left (by decide)⟩

private theorem lor_lt16 {x y : Nat} (h : Nat.lor x y < 16) : x < 16 ∧ y < 16 :=
  lor_shiftRight4_zero_lt16 (by rw [shiftRight_4_eq_div16]; change Nat.beq (Nat.lor x y / 16) 0 = true; rw [Nat.div_eq_of_lt h]; rfl)

private theorem mem_testBit_sumMask (mask x : Nat) (xs : List Nat)
    (hm : ∀ y ∈ xs, Nat.testBit mask y = true)
    (hdisj : Nat.beq (Nat.land mask (Nat.shiftLeft 1 x)) 0 = true) :
    x ∉ xs ∧ (∀ y ∈ x :: xs, Nat.testBit (mask + Nat.shiftLeft 1 x) y = true) := by
  have htb : Nat.testBit mask x = false := by
    have h1 := hdisj
    rw [land_pow2_eq_zero_iff, nat_shiftLeft_eq, Nat.one_mul] at h1
    rw [Nat.testBit_eq_decide_div_mod_eq]
    cases hd : decide ((mask / 2 ^ x) % 2 = 1)
    · rfl
    · have hm1 : (mask.div (2 ^ x)).mod 2 = 1 := of_decide_eq_true hd
      change (!(Nat.beq ((mask.div (2 ^ x)).mod 2) 1)) = true at h1
      rw [hm1] at h1; cases h1
  refine ⟨fun hx => ?_, fun y hy => ?_⟩
  · exfalso; have := hm x hx; rw [htb] at this; cases this
  · rw [nat_shiftLeft_eq, Nat.one_mul, testBit_add_two_pow_of_false mask x y htb]
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp
    · rw [hm y hy']; rfl

private theorem checkNibbleLt15 {vc sh : Nat}
    (h : Nat.beq (Nat.land (Nat.shiftRight vc sh) 15) 15 = false) :
    (vc / 2 ^ sh) % 16 < 15 := by
  rw [shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul, land_15_eq_mod16] at h
  have hlt16 : (vc / 2 ^ sh) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hne : (vc / 2 ^ sh) % 16 ≠ 15 := fun heq => by
    change Nat.beq ((vc.div (2 ^ sh)).mod 16) 15 = false at h
    have heq' : (vc.div (2 ^ sh)).mod 16 = 15 := heq
    rw [heq'] at h; cases h
  omega

private theorem vCountFinalsAux_cons_valid (w k : Nat) (f : List Nat) (fs : List (List Nat))
    (hk : k < 4) (hlen : f.length = k + 3) :
    vCountFinalsAux w (f :: fs) 0 0 0 0 =
      if w ∈ f then addKVCount k (vCountFinalsAux w fs 0 0 0 0) else vCountFinalsAux w fs 0 0 0 0 := by
  rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  · have hk0 : k = 0 := by omega
    subst hk0; rw [vCountFinalsAux.eq_2]; have ha := vCountFinalsAux_step_add w fs 0 0 0 0 1 0 0 0
    by_cases hw : w ∈ [a, b, c] <;> simp_all [Nat.beq_eq, Bool.or_eq_true, addKVCount, Nat.zero_add] <;> (intros; exfalso; simp_all)
  · have hk1 : k = 1 := by omega
    subst hk1; rw [vCountFinalsAux.eq_3]; have ha := vCountFinalsAux_step_add w fs 0 0 0 0 0 1 0 0
    by_cases hw : w ∈ [a, b, c, d] <;> simp_all [Nat.beq_eq, Bool.or_eq_true, addKVCount, Nat.zero_add] <;> (intros; exfalso; simp_all)
  · have hk2 : k = 2 := by omega
    subst hk2; rw [vCountFinalsAux.eq_4]; have ha := vCountFinalsAux_step_add w fs 0 0 0 0 0 0 1 0
    by_cases hw : w ∈ [a, b, c, d, e] <;> simp_all [Nat.beq_eq, Bool.or_eq_true, addKVCount, Nat.zero_add] <;> (intros; exfalso; simp_all)
  · have hk3 : k = 3 := by omega
    subst hk3; rw [vCountFinalsAux.eq_5]; have ha := vCountFinalsAux_step_add w fs 0 0 0 0 0 0 0 1
    by_cases hw : w ∈ [a, b, c, d, e, g] <;> simp_all [Nat.beq_eq, Bool.or_eq_true, addKVCount, Nat.zero_add] <;> (intros; exfalso; simp_all)

private theorem addFaceState_ok (nv nf fsq vc adj fmask k : Nat) (fs : List (List Nat)) (f : List Nat)
    (hinv : StateInvList nv fs nf fsq vc adj fmask) (hnf : nf < 31)
    (hk : k < 4) (hlen : f.length = k + 3) (h16 : ∀ v ∈ f, v < 16) (hnd : f.Nodup)
    (hlt15 : ∀ v ∈ f, (vc / 2 ^ (16 * v + 4 * k)) % 16 < 15)
    (fsq' vc' adj' fm' : Nat)
    (hfsq : fsq' = faceSqSum (f :: fs))
    (hvc : vc' = vc + (f.map (fun v => 2 ^ (16 * v + 4 * k))).sum)
    (hvc_sc : vc' = (scanFinalsGmp (f :: fs) 0 0).2)
    (hadj : adj' = buildAdjGmp (f :: fs) 0)
    (hfm : fm' = Nat.lor fmask (f.foldr (fun v acc => Nat.lor (Nat.shiftLeft (Nat.shiftLeft 1 nf) (32 * v)) acc) 0)) :
    StateInvList nv (f :: fs) (nf + 1) fsq' vc' adj' fm' := by
  rcases hinv with ⟨hnv, rfl, hnf32, h36, rfl, hvc256, hvc_s, hvc_g, hadj_s, hfm_b, hfm_d⟩
  have hvc_ok := addFaceVerts_vc_ok f k vc hk h16 hnd hvc256 hlt15
  have hfm_ok := addFaceVerts_fmask_ok f fs fs.length fmask hnf h16 hfm_b hfm_d
  refine ⟨hnv, rfl, by omega, ⟨by omega, by omega, h16, hnd, h36⟩, hfsq, hvc ▸ hvc_ok.1, hvc_sc, fun w => ?_, hadj, hfm ▸ hfm_ok.1, hfm ▸ hfm_ok.2⟩
  rw [hvc, hvc_ok.2 w, hvc_g w, vCountFinalsAux_cons_valid w k f fs hk hlen]

theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem buildAdjGmp_cons_eq (f : List Nat) (fs : List (List Nat)) :
    buildAdjGmp (f :: fs) 0 = Nat.lor (buildAdjGmp [f] 0) (buildAdjGmp fs 0) := by
  rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;>
    (try exact buildAdjGmp_acc_zero fs _) <;>
    exact (zero_lor_nat _).symm

private theorem guardOrNibble {α : Type} {P : α → Prop} {onOk onBad : α}
    (hBad : P onBad) {rest : Bool} (vc sh : Nat)
    (hOk : (vc / 2 ^ sh) % 16 < 15 → P (Bool.rec onOk onBad rest)) :
    P (Bool.rec onOk onBad (Bool.rec rest true (Nat.beq (Nat.land (Nat.shiftRight vc sh) 15) 15))) := by
  cases hb : Nat.beq (Nat.land (Nat.shiftRight vc sh) 15) 15
  · dsimp only; exact hOk (checkNibbleLt15 hb)
  · dsimp only; exact hBad

private theorem guardNibbleLt15 {α : Type} {P : α → Prop} {onOk onBad : α}
    (hBad : P onBad) (vc sh : Nat)
    (hOk : (vc / 2 ^ sh) % 16 < 15 → P onOk) :
    P (Bool.rec onOk onBad (Nat.beq (Nat.land (Nat.shiftRight vc sh) 15) 15)) := by
  cases hb : Nat.beq (Nat.land (Nat.shiftRight vc sh) 15) 15
  · dsimp only; exact hOk (checkNibbleLt15 hb)
  · dsimp only; exact hBad

private theorem guardBool {α : Type} {P : α → Prop} {onBad onOk : α}
    (hBad : P onBad) {b : Bool} (h : b = true → P onOk) : P (Bool.rec onBad onOk b) := by
  cases hb : b; exact hBad; exact h hb

private theorem andBool {a b : Bool} (h : Bool.rec false b a = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem checkFaceAndAddS7A_fin {α : Type} (nv nf fsq vc adj fmask k fsqOff vcMul : Nat)
    (fs : List (List Nat)) (f : List Nat) (hinv : StateInvList nv fs nf fsq vc adj fmask) (hnf : nf < 31)
    (hk : k < 4) (hlen : f.length = k + 3) (h16 : ∀ v ∈ f, v < 16) (hnd : f.Nodup)
    (hlt15 : ∀ v ∈ f, (vc / 2 ^ (16 * v + 4 * k)) % 16 < 15)
    (onOk : Nat → Nat → Nat → Nat → Nat → α) (P : α → Prop)
    (hOk : ∀ nf' fsq' vc' adj' fmask', StateInvList nv (f :: fs) nf' fsq' vc' adj' fmask' → P (onOk nf' fsq' vc' adj' fmask'))
    (hfsq : faceSqSum (f :: fs) = fsq + fsqOff)
    (hvc : vc + (f.map (fun v => 2 ^ (16 * v + 4 * k))).sum = vc + vcMul * (f.map (fun v => pow16v v)).sum)
    (hscan : scanFinalsGmp (f :: fs) 0 0 = scanFinalsGmp fs fsqOff (vcMul * (f.map (fun v => pow16v v)).sum))
    (hadj_f : buildAdjGmp (f :: fs) 0 = Nat.lor (buildAdjGmp [f] 0) (buildAdjGmp fs 0))
    (vc' adj' fmask' : Nat)
    (hvc' : vc' = vc + vcMul * (f.map (fun v => pow16v v)).sum)
    (hadj' : adj' = Nat.lor (buildAdjGmp [f] 0) adj)
    (hfmask' : fmask' = Nat.lor fmask (f.foldr (fun v acc => Nat.lor (Nat.shiftLeft (Nat.shiftLeft 1 nf) (32 * v)) acc) 0)) :
    P (onOk (nf + 1) (fsq + fsqOff) vc' adj' fmask') := by
  have hvc_s := hinv.2.2.2.2.2.2.1; have hadj_s := hinv.2.2.2.2.2.2.2.2.1; have hfsq_s := hinv.2.2.2.2.1
  apply hOk; refine addFaceState_ok nv nf fsq vc adj fmask k fs f hinv hnf hk hlen h16 hnd hlt15 _ _ _ _ hfsq.symm ?_ ?_ ?_ hfmask'
  · rw [hvc', hvc]
  · rw [hvc', hscan]; have h := congrArg Prod.snd (scanFinalsGmp_step_add fs 0 0 fsqOff (vcMul * (f.map (fun v => pow16v v)).sum))
    rw [Nat.zero_add, Nat.zero_add] at h; rw [h, ← hvc_s]
  · rw [hadj', hadj_s, hadj_f]

theorem checkFaceAndAddS7A_preserves {α : Type} (nv nf fsq vc adj fmask : Nat)
    (fs : List (List Nat)) (f : List Nat) (hinv : StateInvList nv fs nf fsq vc adj fmask)
    (onOk : Nat → Nat → Nat → Nat → Nat → α) (onBad : α) (P : α → Prop) (hBad : P onBad)
    (hOk : ∀ nf' fsq' vc' adj' fmask',
      StateInvList nv (f :: fs) nf' fsq' vc' adj' fmask' → P (onOk nf' fsq' vc' adj' fmask')) :
    P (checkFaceAndAddS7A f nf fsq vc adj fmask onOk onBad) := by
  have h1bit : ∀ x y, y ∈ [x] → Nat.testBit (Nat.shiftLeft 1 x) y = true := fun x y hy => by
    rcases List.mem_cons.mp hy with rfl | h; rw [nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; exact decide_eq_true rfl; cases h
  have hadj_l : ∀ (l : List Nat), buildAdjGmp (l :: fs) 0 = Nat.lor (buildAdjGmp [l] 0) (buildAdjGmp fs 0) := fun l => buildAdjGmp_cons_eq l fs
  unfold checkFaceAndAddS7A; dsimp only
  simp only [shiftLeft_4_eq_mul16, shiftLeft_5_eq_mul32, shiftLeft_lor_nat, shiftLeft_1_row_bit]
  cases hnf_b : Nat.ble 31 nf
  · dsimp only
    have hnf : nf < 31 := Nat.lt_of_not_le fun h => by rw [Nat.ble_eq.mpr h] at hnf_b; cases hnf_b
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> try exact hBad
    · refine guardBool hBad fun hlt => guardBool hBad fun hc => ?_
      obtain ⟨hAB, hBC⟩ := andBool hc; obtain ⟨ha16, hbc16⟩ := lor_shiftRight4_zero_lt16 hlt; obtain ⟨hb16, hc16⟩ := lor_lt16 hbc16
      have h2 := mem_testBit_sumMask _ b [a] (h1bit a) hAB; have h3 := mem_testBit_sumMask _ c [b, a] h2.2 hBC
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2 h3
      refine guardOrNibble hBad vc (Nat.mul 16 a) fun haN => guardOrNibble hBad vc (Nat.mul 16 b) fun hbN => guardNibbleLt15 hBad vc (Nat.mul 16 c) fun hcN => ?_
      refine checkFaceAndAddS7A_fin nv nf fsq vc adj fmask 0 0 1 fs [a, b, c] hinv hnf (by decide) rfl
        (by simp [ha16, hb16, hc16]) (by simp [List.nodup_cons, Ne.symm h2.1, Ne.symm h3.1.1, Ne.symm h3.1.2])
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        onOk P hOk (by exact hinv.2.2.2.2.1.symm)
        (by simp only [nat_mul_eq, show 4 * 0 = 0 from rfl, nat_shiftLeft_eq, Nat.one_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, pow16v_eq_shift])
        (by rw [scanFinalsGmp.eq_2]; simp only [Nat.zero_add, Nat.add_assoc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul]) (hadj_l _) _ _ _
        (by simp only [nat_add_eq, nat_shiftLeft_eq, Nat.one_mul, pow16v_eq_shift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
        (by unfold buildAdjGmp; unfold buildAdjGmp; simp only [lor_assoc_nat, zero_lor_nat]; apply Nat.eq_of_testBit_eq; intro i; simp only [testBit_lor_nat]; ac_rfl)
        (by simp only [List.foldr_cons, List.foldr_nil, lor_zero_nat]; rfl)
    · refine guardBool hBad fun hlt => guardBool hBad fun hc => ?_
      obtain ⟨hAB, hc⟩ := andBool hc; obtain ⟨hBC, hCD⟩ := andBool hc
      obtain ⟨hab16, hcd16⟩ := lor_shiftRight4_zero_lt16 hlt; obtain ⟨ha16, hb16⟩ := lor_lt16 hab16; obtain ⟨hc16, hd16⟩ := lor_lt16 hcd16
      have h2 := mem_testBit_sumMask _ b [a] (h1bit a) hAB; have h3 := mem_testBit_sumMask _ c [b, a] h2.2 hBC; have h4 := mem_testBit_sumMask _ d [c, b, a] h3.2 hCD
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2 h3 h4
      refine guardOrNibble hBad vc (Nat.add (Nat.mul 16 a) 4) fun haN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 b) 4) fun hbN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 c) 4) fun hcN => guardNibbleLt15 hBad vc (Nat.add (Nat.mul 16 d) 4) fun hdN => ?_
      refine checkFaceAndAddS7A_fin nv nf fsq vc adj fmask 1 2058 16 fs [a, b, c, d] hinv hnf (by decide) rfl
        (by simp [ha16, hb16, hc16, hd16]) (by simp [List.nodup_cons, Ne.symm h2.1, Ne.symm h3.1.1, Ne.symm h3.1.2, Ne.symm h4.1.1, Ne.symm h4.1.2.1, Ne.symm h4.1.2.2])
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        onOk P hOk (by have h : fsq = faceSqSumAux fs 0 := hinv.2.2.2.2.1; change faceSqSumAux fs (0 + 2058) = fsq + 2058; rw [faceSqSumAux_add, ← h])
        (by simp only [nat_mul_eq, show 4 * 1 = 4 from rfl, nat_shiftLeft_eq, Nat.one_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_add, show (2 ^ 4 : Nat) = 16 from rfl, pow16v_eq_shift]; omega)
        (by rw [scanFinalsGmp.eq_3, Nat.zero_add, Nat.zero_add]; simp only [Nat.add_assoc, Nat.left_distrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]) (hadj_l _) _ _ _
        (by simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_eq, Nat.one_mul, pow16v_eq_shift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
        (by unfold buildAdjGmp; unfold buildAdjGmp; simp only [lor_assoc_nat, zero_lor_nat]; apply Nat.eq_of_testBit_eq; intro i; simp only [testBit_lor_nat]; ac_rfl)
        (by simp only [List.foldr_cons, List.foldr_nil, lor_zero_nat, lor_assoc_nat]; rfl)
    · refine guardBool hBad fun hlt => guardBool hBad fun hc => ?_
      obtain ⟨hAB, hc⟩ := andBool hc; obtain ⟨hBC, hc⟩ := andBool hc; obtain ⟨hCD, hDE⟩ := andBool hc
      obtain ⟨habcd16, he16⟩ := lor_shiftRight4_zero_lt16 hlt; obtain ⟨hab16, hcd16⟩ := lor_lt16 habcd16; obtain ⟨ha16, hb16⟩ := lor_lt16 hab16; obtain ⟨hc16, hd16⟩ := lor_lt16 hcd16
      have h2 := mem_testBit_sumMask _ b [a] (h1bit a) hAB; have h3 := mem_testBit_sumMask _ c [b, a] h2.2 hBC; have h4 := mem_testBit_sumMask _ d [c, b, a] h3.2 hCD; have h5 := mem_testBit_sumMask _ e [d, c, b, a] h4.2 hDE
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2 h3 h4 h5
      refine guardOrNibble hBad vc (Nat.add (Nat.mul 16 a) 8) fun haN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 b) 8) fun hbN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 c) 8) fun hcN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 d) 8) fun hdN => guardNibbleLt15 hBad vc (Nat.add (Nat.mul 16 e) 8) fun heN => ?_
      refine checkFaceAndAddS7A_fin nv nf fsq vc adj fmask 2 4819 256 fs [a, b, c, d, e] hinv hnf (by decide) rfl
        (by simp [ha16, hb16, hc16, hd16, he16]) (by simp [List.nodup_cons, Ne.symm h2.1, Ne.symm h3.1.1, Ne.symm h3.1.2, Ne.symm h4.1.1, Ne.symm h4.1.2.1, Ne.symm h4.1.2.2, Ne.symm h5.1.1, Ne.symm h5.1.2.1, Ne.symm h5.1.2.2.1, Ne.symm h5.1.2.2.2])
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
        onOk P hOk (by have h : fsq = faceSqSumAux fs 0 := hinv.2.2.2.2.1; change faceSqSumAux fs (0 + 4819) = fsq + 4819; rw [faceSqSumAux_add, ← h])
        (by simp only [nat_mul_eq, show 4 * 2 = 8 from rfl, nat_shiftLeft_eq, Nat.one_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_add, show (2 ^ 8 : Nat) = 256 from rfl, pow16v_eq_shift]; omega)
        (by rw [scanFinalsGmp.eq_4, Nat.zero_add, Nat.zero_add]; simp only [Nat.add_assoc, Nat.left_distrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]) (hadj_l _) _ _ _
        (by simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_eq, Nat.one_mul, pow16v_eq_shift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
        (by unfold buildAdjGmp; unfold buildAdjGmp; simp only [lor_assoc_nat, zero_lor_nat]; apply Nat.eq_of_testBit_eq; intro i; simp only [testBit_lor_nat]; ac_rfl)
        (by simp only [List.foldr_cons, List.foldr_nil, lor_zero_nat, lor_assoc_nat]; rfl)
    · refine guardBool hBad fun hlt => guardBool hBad fun hc => ?_
      obtain ⟨hAB, hc⟩ := andBool hc; obtain ⟨hBC, hc⟩ := andBool hc; obtain ⟨hCD, hc⟩ := andBool hc; obtain ⟨hDE, hEG⟩ := andBool hc
      obtain ⟨habcd16, heg16⟩ := lor_shiftRight4_zero_lt16 hlt; obtain ⟨hab16, hcd16⟩ := lor_lt16 habcd16; obtain ⟨ha16, hb16⟩ := lor_lt16 hab16; obtain ⟨hc16, hd16⟩ := lor_lt16 hcd16; obtain ⟨he16, hg16⟩ := lor_lt16 heg16
      have h2 := mem_testBit_sumMask _ b [a] (h1bit a) hAB; have h3 := mem_testBit_sumMask _ c [b, a] h2.2 hBC; have h4 := mem_testBit_sumMask _ d [c, b, a] h3.2 hCD; have h5 := mem_testBit_sumMask _ e [d, c, b, a] h4.2 hDE; have h6 := mem_testBit_sumMask _ g [e, d, c, b, a] h5.2 hEG
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2 h3 h4 h5 h6
      refine guardOrNibble hBad vc (Nat.add (Nat.mul 16 a) 12) fun haN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 b) 12) fun hbN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 c) 12) fun hcN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 d) 12) fun hdN => guardOrNibble hBad vc (Nat.add (Nat.mul 16 e) 12) fun heN => guardNibbleLt15 hBad vc (Nat.add (Nat.mul 16 g) 12) fun hgN => ?_
      refine checkFaceAndAddS7A_fin nv nf fsq vc adj fmask 3 7120 4096 fs [a, b, c, d, e, g] hinv hnf (by decide) rfl
        (by simp [ha16, hb16, hc16, hd16, he16, hg16]) (by simp [List.nodup_cons, Ne.symm h2.1, Ne.symm h3.1.1, Ne.symm h3.1.2, Ne.symm h4.1.1, Ne.symm h4.1.2.1, Ne.symm h4.1.2.2, Ne.symm h5.1.1, Ne.symm h5.1.2.1, Ne.symm h5.1.2.2.1, Ne.symm h5.1.2.2.2, Ne.symm h6.1.1, Ne.symm h6.1.2.1, Ne.symm h6.1.2.2.1, Ne.symm h6.1.2.2.2.1, Ne.symm h6.1.2.2.2.2])
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        onOk P hOk (by have h : fsq = faceSqSumAux fs 0 := hinv.2.2.2.2.1; change faceSqSumAux fs (0 + 7120) = fsq + 7120; rw [faceSqSumAux_add, ← h])
        (by simp only [nat_mul_eq, show 4 * 3 = 12 from rfl, nat_shiftLeft_eq, Nat.one_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_add, show (2 ^ 12 : Nat) = 4096 from rfl, pow16v_eq_shift]; omega)
        (by rw [scanFinalsGmp.eq_5, Nat.zero_add, Nat.zero_add]; simp only [Nat.add_assoc, Nat.left_distrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]) (hadj_l _) _ _ _
        (by simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_eq, Nat.one_mul, pow16v_eq_shift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
        (by unfold buildAdjGmp; unfold buildAdjGmp; simp only [lor_assoc_nat, zero_lor_nat]; apply Nat.eq_of_testBit_eq; intro i; simp only [testBit_lor_nat]; ac_rfl)
        (by simp only [List.foldr_cons, List.foldr_nil, lor_zero_nat, lor_assoc_nat]; rfl)
  · dsimp only; exact hBad

private theorem noListContainsBoth_perm (u v : Nat) {a b : List (List Nat)} (hp : List.Perm a b) :
    noListContainsBoth u v a = noListContainsBoth u v b := by
  have hiff : ∀ xs, noListContainsBoth u v xs = true ↔ ∀ f ∈ xs, !(natContains u f && natContains v f) = true := fun xs => by
    induction xs with
    | nil => simp [noListContainsBoth]
    | cons x xs ih =>
      unfold noListContainsBoth
      cases h1 : natContains u x <;> cases h2 : natContains v x <;> simp [ih, h1, h2]
  exact Bool.eq_iff_iff.mpr (by rw [hiff, hiff]; exact ⟨fun h f hf => h f (hp.mem_iff.mpr hf), fun h f hf => h f (hp.mem_iff.mp hf)⟩)

private theorem StateInvList_perm {nv nf fsq vc adj fmask : Nat} {a b : List (List Nat)}
    (hp : List.Perm a b) (h : StateInvList nv a nf fsq vc adj fmask) :
    StateInvList nv b nf fsq vc adj fmask := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have h36 : ∀ x y, List.Perm x y → AllFacesValid36 x → AllFacesValid36 y := by
    intro x y hpx ha
    have hm : ∀ z, AllFacesValid36 z ↔ ∀ f ∈ z, 3 ≤ f.length ∧ f.length ≤ 6 ∧ (∀ v ∈ f, v < 16) ∧ f.Nodup := fun z => by
      induction z with
      | nil => simp [AllFacesValid36]
      | cons g gs ihg =>
        change (3 ≤ g.length ∧ g.length ≤ 6 ∧ (∀ v ∈ g, v < 16) ∧ g.Nodup ∧ AllFacesValid36 gs) ↔ _
        rw [ihg]
        exact ⟨fun ⟨a,b,c,d,e⟩ f hf => by rcases List.mem_cons.mp hf with rfl | hf'; exact ⟨a,b,c,d⟩; exact e f hf',
          fun hf => ⟨(hf g List.mem_cons_self).1, (hf g List.mem_cons_self).2.1, (hf g List.mem_cons_self).2.2.1,
            (hf g List.mem_cons_self).2.2.2, fun g' hg' => hf g' (List.mem_cons_of_mem _ hg')⟩⟩
    exact (hm y).mpr fun f hf => (hm x).mp ha f (hpx.mem_iff.mpr hf)
  refine ⟨h1, hp.length_eq ▸ h2, h3, h36 a b hp h4, faceSqSum_perm hp ▸ h5, h6,
    congrArg Prod.snd (scanFinalsGmp_perm hp) ▸ h7, fun w => vCountFinalsAux_perm w hp ▸ h8 w,
    buildAdjGmp_perm hp ▸ h9, h10, fun u v hu hv => noListContainsBoth_perm u v hp ▸ h11 u v hu hv⟩

theorem initRootFrameS7A_inv (root : PeelState) : FramesInv [initRootFrameS7A root] := by
  unfold initRootFrameS7A
  cases hnv : Nat.ble 16 root.nv
  · have hnv16 : root.nv < 16 := Nat.lt_of_not_le fun h => by rw [Nat.ble_eq.mpr h] at hnv; cases hnv
    have haux : ∀ (todo done : List (List Nat)) (nf fsq vc adj fmask : Nat),
        List.Perm (todo ++ done) root.finals → StateInvList root.nv done nf fsq vc adj fmask →
        FramesInv [initRootAuxS7A todo root nf fsq vc adj fmask] := by
      intro todo; induction todo with
      | nil =>
        intro done nf fsq vc adj fmask hp hinv fr hfr
        rcases List.mem_singleton.mp hfr with rfl; exact StateInvList_perm hp hinv
      | cons f rest ih =>
        intro done nf fsq vc adj fmask hp hinv
        change FramesInv [checkFaceAndAddS7A f nf fsq vc adj fmask
          (fun nf' fsq' vc' adj' fmask' => initRootAuxS7A rest root nf' fsq' vc' adj' fmask') (.todoSlow root)]
        exact checkFaceAndAddS7A_preserves root.nv nf fsq vc adj fmask done f hinv _ _
          (fun fr => FramesInv [fr]) (fun fr hfr => by rcases List.mem_singleton.mp hfr with rfl; trivial)
          (fun nf' fsq' vc' adj' fmask' hinv' =>
            ih (f :: done) nf' fsq' vc' adj' fmask' (List.perm_middle.trans hp) hinv')
    exact haux root.finals [] 0 0 0 0 0 (by rw [List.append_nil]) ⟨hnv16, rfl, by decide, trivial, rfl, by decide, rfl,
      fun w => by
        unfold getVCGmp vCountFinalsAux; dsimp only
        have hz : (Nat.div 0 (pow16v w)).mod 65536 = 0 := by
          change (0 / _) % 65536 = 0; rw [Nat.zero_div, Nat.zero_mod]
        rw [hz],
      rfl, fun v i _ h => by simp [Nat.zero_testBit] at h,
      fun _ _ _ _ => by unfold noListContainsBoth; exact (fmaskDisjointS7A_iff 0 _ _).mpr fun _ _ => by simp [Nat.zero_testBit]⟩
  · intro fr hfr; rcases List.mem_singleton.mp hfr with rfl; trivial

private theorem natContains_cons (x y : Nat) (ys : List Nat) :
    natContains x (y :: ys) = (Nat.beq x y || natContains x ys) := by
  conv => lhs; unfold natContains
  cases Nat.beq x y <;> rfl
private theorem natContains_nil (x : Nat) : natContains x [] = false := rfl

theorem scanFinalsGmpAdjAux_inv (vcl : Nat) (fs : List (List Nat))
    (h36 : AllFacesValid36 fs) (fsq acc adj0 : Nat) :
    let r := scanFinalsGmpAdjAux vcl fs fsq acc adj0
    (r.1, r.2.1) = scanFinalsGmp fs fsq acc ∧
    ∀ u < 16, Nat.testBit r.2.2 u = (Nat.testBit adj0 u || !(noListContainsBoth vcl u fs)) := by
  have hpow : ∀ z u, Nat.testBit (vertexMaskBit z) u = Nat.beq u z := fun z u => by
    rw [pow2_16_eq_shift, nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    cases hb : Nat.beq u z
    · exact decide_eq_false fun h => by subst h; simp at hb
    · exact decide_eq_true (Nat.eq_of_beq_eq_true hb).symm
  have hnc_step : ∀ (adj0' : Nat) (f : List Nat) (rest : List (List Nat)) (cond hm : Bool) (u m : Nat),
      cond = natContains vcl f → hm = natContains u f → Nat.testBit m u = hm →
      (Nat.testBit (if cond = true then Nat.lor adj0' m else adj0') u || !(noListContainsBoth vcl u rest)) =
      (Nat.testBit adj0' u || !(noListContainsBoth vcl u (f :: rest))) := fun adj0' f rest cond hm u m hc hmu htm => by
    subst hc; subst hmu; conv => rhs; unfold noListContainsBoth
    cases natContains vcl f <;> cases h2 : natContains u f <;> simp [h2, htm]
  induction fs generalizing fsq acc adj0 with
  | nil => exact ⟨rfl, fun u _ => by unfold scanFinalsGmpAdjAux noListContainsBoth; simp⟩
  | cons f rest ih =>
    have hstep : ∀ (fsq' acc' m : Nat), AllFacesValid36 rest →
        scanFinalsGmpAdjAux vcl (f :: rest) fsq acc adj0 =
          scanFinalsGmpAdjAux vcl rest fsq' acc' (if natContains vcl f = true then Nat.lor adj0 m else adj0) →
        (∀ u, Nat.testBit m u = natContains u f) →
        (scanFinalsGmpAdjAux vcl rest fsq' acc' (if natContains vcl f = true then Nat.lor adj0 m
            else adj0) |>.1,
         scanFinalsGmpAdjAux vcl rest fsq' acc' (if natContains vcl f = true then Nat.lor adj0 m else adj0) |>.2.1) = scanFinalsGmp (f :: rest) fsq acc →
        (scanFinalsGmpAdjAux vcl (f :: rest) fsq acc adj0 |>.1, scanFinalsGmpAdjAux vcl (f :: rest) fsq acc adj0 |>.2.1) = scanFinalsGmp (f :: rest) fsq acc ∧
        ∀ u < 16, Nat.testBit (scanFinalsGmpAdjAux vcl (f :: rest) fsq acc adj0).2.2 u = (Nat.testBit adj0 u || !(noListContainsBoth vcl u (f :: rest))) := by
      intro fsq' acc' m hr heq hm hsc
      rw [heq]; have hrec := ih hr fsq' acc' (if natContains vcl f = true then Nat.lor adj0 m else adj0)
      exact ⟨hsc, fun u hu => by rw [hrec.2 u hu]; exact hnc_step adj0 f rest _ _ u m rfl rfl (hm u)⟩
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [AllFacesValid36] at h36)
    · exact hstep fsq (acc + pow16v a + pow16v b + pow16v c) (Nat.lor (vertexMaskBit a) (Nat.lor (vertexMaskBit b) (vertexMaskBit c))) h36.2.2
        (by change scanFinalsGmpAdjAux vcl rest fsq (acc + pow16v a + pow16v b + pow16v c) (if (Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c) = true then _ else adj0) = _; simp only [natContains_cons, natContains_nil, Bool.or_false, Bool.or_assoc])
        (fun u => by simp only [testBit_lor_nat, hpow, natContains_cons, natContains_nil, Bool.or_false]) (ih h36.2.2 fsq _ _).1
    · exact hstep (fsq + 2058) (acc + 16 * (pow16v a + pow16v b + pow16v c + pow16v d)) (Nat.lor (vertexMaskBit a) (Nat.lor (vertexMaskBit b) (Nat.lor (vertexMaskBit c) (vertexMaskBit d)))) h36.2.2
        (by change scanFinalsGmpAdjAux vcl rest (fsq + 2058) (acc + 16 * (pow16v a + pow16v b + pow16v c + pow16v d)) (if (Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d) = true then _ else adj0) = _; simp only [natContains_cons, natContains_nil, Bool.or_false, Bool.or_assoc])
        (fun u => by simp only [testBit_lor_nat, hpow, natContains_cons, natContains_nil, Bool.or_false]) (ih h36.2.2 (fsq + 2058) _ _).1
    · exact hstep (fsq + 4819) (acc + 256 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e)) (Nat.lor (vertexMaskBit a) (Nat.lor (vertexMaskBit b) (Nat.lor (vertexMaskBit c) (Nat.lor (vertexMaskBit d) (vertexMaskBit e))))) h36.2.2
        (by change scanFinalsGmpAdjAux vcl rest (fsq + 4819) (acc + 256 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e)) (if (Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d || Nat.beq vcl e) = true then _ else adj0) = _; simp only [natContains_cons, natContains_nil, Bool.or_false, Bool.or_assoc])
        (fun u => by simp only [testBit_lor_nat, hpow, natContains_cons, natContains_nil, Bool.or_false]) (ih h36.2.2 (fsq + 4819) _ _).1
    · exact hstep (fsq + 7120) (acc + 4096 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e + pow16v g)) (Nat.lor (vertexMaskBit a) (Nat.lor (vertexMaskBit b) (Nat.lor (vertexMaskBit c) (Nat.lor (vertexMaskBit d) (Nat.lor (vertexMaskBit e) (vertexMaskBit g)))))) h36.2.2
        (by change scanFinalsGmpAdjAux vcl rest (fsq + 7120) (acc + 4096 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e + pow16v g)) (if (Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d || Nat.beq vcl e || Nat.beq vcl g) = true then _ else adj0) = _; simp only [natContains_cons, natContains_nil, Bool.or_false, Bool.or_assoc])
        (fun u => by simp only [testBit_lor_nat, hpow, natContains_cons, natContains_nil, Bool.or_false]) (ih h36.2.2 (fsq + 7120) _ _).1

theorem adjBitZero_scanFinalsGmpAdj {P : PeelState} {nf fsq vc adj fmask vcl u : Nat}
    (hinv : StateInv P nf fsq vc adj fmask) (hvcl : vcl < 16) (hu : u < 16) :
    (scanFinalsGmpAdj vcl P.finals).1 = fsq ∧ (scanFinalsGmpAdj vcl P.finals).2.1 = vc ∧
    adjBitZero (scanFinalsGmpAdj vcl P.finals).2.2 u = fmaskDisjointS7A fmask vcl u := by
  have haux := scanFinalsGmpAdjAux_inv vcl P.finals hinv.2.2.2.1 0 0 0
  have hble : Nat.ble 16 vcl = false := by
    cases h : Nat.ble 16 vcl; rfl; exfalso; have := Nat.ble_eq.mp h; omega
  unfold scanFinalsGmpAdj; rw [hble]; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrArg Prod.fst haux.1; rw [hinv.2.2.2.2.1]; change (scanFinalsGmpAdjAux vcl P.finals 0 0 0).1 = faceSqSumAux P.finals 0; rw [← faceSqSum_eq_scanFinalsGmp P.finals 0 0]; exact h1
  · have h1 := congrArg Prod.snd haux.1; rw [hinv.2.2.2.2.2.2.1]; exact h1
  · unfold adjBitZero
    rw [shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul, land_1_eq_mod2]
    have htb := haux.2 u hu; rw [Nat.zero_testBit, Bool.false_or] at htb
    rw [hinv.2.2.2.2.2.2.2.2.2.2 vcl u hvcl hu]
    cases hnb : noListContainsBoth vcl u P.finals
    · rw [hnb] at htb; simp only [Bool.not_false] at htb
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
      change Nat.beq ((scanFinalsGmpAdjAux vcl P.finals 0 0 0).2.2 / 2 ^ u % 2) 0 = false
      rw [htb]; rfl
    · rw [hnb] at htb; simp only [Bool.not_true] at htb
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
      have hm2 : (scanFinalsGmpAdjAux vcl P.finals 0 0 0).2.2 / 2 ^ u % 2 = 0 := by
        have := Nat.mod_lt ((scanFinalsGmpAdjAux vcl P.finals 0 0 0).2.2 / 2 ^ u) (by decide : 0 < 2); omega
      change Nat.beq ((scanFinalsGmpAdjAux vcl P.finals 0 0 0).2.2 / 2 ^ u % 2) 0 = true
      rw [hm2]; rfl

end Kepler.Graphs.StaticCert
