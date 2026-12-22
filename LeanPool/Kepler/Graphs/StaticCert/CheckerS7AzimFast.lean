/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Fast Kernel-Equivalent `azim_tau + y,e,r` Euler Disk Farkas Checker (v3.1 — Closed-Only Fast Path)
  (`Kepler.Graphs.StaticCert.CheckerS7AzimFast`).

  Pure-`Init` drop-in replacement for `CheckerS7Azim.pruneAzimTauS7A` inside
  `CheckerS7AKernel`:
  1. Dedicated zero-hole fast path (`List.casesOn P.holes`):
     - Single-pass `azScanFinalsC` packing `fTbl` (64 bits/face: `k`, pre-shifted `off*64`,
       and wrap-around 4-bit vertex ring `v_{k-1}, v_0, ..., v_{k-1}, v_0` eliminating all
       `azGetOpt`/`azGetNat`/`listLenAux`/`Nat.mod` inside the stream loop!),
       `vcPack` (32 bits/vertex: `(t, q, r5, r6)` in 8-bit lanes), `fsq`, `nf`, and `nd`.
     - Unrolled `k ∈ {3..6}` `azPackMasksC` with bitmask `seen` dedup, skipping `triM`/`tqM`
       and `azBuildOff` unless the rare `kind ∈ {5, 6}` actually appears (falls back directly
       to `azAccumFinalsV`).
     - Division-free `azEIdx64`, flat-argument `azRunStreamClosed` (zero `AzClosedCtx` projections!),
       combined `tP`/`tN` constant multipliers, frequency-ordered `Bool.casesOn` dispatch
       (`9, 14, 12, 13, 15, 10, 11, 8, 7, 3, 1, 2, 0, ...`), and flat CPS `azFinishClosed`
       (zero `AzCS` allocations, `pos == neg` skip, `aP == 0` / `aN == 0` fast exits,
       and 8-column 512-bit `pB == nB` block skip!).
  2. Open-hole fallback (`pruneAzimTauS7AOpen`) preserving full equivalence on `P.holes ≠ []`.

  `SoundS7AzimFast.lean` proves `pruneAzimTauS7AFast_imp` (`pruneAzimTauS7AFast = true → pruneAzimTauS7A = true`).
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Azim

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Shared Closed-Form Multiplier & Open-Hole Fast Helpers -/

/-- Packed word with one in the lowest bit of each of the requested 64-bit slots. -/
noncomputable def azRep64 : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add 1 (Nat.shiftLeft (azRep64 n) 64)

/-- Eliminate one column, skipping the multiplication when both coefficients vanish. -/
noncomputable def azCloseOneFast (lo hi : Nat) (hasHi : Bool) (dShift : Nat)
    (aP aN gp gn : Nat) (cont : Nat → Nat → Nat → Nat → Bool) : Bool :=
  let pos := Nat.land aP azMask64
  let neg := Nat.add (Nat.land aN azMask64) dShift
  let aP' := Nat.shiftRight aP 64
  let aN' := Nat.shiftRight aN 64
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (cont aP' aN' gp (Nat.add gn (Nat.mul (Nat.sub pos neg) hi)))
        hasHi)
      (cont aP' aN' (Nat.add gp (Nat.mul (Nat.sub neg pos) lo)) gn)
      (Nat.ble pos neg))
    (cont aP' aN' gp gn)
    (Nat.beq pos 0 && Nat.beq neg 0)

/-- Eliminate a block with common variable bounds, skipping an all-zero remainder. -/
noncomputable def azCloseConstFast (n lo hi : Nat) (hasHi : Bool) (dShift : Nat) :
    Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | aP, aN, gp, gn, cont =>
    match n with
    | 0 => cont aP aN gp gn
    | n' + 1 =>
      Bool.rec
        (azCloseOneFast lo hi hasHi dShift aP aN gp gn fun aP' aN' gp' gn' =>
          azCloseConstFast n' lo hi hasHi dShift aP' aN' gp' gn' cont)
        (cont 0 0 gp gn)
        (Nat.beq dShift 0 && Nat.beq aP 0 && Nat.beq aN 0)

/-- Eliminate closed-face score coefficients using their face-size bounds. -/
noncomputable def azCloseTauFFast (dShift : Nat) :
    List (List Nat) → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], aP, aN, gp, gn, cont => cont aP aN gp gn
  | f :: fs, aP, aN, gp, gn, cont =>
    azCloseOneFast (azFaceLoSC (listLenAux f 0)) azTgtSC true dShift aP aN gp gn fun aP' aN' gp' gn' =>
      azCloseTauFFast dShift fs aP' aN' gp' gn' cont

/-- Eliminate closed-face dart coefficients with bounds matched to face size. -/
noncomputable def azCloseFaceDartsFast (isR : Bool) :
    List (List Nat) → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], aP, aN, gp, gn, cont => cont aP aN gp gn
  | f :: fs, aP, aN, gp, gn, cont =>
    let k := listLenAux f 0
    let lo := Bool.rec 1150000 852000 (Nat.beq k 3)
    let hi := Bool.rec
      (Bool.rec 3141593 1893000 (Nat.beq k 3))
      (Bool.rec 3693000 2226000 (Nat.beq k 3))
      isR
    azCloseConstFast k lo hi true 0 aP aN gp gn fun aP' aN' gp' gn' =>
      azCloseFaceDartsFast isR fs aP' aN' gp' gn' cont

/-- Check coefficient totals and close the open-hole tableau by variable blocks. -/
noncomputable def azFinishFast (P : PeelState) (m : AzMeta) (D aP aN tP tN gp gn : Nat) : Bool :=
  Bool.rec false
    (let dShift := Nat.mul D azSC
     azCloseTauFFast dShift P.finals aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nh 0 azTgtSC true dShift aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nh 0 0 false 0 aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nv 2000000 2520000 true 0 aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.ne 2000000 2520000 true 0 aP aN gp gn fun aP aN gp gn =>
     azCloseFaceDartsFast false P.finals aP aN gp gn fun aP aN gp gn =>
     azCloseFaceDartsFast true P.finals aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nhv 852000 azTwoPiHi true 0 aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nhv 852000 7386000 true 0 aP aN gp gn fun aP aN gp gn =>
       Nat.beq aP 0 && Nat.beq aN 0 &&
       Nat.ble (Nat.add gn (Nat.mul (Nat.mul azTgtSC D) azSC)) gp)
    (Nat.ble (Nat.succ tP) azLim64 && Nat.ble (Nat.succ tN) azLim64)

/-! ## §2 Single-`Nat` Bit-Packed Vertex Masks & Counters (Open Path) -/

/-- Read a vertex-specific slot of the packed incidence mask. -/
@[inline] noncomputable def azGetSlice (p v s mask : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.mul v s)) mask

/-- Read the nine-bit incidence count for a vertex. -/
@[inline] noncomputable def azGetCnt (p v : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.mul v 9)) 511

/-- Add dart slots to the incidence masks and increment the vertex counts. -/
noncomputable def azPackDarts (col sM : Nat) :
    List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | [], dM, aC, cont => cont dM aC
  | u :: us, dM, aC, cont =>
    azPackDarts (Nat.add col 1) sM us
      (Nat.add dM (Nat.shiftLeft 1 (Nat.add (Nat.mul u sM) (Nat.shiftLeft col 6))))
      (Nat.add aC (Nat.shiftLeft 1 (Nat.mul u 9)))
      cont

/-- Pack each distinct face vertex once into the score mask and counters. -/
noncomputable def azPackTauDedup (col sT sTF : Nat) (isTri isTQ : Bool) :
    List Nat → List Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool
  | [], _, tM, tC, triM, triC, tqM, tqC, cont => cont tM tC triM triC tqM tqC
  | u :: us, seen, tM, tC, triM, triC, tqM, tqC, cont =>
    Bool.rec
      (let bT := Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) (Nat.shiftLeft col 6))
       let bTF := Nat.shiftLeft 1 (Nat.add (Nat.mul u sTF) (Nat.shiftLeft col 6))
       let bC := Nat.shiftLeft 1 (Nat.mul u 9)
       let triM' := Bool.rec triM (Nat.add triM bTF) isTri
       let triC' := Bool.rec triC (Nat.add triC bC) isTri
       let tqM' := Bool.rec tqM (Nat.add tqM bTF) isTQ
       let tqC' := Bool.rec tqC (Nat.add tqC bC) isTQ
       azPackTauDedup col sT sTF isTri isTQ us (u :: seen)
         (Nat.add tM bT) (Nat.add tC bC) triM' triC' tqM' tqC' cont)
      (azPackTauDedup col sT sTF isTri isTQ us seen tM tC triM triC tqM tqC cont)
      (natContains u seen)

/-- Pack each distinct open-boundary vertex once into the score mask. -/
noncomputable def azPackHoleTauDedup (col sT : Nat) :
    List Nat → List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | [], _, tM, tC, cont => cont tM tC
  | u :: us, seen, tM, tC, cont =>
    Bool.rec
      (azPackHoleTauDedup col sT us (u :: seen)
        (Nat.add tM (Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) (Nat.shiftLeft col 6))))
        (Nat.add tC (Nat.shiftLeft 1 (Nat.mul u 9)))
        cont)
      (azPackHoleTauDedup col sT us seen tM tC cont)
      (natContains u seen)

/-- Build the vertex masks and incidence counts for the closed-face columns. -/
noncomputable def azPackFinals (sF sT sTF : Nat) :
    List (List Nat) → List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool
  | [], _, _, fM, aC, tM, tC, triM, triC, tqM, tqC, cont =>
    cont fM aC tM tC triM triC tqM tqC
  | _ :: _, [], _, fM, aC, tM, tC, triM, triC, tqM, tqC, cont =>
    cont fM aC tM tC triM triC tqM tqC
  | f :: fs, off :: offs, fi, fM, aC, tM, tC, triM, triC, tqM, tqC, cont =>
    let k := listLenAux f 0
    let isTri := Nat.beq k 3
    let isTQ := Nat.ble k 4
    azPackDarts off sF f fM aC fun fM aC =>
      azPackTauDedup fi sT sTF isTri isTQ f [] tM tC triM triC tqM tqC fun tM tC triM triC tqM tqC =>
        azPackFinals sF sT sTF fs offs (Nat.add fi 1) fM aC tM tC triM triC tqM tqC cont

/-- Build the vertex masks and incidence counts for the open-face columns. -/
noncomputable def azPackHoles (nf sH sT : Nat) :
    List (List Nat) → List Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], _, _, hM, aC, tM, tC, cont => cont hM aC tM tC
  | _ :: _, [], _, hM, aC, tM, tC, cont => cont hM aC tM tC
  | h :: hs, off :: offs, hi, hM, aC, tM, tC, cont =>
    azPackDarts off sH h hM aC fun hM aC =>
      azPackHoleTauDedup (Nat.add nf hi) sT h [] tM tC fun tM tC =>
        azPackHoles nf sH sT hs offs (Nat.add hi 1) hM aC tM tC cont

/-! ## §3 True Closed-Only Fast Kernel (`P.holes = []`, Flat Args + Zero-`AzCS` CPS Closers) -/

/-- Packed bit offset of an unordered vertex pair in the edge columns. -/
@[inline] noncomputable def azEIdx64 (u v : Nat) : Nat :=
  Bool.casesOn (Nat.ble u v)
    (Nat.add (Nat.shiftLeft (Nat.mul u (Nat.sub u 1)) 5) (Nat.shiftLeft v 6))
    (Nat.add (Nat.shiftLeft (Nat.mul v (Nat.sub v 1)) 5) (Nat.shiftLeft u 6))

/-- Increment one of the four face-size counters in the packed vertex word. -/
noncomputable def azVCAdd (vcPack v shift : Nat) : Nat :=
  Nat.add vcPack (Nat.shiftLeft 1 (Nat.add (Nat.shiftLeft v 5) shift))

/-- Read the four eight-bit incident-face counts for the vertex. -/
noncomputable def azGetVCC (vcPack v : Nat) : VCountP :=
  let b := Nat.shiftRight vcPack (Nat.shiftLeft v 5)
  ⟨Nat.land b 255,
   Nat.land (Nat.shiftRight b 8) 255,
   Nat.land (Nat.shiftRight b 16) 255,
   Nat.land (Nat.shiftRight b 24) 255⟩

/-- Increment an incident-face count only for a previously unseen vertex in the cycle. -/
@[inline] noncomputable def azVCAddIf (dup : Bool) (vcPack v shift : Nat) : Nat :=
  Bool.casesOn dup (azVCAdd vcPack v shift) vcPack

/-- Pack the closed face table and accumulate dart, score and vertex counts. -/
noncomputable def azScanFinalsC : List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | [], fi, nd, fsq, fTbl, vcPack => (fi, nd, fsq, fTbl, vcPack)
  | f :: fs, fi, nd, fsq, fTbl, vcPack =>
    let fi64 := Nat.shiftLeft fi 6
    let offSh := Nat.shiftLeft (Nat.shiftLeft nd 6) 3
    let fb := azScanFinalsC fs (Nat.add fi 1) nd fsq fTbl vcPack
    List.casesOn f fb fun a r1 =>
    List.casesOn r1 fb fun b r2 =>
    List.casesOn r2 fb fun c r3 =>
    List.casesOn r3
      (let ring := Nat.add c (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
         (Nat.add (Nat.shiftLeft c 12) (Nat.shiftLeft a 16))))
       let fe := Nat.add 3 (Nat.add offSh (Nat.shiftLeft ring 20))
       let vc1 := azVCAdd (azVCAdd (azVCAdd vcPack a 0) b 0) c 0
       azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 3) fsq (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1)
    fun d r4 =>
    List.casesOn r4
      (let ring := Nat.add d (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
         (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.shiftLeft a 20)))))
       let fe := Nat.add 4 (Nat.add offSh (Nat.shiftLeft ring 20))
       let vc1 := azVCAddIf (Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 8) b 8) c 8) d 8
       azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 4) (Nat.add fsq 2058) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1)
    fun e r5 =>
    List.casesOn r5
      (let ring := Nat.add e (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
         (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.add (Nat.shiftLeft e 20) (Nat.shiftLeft a 24))))))
       let fe := Nat.add 5 (Nat.add offSh (Nat.shiftLeft ring 20))
       let vc1 := azVCAddIf (Nat.beq e b || Nat.beq e c)
         (azVCAddIf (Nat.beq d a || Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 16) b 16) c 16) d 16) e 16
       azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 5) (Nat.add fsq 4819) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1)
    fun g r6 =>
    List.casesOn r6
      (let ring := Nat.add g (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
         (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.add (Nat.shiftLeft e 20)
           (Nat.add (Nat.shiftLeft g 24) (Nat.shiftLeft a 28)))))))
       let fe := Nat.add 6 (Nat.add offSh (Nat.shiftLeft ring 20))
       let vc1 := azVCAddIf (Nat.beq g b || Nat.beq g c || Nat.beq g d)
         (azVCAddIf (Nat.beq e a || Nat.beq e b || Nat.beq e c)
           (azVCAddIf (Nat.beq d a || Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 24) b 24) c 24) d 24) e 24) g 24
       azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 6) (Nat.add fsq 7120) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1)
    fun _ _ => fb

/-- Add a single oriented dart to the packed vertex mask and count. -/
@[inline] noncomputable def azAddDartC (sF : Nat) (u col64 fM aC : Nat) : Nat × Nat :=
  (Nat.add fM (Nat.shiftLeft 1 (Nat.add (Nat.mul u sF) col64)),
   Nat.add aC (Nat.shiftLeft 1 (Nat.mul u 9)))

/-- Add the face score column once per vertex using a packed seen mask. -/
@[inline] noncomputable def azAddTau1C (sT : Nat) (u fi64 seen tM tC : Nat) : Nat × Nat × Nat :=
  let bit := Nat.shiftLeft 1 u
  Bool.casesOn (Nat.beq (Nat.land seen bit) 0)
    (seen, tM, tC)
    (Nat.add seen bit,
     Nat.add tM (Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) fi64)),
     Nat.add tC (Nat.shiftLeft 1 (Nat.mul u 9)))

/-- Construct packed dart and score incidence masks for a closed map. -/
noncomputable def azPackMasksC (sF sT : Nat) :
    List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | [], _, _, fM, aC, tM, tC => (fM, aC, tM, tC)
  | f :: fs, fi64, off64, fM, aC, tM, tC =>
    let fb := azPackMasksC sF sT fs (Nat.add fi64 64) off64 fM aC tM tC
    List.casesOn f fb fun a r1 =>
    List.casesOn r1 fb fun b r2 =>
    List.casesOn r2 fb fun c r3 =>
    List.casesOn r3
      (let p1 := azAddDartC sF a off64 fM aC
       let p2 := azAddDartC sF b (Nat.add off64 64) p1.1 p1.2
       let p3 := azAddDartC sF c (Nat.add off64 128) p2.1 p2.2
       let t1 := Nat.add tM (Nat.shiftLeft 1 (Nat.add (Nat.mul a sT) fi64))
       let t2 := Nat.add t1 (Nat.shiftLeft 1 (Nat.add (Nat.mul b sT) fi64))
       let t3 := Nat.add t2 (Nat.shiftLeft 1 (Nat.add (Nat.mul c sT) fi64))
       let tc1 := Nat.add tC (Nat.shiftLeft 1 (Nat.mul a 9))
       let tc2 := Nat.add tc1 (Nat.shiftLeft 1 (Nat.mul b 9))
       let tc3 := Nat.add tc2 (Nat.shiftLeft 1 (Nat.mul c 9))
       azPackMasksC sF sT fs (Nat.add fi64 64) (Nat.add off64 192) p3.1 p3.2 t3 tc3)
    fun d r4 =>
    List.casesOn r4
      (let p1 := azAddDartC sF a off64 fM aC
       let p2 := azAddDartC sF b (Nat.add off64 64) p1.1 p1.2
       let p3 := azAddDartC sF c (Nat.add off64 128) p2.1 p2.2
       let p4 := azAddDartC sF d (Nat.add off64 192) p3.1 p3.2
       let s1 := azAddTau1C sT a fi64 0 tM tC
       let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
       let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
       let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
       azPackMasksC sF sT fs (Nat.add fi64 64) (Nat.add off64 256) p4.1 p4.2 s4.2.1 s4.2.2)
    fun e r5 =>
    List.casesOn r5
      (let p1 := azAddDartC sF a off64 fM aC
       let p2 := azAddDartC sF b (Nat.add off64 64) p1.1 p1.2
       let p3 := azAddDartC sF c (Nat.add off64 128) p2.1 p2.2
       let p4 := azAddDartC sF d (Nat.add off64 192) p3.1 p3.2
       let p5 := azAddDartC sF e (Nat.add off64 256) p4.1 p4.2
       let s1 := azAddTau1C sT a fi64 0 tM tC
       let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
       let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
       let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
       let s5 := azAddTau1C sT e fi64 s4.1 s4.2.1 s4.2.2
       azPackMasksC sF sT fs (Nat.add fi64 64) (Nat.add off64 320) p5.1 p5.2 s5.2.1 s5.2.2)
    fun g r6 =>
    List.casesOn r6
      (let p1 := azAddDartC sF a off64 fM aC
       let p2 := azAddDartC sF b (Nat.add off64 64) p1.1 p1.2
       let p3 := azAddDartC sF c (Nat.add off64 128) p2.1 p2.2
       let p4 := azAddDartC sF d (Nat.add off64 192) p3.1 p3.2
       let p5 := azAddDartC sF e (Nat.add off64 256) p4.1 p4.2
       let p6 := azAddDartC sF g (Nat.add off64 320) p5.1 p5.2
       let s1 := azAddTau1C sT a fi64 0 tM tC
       let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
       let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
       let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
       let s5 := azAddTau1C sT e fi64 s4.1 s4.2.1 s4.2.2
       let s6 := azAddTau1C sT g fi64 s5.1 s5.2.1 s5.2.2
       azPackMasksC sF sT fs (Nat.add fi64 64) (Nat.add off64 384) p6.1 p6.2 s6.2.1 s6.2.2)
    fun _ _ => fb

/-! ## §3b Shared Exact Closed-Vertex Weight Tables & Zero-Tuple CPS Closed Checker -/

/-- Packed sixteen-bit score bounds for vertices incident only to triangles and quadrilaterals. -/
noncomputable def tblLeg16S7A : Nat := nat_lit 150177580443695892808547322916375825249392334408628712626465504460106997189609246406776011784877990365473310242819856083954965423397541688437630767630663576026613423829715028453539900248142664605513344585524246447928733763795008395225185487249545614637280106458212736018937782982224367710256178
/-- Packed score entries for supported closed vertex types meeting larger faces. -/
noncomputable def tblExactRS7A : Nat := nat_lit 24268870533478439653816241239385502114210725565661378694213384155536999933809272707387627641040206382992443854138020921136799912125518871264347811740929663030407771960329758073398217377418161221412061877913750252356991592935759730264267856083967810710517393593655626221218453968187742698562531810958138269805784677340496721882469009037295195582416308125197957854547366424423101688714296403835003685371558958994715395442034744829172310479597379663792429209624200118485585122013829549421535840658548036556556094138160198042677558162626285841251669293270430986441311058622529465046706086854530685811172393397657201841156789733038224375210780353285146062185394205227476893662725784733750975804135935613868538254610735029377715899110604668928
/-- Read the closed vertex score bound when there are no pentagonal or hexagonal faces. -/
@[inline] noncomputable def sqV0FastS7A (t q : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
    (Nat.land (Nat.shiftRight tblLeg16S7A (Nat.shiftLeft (Nat.add (Nat.shiftLeft t (nat_lit 3)) q) (nat_lit 4))) (nat_lit 65535))
    (Nat.ble q (nat_lit 4))) (Nat.ble t (nat_lit 7))
/-- Evaluate the closed vertex score bound with pentagonal or hexagonal incidences. -/
@[inline] noncomputable def sqExactRFastS7A (t q r5 r6 r deg : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.add (Nat.mul (nat_lit 2058) q) (Nat.mul (nat_lit 4819) r5)) (Nat.mul (nat_lit 7120) r6))
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.add (Nat.mul (nat_lit 2058) q) (Nat.mul (nat_lit 4819) r5)) (Nat.mul (nat_lit 7120) r6))
          (Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.add (Nat.mul (nat_lit 2058) q) (Nat.mul (nat_lit 4819) r5)) (Nat.mul (nat_lit 7120) r6))
            (Bool.rec (motive := fun _ => Nat) (nat_lit 7655) (nat_lit 5915) (Nat.beq r6 (nat_lit 0)))
            (Bool.rec (motive := fun _ => Bool) false (Nat.beq r (nat_lit 1)) (Nat.beq q (nat_lit 0))))
          (Nat.beq t (nat_lit 4)))
        (Nat.land (Nat.shiftRight tblExactRS7A (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft r6 (nat_lit 2)) r5) (nat_lit 4)) (Nat.add (Nat.shiftLeft t (nat_lit 2)) q)) (nat_lit 4))) (nat_lit 65535))
        (Nat.ble t (nat_lit 3)))
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.ble r6 (nat_lit 2)) (Nat.ble r (nat_lit 3))) (Nat.ble q (nat_lit 3))))
    (Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (Bool.rec (motive := fun _ => Nat) (nat_lit 13415) (nat_lit 12160) (Nat.beq r6 (nat_lit 0)))
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq r (nat_lit 1)) (Nat.beq q (nat_lit 0))) (Nat.beq t (nat_lit 5))))
    (Nat.beq deg (nat_lit 6))) (Bool.rec (motive := fun _ => Bool) false (Nat.ble deg (nat_lit 6)) (Nat.ble (nat_lit 3) deg))
/-- Evaluate the exact closed vertex score bound from its four face counts. -/
@[inline] noncomputable def squanderVertexS7ExactFastK (t q r5 r6 : Nat) : Nat :=
  let r := Nat.add r5 r6
  Bool.rec (motive := fun _ => Nat) (sqExactRFastS7A t q r5 r6 r (Nat.add (Nat.add t q) r)) (sqV0FastS7A t q) (Nat.beq r (nat_lit 0))

/-- Mask selecting the low 192 bits of a packed accumulator. -/
def azMask192 : Nat := 6277101735386680763835789423207666416102355444464034512895
/-- Mask selecting the low 256 bits of a packed accumulator. -/
def azMask256 : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935
/-- Mask selecting the low 320 bits of a packed accumulator. -/
def azMask320 : Nat := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575
/-- Mask selecting the low 384 bits of a packed accumulator. -/
def azMask384 : Nat := 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306815

/-- Pass the packed closed face table and incidence counts to the continuation. -/
noncomputable def azScanFinalsU (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun fi nd fTbl vcPack k => k fi nd fTbl vcPack)
    (fun f _ ih fi nd fTbl vcPack k =>
      let fi64 := Nat.shiftLeft fi 6
      let offSh := Nat.shiftLeft (Nat.shiftLeft nd 6) 3
      let fb := ih (Nat.add fi 1) nd fTbl vcPack k
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (let ring := Nat.add c (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8) (Nat.add (Nat.shiftLeft c 12) (Nat.shiftLeft a 16))))
         let fe := Nat.add 3 (Nat.add offSh (Nat.shiftLeft ring 20))
         let vc1 := azVCAdd (azVCAdd (azVCAdd vcPack a 0) b 0) c 0
         ih (Nat.add fi 1) (Nat.add nd 3) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1 k)
      fun d r4 =>
      List.casesOn r4
        (let ring := Nat.add d (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8) (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.shiftLeft a 20)))))
         let fe := Nat.add 4 (Nat.add offSh (Nat.shiftLeft ring 20))
         let vc1 := azVCAddIf (Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 8) b 8) c 8) d 8
         ih (Nat.add fi 1) (Nat.add nd 4) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1 k)
      fun e r5 =>
      List.casesOn r5
        (let ring := Nat.add e (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8) (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.add (Nat.shiftLeft e 20) (Nat.shiftLeft a 24))))))
         let fe := Nat.add 5 (Nat.add offSh (Nat.shiftLeft ring 20))
         let vc1 := azVCAddIf (Nat.beq e b || Nat.beq e c) (azVCAddIf (Nat.beq d a || Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 16) b 16) c 16) d 16) e 16
         ih (Nat.add fi 1) (Nat.add nd 5) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1 k)
      fun g r6 =>
      List.casesOn r6
        (let ring := Nat.add g (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8) (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.add (Nat.shiftLeft e 20) (Nat.add (Nat.shiftLeft g 24) (Nat.shiftLeft a 28)))))))
         let fe := Nat.add 6 (Nat.add offSh (Nat.shiftLeft ring 20))
         let vc1 := azVCAddIf (Nat.beq g b || Nat.beq g c || Nat.beq g d) (azVCAddIf (Nat.beq e a || Nat.beq e b || Nat.beq e c) (azVCAddIf (Nat.beq d a || Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 24) b 24) c 24) d 24) e 24) g 24
         ih (Nat.add fi 1) (Nat.add nd 6) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1 k)
      fun _ _ => fb) fs

/-- Pass the closed face dart and score masks and counters to the continuation. -/
noncomputable def azPackMasksU (sF sT : Nat) (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun _ _ fM aC tM tC k => k fM aC tM tC)
    (fun f _ ih fi64 off64 fM aC tM tC k =>
      let fb := ih (Nat.add fi64 64) off64 fM aC tM tC k
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (let fM' := Nat.add (Nat.add (Nat.add fM (Nat.shiftLeft 1 (Nat.add (Nat.mul a sF) off64)))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul b sF) (Nat.add off64 64))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul c sF) (Nat.add off64 128)))
         let aC' := Nat.add (Nat.add (Nat.add aC (Nat.shiftLeft 1 (Nat.mul a 9)))
           (Nat.shiftLeft 1 (Nat.mul b 9))) (Nat.shiftLeft 1 (Nat.mul c 9))
         let tM' := Nat.add (Nat.add (Nat.add tM (Nat.shiftLeft 1 (Nat.add (Nat.mul a sT) fi64)))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul b sT) fi64))) (Nat.shiftLeft 1 (Nat.add (Nat.mul c sT) fi64))
         let tC' := Nat.add (Nat.add (Nat.add tC (Nat.shiftLeft 1 (Nat.mul a 9)))
           (Nat.shiftLeft 1 (Nat.mul b 9))) (Nat.shiftLeft 1 (Nat.mul c 9))
         ih (Nat.add fi64 64) (Nat.add off64 192) fM' aC' tM' tC' k)
      fun d r4 =>
      List.casesOn r4
        (let fM' := Nat.add (Nat.add (Nat.add (Nat.add fM (Nat.shiftLeft 1 (Nat.add (Nat.mul a sF) off64)))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul b sF) (Nat.add off64 64))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul c sF) (Nat.add off64 128))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul d sF) (Nat.add off64 192)))
         let aC' := Nat.add (Nat.add (Nat.add (Nat.add aC (Nat.shiftLeft 1 (Nat.mul a 9)))
           (Nat.shiftLeft 1 (Nat.mul b 9))) (Nat.shiftLeft 1 (Nat.mul c 9))) (Nat.shiftLeft 1 (Nat.mul d 9))
         let s1 := azAddTau1C sT a fi64 0 tM tC
         let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
         let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
         let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
         ih (Nat.add fi64 64) (Nat.add off64 256) fM' aC' s4.2.1 s4.2.2 k)
      fun e r5 =>
      List.casesOn r5
        (let fM' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add fM (Nat.shiftLeft 1 (Nat.add (Nat.mul a sF) off64)))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul b sF) (Nat.add off64 64))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul c sF) (Nat.add off64 128))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul d sF) (Nat.add off64 192))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul e sF) (Nat.add off64 256)))
         let aC' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add aC (Nat.shiftLeft 1 (Nat.mul a 9)))
           (Nat.shiftLeft 1 (Nat.mul b 9))) (Nat.shiftLeft 1 (Nat.mul c 9))) (Nat.shiftLeft 1 (Nat.mul d 9))) (Nat.shiftLeft 1 (Nat.mul e 9))
         let s1 := azAddTau1C sT a fi64 0 tM tC
         let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
         let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
         let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
         let s5 := azAddTau1C sT e fi64 s4.1 s4.2.1 s4.2.2
         ih (Nat.add fi64 64) (Nat.add off64 320) fM' aC' s5.2.1 s5.2.2 k)
      fun g r6 =>
      List.casesOn r6
        (let fM' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add fM (Nat.shiftLeft 1 (Nat.add (Nat.mul a sF) off64)))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul b sF) (Nat.add off64 64))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul c sF) (Nat.add off64 128))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul d sF) (Nat.add off64 192))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul e sF) (Nat.add off64 256))))
           (Nat.shiftLeft 1 (Nat.add (Nat.mul g sF) (Nat.add off64 320)))
         let aC' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add aC (Nat.shiftLeft 1 (Nat.mul a 9)))
           (Nat.shiftLeft 1 (Nat.mul b 9))) (Nat.shiftLeft 1 (Nat.mul c 9))) (Nat.shiftLeft 1 (Nat.mul d 9))) (Nat.shiftLeft 1 (Nat.mul e 9))) (Nat.shiftLeft 1 (Nat.mul g 9))
         let s1 := azAddTau1C sT a fi64 0 tM tC
         let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
         let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
         let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
         let s5 := azAddTau1C sT e fi64 s4.1 s4.2.1 s4.2.2
         let s6 := azAddTau1C sT g fi64 s5.1 s5.2.1 s5.2.2
         ih (Nat.add fi64 64) (Nat.add off64 384) fM' aC' s6.2.1 s6.2.2 k)
      fun _ _ => fb) fs

/-- Add one slot's signed coefficient difference to the appropriate magnitude accumulator. -/
@[inline] noncomputable def azD1C (pos neg sp sn : Nat) (k : Nat → Nat → Bool) : Bool :=
  Bool.casesOn (Nat.beq pos neg)
    (Bool.casesOn (Nat.ble neg pos)
      (k (Nat.add sp (Nat.sub neg pos)) sn)
      (k sp (Nat.add sn (Nat.sub pos neg))))
    (k sp sn)

/-- Accumulate signed coefficient differences for a block of 3 columns. -/
@[inline] noncomputable def azCl3C (aP aN sp sn : Nat) (k : Nat → Nat → Bool) : Bool :=
  azD1C (Nat.land aP azMask64) (Nat.land aN azMask64) sp sn fun sp sn =>
  let p1 := Nat.shiftRight aP 64; let n1 := Nat.shiftRight aN 64
  Bool.casesOn (Nat.beq p1 n1)
    (azD1C (Nat.land p1 azMask64) (Nat.land n1 azMask64) sp sn fun sp sn =>
     azD1C (Nat.shiftRight p1 64) (Nat.shiftRight n1 64) sp sn k)
    (k sp sn)

/-- Accumulate signed coefficient differences for a block of 4 columns. -/
@[inline] noncomputable def azCl4C (aP aN sp sn : Nat) (k : Nat → Nat → Bool) : Bool :=
  Bool.casesOn (Nat.beq aP aN)
    (azD1C (Nat.land aP azMask64) (Nat.land aN azMask64) sp sn fun sp sn =>
     let p1 := Nat.shiftRight aP 64; let n1 := Nat.shiftRight aN 64
     Bool.casesOn (Nat.beq p1 n1)
       (azD1C (Nat.land p1 azMask64) (Nat.land n1 azMask64) sp sn fun sp sn =>
        let p2 := Nat.shiftRight p1 64; let n2 := Nat.shiftRight n1 64
        Bool.casesOn (Nat.beq p2 n2)
          (azD1C (Nat.land p2 azMask64) (Nat.land n2 azMask64) sp sn fun sp sn =>
           azD1C (Nat.shiftRight p2 64) (Nat.shiftRight n2 64) sp sn k)
          (k sp sn))
       (k sp sn))
    (k sp sn)

/-- Accumulate signed coefficient differences for a block of 5 columns. -/
@[inline] noncomputable def azCl5C (aP aN sp sn : Nat) (k : Nat → Nat → Bool) : Bool :=
  azCl4C (Nat.land aP azMask256) (Nat.land aN azMask256) sp sn fun sp sn =>
  azD1C (Nat.shiftRight aP 256) (Nat.shiftRight aN 256) sp sn k

/-- Accumulate signed coefficient differences for a block of 6 columns. -/
@[inline] noncomputable def azCl6C (aP aN sp sn : Nat) (k : Nat → Nat → Bool) : Bool :=
  azCl4C (Nat.land aP azMask256) (Nat.land aN azMask256) sp sn fun sp sn =>
  let p := Nat.shiftRight aP 256; let n := Nat.shiftRight aN 256
  azD1C (Nat.land p azMask64) (Nat.land n azMask64) sp sn fun sp sn =>
  azD1C (Nat.shiftRight p 64) (Nat.shiftRight n 64) sp sn k

/-- Sum signed coefficient differences in blocks of four equally bounded columns. -/
@[inline] noncomputable def azCloseConstSumD4 (n aP aN : Nat) (k : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun p nv sp sn =>
      let rem := Nat.land n 3
      Bool.casesOn (Nat.beq rem 0)
        (let m := Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft rem 6)) 1
         azCl4C (Nat.land p m) (Nat.land nv m) sp sn k)
        (k sp sn))
    (fun _ ih p nv sp sn =>
      Bool.casesOn (Nat.beq p nv)
        (let pL := Nat.land p azMask256; let nL := Nat.land nv azMask256
         let pR := Nat.shiftRight p 256; let nR := Nat.shiftRight nv 256
         Bool.casesOn (Nat.beq pL nL)
           (azCl4C pL nL sp sn (ih pR nR))
           (ih pR nR sp sn))
        (k sp sn))
    (Nat.shiftRight n 2) aP aN 0 0

/-- Close the score columns using the face table and collect the common upper-bound terms. -/
@[inline] noncomputable def azCloseTauFD4 (dSh nf fTbl aP aN gp gn : Nat) (k : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ gp sPos => k gp (Nat.add gn (Nat.mul sPos azTgtSC)))
    (fun _ ih ft p nv gp sPos =>
      let pos := Nat.land p azMask64
      let neg := Nat.add (Nat.land nv azMask64) dSh
      Bool.casesOn (Nat.beq pos neg)
        (Bool.casesOn (Nat.ble neg pos)
          (ih (Nat.shiftRight ft 64) (Nat.shiftRight p 64) (Nat.shiftRight nv 64) (Nat.add gp (Nat.mul (Nat.sub neg pos) (azFaceLoSC (Nat.land ft 7)))) sPos)
          (ih (Nat.shiftRight ft 64) (Nat.shiftRight p 64) (Nat.shiftRight nv 64) gp (Nat.add sPos (Nat.sub pos neg))))
        (ih (Nat.shiftRight ft 64) (Nat.shiftRight p 64) (Nat.shiftRight nv 64) gp sPos))
    nf fTbl aP aN gp 0

/-- Close dart columns and aggregate signed coefficients by face-size class. -/
@[inline] noncomputable def azCloseDartsD4 (isR : Bool) (nf fTbl aP aN gp gn : Nat) (k : Nat → Nat → Bool) : Bool :=
  let hi3 := Bool.casesOn isR 1893000 2226000
  let hiN := Bool.casesOn isR 3141593 3693000
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ sN3 sP3 sNN sPN =>
      k (Nat.add (Nat.add gp (Nat.mul sN3 852000)) (Nat.mul sNN 1150000))
        (Nat.add (Nat.add gn (Nat.mul sP3 hi3)) (Nat.mul sPN hiN)))
    (fun _ ih ft p nv sN3 sP3 sNN sPN =>
      Bool.casesOn (Nat.beq p nv)
        (let fk := Nat.land ft 7
         let ft' := Nat.shiftRight ft 64
         Bool.casesOn (Nat.beq fk 3)
           (Bool.casesOn (Nat.beq fk 4)
             (Bool.casesOn (Nat.beq fk 5)
               (let pL := Nat.land p azMask384; let nL := Nat.land nv azMask384
                Bool.casesOn (Nat.beq pL nL)
                  (azCl6C pL nL sNN sPN (ih ft' (Nat.shiftRight p 384) (Nat.shiftRight nv 384) sN3 sP3))
                  (ih ft' (Nat.shiftRight p 384) (Nat.shiftRight nv 384) sN3 sP3 sNN sPN))
               (let pL := Nat.land p azMask320; let nL := Nat.land nv azMask320
                Bool.casesOn (Nat.beq pL nL)
                  (azCl5C pL nL sNN sPN (ih ft' (Nat.shiftRight p 320) (Nat.shiftRight nv 320) sN3 sP3))
                  (ih ft' (Nat.shiftRight p 320) (Nat.shiftRight nv 320) sN3 sP3 sNN sPN)))
             (let pL := Nat.land p azMask256; let nL := Nat.land nv azMask256
              Bool.casesOn (Nat.beq pL nL)
                (azCl4C pL nL sNN sPN (ih ft' (Nat.shiftRight p 256) (Nat.shiftRight nv 256) sN3 sP3))
                (ih ft' (Nat.shiftRight p 256) (Nat.shiftRight nv 256) sN3 sP3 sNN sPN)))
           (let pL := Nat.land p azMask192; let nL := Nat.land nv azMask192
            Bool.casesOn (Nat.beq pL nL)
              (azCl3C pL nL sN3 sP3 (fun a b => ih ft' (Nat.shiftRight p 192) (Nat.shiftRight nv 192) a b sNN sPN))
              (ih ft' (Nat.shiftRight p 192) (Nat.shiftRight nv 192) sN3 sP3 sNN sPN)))
        (k (Nat.add (Nat.add gp (Nat.mul sN3 852000)) (Nat.mul sNN 1150000))
           (Nat.add (Nat.add gn (Nat.mul sP3 hi3)) (Nat.mul sPN hiN))))
    nf fTbl aP aN 0 0 0 0

/-- Close the fully placed tableau using packed column blocks and check the contradiction. -/
noncomputable def azFinishClosed (D dSh nf nv ne fTbl aP aN tP tN gp gn : Nat) : Bool :=
  Bool.casesOn (Nat.ble (Nat.succ tP) azLim64 && Nat.ble (Nat.succ tN) azLim64) false
    (let bT := Nat.shiftLeft nf 6; let mT := Nat.sub (Nat.shiftLeft 1 bT) 1
     let rP1 := Nat.shiftRight aP bT; let rN1 := Nat.shiftRight aN bT
     let nYE := Nat.add nv ne; let bYE := Nat.shiftLeft nYE 6; let mYE := Nat.sub (Nat.shiftLeft 1 bYE) 1
     let rP2 := Nat.shiftRight rP1 bYE; let rN2 := Nat.shiftRight rN1 bYE
     let fl := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft (Nat.sub nf 1) 6)) azMask64
     let bD := Nat.add (Nat.land (Nat.shiftRight fl 3) 16383) (Nat.shiftLeft (Nat.land fl 7) 6)
     let rP3 := Nat.shiftRight rP2 bD; let rN3 := Nat.shiftRight rN2 bD
     Bool.casesOn (Nat.beq (Nat.shiftRight rP3 bD) 0 && Nat.beq (Nat.shiftRight rN3 bD) 0) false
       (let mD := Nat.sub (Nat.shiftLeft 1 bD) 1
        azCloseTauFD4 dSh nf fTbl (Nat.land aP mT) (Nat.land aN mT) gp gn fun gp1 gn1 =>
        azCloseConstSumD4 nYE (Nat.land rP1 mYE) (Nat.land rN1 mYE) fun sp sn =>
        let gp2 := Nat.add gp1 (Nat.mul sp 2000000); let gn2 := Nat.add gn1 (Nat.mul sn 2520000)
        azCloseDartsD4 false nf fTbl (Nat.land rP2 mD) (Nat.land rN2 mD) gp2 gn2 fun gp3 gn3 =>
        azCloseDartsD4 true nf fTbl rP3 rN3 gp3 gn3 fun gp4 gn4 =>
        Nat.ble (Nat.add gn4 (Nat.mul (Nat.mul azTgtSC D) azSC)) gp4))

/-- Accumulate the score columns of incident faces selected by the face-type test. -/
noncomputable def azSumFaceMatchC (nf fTbl targetV : Nat) (isTQ : Bool) (c : Nat)
    (k : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ _ acc cnt => k acc cnt)
    (fun _ ih fi ft acc cnt =>
      let fk := Nat.land ft 7
      let okK := Bool.casesOn isTQ (Nat.beq fk 3) (Nat.ble fk 4)
      let hit := Bool.casesOn okK false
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
      Bool.casesOn hit
        (ih (Nat.add fi 1) (Nat.shiftRight ft 64) acc cnt)
        (ih (Nat.add fi 1) (Nat.shiftRight ft 64) (Nat.add acc (Nat.shiftLeft c (Nat.shiftLeft fi 6))) (Nat.add cnt 1)))
    nf 0 fTbl 0 0

/-- Apply a vertex row in the packed tableau of a fully placed graph. -/
noncomputable def azStepVertC (nf nv sF maskF sT maskT fTbl vcPack : Nat)
    (afB64 rfB64 yB64 fM aC tM tC kind arg mult c aP aN tP tN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  Bool.casesOn (Nat.ble kind 3)
    (Bool.casesOn (Nat.ble kind 6 && Nat.blt arg nv) false
      (let vc := azGetVCC vcPack arg
       Bool.casesOn (Nat.beq kind 4)
         (Bool.casesOn (Nat.beq kind 5)
           (let tqe := azTQExcessS7 vc.t vc.q vc.r5 vc.r6
            Bool.casesOn (Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 tqe) false
              (azSumFaceMatchC nf fTbl arg true c fun acc cnt =>
               Bool.casesOn (Nat.blt 0 cnt) false
                 (k (Nat.add aP acc) aN (Nat.add tP (Nat.mul c cnt)) tN (Nat.add gp (Nat.mul mult (Nat.mul tqe 100000000))) gn)))
           (let te := azTriExcessS7 vc.t vc.q vc.r5 vc.r6
            Bool.casesOn (Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 te) false
              (azSumFaceMatchC nf fTbl arg false c fun acc cnt =>
               Bool.casesOn (Nat.blt 0 cnt) false
                 (k (Nat.add aP acc) aN (Nat.add tP (Nat.mul c cnt)) tN (Nat.add gp (Nat.mul mult (Nat.mul te 100000000))) gn))))
         (let wv := squanderVertexS7ExactFastK vc.t vc.q vc.r5 vc.r6
          Bool.casesOn (Nat.blt (placedFaceSq vc) wv) false
            (let tm := azGetSlice tM arg sT maskT
             let cnt := azGetCnt tC arg
             k (Nat.add aP (Nat.mul c tm)) aN (Nat.add tP (Nat.mul c cnt)) tN (Nat.add gp (Nat.mul mult (Nat.mul wv 100000000))) gn))))
    (Bool.casesOn (Nat.blt arg nv) false
      (let cnt := azGetCnt aC arg
       Bool.casesOn (Nat.blt 0 cnt) false
         (let cfm := Nat.mul c (azGetSlice fM arg sF maskF)
          Bool.casesOn (Nat.ble 2 kind)
            (let am := Nat.shiftLeft cfm afB64
             Bool.casesOn (Nat.beq kind 1)
               (k (Nat.add aP am) aN (Nat.add tP (Nat.mul c cnt)) tN (Nat.add gp (Nat.mul mult 6283185000000)) gn)
               (k aP (Nat.add aN am) tP (Nat.add tN (Nat.mul c cnt)) gp (Nat.add gn (Nat.mul mult 6283186000000))))
            (let rm := Nat.shiftLeft cfm rfB64
             Bool.casesOn (Nat.beq kind 3)
               (k (Nat.add aP rm) (Nat.add aN (Nat.shiftLeft (Nat.mul mult 2120329) (Nat.add yB64 (Nat.shiftLeft arg 6))))
                  (Nat.add tP (Nat.mul c cnt)) (Nat.add tN (Nat.mul mult 2120329)) (Nat.add gp (Nat.mul mult 2042527000000)) gn)
               (k (Nat.add aP (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.add yB64 (Nat.shiftLeft arg 6)))) (Nat.add aN rm)
                  (Nat.add tP (Nat.mul mult 2120330)) (Nat.add tN (Nat.mul c cnt)) gp (Nat.add gn (Nat.mul mult 2042526000000)))))))

/-- Apply face row seven or eight using the scaled pi-plus-s₀ bounds. -/
noncomputable def azStepFace78C (nf fTbl rfB64 kind arg mult c aP aN tP tN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  Bool.casesOn (Nat.blt arg nf) false
    (let fe := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft arg 6)) azMask64
     let fk := Nat.land fe 7
     let off64 := Nat.land (Nat.shiftRight fe 3) 16383
     let rng := Nat.shiftLeft (Nat.mul c (azRep64 fk)) (Nat.add rfB64 off64)
     let tr := Nat.mul c fk
     Bool.casesOn (Nat.beq kind 8)
       (k (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft arg 6))) (Nat.add aN rng) (Nat.add tP c) (Nat.add tN tr) gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub fk 2) 3692879000000))))
       (k (Nat.add aP rng) (Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft arg 6))) (Nat.add tP tr) (Nat.add tN c) (Nat.add gp (Nat.mul mult (Nat.mul (Nat.sub fk 2) 3692878000000))) gn))

/-- Apply a face-dart certificate row with kind between nine and fifteen. -/
noncomputable def azStepDart9At15C (fTbl afB64 rfB64 yB64 eB64 kind arg mult c aP aN tP tN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let fi := Nat.shiftRight arg 3; let j := Nat.land arg 7
  let fe := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft fi 6)) azMask64
  let fk := Nat.land fe 7
  Bool.casesOn (Nat.blt j fk) false
    (let off64 := Nat.land (Nat.shiftRight fe 3) 16383
     let ac64 := Nat.add afB64 (Nat.add off64 (Nat.shiftLeft j 6))
     Bool.casesOn (Nat.beq kind 9)
       (Bool.casesOn (Nat.beq kind 14)
         (Bool.casesOn (Nat.beq kind 12)
           (Bool.casesOn (Nat.beq kind 13)
             (Bool.casesOn (Nat.beq kind 15)
               (Bool.casesOn (Nat.beq kind 10)
                 (Bool.casesOn (Nat.beq fk 3) false (k (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))) (Nat.add aN (Nat.shiftLeft (Nat.mul mult 507000) ac64)) (Nat.add tP c) (Nat.add tN (Nat.mul mult 507000)) gp (Nat.add gn (Nat.mul mult 724000000000))))
                 (Bool.casesOn (Nat.beq fk 3) false (k (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))) (Nat.add aN (Nat.shiftLeft (Nat.mul mult 259000) ac64)) (Nat.add tP c) (Nat.add tN (Nat.mul mult 259000)) gp (Nat.add gn (Nat.mul mult 320000000000)))))
               (let v := Nat.land (Nat.shiftRight fe (Nat.add 24 (Nat.shiftLeft j 2))) 15
                let rc64 := Nat.add rfB64 (Nat.add off64 (Nat.shiftLeft j 6))
                let is3 := Nat.beq fk 3; let chi := Bool.casesOn is3 1060169 638816; let rhs := Bool.casesOn is3 2120338000000 1277632000000; let cchi := Nat.mul mult chi
                k (Nat.add (Nat.add aP (Nat.shiftLeft c ac64)) (Nat.shiftLeft cchi (Nat.add yB64 (Nat.shiftLeft v 6)))) (Nat.add aN (Nat.shiftLeft c rc64)) (Nat.add tP (Nat.add c cchi)) (Nat.add tN c) (Nat.add gp (Nat.mul mult rhs)) gn))
             (Bool.casesOn (Nat.beq fk 3) false
               (let sh := Nat.shiftRight fe (Nat.add 20 (Nat.shiftLeft j 2))
                let vp := Nat.land sh 15; let v := Nat.land (Nat.shiftRight sh 4) 15; let vn := Nat.land (Nat.shiftRight sh 8) 15
                let rc64 := Nat.add rfB64 (Nat.add off64 (Nat.shiftLeft j 6)); let c3639 := Nat.mul mult 363900
                let aP1 := Nat.add aP (Nat.shiftLeft c rc64)
                let aP2 := Nat.add aP1 (Nat.shiftLeft c3639 (Nat.add yB64 (Nat.shiftLeft vn 6)))
                let aP3 := Nat.add aP2 (Nat.shiftLeft c3639 (Nat.add yB64 (Nat.shiftLeft vp 6)))
                let aP4 := Nat.add aP3 (Nat.shiftLeft c3639 (Nat.add eB64 (azEIdx64 v vn)))
                let aP5 := Nat.add aP4 (Nat.shiftLeft c3639 (Nat.add eB64 (azEIdx64 v vp)))
                let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 600000) (Nat.add yB64 (Nat.shiftLeft v 6)))
                k aP5 aN' (Nat.add tP (Nat.mul mult 2455600)) (Nat.add tN (Nat.mul mult 600000)) (Nat.add gp (Nat.mul mult 2942000000000)) gn)))
           (Bool.casesOn (Nat.beq fk 3) false
             (let sh := Nat.shiftRight fe (Nat.add 20 (Nat.shiftLeft j 2))
              let vp := Nat.land sh 15; let v := Nat.land (Nat.shiftRight sh 4) 15; let vn := Nat.land (Nat.shiftRight sh 8) 15
              let c180 := Nat.mul mult 180000; let c125 := Nat.mul mult 125000
              let aN1 := Nat.add aN (Nat.shiftLeft c180 (Nat.add yB64 (Nat.shiftLeft v 6)))
              let aN2 := Nat.add aN1 (Nat.shiftLeft c180 (Nat.add yB64 (Nat.shiftLeft vn 6)))
              let aN3 := Nat.add aN2 (Nat.shiftLeft c180 (Nat.add yB64 (Nat.shiftLeft vp 6)))
              let aN4 := Nat.add aN3 (Nat.shiftLeft c125 (Nat.add eB64 (azEIdx64 v vn)))
              let aN5 := Nat.add aN4 (Nat.shiftLeft c125 (Nat.add eB64 (azEIdx64 v vp)))
              k (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))) aN5 (Nat.add tP c) (Nat.add tN (Nat.mul mult 790000)) gp (Nat.add gn (Nat.mul mult 1581000000000)))))
         (let v := Nat.land (Nat.shiftRight fe (Nat.add 24 (Nat.shiftLeft j 2))) 15
          let rc64 := Nat.add rfB64 (Nat.add off64 (Nat.shiftLeft j 6))
          let is3 := Nat.beq fk 3; let clo := Bool.casesOn is3 388079 287515; let rhs := Bool.casesOn is3 776158000000 575030000000; let cclo := Nat.mul mult clo
          k (Nat.add aP (Nat.shiftLeft c rc64)) (Nat.add (Nat.add aN (Nat.shiftLeft c ac64)) (Nat.shiftLeft cclo (Nat.add yB64 (Nat.shiftLeft v 6)))) (Nat.add tP c) (Nat.add tN (Nat.add c cclo)) gp (Nat.add gn (Nat.mul mult rhs))))
       (Bool.casesOn (Nat.beq fk 3) false (k (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))) (Nat.shiftLeft (Nat.mul mult 626000) ac64)) aN (Nat.add tP (Nat.mul mult 1626000)) tN (Nat.add gp (Nat.mul mult 770000000000)) gn)))

/-- Apply a face-dart certificate row with kind between sixteen and eighteen. -/
noncomputable def azStepDart16At18C (fTbl afB64 yB64 eB64 kind arg mult c aP aN tP tN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let fi := Nat.shiftRight arg 3; let j := Nat.land arg 7
  let fe := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft fi 6)) azMask64
  let fk := Nat.land fe 7
  Bool.casesOn (Nat.blt j fk) false
    (let ac64 := Nat.add afB64 (Nat.add (Nat.land (Nat.shiftRight fe 3) 16383) (Nat.shiftLeft j 6))
     Bool.casesOn (Nat.beq kind 16)
       (Bool.casesOn (Nat.beq kind 17)
         (Bool.casesOn (Nat.blt 3 fk) false
           (let sh := Nat.shiftRight fe (Nat.add 20 (Nat.shiftLeft j 2))
            let vp := Nat.land sh 15; let v := Nat.land (Nat.shiftRight sh 4) 15; let vn := Nat.land (Nat.shiftRight sh 8) 15
            let c402 := Nat.mul mult 402000
            let aP1 := Nat.add aP (Nat.shiftLeft c ac64)
            let aP2 := Nat.add aP1 (Nat.shiftLeft c402 (Nat.add yB64 (Nat.shiftLeft vn 6)))
            let aP3 := Nat.add aP2 (Nat.shiftLeft c402 (Nat.add yB64 (Nat.shiftLeft vp 6)))
            let aP4 := Nat.add aP3 (Nat.shiftLeft c402 (Nat.add eB64 (azEIdx64 v vn)))
            let aP5 := Nat.add aP4 (Nat.shiftLeft c402 (Nat.add eB64 (azEIdx64 v vp)))
            let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 315000) (Nat.add yB64 (Nat.shiftLeft v 6)))
            k aP5 aN' (Nat.add tP (Nat.mul mult 2608000)) (Nat.add tN (Nat.mul mult 315000)) (Nat.add gp (Nat.mul mult 4215000000000)) gn))
         (Bool.casesOn (Nat.beq fk 4) false (k (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))) (Nat.add aN (Nat.shiftLeft (Nat.mul mult 453000) ac64)) (Nat.add tP c) (Nat.add tN (Nat.mul mult 453000)) gp (Nat.add gn (Nat.mul mult 777000000000)))))
       (Bool.casesOn (Nat.beq fk 4) false (k (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))) (Nat.shiftLeft (Nat.mul mult 757300) ac64)) aN (Nat.add tP (Nat.mul mult 1757300)) tN (Nat.add gp (Nat.mul mult 1433000000000)) gn)))

/-- Flat zero-tuple CPS closed-only stream runner (factored per-group helpers, 1-shift header decode). -/
noncomputable def azRunStreamClosed (nf nv : Nat)
    (sF maskF sT maskT fM aC tM tC fTbl vcPack afB64 rfB64 yB64 eB64 D dSh ne mb mMask : Nat)
    (fuel st0 : Nat) : Bool :=
  let sh := Nat.add 13 mb
  let hm := Nat.sub (Nat.shiftLeft 1 sh) 1
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun st aP aN tP tN gp gn => Bool.casesOn (Nat.beq st 0) false (azFinishClosed D dSh nf nv ne fTbl aP aN tP tN gp gn))
    (fun _ ih st aP aN tP tN gp gn =>
      Bool.casesOn (Nat.beq st 0)
        (let hd := Nat.land st hm
         let kind := Nat.land hd 31
         let arg := Nat.land (Nat.shiftRight hd 5) 255
         let mult := Nat.land (Nat.shiftRight hd 13) mMask
         Bool.casesOn (Nat.beq mult 0)
           (let c := Nat.mul mult 1000000
            let k := ih (Nat.shiftRight st sh)
            Bool.casesOn (Nat.ble 9 kind && Nat.ble kind 15)
              (Bool.casesOn (Nat.ble 7 kind && Nat.ble kind 8)
                (Bool.casesOn (Nat.ble 16 kind && Nat.ble kind 18)
                  (azStepVertC nf nv sF maskF sT maskT fTbl vcPack afB64 rfB64 yB64 fM aC tM tC kind arg mult c aP aN tP tN gp gn k)
                  (azStepDart16At18C fTbl afB64 yB64 eB64 kind arg mult c aP aN tP tN gp gn k))
                (azStepFace78C nf fTbl rfB64 kind arg mult c aP aN tP tN gp gn k))
              (azStepDart9At15C fTbl afB64 rfB64 yB64 eB64 kind arg mult c aP aN tP tN gp gn k))
           false)
        (azFinishClosed D dSh nf nv ne fTbl aP aN tP tN gp gn))
    fuel st0 0 0 0 0 0 0

/-- Verify an azimuth and score pruning certificate for a graph with all faces placed. -/
noncomputable def pruneAzimTauS7AClosed (_maxFace : Nat) (P : PeelState) (D mb stream : Nat) : Bool :=
  azScanFinalsU P.finals 0 0 0 0 fun nf nd fTbl vcPack =>
  let nv := P.nv
  let ne := Nat.div (Nat.mul nv (Nat.sub nv 1)) 2
  let yBase := nf
  let eBase := Nat.add yBase nv
  let afBase := Nat.add eBase ne
  let rfBase := Nat.add afBase nd
  let sF := Nat.shiftLeft nd 6
  let sT := Nat.shiftLeft nf 6
  azPackMasksU sF sT P.finals 0 0 0 0 0 0 fun fM aC tM tC =>
  azRunStreamClosed nf nv sF (Nat.sub (Nat.shiftLeft 1 sF) 1) sT (Nat.sub (Nat.shiftLeft 1 sT) 1)
    fM aC tM tC fTbl vcPack (Nat.shiftLeft afBase 6) (Nat.shiftLeft rfBase 6)
    (Nat.shiftLeft yBase 6) (Nat.shiftLeft eBase 6)
    D (Nat.mul D azSC) ne mb (Nat.sub (Nat.shiftLeft 1 mb) 1)
    1024 stream

/-! ## §4 Open-Hole Fallback Runner (`P.holes ≠ []`) -/

/-- Replay packed certificate rows using precomputed vertex incidence masks. -/
noncomputable def azRunStreamFast (fuel : Nat) (P : PeelState) (m : AzMeta)
    (sF maskF sH maskH sT maskT sTF maskTF : Nat)
    (fM hM aC tM tC triM triC tqM tqC : Nat)
    (D mb mMask stream aP aN tP tN gp gn : Nat) : Bool :=
  Bool.rec
    (match fuel with
     | 0 => false
     | fuel' + 1 =>
       let kind := Nat.land stream 31
       let s1 := Nat.shiftRight stream 5
       let arg := Nat.land s1 255
       let s2 := Nat.shiftRight s1 8
       let mult := Nat.land s2 mMask
       let s3 := Nat.shiftRight s2 mb
       Bool.rec
         (Bool.rec
           (Bool.rec
             (Bool.rec
               (Bool.rec
                 (Bool.rec false
                   (Bool.rec false
                     (let c := Nat.mul mult 1000000
                      let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul c (azRep64 m.nh)) (Nat.shiftLeft m.khBase 6))
                      let tN' := Nat.add tN (Nat.mul c m.nh)
                      azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                        D mb mMask s3 aP aN' tP tN' gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub 15 m.nv) 1000000000000))))
                     (Nat.blt 0 m.nh && Nat.ble m.nv 15))
                   (Nat.beq kind 22))
                 (let hi := Nat.shiftRight arg 4
                  let j := Nat.land arg 15
                  Option.rec false (fun h =>
                    Bool.rec false
                      (let off := azGetNat m.hOff hi
                       let v := azGetNat h j
                       let ac := Nat.add (Nat.add m.ahBase off) j
                       let rc := Nat.add (Nat.add m.rhBase off) j
                       let c := Nat.mul mult 1000000
                       let aN' := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                       let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                       let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.shiftLeft (Nat.add m.yBase v) 6))
                       azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                         D mb mMask s3 aP2 aN' (Nat.add (Nat.add tP c) (Nat.mul mult 2120330)) (Nat.add tN c)
                         (Nat.add gp (Nat.mul mult 4240660000000)) gn)
                      (Nat.blt j (listLenAux h 0)))
                    (azGetOpt P.holes hi))
                 (Nat.beq kind 21))
               (Bool.rec
                 (let hi := Nat.shiftRight arg 4
                  let j := Nat.land arg 15
                  Option.rec false (fun h =>
                    Bool.rec false
                      (let off := azGetNat m.hOff hi
                       let v := azGetNat h j
                       let ac := Nat.add (Nat.add m.ahBase off) j
                       let rc := Nat.add (Nat.add m.rhBase off) j
                       let c := Nat.mul mult 1000000
                       let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                       let aN1 := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                       let aN2 := Nat.add aN1 (Nat.shiftLeft (Nat.mul mult 287515) (Nat.shiftLeft (Nat.add m.yBase v) 6))
                       azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                         D mb mMask s3 aP' aN2 (Nat.add tP c) (Nat.add (Nat.add tN c) (Nat.mul mult 287515))
                         gp (Nat.add gn (Nat.mul mult 575030000000)))
                      (Nat.blt j (listLenAux h 0)))
                    (azGetOpt P.holes hi))
                 (Option.rec false (fun h =>
                    let lh := listLenAux h 0
                    let off := azGetNat m.hOff arg
                    let c := Nat.mul mult 1000000
                    let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft (Nat.add m.nf arg) 6))
                    let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 1102572) (Nat.shiftLeft (Nat.add m.khBase arg) 6))
                    let tP' := Nat.add (Nat.add tP c) (Nat.mul mult 1102572)
                    let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul c (azRep64 lh)) (Nat.shiftLeft (Nat.add m.rhBase off) 6))
                    let tN' := Nat.add tN (Nat.mul c lh)
                    azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                      D mb mMask s3 aP2 aN' tP' tN' gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub lh 2) 3692879000000))))
                    (azGetOpt P.holes arg))
                 (Nat.beq kind 19))
               (Nat.ble kind 20))
             (Bool.rec
               (let fi := Nat.shiftRight arg 3
                let j := Nat.land arg 7
                Option.rec false (fun f =>
                  let k := listLenAux f 0
                  Bool.rec false
                    (let off := azGetNat m.fOff fi
                     let ac := Nat.add (Nat.add m.afBase off) j
                     let c := Nat.mul mult 1000000
                     Bool.rec
                       (Bool.rec
                         (Bool.rec
                           (Bool.rec
                             (Bool.rec false
                               (let v := azGetNat f j
                                let vn := azGetNat f (Nat.mod (Nat.add j 1) k)
                                let vp := azGetNat f (Nat.mod (Nat.add j (Nat.sub k 1)) k)
                                let c402 := Nat.mul mult 402000
                                let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                                let aP2 := Nat.add aP1 (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.yBase vn) 6))
                                let aP3 := Nat.add aP2 (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.yBase vp) 6))
                                let aP4 := Nat.add aP3 (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.eBase (azEIdx v vn)) 6))
                                let aP5 := Nat.add aP4 (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.eBase (azEIdx v vp)) 6))
                                let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 315000) (Nat.shiftLeft (Nat.add m.yBase v) 6))
                                let tP' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tP c) c402) c402) c402) c402
                                let tN' := Nat.add tN (Nat.mul mult 315000)
                                azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                  D mb mMask s3 aP5 aN' tP' tN' (Nat.add gp (Nat.mul mult 4215000000000)) gn)
                               (Nat.blt 3 k))
                             (Bool.rec false
                               (let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                                let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 453000) (Nat.shiftLeft ac 6))
                                azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                  D mb mMask s3 aP' aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 453000))
                                  gp (Nat.add gn (Nat.mul mult 777000000000)))
                               (Nat.beq k 4))
                             (Nat.beq kind 17))
                           (Bool.rec false
                             (let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                              let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 757300) (Nat.shiftLeft ac 6))
                              azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                D mb mMask s3 aP2 aN (Nat.add (Nat.add tP c) (Nat.mul mult 757300)) tN
                                (Nat.add gp (Nat.mul mult 1433000000000)) gn)
                             (Nat.beq k 4))
                           (Nat.beq kind 16))
                         (let v := azGetNat f j
                          let rc := Nat.add (Nat.add m.rfBase off) j
                          Bool.rec
                            (let chi := Bool.rec 1060169 638816 (Nat.beq k 3)
                             let rhs := Bool.rec 2120338000000 1277632000000 (Nat.beq k 3)
                             let cchi := Nat.mul mult chi
                             let aN' := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                             let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                             let aP2 := Nat.add aP1 (Nat.shiftLeft cchi (Nat.shiftLeft (Nat.add m.yBase v) 6))
                             azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                               D mb mMask s3 aP2 aN' (Nat.add (Nat.add tP c) cchi) (Nat.add tN c)
                               (Nat.add gp (Nat.mul mult rhs)) gn)
                            (let clo := Bool.rec 388079 287515 (Nat.beq k 3)
                             let rhs := Bool.rec 776158000000 575030000000 (Nat.beq k 3)
                             let cclo := Nat.mul mult clo
                             let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                             let aN1 := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                             let aN2 := Nat.add aN1 (Nat.shiftLeft cclo (Nat.shiftLeft (Nat.add m.yBase v) 6))
                             azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                               D mb mMask s3 aP' aN2 (Nat.add tP c) (Nat.add (Nat.add tN c) cclo)
                               gp (Nat.add gn (Nat.mul mult rhs)))
                            (Nat.beq kind 14))
                         (Nat.ble kind 15))
                       (Bool.rec
                         (Bool.rec false
                           (let v := azGetNat f j
                            let vn := azGetNat f (Nat.mod (Nat.add j 1) k)
                            let vp := azGetNat f (Nat.mod (Nat.add j (Nat.sub k 1)) k)
                            let e1 := Nat.add m.eBase (azEIdx v vn)
                            let e2 := Nat.add m.eBase (azEIdx v vp)
                            Bool.rec
                              (let rc := Nat.add (Nat.add m.rfBase off) j
                               let c3639 := Nat.mul mult 363900
                               let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                               let aP2 := Nat.add aP1 (Nat.shiftLeft c3639 (Nat.shiftLeft (Nat.add m.yBase vn) 6))
                               let aP3 := Nat.add aP2 (Nat.shiftLeft c3639 (Nat.shiftLeft (Nat.add m.yBase vp) 6))
                               let aP4 := Nat.add aP3 (Nat.shiftLeft c3639 (Nat.shiftLeft e1 6))
                               let aP5 := Nat.add aP4 (Nat.shiftLeft c3639 (Nat.shiftLeft e2 6))
                               let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 600000) (Nat.shiftLeft (Nat.add m.yBase v) 6))
                               let tP' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tP c) c3639) c3639) c3639) c3639
                               let tN' := Nat.add tN (Nat.mul mult 600000)
                               azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                 D mb mMask s3 aP5 aN' tP' tN' (Nat.add gp (Nat.mul mult 2942000000000)) gn)
                              (let c180 := Nat.mul mult 180000
                               let c125 := Nat.mul mult 125000
                               let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                               let aN1 := Nat.add aN (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase v) 6))
                               let aN2 := Nat.add aN1 (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase vn) 6))
                               let aN3 := Nat.add aN2 (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase vp) 6))
                               let aN4 := Nat.add aN3 (Nat.shiftLeft c125 (Nat.shiftLeft e1 6))
                               let aN5 := Nat.add aN4 (Nat.shiftLeft c125 (Nat.shiftLeft e2 6))
                               let tN' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tN c180) c180) c180) c125) c125
                               azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                 D mb mMask s3 aP' aN5 (Nat.add tP c) tN' gp (Nat.add gn (Nat.mul mult 1581000000000)))
                              (Nat.beq kind 12))
                           (Nat.beq k 3))
                         (Bool.rec false
                           (let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                            Bool.rec
                              (Bool.rec
                                (let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 507000) (Nat.shiftLeft ac 6))
                                 azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                   D mb mMask s3 aP1 aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 507000))
                                   gp (Nat.add gn (Nat.mul mult 724000000000)))
                                (let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 259000) (Nat.shiftLeft ac 6))
                                 azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                   D mb mMask s3 aP1 aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 259000))
                                   gp (Nat.add gn (Nat.mul mult 320000000000)))
                                (Nat.beq kind 10))
                              (let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 626000) (Nat.shiftLeft ac 6))
                               azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                 D mb mMask s3 aP2 aN (Nat.add (Nat.add tP c) (Nat.mul mult 626000)) tN
                                 (Nat.add gp (Nat.mul mult 770000000000)) gn)
                              (Nat.beq kind 9))
                           (Nat.beq k 3))
                         (Nat.ble kind 11))
                       (Nat.ble kind 13))
                    (Nat.blt j k))
                  (azGetOpt P.finals fi))
               (Option.rec false (fun f =>
                  let k := listLenAux f 0
                  let off := azGetNat m.fOff arg
                  let c := Nat.mul mult 1000000
                  let rng := Nat.shiftLeft (Nat.mul c (azRep64 k)) (Nat.shiftLeft (Nat.add m.rfBase off) 6)
                  let tr := Nat.mul c k
                  Bool.rec
                    (let aN' := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft arg 6))
                     azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                       D mb mMask s3 (Nat.add aP rng) aN' (Nat.add tP tr) (Nat.add tN c)
                       (Nat.add gp (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692878000000))) gn)
                    (let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft arg 6))
                     azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                       D mb mMask s3 aP' (Nat.add aN rng) (Nat.add tP c) (Nat.add tN tr)
                       gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692879000000))))
                    (Nat.beq kind 7))
                  (azGetOpt P.finals arg))
               (Nat.ble kind 8))
             (Nat.ble kind 18))
           (Bool.rec false
             (let c := Nat.mul mult 1000000
              Bool.rec
                (Bool.rec
                  (let hOcc := vCountHoles P arg
                   let vc := vCountFinals P arg
                   Bool.rec
                     (let tqe := azTQExcessS7 vc.t vc.q vc.r5 vc.r6
                      Bool.rec false
                        (let cnt := azGetCnt tqC arg
                         Bool.rec false
                           (let tqm := azGetSlice tqM arg sTF maskTF
                            azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                              D mb mMask s3 (Nat.add aP (Nat.mul c tqm)) aN
                              (Nat.add tP (Nat.mul c cnt)) tN
                              (Nat.add gp (Nat.mul mult (Nat.mul tqe 100000000))) gn)
                           (Nat.blt 0 cnt))
                        (Nat.beq hOcc 0 && Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 tqe))
                     (let te := azTriExcessS7 vc.t vc.q vc.r5 vc.r6
                      Bool.rec false
                        (let cnt := azGetCnt triC arg
                         Bool.rec false
                           (let trim := azGetSlice triM arg sTF maskTF
                            azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                              D mb mMask s3 (Nat.add aP (Nat.mul c trim)) aN
                              (Nat.add tP (Nat.mul c cnt)) tN
                              (Nat.add gp (Nat.mul mult (Nat.mul te 100000000))) gn)
                           (Nat.blt 0 cnt))
                        (Nat.beq hOcc 0 && Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 te))
                     (Nat.beq kind 5))
                  (let vc := vCountFinals P arg
                   let hOcc := vCountHoles P arg
                   let wv := minVertexWeightS7 m.effMaxF vc hOcc
                   Bool.rec false
                     (let tm := azGetSlice tM arg sT maskT
                      let cnt := azGetCnt tC arg
                      azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                        D mb mMask s3 (Nat.add aP (Nat.mul c tm)) aN
                        (Nat.add tP (Nat.mul c cnt)) tN
                        (Nat.add gp (Nat.mul mult (Nat.mul wv 100000000))) gn)
                     (Nat.blt (placedFaceSq vc) wv))
                  (Nat.beq kind 4))
                (let cnt := azGetCnt aC arg
                 Bool.rec false
                   (let fm := azGetSlice fM arg sF maskF
                    let hm := azGetSlice hM arg sH maskH
                    Bool.rec
                      (let rm := Nat.add (Nat.shiftLeft fm (Nat.shiftLeft m.rfBase 6))
                                         (Nat.shiftLeft hm (Nat.shiftLeft m.rhBase 6))
                       Bool.rec
                         (let aN' := Nat.add aN (Nat.mul c rm)
                          let tN' := Nat.add tN (Nat.mul c cnt)
                          let aP' := Nat.add aP
                            (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.shiftLeft (Nat.add m.yBase arg) 6))
                          let tP' := Nat.add tP (Nat.mul mult 2120330)
                          azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                            D mb mMask s3 aP' aN' tP' tN' gp (Nat.add gn (Nat.mul mult 2042526000000)))
                         (let aP' := Nat.add aP (Nat.mul c rm)
                          let tP' := Nat.add tP (Nat.mul c cnt)
                          let aN' := Nat.add aN
                            (Nat.shiftLeft (Nat.mul mult 2120329) (Nat.shiftLeft (Nat.add m.yBase arg) 6))
                          let tN' := Nat.add tN (Nat.mul mult 2120329)
                          azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                            D mb mMask s3 aP' aN' tP' tN' (Nat.add gp (Nat.mul mult 2042527000000)) gn)
                         (Nat.beq kind 2))
                      (let am := Nat.add (Nat.shiftLeft fm (Nat.shiftLeft m.afBase 6))
                                         (Nat.shiftLeft hm (Nat.shiftLeft m.ahBase 6))
                       Bool.rec
                         (azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                           D mb mMask s3 aP (Nat.add aN (Nat.mul c am)) tP (Nat.add tN (Nat.mul c cnt))
                           gp (Nat.add gn (Nat.mul mult 6283186000000)))
                         (azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                           D mb mMask s3 (Nat.add aP (Nat.mul c am)) aN (Nat.add tP (Nat.mul c cnt)) tN
                           (Nat.add gp (Nat.mul mult 6283185000000)) gn)
                         (Nat.beq kind 0))
                      (Nat.ble kind 1))
                   (Nat.blt 0 cnt))
                (Nat.ble kind 3))
             (Nat.blt arg m.nv))
           (Nat.ble kind 6))
         false (Nat.beq mult 0))
    (azFinishFast P m D aP aN tP tN gp gn)
    (Nat.beq stream 0)

/-- Verify an azimuth and score pruning certificate using the open-face column layout. -/
noncomputable def pruneAzimTauS7AOpen (maxFace : Nat) (P : PeelState) (D mb stream : Nat) : Bool :=
  let m := azBuildMeta maxFace P
  let sF := Nat.shiftLeft m.nd 6
  let maskF := Nat.sub (Nat.shiftLeft 1 sF) 1
  let sH := Nat.shiftLeft m.nhv 6
  let maskH := Nat.sub (Nat.shiftLeft 1 sH) 1
  let sT := Nat.shiftLeft (Nat.add m.nf m.nh) 6
  let maskT := Nat.sub (Nat.shiftLeft 1 sT) 1
  let sTF := Nat.shiftLeft m.nf 6
  let maskTF := Nat.sub (Nat.shiftLeft 1 sTF) 1
  let mMask := Nat.sub (Nat.shiftLeft 1 mb) 1
  azPackFinals sF sT sTF P.finals m.fOff 0 0 0 0 0 0 0 0 0 fun fM aC tM tC triM triC tqM tqC =>
    azPackHoles m.nf sH sT P.holes m.hOff 0 0 aC tM tC fun hM aC tM tC =>
      azRunStreamFast 1024 P m sF maskF sH maskH sT maskT sTF maskTF
        fM hM aC tM tC triM triC tqM tqC D mb mMask stream 0 0 0 0 0 0

/-- Fast pure-`Init` kernel checker for `tag = 5, D = 0`, provably identical to `pruneAzimTauS7A`. -/
noncomputable def pruneAzimTauS7AFast (maxFace : Nat) (P : PeelState) (payload : Nat) : Bool :=
  let D := Nat.land payload 4294967295
  let r1 := Nat.shiftRight payload 32
  let mb := Nat.land r1 63
  let stream := Nat.shiftRight r1 6
  Bool.rec false
    (List.casesOn P.holes
      (pruneAzimTauS7AClosed maxFace P D mb stream)
      (fun _ _ => pruneAzimTauS7AOpen maxFace P D mb stream))
    (Nat.blt 0 D && Nat.blt 0 mb && Nat.ble mb 32 && azValidState P)

end Kepler.Graphs.StaticCert
