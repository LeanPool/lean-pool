/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib Specialized Extended `StaticPeel` S7A Iso-DAG Checker Engine (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.CheckerS7AKernel`).

  Kernel-specialized twin of `Kepler.Graphs.StaticCert.CheckerS7ASpec`:
  - Reuses all shared raw primitives from `CheckerKernel.lean` & `CheckerS7Kernel.lean`
  - Zero `if`/`ite`/`dite`, zero `&&`/`||`, zero `HAdd`/`HMul`/`Nat.decEq`, zero `.match_1`
  - Direct `Bool.casesOn`/`List.casesOn`/`Option.casesOn`/`Nat.rec`/`List.rec`, unboxed `CVertInfoK`,
    bit-shift field extraction, and fast-path bypasses when `vcl ≥ 16` or `veff2 = 0`.

  Proved sound against `CheckerS7ASpec.checkPackedStaticDagS7ASpec` in `SoundS7AKernel.lean`.
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7ASpec
public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Kernel
public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7AzimFast

@[expose] public section

namespace Kepler.Graphs.StaticCert


/-! ## §1 Raw `List.rec` / `Bool.casesOn` Scans for `CheckerS7A` -/

/-- Check that no listed boundary contains both vertices. -/
noncomputable def noListContainsBothK (u v : Nat) (ls : List (List Nat)) : Bool :=
  List.rec (motive := fun _ => Bool)
    true
    (fun l _ ih =>
      Bool.casesOn (natContainsK u l) ih (Bool.casesOn (natContainsK v l) ih false)) ls

/-- Accumulate closed-face data and adjacency information. -/
noncomputable def scanFinalsGmpAdjAuxK (vcl : Nat) (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat × Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun fsq acc adj => (fsq, acc, adj))
    (fun f _ ih fsq acc adj =>
      let fb := ih (Nat.add fsq (squanderFaceFastK (listLenK f 0))) acc adj
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (let hit := Bool.casesOn (Nat.beq vcl a) (Bool.casesOn (Nat.beq vcl b) (Nat.beq vcl c) true) true
         let adj' := Bool.casesOn hit adj
           (Nat.lor adj (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c))))
         ih fsq (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft 1 (Nat.mul 16 a)))
           (Nat.shiftLeft 1 (Nat.mul 16 b))) (Nat.shiftLeft 1 (Nat.mul 16 c))) adj')
      fun d r4 =>
      List.casesOn r4
        (let hit := Bool.casesOn (Nat.beq vcl a) (Bool.casesOn (Nat.beq vcl b)
           (Bool.casesOn (Nat.beq vcl c) (Nat.beq vcl d) true) true) true
         let adj' := Bool.casesOn hit adj
           (Nat.lor adj (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b)
             (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 d)))))
         let s := Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
           (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d)))
         ih (Nat.add fsq 2058) (Nat.add acc (Nat.shiftLeft s 4)) adj')
      fun e r5 =>
      List.casesOn r5
        (let hit := Bool.casesOn (Nat.beq vcl a) (Bool.casesOn (Nat.beq vcl b)
           (Bool.casesOn (Nat.beq vcl c) (Bool.casesOn (Nat.beq vcl d) (Nat.beq vcl e) true) true) true) true
         let adj' := Bool.casesOn hit adj
           (Nat.lor adj (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b)
             (Nat.lor (Nat.shiftLeft 1 c) (Nat.lor (Nat.shiftLeft 1 d) (Nat.shiftLeft 1 e))))))
         let s := Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
           (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d)))
             (Nat.shiftLeft 1 (Nat.mul 16 e)))
         ih (Nat.add fsq 4819) (Nat.add acc (Nat.shiftLeft s 8)) adj')
      fun g r6 =>
      List.casesOn r6
        (let hit := Bool.casesOn (Nat.beq vcl a) (Bool.casesOn (Nat.beq vcl b)
           (Bool.casesOn (Nat.beq vcl c) (Bool.casesOn (Nat.beq vcl d)
             (Bool.casesOn (Nat.beq vcl e) (Nat.beq vcl g) true) true) true) true) true
         let adj' := Bool.casesOn hit adj
           (Nat.lor adj (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b)
             (Nat.lor (Nat.shiftLeft 1 c) (Nat.lor (Nat.shiftLeft 1 d)
               (Nat.lor (Nat.shiftLeft 1 e) (Nat.shiftLeft 1 g)))))))
         let s := Nat.add (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
             (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d))))
           (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 e)) (Nat.shiftLeft 1 (Nat.mul 16 g)))
         ih (Nat.add fsq 7120) (Nat.add acc (Nat.shiftLeft s 12)) adj')
      fun _ _ => fb) fs

/-- Accumulate closed-face data and adjacency information. -/
noncomputable def scanFinalsGmpAdjK (vcl : Nat) (fs : List (List Nat)) : Nat × Nat × Nat :=
  Bool.casesOn (Nat.ble 16 vcl)
    (scanFinalsGmpAdjAuxK vcl fs 0 0 0)
    (let sc := scanFinalsGmpK fs 0 0
     (sc.1, sc.2, 0))

/-- Accumulate incidences along a single open face. -/
noncomputable def scanHole1GmpK (vs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun v _ ih acc => ih (Nat.add acc (Nat.shiftLeft 1 (Nat.mul 4 v)))) vs

/-- Accumulate incident-open-face counts. -/
noncomputable def scanHolesGmpK (hs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun h _ ih acc =>
      let fb := ih (scanHole1GmpK h acc)
      List.casesOn h fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (ih (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft 1 (Nat.mul 4 a)))
          (Nat.shiftLeft 1 (Nat.mul 4 b))) (Nat.shiftLeft 1 (Nat.mul 4 c))))
      fun d r4 =>
      List.casesOn r4
        (ih (Nat.add (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft 1 (Nat.mul 4 a)))
          (Nat.shiftLeft 1 (Nat.mul 4 b))) (Nat.shiftLeft 1 (Nat.mul 4 c)))
          (Nat.shiftLeft 1 (Nat.mul 4 d))))
      fun e r5 =>
      List.casesOn r5
        (ih (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft 1 (Nat.mul 4 a)))
          (Nat.shiftLeft 1 (Nat.mul 4 b))) (Nat.shiftLeft 1 (Nat.mul 4 c)))
          (Nat.shiftLeft 1 (Nat.mul 4 d))) (Nat.shiftLeft 1 (Nat.mul 4 e))))
      fun g r6 =>
      List.casesOn r6
        (ih (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft 1 (Nat.mul 4 a)))
          (Nat.shiftLeft 1 (Nat.mul 4 b))) (Nat.shiftLeft 1 (Nat.mul 4 c)))
          (Nat.shiftLeft 1 (Nat.mul 4 d))) (Nat.shiftLeft 1 (Nat.mul 4 e)))
          (Nat.shiftLeft 1 (Nat.mul 4 g))))
      fun _ _ => fb) hs

/-! ## §2 Unboxed Contact Info & Contact Pre-Pruner -/

/-- Face incidence and weight information for a potential contact vertex. -/
structure CVertInfoK where
  /-- Whether the contact vertex is present in the current graph. -/
  ok : Bool
  /-- Number of incident triangular faces already closed. -/
  t : Nat
  /-- Number of incident quadrilateral faces already closed. -/
  q : Nat
  /-- Number of incident pentagonal faces already closed. -/
  r5 : Nat
  /-- Number of incident hexagonal faces already closed. -/
  r6 : Nat
  /-- Number of other open faces incident to the contact vertex. -/
  hRest : Nat
  /-- Additional vertex-weight lower bound from the checked classification. -/
  boost : Nat

/-- Test whether the vertex is absent from the packed adjacency row. -/
@[inline] def adjBitZeroK (adj v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight adj v) 1) 0

/-- Collect incidence counts and weight data for the listed contact vertices. -/
noncomputable def buildCInfoListK (nv vc hRestGmp vclExc adjVcl : Nat) (vclOk : Bool)
    (vs : List Nat) : List CVertInfoK :=
  List.rec (motive := fun _ => List CVertInfoK)
    []
    (fun v _ ih =>
      let info : CVertInfoK :=
        Bool.casesOn (Nat.ble nv v)
          (let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
           let b := Bool.casesOn vclOk 0 (Bool.casesOn (adjBitZeroK adjVcl v) 0 vclExc)
           ⟨true, Nat.land x 15, Nat.land (Nat.shiftRight x 4) 15,
            Nat.land (Nat.shiftRight x 8) 15, Nat.shiftRight x 12,
            permBitsGetK hRestGmp v, b⟩)
          ⟨false, 0, 0, 0, 0, 0, 0⟩
      info :: ih) vs

/-- Retrieve the incidence record for a contact vertex. -/
noncomputable def getCInfoK (xs : List CVertInfoK) : Nat → CVertInfoK :=
  List.rec (motive := fun _ => Nat → CVertInfoK)
    (fun _ => ⟨false, 0, 0, 0, 0, 0, 0⟩)
    (fun x _ ih n => Bool.casesOn (Nat.beq n 0) (ih (Nat.sub n 1)) x) xs

/-- Check that all proposed contacts are ruled out by the weight bounds. -/
noncomputable def checkContactsKilledS7AK (cInfos : List CVertInfoK) (m pClose k fsqk effk : Nat)
    (cs : List (Nat × Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => false)
    (fun cp rest ih prevCi =>
      let ci := cp.1
      let p := cp.2
      let leftClosed := Bool.casesOn (Nat.beq p 0) false (Nat.beq ci (Nat.add prevCi 1))
      let rightClosed :=
        List.casesOn rest
          (Bool.casesOn (Nat.beq pClose 0) false (Nat.beq m (Nat.add ci 1)))
          (fun nxt _ => Bool.casesOn (Nat.beq nxt.2 0) false (Nat.beq nxt.1 (Nat.add ci 1)))
      let info := getCInfoK cInfos (Nat.sub ci 2)
      Bool.casesOn info.ok (ih ci)
        (let h1 := Bool.casesOn leftClosed (Nat.add info.hRest 1) info.hRest
         let newH := Bool.casesOn rightClosed (Nat.add h1 1) h1
         let fsqB := Nat.add fsqk info.boost
         let killed :=
           Bool.casesOn (Nat.beq k 3)
             (Bool.casesOn (Nat.beq k 4)
               (Bool.casesOn (Nat.beq k 5)
                 (checkPruneKnownS7K effk fsqB info.t info.q info.r5 (Nat.add info.r6 1) newH)
                 (checkPruneKnownS7K effk fsqB info.t info.q (Nat.add info.r5 1) info.r6 newH))
               (checkPruneKnownS7K effk fsqB info.t (Nat.add info.q 1) info.r5 info.r6 newH))
             (checkPruneKnownS7K effk fsqB (Nat.add info.t 1) info.q info.r5 info.r6 newH)
         Bool.casesOn killed (ih ci) true)) cs

/-- Add peeling options after discarding the contacts already ruled out. -/
noncomputable def pushSpecsPrePrunedS7AK (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 fsqP : Nat) (cInfos : List CVertInfoK)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
     k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o : Bool)
    (sps : List PeelSpec) (st : List StaticDagFrame) : List StaticDagFrame :=
  List.rec (motive := fun _ => List StaticDagFrame)
    st
    (fun sp _ ih =>
      let info := specInfoK sp.contacts 1 0
      let lastCi := info.1
      let extraLen := info.2
      let k := Nat.add (Nat.add 2 extraLen) sp.pClose
      let c0Closed := Bool.casesOn (Nat.beq sp.pClose 0) false (Nat.beq m (Nat.add lastCi 1))
      let c1Open := specC1OpenK m sp
      let killed01 :=
        Bool.casesOn (Nat.beq k 3)
          (Bool.casesOn (Nat.beq k 4)
            (Bool.casesOn (Nat.beq k 5)
              (Bool.casesOn (Nat.beq k 6) false
                (Bool.casesOn (Bool.casesOn c0Closed k6_0o k6_0c) (Bool.casesOn c1Open k6_1c k6_1o) true))
              (Bool.casesOn (Bool.casesOn c0Closed k5_0o k5_0c) (Bool.casesOn c1Open k5_1c k5_1o) true))
            (Bool.casesOn (Bool.casesOn c0Closed k4_0o k4_0c) (Bool.casesOn c1Open k4_1c k4_1o) true))
          (Bool.casesOn (Bool.casesOn c0Closed k3_0o k3_0c) (Bool.casesOn c1Open k3_1c k3_1o) true)
      Bool.casesOn killed01
        (let killedCt :=
           List.casesOn sp.contacts false fun _ _ =>
             let fsqk := Nat.add fsqP (squanderFaceFastK k)
             let effk := effSplitMaxFaceS7K maxFace fsqk
             checkContactsKilledS7AK cInfos m sp.pClose k fsqk effk sp.contacts 1
         Bool.casesOn killedCt
           (let child := applyPeelSpecFastCK P C m holesRest c0 c1 sp
            List.casesOn child.holes
              (Bool.casesOn (Nat.ble child.nv 12)
                (Bool.casesOn (Nat.ble 16 child.nv) (StaticDagFrame.todo child :: ih) ih)
                ih)
              (fun _ _ => StaticDagFrame.todo child :: ih))
           ih)
        ih) sps

/-! ## §3 Specialized Split Engine & Main Loop (`CheckerS7AKernel`) -/

/-- Test whether the proposed split meets a precomputed score obstruction. -/
noncomputable def outKillS7AK (maxFace fsqP : Nat) (vclOk : Bool) (vclExc : Nat)
    (veffOk : Bool) (veffT veffQ veffR5 veffR6 veffH veffPl : Nat)
    (pairOk : Bool) (v2T v2Q v2R5 v2R6 v2H v2Pl : Nat) (k : Nat) : Bool :=
  let fsqk := Nat.add fsqP (squanderFaceFastK k)
  Bool.casesOn (Bool.casesOn vclOk false (Nat.ble 15410 (Nat.add fsqk vclExc)))
    (Bool.casesOn veffOk false
      (let effk := effSplitMaxFaceS7K maxFace fsqk
       let w1 := minVertexWeightS7K effk veffT veffQ veffR5 veffR6 veffH
       Bool.casesOn (Nat.ble (Nat.add 15410 veffPl) (Nat.add fsqk w1))
         (Bool.casesOn pairOk false
           (let w2 := minVertexWeightS7K effk v2T v2Q v2R5 v2R6 v2H
            Nat.ble (Nat.add (Nat.add 15410 veffPl) v2Pl) (Nat.add (Nat.add fsqk w1) w2)))
         true))
    true

/-- Finish the split check using the computed face, adjacency, and contact data. -/
noncomputable def runSplitS7AKBody (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 vcl veff veff2 fsqP vc adjVcl effMaxF hRestGmp : Nat)
    (vclOk veffOk pairOk : Bool) (tailFrames : List StaticDagFrame) :
    Option (List StaticDagFrame) :=
  let vclExc :=
    Bool.casesOn vclOk 0
      (let xv := Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535
       let tv := Nat.land xv 15
       let qv := Nat.land (Nat.shiftRight xv 4) 15
       let r5v := Nat.land (Nat.shiftRight xv 8) 15
       let r6v := Nat.shiftRight xv 12
       let plv := Nat.add (Nat.add (Nat.mul 2058 qv) (Nat.mul 4819 r5v)) (Nat.mul 7120 r6v)
       Nat.sub (squanderVertexS7ExactK tv qv r5v r6v) plv)
  let veffData : Nat × Nat × Nat × Nat × Nat × Nat :=
    Bool.casesOn veffOk (0, 0, 0, 0, 0, 0)
      (let xe := Nat.land (Nat.shiftRight vc (Nat.mul 16 veff)) 65535
       let te := Nat.land xe 15
       let qe := Nat.land (Nat.shiftRight xe 4) 15
       let r5e := Nat.land (Nat.shiftRight xe 8) 15
       let r6e := Nat.shiftRight xe 12
       let he := permBitsGetK hRestGmp veff
       let ple := Nat.add (Nat.add (Nat.mul 2058 qe) (Nat.mul 4819 r5e)) (Nat.mul 7120 r6e)
       (te, qe, r5e, r6e, he, ple))
  let veffT := veffData.1
  let veffQ := veffData.2.1
  let veffR5 := veffData.2.2.1
  let veffR6 := veffData.2.2.2.1
  let veffH := veffData.2.2.2.2.1
  let veffPl := veffData.2.2.2.2.2
  let u2 := Nat.sub veff2 1
  let v2Data : Nat × Nat × Nat × Nat × Nat × Nat :=
    Bool.casesOn pairOk (0, 0, 0, 0, 0, 0)
      (let x2 := Nat.land (Nat.shiftRight vc (Nat.mul 16 u2)) 65535
       let t2 := Nat.land x2 15
       let q2 := Nat.land (Nat.shiftRight x2 4) 15
       let r52 := Nat.land (Nat.shiftRight x2 8) 15
       let r62 := Nat.shiftRight x2 12
       let h2 := permBitsGetK hRestGmp u2
       let pl2 := Nat.add (Nat.add (Nat.mul 2058 q2) (Nat.mul 4819 r52)) (Nat.mul 7120 r62)
       (t2, q2, r52, r62, h2, pl2))
  let v2T := v2Data.1
  let v2Q := v2Data.2.1
  let v2R5 := v2Data.2.2.1
  let v2R6 := v2Data.2.2.2.1
  let v2H := v2Data.2.2.2.2.1
  let v2Pl := v2Data.2.2.2.2.2
  let c0Ok := Nat.ble (Nat.add c0 1) P.nv
  let c1Ok := Nat.ble (Nat.add c1 1) P.nv
  let x0 := Nat.land (Nat.shiftRight vc (Nat.mul 16 c0)) 65535
  let t0 := Nat.land x0 15
  let q0 := Nat.land (Nat.shiftRight x0 4) 15
  let r50 := Nat.land (Nat.shiftRight x0 8) 15
  let r60 := Nat.shiftRight x0 12
  let x1 := Nat.land (Nat.shiftRight vc (Nat.mul 16 c1)) 65535
  let t1 := Nat.land x1 15
  let q1 := Nat.land (Nat.shiftRight x1 4) 15
  let r51 := Nat.land (Nat.shiftRight x1 8) 15
  let r61 := Nat.shiftRight x1 12
  let hRest0 := permBitsGetK hRestGmp c0
  let hRest1 := permBitsGetK hRestGmp c1
  let b0 := Bool.casesOn vclOk 0 (Bool.casesOn (adjBitZeroK adjVcl c0) 0 vclExc)
  let b1 := Bool.casesOn vclOk 0 (Bool.casesOn (adjBitZeroK adjVcl c1) 0 vclExc)
  let fsq3_0 := Nat.add fsqP b0
  let fsq3_1 := Nat.add fsqP b1
  let k3_0c := Bool.casesOn c0Ok false (checkPruneKnownS7K effMaxF fsq3_0 (Nat.add t0 1) q0 r50 r60 hRest0)
  let k3_0o := Bool.casesOn c0Ok false (checkPruneKnownS7K effMaxF fsq3_0 (Nat.add t0 1) q0 r50 r60 (Nat.add hRest0 1))
  let k3_1c := Bool.casesOn c1Ok false (checkPruneKnownS7K effMaxF fsq3_1 (Nat.add t1 1) q1 r51 r61 hRest1)
  let k3_1o := Bool.casesOn c1Ok false (checkPruneKnownS7K effMaxF fsq3_1 (Nat.add t1 1) q1 r51 r61 (Nat.add hRest1 1))
  let k4 : Bool × Bool × Bool × Bool × Bool :=
    Bool.casesOn (Nat.ble 4 effMaxF) (false, false, false, false, false)
      (Bool.casesOn (outKillS7AK maxFace fsqP vclOk vclExc veffOk veffT veffQ veffR5 veffR6 veffH veffPl pairOk v2T v2Q v2R5 v2R6 v2H v2Pl 4)
        (let fsq4 := Nat.add fsqP 2058
         let eff4 := effSplitMaxFaceS7K maxFace fsq4
         let fsq4_0 := Nat.add fsq4 b0
         let fsq4_1 := Nat.add fsq4 b1
         (Bool.casesOn c0Ok false (checkPruneKnownS7K eff4 fsq4_0 t0 (Nat.add q0 1) r50 r60
             hRest0),
          Bool.casesOn c0Ok false (checkPruneKnownS7K eff4 fsq4_0 t0 (Nat.add q0 1) r50 r60 (Nat.add hRest0 1)),
          Bool.casesOn c1Ok false (checkPruneKnownS7K eff4 fsq4_1 t1 (Nat.add q1 1) r51 r61 hRest1),
          Bool.casesOn c1Ok false (checkPruneKnownS7K eff4 fsq4_1 t1 (Nat.add q1 1) r51 r61 (Nat.add hRest1 1)), false))
        (true, true, true, true, true))
  let k4_0c := k4.1
  let k4_0o := k4.2.1
  let k4_1c := k4.2.2.1
  let k4_1o := k4.2.2.2.1
  let out4 := k4.2.2.2.2
  let k5 : Bool × Bool × Bool × Bool × Bool :=
    Bool.casesOn (Nat.ble 5 effMaxF) (false, false, false, false, false)
      (Bool.casesOn (outKillS7AK maxFace fsqP vclOk vclExc veffOk veffT veffQ veffR5 veffR6 veffH veffPl pairOk v2T v2Q v2R5 v2R6 v2H v2Pl 5)
        (let fsq5 := Nat.add fsqP 4819
         let eff5 := effSplitMaxFaceS7K maxFace fsq5
         let fsq5_0 := Nat.add fsq5 b0
         let fsq5_1 := Nat.add fsq5 b1
         (Bool.casesOn c0Ok false (checkPruneKnownS7K eff5 fsq5_0 t0 q0 (Nat.add r50 1) r60
             hRest0),
          Bool.casesOn c0Ok false (checkPruneKnownS7K eff5 fsq5_0 t0 q0 (Nat.add r50 1) r60 (Nat.add hRest0 1)),
          Bool.casesOn c1Ok false (checkPruneKnownS7K eff5 fsq5_1 t1 q1 (Nat.add r51 1) r61 hRest1),
          Bool.casesOn c1Ok false (checkPruneKnownS7K eff5 fsq5_1 t1 q1 (Nat.add r51 1) r61 (Nat.add hRest1 1)), false))
        (true, true, true, true, true))
  let k5_0c := k5.1
  let k5_0o := k5.2.1
  let k5_1c := k5.2.2.1
  let k5_1o := k5.2.2.2.1
  let out5 := k5.2.2.2.2
  let k6 : Bool × Bool × Bool × Bool × Bool :=
    Bool.casesOn (Nat.ble 6 effMaxF) (false, false, false, false, false)
      (Bool.casesOn (outKillS7AK maxFace fsqP vclOk vclExc veffOk veffT veffQ veffR5 veffR6 veffH veffPl pairOk v2T v2Q v2R5 v2R6 v2H v2Pl 6)
        (let fsq6 := Nat.add fsqP 7120
         let eff6 := effSplitMaxFaceS7K maxFace fsq6
         let fsq6_0 := Nat.add fsq6 b0
         let fsq6_1 := Nat.add fsq6 b1
         (Bool.casesOn c0Ok false (checkPruneKnownS7K eff6 fsq6_0 t0 q0 r50 (Nat.add r60 1)
             hRest0),
          Bool.casesOn c0Ok false (checkPruneKnownS7K eff6 fsq6_0 t0 q0 r50 (Nat.add r60 1) (Nat.add hRest0 1)),
          Bool.casesOn c1Ok false (checkPruneKnownS7K eff6 fsq6_1 t1 q1 r51 (Nat.add r61 1) hRest1),
          Bool.casesOn c1Ok false (checkPruneKnownS7K eff6 fsq6_1 t1 q1 r51 (Nat.add r61 1) (Nat.add hRest1 1)), false))
        (true, true, true, true, true))
  let k6_0c := k6.1
  let k6_0o := k6.2.1
  let k6_1c := k6.2.2.1
  let k6_1o := k6.2.2.2.1
  let out6 := k6.2.2.2.2
  let both6 := Bool.casesOn out6 (Bool.casesOn (Bool.casesOn k6_0c false k6_0o) (Bool.casesOn k6_1c false k6_1o) true) true
  let eff1 := Bool.casesOn (Nat.beq effMaxF 6) effMaxF (Bool.casesOn both6 6 5)
  let both5 := Bool.casesOn out5 (Bool.casesOn (Bool.casesOn k5_0c false k5_0o) (Bool.casesOn k5_1c false k5_1o) true) true
  let eff2 := Bool.casesOn (Nat.beq eff1 5) eff1 (Bool.casesOn both5 5 4)
  let both4 := Bool.casesOn out4 (Bool.casesOn (Bool.casesOn k4_0c false k4_0o) (Bool.casesOn k4_1c false k4_1o) true) true
  let eff3 := Bool.casesOn (Nat.beq eff2 4) eff2 (Bool.casesOn both4 4 3)
  let both3 := Bool.casesOn (Bool.casesOn k3_0c false k3_0o) (Bool.casesOn k3_1c false k3_1o) true
  Bool.casesOn (Bool.casesOn (Nat.beq eff3 3) false both3)
    (let adj := buildAdjGmpK P.finals 0
     let specs := validSpecsGmpK eff3 15 P.nv adj C m eff3 1 2 0 []
     let cInfos := buildCInfoListK P.nv vc hRestGmp vclExc adjVcl vclOk (dropK 2 C)
     some (pushSpecsPrePrunedS7AK maxFace P C m holesRest c0 c1 fsqP cInfos
       k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
       k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o specs tailFrames))
    (some tailFrames)

/-- Replay the proposed split of an open face and update the certificate state. -/
noncomputable def runSplitS7AK (maxFace : Nat) (P : PeelState) (holeIdx rot vcl veff veff2 : Nat)
    (tailFrames : List StaticDagFrame) : Option (List StaticDagFrame) :=
  Bool.casesOn (Nat.ble (listLenK P.holes 0) holeIdx)
    (let h0 := Option.casesOn (listGetOptK P.holes holeIdx) [] (fun h => h)
     let C := rotateFastK h0 rot
     let m := listLenK C 0
     let c0 := natGetK C 0
     let c1 := natGetK C 1
     let holesRest := eraseIdxK P.holes holeIdx
     let sc := scanFinalsGmpAdjK vcl P.finals
     let fsqP := sc.1
     let vc := sc.2.1
     let adjVcl := sc.2.2
     let effMaxF := effSplitMaxFaceS7K maxFace fsqP
     let hRestGmp := scanHolesGmpK holesRest 0
     let vclOk :=
       Bool.casesOn (Nat.ble P.nv vcl)
         (Bool.casesOn (natContainsK vcl C) (Nat.beq (permBitsGetK hRestGmp vcl) 0) false)
         false
     let veffOk :=
       Bool.casesOn (Nat.ble P.nv veff)
         (Bool.casesOn (natContainsK veff C) true false)
         false
     let u2 := Nat.sub veff2 1
     let pairOk :=
       Bool.casesOn (Nat.beq veff2 0)
         (Bool.casesOn veffOk false
           (Bool.casesOn (Nat.ble P.nv u2)
             (Bool.casesOn (Nat.beq veff u2)
               (Bool.casesOn (natContainsK u2 C)
                 (Bool.casesOn (noListContainsBothK veff u2 P.finals) false
                   (noListContainsBothK veff u2 holesRest))
                 false)
               false)
             false))
         false
     runSplitS7AKBody maxFace P C m holesRest c0 c1 vcl veff veff2 fsqP vc adjVcl effMaxF hRestGmp
      vclOk veffOk pairOk tailFrames)
    none

/- `tblLeg16S7A`, `tblExactRS7A`, `sqV0FastS7A`, `sqExactRFastS7A`, `squanderVertexS7ExactFastK`
   are defined in `CheckerS7AzimFast.lean` and shared here with zero duplication. -/
/-- Packed sixteen-bit open vertex bounds indexed by quadrilateral count and minimum degree. -/
noncomputable def tblTq16S7A : Nat := nat_lit 3152732435987044179476019573922517270582066759923884594456157121786336965765707371153568031427851536544114166061537857520215469391483048148678053552914827
/-- Packed score bounds for open vertices with pentagonal or hexagonal incidences. -/
noncomputable def tblOpenE4S7A : Nat := nat_lit 1366079627506691901253756527629869398829423780693556353047280103864283352325710972436291271019384369508551706584332795816157687663872161839396125249231741348896083625053425621228149968776093470285431782117746461112425183140638917454781706952501247555127584150226289830581721352472476787291605741511734229771037511580761479687045386665702747523450985500612473717859643129597373887946166505274886513378198011233745772369786782591461057257915472287142578263305336560034800340851737610520542402935979302396942311713875981416575957256939383691926989262278889214343456252883593778664384494859854510931554211768688137788059665578639246443608064733432249528771769927918302792841645394266097655986059241429859232001681871603744706938977794693727383313707231455058517543270885527009410577156729071211329969226035774641893010531775413610735189671589907766561855718579867052244872145532757461394036745615142666793007886213915429053807666
/-- Read the open vertex lower bound for triangle and quadrilateral incidences. -/
@[inline] noncomputable def tqOpenFastS7A (q md : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
    (Nat.land (Nat.shiftRight tblTq16S7A (Nat.shiftLeft (Nat.add (Nat.shiftLeft q (nat_lit 3)) md) (nat_lit 4))) (nat_lit 65535))
    (Nat.ble md (nat_lit 7))) (Nat.ble q (nat_lit 3))
/-- Evaluate the open vertex score bound in the presence of larger faces. -/
@[inline] noncomputable def minVOpenRFastS7A (eff t q r5 r6 r md : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
    (let mdc := Bool.rec (motive := fun _ => Nat) md (nat_lit 3) (Nat.ble md (nat_lit 3))
     let base := Nat.land (Nat.shiftRight tblOpenE4S7A (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft r6 (nat_lit 2)) r5) (nat_lit 4)) (Nat.add (Nat.shiftLeft q (nat_lit 2)) (Nat.sub mdc (nat_lit 3)))) (nat_lit 4))) (nat_lit 65535)
     Bool.rec (motive := fun _ => Nat) base
       (Bool.rec (motive := fun _ => Nat) base
         (Bool.rec (motive := fun _ => Nat) base
           (Bool.rec (motive := fun _ => Nat)
             (Bool.rec (motive := fun _ => Nat) base (nat_lit 15352) (Bool.rec (motive := fun _ => Bool) false (Nat.beq q (nat_lit 3)) (Nat.beq r5 (nat_lit 0))))
             (Bool.rec (motive := fun _ => Nat)
               (Bool.rec (motive := fun _ => Nat) base (Bool.rec (motive := fun _ => Nat) base (nat_lit 13754) (Nat.beq q (nat_lit 1))) (Nat.beq r5 (nat_lit 2)))
               (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) base (nat_lit 13051) (Nat.beq q (nat_lit 3)))
                 (Bool.rec (motive := fun _ => Nat) (nat_lit 13466) (nat_lit 13051) (Nat.beq t (nat_lit 0))) (Nat.beq q (nat_lit 2)))
               (Nat.beq r5 (nat_lit 1)))
             (Nat.beq r6 (nat_lit 0)))
           (Nat.ble r6 (nat_lit 1)))
         (Nat.beq md (nat_lit 5)))
       (Nat.ble (nat_lit 4) eff))
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.ble r6 (nat_lit 2)) (Nat.ble r (nat_lit 3))) (Nat.ble q (nat_lit 3)))
/-- Lower bound on the weight forced by the vertex's present incidences. -/
noncomputable def minVertexWeightS7FastK (eff t q r5 r6 hOcc : Nat) : Nat :=
  let r := Nat.add r5 r6; let md := Nat.add (Nat.add (Nat.add t q) r) hOcc
  Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
        (Bool.rec (motive := fun _ => Nat) (minVOpenRFastS7A eff t q r5 r6 r md) (sqExactRFastS7A t q r5 r6 r md) (Nat.beq hOcc (nat_lit 0)))
        (Nat.ble md (nat_lit 6)))
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) (tqOpenFastS7A q md)
          (Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
            (Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (nat_lit 13051) (Nat.ble (nat_lit 5) eff))
            (Nat.beq md (nat_lit 5))) (Nat.beq t (nat_lit 0)))
          (Nat.beq q (nat_lit 4)))
        (sqV0FastS7A t q) (Nat.beq hOcc (nat_lit 0)))
      (Nat.beq r (nat_lit 0)))
    (Nat.ble md (nat_lit 7))
/-- Check the score obstruction with the placed-face contribution supplied. -/
@[inline] noncomputable def checkPruneKnownPfsqS7FastK (eff fsq t q r5 r6 hOcc pfsq : Nat) : Bool :=
  Nat.ble (Nat.add (nat_lit 15410) pfsq) (Nat.add fsq (minVertexWeightS7FastK eff t q r5 r6 hOcc))
/-- Quaternary trie for peeling states at low certificate keys. -/
inductive Map4S7A where
  | empty | leaf (v : PeelState) | node (c0 c1 c2 c3 : Map4S7A)
/-- Peeling-state table with a separate root entry and two key ranges. -/
structure TblS7A where
  /-- Peeling state associated with certificate key zero. -/
  s0 : Option PeelState
  /-- Quaternary trie used for the low certificate keys. -/
  low : Map4S7A
  /-- General map used for the remaining certificate keys. -/
  high : StaticCertMap
/-- Select the branch corresponding to one base-four digit of the key. -/
@[inline] noncomputable def m4Step (m : Map4S7A) (d : Nat) : Map4S7A :=
  Map4S7A.rec (motive := fun _ => Map4S7A) .empty (fun _ => .empty)
    (fun c0 c1 c2 c3 _ _ _ _ => Bool.rec (motive := fun _ => Map4S7A) (Bool.rec (motive := fun _ => Map4S7A) (Bool.rec (motive := fun _ => Map4S7A) c3 c2 (Nat.beq d (nat_lit 2))) c1 (Nat.beq d (nat_lit 1))) c0 (Nat.beq d (nat_lit 0))) m
/-- Look up a small key using four successive trie steps. -/
@[inline] noncomputable def m4Get (m : Map4S7A) (s : Nat) : Option PeelState :=
  Map4S7A.rec (motive := fun _ => Option PeelState) none (fun v => some v) (fun _ _ _ _ _ _ _ _ => none)
    (m4Step (m4Step (m4Step (m4Step m (Nat.shiftRight s (nat_lit 6))) (Nat.land (Nat.shiftRight s (nat_lit 4)) (nat_lit 3))) (Nat.land (Nat.shiftRight s (nat_lit 2)) (nat_lit 3))) (Nat.land s (nat_lit 3)))
/-- Update a low-key trie entry at the indicated recursion depth. -/
noncomputable def m4SetAux : Nat → Map4S7A → Nat → PeelState → Map4S7A :=
  Nat.rec (motive := fun _ => Map4S7A → Nat → PeelState → Map4S7A) (fun _ _ v => .leaf v) fun k ih m s v =>
    let d := Nat.land (Nat.shiftRight s (Nat.shiftLeft k (nat_lit 1))) (nat_lit 3)
    let e := Map4S7A.empty
    Map4S7A.rec (motive := fun _ => Map4S7A)
      (Bool.rec (motive := fun _ => Map4S7A) (Bool.rec (motive := fun _ => Map4S7A) (Bool.rec (motive := fun _ => Map4S7A) (.node e e e (ih e s v)) (.node e e (ih e s v) e) (Nat.beq d (nat_lit 2))) (.node e (ih e s v) e e) (Nat.beq d (nat_lit 1))) (.node (ih e s v) e e e) (Nat.beq d (nat_lit 0)))
      (fun _ => e)
      (fun c0 c1 c2 c3 _ _ _ _ =>
        Bool.rec (motive := fun _ => Map4S7A) (Bool.rec (motive := fun _ => Map4S7A) (Bool.rec (motive := fun _ => Map4S7A) (.node c0 c1 c2 (ih c3 s v)) (.node c0 c1 (ih c2 s v) c3) (Nat.beq d (nat_lit 2))) (.node c0 (ih c1 s v) c2 c3) (Nat.beq d (nat_lit 1))) (.node (ih c0 s v) c1 c2 c3) (Nat.beq d (nat_lit 0))) m
/-- Read a peeling state from the table entry for its key. -/
@[inline] noncomputable def tblS7AGet (t : TblS7A) (s : Nat) : Option PeelState :=
  Bool.rec (motive := fun _ => Option PeelState) (Bool.rec (motive := fun _ => Option PeelState) (mapGetAuxK (nat_lit 20) t.high s) (m4Get t.low s) (Nat.ble s (nat_lit 255))) t.s0 (Nat.beq s (nat_lit 0))
/-- Insert a peeling state in the table entry for its key. -/
@[inline] noncomputable def tblS7ASet (t : TblS7A) (s : Nat) (v : PeelState) : TblS7A :=
  Bool.rec (motive := fun _ => TblS7A) (Bool.rec (motive := fun _ => TblS7A) ⟨t.s0, t.low, mapSetAuxK (nat_lit 20) t.high s v⟩ ⟨t.s0, m4SetAux (nat_lit 4) t.low s v, t.high⟩ (Nat.ble s (nat_lit 255))) ⟨some v, t.low, t.high⟩ (Nat.beq s (nat_lit 0))
/-- Construct a peeling-state table from the listed key-state pairs. -/
noncomputable def tblS7AOfList (es : List (Nat × PeelState)) : TblS7A :=
  List.rec (motive := fun _ => TblS7A) ⟨none, .empty, .empty⟩ (fun e _ ih => tblS7ASet ih e.1 e.2) es
/-! ## §4 Fast Incremental State Engine (`CheckerS7AKernel`) -/

/-- Compute the length of the list from the supplied accumulator. -/
noncomputable def listLenS7AK {α : Type} (xs : List α) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun _ _ ih acc => ih (Nat.add acc (nat_lit 1))) xs

/-- Read a list entry using zero outside the list bounds. -/
noncomputable def natGetS7AK (xs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun _ => nat_lit 0)
    (fun x _ ih n => Bool.rec (motive := fun _ => Nat) (ih (Nat.sub n (nat_lit 1))) x (Nat.beq n (nat_lit 0))) xs

/-- Return the indexed entry if present. -/
noncomputable def listGetOptS7AK {α : Type} (xs : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α)
    (fun _ => none)
    (fun x _ ih n => Bool.rec (motive := fun _ => Option α) (ih (Nat.sub n (nat_lit 1))) (some x) (Nat.beq n (nat_lit 0))) xs

/-- Test whether the list contains the natural number. -/
noncomputable def natContainsS7AK (x : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool)
    false
    (fun y _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq x y)) xs

/-- Concatenate the two lists preserving the order of each. -/
noncomputable def appendS7AK {α : Type} (xs ys : List α) : List α :=
  List.rec (motive := fun _ => List α) ys (fun x _ ih => x :: ih) xs

/-- Discard the specified number of leading entries. -/
noncomputable def dropS7AK {α : Type} (n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α)
    (fun xs => xs)
    (fun _ ih xs => List.rec (motive := fun _ => List α) [] (fun _ xs' _ => ih xs') xs) n

/-- Retain the specified number of leading entries. -/
noncomputable def takeS7AK {α : Type} (n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α)
    (fun _ => [])
    (fun _ ih xs => List.rec (motive := fun _ => List α) [] (fun x xs' _ => x :: ih xs') xs) n

/-- Remove the indexed entry from the list. -/
noncomputable def eraseIdxS7AK {α : Type} (xs : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α)
    (fun _ => [])
    (fun x xs' ih n => Bool.rec (motive := fun _ => List α) (x :: ih (Nat.sub n (nat_lit 1))) xs' (Nat.beq n (nat_lit 0))) xs

/-- Rotate the active cycle by the supplied offset. -/
noncomputable def rotateFastS7AK (l : List Nat) (r : Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun _ _ _ =>
    let k := Nat.mod r (listLenS7AK l (nat_lit 0))
    Bool.rec (motive := fun _ => List Nat) (appendS7AK (dropS7AK k l) (takeS7AK k l)) l (Nat.beq k (nat_lit 0))) l

/-- Smaller of two natural numbers. -/
noncomputable def natMinS7AK (a b : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) b a (Nat.ble a b)

/-- Read the four-bit image of a vertex in the packed permutation. -/
noncomputable def permBitsGetS7AK (permBits v : Nat) : Nat :=
  Nat.land (Nat.shiftRight permBits (Nat.shiftLeft v (nat_lit 2))) (nat_lit 15)

/-- Look up the lower bound for a face of the given size. -/
noncomputable def squanderFaceFastS7AK (k : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (nat_lit 7120) (Nat.beq k (nat_lit 6)))
        (nat_lit 4819) (Nat.beq k (nat_lit 5)))
      (nat_lit 2058) (Nat.beq k (nat_lit 4)))
    (nat_lit 0) (Nat.beq k (nat_lit 3))

/-- Check for an edge in the packed adjacency relation. -/
noncomputable def hasEdgeGmpS7AK (adj u v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight adj (Nat.add (Nat.shiftLeft u (nat_lit 4)) v)) (nat_lit 1)) (nat_lit 1)

/-- Accumulate incidences along a single open face. -/
noncomputable def scanHole1GmpS7AK (vs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun v _ ih acc => ih (Nat.add acc (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft v (nat_lit 2))))) vs

/-- Accumulate incident-open-face counts. -/
noncomputable def scanHolesGmpS7AK (hs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun h _ ih acc =>
      let fb := ih (scanHole1GmpS7AK h acc)
      List.rec (motive := fun _ => Nat) fb (fun a r1 _ =>
      List.rec (motive := fun _ => Nat) fb (fun b r2 _ =>
      List.rec (motive := fun _ => Nat) fb (fun c r3 _ =>
      List.rec (motive := fun _ => Nat)
        (ih (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a (nat_lit 2))))
          (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft b (nat_lit 2)))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft c (nat_lit 2)))))
        (fun d r4 _ =>
        List.rec (motive := fun _ => Nat)
          (ih (Nat.add (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a (nat_lit 2))))
            (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft b (nat_lit 2)))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft c (nat_lit 2))))
            (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft d (nat_lit 2)))))
          (fun e r5 _ =>
          List.rec (motive := fun _ => Nat)
            (ih (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a (nat_lit 2))))
              (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft b (nat_lit 2)))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft c (nat_lit 2))))
              (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft d (nat_lit 2)))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft e (nat_lit 2)))))
            (fun g r6 _ =>
            List.rec (motive := fun _ => Nat)
              (ih (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a (nat_lit 2))))
                (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft b (nat_lit 2)))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft c (nat_lit 2))))
                (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft d (nat_lit 2)))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft e (nat_lit 2))))
                (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft g (nat_lit 2)))))
              (fun _ _ _ => fb) r6) r5) r4) r3) r2) r1) h) hs

/-- Pending and committed frames of the packed peeling certificate replay. -/
inductive DagFrameS7A where
  | todo (P : PeelState) (nf fsq vc adj fmask : Nat)
  | todoSlow (P : PeelState)
  | commit (slot : Nat) (P : PeelState)

/-- Convert the replay stack to frames evaluated by the general implementation. -/
noncomputable def mapTodoSlowS7A (fs : List StaticDagFrame) : List DagFrameS7A :=
  List.rec (motive := fun _ => List DagFrameS7A)
    []
    (fun fr _ ih =>
      StaticDagFrame.rec (motive := fun _ => List DagFrameS7A)
        (fun P => .todoSlow P :: ih)
        (fun slot P => .commit slot P :: ih) fr) fs

/-- Set both directed bits for the unordered edge in the adjacency table. -/
noncomputable def addEdgeAdjS7A (adj u v : Nat) : Nat :=
  Nat.lor adj (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.add (Nat.shiftLeft u (nat_lit 4)) v))
    (Nat.shiftLeft (nat_lit 1) (Nat.add (Nat.shiftLeft v (nat_lit 4)) u)))

/-- Validate a closed face and accumulate its packed incidence and score data. -/
noncomputable def checkFaceAndAddS7A {α : Type} (f : List Nat) (nf fsq vc adj fmask : Nat)
    (onOk : Nat → Nat → Nat → Nat → Nat → α) (onBad : α) : α :=
  Bool.rec (motive := fun _ => α)
    (let bitF := Nat.shiftLeft (nat_lit 1) nf
     let nf' := Nat.add nf (nat_lit 1)
     List.rec (motive := fun _ => α) onBad (fun a r1 _ =>
     List.rec (motive := fun _ => α) onBad (fun b r2 _ =>
     List.rec (motive := fun _ => α) onBad (fun c r3 _ =>
     List.rec (motive := fun _ => α)
       (Bool.rec (motive := fun _ => α) onBad
         (let bA := Nat.shiftLeft (nat_lit 1) a; let bB := Nat.shiftLeft (nat_lit 1) b; let bC := Nat.shiftLeft (nat_lit 1) c
          let m2 := Nat.add bA bB
          Bool.rec (motive := fun _ => α) onBad
            (Bool.rec (motive := fun _ => α)
              (let vc' := Nat.add (Nat.add (Nat.add vc (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a (nat_lit 4))))
                 (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft b (nat_lit 4)))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft c (nat_lit 4)))
               let fm' := Nat.lor fmask (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft a (nat_lit 5)))
                 (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft b (nat_lit 5))) (Nat.shiftLeft bitF (Nat.shiftLeft c (nat_lit 5)))))
               let sa := Nat.shiftLeft a (nat_lit 4); let sb := Nat.shiftLeft b (nat_lit 4); let sc := Nat.shiftLeft c (nat_lit 4)
                 let adj' := Nat.lor adj (Nat.lor (Nat.shiftLeft (Nat.lor bB bC) sa)
                   (Nat.lor (Nat.shiftLeft (Nat.lor bA bC) sb) (Nat.shiftLeft (Nat.lor bA bB) sc)))
               onOk nf' fsq vc' adj' fm')
              onBad
              (Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool)
                  (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.shiftLeft c (nat_lit 4))) (nat_lit 15)) (nat_lit 15))
                  true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.shiftLeft b (nat_lit 4))) (nat_lit 15)) (nat_lit 15)))
                true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.shiftLeft a (nat_lit 4))) (nat_lit 15)) (nat_lit 15))))
            (Bool.rec (motive := fun _ => Bool) false
              (Nat.beq (Nat.land m2 bC) (nat_lit 0)) (Nat.beq (Nat.land bA bB) (nat_lit 0))))
         (Nat.beq (Nat.shiftRight (Nat.lor a (Nat.lor b c)) (nat_lit 4)) (nat_lit 0)))
       (fun d r4 _ =>
       List.rec (motive := fun _ => α)
         (Bool.rec (motive := fun _ => α) onBad
           (let bA := Nat.shiftLeft (nat_lit 1) a; let bB := Nat.shiftLeft (nat_lit 1) b; let bC := Nat.shiftLeft (nat_lit 1) c; let bD := Nat.shiftLeft (nat_lit 1) d
            let m2 := Nat.add bA bB; let m3 := Nat.add m2 bC
            Bool.rec (motive := fun _ => α) onBad
              (Bool.rec (motive := fun _ => α)
                (let s := Nat.add (Nat.add (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a (nat_lit 4))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft b (nat_lit 4))))
                   (Nat.add (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft c (nat_lit 4))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft d (nat_lit 4))))
                 let vc' := Nat.add vc (Nat.shiftLeft s (nat_lit 4))
                 let fm' := Nat.lor fmask (Nat.lor (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft a (nat_lit 5))) (Nat.shiftLeft bitF (Nat.shiftLeft b (nat_lit 5))))
                   (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft c (nat_lit 5))) (Nat.shiftLeft bitF (Nat.shiftLeft d (nat_lit 5)))))
                 let sa := Nat.shiftLeft a (nat_lit 4); let sb := Nat.shiftLeft b (nat_lit 4); let sc := Nat.shiftLeft c (nat_lit 4); let sd := Nat.shiftLeft d (nat_lit 4)
                   let adj' := Nat.lor adj (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.lor bB bD) sa) (Nat.shiftLeft (Nat.lor bA bC) sb))
                     (Nat.lor (Nat.shiftLeft (Nat.lor bB bD) sc) (Nat.shiftLeft (Nat.lor bC bA) sd)))
                 onOk nf' (Nat.add fsq (nat_lit 2058)) vc' adj' fm')
                onBad
                (Bool.rec (motive := fun _ => Bool)
                  (Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool)
                      (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft d (nat_lit 4)) (nat_lit 4))) (nat_lit 15)) (nat_lit 15))
                      true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft c (nat_lit 4)) (nat_lit 4))) (nat_lit 15)) (nat_lit 15)))
                    true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft b (nat_lit 4)) (nat_lit 4))) (nat_lit 15)) (nat_lit 15)))
                  true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft a (nat_lit 4)) (nat_lit 4))) (nat_lit 15)) (nat_lit 15))))
              (Bool.rec (motive := fun _ => Bool) false
                (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land m3 bD) (nat_lit 0)) (Nat.beq (Nat.land m2 bC) (nat_lit 0)))
                (Nat.beq (Nat.land bA bB) (nat_lit 0))))
           (Nat.beq (Nat.shiftRight (Nat.lor (Nat.lor a b) (Nat.lor c d)) (nat_lit 4)) (nat_lit 0)))
         (fun e r5 _ =>
         List.rec (motive := fun _ => α)
           (Bool.rec (motive := fun _ => α) onBad
             (let bA := Nat.shiftLeft (nat_lit 1) a; let bB := Nat.shiftLeft (nat_lit 1) b; let bC := Nat.shiftLeft (nat_lit 1) c; let bD := Nat.shiftLeft (nat_lit 1) d; let bE := Nat.shiftLeft (nat_lit 1) e
              let m2 := Nat.add bA bB; let m3 := Nat.add m2 bC; let m4 := Nat.add m3 bD
              Bool.rec (motive := fun _ => α) onBad
                (Bool.rec (motive := fun _ => α)
                  (let s := Nat.add (Nat.add (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a (nat_lit 4))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft b (nat_lit 4))))
                     (Nat.add (Nat.add (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft c (nat_lit 4))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft d (nat_lit 4))))
                       (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft e (nat_lit 4))))
                   let vc' := Nat.add vc (Nat.shiftLeft s (nat_lit 8))
                   let fm' := Nat.lor fmask (Nat.lor (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft a (nat_lit 5))) (Nat.shiftLeft bitF (Nat.shiftLeft b (nat_lit 5))))
                     (Nat.lor (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft c (nat_lit 5))) (Nat.shiftLeft bitF (Nat.shiftLeft d (nat_lit 5)))) (Nat.shiftLeft bitF (Nat.shiftLeft e (nat_lit 5)))))
                   let sa := Nat.shiftLeft a (nat_lit 4); let sb := Nat.shiftLeft b (nat_lit 4); let sc := Nat.shiftLeft c (nat_lit 4); let sd := Nat.shiftLeft d (nat_lit 4); let se := Nat.shiftLeft e (nat_lit 4)
                     let adj' := Nat.lor adj (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.lor bB bE) sa) (Nat.shiftLeft (Nat.lor bA bC) sb))
                       (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.lor bB bD) sc) (Nat.shiftLeft (Nat.lor bC bE) sd)) (Nat.shiftLeft (Nat.lor bD bA) se)))
                   onOk nf' (Nat.add fsq (nat_lit 4819)) vc' adj' fm')
                  onBad
                  (Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool)
                      (Bool.rec (motive := fun _ => Bool)
                        (Bool.rec (motive := fun _ => Bool)
                          (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft e (nat_lit 4)) (nat_lit 8))) (nat_lit 15)) (nat_lit 15))
                          true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft d (nat_lit 4)) (nat_lit 8))) (nat_lit 15)) (nat_lit 15)))
                        true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft c (nat_lit 4)) (nat_lit 8))) (nat_lit 15)) (nat_lit 15)))
                      true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft b (nat_lit 4)) (nat_lit 8))) (nat_lit 15)) (nat_lit 15)))
                    true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft a (nat_lit 4)) (nat_lit 8))) (nat_lit 15)) (nat_lit 15))))
                (Bool.rec (motive := fun _ => Bool) false
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land m4 bE) (nat_lit 0)) (Nat.beq (Nat.land m3 bD) (nat_lit 0)))
                    (Nat.beq (Nat.land m2 bC) (nat_lit 0)))
                  (Nat.beq (Nat.land bA bB) (nat_lit 0))))
             (Nat.beq (Nat.shiftRight (Nat.lor (Nat.lor (Nat.lor a b) (Nat.lor c d)) e) (nat_lit 4)) (nat_lit 0)))
           (fun g r6 _ =>
           List.rec (motive := fun _ => α)
             (Bool.rec (motive := fun _ => α) onBad
               (let bA := Nat.shiftLeft (nat_lit 1) a; let bB := Nat.shiftLeft (nat_lit 1) b; let bC := Nat.shiftLeft (nat_lit 1) c; let bD := Nat.shiftLeft (nat_lit 1) d; let bE := Nat.shiftLeft (nat_lit 1) e; let bG := Nat.shiftLeft (nat_lit 1) g
                let m2 := Nat.add bA bB; let m3 := Nat.add m2 bC; let m4 := Nat.add m3 bD; let m5 := Nat.add m4 bE
                Bool.rec (motive := fun _ => α) onBad
                  (Bool.rec (motive := fun _ => α)
                    (let s := Nat.add (Nat.add (Nat.add (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a (nat_lit 4))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft b (nat_lit 4))))
                         (Nat.add (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft c (nat_lit 4))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft d (nat_lit 4)))))
                       (Nat.add (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft e (nat_lit 4))) (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft g (nat_lit 4))))
                     let vc' := Nat.add vc (Nat.shiftLeft s (nat_lit 12))
                     let fm' := Nat.lor fmask (Nat.lor (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft a (nat_lit 5))) (Nat.shiftLeft bitF (Nat.shiftLeft b (nat_lit 5))))
                       (Nat.lor (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft c (nat_lit 5))) (Nat.shiftLeft bitF (Nat.shiftLeft d (nat_lit 5))))
                         (Nat.lor (Nat.shiftLeft bitF (Nat.shiftLeft e (nat_lit 5))) (Nat.shiftLeft bitF (Nat.shiftLeft g (nat_lit 5))))))
                     let sa := Nat.shiftLeft a (nat_lit 4); let sb := Nat.shiftLeft b (nat_lit 4); let sc := Nat.shiftLeft c (nat_lit 4); let sd := Nat.shiftLeft d (nat_lit 4); let se := Nat.shiftLeft e (nat_lit 4); let sg := Nat.shiftLeft g (nat_lit 4)
                       let adj' := Nat.lor adj (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.lor bB bG) sa) (Nat.shiftLeft (Nat.lor bA bC) sb))
                         (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.lor bB bD) sc) (Nat.shiftLeft (Nat.lor bC bE) sd))
                                  (Nat.lor (Nat.shiftLeft (Nat.lor bD bG) se) (Nat.shiftLeft (Nat.lor bE bA) sg))))
                     onOk nf' (Nat.add fsq (nat_lit 7120)) vc' adj' fm')
                    onBad
                    (Bool.rec (motive := fun _ => Bool)
                      (Bool.rec (motive := fun _ => Bool)
                        (Bool.rec (motive := fun _ => Bool)
                          (Bool.rec (motive := fun _ => Bool)
                            (Bool.rec (motive := fun _ => Bool)
                              (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft g (nat_lit 4)) (nat_lit 12))) (nat_lit 15)) (nat_lit 15))
                              true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft e (nat_lit 4)) (nat_lit 12))) (nat_lit 15)) (nat_lit 15)))
                            true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft d (nat_lit 4)) (nat_lit 12))) (nat_lit 15)) (nat_lit 15)))
                          true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft c (nat_lit 4)) (nat_lit 12))) (nat_lit 15)) (nat_lit 15)))
                        true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft b (nat_lit 4)) (nat_lit 12))) (nat_lit 15)) (nat_lit 15)))
                      true (Nat.beq (Nat.land (Nat.shiftRight vc (Nat.add (Nat.shiftLeft a (nat_lit 4)) (nat_lit 12))) (nat_lit 15)) (nat_lit 15))))
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (Bool.rec (motive := fun _ => Bool) false
                        (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land m5 bG) (nat_lit 0)) (Nat.beq (Nat.land m4 bE) (nat_lit 0)))
                        (Nat.beq (Nat.land m3 bD) (nat_lit 0)))
                      (Nat.beq (Nat.land m2 bC) (nat_lit 0)))
                    (Nat.beq (Nat.land bA bB) (nat_lit 0))))
               (Nat.beq (Nat.shiftRight (Nat.lor (Nat.lor (Nat.lor a b) (Nat.lor c d)) (Nat.lor e g)) (nat_lit 4)) (nat_lit 0)))
             (fun _ _ _ => onBad) r6) r5) r4) r3) r2) r1) f)
    onBad
    (Nat.ble (nat_lit 31) nf)

/-- Scan the root faces to initialize the packed replay frame. -/
noncomputable def initRootAuxS7A (fs : List (List Nat)) (P : PeelState) :
    Nat → Nat → Nat → Nat → Nat → DagFrameS7A :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → DagFrameS7A)
    (fun nf fsq vc adj fmask => .todo P nf fsq vc adj fmask)
    (fun f _ ih nf fsq vc adj fmask =>
      checkFaceAndAddS7A f nf fsq vc adj fmask ih (.todoSlow P)) fs

/-- Choose the packed or general initial replay frame for the root graph. -/
noncomputable def initRootFrameS7A (root : PeelState) : DagFrameS7A :=
  Bool.rec (motive := fun _ => DagFrameS7A)
    (initRootAuxS7A root.finals root (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))
    (.todoSlow root)
    (Nat.ble (nat_lit 16) root.nv)

/-- Check whether two vertices have disjoint closed-face incidence masks. -/
noncomputable def fmaskDisjointS7A (fmask u v : Nat) : Bool :=
  let mu := Nat.land (Nat.shiftRight fmask (Nat.shiftLeft u (nat_lit 5))) (nat_lit 4294967295)
  let mv := Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v (nat_lit 5))) (nat_lit 4294967295)
  Nat.beq (Nat.land mu mv) (nat_lit 0)

/-- Pack vertex labels into four-bit entries, rejecting labels above fifteen. -/
noncomputable def packC4CheckedS7A (vs : List Nat) : Nat → Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Nat → Option Nat)
    (fun _ acc => some acc)
    (fun v _ ih sh acc =>
      Bool.rec (motive := fun _ => Option Nat)
        (ih (Nat.add sh (nat_lit 4)) (Nat.add acc (Nat.shiftLeft v sh)))
        none
        (Nat.ble (nat_lit 16) v)) vs

/-- Retrieve the four-bit vertex entry at a contact position. -/
noncomputable def cGet4S7A (cBits i : Nat) : Nat :=
  Nat.land (Nat.shiftRight cBits (Nat.shiftLeft i (nat_lit 2))) (nat_lit 15)

/-- Extract the boundary arc between two contact positions. -/
noncomputable def arcSliceExtS7A (Cext : List Nat) (iStart iEnd : Nat) : List Nat :=
  takeS7AK (Nat.add (Nat.sub iEnd iStart) (nat_lit 1)) (dropS7AK iStart Cext)

/-- Compute the boundary cycles obtained from the ordered contacts. -/
noncomputable def applyContactsExtS7A (Cext : List Nat) (cBits : Nat) (cs : List (Nat × Nat)) :
    Nat → Nat → List Nat → List (List Nat) → (Nat × Nat × List Nat × List (List Nat)) :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → List (List Nat) → (Nat × Nat × List Nat × List (List Nat)))
    (fun lastCi nextV faceAcc holesAcc => (lastCi, nextV, faceAcc, holesAcc))
    (fun cp _ ih lastCi nextV faceAcc holesAcc =>
      let nextCi := cp.1
      let p := cp.2
      let vNext := cGet4S7A cBits nextCi
      let faceAcc' := Bool.rec (motive := fun _ => List Nat)
        (appendS7AK (appendS7AK faceAcc (freshRangeK p nextV)) [vNext])
        (appendS7AK faceAcc [vNext])
        (Nat.beq p (nat_lit 0))
      let holesAcc' := Bool.rec (motive := fun _ => List (List Nat))
        (appendS7AK holesAcc [appendS7AK (arcSliceExtS7A Cext lastCi nextCi) (freshRangeRevK p nextV [])])
        (Bool.rec (motive := fun _ => List (List Nat))
          (appendS7AK holesAcc [arcSliceExtS7A Cext lastCi nextCi])
          holesAcc
          (Nat.beq nextCi (Nat.add lastCi (nat_lit 1))))
        (Nat.beq p (nat_lit 0))
      ih nextCi (Nat.add nextV p) faceAcc' holesAcc') cs

/-- Apply the peeling option using the extended active cycle. -/
noncomputable def applyPeelSpecExtS7A (P : PeelState) (Cext : List Nat) (cBits m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat) (contacts : List (Nat × Nat)) (pClose : Nat) : PeelState :=
  List.rec (motive := fun _ => PeelState)
    (let newFace := Bool.rec (motive := fun _ => List Nat)
       (appendS7AK [c0, c1] (freshRangeK pClose P.nv))
       [c0, c1]
       (Nat.beq pClose (nat_lit 0))
     let subHoles := Bool.rec (motive := fun _ => List (List Nat))
       [appendS7AK (arcSliceExtS7A Cext (nat_lit 1) m) (freshRangeRevK pClose P.nv [])]
       (Bool.rec (motive := fun _ => List (List Nat))
         [arcSliceExtS7A Cext (nat_lit 1) m]
         []
         (Nat.beq m (nat_lit 2)))
       (Nat.beq pClose (nat_lit 0))
     ⟨Nat.add P.nv pClose, newFace :: P.finals, appendS7AK holesRest subHoles⟩)
    (fun _ _ _ =>
      let r := applyContactsExtS7A Cext cBits contacts (nat_lit 1) P.nv [c0, c1] []
      let lastCi := r.1
      let nextV := r.2.1
      let faceAcc := r.2.2.1
      let holesAcc := r.2.2.2
      let newFace := Bool.rec (motive := fun _ => List Nat)
        (appendS7AK faceAcc (freshRangeK pClose nextV))
        faceAcc
        (Nat.beq pClose (nat_lit 0))
      let subHoles := Bool.rec (motive := fun _ => List (List Nat))
        (appendS7AK holesAcc [appendS7AK (arcSliceExtS7A Cext lastCi m) (freshRangeRevK pClose nextV [])])
        (Bool.rec (motive := fun _ => List (List Nat))
          (appendS7AK holesAcc [arcSliceExtS7A Cext lastCi m])
          holesAcc
          (Nat.beq m (Nat.add lastCi (nat_lit 1))))
        (Nat.beq pClose (nat_lit 0))
      ⟨Nat.add nextV pClose, newFace :: P.finals, appendS7AK holesRest subHoles⟩)
    contacts

/-- Peeling state and cached incidences used to enumerate a face split. -/
structure SplitCtxS7A where
  /-- Maximum permitted face size for the split. -/
  maxFace : Nat
  /-- Peeling state before splitting the chosen open face. -/
  P : PeelState
  /-- Number of faces. -/
  nf : Nat
  /-- Sum of squared face sizes before splitting. -/
  fsq : Nat
  /-- Packed incident-face counts indexed by vertex. -/
  vc : Nat
  /-- Packed adjacency relation on the current vertices. -/
  adj : Nat
  /-- Bit mask of vertices on the active face cycle. -/
  fmask : Nat
  /-- Face cycle extended for cyclic indexing during the split. -/
  Cext : List Nat
  /-- Packed vertices of the face being split. -/
  cBits : Nat
  /-- Length of the active open face cycle. -/
  m : Nat
  /-- Other open face cycles carried forward unchanged. -/
  holesRest : List (List Nat)
  /-- First contact in the active face boundary order. -/
  c0 : Nat
  /-- Second contact in the active face boundary order. -/
  c1 : Nat
  /-- Packed incident-open-face counts outside the active face. -/
  hRestGmp : Nat
  /-- Additional weight bound from the checked vertex classification. -/
  vclExc : Nat
  /-- Vertex selected by the classification test. -/
  vcl : Nat
  /-- Result of checking the vertex classification. -/
  vclOk : Bool
  /-- Mask of allowed face sizes for the current split. -/
  kMask : Nat

/-- Test whether reversed contact choices yield a score obstruction. -/
noncomputable def checkContactsKilledRevS7A (ctx : SplitCtxS7A) (fsqk effk k : Nat)
    (contactsRev : List (Nat × Nat)) : Nat → Bool → Bool :=
  List.rec (motive := fun _ => Nat → Bool → Bool)
    (fun _ _ => false)
    (fun cp rest ih nextCi nextPZero =>
      let ci := cp.1
      let p := cp.2
      let v := cGet4S7A ctx.cBits ci
      let pZero := Nat.beq p (nat_lit 0)
      Bool.rec (motive := fun _ => Bool)
        (let prevCi := List.rec (motive := fun _ => Nat) (nat_lit 1) (fun nxt _ _ => nxt.1) rest
         let lc := Bool.rec (motive := fun _ => Bool) false (Nat.beq ci (Nat.add prevCi (nat_lit 1))) pZero
         let rc := Bool.rec (motive := fun _ => Bool) false (Nat.beq nextCi (Nat.add ci (nat_lit 1))) nextPZero
         let h0 := permBitsGetS7AK ctx.hRestGmp v
         let h1 := Bool.rec (motive := fun _ => Nat) (Nat.add h0 (nat_lit 1)) h0 lc
         let newH := Bool.rec (motive := fun _ => Nat) (Nat.add h1 (nat_lit 1)) h1 rc
         let b := Bool.rec (motive := fun _ => Nat) (nat_lit 0)
           (Bool.rec (motive := fun _ => Nat) (nat_lit 0) ctx.vclExc (fmaskDisjointS7A ctx.fmask ctx.vcl v)) ctx.vclOk
         let fsqB := Nat.add fsqk b
         let x := Nat.land (Nat.shiftRight ctx.vc (Nat.shiftLeft v (nat_lit 4))) (nat_lit 65535)
         let t := Nat.land x (nat_lit 15)
         let q := Nat.land (Nat.shiftRight x (nat_lit 4)) (nat_lit 15)
         let r5 := Nat.land (Nat.shiftRight x (nat_lit 8)) (nat_lit 15)
         let r6 := Nat.shiftRight x (nat_lit 12)
         let pl := Nat.add (Nat.add (Nat.mul (nat_lit 2058) q) (Nat.mul (nat_lit 4819) r5)) (Nat.mul (nat_lit 7120) r6)
         let killed :=
           Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
                 (checkPruneKnownPfsqS7FastK effk fsqB t q r5 (Nat.add r6 (nat_lit 1)) newH (Nat.add pl (nat_lit 7120)))
                 (checkPruneKnownPfsqS7FastK effk fsqB t q (Nat.add r5 (nat_lit 1)) r6 newH (Nat.add pl (nat_lit 4819))) (Nat.beq k (nat_lit 5)))
               (checkPruneKnownPfsqS7FastK effk fsqB t (Nat.add q (nat_lit 1)) r5 r6 newH (Nat.add pl (nat_lit 2058))) (Nat.beq k (nat_lit 4)))
             (checkPruneKnownPfsqS7FastK effk fsqB (Nat.add t (nat_lit 1)) q r5 r6 newH pl) (Nat.beq k (nat_lit 3))
         Bool.rec (motive := fun _ => Bool) (ih ci pZero) true killed)
        (ih ci pZero)
        (Nat.ble ctx.P.nv v)) contactsRev


/-- Apply the peeling option using the extended active cycle. -/
noncomputable def applyPeelSpecExtFastS7A (P : PeelState) (Cext : List Nat) (cBits m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat) (contactsRev : List (Nat × Nat)) (pClose : Nat) : PeelState :=
  List.rec (motive := fun _ => PeelState)
    (let newFace := Bool.rec (motive := fun _ => List Nat)
       (c0 :: c1 :: freshRangeK pClose P.nv)
       [c0, c1]
       (Nat.beq pClose (nat_lit 0))
     let subHoles := Bool.rec (motive := fun _ => List (List Nat))
       (appendS7AK holesRest [appendS7AK (arcSliceExtS7A Cext (nat_lit 1) m) (freshRangeRevK pClose P.nv [])])
       (Bool.rec (motive := fun _ => List (List Nat))
         (appendS7AK holesRest [arcSliceExtS7A Cext (nat_lit 1) m])
         holesRest
         (Nat.beq m (nat_lit 2)))
       (Nat.beq pClose (nat_lit 0))
     ⟨Nat.add P.nv pClose, newFace :: P.finals, subHoles⟩)
    (fun cp rest1 _ =>
      List.rec (motive := fun _ => PeelState)
        (let ci := cp.1
         let p1 := cp.2
         let vNext := cGet4S7A cBits ci
         let nextV := Nat.add P.nv p1
         let faceMid := Bool.rec (motive := fun _ => List Nat)
           (appendS7AK (freshRangeK p1 P.nv) (vNext :: freshRangeK pClose nextV))
           (vNext :: freshRangeK pClose nextV)
           (Nat.beq p1 (nat_lit 0))
         let newFace := c0 :: c1 :: faceMid
         let h1 := Bool.rec (motive := fun _ => List (List Nat))
           [appendS7AK (arcSliceExtS7A Cext (nat_lit 1) ci) (freshRangeRevK p1 P.nv [])]
           (Bool.rec (motive := fun _ => List (List Nat))
             [arcSliceExtS7A Cext (nat_lit 1) ci]
             []
             (Nat.beq ci (nat_lit 2)))
           (Nat.beq p1 (nat_lit 0))
         let subHoles := Bool.rec (motive := fun _ => List (List Nat))
           (appendS7AK holesRest (appendS7AK h1 [appendS7AK (arcSliceExtS7A Cext ci m) (freshRangeRevK pClose nextV [])]))
           (Bool.rec (motive := fun _ => List (List Nat))
             (appendS7AK holesRest (appendS7AK h1 [arcSliceExtS7A Cext ci m]))
             (appendS7AK holesRest h1)
             (Nat.beq m (Nat.add ci (nat_lit 1))))
           (Nat.beq pClose (nat_lit 0))
         ⟨Nat.add nextV pClose, newFace :: P.finals, subHoles⟩)
        (fun _ _ _ =>
          applyPeelSpecExtS7A P Cext cBits m holesRest c0 c1 (revAccK contactsRev []) pClose)
        rest1)
    contactsRev

/-- Enumerate closing choices at the current contact of the active face. -/
noncomputable def closeLoopS7A (ctx : SplitCtxS7A) (contactsRev : List (Nat × Nat))
    (isTop c1Open : Bool) (lastCi curLen count : Nat) : Nat → List DagFrameS7A → List DagFrameS7A :=
  Nat.rec (motive := fun _ => Nat → List DagFrameS7A → List DagFrameS7A)
    (fun _ acc => acc)
    (fun _ ih p acc =>
      let tail := ih (Nat.add p (nat_lit 1)) acc
      let edgeSkip := Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool)
          (hasEdgeGmpS7AK ctx.adj (cGet4S7A ctx.cBits lastCi) ctx.c0)
          false
          (Nat.ble ctx.m (Nat.add lastCi (nat_lit 1))))
        (Nat.beq p (nat_lit 0))
      Bool.rec (motive := fun _ => List DagFrameS7A)
        (let k := Nat.add curLen p
         let c0Closed := Bool.rec (motive := fun _ => Bool) false (Nat.beq ctx.m (Nat.add lastCi (nat_lit 1))) (Nat.beq p (nat_lit 0))
         let c1Op := Bool.rec (motive := fun _ => Bool) c1Open
           (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) true false (Nat.beq ctx.m (nat_lit 2))) (Nat.beq p (nat_lit 0))) isTop
         let bitIdx := Nat.add (Nat.shiftLeft (Nat.sub k (nat_lit 3)) (nat_lit 2))
           (Nat.add (Bool.rec (motive := fun _ => Nat) (nat_lit 2) (nat_lit 0) c0Closed) (Bool.rec (motive := fun _ => Nat) (nat_lit 1) (nat_lit 0) c1Op))
         let killed01 := Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (Nat.beq (Nat.land (Nat.shiftRight ctx.kMask bitIdx) (nat_lit 1)) (nat_lit 1))
             (Nat.ble k (nat_lit 6)))
           (Nat.ble (nat_lit 3) k)
         Bool.rec (motive := fun _ => List DagFrameS7A)
           (let killedCt := List.rec (motive := fun _ => Bool) false (fun _ _ _ =>
              let fsqk := Nat.add ctx.fsq (squanderFaceFastS7AK k)
              let effk := effSplitMaxFaceS7K ctx.maxFace fsqk
              checkContactsKilledRevS7A ctx fsqk effk k contactsRev ctx.m (Nat.beq p (nat_lit 0))) contactsRev
            Bool.rec (motive := fun _ => List DagFrameS7A)
              (let child := applyPeelSpecExtFastS7A ctx.P ctx.Cext ctx.cBits ctx.m ctx.holesRest ctx.c0 ctx.c1 contactsRev p
               let pushChild :=
                 Bool.rec (motive := fun _ => List DagFrameS7A)
                   (checkFaceAndAddS7A (List.rec (motive := fun _ => List Nat) [] (fun f _ _ => f) child.finals)
                     ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask
                     (fun nf' fsq' vc' adj' fmask' => DagFrameS7A.todo child nf' fsq' vc' adj' fmask' :: tail)
                     (DagFrameS7A.todoSlow child :: tail))
                   (DagFrameS7A.todoSlow child :: tail)
                   (Nat.ble (nat_lit 16) child.nv)
               List.rec (motive := fun _ => List DagFrameS7A)
                 (Bool.rec (motive := fun _ => List DagFrameS7A)
                   (Bool.rec (motive := fun _ => List DagFrameS7A) pushChild tail (Nat.ble (nat_lit 16) child.nv))
                   tail
                   (Nat.ble child.nv (nat_lit 12)))
                 (fun _ _ _ => pushChild)
                 child.holes)
              tail
              killedCt)
           tail
           killed01)
        tail
        edgeSkip) count

/-- Enumerate fresh-vertex counts for the next specified contact. -/
noncomputable def contPLoopS7A (ctx : SplitCtxS7A) (lastCi nextCi curLen curFresh : Nat)
    (contactsRev : List (Nat × Nat)) (isTop c1Open : Bool)
    (rec : Nat → Nat → Nat → List (Nat × Nat) → Bool → Bool → List DagFrameS7A → List DagFrameS7A)
    (count : Nat) : Nat → List DagFrameS7A → List DagFrameS7A :=
  Nat.rec (motive := fun _ => Nat → List DagFrameS7A → List DagFrameS7A)
    (fun _ tail => tail)
    (fun _ ih p tail =>
      let tail1 := ih (Nat.add p (nat_lit 1)) tail
      let pZero := Nat.beq p (nat_lit 0)
      let edgeSkip := Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool)
          (hasEdgeGmpS7AK ctx.adj (cGet4S7A ctx.cBits lastCi) (cGet4S7A ctx.cBits nextCi))
          false
          (Nat.ble nextCi (Nat.add lastCi (nat_lit 1))))
        pZero
      Bool.rec (motive := fun _ => List DagFrameS7A)
        (let c1Op' := Bool.rec (motive := fun _ => Bool) c1Open
           (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) true false pZero) (Nat.beq nextCi (nat_lit 2))) isTop
         rec nextCi (Nat.add (Nat.add curLen p) (nat_lit 1)) (Nat.add curFresh p) ((nextCi, p) :: contactsRev) false c1Op' tail1)
        tail1
        edgeSkip) count

/-- Enumerate the admissible next contact positions along the cycle. -/
noncomputable def contCiLoopS7A (ctx : SplitCtxS7A) (lastCi curLen curFresh maxP2 : Nat)
    (contactsRev : List (Nat × Nat)) (isTop c1Open : Bool)
    (rec : Nat → Nat → Nat → List (Nat × Nat) → Bool → Bool → List DagFrameS7A → List DagFrameS7A)
    (count : Nat) : Nat → List DagFrameS7A → List DagFrameS7A :=
  Nat.rec (motive := fun _ => Nat → List DagFrameS7A → List DagFrameS7A)
    (fun _ tail => tail)
    (fun _ ih nextCi tail =>
      let tail1 := ih (Nat.add nextCi (nat_lit 1)) tail
      contPLoopS7A ctx lastCi nextCi curLen curFresh contactsRev isTop c1Open rec (Nat.add maxP2 (nat_lit 1)) (nat_lit 0) tail1) count

/-- Enumerate legal peeling options with a bound on the search. -/
noncomputable def validSpecsS7A (eff3 : Nat) (ctx : SplitCtxS7A) (fuel : Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → Bool → Bool → List DagFrameS7A → List DagFrameS7A :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List (Nat × Nat) → Bool → Bool → List DagFrameS7A → List DagFrameS7A)
    (fun _ _ _ _ _ _ tail => tail)
    (fun _ ih lastCi curLen curFresh contactsRev isTop c1Open tail =>
      let tail1 :=
        Bool.rec (motive := fun _ => List DagFrameS7A) tail
          (Bool.rec (motive := fun _ => List DagFrameS7A) tail
            (let next0 := Nat.add lastCi (nat_lit 1)
             Bool.rec (motive := fun _ => List DagFrameS7A)
               (let remF2 := Nat.sub eff3 (Nat.add curLen (nat_lit 1))
                let remV2 := Nat.sub (nat_lit 15) (Nat.add ctx.P.nv curFresh)
                let maxP2 := natMinS7AK remF2 remV2
                contCiLoopS7A ctx lastCi curLen curFresh maxP2 contactsRev isTop c1Open ih (Nat.sub ctx.m next0) next0 tail)
               tail
               (Nat.ble ctx.m next0))
            (Nat.ble (Nat.add ctx.P.nv curFresh) (nat_lit 15)))
          (Nat.ble (Nat.add curLen (nat_lit 1)) eff3)
      Bool.rec (motive := fun _ => List DagFrameS7A) tail1
        (Bool.rec (motive := fun _ => List DagFrameS7A) tail1
          (let minP := Bool.rec (motive := fun _ => Nat) (Nat.sub (nat_lit 3) curLen) (nat_lit 0) (Nat.ble (nat_lit 3) curLen)
           let remF := Nat.sub eff3 curLen
           let remV := Nat.sub (nat_lit 15) (Nat.add ctx.P.nv curFresh)
           let maxP := natMinS7AK remF remV
           Bool.rec (motive := fun _ => List DagFrameS7A)
             tail1
             (closeLoopS7A ctx contactsRev isTop c1Open lastCi curLen (Nat.add (Nat.sub maxP minP) (nat_lit 1)) minP tail1)
             (Nat.ble minP maxP))
          (Nat.ble (Nat.add ctx.P.nv curFresh) (nat_lit 15)))
        (Nat.ble curLen eff3)) fuel

/-- Evaluate the single- and two-vertex score obstructions for a split. -/
noncomputable def outKillFastS7A (maxFace fsqk vc hRestGmp veff veff2 : Nat)
    (vclOk veffOk pairOk : Bool) (vclExc : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      (let effk := effSplitMaxFaceS7K maxFace fsqk
       let xe := Nat.land (Nat.shiftRight vc (Nat.shiftLeft veff (nat_lit 4))) (nat_lit 65535)
       let te := Nat.land xe (nat_lit 15)
       let qe := Nat.land (Nat.shiftRight xe (nat_lit 4)) (nat_lit 15)
       let r5e := Nat.land (Nat.shiftRight xe (nat_lit 8)) (nat_lit 15)
       let r6e := Nat.shiftRight xe (nat_lit 12)
       let he := permBitsGetS7AK hRestGmp veff
       let ple := Nat.add (Nat.add (Nat.mul (nat_lit 2058) qe) (Nat.mul (nat_lit 4819) r5e)) (Nat.mul (nat_lit 7120) r6e)
       let w1 := minVertexWeightS7K effk te qe r5e r6e he
       Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) false
           (let u2 := Nat.sub veff2 (nat_lit 1)
            let x2 := Nat.land (Nat.shiftRight vc (Nat.shiftLeft u2 (nat_lit 4))) (nat_lit 65535)
            let t2 := Nat.land x2 (nat_lit 15)
            let q2 := Nat.land (Nat.shiftRight x2 (nat_lit 4)) (nat_lit 15)
            let r52 := Nat.land (Nat.shiftRight x2 (nat_lit 8)) (nat_lit 15)
            let r62 := Nat.shiftRight x2 (nat_lit 12)
            let h2 := permBitsGetS7AK hRestGmp u2
            let pl2 := Nat.add (Nat.add (Nat.mul (nat_lit 2058) q2) (Nat.mul (nat_lit 4819) r52)) (Nat.mul (nat_lit 7120) r62)
            let w2 := minVertexWeightS7K effk t2 q2 r52 r62 h2
            Nat.ble (Nat.add (Nat.add (nat_lit 15410) ple) pl2) (Nat.add (Nat.add fsqk w1) w2))
           pairOk)
         true
         (Nat.ble (Nat.add (nat_lit 15410) ple) (Nat.add fsqk w1)))
      veffOk)
    true
    (Bool.rec (motive := fun _ => Bool) false (Nat.ble (nat_lit 15410) (Nat.add fsqk vclExc)) vclOk)

/-- Evaluate the weighted row indicated by the coefficient and column masks. -/
noncomputable def evalKMaskRowS7A (effk fsqk_0 fsqk_1 : Nat) (c0Ok c1Ok : Bool)
    (t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 : Nat) : Nat :=
  let a0c := Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7K effk fsqk_0 t0 q0 r50 r60 h0 p0) c0Ok
  let a0o := Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7K effk fsqk_0 t0 q0 r50 r60 (Nat.add h0 (nat_lit 1)) p0) c0Ok
  Bool.rec (motive := fun _ => Nat)
    (let a1c := Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7K effk fsqk_1 t1 q1 r51 r61 h1 p1) c1Ok
     let a1o := Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7K effk fsqk_1 t1 q1 r51 r61 (Nat.add h1 (nat_lit 1)) p1) c1Ok
     Bool.rec (motive := fun _ => Nat)
       (Nat.lor (Nat.lor (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 3) a0c) (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 12) a0o))
                (Nat.lor (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 10) a1c) (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 5) a1o)))
       (nat_lit 15)
       (Bool.rec (motive := fun _ => Bool) false a1o a1c))
    (nat_lit 15)
    (Bool.rec (motive := fun _ => Bool) false a0o a0c)


/-- Remove the indexed open face and count vertex incidences of its complement. -/
noncomputable def extractHoleScanS7A (hs : List (List Nat)) :
    Nat → Option (List Nat × List (List Nat) × Nat) :=
  List.rec (motive := fun _ => Nat → Option (List Nat × List (List Nat) × Nat))
    (fun _ => none)
    (fun h rest ih idx =>
      Bool.rec (motive := fun _ => Option (List Nat × List (List Nat) × Nat))
        (Option.rec (motive := fun _ => Option (List Nat × List (List Nat) × Nat)) none
          (fun r => some (r.1, h :: r.2.1, scanHolesGmpS7AK [h] r.2.2))
          (ih (Nat.sub idx (nat_lit 1))))
        (some (h, rest, scanHolesGmpS7AK rest (nat_lit 0)))
        (Nat.beq idx (nat_lit 0))) hs

/-- Pack the active cycle, its vertex mask, and its length in one traversal. -/
noncomputable def packC4MaskLenS7A (vs : List Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat) :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat))
    (fun _ acc cm len => some (acc, cm, len))
    (fun v _ ih sh acc cm len =>
      Bool.rec (motive := fun _ => Option (Nat × Nat × Nat))
        (ih (Nat.add sh (nat_lit 4)) (Nat.add acc (Nat.shiftLeft v sh)) (Nat.lor cm (Nat.shiftLeft (nat_lit 1) v)) (Nat.add len (nat_lit 1)))
        none
        (Nat.ble (nat_lit 16) v)) vs

/-- Read whether the selected vertex bit belongs to the mask. -/
noncomputable def bitMemS7A (mask v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask v) (nat_lit 1)) (nat_lit 1)

/-- Check score obstructions using the cached vertex counts and placed weights. -/
noncomputable def outKillHoistedS7A (maxFace fsqk : Nat)
    (vclOk : Bool) (vclExc : Nat)
    (veffOk : Bool) (te qe r5e r6e he ple : Nat)
    (pairOk : Bool) (t2 q2 r52 r62 h2 pl2 : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      (let effk := effSplitMaxFaceS7K maxFace fsqk
       let w1 := minVertexWeightS7FastK effk te qe r5e r6e he
       Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) false
           (let w2 := minVertexWeightS7FastK effk t2 q2 r52 r62 h2
            Nat.ble (Nat.add (Nat.add (nat_lit 15410) ple) pl2) (Nat.add (Nat.add fsqk w1) w2))
           pairOk)
         true
         (Nat.ble (Nat.add (nat_lit 15410) ple) (Nat.add fsqk w1)))
      veffOk)
    true
    (Bool.rec (motive := fun _ => Bool) false (Nat.ble (nat_lit 15410) (Nat.add fsqk vclExc)) vclOk)

/-- Evaluate the weighted row indicated by the coefficient and column masks. -/
noncomputable def evalKMaskRowFastS7A (effk fsqk_0 fsqk_1 : Nat) (c0Ok c1Ok : Bool)
    (t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 : Nat) : Nat :=
  let a0c := Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7FastK effk fsqk_0 t0 q0 r50 r60 h0 p0) c0Ok
  let a0o := Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool)
      (checkPruneKnownPfsqS7FastK effk fsqk_0 t0 q0 r50 r60 (Nat.add h0 (nat_lit 1)) p0)
      (Bool.rec (motive := fun _ => Bool)
        (checkPruneKnownPfsqS7FastK effk fsqk_0 t0 q0 r50 r60 (Nat.add h0 (nat_lit 1)) p0)
        true
        a0c)
      (Nat.ble (nat_lit 1) h0)) c0Ok
  Bool.rec (motive := fun _ => Nat)
    (let a1c := Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7FastK effk fsqk_1 t1 q1 r51 r61 h1 p1) c1Ok
     let a1o := Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool)
         (checkPruneKnownPfsqS7FastK effk fsqk_1 t1 q1 r51 r61 (Nat.add h1 (nat_lit 1)) p1)
         (Bool.rec (motive := fun _ => Bool)
           (checkPruneKnownPfsqS7FastK effk fsqk_1 t1 q1 r51 r61 (Nat.add h1 (nat_lit 1)) p1)
           true
           a1c)
         (Nat.ble (nat_lit 1) h1)) c1Ok
     Bool.rec (motive := fun _ => Nat)
       (Nat.lor (Nat.lor (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 3) a0c) (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 12) a0o))
                (Nat.lor (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 10) a1c) (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 5) a1o)))
       (nat_lit 15)
       (Bool.rec (motive := fun _ => Bool) false a1o a1c))
    (nat_lit 15)
    (Bool.rec (motive := fun _ => Bool) false a0o a0c)

/-- Replay the proposed split of an open face and update the certificate state. -/
noncomputable def runSplitS7AFast (maxFace : Nat) (P : PeelState) (nf fsqP vc adj fmask holeIdx rot vcl veff veff2 : Nat)
    (tailFrames : List DagFrameS7A) : Option (List DagFrameS7A) :=
  Option.rec (motive := fun _ => Option (List DagFrameS7A)) none (fun ex =>
    let h0 := ex.1; let holesRest := ex.2.1; let hRestGmp := ex.2.2
    let C := Bool.rec (motive := fun _ => List Nat) (rotateFastS7AK h0 rot) h0 (Nat.beq rot (nat_lit 0))
    Option.rec (motive := fun _ => Option (List DagFrameS7A))
      (Option.rec (motive := fun _ => Option (List DagFrameS7A)) none
        (fun newFs => some (appendS7AK (mapTodoSlowS7A newFs) tailFrames))
        (runSplitS7AK maxFace P holeIdx rot vcl veff veff2 []))
      (fun pm =>
        let cBits := pm.1
        let cMask := pm.2.1
        let m := pm.2.2
        let c0 := Nat.land cBits (nat_lit 15)
        let c1 := Nat.land (Nat.shiftRight cBits (nat_lit 4)) (nat_lit 15)
        let effMaxF := effSplitMaxFaceS7K maxFace fsqP
        let vclOk :=
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (Nat.beq (permBitsGetS7AK hRestGmp vcl) (nat_lit 0)) false (bitMemS7A cMask vcl))
            false (Nat.ble P.nv vcl)
        let vclExc :=
          Bool.rec (motive := fun _ => Nat) (nat_lit 0)
            (let xv := Nat.land (Nat.shiftRight vc (Nat.shiftLeft vcl (nat_lit 4))) (nat_lit 65535)
             let tv := Nat.land xv (nat_lit 15)
             let qv := Nat.land (Nat.shiftRight xv (nat_lit 4)) (nat_lit 15)
             let r5v := Nat.land (Nat.shiftRight xv (nat_lit 8)) (nat_lit 15)
             let r6v := Nat.shiftRight xv (nat_lit 12)
             let plv := Nat.add (Nat.add (Nat.mul (nat_lit 2058) qv) (Nat.mul (nat_lit 4819) r5v)) (Nat.mul (nat_lit 7120) r6v)
             Nat.sub (squanderVertexS7ExactFastK tv qv r5v r6v) plv)
            vclOk
        let veffOk :=
          Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (bitMemS7A cMask veff)) false (Nat.ble P.nv veff)
        let veffEx :=
          Bool.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0)
            (let xe := Nat.land (Nat.shiftRight vc (Nat.shiftLeft veff (nat_lit 4))) (nat_lit 65535)
             let te := Nat.land xe (nat_lit 15)
             let qe := Nat.land (Nat.shiftRight xe (nat_lit 4)) (nat_lit 15)
             let r5e := Nat.land (Nat.shiftRight xe (nat_lit 8)) (nat_lit 15)
             let r6e := Nat.shiftRight xe (nat_lit 12)
             let he := permBitsGetS7AK hRestGmp veff
             let ple := Nat.add (Nat.add (Nat.mul (nat_lit 2058) qe) (Nat.mul (nat_lit 4819) r5e)) (Nat.mul (nat_lit 7120) r6e)
             (te, qe, r5e, r6e, he, ple))
            veffOk
        let u2 := Nat.sub veff2 (nat_lit 1)
        let pairOk :=
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool)
                  (Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool) false (noListContainsBothK veff u2 holesRest) (fmaskDisjointS7A fmask veff u2))
                    false (bitMemS7A cMask u2))
                  false (Nat.beq veff u2))
                false (Nat.ble P.nv u2))
              veffOk)
            false (Nat.beq veff2 (nat_lit 0))
        let pairEx :=
          Bool.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0)
            (let x2 := Nat.land (Nat.shiftRight vc (Nat.shiftLeft u2 (nat_lit 4))) (nat_lit 65535)
             let t2 := Nat.land x2 (nat_lit 15)
             let q2 := Nat.land (Nat.shiftRight x2 (nat_lit 4)) (nat_lit 15)
             let r52 := Nat.land (Nat.shiftRight x2 (nat_lit 8)) (nat_lit 15)
             let r62 := Nat.shiftRight x2 (nat_lit 12)
             let h2 := permBitsGetS7AK hRestGmp u2
             let pl2 := Nat.add (Nat.add (Nat.mul (nat_lit 2058) q2) (Nat.mul (nat_lit 4819) r52)) (Nat.mul (nat_lit 7120) r62)
             (t2, q2, r52, r62, h2, pl2))
            pairOk
        let c0Ok := Nat.ble (Nat.add c0 (nat_lit 1)) P.nv
        let c1Ok := Nat.ble (Nat.add c1 (nat_lit 1)) P.nv
        let x0 := Nat.land (Nat.shiftRight vc (Nat.shiftLeft c0 (nat_lit 4))) (nat_lit 65535)
        let t0 := Nat.land x0 (nat_lit 15); let q0 := Nat.land (Nat.shiftRight x0 (nat_lit 4)) (nat_lit 15)
        let r50 := Nat.land (Nat.shiftRight x0 (nat_lit 8)) (nat_lit 15); let r60 := Nat.shiftRight x0 (nat_lit 12)
        let pfsq0 := Nat.add (Nat.add (Nat.mul (nat_lit 2058) q0) (Nat.mul (nat_lit 4819) r50)) (Nat.mul (nat_lit 7120) r60)
        let x1 := Nat.land (Nat.shiftRight vc (Nat.shiftLeft c1 (nat_lit 4))) (nat_lit 65535)
        let t1 := Nat.land x1 (nat_lit 15); let q1 := Nat.land (Nat.shiftRight x1 (nat_lit 4)) (nat_lit 15)
        let r51 := Nat.land (Nat.shiftRight x1 (nat_lit 8)) (nat_lit 15); let r61 := Nat.shiftRight x1 (nat_lit 12)
        let pfsq1 := Nat.add (Nat.add (Nat.mul (nat_lit 2058) q1) (Nat.mul (nat_lit 4819) r51)) (Nat.mul (nat_lit 7120) r61)
        let hRest0 := permBitsGetS7AK hRestGmp c0
        let hRest1 := permBitsGetS7AK hRestGmp c1
        let b0 := Bool.rec (motive := fun _ => Nat) (nat_lit 0) (Bool.rec (motive := fun _ => Nat) (nat_lit 0) vclExc (fmaskDisjointS7A fmask vcl c0)) vclOk
        let b1 := Bool.rec (motive := fun _ => Nat) (nat_lit 0) (Bool.rec (motive := fun _ => Nat) (nat_lit 0) vclExc (fmaskDisjointS7A fmask vcl c1)) vclOk
        let m3 := evalKMaskRowFastS7A effMaxF (Nat.add fsqP b0) (Nat.add fsqP b1) c0Ok c1Ok
          (Nat.add t0 (nat_lit 1)) q0 r50 r60 hRest0 pfsq0 (Nat.add t1 (nat_lit 1)) q1 r51 r61 hRest1 pfsq1
        let m4 := Bool.rec (motive := fun _ => Nat) (nat_lit 0)
          (let fsq4 := Nat.add fsqP (nat_lit 2058)
           Bool.rec (motive := fun _ => Nat)
             (evalKMaskRowFastS7A (effSplitMaxFaceS7K maxFace fsq4) (Nat.add fsq4 b0) (Nat.add fsq4 b1) c0Ok c1Ok
               t0 (Nat.add q0 (nat_lit 1)) r50 r60 hRest0 (Nat.add pfsq0 (nat_lit 2058))
               t1 (Nat.add q1 (nat_lit 1)) r51 r61 hRest1 (Nat.add pfsq1 (nat_lit 2058)))
             (nat_lit 15)
             (outKillHoistedS7A maxFace fsq4 vclOk vclExc veffOk veffEx.1 veffEx.2.1 veffEx.2.2.1 veffEx.2.2.2.1 veffEx.2.2.2.2.1 veffEx.2.2.2.2.2 pairOk pairEx.1 pairEx.2.1 pairEx.2.2.1 pairEx.2.2.2.1 pairEx.2.2.2.2.1 pairEx.2.2.2.2.2))
          (Nat.ble (nat_lit 4) effMaxF)
        let m5 := Bool.rec (motive := fun _ => Nat) (nat_lit 0)
          (let fsq5 := Nat.add fsqP (nat_lit 4819)
           Bool.rec (motive := fun _ => Nat)
             (evalKMaskRowFastS7A (effSplitMaxFaceS7K maxFace fsq5) (Nat.add fsq5 b0) (Nat.add fsq5 b1) c0Ok c1Ok
               t0 q0 (Nat.add r50 (nat_lit 1)) r60 hRest0 (Nat.add pfsq0 (nat_lit 4819))
               t1 q1 (Nat.add r51 (nat_lit 1)) r61 hRest1 (Nat.add pfsq1 (nat_lit 4819)))
             (nat_lit 15)
             (outKillHoistedS7A maxFace fsq5 vclOk vclExc veffOk veffEx.1 veffEx.2.1 veffEx.2.2.1 veffEx.2.2.2.1 veffEx.2.2.2.2.1 veffEx.2.2.2.2.2 pairOk pairEx.1 pairEx.2.1 pairEx.2.2.1 pairEx.2.2.2.1 pairEx.2.2.2.2.1 pairEx.2.2.2.2.2))
          (Nat.ble (nat_lit 5) effMaxF)
        let m6 := Bool.rec (motive := fun _ => Nat) (nat_lit 0)
          (let fsq6 := Nat.add fsqP (nat_lit 7120)
           Bool.rec (motive := fun _ => Nat)
             (evalKMaskRowFastS7A (effSplitMaxFaceS7K maxFace fsq6) (Nat.add fsq6 b0) (Nat.add fsq6 b1) c0Ok c1Ok
               t0 q0 r50 (Nat.add r60 (nat_lit 1)) hRest0 (Nat.add pfsq0 (nat_lit 7120))
               t1 q1 r51 (Nat.add r61 (nat_lit 1)) hRest1 (Nat.add pfsq1 (nat_lit 7120)))
             (nat_lit 15)
             (outKillHoistedS7A maxFace fsq6 vclOk vclExc veffOk veffEx.1 veffEx.2.1 veffEx.2.2.1 veffEx.2.2.2.1 veffEx.2.2.2.2.1 veffEx.2.2.2.2.2 pairOk pairEx.1 pairEx.2.1 pairEx.2.2.1 pairEx.2.2.2.1 pairEx.2.2.2.2.1 pairEx.2.2.2.2.2))
          (Nat.ble (nat_lit 6) effMaxF)
        let eff1 := Bool.rec (motive := fun _ => Nat) effMaxF (Bool.rec (motive := fun _ => Nat) (nat_lit 6) (nat_lit 5) (Nat.beq m6 (nat_lit 15))) (Nat.beq effMaxF (nat_lit 6))
        let eff2 := Bool.rec (motive := fun _ => Nat) eff1 (Bool.rec (motive := fun _ => Nat) (nat_lit 5) (nat_lit 4) (Nat.beq m5 (nat_lit 15))) (Nat.beq eff1 (nat_lit 5))
        let eff3 := Bool.rec (motive := fun _ => Nat) eff2 (Bool.rec (motive := fun _ => Nat) (nat_lit 4) (nat_lit 3) (Nat.beq m4 (nat_lit 15))) (Nat.beq eff2 (nat_lit 4))
        Bool.rec (motive := fun _ => Option (List DagFrameS7A))
          (let kMask := Nat.add m3 (Nat.add (Nat.shiftLeft m4 (nat_lit 4)) (Nat.add (Nat.shiftLeft m5 (nat_lit 8)) (Nat.shiftLeft m6 (nat_lit 12))))
           let Cext := appendS7AK C [c0]
           let ctx : SplitCtxS7A := ⟨maxFace, P, nf, fsqP, vc, adj, fmask, Cext, cBits, m, holesRest, c0, c1, hRestGmp, vclExc, vcl, vclOk, kMask⟩
           some (validSpecsS7A eff3 ctx eff3 (nat_lit 1) (nat_lit 2) (nat_lit 0) [] true true tailFrames))
          (some tailFrames)
          (Bool.rec (motive := fun _ => Bool) false (Nat.beq m3 (nat_lit 15)) (Nat.beq eff3 (nat_lit 3))))
      (packC4MaskLenS7A C (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))
    (extractHoleScanS7A P.holes holeIdx)

/-- Check the exact dual contradiction for the linear constraints. -/
noncomputable def farkasPassS7A (effMaxF : Nat) (P : PeelState) (vc : Nat) (ds : List (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat × Nat))
    (fun rhs0 y3 y4 yA y0 y0Sum => some (rhs0, y3, y4, yA, y0, y0Sum))
    (fun d _ ih rhs0 y3 y4 yA y0 y0Sum =>
      let kind := d.1
      let v := d.2.1
      let y := d.2.2
      Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat × Nat))
        (let x := Nat.land (Nat.shiftRight vc (Nat.shiftLeft v (nat_lit 4))) (nat_lit 65535)
         let t := Nat.land x (nat_lit 15)
         let q := Nat.land (Nat.shiftRight x (nat_lit 4)) (nat_lit 15)
         let r5 := Nat.land (Nat.shiftRight x (nat_lit 8)) (nat_lit 15)
         let r6 := Nat.shiftRight x (nat_lit 12)
         let h := vCountHolesAuxK v P.holes (nat_lit 0)
         let dy := Nat.shiftLeft y (Nat.shiftLeft v (nat_lit 4))
         Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat × Nat))
           (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat × Nat)) none
             (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat × Nat))
               (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat × Nat)) none
                 (ih (Nat.add rhs0 (Nat.mul y (tqExcessS7K t q r5 r6))) (Nat.add y3 dy) (Nat.add y4 dy) yA y0 y0Sum)
                 (Nat.beq kind (nat_lit 2)))
               (ih (Nat.add rhs0 (Nat.mul y (triExcessS7K t q r5 r6))) (Nat.add y3 dy) y4 yA y0 y0Sum)
               (Nat.beq kind (nat_lit 1)))
             (Nat.beq h (nat_lit 0)))
           (ih (Nat.add rhs0 (Nat.mul y (minVertexWeightS7FastK effMaxF t q r5 r6 h)))
             (Nat.add y3 dy) (Nat.add y4 dy) (Nat.add yA dy) (Nat.add y0 dy) (Nat.add y0Sum y))
           (Nat.beq kind (nat_lit 0)))
        none
        (Nat.ble P.nv v)) ds

/-- Sum the packed dual weights of vertices on one open face. -/
noncomputable def holeSumY0S7A (y0 : Nat) (vs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun v _ ih acc => ih (Nat.add acc (getDual16K y0 v))) vs

/-- Verify dual certificates for bounds on the remaining unfilled faces. -/
noncomputable def checkHolesDualY0S7A (D y0 : Nat) (hs : List (List Nat)) : Bool :=
  List.rec (motive := fun _ => Bool)
    true
    (fun h _ ih =>
      let cs := List.rec (motive := fun _ => Nat) (holeSumY0S7A y0 h (nat_lit 0)) (fun a r1 _ =>
        List.rec (motive := fun _ => Nat) (holeSumY0S7A y0 h (nat_lit 0)) (fun b r2 _ =>
        List.rec (motive := fun _ => Nat) (holeSumY0S7A y0 h (nat_lit 0)) (fun c r3 _ =>
        List.rec (motive := fun _ => Nat)
          (Nat.add (Nat.add (getDual16K y0 a) (getDual16K y0 b)) (getDual16K y0 c))
          (fun d r4 _ =>
          List.rec (motive := fun _ => Nat)
            (Nat.add (Nat.add (getDual16K y0 a) (getDual16K y0 b)) (Nat.add (getDual16K y0 c) (getDual16K y0 d)))
            (fun e r5 _ =>
            List.rec (motive := fun _ => Nat)
              (Nat.add (Nat.add (Nat.add (getDual16K y0 a) (getDual16K y0 b)) (Nat.add (getDual16K y0 c) (getDual16K y0 d))) (getDual16K y0 e))
              (fun _ _ _ => holeSumY0S7A y0 h (nat_lit 0)) r5) r4) r3) r2) r1) h
      Bool.rec (motive := fun _ => Bool) false ih (Nat.ble cs D)) hs

/-- Encode the vertices of an open boundary as a membership mask. -/
noncomputable def holeMaskS7AK (vs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun v _ ih acc => ih (Nat.lor acc (Nat.shiftLeft (nat_lit 1) v))) vs

/-- Check the selected vertex mask against all open boundary masks. -/
noncomputable def checkHolesMaskS7AK (mask : Nat) (hs : List (List Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun h _ ih =>
      let hm :=
        List.rec (motive := fun _ => Nat) (holeMaskS7AK h (nat_lit 0)) (fun a r1 _ =>
        List.rec (motive := fun _ => Nat) (holeMaskS7AK h (nat_lit 0)) (fun b r2 _ =>
        List.rec (motive := fun _ => Nat) (holeMaskS7AK h (nat_lit 0)) (fun c r3 _ =>
        List.rec (motive := fun _ => Nat)
          (Nat.lor (Nat.shiftLeft (nat_lit 1) a) (Nat.lor (Nat.shiftLeft (nat_lit 1) b) (Nat.shiftLeft (nat_lit 1) c)))
        (fun d r4 _ =>
        List.rec (motive := fun _ => Nat)
          (Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) a) (Nat.shiftLeft (nat_lit 1) b))
                   (Nat.lor (Nat.shiftLeft (nat_lit 1) c) (Nat.shiftLeft (nat_lit 1) d)))
        (fun e r5 _ =>
        List.rec (motive := fun _ => Nat)
          (Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) a) (Nat.shiftLeft (nat_lit 1) b))
                   (Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) c) (Nat.shiftLeft (nat_lit 1) d)) (Nat.shiftLeft (nat_lit 1) e)))
        (fun _ _ _ => holeMaskS7AK h (nat_lit 0)) r5) r4) r3) r2) r1) h
      let bm := Nat.land hm mask
      Bool.rec (motive := fun _ => Bool) false ih (Nat.beq (Nat.land bm (Nat.sub bm (nat_lit 1))) (nat_lit 0))) hs

/-- Accumulate score bounds for selected vertices with disjoint face incidences. -/
noncomputable def maskLoopS7AK (effMaxF nv vc fmask hGmp : Nat) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ rhs pfsq => Nat.ble (Nat.add (nat_lit 15410) pfsq) rhs)
    (fun _ ih v mask usedF rhs pfsq =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (ih (Nat.add v (nat_lit 1)) (Nat.shiftRight mask (nat_lit 1)) usedF rhs pfsq)
          (Bool.rec (motive := fun _ => Bool) false
            (let fm := Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v (nat_lit 5))) (nat_lit 4294967295)
             Bool.rec (motive := fun _ => Bool) false
               (let x := Nat.land (Nat.shiftRight vc (Nat.shiftLeft v (nat_lit 4))) (nat_lit 65535)
                let t := Nat.land x (nat_lit 15)
                let q := Nat.land (Nat.shiftRight x (nat_lit 4)) (nat_lit 15)
                let r5 := Nat.land (Nat.shiftRight x (nat_lit 8)) (nat_lit 15)
                let r6 := Nat.shiftRight x (nat_lit 12)
                let h := Nat.land (Nat.shiftRight hGmp (Nat.shiftLeft v (nat_lit 2))) (nat_lit 15)
                let pl := Nat.add (Nat.add (Nat.mul (nat_lit 2058) q) (Nat.mul (nat_lit 4819) r5)) (Nat.mul (nat_lit 7120) r6)
                let w := minVertexWeightS7FastK effMaxF t q r5 r6 h
                ih (Nat.add v (nat_lit 1)) (Nat.shiftRight mask (nat_lit 1)) (Nat.lor usedF fm) (Nat.add rhs w) (Nat.add pfsq pl))
               (Nat.beq (Nat.land usedF fm) (nat_lit 0)))
            (Nat.ble (Nat.add v (nat_lit 1)) nv))
          (Nat.beq (Nat.land mask (nat_lit 1)) (nat_lit 1)))
        (Nat.ble (Nat.add (nat_lit 15410) pfsq) rhs)
        (Nat.beq mask (nat_lit 0))) fuel

/-- Prune a peeling state by the combined bounds from the selected vertices. -/
noncomputable def pruneMaskS7AK (maxFace : Nat) (P : PeelState) (fsq vc fmask mask : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (let effMaxF := effSplitMaxFaceS7K maxFace fsq
     let hGmp := scanHolesGmpS7AK P.holes (nat_lit 0)
     maskLoopS7AK effMaxF P.nv vc fmask hGmp (nat_lit 16) (nat_lit 0) mask (nat_lit 0) fsq (nat_lit 0))
    (checkHolesMaskS7AK mask P.holes)

/-- Check dual bounds associated with the closed faces. -/
noncomputable def checkFinalsDualGmpS7AK (D y3 y4 yA : Nat) (fs : List (List Nat)) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun f _ ih acc =>
      let fb := ih (Nat.add acc (Nat.mul D (squanderFaceFastS7AK (listLenS7AK f (nat_lit 0)))))
      List.rec (motive := fun _ => Option Nat) fb (fun a r1 _ =>
      List.rec (motive := fun _ => Option Nat) fb (fun b r2 _ =>
      List.rec (motive := fun _ => Option Nat) fb (fun c r3 _ =>
      List.rec (motive := fun _ => Option Nat)
        (let cs := Nat.add (Nat.add (Nat.land (Nat.shiftRight y3 (Nat.shiftLeft a (nat_lit 4))) (nat_lit 65535))
                                    (Nat.land (Nat.shiftRight y3 (Nat.shiftLeft b (nat_lit 4))) (nat_lit 65535)))
                           (Nat.land (Nat.shiftRight y3 (Nat.shiftLeft c (nat_lit 4))) (nat_lit 65535))
         Bool.rec (motive := fun _ => Option Nat) none (ih acc) (Nat.ble cs D))
      (fun d r4 _ =>
      List.rec (motive := fun _ => Option Nat)
        (let cs := Nat.add (Nat.add (Nat.land (Nat.shiftRight y4 (Nat.shiftLeft a (nat_lit 4))) (nat_lit 65535))
                                    (Nat.land (Nat.shiftRight y4 (Nat.shiftLeft b (nat_lit 4))) (nat_lit 65535)))
                           (Nat.add (Nat.land (Nat.shiftRight y4 (Nat.shiftLeft c (nat_lit 4))) (nat_lit 65535))
                                    (Nat.land (Nat.shiftRight y4 (Nat.shiftLeft d (nat_lit 4))) (nat_lit 65535)))
         Bool.rec (motive := fun _ => Option Nat) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) (nat_lit 2058)))) (Nat.ble cs D))
      (fun e r5 _ =>
      List.rec (motive := fun _ => Option Nat)
        (let cs := Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft a (nat_lit 4))) (nat_lit 65535))
                                             (Nat.land (Nat.shiftRight yA (Nat.shiftLeft b (nat_lit 4))) (nat_lit 65535)))
                                    (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft c (nat_lit 4))) (nat_lit 65535))
                                             (Nat.land (Nat.shiftRight yA (Nat.shiftLeft d (nat_lit 4))) (nat_lit 65535))))
                           (Nat.land (Nat.shiftRight yA (Nat.shiftLeft e (nat_lit 4))) (nat_lit 65535))
         Bool.rec (motive := fun _ => Option Nat) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) (nat_lit 4819)))) (Nat.ble cs D))
      (fun g r6 _ =>
      List.rec (motive := fun _ => Option Nat)
        (let cs := Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft a (nat_lit 4))) (nat_lit 65535))
                                             (Nat.land (Nat.shiftRight yA (Nat.shiftLeft b (nat_lit 4))) (nat_lit 65535)))
                                    (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft c (nat_lit 4))) (nat_lit 65535))
                                             (Nat.land (Nat.shiftRight yA (Nat.shiftLeft d (nat_lit 4))) (nat_lit 65535))))
                           (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft e (nat_lit 4))) (nat_lit 65535))
                                    (Nat.land (Nat.shiftRight yA (Nat.shiftLeft g (nat_lit 4))) (nat_lit 65535)))
         Bool.rec (motive := fun _ => Option Nat) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) (nat_lit 7120)))) (Nat.ble cs D))
      (fun _ _ _ => fb) r6) r5) r4) r3) r2) r1) f) fs

/-- Check the exact dual contradiction for the linear constraints. -/
noncomputable def farkasPassSmallS7AK (effMaxF nv vc hGmp : Nat) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat))
    (fun code rhs0 y3 y4 yA y0 =>
      Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat)) none (some (rhs0, y3, y4, yA, y0)) (Nat.beq code (nat_lit 0)))
    (fun _ ih code rhs0 y3 y4 yA y0 =>
      Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat))
        (let e := Nat.land code (nat_lit 16383)
         let vk := Nat.land e (nat_lit 63)
         let kind := Nat.shiftRight vk (nat_lit 4)
         let v := Nat.land vk (nat_lit 15)
         let y := Nat.shiftRight e (nat_lit 6)
         let code' := Nat.shiftRight code (nat_lit 14)
         Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat))
           (let x := Nat.land (Nat.shiftRight vc (Nat.shiftLeft v (nat_lit 4))) (nat_lit 65535)
            let t := Nat.land x (nat_lit 15)
            let q := Nat.land (Nat.shiftRight x (nat_lit 4)) (nat_lit 15)
            let r5 := Nat.land (Nat.shiftRight x (nat_lit 8)) (nat_lit 15)
            let r6 := Nat.shiftRight x (nat_lit 12)
            let h := Nat.land (Nat.shiftRight hGmp (Nat.shiftLeft v (nat_lit 2))) (nat_lit 15)
            let dy := Nat.shiftLeft y (Nat.shiftLeft v (nat_lit 4))
            Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat))
              (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat)) none
                (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat))
                  (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat)) none
                    (ih code' (Nat.add rhs0 (Nat.mul y (tqExcessS7K t q r5 r6))) (Nat.add y3 dy) (Nat.add y4 dy) yA y0)
                    (Nat.beq kind (nat_lit 2)))
                  (ih code' (Nat.add rhs0 (Nat.mul y (triExcessS7K t q r5 r6))) (Nat.add y3 dy) y4 yA y0)
                  (Nat.beq kind (nat_lit 1)))
                (Nat.beq h (nat_lit 0)))
              (ih code' (Nat.add rhs0 (Nat.mul y (minVertexWeightS7FastK effMaxF t q r5 r6 h)))
                (Nat.add y3 dy) (Nat.add y4 dy) (Nat.add yA dy) (Nat.add y0 dy))
              (Nat.beq kind (nat_lit 0)))
           none
           (Nat.ble nv v))
        (some (rhs0, y3, y4, yA, y0))
        (Nat.beq code (nat_lit 0))) fuel

-- Also D=1 fast path in checkFinalsDualGmpS7AK1 (skip Nat.mul D and Nat.mul (D-cs) when cs=1 vs 0!)
/-- Check dual bounds associated with the closed faces. -/
noncomputable def checkFinalsDualGmpD1S7AK (y3 y4 yA : Nat) (fs : List (List Nat)) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun f _ ih acc =>
      let fb := ih (Nat.add acc (squanderFaceFastS7AK (listLenS7AK f (nat_lit 0))))
      List.rec (motive := fun _ => Option Nat) fb (fun a r1 _ =>
      List.rec (motive := fun _ => Option Nat) fb (fun b r2 _ =>
      List.rec (motive := fun _ => Option Nat) fb (fun c r3 _ =>
      List.rec (motive := fun _ => Option Nat)
        (let cs := Nat.add (Nat.add (Nat.land (Nat.shiftRight y3 (Nat.shiftLeft a (nat_lit 4))) (nat_lit 65535))
                                    (Nat.land (Nat.shiftRight y3 (Nat.shiftLeft b (nat_lit 4))) (nat_lit 65535)))
                           (Nat.land (Nat.shiftRight y3 (Nat.shiftLeft c (nat_lit 4))) (nat_lit 65535))
         Bool.rec (motive := fun _ => Option Nat) none (ih acc) (Nat.ble cs (nat_lit 1)))
      (fun d r4 _ =>
      List.rec (motive := fun _ => Option Nat)
        (let cs := Nat.add (Nat.add (Nat.land (Nat.shiftRight y4 (Nat.shiftLeft a (nat_lit 4))) (nat_lit 65535))
                                    (Nat.land (Nat.shiftRight y4 (Nat.shiftLeft b (nat_lit 4))) (nat_lit 65535)))
                           (Nat.add (Nat.land (Nat.shiftRight y4 (Nat.shiftLeft c (nat_lit 4))) (nat_lit 65535))
                                    (Nat.land (Nat.shiftRight y4 (Nat.shiftLeft d (nat_lit 4))) (nat_lit 65535)))
         Bool.rec (motive := fun _ => Option Nat) none
           (Bool.rec (motive := fun _ => Option Nat) (ih acc) (ih (Nat.add acc (nat_lit 2058))) (Nat.beq cs (nat_lit 0)))
           (Nat.ble cs (nat_lit 1)))
      (fun e r5 _ =>
      List.rec (motive := fun _ => Option Nat)
        (let cs := Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft a (nat_lit 4))) (nat_lit 65535))
                                             (Nat.land (Nat.shiftRight yA (Nat.shiftLeft b (nat_lit 4))) (nat_lit 65535)))
                                    (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft c (nat_lit 4))) (nat_lit 65535))
                                             (Nat.land (Nat.shiftRight yA (Nat.shiftLeft d (nat_lit 4))) (nat_lit 65535))))
                           (Nat.land (Nat.shiftRight yA (Nat.shiftLeft e (nat_lit 4))) (nat_lit 65535))
         Bool.rec (motive := fun _ => Option Nat) none
           (Bool.rec (motive := fun _ => Option Nat) (ih acc) (ih (Nat.add acc (nat_lit 4819))) (Nat.beq cs (nat_lit 0)))
           (Nat.ble cs (nat_lit 1)))
      (fun g r6 _ =>
      List.rec (motive := fun _ => Option Nat)
        (let cs := Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft a (nat_lit 4))) (nat_lit 65535))
                                             (Nat.land (Nat.shiftRight yA (Nat.shiftLeft b (nat_lit 4))) (nat_lit 65535)))
                                    (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft c (nat_lit 4))) (nat_lit 65535))
                                             (Nat.land (Nat.shiftRight yA (Nat.shiftLeft d (nat_lit 4))) (nat_lit 65535))))
                           (Nat.add (Nat.land (Nat.shiftRight yA (Nat.shiftLeft e (nat_lit 4))) (nat_lit 65535))
                                    (Nat.land (Nat.shiftRight yA (Nat.shiftLeft g (nat_lit 4))) (nat_lit 65535)))
         Bool.rec (motive := fun _ => Option Nat) none
           (Bool.rec (motive := fun _ => Option Nat) (ih acc) (ih (Nat.add acc (nat_lit 7120))) (Nat.beq cs (nat_lit 0)))
           (Nat.ble cs (nat_lit 1)))
      (fun _ _ _ => fb) r6) r5) r4) r3) r2) r1) f) fs

/-- Use a verified dual contradiction to discard the current graph case. -/
noncomputable def pruneFarkasSmallS7AK (maxFace : Nat) (P : PeelState) (fsq vc D code : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (let effMaxF := effSplitMaxFaceS7K maxFace fsq
     let hGmp := scanHolesGmpS7AK P.holes (nat_lit 0)
     Option.rec (motive := fun _ => Bool) false (fun st5 =>
       let fopt := Bool.rec (motive := fun _ => Option Nat)
         (checkFinalsDualGmpS7AK D st5.2.1 st5.2.2.1 st5.2.2.2.1 P.finals st5.1)
         (checkFinalsDualGmpD1S7AK st5.2.1 st5.2.2.1 st5.2.2.2.1 P.finals st5.1)
         (Nat.beq D (nat_lit 1))
       Option.rec (motive := fun _ => Bool) false (fun rhs =>
         Bool.rec (motive := fun _ => Bool) false (Nat.ble (Nat.mul (nat_lit 15410) D) rhs)
           (checkHolesDualY0S7A D st5.2.2.2.2 P.holes))
         fopt)
       (farkasPassSmallS7AK effMaxF P.nv vc hGmp (nat_lit 32) code (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))
    false
    (Nat.beq D (nat_lit 0))

/-- Check the packed Farkas multipliers for a strict score obstruction. -/
noncomputable def pruneFarkasGmpS7AFast (maxFace : Nat) (P : PeelState) (fsq vc D : Nat)
    (duals : List (Nat × Nat × Nat)) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (let effMaxF := effSplitMaxFaceS7K maxFace fsq
     Option.rec (motive := fun _ => Bool) false (fun st6 =>
       Option.rec (motive := fun _ => Bool) false (fun rhs =>
         Bool.rec (motive := fun _ => Bool) false (Nat.ble (Nat.mul (nat_lit 15410) D) rhs)
           (Bool.rec (motive := fun _ => Bool)
             (checkHolesDualY0S7A D st6.2.2.2.2.1 P.holes)
             (checkHolesDualS7K D duals P.holes)
             (Nat.ble (nat_lit 65536) st6.2.2.2.2.2)))
         (checkFinalsDualGmpS7K D st6.2.1 st6.2.2.1 st6.2.2.2.1 P.finals st6.1))
       (farkasPassS7A effMaxF P vc duals (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))
    false
    (Nat.beq D (nat_lit 0))

/-- Check the two-vertex score obstruction with packed face incidences. -/
noncomputable def prunePairVS7AFast (maxFace : Nat) (P : PeelState) (fsq vc fmask u v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (Option.rec (motive := fun _ => Bool) false (fun pH =>
            let hu := pH.1; let hv := pH.2
            let effMaxF := effSplitMaxFaceS7K maxFace fsq
            let xu := Nat.land (Nat.shiftRight vc (Nat.shiftLeft u (nat_lit 4))) (nat_lit 65535)
            let tu := Nat.land xu (nat_lit 15); let qu := Nat.land (Nat.shiftRight xu (nat_lit 4)) (nat_lit 15)
            let r5u := Nat.land (Nat.shiftRight xu (nat_lit 8)) (nat_lit 15); let r6u := Nat.shiftRight xu (nat_lit 12)
            let xv := Nat.land (Nat.shiftRight vc (Nat.shiftLeft v (nat_lit 4))) (nat_lit 65535)
            let tv := Nat.land xv (nat_lit 15); let qv := Nat.land (Nat.shiftRight xv (nat_lit 4)) (nat_lit 15)
            let r5v := Nat.land (Nat.shiftRight xv (nat_lit 8)) (nat_lit 15); let r6v := Nat.shiftRight xv (nat_lit 12)
            let wu := minVertexWeightS7FastK effMaxF tu qu r5u r6u hu
            let wv := minVertexWeightS7FastK effMaxF tv qv r5v r6v hv
            let pu := Nat.add (Nat.add (Nat.mul (nat_lit 2058) qu) (Nat.mul (nat_lit 4819) r5u)) (Nat.mul (nat_lit 7120) r6u)
            let pv := Nat.add (Nat.add (Nat.mul (nat_lit 2058) qv) (Nat.mul (nat_lit 4819) r5v)) (Nat.mul (nat_lit 7120) r6v)
            Nat.ble (Nat.add (Nat.add (nat_lit 15410) pu) pv) (Nat.add (Nat.add fsq wu) wv))
            (pairVScanHolesK u v P.holes (nat_lit 0) (nat_lit 0)))
          (fmaskDisjointS7A fmask u v))
        false
        (Nat.beq u v))
      false
      (Nat.ble P.nv v))
    false
    (Nat.ble P.nv u)

/-- Check equality of face cycles up to cyclic rotation. -/
noncomputable def isRotEq3S7A (a b c x y z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (Nat.beq c y) (Nat.beq b x))
        (Nat.beq a z))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (Nat.beq c x) (Nat.beq b z))
        (Nat.beq a y)))
    true
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (Nat.beq c z) (Nat.beq b y))
      (Nat.beq a x))

/-- Check equality of face cycles up to cyclic rotation. -/
@[inline] noncomputable def isRotEq4S7A (a b c d x y z w : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq d z) (Nat.beq c y)) (Nat.beq b x)) (Nat.beq a w))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq d y) (Nat.beq c x)) (Nat.beq b w)) (Nat.beq a z)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq d x) (Nat.beq c w)) (Nat.beq b z)) (Nat.beq a y)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq d w) (Nat.beq c z)) (Nat.beq b y)) (Nat.beq a x))
/-- Check equality of face cycles up to cyclic rotation. -/
@[inline] noncomputable def isRotEq5S7A (a b c d e x y z w u : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq e w) (Nat.beq d z)) (Nat.beq c y)) (Nat.beq b x)) (Nat.beq a u))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq e z) (Nat.beq d y)) (Nat.beq c x)) (Nat.beq b u)) (Nat.beq a w)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq e y) (Nat.beq d x)) (Nat.beq c u)) (Nat.beq b w)) (Nat.beq a z)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq e x) (Nat.beq d u)) (Nat.beq c w)) (Nat.beq b z)) (Nat.beq a y)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq e u) (Nat.beq d w)) (Nat.beq c z)) (Nat.beq b y)) (Nat.beq a x))
/-- Check equality of face cycles up to cyclic rotation. -/
@[inline] noncomputable def isRotEq6S7A (a b c d e f x y z w u v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq f u) (Nat.beq e w)) (Nat.beq d z)) (Nat.beq c y)) (Nat.beq b x)) (Nat.beq a v))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq f w) (Nat.beq e z)) (Nat.beq d y)) (Nat.beq c x)) (Nat.beq b v)) (Nat.beq a u)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq f z) (Nat.beq e y)) (Nat.beq d x)) (Nat.beq c v)) (Nat.beq b u)) (Nat.beq a w)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq f y) (Nat.beq e x)) (Nat.beq d v)) (Nat.beq c u)) (Nat.beq b w)) (Nat.beq a z)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq f x) (Nat.beq e v)) (Nat.beq d u)) (Nat.beq c w)) (Nat.beq b z)) (Nat.beq a y)))
    true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq f v) (Nat.beq e u)) (Nat.beq d w)) (Nat.beq c z)) (Nat.beq b y)) (Nat.beq a x))
/-- Check that the vertex map sends the source face cycles to the target cycles. -/
noncomputable def checkFacesMapBitsS7A (permBits : Nat) (fs2 : List (List Nat)) (mir : Bool) (fs1 : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun idxs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) idxs)
    (fun f1 _ ih idxs => List.rec (motive := fun _ => Bool) false (fun idx restIdx _ =>
      Option.rec (motive := fun _ => Bool) false (fun f2 =>
        let ok := List.rec (motive := fun _ => Bool) false (fun a r1 _ => List.rec (motive := fun _ => Bool) false (fun b r2 _ => List.rec (motive := fun _ => Bool) false (fun c r3 _ =>
          List.rec (motive := fun _ => Bool)
            (List.rec (motive := fun _ => Bool) false (fun x s1 _ => List.rec (motive := fun _ => Bool) false (fun y s2 _ => List.rec (motive := fun _ => Bool) false (fun z s3 _ =>
              List.rec (motive := fun _ => Bool) (let pa := permBitsGetS7AK permBits a; let pb := permBitsGetS7AK permBits b; let pc := permBitsGetS7AK permBits c; Bool.rec (motive := fun _ => Bool) (isRotEq3S7A pa pb pc x y z) (isRotEq3S7A pa pb pc z y x) mir) (fun _ _ _ => false) s3) s2) s1) f2)
            (fun d r4 _ => List.rec (motive := fun _ => Bool)
              (List.rec (motive := fun _ => Bool) false (fun x s1 _ => List.rec (motive := fun _ => Bool) false (fun y s2 _ => List.rec (motive := fun _ => Bool) false (fun z s3 _ => List.rec (motive := fun _ => Bool) false (fun u s4 _ =>
                List.rec (motive := fun _ => Bool) (let pa := permBitsGetS7AK permBits a; let pb := permBitsGetS7AK permBits b; let pc := permBitsGetS7AK permBits c; let pd := permBitsGetS7AK permBits d; Bool.rec (motive := fun _ => Bool) (isRotEq4S7A pa pb pc pd x y z u) (isRotEq4S7A pa pb pc pd u z y x) mir) (fun _ _ _ => false) s4) s3) s2) s1) f2)
              (fun e r5 _ => List.rec (motive := fun _ => Bool)
                (List.rec (motive := fun _ => Bool) false (fun x s1 _ => List.rec (motive := fun _ => Bool) false (fun y s2 _ => List.rec (motive := fun _ => Bool) false (fun z s3 _ => List.rec (motive := fun _ => Bool) false (fun u s4 _ => List.rec (motive := fun _ => Bool) false (fun w s5 _ =>
                  List.rec (motive := fun _ => Bool) (let pa := permBitsGetS7AK permBits a; let pb := permBitsGetS7AK permBits b; let pc := permBitsGetS7AK permBits c; let pd := permBitsGetS7AK permBits d; let pe := permBitsGetS7AK permBits e; Bool.rec (motive := fun _ => Bool) (isRotEq5S7A pa pb pc pd pe x y z u w) (isRotEq5S7A pa pb pc pd pe w u z y x) mir) (fun _ _ _ => false) s5) s4) s3) s2) s1) f2)
                (fun g r6 _ => List.rec (motive := fun _ => Bool)
                  (List.rec (motive := fun _ => Bool) false (fun x s1 _ => List.rec (motive := fun _ => Bool) false (fun y s2 _ => List.rec (motive := fun _ => Bool) false (fun z s3 _ => List.rec (motive := fun _ => Bool) false (fun u s4 _ => List.rec (motive := fun _ => Bool) false (fun w s5 _ => List.rec (motive := fun _ => Bool) false (fun v s6 _ =>
                    List.rec (motive := fun _ => Bool) (let pa := permBitsGetS7AK permBits a; let pb := permBitsGetS7AK permBits b; let pc := permBitsGetS7AK permBits c; let pd := permBitsGetS7AK permBits d; let pe := permBitsGetS7AK permBits e; let pg := permBitsGetS7AK permBits g; Bool.rec (motive := fun _ => Bool) (isRotEq6S7A pa pb pc pd pe pg x y z u w v) (isRotEq6S7A pa pb pc pd pe pg v w u z y x) mir) (fun _ _ _ => false) s6) s5) s4) s3) s2) s1) f2)
                  (fun _ _ _ => isRotEqFastK (mapPermBitsK permBits f1) (Bool.rec (motive := fun _ => List Nat) f2 (revFastK f2) mir)) r6) r5) r4) r3) r2) r1) f1
        Bool.rec (motive := fun _ => Bool) false (ih restIdx) ok) (listGetOptS7AK fs2 idx)) idxs) fs1

/-- Use a seen mask to test distinctness of the packed four-bit labels. -/
noncomputable def isNodupNibbles4S7A (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ _ => true)
    (fun _ ih mask code =>
      let x := Nat.land code (nat_lit 15)
      let b := Nat.shiftLeft (nat_lit 1) x
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.add mask b) (Nat.shiftRight code (nat_lit 4)))
        (Nat.beq (Nat.land mask b) (nat_lit 0))) n

/-- Check that the terminal face list matches the indexed archive graph. -/
noncomputable def checkArchLeafS7AFast (arch : ArchTree) (archDepth : Nat) (P : PeelState)
    (archIdx permBits : Nat) (fmF : List Nat) (mir : Bool) : Bool :=
  List.rec (motive := fun _ => Bool)
    (Option.rec (motive := fun _ => Bool) false (fun a =>
      Bool.rec (motive := fun _ => Bool) false
        (let nf := listLenS7AK P.finals (nat_lit 0)
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (checkFacesMapBitsS7A permBits a mir P.finals fmF)
             (isPermOfRangeK fmF nf))
           (Nat.beq nf (listLenS7AK a (nat_lit 0))))
        (isNodupNibbles4S7A P.nv (nat_lit 0) permBits))
      (archGetAtK archDepth arch archIdx))
    (fun _ _ _ => false) P.holes

/-- Verify the recorded isomorphism from the current peeling state. -/
noncomputable def checkPeelIsoBitsS7AFast (P1 P2 : PeelState) (permBits : Nat) (fmF fmH : List Nat) (mir : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (let nf := listLenS7AK P1.finals (nat_lit 0)
       Bool.rec (motive := fun _ => Bool) false
         (Bool.rec (motive := fun _ => Bool) false
           (let nh := listLenS7AK P1.holes (nat_lit 0)
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (Bool.rec (motive := fun _ => Bool) false
                  (checkFacesMapBitsS7A permBits P2.holes mir P1.holes fmH)
                  (checkFacesMapBitsS7A permBits P2.finals mir P1.finals fmF))
                (isPermOfRangeK fmH nh))
              (Nat.beq nh (listLenS7AK P2.holes (nat_lit 0))))
           (isPermOfRangeK fmF nf))
         (Nat.beq nf (listLenS7AK P2.finals (nat_lit 0))))
      (isPermBitsK P1.nv P1.nv (nat_lit 0) permBits))
    (Nat.beq P1.nv P2.nv)

/-- Commit completed branches and resume the remaining pending branches. -/
noncomputable def drainCommitsS7A (frames : List DagFrameS7A) : TblS7A → List DagFrameS7A × TblS7A :=
  List.rec (motive := fun _ => TblS7A → List DagFrameS7A × TblS7A) (fun tbl => ([], tbl))
    (fun fr rest ih tbl => DagFrameS7A.rec (motive := fun _ => List DagFrameS7A × TblS7A)
      (fun _ _ _ _ _ _ => (fr :: rest, tbl)) (fun _ => (fr :: rest, tbl)) (fun slot P => ih (tblS7ASet tbl slot P)) fr) frames
/-- Check one packed peeling instruction and advance the current state. -/
noncomputable def checkPackedStaticStepS7AFast (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (w : Nat) (P : PeelState) (nf fsq vc adj fmask : Nat) (rest : List DagFrameS7A) (tbl : TblS7A) (cont : List DagFrameS7A → TblS7A → Bool) : Bool :=
  let tag := Nat.land w (nat_lit 7); let body := Nat.shiftRight w (nat_lit 3)
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (let mir := Nat.beq (Nat.land body (nat_lit 1)) (nat_lit 1); let archIdx := Nat.land (Nat.shiftRight body (nat_lit 1)) (nat_lit 16383)
           let r0 := Nat.shiftRight body (nat_lit 15); let n4 := Nat.shiftLeft P.nv (nat_lit 2)
           let permBits := Nat.land r0 (Nat.sub (Nat.shiftLeft (nat_lit 1) n4) (nat_lit 1))
           let fmF := unpackBits5K (listLenS7AK P.finals (nat_lit 0)) (Nat.shiftRight r0 n4)
           Bool.rec (motive := fun _ => Bool) false (cont rest tbl) (checkArchLeafS7AFast arch archDepth P archIdx permBits fmF mir))
          (let mir := Nat.beq (Nat.land body (nat_lit 1)) (nat_lit 1); let slot := Nat.land (Nat.shiftRight body (nat_lit 1)) (nat_lit 1048575)
           Option.rec (motive := fun _ => Bool) false (fun target =>
             let r0 := Nat.shiftRight body (nat_lit 21); let n4 := Nat.shiftLeft P.nv (nat_lit 2)
             let permBits := Nat.land r0 (Nat.sub (Nat.shiftLeft (nat_lit 1) n4) (nat_lit 1)); let r1 := Nat.shiftRight r0 n4
             let nh := listLenS7AK P.holes (nat_lit 0); let nh4 := Nat.shiftLeft nh (nat_lit 2)
             let fmH := unpackNibbles4K nh (Nat.land r1 (Nat.sub (Nat.shiftLeft (nat_lit 1) nh4) (nat_lit 1)))
             let fmF := unpackBits5K (listLenS7AK P.finals (nat_lit 0)) (Nat.shiftRight r1 nh4)
             Bool.rec (motive := fun _ => Bool) false (cont rest tbl) (checkPeelIsoBitsS7AFast P target permBits fmF fmH mir)) (tblS7AGet tbl slot))
          (Nat.beq tag (nat_lit 6)))
        (Bool.rec (motive := fun _ => Bool)
          (let dOut := Nat.land body (nat_lit 4294967295); let pay := Nat.shiftRight body (nat_lit 32)
           Bool.rec (motive := fun _ => Bool) false (cont rest tbl)
             (Bool.rec (motive := fun _ => Bool)
               (pruneFarkasS7 maxFace P dOut (unpackLargeDualsS7K (nat_lit 32) pay))
               (pruneAzimTauS7AFast maxFace P pay)
               (Nat.beq dOut (nat_lit 0))))
          (Bool.rec (motive := fun _ => Bool) false (cont rest tbl) (pruneFarkasSmallS7AK maxFace P fsq vc (Nat.land body (nat_lit 63)) (Nat.shiftRight body (nat_lit 6)))) (Nat.beq tag (nat_lit 4)))
        (Nat.ble tag (nat_lit 5)))
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (cont rest tbl) (pruneMaskS7AK maxFace P fsq vc fmask body))
        (let sub := Nat.land body (nat_lit 3); let r := Nat.shiftRight body (nat_lit 2)
         Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool) false (cont rest tbl) (pruneSingleVS7K maxFace P (Nat.land r (nat_lit 15))))
               (Bool.rec (motive := fun _ => Bool) false (cont rest tbl) (Nat.ble (nat_lit 15410) fsq)) (Nat.beq sub (nat_lit 0)))
             (List.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (cont rest tbl) (Nat.ble (nat_lit 16) P.nv)) (cont rest tbl) (Nat.ble P.nv (nat_lit 12))) (fun _ _ _ => false) P.holes)
             (Nat.beq sub (nat_lit 1)))
           (Bool.rec (motive := fun _ => Bool) false (cont rest tbl) (prunePairVS7AFast maxFace P fsq vc fmask (Nat.land r (nat_lit 15)) (Nat.land (Nat.shiftRight r (nat_lit 4)) (nat_lit 15))))
           (Nat.beq sub (nat_lit 3))) (Nat.beq tag (nat_lit 2))) (Nat.ble tag (nat_lit 3)))
    (let holeIdx := Nat.land body (nat_lit 15); let rot := Nat.land (Nat.shiftRight body (nat_lit 4)) (nat_lit 15)
     let vcl := Nat.land (Nat.shiftRight body (nat_lit 8)) (nat_lit 31); let veff := Nat.land (Nat.shiftRight body (nat_lit 13)) (nat_lit 31)
     Bool.rec (motive := fun _ => Bool)
       (Option.rec (motive := fun _ => Bool) false (fun st' => cont st' tbl) (runSplitS7AFast maxFace P nf fsq vc adj fmask holeIdx rot vcl veff (Nat.land (Nat.shiftRight body (nat_lit 18)) (nat_lit 31)) (.commit (Nat.shiftRight body (nat_lit 23)) P :: rest)))
       (Option.rec (motive := fun _ => Bool) false (fun st' => cont st' tbl) (runSplitS7AFast maxFace P nf fsq vc adj fmask holeIdx rot vcl veff (Nat.shiftRight body (nat_lit 18)) rest))
       (Nat.beq tag (nat_lit 0))) (Nat.ble tag (nat_lit 1))
/-- Replay a bounded sequence of packed peeling instructions. -/
noncomputable def checkPackedStaticLoopS7AK (maxFace : Nat) (arch : ArchTree) (archDepth : Nat) (ps : List Nat) : List DagFrameS7A → TblS7A → Bool :=
  List.rec (motive := fun _ => List DagFrameS7A → TblS7A → Bool)
    (fun frames tbl => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) (drainCommitsS7A frames tbl).1)
    (fun w _ ih frames tbl => List.rec (motive := fun _ => Bool) false (fun fr rest _ => DagFrameS7A.rec (motive := fun _ => Bool)
      (fun P nf fsq vc adj fmask => checkPackedStaticStepS7AFast maxFace arch archDepth w P nf fsq vc adj fmask rest tbl ih)
      (fun _ => false)
      (fun slot P => let dr := drainCommitsS7A rest (tblS7ASet tbl slot P)
        List.rec (motive := fun _ => Bool) false (fun fr' rest' _ => DagFrameS7A.rec (motive := fun _ => Bool)
          (fun Q nf fsq vc adj fmask => checkPackedStaticStepS7AFast maxFace arch archDepth w Q nf fsq vc adj fmask rest' dr.2 ih)
          (fun _ => false) (fun _ _ => false) fr') dr.1) fr) frames) ps
/-- Replay the packed peeling certificate from the supplied root state. -/
noncomputable def checkPackedStaticDagS7AK (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (seedEntries : List (Nat × PeelState)) (root : PeelState) (ps : List Nat) : Bool :=
  checkPackedStaticLoopS7AK maxFace arch archDepth ps [initRootFrameS7A root] (tblS7AOfList seedEntries)

end Kepler.Graphs.StaticCert
