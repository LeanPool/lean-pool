/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib Specialized `StaticPeel` S7 Iso-DAG Checker Engine (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.CheckerS7Kernel`).

  Kernel-specialized twin of `Kepler.Graphs.StaticCert.CheckerS7Spec`:
  - Reuses all shared raw primitives from `CheckerKernel.lean`
  - Zero `if`/`ite`/`dite`, zero `&&`/`||`, zero `HAdd`/`HMul`/`Nat.decEq`, zero `.match_1`
  - Direct `Bool.casesOn`/`List.casesOn`/`Option.casesOn`/`Nat.rec`/`List.rec` and `Prod.1`/`Prod.2`

  Proved sound against `CheckerS7Spec.checkPackedStaticDagS7Spec` in `SoundS7Kernel.lean`.
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Spec
public import LeanPool.Kepler.Graphs.StaticCert.CheckerKernel

@[expose] public section

namespace Kepler.Graphs.StaticCert


/-! ## §1 Unboxed S7 Weight Tables & Pruners (Zero `Nat.decEq`, Zero `.match_1`) -/

/-- Largest permitted split face after excluding sizes whose minimum score already exhausts the
remaining budget. -/
noncomputable def effSplitMaxFaceS7K (maxFace fsq : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) maxFace
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) maxFace
        (Bool.rec (motive := fun _ => Nat)
          (Bool.rec (motive := fun _ => Nat) maxFace
            (Bool.rec (motive := fun _ => Nat) maxFace (nat_lit 5) (Nat.ble (nat_lit 15410) (Nat.add fsq (nat_lit 7120))))
            (Nat.ble (nat_lit 6) maxFace))
          (nat_lit 4)
          (Nat.ble (nat_lit 15410) (Nat.add fsq (nat_lit 4819))))
        (Nat.ble (nat_lit 5) maxFace))
      (nat_lit 3)
      (Nat.ble (nat_lit 15410) (Nat.add fsq (nat_lit 2058))))
    (Nat.ble (nat_lit 4) maxFace)

/-- Lower bound on the vertex score for given counts of incident triangles, quadrilaterals,
pentagons and hexagons. -/
noncomputable def squanderVertexS7ExactK (t q r5 r6 : Nat) : Nat :=
  Bool.casesOn (Bool.casesOn (Nat.beq r5 0) false (Nat.beq r6 0))
    (let r := Nat.add r5 r6
     let deg := Nat.add (Nat.add t q) r
     Bool.casesOn (Nat.ble 3 deg) 15410
       (Bool.casesOn (Nat.ble deg 6) 15410
         (Bool.casesOn (Nat.beq deg 6)
           (let dflt := Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)
            Bool.casesOn (Nat.beq r6 0)
              (Bool.casesOn (Nat.beq r6 1)
                (Bool.casesOn (Nat.beq r6 2) dflt
                  (Bool.casesOn (Nat.beq r5 0) dflt
                    (Bool.casesOn (Nat.beq q 1) dflt (Bool.casesOn (Nat.beq t 2) dflt 15410))))
                (Bool.casesOn (Nat.beq r5 0)
                  (Bool.casesOn (Nat.beq r5 1) dflt
                    (Bool.casesOn (Nat.beq q 0)
                      (Bool.casesOn (Nat.beq q 1) dflt (Bool.casesOn (Nat.beq t 2) dflt 15410))
                      (Bool.casesOn (Nat.beq t 3) dflt 12714)))
                  (Bool.casesOn (Nat.beq q 0)
                    (Bool.casesOn (Nat.beq q 1)
                      (Bool.casesOn (Nat.beq q 2)
                        (Bool.casesOn (Nat.beq q 3) dflt (Bool.casesOn (Nat.beq t 1) dflt 15410))
                        (Bool.casesOn (Nat.beq t 2) dflt 14787))
                      (Bool.casesOn (Nat.beq t 3) dflt 10284))
                    (Bool.casesOn (Nat.beq t 4) (Bool.casesOn (Nat.beq t 2) dflt 8854) 7655))))
              (Bool.casesOn (Nat.beq r5 1)
                (Bool.casesOn (Nat.beq r5 2)
                  (Bool.casesOn (Nat.beq r5 3) dflt
                    (Bool.casesOn (Nat.beq q 0) dflt (Bool.casesOn (Nat.beq t 2) dflt 15410)))
                  (Bool.casesOn (Nat.beq q 0)
                    (Bool.casesOn (Nat.beq q 1) dflt (Bool.casesOn (Nat.beq t 2) dflt 14392))
                    (Bool.casesOn (Nat.beq t 3) (Bool.casesOn (Nat.beq t 2) dflt 9916) 11819)))
                (Bool.casesOn (Nat.beq q 0)
                  (Bool.casesOn (Nat.beq q 1)
                    (Bool.casesOn (Nat.beq q 2)
                      (Bool.casesOn (Nat.beq q 3) dflt
                        (Bool.casesOn (Nat.beq t 1) (Bool.casesOn (Nat.beq t 0) dflt 11555) 15410))
                      (Bool.casesOn (Nat.beq t 2) dflt 13466))
                    (Bool.casesOn (Nat.beq t 3) dflt 8963))
                  (Bool.casesOn (Nat.beq t 4) (Bool.casesOn (Nat.beq t 2) dflt 6553) 5915))))
           (Bool.casesOn (Nat.beq t 5) 15410
             (Bool.casesOn (Nat.beq q 0) 15410
               (Bool.casesOn (Nat.beq r5 1)
                 (Bool.casesOn (Nat.beq r5 0) 15410 (Bool.casesOn (Nat.beq r6 1) 15410 13415))
                 (Bool.casesOn (Nat.beq r6 0) 15410 12160)))))))
    (squanderVertexFastK t q)

/-- Table lookup for the minimum vertex score over completions of the open incidences with the
specified minimum degree. -/
noncomputable def minVWeightS7OpenK (effMaxFace t q r5 r6 minDeg : Nat) : Nat :=
  Bool.casesOn (Nat.beq r6 0)
    (Bool.casesOn (Nat.beq r6 1)
      (Bool.casesOn (Nat.beq r6 2) 15410
        (Bool.casesOn (Nat.beq r5 0) 15410
          (Bool.casesOn (Nat.beq q 0) 15410 (Bool.casesOn (Nat.ble minDeg 5) 15410 14240))))
      (Bool.casesOn (Nat.beq r5 0)
        (Bool.casesOn (Nat.beq r5 1) 15410
          (Bool.casesOn (Nat.beq q 0)
            (Bool.casesOn (Nat.beq q 1) 15410 (Bool.casesOn (Nat.ble minDeg 4) 15410 13997))
            (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 12714) 11939)))
        (Bool.casesOn (Nat.beq q 0)
          (Bool.casesOn (Nat.beq q 1)
            (Bool.casesOn (Nat.beq q 2)
              (Bool.casesOn (Nat.beq q 3) 15410
                (Bool.casesOn (Nat.beq minDeg 5) 15410 (Bool.casesOn (Nat.ble 4 effMaxFace) 15410 15352)))
              (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 14787) 11236))
            (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 10284) 9178))
          (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 13415 7655) 7120))))
    (Bool.casesOn (Nat.beq r5 0)
      (Bool.casesOn (Nat.beq r5 1)
        (Bool.casesOn (Nat.beq r5 2)
          (Bool.casesOn (Nat.beq r5 3) 15410
            (Bool.casesOn (Nat.beq q 0) 15410 (Bool.casesOn (Nat.ble minDeg 4) 15410 14457)))
          (Bool.casesOn (Nat.beq q 0)
            (Bool.casesOn (Nat.beq q 1)
              (Bool.casesOn (Nat.beq q 2) 15410 (Bool.casesOn (Nat.beq minDeg 5) 15410 13754))
              (Bool.casesOn (Nat.ble minDeg 4)
                (Bool.casesOn (Nat.beq minDeg 5) 15410 (Bool.casesOn (Nat.ble 4 effMaxFace) 14392 13754))
                11696))
            (Bool.casesOn (Nat.ble minDeg 3)
              (Bool.casesOn (Nat.beq minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 11819) 9916)
              9638)))
        (Bool.casesOn (Nat.beq q 0)
          (Bool.casesOn (Nat.beq q 1)
            (Bool.casesOn (Nat.beq q 2)
              (Bool.casesOn (Nat.beq q 3) 15410
                (Bool.casesOn (Nat.beq minDeg 5) 15410 (Bool.casesOn (Nat.ble 4 effMaxFace) 15410 13051)))
              (Bool.casesOn (Nat.ble minDeg 4)
                (Bool.casesOn (Nat.beq minDeg 5) 15410
                  (Bool.casesOn (Nat.beq t 0) 13466 (Bool.casesOn (Nat.ble 4 effMaxFace) 13466 13051)))
                8935))
            (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 8963) 6877))
          (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 12160 5915) 4819)))
      (Bool.casesOn (Nat.beq q 4) (minVWeightTQFastK q minDeg)
        (Bool.casesOn (Nat.beq t 0) 15410
          (Bool.casesOn (Nat.beq minDeg 5) 15410 (Bool.casesOn (Nat.ble 5 effMaxFace) 15410 13051)))))

/-- Packed 14-bit vertex score entries indexed by the counts of incident triangles and
quadrilaterals. -/
noncomputable def tblLegVS7 : Nat := nat_lit 496918679411621891368464633190623961267632408703592869416878428318679857311145378984973760037167218437205863013078476612312080658789732708530514077805772740172194668483106864516894415223096523748787483752877563589079073988922241027668169395840475198560742583409067211826
/-- Packed score minima for completing triangle and quadrilateral incidences at an open vertex. -/
noncomputable def tblTqOpenS7 : Nat := nat_lit 3549823656625767700545831416286957432035021001221391679095587960493829055391609589153800521056725825687748728225239523177576664291451687559168001876593604503721295921547

/-- Read the vertex score bound for a triangle and quadrilateral profile from the packed table. -/
noncomputable def squanderVertexFastS7K (t q : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Nat.land (Nat.shiftRight tblLegVS7 (Nat.mul (nat_lit 14) (Nat.add (Nat.mul (nat_lit 8) t) q))) (nat_lit 16383))
    (nat_lit 15410)
    (Nat.ble (nat_lit 8) (Nat.add t q))

/-- Minimize the vertex score bound over the admissible number of triangular faces. -/
noncomputable def minVWeightTQFastS7K (q minDeg : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Nat.land (Nat.shiftRight tblTqOpenS7 (Nat.mul (nat_lit 14) (Nat.add (Nat.mul (nat_lit 8) q) minDeg))) (nat_lit 16383))
      (nat_lit 15410)
      (Nat.ble (nat_lit 8) minDeg))
    (nat_lit 15410)
    (Nat.ble (nat_lit 5) q)

/-- Lower bound on the weight forced by the vertex's present incidences. -/
noncomputable def minVertexWeightS7K (effMaxFace t q r5 r6 hOcc : Nat) : Nat :=
  let r := Nat.add r5 r6
  let minDeg := Nat.add (Nat.add (Nat.add t q) r) hOcc
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat)
          (minVWeightS7OpenK effMaxFace t q r5 r6 minDeg)
          (squanderVertexS7ExactK t q r5 r6)
          (Nat.beq hOcc (nat_lit 0)))
        (nat_lit 15410)
        (Nat.ble (nat_lit 7) minDeg))
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat)
          (minVWeightTQFastS7K q minDeg)
          (Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
            (Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
              (Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (nat_lit 13051) (Nat.ble (nat_lit 5) effMaxFace))
              (Nat.beq minDeg (nat_lit 5)))
            (Nat.beq t (nat_lit 0)))
          (Nat.beq q (nat_lit 4)))
        (squanderVertexFastS7K t q)
        (Nat.beq hOcc (nat_lit 0)))
      (Nat.beq r (nat_lit 0)))
    (nat_lit 15410)
    (Nat.ble (nat_lit 8) minDeg)

/-- Check the single-vertex contradiction with the score of its already placed faces supplied. -/
noncomputable def checkPruneKnownPfsqS7K (effMaxF fsq t q r5 r6 hOcc pfsq : Nat) : Bool :=
  Nat.ble (Nat.add (nat_lit 15410) pfsq) (Nat.add fsq (minVertexWeightS7K effMaxF t q r5 r6 hOcc))

/-- Check the single-vertex contradiction from a known incident face profile and open-incidence
count. -/
noncomputable def checkPruneKnownS7K (effMaxF fsq t q r5 r6 hOcc : Nat) : Bool :=
  let pfsq := Nat.add (Nat.add (Nat.mul (nat_lit 2058) q) (Nat.mul (nat_lit 4819) r5)) (Nat.mul (nat_lit 7120) r6)
  checkPruneKnownPfsqS7K effMaxF fsq t q r5 r6 hOcc pfsq

/-- Extra vertex score for triangle-heavy profiles with one pentagon or hexagon and no
quadrilaterals. -/
noncomputable def triExcessS7K (t q r5 r6 : Nat) : Nat :=
  Bool.casesOn (Nat.beq q 0) 0
    (Bool.casesOn (Nat.beq (Nat.add r5 r6) 1) 0
      (Bool.casesOn (Nat.beq t 5)
        (Bool.casesOn (Nat.beq t 2) (Bool.casesOn (Nat.beq t 4) 0 535) 1734)
        6295))

/-- Extra vertex score for the designated mixed triangle, quadrilateral and larger-face
profiles. -/
noncomputable def tqExcessS7K (t q r5 r6 : Nat) : Nat :=
  let r := Nat.add r5 r6
  Bool.casesOn (Nat.beq r 1)
    (Bool.casesOn (Nat.beq r 2) 0
      (Bool.casesOn (Nat.beq t 2) 0 (Bool.casesOn (Nat.beq q 1) 0 2664)))
    (Bool.casesOn (Nat.beq t 3)
      (Bool.casesOn (Nat.beq t 2) 0 (Bool.casesOn (Nat.beq q 2) 0 7667))
      (Bool.casesOn (Nat.beq q 1) 0 3164))

/-- Discard a state when the minimum additional score around one vertex reaches the global
cutoff. -/
noncomputable def pruneSingleVS7K (maxFace : Nat) (P : PeelState) (v : Nat) : Bool :=
  Bool.casesOn (Nat.ble P.nv v)
    (let r := singleVScanFinalsK v P.finals 0 0 0 0 0
     let fsq := r.1
     let t := r.2.1
     let q := r.2.2.1
     let r5 := r.2.2.2.1
     let r6 := r.2.2.2.2
     let effMaxF := effSplitMaxFaceS7K maxFace fsq
     let hOcc := vCountHolesAuxK v P.holes 0
     checkPruneKnownS7K effMaxF fsq t q r5 r6 hOcc)
    false

/-- Discard a state using the combined minimum additional scores of two vertices with disjoint
incident faces. -/
noncomputable def prunePairVS7K (maxFace : Nat) (P : PeelState) (u v : Nat) : Bool :=
  Bool.casesOn (Nat.ble P.nv u)
    (Bool.casesOn (Nat.ble P.nv v)
      (Bool.casesOn (Nat.beq u v)
        (Option.casesOn (pairVScanHolesK u v P.holes 0 0) false fun pH =>
          Option.casesOn (pairVScanFinalsK u v P.finals 0 0 0 0 0 0 0 0 0) false fun pF =>
            let hu := pH.1
            let hv := pH.2
            let fsq := pF.1
            let tu := pF.2.1
            let qu := pF.2.2.1
            let r5u := pF.2.2.2.1
            let r6u := pF.2.2.2.2.1
            let tv := pF.2.2.2.2.2.1
            let qv := pF.2.2.2.2.2.2.1
            let r5v := pF.2.2.2.2.2.2.2.1
            let r6v := pF.2.2.2.2.2.2.2.2
            let effMaxF := effSplitMaxFaceS7K maxFace fsq
            let wu := minVertexWeightS7K effMaxF tu qu r5u r6u hu
            let wv := minVertexWeightS7K effMaxF tv qv r5v r6v hv
            let pu := Nat.add (Nat.add (Nat.mul 2058 qu) (Nat.mul 4819 r5u)) (Nat.mul 7120 r6u)
            let pv := Nat.add (Nat.add (Nat.mul 2058 qv) (Nat.mul 4819 r5v)) (Nat.mul 7120 r6v)
            Nat.ble (Nat.add (Nat.add 15410 pu) pv) (Nat.add (Nat.add fsq wu) wv))
        false)
      false)
    false

/-! ## §2 Farkas GMP S7 Pruner -/

/-- Pack the per-vertex dual weights separately for triangles, quadrilaterals and larger faces. -/
noncomputable def buildDualGmpS7K (ds : List (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Nat × Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun y3 y4 yA => (y3, y4, yA))
    (fun d _ ih y3 y4 yA =>
      let kind := d.1
      let v := d.2.1
      let y := d.2.2
      let dy := Nat.shiftLeft y (Nat.mul 16 v)
      Bool.casesOn (Nat.beq kind 0)
        (Bool.casesOn (Nat.beq kind 1)
          (ih (Nat.add y3 dy) (Nat.add y4 dy) yA)
          (ih (Nat.add y3 dy) y4 yA))
        (ih (Nat.add y3 dy) (Nat.add y4 dy) (Nat.add yA dy))) ds

/-- Check dual bounds associated with the closed faces. -/
noncomputable def checkFinalsDualGmpS7K (D y3 y4 yA : Nat) (fs : List (List Nat)) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun f _ ih acc =>
      let fb := ih (Nat.add acc (Nat.mul D (squanderFaceFastK (listLenK f 0))))
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (let cs := Nat.add (Nat.add (getDual16K y3 a) (getDual16K y3 b)) (getDual16K y3 c)
         Bool.casesOn (Nat.ble cs D) none (ih acc))
      fun d r4 =>
      List.casesOn r4
        (let cs := Nat.add (Nat.add (getDual16K y4 a) (getDual16K y4 b)) (Nat.add (getDual16K y4 c) (getDual16K y4 d))
         Bool.casesOn (Nat.ble cs D) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) 2058))))
      fun e r5 =>
      List.casesOn r5
        (let cs := Nat.add (Nat.add (Nat.add (getDual16K yA a) (getDual16K yA b)) (Nat.add (getDual16K yA c) (getDual16K yA d))) (getDual16K yA e)
         Bool.casesOn (Nat.ble cs D) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) 4819))))
      fun g r6 =>
      List.casesOn r6
        (let cs := Nat.add (Nat.add (Nat.add (getDual16K yA a) (getDual16K yA b)) (Nat.add (getDual16K yA c) (getDual16K yA d)))
          (Nat.add (getDual16K yA e) (getDual16K yA g))
         Bool.casesOn (Nat.ble cs D) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) 7120))))
      fun _ _ => fb) fs

/-- Add the dual weights of the hole vertices coming from constraints active on every face size. -/
noncomputable def dualSumOnHoleS7K (h : List Nat) (ds : List (Nat × Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun d _ ih acc =>
      Bool.casesOn (Nat.beq d.1 0) (ih acc)
        (Bool.casesOn (natContainsK d.2.1 h) (ih acc) (ih (Nat.add acc d.2.2)))) ds

/-- Verify dual certificates for bounds on the remaining unfilled faces. -/
noncomputable def checkHolesDualS7K (D : Nat) (duals : List (Nat × Nat × Nat)) (hs : List (List Nat)) : Bool :=
  List.rec (motive := fun _ => Bool)
    true
    (fun h _ ih => Bool.casesOn (Nat.ble (dualSumOnHoleS7K h duals 0) D) false ih) hs

/-- Accumulate weighted vertex bounds from packed face counts and reject invalid dual rows. -/
noncomputable def sumDualRhsGmpS7K (effMaxF : Nat) (P : PeelState) (vc : Nat)
    (ds : List (Nat × Nat × Nat)) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun d _ ih acc =>
      let kind := d.1
      let v := d.2.1
      let y := d.2.2
      Bool.casesOn (Nat.ble P.nv v)
        (let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
         let t := Nat.land x 15
         let q := Nat.land (Nat.shiftRight x 4) 15
         let r5 := Nat.land (Nat.shiftRight x 8) 15
         let r6 := Nat.shiftRight x 12
         let h := vCountHolesAuxK v P.holes 0
         Bool.casesOn (Nat.beq kind 0)
           (Bool.casesOn (Nat.beq h 0) none
             (Bool.casesOn (Nat.beq kind 1)
               (Bool.casesOn (Nat.beq kind 2) none (ih (Nat.add acc (Nat.mul y (tqExcessS7K t q r5 r6)))))
               (ih (Nat.add acc (Nat.mul y (triExcessS7K t q r5 r6))))))
           (ih (Nat.add acc (Nat.mul y (minVertexWeightS7K effMaxF t q r5 r6 h)))))
        none) ds

/-- Check a dual score contradiction using packed vertex counts and packed face coefficients. -/
noncomputable def pruneFarkasGmpS7K (maxFace : Nat) (P : PeelState) (D : Nat)
    (duals : List (Nat × Nat × Nat)) : Bool :=
  Bool.casesOn (Nat.beq D 0)
    (let sc := scanFinalsGmpK P.finals 0 0
     let fsq := sc.1
     let vc := sc.2
     let effMaxF := effSplitMaxFaceS7K maxFace fsq
     Option.casesOn (sumDualRhsGmpS7K effMaxF P vc duals 0) false fun rhs0 =>
       let ys := buildDualGmpS7K duals 0 0 0
       Option.casesOn (checkFinalsDualGmpS7K D ys.1 ys.2.1 ys.2.2 P.finals rhs0) false fun rhs =>
         Bool.casesOn (checkHolesDualS7K D duals P.holes) false (Nat.ble (Nat.mul 15410 D) rhs))
    false

/-! ## §3 S7 Unpackers, Pre-Pruning, & Main Loop -/

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
noncomputable def unpackMaskDualsS7K (fuel : Nat) : Nat → Nat → List (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → List (Nat × Nat × Nat))
    (fun _ _ => [])
    (fun _ ih v mask =>
      Bool.casesOn (Nat.beq mask 0)
        (Bool.casesOn (Nat.beq (Nat.land mask 1) 1)
          (ih (Nat.add v 1) (Nat.shiftRight mask 1))
          ((0, v, 1) :: ih (Nat.add v 1) (Nat.shiftRight mask 1)))
        []) fuel

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
noncomputable def unpackSmallDualsS7K (fuel : Nat) : Nat → List (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat × Nat))
    (fun _ => [])
    (fun _ ih code =>
      Bool.casesOn (Nat.beq code 0)
        (let e := Nat.land code 16383
         let vk := Nat.land e 63
         let y := Nat.shiftRight e 6
         (Nat.shiftRight vk 4, Nat.land vk 15, y) :: ih (Nat.shiftRight code 14))
        []) fuel

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
noncomputable def unpackLargeDualsS7K (fuel : Nat) : Nat → List (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat × Nat))
    (fun _ => [])
    (fun _ ih code =>
      Bool.casesOn (Nat.beq code 0)
        (let e := Nat.land code 274877906943
         let vk := Nat.land e 63
         let y := Nat.shiftRight e 6
         (Nat.shiftRight vk 4, Nat.land vk 15, y) :: ih (Nat.shiftRight code 38))
        []) fuel

end Kepler.Graphs.StaticCert
