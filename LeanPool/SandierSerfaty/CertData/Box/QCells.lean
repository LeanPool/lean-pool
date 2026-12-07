/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.QPage00
public import LeanPool.SandierSerfaty.CertData.Box.QPage01
public import LeanPool.SandierSerfaty.CertData.Box.QPage02
public import LeanPool.SandierSerfaty.CertData.Box.QPage03

/-!
# The query cells (dispatch, data)

The query table `qTbl` of the value queries and the global radii `qRf`, `qRe` (`Query.cellCheck`).
-/

@[expose] public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

/-- The query cells, by block. -/
def qBlk (b k : Nat) : QCell :=
  cond (Nat.blt b 30) (cond (Nat.blt b 15) (cond (Nat.blt b 7) (cond (Nat.blt b 3) (cond (Nat.blt b
    1) (
    qcB0 k) (cond (Nat.blt b 2) (
    qcB1 k) (
    qcB2 k))) (cond (Nat.blt b 5) (cond (Nat.blt b 4) (
    qcB3 k) (
    qcB4 k)) (cond (Nat.blt b 6) (
    qcB5 k) (
    qcB6 k)))) (cond (Nat.blt b 11) (cond (Nat.blt b 9) (cond (Nat.blt b 8) (
    qcB7 k) (
    qcB8 k)) (cond (Nat.blt b 10) (
    qcB9 k) (
    qcB10 k))) (cond (Nat.blt b 13) (cond (Nat.blt b 12) (
    qcB11 k) (
    qcB12 k)) (cond (Nat.blt b 14) (
    qcB13 k) (
    qcB14 k))))) (cond (Nat.blt b 22) (cond (Nat.blt b 18) (cond (Nat.blt b 16) (
    qcB15 k) (cond (Nat.blt b 17) (
    qcB16 k) (
    qcB17 k))) (cond (Nat.blt b 20) (cond (Nat.blt b 19) (
    qcB18 k) (
    qcB19 k)) (cond (Nat.blt b 21) (
    qcB20 k) (
    qcB21 k)))) (cond (Nat.blt b 26) (cond (Nat.blt b 24) (cond (Nat.blt b 23) (
    qcB22 k) (
    qcB23 k)) (cond (Nat.blt b 25) (
    qcB24 k) (
    qcB25 k))) (cond (Nat.blt b 28) (cond (Nat.blt b 27) (
    qcB26 k) (
    qcB27 k)) (cond (Nat.blt b 29) (
    qcB28 k) (
    qcB29 k)))))) (cond (Nat.blt b 45) (cond (Nat.blt b 37) (cond (Nat.blt b 33) (cond (Nat.blt b
      31) (
    qcB30 k) (cond (Nat.blt b 32) (
    qcB31 k) (
    qcB32 k))) (cond (Nat.blt b 35) (cond (Nat.blt b 34) (
    qcB33 k) (
    qcB34 k)) (cond (Nat.blt b 36) (
    qcB35 k) (
    qcB36 k)))) (cond (Nat.blt b 41) (cond (Nat.blt b 39) (cond (Nat.blt b 38) (
    qcB37 k) (
    qcB38 k)) (cond (Nat.blt b 40) (
    qcB39 k) (
    qcB40 k))) (cond (Nat.blt b 43) (cond (Nat.blt b 42) (
    qcB41 k) (
    qcB42 k)) (cond (Nat.blt b 44) (
    qcB43 k) (
    qcB44 k))))) (cond (Nat.blt b 53) (cond (Nat.blt b 49) (cond (Nat.blt b 47) (cond (Nat.blt b
      46) (
    qcB45 k) (
    qcB46 k)) (cond (Nat.blt b 48) (
    qcB47 k) (
    qcB48 k))) (cond (Nat.blt b 51) (cond (Nat.blt b 50) (
    qcB49 k) (
    qcB50 k)) (cond (Nat.blt b 52) (
    qcB51 k) (
    qcB52 k)))) (cond (Nat.blt b 57) (cond (Nat.blt b 55) (cond (Nat.blt b 54) (
    qcB53 k) (
    qcB54 k)) (cond (Nat.blt b 56) (
    qcB55 k) (
    qcB56 k))) (cond (Nat.blt b 59) (cond (Nat.blt b 58) (
    qcB57 k) (
    qcB58 k)) (cond (Nat.blt b 60) (
    qcB59 k) (
    qcB60 k))))))

/-- The query cell `i`. -/
def qCell (i : Nat) : QCell := qBlk (Nat.div i 64) (Nat.mod i 64)

/-- The query table (one cell per table cell). -/
def qTbl : QTable := ⟨3848, qCell⟩

/-- The radius `rf` of the cells (`f_tilde₀`). -/
def qRf : Nat := 44708151300033489486905157843813

/-- The radius `re` of the cells (`e_tilde`). -/
def qRe : Nat := 209615844054276131172016518662463

end SandierSerfaty.CertData.Box
