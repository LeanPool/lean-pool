/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Table.Page00
public import LeanPool.SandierSerfaty.CertData.Table.Page01
public import LeanPool.SandierSerfaty.CertData.Table.Page02
public import LeanPool.SandierSerfaty.CertData.Table.Page03
public import LeanPool.SandierSerfaty.CertData.Table.Page04
public import LeanPool.SandierSerfaty.CertData.Table.Page05
public import LeanPool.SandierSerfaty.CertData.Table.Page06
public import LeanPool.SandierSerfaty.CertData.Table.Page07
public import LeanPool.SandierSerfaty.CertData.Table.Page08
public import LeanPool.SandierSerfaty.CertData.Table.Page09
public import LeanPool.SandierSerfaty.CertData.Table.Page10
public import LeanPool.SandierSerfaty.CertData.Table.Page11
public import LeanPool.SandierSerfaty.CertData.Table.Page12
public import LeanPool.SandierSerfaty.CertData.Table.Page13
public import LeanPool.SandierSerfaty.CertData.Table.Page14
public import LeanPool.SandierSerfaty.CertData.Table.Page15
public import LeanPool.SandierSerfaty.CertData.Table.Page16
public import LeanPool.SandierSerfaty.CertData.Table.Page17
public import LeanPool.SandierSerfaty.CertData.Table.Page18
public import LeanPool.SandierSerfaty.CertData.Table.Page19
public import LeanPool.SandierSerfaty.CertData.Table.Page20
public import LeanPool.SandierSerfaty.CertData.Table.Page21
public import LeanPool.SandierSerfaty.CertData.Table.Page22
public import LeanPool.SandierSerfaty.CertData.Table.Page23
public import LeanPool.SandierSerfaty.CertData.Table.Page24
public import LeanPool.SandierSerfaty.CertData.Table.Page25
public import LeanPool.SandierSerfaty.CertData.Table.Page26
public import LeanPool.SandierSerfaty.CertData.Table.Page27
public import LeanPool.SandierSerfaty.CertData.Table.Page28
public import LeanPool.SandierSerfaty.CertData.Table.Page29
public import LeanPool.SandierSerfaty.CertData.Table.Page30
public import LeanPool.SandierSerfaty.CertData.Basis
public import LeanPool.SandierSerfaty.Certificate.Assemble.Defs

/-!
# The radial table (dispatch)

The global accessors `nodeAt`, `ctAt`, `ntAt`, `ckAt` of the table (binary `cond` trees over the
blocks of the
pages), the number of cells `tblN`, the knot cells `knotCell j`.
-/

@[expose] public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

/-- The nodes, by block. -/
def nodeBlk (b k : Nat) : IV 128 :=
  cond (Nat.blt b 30) (cond (Nat.blt b 15) (cond (Nat.blt b 7) (cond (Nat.blt b 3) (cond (Nat.blt b
    1) (
    nodeB0 k) (cond (Nat.blt b 2) (
    nodeB1 k) (
    nodeB2 k))) (cond (Nat.blt b 5) (cond (Nat.blt b 4) (
    nodeB3 k) (
    nodeB4 k)) (cond (Nat.blt b 6) (
    nodeB5 k) (
    nodeB6 k)))) (cond (Nat.blt b 11) (cond (Nat.blt b 9) (cond (Nat.blt b 8) (
    nodeB7 k) (
    nodeB8 k)) (cond (Nat.blt b 10) (
    nodeB9 k) (
    nodeB10 k))) (cond (Nat.blt b 13) (cond (Nat.blt b 12) (
    nodeB11 k) (
    nodeB12 k)) (cond (Nat.blt b 14) (
    nodeB13 k) (
    nodeB14 k))))) (cond (Nat.blt b 22) (cond (Nat.blt b 18) (cond (Nat.blt b 16) (
    nodeB15 k) (cond (Nat.blt b 17) (
    nodeB16 k) (
    nodeB17 k))) (cond (Nat.blt b 20) (cond (Nat.blt b 19) (
    nodeB18 k) (
    nodeB19 k)) (cond (Nat.blt b 21) (
    nodeB20 k) (
    nodeB21 k)))) (cond (Nat.blt b 26) (cond (Nat.blt b 24) (cond (Nat.blt b 23) (
    nodeB22 k) (
    nodeB23 k)) (cond (Nat.blt b 25) (
    nodeB24 k) (
    nodeB25 k))) (cond (Nat.blt b 28) (cond (Nat.blt b 27) (
    nodeB26 k) (
    nodeB27 k)) (cond (Nat.blt b 29) (
    nodeB28 k) (
    nodeB29 k)))))) (cond (Nat.blt b 45) (cond (Nat.blt b 37) (cond (Nat.blt b 33) (cond (Nat.blt b
      31) (
    nodeB30 k) (cond (Nat.blt b 32) (
    nodeB31 k) (
    nodeB32 k))) (cond (Nat.blt b 35) (cond (Nat.blt b 34) (
    nodeB33 k) (
    nodeB34 k)) (cond (Nat.blt b 36) (
    nodeB35 k) (
    nodeB36 k)))) (cond (Nat.blt b 41) (cond (Nat.blt b 39) (cond (Nat.blt b 38) (
    nodeB37 k) (
    nodeB38 k)) (cond (Nat.blt b 40) (
    nodeB39 k) (
    nodeB40 k))) (cond (Nat.blt b 43) (cond (Nat.blt b 42) (
    nodeB41 k) (
    nodeB42 k)) (cond (Nat.blt b 44) (
    nodeB43 k) (
    nodeB44 k))))) (cond (Nat.blt b 53) (cond (Nat.blt b 49) (cond (Nat.blt b 47) (cond (Nat.blt b
      46) (
    nodeB45 k) (
    nodeB46 k)) (cond (Nat.blt b 48) (
    nodeB47 k) (
    nodeB48 k))) (cond (Nat.blt b 51) (cond (Nat.blt b 50) (
    nodeB49 k) (
    nodeB50 k)) (cond (Nat.blt b 52) (
    nodeB51 k) (
    nodeB52 k)))) (cond (Nat.blt b 57) (cond (Nat.blt b 55) (cond (Nat.blt b 54) (
    nodeB53 k) (
    nodeB54 k)) (cond (Nat.blt b 56) (
    nodeB55 k) (
    nodeB56 k))) (cond (Nat.blt b 59) (cond (Nat.blt b 58) (
    nodeB57 k) (
    nodeB58 k)) (cond (Nat.blt b 60) (
    nodeB59 k) (
    nodeB60 k))))))

/-- The node `i`. -/
def nodeAt (i : Nat) : IV 128 := nodeBlk (Nat.div i 64) (Nat.mod i 64)

/-- The cell tuples, by block. -/
def ctBlk (b k : Nat) : Tup :=
  cond (Nat.blt b 30) (cond (Nat.blt b 15) (cond (Nat.blt b 7) (cond (Nat.blt b 3) (cond (Nat.blt b
    1) (
    ctB0 k) (cond (Nat.blt b 2) (
    ctB1 k) (
    ctB2 k))) (cond (Nat.blt b 5) (cond (Nat.blt b 4) (
    ctB3 k) (
    ctB4 k)) (cond (Nat.blt b 6) (
    ctB5 k) (
    ctB6 k)))) (cond (Nat.blt b 11) (cond (Nat.blt b 9) (cond (Nat.blt b 8) (
    ctB7 k) (
    ctB8 k)) (cond (Nat.blt b 10) (
    ctB9 k) (
    ctB10 k))) (cond (Nat.blt b 13) (cond (Nat.blt b 12) (
    ctB11 k) (
    ctB12 k)) (cond (Nat.blt b 14) (
    ctB13 k) (
    ctB14 k))))) (cond (Nat.blt b 22) (cond (Nat.blt b 18) (cond (Nat.blt b 16) (
    ctB15 k) (cond (Nat.blt b 17) (
    ctB16 k) (
    ctB17 k))) (cond (Nat.blt b 20) (cond (Nat.blt b 19) (
    ctB18 k) (
    ctB19 k)) (cond (Nat.blt b 21) (
    ctB20 k) (
    ctB21 k)))) (cond (Nat.blt b 26) (cond (Nat.blt b 24) (cond (Nat.blt b 23) (
    ctB22 k) (
    ctB23 k)) (cond (Nat.blt b 25) (
    ctB24 k) (
    ctB25 k))) (cond (Nat.blt b 28) (cond (Nat.blt b 27) (
    ctB26 k) (
    ctB27 k)) (cond (Nat.blt b 29) (
    ctB28 k) (
    ctB29 k)))))) (cond (Nat.blt b 45) (cond (Nat.blt b 37) (cond (Nat.blt b 33) (cond (Nat.blt b
      31) (
    ctB30 k) (cond (Nat.blt b 32) (
    ctB31 k) (
    ctB32 k))) (cond (Nat.blt b 35) (cond (Nat.blt b 34) (
    ctB33 k) (
    ctB34 k)) (cond (Nat.blt b 36) (
    ctB35 k) (
    ctB36 k)))) (cond (Nat.blt b 41) (cond (Nat.blt b 39) (cond (Nat.blt b 38) (
    ctB37 k) (
    ctB38 k)) (cond (Nat.blt b 40) (
    ctB39 k) (
    ctB40 k))) (cond (Nat.blt b 43) (cond (Nat.blt b 42) (
    ctB41 k) (
    ctB42 k)) (cond (Nat.blt b 44) (
    ctB43 k) (
    ctB44 k))))) (cond (Nat.blt b 53) (cond (Nat.blt b 49) (cond (Nat.blt b 47) (cond (Nat.blt b
      46) (
    ctB45 k) (
    ctB46 k)) (cond (Nat.blt b 48) (
    ctB47 k) (
    ctB48 k))) (cond (Nat.blt b 51) (cond (Nat.blt b 50) (
    ctB49 k) (
    ctB50 k)) (cond (Nat.blt b 52) (
    ctB51 k) (
    ctB52 k)))) (cond (Nat.blt b 57) (cond (Nat.blt b 55) (cond (Nat.blt b 54) (
    ctB53 k) (
    ctB54 k)) (cond (Nat.blt b 56) (
    ctB55 k) (
    ctB56 k))) (cond (Nat.blt b 59) (cond (Nat.blt b 58) (
    ctB57 k) (
    ctB58 k)) (cond (Nat.blt b 60) (
    ctB59 k) (
    ctB60 k))))))

/-- The cell tuple `i`. -/
def ctAt (i : Nat) : Tup := ctBlk (Nat.div i 64) (Nat.mod i 64)

/-- The node tuples, by block. -/
def ntBlk (b k : Nat) : Tup :=
  cond (Nat.blt b 30) (cond (Nat.blt b 15) (cond (Nat.blt b 7) (cond (Nat.blt b 3) (cond (Nat.blt b
    1) (
    ntB0 k) (cond (Nat.blt b 2) (
    ntB1 k) (
    ntB2 k))) (cond (Nat.blt b 5) (cond (Nat.blt b 4) (
    ntB3 k) (
    ntB4 k)) (cond (Nat.blt b 6) (
    ntB5 k) (
    ntB6 k)))) (cond (Nat.blt b 11) (cond (Nat.blt b 9) (cond (Nat.blt b 8) (
    ntB7 k) (
    ntB8 k)) (cond (Nat.blt b 10) (
    ntB9 k) (
    ntB10 k))) (cond (Nat.blt b 13) (cond (Nat.blt b 12) (
    ntB11 k) (
    ntB12 k)) (cond (Nat.blt b 14) (
    ntB13 k) (
    ntB14 k))))) (cond (Nat.blt b 22) (cond (Nat.blt b 18) (cond (Nat.blt b 16) (
    ntB15 k) (cond (Nat.blt b 17) (
    ntB16 k) (
    ntB17 k))) (cond (Nat.blt b 20) (cond (Nat.blt b 19) (
    ntB18 k) (
    ntB19 k)) (cond (Nat.blt b 21) (
    ntB20 k) (
    ntB21 k)))) (cond (Nat.blt b 26) (cond (Nat.blt b 24) (cond (Nat.blt b 23) (
    ntB22 k) (
    ntB23 k)) (cond (Nat.blt b 25) (
    ntB24 k) (
    ntB25 k))) (cond (Nat.blt b 28) (cond (Nat.blt b 27) (
    ntB26 k) (
    ntB27 k)) (cond (Nat.blt b 29) (
    ntB28 k) (
    ntB29 k)))))) (cond (Nat.blt b 45) (cond (Nat.blt b 37) (cond (Nat.blt b 33) (cond (Nat.blt b
      31) (
    ntB30 k) (cond (Nat.blt b 32) (
    ntB31 k) (
    ntB32 k))) (cond (Nat.blt b 35) (cond (Nat.blt b 34) (
    ntB33 k) (
    ntB34 k)) (cond (Nat.blt b 36) (
    ntB35 k) (
    ntB36 k)))) (cond (Nat.blt b 41) (cond (Nat.blt b 39) (cond (Nat.blt b 38) (
    ntB37 k) (
    ntB38 k)) (cond (Nat.blt b 40) (
    ntB39 k) (
    ntB40 k))) (cond (Nat.blt b 43) (cond (Nat.blt b 42) (
    ntB41 k) (
    ntB42 k)) (cond (Nat.blt b 44) (
    ntB43 k) (
    ntB44 k))))) (cond (Nat.blt b 53) (cond (Nat.blt b 49) (cond (Nat.blt b 47) (cond (Nat.blt b
      46) (
    ntB45 k) (
    ntB46 k)) (cond (Nat.blt b 48) (
    ntB47 k) (
    ntB48 k))) (cond (Nat.blt b 51) (cond (Nat.blt b 50) (
    ntB49 k) (
    ntB50 k)) (cond (Nat.blt b 52) (
    ntB51 k) (
    ntB52 k)))) (cond (Nat.blt b 57) (cond (Nat.blt b 55) (cond (Nat.blt b 54) (
    ntB53 k) (
    ntB54 k)) (cond (Nat.blt b 56) (
    ntB55 k) (
    ntB56 k))) (cond (Nat.blt b 59) (cond (Nat.blt b 58) (
    ntB57 k) (
    ntB58 k)) (cond (Nat.blt b 60) (
    ntB59 k) (
    ntB60 k))))))

/-- The node tuple `i` (at the node `i + 1`). -/
def ntAt (i : Nat) : Tup := ntBlk (Nat.div i 64) (Nat.mod i 64)

/-- The checkpoints, by block. -/
def ckBlk (b k : Nat) : SState :=
  cond (Nat.blt b 30) (cond (Nat.blt b 15) (cond (Nat.blt b 7) (cond (Nat.blt b 3) (cond (Nat.blt b
    1) (
    ckB0 k) (cond (Nat.blt b 2) (
    ckB1 k) (
    ckB2 k))) (cond (Nat.blt b 5) (cond (Nat.blt b 4) (
    ckB3 k) (
    ckB4 k)) (cond (Nat.blt b 6) (
    ckB5 k) (
    ckB6 k)))) (cond (Nat.blt b 11) (cond (Nat.blt b 9) (cond (Nat.blt b 8) (
    ckB7 k) (
    ckB8 k)) (cond (Nat.blt b 10) (
    ckB9 k) (
    ckB10 k))) (cond (Nat.blt b 13) (cond (Nat.blt b 12) (
    ckB11 k) (
    ckB12 k)) (cond (Nat.blt b 14) (
    ckB13 k) (
    ckB14 k))))) (cond (Nat.blt b 22) (cond (Nat.blt b 18) (cond (Nat.blt b 16) (
    ckB15 k) (cond (Nat.blt b 17) (
    ckB16 k) (
    ckB17 k))) (cond (Nat.blt b 20) (cond (Nat.blt b 19) (
    ckB18 k) (
    ckB19 k)) (cond (Nat.blt b 21) (
    ckB20 k) (
    ckB21 k)))) (cond (Nat.blt b 26) (cond (Nat.blt b 24) (cond (Nat.blt b 23) (
    ckB22 k) (
    ckB23 k)) (cond (Nat.blt b 25) (
    ckB24 k) (
    ckB25 k))) (cond (Nat.blt b 28) (cond (Nat.blt b 27) (
    ckB26 k) (
    ckB27 k)) (cond (Nat.blt b 29) (
    ckB28 k) (
    ckB29 k)))))) (cond (Nat.blt b 45) (cond (Nat.blt b 37) (cond (Nat.blt b 33) (cond (Nat.blt b
      31) (
    ckB30 k) (cond (Nat.blt b 32) (
    ckB31 k) (
    ckB32 k))) (cond (Nat.blt b 35) (cond (Nat.blt b 34) (
    ckB33 k) (
    ckB34 k)) (cond (Nat.blt b 36) (
    ckB35 k) (
    ckB36 k)))) (cond (Nat.blt b 41) (cond (Nat.blt b 39) (cond (Nat.blt b 38) (
    ckB37 k) (
    ckB38 k)) (cond (Nat.blt b 40) (
    ckB39 k) (
    ckB40 k))) (cond (Nat.blt b 43) (cond (Nat.blt b 42) (
    ckB41 k) (
    ckB42 k)) (cond (Nat.blt b 44) (
    ckB43 k) (
    ckB44 k))))) (cond (Nat.blt b 53) (cond (Nat.blt b 49) (cond (Nat.blt b 47) (cond (Nat.blt b
      46) (
    ckB45 k) (
    ckB46 k)) (cond (Nat.blt b 48) (
    ckB47 k) (
    ckB48 k))) (cond (Nat.blt b 51) (cond (Nat.blt b 50) (
    ckB49 k) (
    ckB50 k)) (cond (Nat.blt b 52) (
    ckB51 k) (
    ckB52 k)))) (cond (Nat.blt b 57) (cond (Nat.blt b 55) (cond (Nat.blt b 54) (
    ckB53 k) (
    ckB54 k)) (cond (Nat.blt b 56) (
    ckB55 k) (
    ckB56 k))) (cond (Nat.blt b 59) (cond (Nat.blt b 58) (
    ckB57 k) (
    ckB58 k)) (cond (Nat.blt b 60) (
    ckB59 k) (
    ckB60 k))))))

/-- The checkpoint at the node `i`. -/
def ckAt (i : Nat) : SState := ckBlk (Nat.div i 64) (Nat.mod i 64)

/-- The number of cells. -/
def tblN : Nat := 3848

/-- The node index of the knot `κ_j`. -/
def knotCell : Nat → Nat
  | 0 => 0
  | 1 => 784
  | 2 => 1512
  | 3 => 2016
  | 4 => 2040
  | 5 => 3824
  | _ => 3848

/-- The chunk length (cells per declaration) of segment `j`. -/
def chunkLenAt : Nat → Nat
  | 0 => 8
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | _ => 2

/-- The number of chunks of segment `j`. -/
def chunkCnt : Nat → Nat
  | 0 => 98
  | 1 => 364
  | 2 => 504
  | 3 => 12
  | 4 => 892
  | _ => 12

/-- The table seen by the interval queries. -/
def iTbl : ITable := ⟨tblN, nodeAt, ctAt⟩

end SandierSerfaty.CertData
