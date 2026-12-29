/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs

/-! # Field Defs -/

@[expose] public section

namespace Sun273568.Field
open Sun273568.Mark

/-- The probes data for the field defs construction. -/
def probes (p : Nat) : List Vec :=
  (0,0,0) :: (0,0,1) ::
  ((List.range p).map (fun (c : Nat) => ((0,1,(c:Int)) : Vec))) ++
  ((List.range p).flatMap fun (b : Nat) => (List.range p).map (fun (c : Nat) => ((1, (b:Int),
    (c:Int)) : Vec)))

/-- The hits data for the field defs construction. -/
def hits (p : Int) (v : Vec) (D : List Vec) :=
  D.filter (fun d => dot d v % p == 0)

/-- The sq test data for the field defs construction. -/
def sqTest (p : Nat) (v : Vec) (j : Nat) :=
  (dot v v + (j:Int) ^ 2) % (p:Int) == 0

/-- The probe test data for the field defs construction. -/
def probeTest (p : Nat) (D : List Vec) (v : Vec) :=
  let H := hits p v D
  (!(List.range p).any (sqTest p v) || decide (1 ≤ H.length)) &&
  (!(List.range p).any (fun j => j != 0 && sqTest p v j) || decide (2 ≤ H.length))

/-- The table data for the field defs construction. -/
def table (p : Nat) (D : List Vec) :=
  (probes p).all (probeTest p D) && decide D.Nodup
end Sun273568.Field
