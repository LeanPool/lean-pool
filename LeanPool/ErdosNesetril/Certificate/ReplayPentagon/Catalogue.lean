/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon2
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon3
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon4
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon5
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon6
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon7

/-! Check canonical pattern keys for masks that admit a pentagon extension. -/

@[expose] public section

namespace EN.Certificate.ReplayPentagon


/-- The canonical pattern keys for the masks that pass the pentagon check. -/
def keys : List PatternKey :=
  Pentagon2.keys ++ (Pentagon3.keys ++ (Pentagon4.keys ++ (Pentagon5.keys ++ (Pentagon6.keys ++
    (Pentagon7.keys)))))

private theorem appendCount {u v : List PatternKey} {a b : ℕ}
    (hu : u.length = a) (hv : v.length = b) : (u ++ v).length = a + b :=
  List.length_append.trans (congrArg₂ Nat.add hu hv)

theorem count : keys.length = 259 :=
  appendCount Pentagon2.count (appendCount Pentagon3.count (appendCount Pentagon4.count
    (appendCount Pentagon5.count (appendCount Pentagon6.count (Pentagon7.count)))))

end EN.Certificate.ReplayPentagon
