/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetFortySixCompactTransfer19Frames
public import LeanPool.Freely290.DetFortySixCompactTransfer19Classes
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # Det forty six compact transfer 19 q1 data -/


@[expose] public section
namespace Freely290

/-- The det forty six compact transfer 19 q 1 n data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q1N (i : Fin 1) : Fin 3 → ℤ :=
  (#[![0, 0, 0]] : Array (Fin 3 → ℤ)).getD i.val 0

/-- The det forty six compact transfer 19 q 1 w data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q1W (i : Fin 22) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The det forty six compact transfer 19 q 1 labels data used in the quadratic-form certificates.
-/
def detFortySixCompactTransfer19Q1Labels (j : ℕ) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ).getD j 0

/-- The indexed forms or coordinate frames used in det forty six compact transfer 19 q 1 kind. -/
def detFortySixCompactTransfer19Q1Kind (i : Fin 22) : Fin 1 :=
  ⟨detFortySixCompactTransfer19Q1Labels i.val % 1, Nat.mod_lt _ (by decide)⟩

/-- The det forty six compact transfer 19 q 1 cols data used in the quadratic-form certificates.
-/
def detFortySixCompactTransfer19Q1Cols (i : Fin 1) : ℕ :=
  (#[0x3fffff] : Array (ℕ)).getD i.val 0

/-- The det forty six compact transfer 19 q 1 k data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q1K :
    GroupedFrameKernels 1 1 detFortySixCompactTransfer19Frames
    where
  normal := detFortySixCompactTransfer19Q1N
  weight := detFortySixCompactTransfer19Q1W
  kind := detFortySixCompactTransfer19Q1Kind
  column := detFortySixCompactTransfer19Q1Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The det forty six compact transfer 19 q 1 val data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q1Val (i : Fin 2) : ℕ :=
  (#[0x0, 0x3fffff] : Array (ℕ)).getD i.val 0

/-- The det forty six compact transfer 19 q 1 active data used in the quadratic-form certificates.
-/
def detFortySixCompactTransfer19Q1Active (i : Fin 2) : List (Fin 1) :=
  (#[[], [0]] : Array (List (Fin 1))).getD i.val []

/-- The det forty six compact transfer 19 q 1 m data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q1M : GroupedKernelMasks detFortySixCompactTransfer19Q1K 2
    where
  mask := detFortySixCompactTransfer19Q1Val
  active := detFortySixCompactTransfer19Q1Active
  covered := by decide +kernel

/-- The packed integer data used for det forty six compact transfer 19 q 1 words. -/
def detFortySixCompactTransfer19Q1Words (j : ℕ) : ℕ :=
  (#[1] : Array ℕ).getD j 0

/-- The det forty six compact transfer 19 q 1 at data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q1At (n : ℕ) : Fin 2 :=
  ⟨(((detFortySixCompactTransfer19Q1Words (n / 32)) >>> (1 * (n % 32))) % 2) % 2,
    Nat.mod_lt _ (by decide)⟩

/-- The det forty six compact transfer 19 q 1 id data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q1Id (v : Fin 3 → Fin 1) : Fin 2 :=
  detFortySixCompactTransfer19Q1At (1 * (v 0).val + 1 * (v 1).val + (v 2).val)

end Freely290
