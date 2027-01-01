/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Certified

/-!
# Successor masks for the finite marker graph

Each vertex records the future-length flag, the start-equality flag and two four-bit tracks.
The four adjacency tables share large natural numbers, written in 256-bit hexadecimal chunks.
Edges2 through Edges9 verify every entry against the digit rules. The last table applies in
bases five through nine. Radices handles larger bases.
-/

@[expose] public section

namespace MarkerExact.Data

/-- Vertex at bit 0 of a successor bitmap. -/
def v0 : Node := ⟨false, false, ⟨false, false, false, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 512 of a successor bitmap. -/
def v1 : Node := ⟨false, false, ⟨false, false, false, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 128 of a successor bitmap. -/
def v2 : Node := ⟨false, false, ⟨false, false, false, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 384 of a successor bitmap. -/
def v3 : Node := ⟨false, false, ⟨false, false, false, false⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 64 of a successor bitmap. -/
def v4 : Node := ⟨false, false, ⟨false, false, false, false⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 32 of a successor bitmap. -/
def v5 : Node := ⟨false, false, ⟨false, false, false, true⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 160 of a successor bitmap. -/
def v6 : Node := ⟨false, false, ⟨false, false, false, true⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 416 of a successor bitmap. -/
def v7 : Node := ⟨false, false, ⟨false, false, false, true⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 96 of a successor bitmap. -/
def v8 : Node := ⟨false, false, ⟨false, false, false, true⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 8 of a successor bitmap. -/
def v9 : Node := ⟨false, false, ⟨false, true, false, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 520 of a successor bitmap. -/
def v10 : Node := ⟨false, false, ⟨false, true, false, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 136 of a successor bitmap. -/
def v11 : Node := ⟨false, false, ⟨false, true, false, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 392 of a successor bitmap. -/
def v12 : Node := ⟨false, false, ⟨false, true, false, false⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 72 of a successor bitmap. -/
def v13 : Node := ⟨false, false, ⟨false, true, false, false⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 584 of a successor bitmap. -/
def v14 : Node := ⟨false, false, ⟨false, true, false, false⟩, ⟨true, false, false, true⟩⟩

/-- Vertex at bit 24 of a successor bitmap. -/
def v15 : Node := ⟨false, false, ⟨false, true, true, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 536 of a successor bitmap. -/
def v16 : Node := ⟨false, false, ⟨false, true, true, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 152 of a successor bitmap. -/
def v17 : Node := ⟨false, false, ⟨false, true, true, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 88 of a successor bitmap. -/
def v18 : Node := ⟨false, false, ⟨false, true, true, false⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 600 of a successor bitmap. -/
def v19 : Node := ⟨false, false, ⟨false, true, true, false⟩, ⟨true, false, false, true⟩⟩

/-- Vertex at bit 4 of a successor bitmap. -/
def v20 : Node := ⟨false, false, ⟨true, false, false, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 516 of a successor bitmap. -/
def v21 : Node := ⟨false, false, ⟨true, false, false, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 132 of a successor bitmap. -/
def v22 : Node := ⟨false, false, ⟨true, false, false, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 388 of a successor bitmap. -/
def v23 : Node := ⟨false, false, ⟨true, false, false, false⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 164 of a successor bitmap. -/
def v24 : Node := ⟨false, false, ⟨true, false, false, true⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 420 of a successor bitmap. -/
def v25 : Node := ⟨false, false, ⟨true, false, false, true⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 2 of a successor bitmap. -/
def v26 : Node := ⟨false, true, ⟨false, false, false, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 546 of a successor bitmap. -/
def v27 : Node := ⟨false, true, ⟨false, false, false, true⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 138 of a successor bitmap. -/
def v28 : Node := ⟨false, true, ⟨false, true, false, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 410 of a successor bitmap. -/
def v29 : Node := ⟨false, true, ⟨false, true, true, false⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 70 of a successor bitmap. -/
def v30 : Node := ⟨false, true, ⟨true, false, false, false⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 614 of a successor bitmap. -/
def v31 : Node := ⟨false, true, ⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩

/-- Vertex at bit 1 of a successor bitmap. -/
def v32 : Node := ⟨true, false, ⟨false, false, false, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 513 of a successor bitmap. -/
def v33 : Node := ⟨true, false, ⟨false, false, false, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 129 of a successor bitmap. -/
def v34 : Node := ⟨true, false, ⟨false, false, false, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 385 of a successor bitmap. -/
def v35 : Node := ⟨true, false, ⟨false, false, false, false⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 65 of a successor bitmap. -/
def v36 : Node := ⟨true, false, ⟨false, false, false, false⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 321 of a successor bitmap. -/
def v37 : Node := ⟨true, false, ⟨false, false, false, false⟩, ⟨true, false, true, false⟩⟩

/-- Vertex at bit 33 of a successor bitmap. -/
def v38 : Node := ⟨true, false, ⟨false, false, false, true⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 161 of a successor bitmap. -/
def v39 : Node := ⟨true, false, ⟨false, false, false, true⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 417 of a successor bitmap. -/
def v40 : Node := ⟨true, false, ⟨false, false, false, true⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 97 of a successor bitmap. -/
def v41 : Node := ⟨true, false, ⟨false, false, false, true⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 353 of a successor bitmap. -/
def v42 : Node := ⟨true, false, ⟨false, false, false, true⟩, ⟨true, false, true, false⟩⟩

/-- Vertex at bit 9 of a successor bitmap. -/
def v43 : Node := ⟨true, false, ⟨false, true, false, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 521 of a successor bitmap. -/
def v44 : Node := ⟨true, false, ⟨false, true, false, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 137 of a successor bitmap. -/
def v45 : Node := ⟨true, false, ⟨false, true, false, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 393 of a successor bitmap. -/
def v46 : Node := ⟨true, false, ⟨false, true, false, false⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 73 of a successor bitmap. -/
def v47 : Node := ⟨true, false, ⟨false, true, false, false⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 585 of a successor bitmap. -/
def v48 : Node := ⟨true, false, ⟨false, true, false, false⟩, ⟨true, false, false, true⟩⟩

/-- Vertex at bit 25 of a successor bitmap. -/
def v49 : Node := ⟨true, false, ⟨false, true, true, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 537 of a successor bitmap. -/
def v50 : Node := ⟨true, false, ⟨false, true, true, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 153 of a successor bitmap. -/
def v51 : Node := ⟨true, false, ⟨false, true, true, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 89 of a successor bitmap. -/
def v52 : Node := ⟨true, false, ⟨false, true, true, false⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 601 of a successor bitmap. -/
def v53 : Node := ⟨true, false, ⟨false, true, true, false⟩, ⟨true, false, false, true⟩⟩

/-- Vertex at bit 5 of a successor bitmap. -/
def v54 : Node := ⟨true, false, ⟨true, false, false, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 517 of a successor bitmap. -/
def v55 : Node := ⟨true, false, ⟨true, false, false, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 133 of a successor bitmap. -/
def v56 : Node := ⟨true, false, ⟨true, false, false, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 389 of a successor bitmap. -/
def v57 : Node := ⟨true, false, ⟨true, false, false, false⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 21 of a successor bitmap. -/
def v58 : Node := ⟨true, false, ⟨true, false, true, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 533 of a successor bitmap. -/
def v59 : Node := ⟨true, false, ⟨true, false, true, false⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 165 of a successor bitmap. -/
def v60 : Node := ⟨true, false, ⟨true, false, false, true⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 421 of a successor bitmap. -/
def v61 : Node := ⟨true, false, ⟨true, false, false, true⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 3 of a successor bitmap. -/
def v62 : Node := ⟨true, true, ⟨false, false, false, false⟩, ⟨false, false, false, false⟩⟩

/-- Vertex at bit 547 of a successor bitmap. -/
def v63 : Node := ⟨true, true, ⟨false, false, false, true⟩, ⟨false, false, false, true⟩⟩

/-- Vertex at bit 139 of a successor bitmap. -/
def v64 : Node := ⟨true, true, ⟨false, true, false, false⟩, ⟨false, true, false, false⟩⟩

/-- Vertex at bit 411 of a successor bitmap. -/
def v65 : Node := ⟨true, true, ⟨false, true, true, false⟩, ⟨false, true, true, false⟩⟩

/-- Vertex at bit 71 of a successor bitmap. -/
def v66 : Node := ⟨true, true, ⟨true, false, false, false⟩, ⟨true, false, false, false⟩⟩

/-- Vertex at bit 343 of a successor bitmap. -/
def v67 : Node := ⟨true, true, ⟨true, false, true, false⟩, ⟨true, false, true, false⟩⟩

/-- Vertex at bit 615 of a successor bitmap. -/
def v68 : Node := ⟨true, true, ⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩

/-- Vertex at bit 887 of a successor bitmap. -/
def v69 : Node := ⟨true, true, ⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩

/-- Successor bits used for vertex 62 in the table for base 2. -/
def wideMask0 : Nat :=
  0xc030000000000000000000000000000030e

/-- Successor bits used for vertex 66 in the table for base 2. -/
def wideMask1 : Nat :=
  0xc3000000000000003c20000000000000028

/-- Successor bits used for vertex 64 in the table for base 2. -/
def wideMask2 : Nat :=
  0xf0200000000000000000000000000000208

/-- Successor bits used for vertex 64 in the table for base 3. -/
def wideMask3 : Nat :=
  0xf030000000000000000000000000000030e

/-- Successor bits used for vertex 62 in the table for base 3. -/
def wideMask4 : Nat :=
  0xf030000000000000000000000000000030f

/-- Successor bits used for vertex 66 in the table for base 3. -/
def wideMask5 : Nat :=
  0xf3300000000000003c3000000000000033e

/-- Successor bits used for vertex 66 in the table for base 4. -/
def wideMask6 : Nat :=
  0xf3300000000000003c3000000000000033f

/-- Successor bits used for vertex 17 in the table for base 2. -/
def wideMask7 : Nat :=
  0x100000100000000000000000000000001000001

/-- Successor bits used for vertex 58 in the table for base 2. -/
def wideMask8 : Nat :=
  0x300003000000000000000000000000003200032

/-- Successor bits used for vertex 49 in the table for base 2. -/
def wideMask9 : Nat :=
  0x300030000000000000000000000000003000302

/-- Successor bits used for vertex 52 in the table for base 2. -/
def wideMask10 : Nat :=
  0x300030000000000030003020000000002000002

/-- Successor bits used for vertex 51 in the table for base 2. -/
def wideMask11 : Nat :=
  0x300030200000000000000000000000002000002

/-- Successor bits used for vertex 49 in the table for base 3. -/
def wideMask12 : Nat :=
  0x300030300000000000000000000000003000303

/-- Successor bits used for vertex 52 in the table for base 3. -/
def wideMask13 : Nat :=
  0x300030300000000030003030000000003000303

/-- Successor bits used for vertex 58 in the table for base 3. -/
def wideMask14 : Nat :=
  0x300033300000000000000000000000003200333

/-- Successor bits used for vertex 6 in the table for base 2. -/
def wideMask15 : Nat :=
  0x10000000100000000000000000000000100000001

/-- Successor bits used for vertex 24 in the table for base 2. -/
def wideMask16 : Nat :=
  0x10000001000000000000000000000000100000010

/-- Successor bits used for vertex 24 in the table for base 3. -/
def wideMask17 : Nat :=
  0x10000001100000000000000000000000100000011

/-- Successor bits used for vertex 38 in the table for base 2. -/
def wideMask18 : Nat :=
  0x30000030000000000000000000000000300000302

/-- Successor bits used for vertex 41 in the table for base 2. -/
def wideMask19 : Nat :=
  0x30000030000000003000003020000000200000002

/-- Successor bits used for vertex 39 in the table for base 2. -/
def wideMask20 : Nat :=
  0x30000030200000000000000000000000200000002

/-- Successor bits used for vertex 38 in the table for base 3. -/
def wideMask21 : Nat :=
  0x30000030300000000000000000000000300000303

/-- Successor bits used for vertex 41 in the table for base 3. -/
def wideMask22 : Nat :=
  0x30000030300000003000003030000000300000303

/-- Successor bits used for vertex 60 in the table for base 2. -/
def wideMask23 : Nat :=
  0x320000032000000000000000000000000200000020

/-- Successor bits used for vertex 60 in the table for base 3. -/
def wideMask24 : Nat :=
  0x330000033200000000000000000000000300000332

/-- Successor bits used for vertex 60 in the table for base 4. -/
def wideMask25 : Nat :=
  0x330000033300000000000000000000000300000333

/-- Successor bits used for vertex 3 in the table for base 2. -/
def wideMask26 : Nat :=
  0x100000000000000000000000000000000 * 2 ^ 256 +
    0x1

/-- Successor bits used for vertex 23 in the table for base 2. -/
def wideMask27 : Nat :=
  0x1100000000000000000000000000000000 * 2 ^ 256 +
    0x11

/-- Successor bits used for vertex 12 in the table for base 2. -/
def wideMask28 : Nat :=
  0x10100000000000000000000000000000000 * 2 ^ 256 +
    0x101

/-- Successor bits used for vertex 46 in the table for base 2. -/
def wideMask29 : Nat :=
  0x30200000000000000000000000000000000 * 2 ^ 256 +
    0x30000000000000000000000000000000202

/-- Successor bits used for vertex 35 in the table for base 2. -/
def wideMask30 : Nat :=
  0x30300000000000000000000000000000000 * 2 ^ 256 +
    0x30300000000000000000000000000000002

/-- Successor bits used for vertex 35 in the table for base 3. -/
def wideMask31 : Nat :=
  0x30300000000000000000000000000000000 * 2 ^ 256 +
    0x30300000000000000000000000000000303

/-- Successor bits used for vertex 37 in the table for base 2. -/
def wideMask32 : Nat :=
  0x30300000000000000020000000000000000 * 2 ^ 256 +
    0x3030000000000000002

/-- Successor bits used for vertex 37 in the table for base 3. -/
def wideMask33 : Nat :=
  0x30300000000000000020000000000000000 * 2 ^ 256 +
    0x30300000000000003030000000000000303

/-- Successor bits used for vertex 57 in the table for base 2. -/
def wideMask34 : Nat :=
  0x33200000000000000000000000000000000 * 2 ^ 256 +
    0x33000000000000000000000000000000022

/-- Successor bits used for vertex 57 in the table for base 3. -/
def wideMask35 : Nat :=
  0x33300000000000000000000000000000000 * 2 ^ 256 +
    0x33300000000000000000000000000000333

/-- Successor bits used for vertex 29 in the table for base 2. -/
def wideMask36 : Nat :=
  0x400000100000000000000000000000000000000 * 2 ^ 256 +
    0x1000004

/-- Successor bits used for vertex 29 in the table for base 3. -/
def wideMask37 : Nat :=
  0x400000100000000000000000000000000000000 * 2 ^ 256 +
    0x1000005

/-- Successor bits used for vertex 67 in the table for base 2. -/
def wideMask38 : Nat :=
  0xc00003000000000008000020000000000000000 * 2 ^ 256 +
    0x30000c00000000000200008

/-- Successor bits used for vertex 65 in the table for base 2. -/
def wideMask39 : Nat :=
  0xc00030200000000000000000000000000000000 * 2 ^ 256 +
    0x3000c0000000000000000000000000002000008

/-- Successor bits used for vertex 65 in the table for base 3. -/
def wideMask40 : Nat :=
  0xc00030300000000000000000000000000000000 * 2 ^ 256 +
    0x3000f030000000000000000000000000300030e

/-- Successor bits used for vertex 65 in the table for base 4. -/
def wideMask41 : Nat :=
  0xc00030300000000000000000000000000000000 * 2 ^ 256 +
    0x3000f030000000000000000000000000300030f

/-- Successor bits used for vertex 67 in the table for base 3. -/
def wideMask42 : Nat :=
  0xc00033300000000008000020000000000000000 * 2 ^ 256 +
    0x3000c3000000000030003c3000000000320003e

/-- Successor bits used for vertex 67 in the table for base 4. -/
def wideMask43 : Nat :=
  0xc00033300000000008000020000000000000000 * 2 ^ 256 +
    0x3000f3300000000030003c3000000000320033f

/-- Successor bits used for vertex 7 in the table for base 2. -/
def wideMask44 : Nat :=
  0x10000000100000000000000000000000000000000 * 2 ^ 256 +
    0x100000001

/-- Successor bits used for vertex 25 in the table for base 2. -/
def wideMask45 : Nat :=
  0x10000001000000000000000000000000000000000 * 2 ^ 256 +
    0x100000010

/-- Successor bits used for vertex 25 in the table for base 3. -/
def wideMask46 : Nat :=
  0x10000001100000000000000000000000000000000 * 2 ^ 256 +
    0x100000011

/-- Successor bits used for vertex 42 in the table for base 2. -/
def wideMask47 : Nat :=
  0x30000030000000002000000020000000000000000 * 2 ^ 256 +
    0x3000003000000000200000002

/-- Successor bits used for vertex 40 in the table for base 2. -/
def wideMask48 : Nat :=
  0x30000030200000000000000000000000000000000 * 2 ^ 256 +
    0x30000030000000000000000000000000200000002

/-- Successor bits used for vertex 40 in the table for base 3. -/
def wideMask49 : Nat :=
  0x30000030300000000000000000000000000000000 * 2 ^ 256 +
    0x30000030300000000000000000000000300000303

/-- Successor bits used for vertex 42 in the table for base 3. -/
def wideMask50 : Nat :=
  0x30000030300000002000000020000000000000000 * 2 ^ 256 +
    0x30000030000000003000003030000000300000303

/-- Successor bits used for vertex 42 in the table for base 4. -/
def wideMask51 : Nat :=
  0x30000030300000002000000020000000000000000 * 2 ^ 256 +
    0x30000030300000003000003030000000300000303

/-- Successor bits used for vertex 61 in the table for base 2. -/
def wideMask52 : Nat :=
  0x320000032000000000000000000000000000000000 * 2 ^ 256 +
    0x300000030000000000000000000000000200000020

/-- Successor bits used for vertex 61 in the table for base 3. -/
def wideMask53 : Nat :=
  0x330000033200000000000000000000000000000000 * 2 ^ 256 +
    0x330000033000000000000000000000000300000332

/-- Successor bits used for vertex 61 in the table for base 4. -/
def wideMask54 : Nat :=
  0x330000033300000000000000000000000000000000 * 2 ^ 256 +
    0x330000033300000000000000000000000300000333

/-- Successor bits used for vertex 1 in the table for base 2. -/
def wideMask55 : Nat :=
  0x1 * 2 ^ 512 +
    0x1

/-- Successor bits used for vertex 21 in the table for base 2. -/
def wideMask56 : Nat :=
  0x11 * 2 ^ 512 +
    0x11

/-- Successor bits used for vertex 10 in the table for base 2. -/
def wideMask57 : Nat :=
  0x101 * 2 ^ 512 +
    0x101

/-- Successor bits used for vertex 14 in the table for base 2. -/
def wideMask58 : Nat :=
  0x101 * 2 ^ 512 +
    0x1010000000000000000

/-- Successor bits used for vertex 14 in the table for base 3. -/
def wideMask59 : Nat :=
  0x101 * 2 ^ 512 +
    0x1010000000000000101

/-- Successor bits used for vertex 44 in the table for base 2. -/
def wideMask60 : Nat :=
  0x302 * 2 ^ 512 +
    0x30000000000000000000000000000000202

/-- Successor bits used for vertex 33 in the table for base 2. -/
def wideMask61 : Nat :=
  0x303 * 2 ^ 512 +
    0x30300000000000000000000000000000002

/-- Successor bits used for vertex 33 in the table for base 3. -/
def wideMask62 : Nat :=
  0x303 * 2 ^ 512 +
    0x30300000000000000000000000000000303

/-- Successor bits used for vertex 55 in the table for base 2. -/
def wideMask63 : Nat :=
  0x332 * 2 ^ 512 +
    0x33000000000000000000000000000000022

/-- Successor bits used for vertex 55 in the table for base 3. -/
def wideMask64 : Nat :=
  0x333 * 2 ^ 512 +
    0x33300000000000000000000000000000333

/-- Successor bits used for vertex 16 in the table for base 2. -/
def wideMask65 : Nat :=
  0x1000001 * 2 ^ 512 +
    0x1000001

/-- Successor bits used for vertex 19 in the table for base 2. -/
def wideMask66 : Nat :=
  0x1000001 * 2 ^ 512 +
    0x10000010000000000000000

/-- Successor bits used for vertex 19 in the table for base 3. -/
def wideMask67 : Nat :=
  0x1000001 * 2 ^ 512 +
    0x10000010000000001000001

/-- Successor bits used for vertex 50 in the table for base 2. -/
def wideMask68 : Nat :=
  0x3000302 * 2 ^ 512 +
    0x300030000000000000000000000000002000002

/-- Successor bits used for vertex 50 in the table for base 3. -/
def wideMask69 : Nat :=
  0x3000303 * 2 ^ 512 +
    0x300030300000000000000000000000003000303

/-- Successor bits used for vertex 59 in the table for base 2. -/
def wideMask70 : Nat :=
  0x3200032 * 2 ^ 512 +
    0x300003000000000000000000000000000200002

/-- Successor bits used for vertex 59 in the table for base 3. -/
def wideMask71 : Nat :=
  0x3200333 * 2 ^ 512 +
    0x300033300000000000000000000000003200033

/-- Successor bits used for vertex 59 in the table for base 4. -/
def wideMask72 : Nat :=
  0x3200333 * 2 ^ 512 +
    0x300033300000000000000000000000003200333

/-- Successor bits used for vertex 27 in the table for base 2. -/
def wideMask73 : Nat :=
  0x400000001 * 2 ^ 512 +
    0x100000004

/-- Successor bits used for vertex 27 in the table for base 3. -/
def wideMask74 : Nat :=
  0x400000001 * 2 ^ 512 +
    0x100000005

/-- Successor bits used for vertex 31 in the table for base 2. -/
def wideMask75 : Nat :=
  0x400000010 * 2 ^ 512 +
    0x1000000400000000000000000

/-- Successor bits used for vertex 31 in the table for base 3. -/
def wideMask76 : Nat :=
  0x400000011 * 2 ^ 512 +
    0x1000000410000000100000014

/-- Successor bits used for vertex 31 in the table for base 4. -/
def wideMask77 : Nat :=
  0x400000011 * 2 ^ 512 +
    0x1000000410000000100000015

/-- Successor bits used for vertex 63 in the table for base 2. -/
def wideMask78 : Nat :=
  0xc00000302 * 2 ^ 512 +
    0x300000c0000000000000000000000000200000008

/-- Successor bits used for vertex 63 in the table for base 3. -/
def wideMask79 : Nat :=
  0xc00000303 * 2 ^ 512 +
    0x300000f030000000000000000000000030000030e

/-- Successor bits used for vertex 63 in the table for base 4. -/
def wideMask80 : Nat :=
  0xc00000303 * 2 ^ 512 +
    0x300000f030000000000000000000000030000030f

/-- Successor bits used for vertex 48 in the table for base 2. -/
def wideMask81 : Nat :=
  0x3000000000000000202 * 2 ^ 512 +
    0x30000000000000002020000000000000000

/-- Successor bits used for vertex 48 in the table for base 3. -/
def wideMask82 : Nat :=
  0x3000000000000000303 * 2 ^ 512 +
    0x30300000000000003030000000000000202

/-- Successor bits used for vertex 48 in the table for base 4. -/
def wideMask83 : Nat :=
  0x3000000000000000303 * 2 ^ 512 +
    0x30300000000000003030000000000000303

/-- Successor bits used for vertex 53 in the table for base 2. -/
def wideMask84 : Nat :=
  0x30003000000000002000002 * 2 ^ 512 +
    0x300030000000000020000020000000000000000

/-- Successor bits used for vertex 53 in the table for base 3. -/
def wideMask85 : Nat :=
  0x30003000000000003000303 * 2 ^ 512 +
    0x300030300000000030003030000000002000002

/-- Successor bits used for vertex 53 in the table for base 4. -/
def wideMask86 : Nat :=
  0x30003000000000003000303 * 2 ^ 512 +
    0x300030300000000030003030000000003000303

/-- Successor bits used for vertex 68 in the table for base 2. -/
def wideMask87 : Nat :=
  0xc0000003000000000800000020 * 2 ^ 512 +
    0x3000000c0000000002000000800000000000000000

/-- Successor bits used for vertex 68 in the table for base 3. -/
def wideMask88 : Nat :=
  0xc0000003000000000c00000332 * 2 ^ 512 +
    0x3300000f3000000003000003c20000000200000028

/-- Successor bits used for vertex 68 in the table for base 4. -/
def wideMask89 : Nat :=
  0xc0000003000000000c00000333 * 2 ^ 512 +
    0x3300000f3300000003000003c3000000030000033e

/-- Successor bits used for vertex 68 in the table for base 5. -/
def wideMask90 : Nat :=
  0xc0000003000000000c00000333 * 2 ^ 512 +
    0x3300000f3300000003000003c3000000030000033f

/-- Successor bits used for vertex 69 in the table for base 2. -/
def wideMask91 : Nat :=
  0xc0030000000000000800200000 * 2 ^ 512 +
    0x300c00000000000002008000000000000000000000 * 2 ^ 256

/-- Successor bits used for vertex 69 in the table for base 3. -/
def wideMask92 : Nat :=
  0xc0030003000000000c03200032 * 2 ^ 512 +
    0x330c00033000000002008000020000000000000000 * 2 ^ 256 +
    0x3003000c0000000003030000c00000000200200008

/-- Successor bits used for vertex 69 in the table for base 4. -/
def wideMask93 : Nat :=
  0xc0030003000000000c03200333 * 2 ^ 512 +
    0x330c00033300000002008000020000000000000000 * 2 ^ 256 +
    0x3303000f3000000003030003c3000000030320003e

/-- Successor bits used for vertex 69 in the table for base 5. -/
def wideMask94 : Nat :=
  0xc0030003000000000c03200333 * 2 ^ 512 +
    0x330c00033300000002008000020000000000000000 * 2 ^ 256 +
    0x3303000f3300000003030003c3000000030320033f

/-- The adjacency table checked in base 2. -/
def edges2 : Bitmap.Graph :=
  [(v0, 1),
   (v1, wideMask55),
   (v2, 340282366920938463463374607431768211457),
   (v3, wideMask26),
   (v4, 18446744073709551617),
   (v5, 4294967297),
   (v6, wideMask15),
   (v7, wideMask44),
   (v8, 79228162532711081671548469249),
   (v9, 257),
   (v10, wideMask57),
   (v11, 87452568298681185110087274109964430344449),
   (v12, wideMask28),
   (v13, 4740813226943354765569),
   (v14, wideMask58),
   (v15, 16777217),
   (v16, wideMask65),
   (v17, wideMask7),
   (v18, 309485028268089142451109889),
   (v19, wideMask66),
   (v20, 17),
   (v21, wideMask56),
   (v22, 5784800237655953878877368326340059594769),
   (v23, wideMask27),
   (v24, wideMask16),
   (v25, wideMask45),
   (v26, 5),
   (v27, wideMask73),
   (v28, 348789426093961925049958972617562416742660),
   (v29, wideMask36),
   (v30, 1199038364791120855060),
   (v31, wideMask75),
   (v32, 262357704896043555330261822329893291033347),
   (v33, wideMask61),
   (v34, 262357704896043555330261822329893291032578),
   (v35, wideMask30),
   (v36, 262357704896043555344484262010723355328514),
   (v37, wideMask32),
   (v38, wideMask18),
   (v39, wideMask20),
   (v40, wideMask48),
   (v41, wideMask19),
   (v42, wideMask47),
   (v43, 261336857795280739939871698507597986398978),
   (v44, wideMask60),
   (v45, 262017422529122616866798447722461522821634),
   (v46, wideMask29),
   (v47, 261336857795280739954075691444354341143042),
   (v48, wideMask81),
   (v49, wideMask9),
   (v50, wideMask68),
   (v51, wideMask11),
   (v52, wideMask10),
   (v53, wideMask84),
   (v54, 277670411407485786186113679664322860548914),
   (v55, wideMask63),
   (v56, 278350976141327663113040428879186396971042),
   (v57, wideMask34),
   (v58, wideMask8),
   (v59, wideMask70),
   (v60, wideMask23),
   (v61, wideMask52),
   (v62, wideMask0),
   (v63, wideMask78),
   (v64, wideMask2),
   (v65, wideMask39),
   (v66, wideMask1),
   (v67, wideMask38),
   (v68, wideMask87),
   (v69, wideMask91)]

/-- The adjacency table checked in base 3. -/
def edges3 : Bitmap.Graph :=
  [(v0, 1),
   (v1, wideMask55),
   (v2, 340282366920938463463374607431768211457),
   (v3, wideMask26),
   (v4, 18446744073709551617),
   (v5, 4294967297),
   (v6, wideMask15),
   (v7, wideMask44),
   (v8, 79228162532711081671548469249),
   (v9, 257),
   (v10, wideMask57),
   (v11, 87452568298681185110087274109964430344449),
   (v12, wideMask28),
   (v13, 4740813226943354765569),
   (v14, wideMask59),
   (v15, 16777217),
   (v16, wideMask65),
   (v17, wideMask7),
   (v18, 309485028268089142451109889),
   (v19, wideMask67),
   (v20, 17),
   (v21, wideMask56),
   (v22, 5784800237655953878877368326340059594769),
   (v23, wideMask27),
   (v24, wideMask17),
   (v25, wideMask46),
   (v26, 5),
   (v27, wideMask74),
   (v28, 348789426093961925049958972617562416742661),
   (v29, wideMask37),
   (v30, 1199038364791120855061),
   (v31, wideMask76),
   (v32, 262357704896043555330261822329893291033347),
   (v33, wideMask62),
   (v34, 262357704896043555330261822329893291033347),
   (v35, wideMask31),
   (v36, 262357704896043555344484262010723355329283),
   (v37, wideMask33),
   (v38, wideMask21),
   (v39, wideMask21),
   (v40, wideMask49),
   (v41, wideMask22),
   (v42, wideMask50),
   (v43, 262357704896043555330261822329893291033347),
   (v44, wideMask62),
   (v45, 262357704896043555330261822329893291033347),
   (v46, wideMask31),
   (v47, 262357704896043555344484262010723355329283),
   (v48, wideMask82),
   (v49, wideMask12),
   (v50, wideMask69),
   (v51, wideMask12),
   (v52, wideMask13),
   (v53, wideMask85),
   (v54, 278691258508248601576503803486618165183283),
   (v55, wideMask64),
   (v56, 278691258508248601576503803486618165183283),
   (v57, wideMask35),
   (v58, wideMask14),
   (v59, wideMask71),
   (v60, wideMask24),
   (v61, wideMask53),
   (v62, wideMask4),
   (v63, wideMask79),
   (v64, wideMask3),
   (v65, wideMask40),
   (v66, wideMask5),
   (v67, wideMask42),
   (v68, wideMask88),
   (v69, wideMask92)]

/-- The adjacency table checked in base 4. -/
def edges4 : Bitmap.Graph :=
  [(v0, 1),
   (v1, wideMask55),
   (v2, 340282366920938463463374607431768211457),
   (v3, wideMask26),
   (v4, 18446744073709551617),
   (v5, 4294967297),
   (v6, wideMask15),
   (v7, wideMask44),
   (v8, 79228162532711081671548469249),
   (v9, 257),
   (v10, wideMask57),
   (v11, 87452568298681185110087274109964430344449),
   (v12, wideMask28),
   (v13, 4740813226943354765569),
   (v14, wideMask59),
   (v15, 16777217),
   (v16, wideMask65),
   (v17, wideMask7),
   (v18, 309485028268089142451109889),
   (v19, wideMask67),
   (v20, 17),
   (v21, wideMask56),
   (v22, 5784800237655953878877368326340059594769),
   (v23, wideMask27),
   (v24, wideMask17),
   (v25, wideMask46),
   (v26, 5),
   (v27, wideMask74),
   (v28, 348789426093961925049958972617562416742661),
   (v29, wideMask37),
   (v30, 1199038364791120855061),
   (v31, wideMask77),
   (v32, 262357704896043555330261822329893291033347),
   (v33, wideMask62),
   (v34, 262357704896043555330261822329893291033347),
   (v35, wideMask31),
   (v36, 262357704896043555344484262010723355329283),
   (v37, wideMask33),
   (v38, wideMask21),
   (v39, wideMask21),
   (v40, wideMask49),
   (v41, wideMask22),
   (v42, wideMask51),
   (v43, 262357704896043555330261822329893291033347),
   (v44, wideMask62),
   (v45, 262357704896043555330261822329893291033347),
   (v46, wideMask31),
   (v47, 262357704896043555344484262010723355329283),
   (v48, wideMask83),
   (v49, wideMask12),
   (v50, wideMask69),
   (v51, wideMask12),
   (v52, wideMask13),
   (v53, wideMask86),
   (v54, 278691258508248601576503803486618165183283),
   (v55, wideMask64),
   (v56, 278691258508248601576503803486618165183283),
   (v57, wideMask35),
   (v58, wideMask14),
   (v59, wideMask72),
   (v60, wideMask25),
   (v61, wideMask54),
   (v62, wideMask4),
   (v63, wideMask80),
   (v64, wideMask4),
   (v65, wideMask41),
   (v66, wideMask6),
   (v67, wideMask43),
   (v68, wideMask89),
   (v69, wideMask93)]

/-- The common adjacency table checked in bases five through nine. -/
def edges5 : Bitmap.Graph :=
  [(v0, 1),
   (v1, wideMask55),
   (v2, 340282366920938463463374607431768211457),
   (v3, wideMask26),
   (v4, 18446744073709551617),
   (v5, 4294967297),
   (v6, wideMask15),
   (v7, wideMask44),
   (v8, 79228162532711081671548469249),
   (v9, 257),
   (v10, wideMask57),
   (v11, 87452568298681185110087274109964430344449),
   (v12, wideMask28),
   (v13, 4740813226943354765569),
   (v14, wideMask59),
   (v15, 16777217),
   (v16, wideMask65),
   (v17, wideMask7),
   (v18, 309485028268089142451109889),
   (v19, wideMask67),
   (v20, 17),
   (v21, wideMask56),
   (v22, 5784800237655953878877368326340059594769),
   (v23, wideMask27),
   (v24, wideMask17),
   (v25, wideMask46),
   (v26, 5),
   (v27, wideMask74),
   (v28, 348789426093961925049958972617562416742661),
   (v29, wideMask37),
   (v30, 1199038364791120855061),
   (v31, wideMask77),
   (v32, 262357704896043555330261822329893291033347),
   (v33, wideMask62),
   (v34, 262357704896043555330261822329893291033347),
   (v35, wideMask31),
   (v36, 262357704896043555344484262010723355329283),
   (v37, wideMask33),
   (v38, wideMask21),
   (v39, wideMask21),
   (v40, wideMask49),
   (v41, wideMask22),
   (v42, wideMask51),
   (v43, 262357704896043555330261822329893291033347),
   (v44, wideMask62),
   (v45, 262357704896043555330261822329893291033347),
   (v46, wideMask31),
   (v47, 262357704896043555344484262010723355329283),
   (v48, wideMask83),
   (v49, wideMask12),
   (v50, wideMask69),
   (v51, wideMask12),
   (v52, wideMask13),
   (v53, wideMask86),
   (v54, 278691258508248601576503803486618165183283),
   (v55, wideMask64),
   (v56, 278691258508248601576503803486618165183283),
   (v57, wideMask35),
   (v58, wideMask14),
   (v59, wideMask72),
   (v60, wideMask25),
   (v61, wideMask54),
   (v62, wideMask4),
   (v63, wideMask80),
   (v64, wideMask4),
   (v65, wideMask41),
   (v66, wideMask6),
   (v67, wideMask43),
   (v68, wideMask90),
   (v69, wideMask94)]

end MarkerExact.Data
