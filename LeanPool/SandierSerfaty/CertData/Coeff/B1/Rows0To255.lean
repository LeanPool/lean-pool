/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Coeff.Rows

/-!
# Coefficient certificate A1, block 1, rows 0–255

Kernel checks of the lattice-sum row bounds in the first coefficient block.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem rows_b1_0 : rowsB 1 256 1 rowCk1 0 8 = true := by
  decide +kernel

theorem rows_b1_8 : rowsB 1 256 1 rowCk1 8 8 = true := by
  decide +kernel

theorem rows_b1_16 : rowsB 1 256 1 rowCk1 16 8 = true := by
  decide +kernel

theorem rows_b1_24 : rowsB 1 256 1 rowCk1 24 8 = true := by
  decide +kernel

theorem rows_b1_32 : rowsB 1 256 1 rowCk1 32 8 = true := by
  decide +kernel

theorem rows_b1_40 : rowsB 1 256 1 rowCk1 40 8 = true := by
  decide +kernel

theorem rows_b1_48 : rowsB 1 256 1 rowCk1 48 8 = true := by
  decide +kernel

theorem rows_b1_56 : rowsB 1 256 1 rowCk1 56 8 = true := by
  decide +kernel

theorem rows_b1_64 : rowsB 1 256 1 rowCk1 64 8 = true := by
  decide +kernel

theorem rows_b1_72 : rowsB 1 256 1 rowCk1 72 8 = true := by
  decide +kernel

theorem rows_b1_80 : rowsB 1 256 1 rowCk1 80 8 = true := by
  decide +kernel

theorem rows_b1_88 : rowsB 1 256 1 rowCk1 88 8 = true := by
  decide +kernel

theorem rows_b1_96 : rowsB 1 256 1 rowCk1 96 8 = true := by
  decide +kernel

theorem rows_b1_104 : rowsB 1 256 1 rowCk1 104 8 = true := by
  decide +kernel

theorem rows_b1_112 : rowsB 1 256 1 rowCk1 112 8 = true := by
  decide +kernel

theorem rows_b1_120 : rowsB 1 256 1 rowCk1 120 8 = true := by
  decide +kernel

theorem rows_b1_128 : rowsB 1 256 1 rowCk1 128 8 = true := by
  decide +kernel

theorem rows_b1_136 : rowsB 1 256 1 rowCk1 136 8 = true := by
  decide +kernel

theorem rows_b1_144 : rowsB 1 256 1 rowCk1 144 8 = true := by
  decide +kernel

theorem rows_b1_152 : rowsB 1 256 1 rowCk1 152 8 = true := by
  decide +kernel

theorem rows_b1_160 : rowsB 1 256 1 rowCk1 160 8 = true := by
  decide +kernel

theorem rows_b1_168 : rowsB 1 256 1 rowCk1 168 8 = true := by
  decide +kernel

theorem rows_b1_176 : rowsB 1 256 1 rowCk1 176 8 = true := by
  decide +kernel

theorem rows_b1_184 : rowsB 1 256 1 rowCk1 184 8 = true := by
  decide +kernel

theorem rows_b1_192 : rowsB 1 256 1 rowCk1 192 8 = true := by
  decide +kernel

theorem rows_b1_200 : rowsB 1 256 1 rowCk1 200 8 = true := by
  decide +kernel

theorem rows_b1_208 : rowsB 1 256 1 rowCk1 208 8 = true := by
  decide +kernel

theorem rows_b1_216 : rowsB 1 256 1 rowCk1 216 8 = true := by
  decide +kernel

theorem rows_b1_224 : rowsB 1 256 1 rowCk1 224 8 = true := by
  decide +kernel

theorem rows_b1_232 : rowsB 1 256 1 rowCk1 232 8 = true := by
  decide +kernel

theorem rows_b1_240 : rowsB 1 256 1 rowCk1 240 8 = true := by
  decide +kernel

theorem rows_b1_248 : rowsB 1 256 1 rowCk1 248 8 = true := by
  decide +kernel

end SandierSerfaty.CertData
