/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Coeff.Rows

/-!
# Coefficient certificate A1, block 1, rows 256–512

Kernel checks of the lattice-sum row bounds in the first coefficient block.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem rows_b1_256 : rowsB 1 256 1 rowCk1 256 8 = true := by
  decide +kernel

theorem rows_b1_264 : rowsB 1 256 1 rowCk1 264 8 = true := by
  decide +kernel

theorem rows_b1_272 : rowsB 1 256 1 rowCk1 272 8 = true := by
  decide +kernel

theorem rows_b1_280 : rowsB 1 256 1 rowCk1 280 8 = true := by
  decide +kernel

theorem rows_b1_288 : rowsB 1 256 1 rowCk1 288 8 = true := by
  decide +kernel

theorem rows_b1_296 : rowsB 1 256 1 rowCk1 296 8 = true := by
  decide +kernel

theorem rows_b1_304 : rowsB 1 256 1 rowCk1 304 8 = true := by
  decide +kernel

theorem rows_b1_312 : rowsB 1 256 1 rowCk1 312 8 = true := by
  decide +kernel

theorem rows_b1_320 : rowsB 1 256 1 rowCk1 320 8 = true := by
  decide +kernel

theorem rows_b1_328 : rowsB 1 256 1 rowCk1 328 8 = true := by
  decide +kernel

theorem rows_b1_336 : rowsB 1 256 1 rowCk1 336 8 = true := by
  decide +kernel

theorem rows_b1_344 : rowsB 1 256 1 rowCk1 344 8 = true := by
  decide +kernel

theorem rows_b1_352 : rowsB 1 256 1 rowCk1 352 8 = true := by
  decide +kernel

theorem rows_b1_360 : rowsB 1 256 1 rowCk1 360 8 = true := by
  decide +kernel

theorem rows_b1_368 : rowsB 1 256 1 rowCk1 368 8 = true := by
  decide +kernel

theorem rows_b1_376 : rowsB 1 256 1 rowCk1 376 8 = true := by
  decide +kernel

theorem rows_b1_384 : rowsB 1 256 1 rowCk1 384 8 = true := by
  decide +kernel

theorem rows_b1_392 : rowsB 1 256 1 rowCk1 392 8 = true := by
  decide +kernel

theorem rows_b1_400 : rowsB 1 256 1 rowCk1 400 8 = true := by
  decide +kernel

theorem rows_b1_408 : rowsB 1 256 1 rowCk1 408 8 = true := by
  decide +kernel

theorem rows_b1_416 : rowsB 1 256 1 rowCk1 416 8 = true := by
  decide +kernel

theorem rows_b1_424 : rowsB 1 256 1 rowCk1 424 8 = true := by
  decide +kernel

theorem rows_b1_432 : rowsB 1 256 1 rowCk1 432 8 = true := by
  decide +kernel

theorem rows_b1_440 : rowsB 1 256 1 rowCk1 440 8 = true := by
  decide +kernel

theorem rows_b1_448 : rowsB 1 256 1 rowCk1 448 8 = true := by
  decide +kernel

theorem rows_b1_456 : rowsB 1 256 1 rowCk1 456 8 = true := by
  decide +kernel

theorem rows_b1_464 : rowsB 1 256 1 rowCk1 464 8 = true := by
  decide +kernel

theorem rows_b1_472 : rowsB 1 256 1 rowCk1 472 8 = true := by
  decide +kernel

theorem rows_b1_480 : rowsB 1 256 1 rowCk1 480 8 = true := by
  decide +kernel

theorem rows_b1_488 : rowsB 1 256 1 rowCk1 488 8 = true := by
  decide +kernel

theorem rows_b1_496 : rowsB 1 256 1 rowCk1 496 8 = true := by
  decide +kernel

theorem rows_b1_504 : rowsB 1 256 1 rowCk1 504 8 = true := by
  decide +kernel

theorem rows_b1_512 : rowsB 1 256 1 rowCk1 512 1 = true := by
  decide +kernel

end SandierSerfaty.CertData
