/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block19
public import LeanPool.Heilbronn.Nine.CertificateData.Block20

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleSide.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-side cover, chunk 13

The cell trees of 48 base cases (2436 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 398, words [25, 40] (434 terms). -/
noncomputable def tree398 : Cover.Tree Split :=
  .node (.tri 1 7 8) [.cert (certificate3480),
    .cert (certificate3481)]

theorem tree398_ok : checkTree (spec 25 40) [] tree398 = true := by
  tree_decide

/-- The cell tree of the base case 399, words [25, 41] (169 terms). -/
noncomputable def tree399 : Cover.Tree Split :=
  .cert (certificate3482)

theorem tree399_ok : checkTree (spec 25 41) [] tree399 = true := by
  tree_decide

/-- The cell tree of the base case 400, words [26, 32] (92 terms). -/
noncomputable def tree400 : Cover.Tree Split :=
  .cert (certificate3483)

theorem tree400_ok : checkTree (spec 26 32) [] tree400 = true := by
  tree_decide

/-- The cell tree of the base case 401, words [26, 33] (67 terms). -/
noncomputable def tree401 : Cover.Tree Split :=
  .cert (certificate3484)

theorem tree401_ok : checkTree (spec 26 33) [] tree401 = true := by
  tree_decide

/-- The cell tree of the base case 402, words [26, 36] (5 terms). -/
noncomputable def tree402 : Cover.Tree Split :=
  .cert (certificate3485)

theorem tree402_ok : checkTree (spec 26 36) [] tree402 = true := by
  tree_decide

/-- The cell tree of the base case 403, words [26, 37] (5 terms). -/
noncomputable def tree403 : Cover.Tree Split :=
  .cert (certificate3486)

theorem tree403_ok : checkTree (spec 26 37) [] tree403 = true := by
  tree_decide

/-- The cell tree of the base case 404, words [26, 40] (86 terms). -/
noncomputable def tree404 : Cover.Tree Split :=
  .cert (certificate3487)

theorem tree404_ok : checkTree (spec 26 40) [] tree404 = true := by
  tree_decide

/-- The cell tree of the base case 405, words [26, 41] (103 terms). -/
noncomputable def tree405 : Cover.Tree Split :=
  .cert (certificate3488)

theorem tree405_ok : checkTree (spec 26 41) [] tree405 = true := by
  tree_decide

/-- The cell tree of the base case 406, words [27, 31] (54 terms). -/
noncomputable def tree406 : Cover.Tree Split :=
  .cert (certificate3489)

theorem tree406_ok : checkTree (spec 27 31) [] tree406 = true := by
  tree_decide

/-- The cell tree of the base case 407, words [27, 32] (7 terms). -/
noncomputable def tree407 : Cover.Tree Split :=
  .cert (certificate3490)

theorem tree407_ok : checkTree (spec 27 32) [] tree407 = true := by
  tree_decide

/-- The cell tree of the base case 408, words [27, 33] (30 terms). -/
noncomputable def tree408 : Cover.Tree Split :=
  .cert (certificate3491)

theorem tree408_ok : checkTree (spec 27 33) [] tree408 = true := by
  tree_decide

/-- The cell tree of the base case 409, words [27, 35] (5 terms). -/
noncomputable def tree409 : Cover.Tree Split :=
  .cert (certificate3492)

theorem tree409_ok : checkTree (spec 27 35) [] tree409 = true := by
  tree_decide

/-- The cell tree of the base case 410, words [27, 36] (5 terms). -/
noncomputable def tree410 : Cover.Tree Split :=
  .cert (certificate3493)

theorem tree410_ok : checkTree (spec 27 36) [] tree410 = true := by
  tree_decide

/-- The cell tree of the base case 411, words [27, 37] (5 terms). -/
noncomputable def tree411 : Cover.Tree Split :=
  .cert (certificate3494)

theorem tree411_ok : checkTree (spec 27 37) [] tree411 = true := by
  tree_decide

/-- The cell tree of the base case 412, words [27, 39] (101 terms). -/
noncomputable def tree412 : Cover.Tree Split :=
  .cert (certificate3495)

theorem tree412_ok : checkTree (spec 27 39) [] tree412 = true := by
  tree_decide

/-- The cell tree of the base case 413, words [27, 40] (7 terms). -/
noncomputable def tree413 : Cover.Tree Split :=
  .cert (certificate3496)

theorem tree413_ok : checkTree (spec 27 40) [] tree413 = true := by
  tree_decide

/-- The cell tree of the base case 414, words [27, 41] (184 terms). -/
noncomputable def tree414 : Cover.Tree Split :=
  .cert (certificate3497)

theorem tree414_ok : checkTree (spec 27 41) [] tree414 = true := by
  tree_decide

/-- The cell tree of the base case 415, words [28, 32] (6 terms). -/
noncomputable def tree415 : Cover.Tree Split :=
  .cert (certificate3498)

theorem tree415_ok : checkTree (spec 28 32) [] tree415 = true := by
  tree_decide

/-- The cell tree of the base case 416, words [28, 33] (99 terms). -/
noncomputable def tree416 : Cover.Tree Split :=
  .cert (certificate3499)

theorem tree416_ok : checkTree (spec 28 33) [] tree416 = true := by
  tree_decide

/-- The cell tree of the base case 417, words [28, 36] (5 terms). -/
noncomputable def tree417 : Cover.Tree Split :=
  .cert (certificate3500)

theorem tree417_ok : checkTree (spec 28 36) [] tree417 = true := by
  tree_decide

/-- The cell tree of the base case 418, words [28, 37] (5 terms). -/
noncomputable def tree418 : Cover.Tree Split :=
  .cert (certificate3501)

theorem tree418_ok : checkTree (spec 28 37) [] tree418 = true := by
  tree_decide

/-- The cell tree of the base case 419, words [28, 40] (6 terms). -/
noncomputable def tree419 : Cover.Tree Split :=
  .cert (certificate3502)

theorem tree419_ok : checkTree (spec 28 40) [] tree419 = true := by
  tree_decide

/-- The cell tree of the base case 420, words [28, 41] (73 terms). -/
noncomputable def tree420 : Cover.Tree Split :=
  .cert (certificate3503)

theorem tree420_ok : checkTree (spec 28 41) [] tree420 = true := by
  tree_decide

/-- The cell tree of the base case 421, words [29, 31] (6 terms). -/
noncomputable def tree421 : Cover.Tree Split :=
  .cert (certificate3504)

theorem tree421_ok : checkTree (spec 29 31) [] tree421 = true := by
  tree_decide

/-- The cell tree of the base case 422, words [29, 32] (6 terms). -/
noncomputable def tree422 : Cover.Tree Split :=
  .cert (certificate3505)

theorem tree422_ok : checkTree (spec 29 32) [] tree422 = true := by
  tree_decide

/-- The cell tree of the base case 423, words [29, 33] (16 terms). -/
noncomputable def tree423 : Cover.Tree Split :=
  .cert (certificate3506)

theorem tree423_ok : checkTree (spec 29 33) [] tree423 = true := by
  tree_decide

/-- The cell tree of the base case 424, words [29, 35] (5 terms). -/
noncomputable def tree424 : Cover.Tree Split :=
  .cert (certificate3507)

theorem tree424_ok : checkTree (spec 29 35) [] tree424 = true := by
  tree_decide

/-- The cell tree of the base case 425, words [29, 36] (5 terms). -/
noncomputable def tree425 : Cover.Tree Split :=
  .cert (certificate3508)

theorem tree425_ok : checkTree (spec 29 36) [] tree425 = true := by
  tree_decide

/-- The cell tree of the base case 426, words [29, 37] (5 terms). -/
noncomputable def tree426 : Cover.Tree Split :=
  .cert (certificate3509)

theorem tree426_ok : checkTree (spec 29 37) [] tree426 = true := by
  tree_decide

/-- The cell tree of the base case 427, words [29, 39] (6 terms). -/
noncomputable def tree427 : Cover.Tree Split :=
  .cert (certificate3510)

theorem tree427_ok : checkTree (spec 29 39) [] tree427 = true := by
  tree_decide

/-- The cell tree of the base case 428, words [29, 40] (6 terms). -/
noncomputable def tree428 : Cover.Tree Split :=
  .cert (certificate3511)

theorem tree428_ok : checkTree (spec 29 40) [] tree428 = true := by
  tree_decide

/-- The cell tree of the base case 429, words [29, 41] (197 terms). -/
noncomputable def tree429 : Cover.Tree Split :=
  .cert (certificate3512)

theorem tree429_ok : checkTree (spec 29 41) [] tree429 = true := by
  tree_decide

/-- The cell tree of the base case 430, words [30, 31] (86 terms). -/
noncomputable def tree430 : Cover.Tree Split :=
  .cert (certificate3513)

theorem tree430_ok : checkTree (spec 30 31) [] tree430 = true := by
  tree_decide

/-- The cell tree of the base case 431, words [30, 33] (25 terms). -/
noncomputable def tree431 : Cover.Tree Split :=
  .cert (certificate3514)

theorem tree431_ok : checkTree (spec 30 33) [] tree431 = true := by
  tree_decide

/-- The cell tree of the base case 432, words [30, 35] (5 terms). -/
noncomputable def tree432 : Cover.Tree Split :=
  .cert (certificate3515)

theorem tree432_ok : checkTree (spec 30 35) [] tree432 = true := by
  tree_decide

/-- The cell tree of the base case 433, words [30, 37] (5 terms). -/
noncomputable def tree433 : Cover.Tree Split :=
  .cert (certificate3516)

theorem tree433_ok : checkTree (spec 30 37) [] tree433 = true := by
  tree_decide

/-- The cell tree of the base case 434, words [30, 39] (59 terms). -/
noncomputable def tree434 : Cover.Tree Split :=
  .cert (certificate3517)

theorem tree434_ok : checkTree (spec 30 39) [] tree434 = true := by
  tree_decide

/-- The cell tree of the base case 435, words [30, 41] (25 terms). -/
noncomputable def tree435 : Cover.Tree Split :=
  .cert (certificate3518)

theorem tree435_ok : checkTree (spec 30 41) [] tree435 = true := by
  tree_decide

/-- The cell tree of the base case 436, words [31, 32] (3 terms). -/
noncomputable def tree436 : Cover.Tree Split :=
  .cert (certificate3519)

theorem tree436_ok : checkTree (spec 31 32) [] tree436 = true := by
  tree_decide

/-- The cell tree of the base case 437, words [31, 33] (3 terms). -/
noncomputable def tree437 : Cover.Tree Split :=
  .cert (certificate3520)

theorem tree437_ok : checkTree (spec 31 33) [] tree437 = true := by
  tree_decide

/-- The cell tree of the base case 438, words [32, 35] (5 terms). -/
noncomputable def tree438 : Cover.Tree Split :=
  .cert (certificate3521)

theorem tree438_ok : checkTree (spec 32 35) [] tree438 = true := by
  tree_decide

/-- The cell tree of the base case 439, words [32, 39] (6 terms). -/
noncomputable def tree439 : Cover.Tree Split :=
  .cert (certificate3522)

theorem tree439_ok : checkTree (spec 32 39) [] tree439 = true := by
  tree_decide

/-- The cell tree of the base case 440, words [33, 35] (5 terms). -/
noncomputable def tree440 : Cover.Tree Split :=
  .cert (certificate3523)

theorem tree440_ok : checkTree (spec 33 35) [] tree440 = true := by
  tree_decide

/-- The cell tree of the base case 441, words [33, 39] (12 terms). -/
noncomputable def tree441 : Cover.Tree Split :=
  .cert (certificate3524)

theorem tree441_ok : checkTree (spec 33 39) [] tree441 = true := by
  tree_decide

/-- The cell tree of the base case 442, words [34, 3] (201 terms). -/
noncomputable def tree442 : Cover.Tree Split :=
  .cert (certificate3525)

theorem tree442_ok : checkTree (spec 34 3) [] tree442 = true := by
  tree_decide

/-- The cell tree of the base case 443, words [34, 4] (3 terms). -/
noncomputable def tree443 : Cover.Tree Split :=
  .cert (certificate3526)

theorem tree443_ok : checkTree (spec 34 4) [] tree443 = true := by
  tree_decide

/-- The cell tree of the base case 444, words [34, 6] (185 terms). -/
noncomputable def tree444 : Cover.Tree Split :=
  .cert (certificate3527)

theorem tree444_ok : checkTree (spec 34 6) [] tree444 = true := by
  tree_decide

/-- The cell tree of the base case 445, words [34, 7] (3 terms). -/
noncomputable def tree445 : Cover.Tree Split :=
  .cert (certificate3528)

theorem tree445_ok : checkTree (spec 34 7) [] tree445 = true := by
  tree_decide

/-- The base cases of chunk 13 with their trees. -/
noncomputable def chunk13 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((25, 40), tree398),
    ((25, 41), tree399),
    ((26, 32), tree400),
    ((26, 33), tree401),
    ((26, 36), tree402),
    ((26, 37), tree403),
    ((26, 40), tree404),
    ((26, 41), tree405),
    ((27, 31), tree406),
    ((27, 32), tree407),
    ((27, 33), tree408),
    ((27, 35), tree409),
    ((27, 36), tree410),
    ((27, 37), tree411),
    ((27, 39), tree412),
    ((27, 40), tree413),
    ((27, 41), tree414),
    ((28, 32), tree415),
    ((28, 33), tree416),
    ((28, 36), tree417),
    ((28, 37), tree418),
    ((28, 40), tree419),
    ((28, 41), tree420),
    ((29, 31), tree421),
    ((29, 32), tree422),
    ((29, 33), tree423),
    ((29, 35), tree424),
    ((29, 36), tree425),
    ((29, 37), tree426),
    ((29, 39), tree427),
    ((29, 40), tree428),
    ((29, 41), tree429),
    ((30, 31), tree430),
    ((30, 33), tree431),
    ((30, 35), tree432),
    ((30, 37), tree433),
    ((30, 39), tree434),
    ((30, 41), tree435),
    ((31, 32), tree436),
    ((31, 33), tree437),
    ((32, 35), tree438),
    ((32, 39), tree439),
    ((33, 35), tree440),
    ((33, 39), tree441),
    ((34, 3), tree442),
    ((34, 4), tree443),
    ((34, 6), tree444),
    ((34, 7), tree445)]

theorem chunk13_ok : ∀ x ∈ chunk13, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk13, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree398_ok, tree399_ok, tree400_ok, tree401_ok, tree402_ok, tree403_ok, tree404_ok,
      tree405_ok, tree406_ok, tree407_ok, tree408_ok, tree409_ok, tree410_ok, tree411_ok,
      tree412_ok, tree413_ok, tree414_ok, tree415_ok, tree416_ok, tree417_ok, tree418_ok,
      tree419_ok, tree420_ok, tree421_ok, tree422_ok, tree423_ok, tree424_ok, tree425_ok,
      tree426_ok, tree427_ok, tree428_ok, tree429_ok, tree430_ok, tree431_ok, tree432_ok,
      tree433_ok, tree434_ok, tree435_ok, tree436_ok, tree437_ok, tree438_ok, tree439_ok,
      tree440_ok, tree441_ok, tree442_ok, tree443_ok, tree444_ok, tree445_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
