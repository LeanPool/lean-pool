/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks

/-! Check the graph relabelings and weight data used by the degree transfer identities. -/

@[expose] public section
namespace EN.Certificate.DegreeTransfer.R001

/-- The checked relabeling at position 0320 in the degree transfer data. -/
noncomputable def r0320 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0321 in the degree transfer data. -/
noncomputable def r0321 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0322 in the degree transfer data. -/
noncomputable def r0322 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0323 in the degree transfer data. -/
noncomputable def r0323 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0324 in the degree transfer data. -/
noncomputable def r0324 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0325 in the degree transfer data. -/
noncomputable def r0325 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0326 in the degree transfer data. -/
noncomputable def r0326 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0327 in the degree transfer data. -/
noncomputable def r0327 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0328 in the degree transfer data. -/
noncomputable def r0328 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0329 in the degree transfer data. -/
noncomputable def r0329 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0330 in the degree transfer data. -/
noncomputable def r0330 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0331 in the degree transfer data. -/
noncomputable def r0331 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0332 in the degree transfer data. -/
noncomputable def r0332 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0333 in the degree transfer data. -/
noncomputable def r0333 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0334 in the degree transfer data. -/
noncomputable def r0334 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0335 in the degree transfer data. -/
noncomputable def r0335 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0336 in the degree transfer data. -/
noncomputable def r0336 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0337 in the degree transfer data. -/
noncomputable def r0337 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0338 in the degree transfer data. -/
noncomputable def r0338 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0339 in the degree transfer data. -/
noncomputable def r0339 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0340 in the degree transfer data. -/
noncomputable def r0340 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0341 in the degree transfer data. -/
noncomputable def r0341 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0342 in the degree transfer data. -/
noncomputable def r0342 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0343 in the degree transfer data. -/
noncomputable def r0343 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0344 in the degree transfer data. -/
noncomputable def r0344 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0345 in the degree transfer data. -/
noncomputable def r0345 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0346 in the degree transfer data. -/
noncomputable def r0346 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0347 in the degree transfer data. -/
noncomputable def r0347 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0348 in the degree transfer data. -/
noncomputable def r0348 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0349 in the degree transfer data. -/
noncomputable def r0349 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0350 in the degree transfer data. -/
noncomputable def r0350 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0351 in the degree transfer data. -/
noncomputable def r0351 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0352 in the degree transfer data. -/
noncomputable def r0352 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0353 in the degree transfer data. -/
noncomputable def r0353 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0354 in the degree transfer data. -/
noncomputable def r0354 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0355 in the degree transfer data. -/
noncomputable def r0355 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0356 in the degree transfer data. -/
noncomputable def r0356 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0357 in the degree transfer data. -/
noncomputable def r0357 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0358 in the degree transfer data. -/
noncomputable def r0358 : CheckedMaskMove where
  level := 5
  source := 18655
  destination := 2551
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0359 in the degree transfer data. -/
noncomputable def r0359 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0360 in the degree transfer data. -/
noncomputable def r0360 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0361 in the degree transfer data. -/
noncomputable def r0361 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0362 in the degree transfer data. -/
noncomputable def r0362 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0363 in the degree transfer data. -/
noncomputable def r0363 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0364 in the degree transfer data. -/
noncomputable def r0364 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0365 in the degree transfer data. -/
noncomputable def r0365 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0366 in the degree transfer data. -/
noncomputable def r0366 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0367 in the degree transfer data. -/
noncomputable def r0367 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0368 in the degree transfer data. -/
noncomputable def r0368 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0369 in the degree transfer data. -/
noncomputable def r0369 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0370 in the degree transfer data. -/
noncomputable def r0370 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0371 in the degree transfer data. -/
noncomputable def r0371 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0372 in the degree transfer data. -/
noncomputable def r0372 : CheckedMaskMove where
  level := 5
  source := 133343
  destination := 2551
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0373 in the degree transfer data. -/
noncomputable def r0373 : CheckedMaskMove where
  level := 5
  source := 1181919
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0374 in the degree transfer data. -/
noncomputable def r0374 : CheckedMaskMove where
  level := 5
  source := 1050847
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0375 in the degree transfer data. -/
noncomputable def r0375 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0376 in the degree transfer data. -/
noncomputable def r0376 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0377 in the degree transfer data. -/
noncomputable def r0377 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0378 in the degree transfer data. -/
noncomputable def r0378 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0379 in the degree transfer data. -/
noncomputable def r0379 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0380 in the degree transfer data. -/
noncomputable def r0380 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0381 in the degree transfer data. -/
noncomputable def r0381 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0382 in the degree transfer data. -/
noncomputable def r0382 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0383 in the degree transfer data. -/
noncomputable def r0383 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0384 in the degree transfer data. -/
noncomputable def r0384 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0385 in the degree transfer data. -/
noncomputable def r0385 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0386 in the degree transfer data. -/
noncomputable def r0386 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0387 in the degree transfer data. -/
noncomputable def r0387 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0388 in the degree transfer data. -/
noncomputable def r0388 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0389 in the degree transfer data. -/
noncomputable def r0389 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0390 in the degree transfer data. -/
noncomputable def r0390 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0391 in the degree transfer data. -/
noncomputable def r0391 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0392 in the degree transfer data. -/
noncomputable def r0392 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0393 in the degree transfer data. -/
noncomputable def r0393 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0394 in the degree transfer data. -/
noncomputable def r0394 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0395 in the degree transfer data. -/
noncomputable def r0395 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0396 in the degree transfer data. -/
noncomputable def r0396 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0397 in the degree transfer data. -/
noncomputable def r0397 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0398 in the degree transfer data. -/
noncomputable def r0398 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0399 in the degree transfer data. -/
noncomputable def r0399 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0400 in the degree transfer data. -/
noncomputable def r0400 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0401 in the degree transfer data. -/
noncomputable def r0401 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0402 in the degree transfer data. -/
noncomputable def r0402 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0403 in the degree transfer data. -/
noncomputable def r0403 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0404 in the degree transfer data. -/
noncomputable def r0404 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0405 in the degree transfer data. -/
noncomputable def r0405 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0406 in the degree transfer data. -/
noncomputable def r0406 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0407 in the degree transfer data. -/
noncomputable def r0407 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0408 in the degree transfer data. -/
noncomputable def r0408 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0409 in the degree transfer data. -/
noncomputable def r0409 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0410 in the degree transfer data. -/
noncomputable def r0410 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0411 in the degree transfer data. -/
noncomputable def r0411 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0412 in the degree transfer data. -/
noncomputable def r0412 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0413 in the degree transfer data. -/
noncomputable def r0413 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0414 in the degree transfer data. -/
noncomputable def r0414 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0415 in the degree transfer data. -/
noncomputable def r0415 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0416 in the degree transfer data. -/
noncomputable def r0416 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0417 in the degree transfer data. -/
noncomputable def r0417 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0418 in the degree transfer data. -/
noncomputable def r0418 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0419 in the degree transfer data. -/
noncomputable def r0419 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0420 in the degree transfer data. -/
noncomputable def r0420 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0421 in the degree transfer data. -/
noncomputable def r0421 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0422 in the degree transfer data. -/
noncomputable def r0422 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0423 in the degree transfer data. -/
noncomputable def r0423 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0424 in the degree transfer data. -/
noncomputable def r0424 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0425 in the degree transfer data. -/
noncomputable def r0425 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0426 in the degree transfer data. -/
noncomputable def r0426 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0427 in the degree transfer data. -/
noncomputable def r0427 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0428 in the degree transfer data. -/
noncomputable def r0428 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0429 in the degree transfer data. -/
noncomputable def r0429 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0430 in the degree transfer data. -/
noncomputable def r0430 : CheckedMaskMove where
  level := 5
  source := 18707
  destination := 2417
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0431 in the degree transfer data. -/
noncomputable def r0431 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0432 in the degree transfer data. -/
noncomputable def r0432 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0433 in the degree transfer data. -/
noncomputable def r0433 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0434 in the degree transfer data. -/
noncomputable def r0434 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0435 in the degree transfer data. -/
noncomputable def r0435 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0436 in the degree transfer data. -/
noncomputable def r0436 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0437 in the degree transfer data. -/
noncomputable def r0437 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0438 in the degree transfer data. -/
noncomputable def r0438 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0439 in the degree transfer data. -/
noncomputable def r0439 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0440 in the degree transfer data. -/
noncomputable def r0440 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0441 in the degree transfer data. -/
noncomputable def r0441 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0442 in the degree transfer data. -/
noncomputable def r0442 : CheckedMaskMove where
  level := 5
  source := 526611
  destination := 2858
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0443 in the degree transfer data. -/
noncomputable def r0443 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0444 in the degree transfer data. -/
noncomputable def r0444 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0445 in the degree transfer data. -/
noncomputable def r0445 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0446 in the degree transfer data. -/
noncomputable def r0446 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0447 in the degree transfer data. -/
noncomputable def r0447 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0448 in the degree transfer data. -/
noncomputable def r0448 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 2, 4, 6, 1, 5], #[1, 5, 2, 0, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0449 in the degree transfer data. -/
noncomputable def r0449 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0450 in the degree transfer data. -/
noncomputable def r0450 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0451 in the degree transfer data. -/
noncomputable def r0451 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0452 in the degree transfer data. -/
noncomputable def r0452 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0453 in the degree transfer data. -/
noncomputable def r0453 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0454 in the degree transfer data. -/
noncomputable def r0454 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0455 in the degree transfer data. -/
noncomputable def r0455 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0456 in the degree transfer data. -/
noncomputable def r0456 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0457 in the degree transfer data. -/
noncomputable def r0457 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0458 in the degree transfer data. -/
noncomputable def r0458 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0459 in the degree transfer data. -/
noncomputable def r0459 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0460 in the degree transfer data. -/
noncomputable def r0460 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0461 in the degree transfer data. -/
noncomputable def r0461 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0462 in the degree transfer data. -/
noncomputable def r0462 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0463 in the degree transfer data. -/
noncomputable def r0463 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0464 in the degree transfer data. -/
noncomputable def r0464 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[1, 3, 0, 6, 2, 5, 4], #[2, 0, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0465 in the degree transfer data. -/
noncomputable def r0465 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0466 in the degree transfer data. -/
noncomputable def r0466 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0467 in the degree transfer data. -/
noncomputable def r0467 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0468 in the degree transfer data. -/
noncomputable def r0468 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0469 in the degree transfer data. -/
noncomputable def r0469 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0470 in the degree transfer data. -/
noncomputable def r0470 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0471 in the degree transfer data. -/
noncomputable def r0471 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0472 in the degree transfer data. -/
noncomputable def r0472 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0473 in the degree transfer data. -/
noncomputable def r0473 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0474 in the degree transfer data. -/
noncomputable def r0474 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0475 in the degree transfer data. -/
noncomputable def r0475 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0476 in the degree transfer data. -/
noncomputable def r0476 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0477 in the degree transfer data. -/
noncomputable def r0477 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0478 in the degree transfer data. -/
noncomputable def r0478 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0479 in the degree transfer data. -/
noncomputable def r0479 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0480 in the degree transfer data. -/
noncomputable def r0480 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0481 in the degree transfer data. -/
noncomputable def r0481 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0482 in the degree transfer data. -/
noncomputable def r0482 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0483 in the degree transfer data. -/
noncomputable def r0483 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0484 in the degree transfer data. -/
noncomputable def r0484 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0485 in the degree transfer data. -/
noncomputable def r0485 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0486 in the degree transfer data. -/
noncomputable def r0486 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0487 in the degree transfer data. -/
noncomputable def r0487 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0488 in the degree transfer data. -/
noncomputable def r0488 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0489 in the degree transfer data. -/
noncomputable def r0489 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0490 in the degree transfer data. -/
noncomputable def r0490 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0491 in the degree transfer data. -/
noncomputable def r0491 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0492 in the degree transfer data. -/
noncomputable def r0492 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0493 in the degree transfer data. -/
noncomputable def r0493 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0494 in the degree transfer data. -/
noncomputable def r0494 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0495 in the degree transfer data. -/
noncomputable def r0495 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0496 in the degree transfer data. -/
noncomputable def r0496 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0497 in the degree transfer data. -/
noncomputable def r0497 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0498 in the degree transfer data. -/
noncomputable def r0498 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0499 in the degree transfer data. -/
noncomputable def r0499 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0500 in the degree transfer data. -/
noncomputable def r0500 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0501 in the degree transfer data. -/
noncomputable def r0501 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0502 in the degree transfer data. -/
noncomputable def r0502 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0503 in the degree transfer data. -/
noncomputable def r0503 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0504 in the degree transfer data. -/
noncomputable def r0504 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0505 in the degree transfer data. -/
noncomputable def r0505 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0506 in the degree transfer data. -/
noncomputable def r0506 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0507 in the degree transfer data. -/
noncomputable def r0507 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0508 in the degree transfer data. -/
noncomputable def r0508 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0509 in the degree transfer data. -/
noncomputable def r0509 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0510 in the degree transfer data. -/
noncomputable def r0510 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0511 in the degree transfer data. -/
noncomputable def r0511 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0512 in the degree transfer data. -/
noncomputable def r0512 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0513 in the degree transfer data. -/
noncomputable def r0513 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0514 in the degree transfer data. -/
noncomputable def r0514 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0515 in the degree transfer data. -/
noncomputable def r0515 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0516 in the degree transfer data. -/
noncomputable def r0516 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0517 in the degree transfer data. -/
noncomputable def r0517 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0518 in the degree transfer data. -/
noncomputable def r0518 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0519 in the degree transfer data. -/
noncomputable def r0519 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0520 in the degree transfer data. -/
noncomputable def r0520 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0521 in the degree transfer data. -/
noncomputable def r0521 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0522 in the degree transfer data. -/
noncomputable def r0522 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0523 in the degree transfer data. -/
noncomputable def r0523 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0524 in the degree transfer data. -/
noncomputable def r0524 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0525 in the degree transfer data. -/
noncomputable def r0525 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0526 in the degree transfer data. -/
noncomputable def r0526 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0527 in the degree transfer data. -/
noncomputable def r0527 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0528 in the degree transfer data. -/
noncomputable def r0528 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0529 in the degree transfer data. -/
noncomputable def r0529 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0530 in the degree transfer data. -/
noncomputable def r0530 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0531 in the degree transfer data. -/
noncomputable def r0531 : CheckedMaskMove where
  level := 5
  source := 133399
  destination := 2859
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0532 in the degree transfer data. -/
noncomputable def r0532 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0533 in the degree transfer data. -/
noncomputable def r0533 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0534 in the degree transfer data. -/
noncomputable def r0534 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0535 in the degree transfer data. -/
noncomputable def r0535 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0536 in the degree transfer data. -/
noncomputable def r0536 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0537 in the degree transfer data. -/
noncomputable def r0537 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0538 in the degree transfer data. -/
noncomputable def r0538 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0539 in the degree transfer data. -/
noncomputable def r0539 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0540 in the degree transfer data. -/
noncomputable def r0540 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0541 in the degree transfer data. -/
noncomputable def r0541 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0542 in the degree transfer data. -/
noncomputable def r0542 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0543 in the degree transfer data. -/
noncomputable def r0543 : CheckedMaskMove where
  level := 5
  source := 2367
  destination := 2367
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0544 in the degree transfer data. -/
noncomputable def r0544 : CheckedMaskMove where
  level := 5
  source := 3391
  destination := 2879
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0545 in the degree transfer data. -/
noncomputable def r0545 : CheckedMaskMove where
  level := 5
  source := 18751
  destination := 2879
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0546 in the degree transfer data. -/
noncomputable def r0546 : CheckedMaskMove where
  level := 5
  source := 19775
  destination := 6847
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0547 in the degree transfer data. -/
noncomputable def r0547 : CheckedMaskMove where
  level := 5
  source := 133439
  destination := 2879
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0548 in the degree transfer data. -/
noncomputable def r0548 : CheckedMaskMove where
  level := 5
  source := 134463
  destination := 6847
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0549 in the degree transfer data. -/
noncomputable def r0549 : CheckedMaskMove where
  level := 5
  source := 149823
  destination := 39487
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0550 in the degree transfer data. -/
noncomputable def r0550 : CheckedMaskMove where
  level := 5
  source := 150847
  destination := 39551
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0551 in the degree transfer data. -/
noncomputable def r0551 : CheckedMaskMove where
  level := 5
  source := 526655
  destination := 2879
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0552 in the degree transfer data. -/
noncomputable def r0552 : CheckedMaskMove where
  level := 5
  source := 527679
  destination := 39487
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0553 in the degree transfer data. -/
noncomputable def r0553 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0554 in the degree transfer data. -/
noncomputable def r0554 : CheckedMaskMove where
  level := 5
  source := 544063
  destination := 39551
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0555 in the degree transfer data. -/
noncomputable def r0555 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0556 in the degree transfer data. -/
noncomputable def r0556 : CheckedMaskMove where
  level := 5
  source := 658751
  destination := 39551
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0557 in the degree transfer data. -/
noncomputable def r0557 : CheckedMaskMove where
  level := 5
  source := 674111
  destination := 39551
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0558 in the degree transfer data. -/
noncomputable def r0558 : CheckedMaskMove where
  level := 5
  source := 675135
  destination := 41983
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0559 in the degree transfer data. -/
noncomputable def r0559 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0560 in the degree transfer data. -/
noncomputable def r0560 : CheckedMaskMove where
  level := 5
  source := 1051967
  destination := 42111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0561 in the degree transfer data. -/
noncomputable def r0561 : CheckedMaskMove where
  level := 5
  source := 1067327
  destination := 42111
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0562 in the degree transfer data. -/
noncomputable def r0562 : CheckedMaskMove where
  level := 5
  source := 1068351
  destination := 42239
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0563 in the degree transfer data. -/
noncomputable def r0563 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0564 in the degree transfer data. -/
noncomputable def r0564 : CheckedMaskMove where
  level := 5
  source := 1183039
  destination := 42239
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0565 in the degree transfer data. -/
noncomputable def r0565 : CheckedMaskMove where
  level := 5
  source := 1198399
  destination := 42431
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0566 in the degree transfer data. -/
noncomputable def r0566 : CheckedMaskMove where
  level := 5
  source := 1199423
  destination := 42495
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0567 in the degree transfer data. -/
noncomputable def r0567 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0568 in the degree transfer data. -/
noncomputable def r0568 : CheckedMaskMove where
  level := 5
  source := 1576255
  destination := 42431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0569 in the degree transfer data. -/
noncomputable def r0569 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0570 in the degree transfer data. -/
noncomputable def r0570 : CheckedMaskMove where
  level := 5
  source := 1592639
  destination := 42495
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0571 in the degree transfer data. -/
noncomputable def r0571 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0572 in the degree transfer data. -/
noncomputable def r0572 : CheckedMaskMove where
  level := 5
  source := 1707327
  destination := 42495
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0573 in the degree transfer data. -/
noncomputable def r0573 : CheckedMaskMove where
  level := 5
  source := 1722687
  destination := 42495
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0574 in the degree transfer data. -/
noncomputable def r0574 : CheckedMaskMove where
  level := 5
  source := 1723711
  destination := 43007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0575 in the degree transfer data. -/
noncomputable def r0575 : CheckedMaskMove where
  level := 5
  source := 3359
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0576 in the degree transfer data. -/
noncomputable def r0576 : CheckedMaskMove where
  level := 5
  source := 19743
  destination := 6843
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0577 in the degree transfer data. -/
noncomputable def r0577 : CheckedMaskMove where
  level := 5
  source := 134431
  destination := 6843
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0578 in the degree transfer data. -/
noncomputable def r0578 : CheckedMaskMove where
  level := 5
  source := 150815
  destination := 39549
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0579 in the degree transfer data. -/
noncomputable def r0579 : CheckedMaskMove where
  level := 5
  source := 527647
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0580 in the degree transfer data. -/
noncomputable def r0580 : CheckedMaskMove where
  level := 5
  source := 544031
  destination := 39549
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0581 in the degree transfer data. -/
noncomputable def r0581 : CheckedMaskMove where
  level := 5
  source := 658719
  destination := 39549
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0582 in the degree transfer data. -/
noncomputable def r0582 : CheckedMaskMove where
  level := 5
  source := 675103
  destination := 41982
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0583 in the degree transfer data. -/
noncomputable def r0583 : CheckedMaskMove where
  level := 5
  source := 1051935
  destination := 42109
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0584 in the degree transfer data. -/
noncomputable def r0584 : CheckedMaskMove where
  level := 5
  source := 1068319
  destination := 42238
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0585 in the degree transfer data. -/
noncomputable def r0585 : CheckedMaskMove where
  level := 5
  source := 1183007
  destination := 42238
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0586 in the degree transfer data. -/
noncomputable def r0586 : CheckedMaskMove where
  level := 5
  source := 1199391
  destination := 42494
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0587 in the degree transfer data. -/
noncomputable def r0587 : CheckedMaskMove where
  level := 5
  source := 1576223
  destination := 42430
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0588 in the degree transfer data. -/
noncomputable def r0588 : CheckedMaskMove where
  level := 5
  source := 1592607
  destination := 42494
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0589 in the degree transfer data. -/
noncomputable def r0589 : CheckedMaskMove where
  level := 5
  source := 1707295
  destination := 42494
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0590 in the degree transfer data. -/
noncomputable def r0590 : CheckedMaskMove where
  level := 5
  source := 1723679
  destination := 43006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0591 in the degree transfer data. -/
noncomputable def r0591 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0592 in the degree transfer data. -/
noncomputable def r0592 : CheckedMaskMove where
  level := 5
  source := 18719
  destination := 2863
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0593 in the degree transfer data. -/
noncomputable def r0593 : CheckedMaskMove where
  level := 5
  source := 149791
  destination := 39479
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0594 in the degree transfer data. -/
noncomputable def r0594 : CheckedMaskMove where
  level := 5
  source := 543007
  destination := 6843
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0595 in the degree transfer data. -/
noncomputable def r0595 : CheckedMaskMove where
  level := 5
  source := 674079
  destination := 39549
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0596 in the degree transfer data. -/
noncomputable def r0596 : CheckedMaskMove where
  level := 5
  source := 1067295
  destination := 42109
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0597 in the degree transfer data. -/
noncomputable def r0597 : CheckedMaskMove where
  level := 5
  source := 1198367
  destination := 42430
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0598 in the degree transfer data. -/
noncomputable def r0598 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0599 in the degree transfer data. -/
noncomputable def r0599 : CheckedMaskMove where
  level := 5
  source := 1722655
  destination := 42494
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0600 in the degree transfer data. -/
noncomputable def r0600 : CheckedMaskMove where
  level := 5
  source := 526623
  destination := 2863
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0601 in the degree transfer data. -/
noncomputable def r0601 : CheckedMaskMove where
  level := 5
  source := 657695
  destination := 6843
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0602 in the degree transfer data. -/
noncomputable def r0602 : CheckedMaskMove where
  level := 5
  source := 1575199
  destination := 42109
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0603 in the degree transfer data. -/
noncomputable def r0603 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0604 in the degree transfer data. -/
noncomputable def r0604 : CheckedMaskMove where
  level := 5
  source := 1050911
  destination := 41953
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0605 in the degree transfer data. -/
noncomputable def r0605 : CheckedMaskMove where
  level := 5
  source := 1181983
  destination := 42109
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0606 in the degree transfer data. -/
noncomputable def r0606 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0607 in the degree transfer data. -/
noncomputable def r0607 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0608 in the degree transfer data. -/
noncomputable def r0608 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0609 in the degree transfer data. -/
noncomputable def r0609 : CheckedMaskMove where
  level := 5
  source := 133407
  destination := 2863
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0610 in the degree transfer data. -/
noncomputable def r0610 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0611 in the degree transfer data. -/
noncomputable def r0611 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0612 in the degree transfer data. -/
noncomputable def r0612 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0613 in the degree transfer data. -/
noncomputable def r0613 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0614 in the degree transfer data. -/
noncomputable def r0614 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0615 in the degree transfer data. -/
noncomputable def r0615 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0616 in the degree transfer data. -/
noncomputable def r0616 : CheckedMaskMove where
  level := 5
  source := 543007
  destination := 6843
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0617 in the degree transfer data. -/
noncomputable def r0617 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0618 in the degree transfer data. -/
noncomputable def r0618 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0619 in the degree transfer data. -/
noncomputable def r0619 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0620 in the degree transfer data. -/
noncomputable def r0620 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0621 in the degree transfer data. -/
noncomputable def r0621 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0622 in the degree transfer data. -/
noncomputable def r0622 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0623 in the degree transfer data. -/
noncomputable def r0623 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0624 in the degree transfer data. -/
noncomputable def r0624 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0625 in the degree transfer data. -/
noncomputable def r0625 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0626 in the degree transfer data. -/
noncomputable def r0626 : CheckedMaskMove where
  level := 5
  source := 2419
  destination := 2419
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0627 in the degree transfer data. -/
noncomputable def r0627 : CheckedMaskMove where
  level := 5
  source := 3443
  destination := 2923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0628 in the degree transfer data. -/
noncomputable def r0628 : CheckedMaskMove where
  level := 5
  source := 18803
  destination := 2923
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0629 in the degree transfer data. -/
noncomputable def r0629 : CheckedMaskMove where
  level := 5
  source := 19827
  destination := 6887
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0630 in the degree transfer data. -/
noncomputable def r0630 : CheckedMaskMove where
  level := 5
  source := 133491
  destination := 6829
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0631 in the degree transfer data. -/
noncomputable def r0631 : CheckedMaskMove where
  level := 5
  source := 134515
  destination := 7085
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0632 in the degree transfer data. -/
noncomputable def r0632 : CheckedMaskMove where
  level := 5
  source := 149875
  destination := 39527
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0633 in the degree transfer data. -/
noncomputable def r0633 : CheckedMaskMove where
  level := 5
  source := 150899
  destination := 39655
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0634 in the degree transfer data. -/
noncomputable def r0634 : CheckedMaskMove where
  level := 5
  source := 526707
  destination := 6829
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0635 in the degree transfer data. -/
noncomputable def r0635 : CheckedMaskMove where
  level := 5
  source := 527731
  destination := 39527
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0636 in the degree transfer data. -/
noncomputable def r0636 : CheckedMaskMove where
  level := 5
  source := 543091
  destination := 7085
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0637 in the degree transfer data. -/
noncomputable def r0637 : CheckedMaskMove where
  level := 5
  source := 544115
  destination := 39655
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0638 in the degree transfer data. -/
noncomputable def r0638 : CheckedMaskMove where
  level := 5
  source := 657779
  destination := 43815
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 0639 in the degree transfer data. -/
noncomputable def r0639 : CheckedMaskMove where
  level := 5
  source := 658803
  destination := 43879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.DegreeTransfer.R001
