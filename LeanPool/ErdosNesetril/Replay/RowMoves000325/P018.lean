/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check pattern relabelings used in the degree rows for blocks 0 through 325. -/

@[expose] public section

/- ENReplay.RowMoves000325.P018 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 7200 in the degree row witness data. -/
noncomputable def m7200 : CheckedMaskMove where
  level := 4
  source := 5091
  destination := 703
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7201 in the degree row witness data. -/
noncomputable def m7201 : CheckedMaskMove where
  level := 4
  source := 5095
  destination := 767
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7202 in the degree row witness data. -/
noncomputable def m7202 : CheckedMaskMove where
  level := 4
  source := 5747
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7203 in the degree row witness data. -/
noncomputable def m7203 : CheckedMaskMove where
  level := 4
  source := 5751
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7204 in the degree row witness data. -/
noncomputable def m7204 : CheckedMaskMove where
  level := 4
  source := 9187
  destination := 703
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7205 in the degree row witness data. -/
noncomputable def m7205 : CheckedMaskMove where
  level := 4
  source := 9187
  destination := 703
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7206 in the degree row witness data. -/
noncomputable def m7206 : CheckedMaskMove where
  level := 4
  source := 9191
  destination := 767
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7207 in the degree row witness data. -/
noncomputable def m7207 : CheckedMaskMove where
  level := 4
  source := 9843
  destination := 1751
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7208 in the degree row witness data. -/
noncomputable def m7208 : CheckedMaskMove where
  level := 4
  source := 9843
  destination := 1751
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7209 in the degree row witness data. -/
noncomputable def m7209 : CheckedMaskMove where
  level := 4
  source := 9847
  destination := 1783
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7210 in the degree row witness data. -/
noncomputable def m7210 : CheckedMaskMove where
  level := 4
  source := 13223
  destination := 1022
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7211 in the degree row witness data. -/
noncomputable def m7211 : CheckedMaskMove where
  level := 4
  source := 13283
  destination := 959
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7212 in the degree row witness data. -/
noncomputable def m7212 : CheckedMaskMove where
  level := 4
  source := 13287
  destination := 1023
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7213 in the degree row witness data. -/
noncomputable def m7213 : CheckedMaskMove where
  level := 4
  source := 13879
  destination := 1915
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7214 in the degree row witness data. -/
noncomputable def m7214 : CheckedMaskMove where
  level := 4
  source := 13879
  destination := 1915
  witness := ⟨#[2, 4, 0, 1, 5, 3], #[2, 3, 0, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7215 in the degree row witness data. -/
noncomputable def m7215 : CheckedMaskMove where
  level := 4
  source := 13939
  destination := 1917
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7216 in the degree row witness data. -/
noncomputable def m7216 : CheckedMaskMove where
  level := 4
  source := 13943
  destination := 1919
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7217 in the degree row witness data. -/
noncomputable def m7217 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 3, 0, 2, 4], #[2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7218 in the degree row witness data. -/
noncomputable def m7218 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7219 in the degree row witness data. -/
noncomputable def m7219 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7220 in the degree row witness data. -/
noncomputable def m7220 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7221 in the degree row witness data. -/
noncomputable def m7221 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7222 in the degree row witness data. -/
noncomputable def m7222 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7223 in the degree row witness data. -/
noncomputable def m7223 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7224 in the degree row witness data. -/
noncomputable def m7224 : CheckedMaskMove where
  level := 4
  source := 999
  destination := 639
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7225 in the degree row witness data. -/
noncomputable def m7225 : CheckedMaskMove where
  level := 4
  source := 999
  destination := 639
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7226 in the degree row witness data. -/
noncomputable def m7226 : CheckedMaskMove where
  level := 4
  source := 999
  destination := 639
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7227 in the degree row witness data. -/
noncomputable def m7227 : CheckedMaskMove where
  level := 4
  source := 999
  destination := 639
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7228 in the degree row witness data. -/
noncomputable def m7228 : CheckedMaskMove where
  level := 4
  source := 999
  destination := 639
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7229 in the degree row witness data. -/
noncomputable def m7229 : CheckedMaskMove where
  level := 4
  source := 1139
  destination := 691
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7230 in the degree row witness data. -/
noncomputable def m7230 : CheckedMaskMove where
  level := 4
  source := 1655
  destination := 759
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7231 in the degree row witness data. -/
noncomputable def m7231 : CheckedMaskMove where
  level := 4
  source := 1655
  destination := 759
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7232 in the degree row witness data. -/
noncomputable def m7232 : CheckedMaskMove where
  level := 4
  source := 1655
  destination := 759
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7233 in the degree row witness data. -/
noncomputable def m7233 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7234 in the degree row witness data. -/
noncomputable def m7234 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7235 in the degree row witness data. -/
noncomputable def m7235 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7236 in the degree row witness data. -/
noncomputable def m7236 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7237 in the degree row witness data. -/
noncomputable def m7237 : CheckedMaskMove where
  level := 4
  source := 5095
  destination := 767
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7238 in the degree row witness data. -/
noncomputable def m7238 : CheckedMaskMove where
  level := 4
  source := 5751
  destination := 1783
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7239 in the degree row witness data. -/
noncomputable def m7239 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7240 in the degree row witness data. -/
noncomputable def m7240 : CheckedMaskMove where
  level := 4
  source := 9191
  destination := 767
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7241 in the degree row witness data. -/
noncomputable def m7241 : CheckedMaskMove where
  level := 4
  source := 9847
  destination := 1783
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7242 in the degree row witness data. -/
noncomputable def m7242 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7243 in the degree row witness data. -/
noncomputable def m7243 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7244 in the degree row witness data. -/
noncomputable def m7244 : CheckedMaskMove where
  level := 4
  source := 13287
  destination := 1023
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7245 in the degree row witness data. -/
noncomputable def m7245 : CheckedMaskMove where
  level := 4
  source := 13287
  destination := 1023
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7246 in the degree row witness data. -/
noncomputable def m7246 : CheckedMaskMove where
  level := 4
  source := 13287
  destination := 1023
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7247 in the degree row witness data. -/
noncomputable def m7247 : CheckedMaskMove where
  level := 4
  source := 13943
  destination := 1919
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7248 in the degree row witness data. -/
noncomputable def m7248 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7249 in the degree row witness data. -/
noncomputable def m7249 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7250 in the degree row witness data. -/
noncomputable def m7250 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7251 in the degree row witness data. -/
noncomputable def m7251 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7252 in the degree row witness data. -/
noncomputable def m7252 : CheckedMaskMove where
  level := 5
  source := 747
  destination := 499
  witness := ⟨#[1, 0, 2, 6, 3, 5, 4], #[1, 0, 2, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7253 in the degree row witness data. -/
noncomputable def m7253 : CheckedMaskMove where
  level := 5
  source := 1739
  destination := 251
  witness := ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7254 in the degree row witness data. -/
noncomputable def m7254 : CheckedMaskMove where
  level := 5
  source := 1739
  destination := 251
  witness := ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7255 in the degree row witness data. -/
noncomputable def m7255 : CheckedMaskMove where
  level := 5
  source := 8427
  destination := 2419
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7256 in the degree row witness data. -/
noncomputable def m7256 : CheckedMaskMove where
  level := 5
  source := 8427
  destination := 2419
  witness := ⟨#[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7257 in the degree row witness data. -/
noncomputable def m7257 : CheckedMaskMove where
  level := 5
  source := 8427
  destination := 2419
  witness := ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7258 in the degree row witness data. -/
noncomputable def m7258 : CheckedMaskMove where
  level := 5
  source := 66283
  destination := 2553
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7259 in the degree row witness data. -/
noncomputable def m7259 : CheckedMaskMove where
  level := 5
  source := 67275
  destination := 2863
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7260 in the degree row witness data. -/
noncomputable def m7260 : CheckedMaskMove where
  level := 5
  source := 67275
  destination := 2863
  witness := ⟨#[1, 0, 4, 3, 5, 2, 6], #[1, 0, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7261 in the degree row witness data. -/
noncomputable def m7261 : CheckedMaskMove where
  level := 5
  source := 73963
  destination := 6581
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7262 in the degree row witness data. -/
noncomputable def m7262 : CheckedMaskMove where
  level := 5
  source := 73963
  destination := 6581
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7263 in the degree row witness data. -/
noncomputable def m7263 : CheckedMaskMove where
  level := 5
  source := 73963
  destination := 6581
  witness := ⟨#[0, 3, 1, 2, 5, 4, 6], #[0, 2, 3, 1, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7264 in the degree row witness data. -/
noncomputable def m7264 : CheckedMaskMove where
  level := 5
  source := 132811
  destination := 2863
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7265 in the degree row witness data. -/
noncomputable def m7265 : CheckedMaskMove where
  level := 5
  source := 139499
  destination := 6829
  witness := ⟨#[0, 3, 1, 2, 6, 5, 4], #[0, 2, 3, 1, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7266 in the degree row witness data. -/
noncomputable def m7266 : CheckedMaskMove where
  level := 5
  source := 198347
  destination := 7153
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7267 in the degree row witness data. -/
noncomputable def m7267 : CheckedMaskMove where
  level := 5
  source := 205035
  destination := 7094
  witness := ⟨#[0, 3, 2, 1, 6, 4, 5], #[0, 3, 2, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7268 in the degree row witness data. -/
noncomputable def m7268 : CheckedMaskMove where
  level := 5
  source := 263883
  destination := 2429
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7269 in the degree row witness data. -/
noncomputable def m7269 : CheckedMaskMove where
  level := 5
  source := 270571
  destination := 6829
  witness := ⟨#[0, 1, 3, 5, 4, 2, 6], #[0, 1, 5, 2, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7270 in the degree row witness data. -/
noncomputable def m7270 : CheckedMaskMove where
  level := 5
  source := 329419
  destination := 6843
  witness := ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7271 in the degree row witness data. -/
noncomputable def m7271 : CheckedMaskMove where
  level := 5
  source := 329419
  destination := 6843
  witness := ⟨#[2, 0, 4, 5, 3, 1, 6], #[1, 5, 0, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7272 in the degree row witness data. -/
noncomputable def m7272 : CheckedMaskMove where
  level := 5
  source := 336107
  destination := 7094
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7273 in the degree row witness data. -/
noncomputable def m7273 : CheckedMaskMove where
  level := 5
  source := 393963
  destination := 42233
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7274 in the degree row witness data. -/
noncomputable def m7274 : CheckedMaskMove where
  level := 5
  source := 394955
  destination := 42109
  witness := ⟨#[1, 0, 6, 3, 2, 5, 4], #[1, 0, 4, 3, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7275 in the degree row witness data. -/
noncomputable def m7275 : CheckedMaskMove where
  level := 5
  source := 401643
  destination := 44348
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7276 in the degree row witness data. -/
noncomputable def m7276 : CheckedMaskMove where
  level := 5
  source := 401643
  destination := 44348
  witness := ⟨#[0, 4, 3, 1, 5, 2, 6], #[0, 3, 5, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7277 in the degree row witness data. -/
noncomputable def m7277 : CheckedMaskMove where
  level := 5
  source := 460491
  destination := 44343
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7278 in the degree row witness data. -/
noncomputable def m7278 : CheckedMaskMove where
  level := 5
  source := 467179
  destination := 44412
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7279 in the degree row witness data. -/
noncomputable def m7279 : CheckedMaskMove where
  level := 5
  source := 467179
  destination := 44412
  witness := ⟨#[0, 4, 3, 1, 5, 2, 6], #[0, 3, 5, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7280 in the degree row witness data. -/
noncomputable def m7280 : CheckedMaskMove where
  level := 5
  source := 525035
  destination := 2553
  witness := ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7281 in the degree row witness data. -/
noncomputable def m7281 : CheckedMaskMove where
  level := 5
  source := 526027
  destination := 2429
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7282 in the degree row witness data. -/
noncomputable def m7282 : CheckedMaskMove where
  level := 5
  source := 526027
  destination := 2429
  witness := ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7283 in the degree row witness data. -/
noncomputable def m7283 : CheckedMaskMove where
  level := 5
  source := 532715
  destination := 39523
  witness := ⟨#[2, 0, 1, 6, 3, 5, 4], #[1, 2, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7284 in the degree row witness data. -/
noncomputable def m7284 : CheckedMaskMove where
  level := 5
  source := 532715
  destination := 39523
  witness := ⟨#[2, 0, 1, 6, 4, 5, 3], #[1, 2, 0, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7285 in the degree row witness data. -/
noncomputable def m7285 : CheckedMaskMove where
  level := 5
  source := 532715
  destination := 39523
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7286 in the degree row witness data. -/
noncomputable def m7286 : CheckedMaskMove where
  level := 5
  source := 590571
  destination := 42419
  witness := ⟨#[1, 0, 6, 2, 3, 5, 4], #[1, 0, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7287 in the degree row witness data. -/
noncomputable def m7287 : CheckedMaskMove where
  level := 5
  source := 590571
  destination := 42419
  witness := ⟨#[1, 0, 6, 5, 3, 2, 4], #[1, 0, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7288 in the degree row witness data. -/
noncomputable def m7288 : CheckedMaskMove where
  level := 5
  source := 591563
  destination := 42109
  witness := ⟨#[1, 0, 6, 3, 2, 4, 5], #[1, 0, 4, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7289 in the degree row witness data. -/
noncomputable def m7289 : CheckedMaskMove where
  level := 5
  source := 591563
  destination := 42109
  witness := ⟨#[1, 0, 6, 4, 2, 3, 5], #[1, 0, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7290 in the degree row witness data. -/
noncomputable def m7290 : CheckedMaskMove where
  level := 5
  source := 598251
  destination := 48690
  witness := ⟨#[2, 0, 5, 6, 3, 1, 4], #[1, 5, 0, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7291 in the degree row witness data. -/
noncomputable def m7291 : CheckedMaskMove where
  level := 5
  source := 598251
  destination := 48690
  witness := ⟨#[2, 0, 5, 6, 4, 1, 3], #[1, 5, 0, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7292 in the degree row witness data. -/
noncomputable def m7292 : CheckedMaskMove where
  level := 5
  source := 598251
  destination := 48690
  witness := ⟨#[2, 5, 0, 1, 3, 6, 4], #[2, 3, 0, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7293 in the degree row witness data. -/
noncomputable def m7293 : CheckedMaskMove where
  level := 5
  source := 657099
  destination := 6843
  witness := ⟨#[1, 0, 5, 4, 3, 6, 2], #[1, 0, 6, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7294 in the degree row witness data. -/
noncomputable def m7294 : CheckedMaskMove where
  level := 5
  source := 657099
  destination := 6843
  witness := ⟨#[2, 0, 4, 5, 3, 6, 1], #[1, 6, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7295 in the degree row witness data. -/
noncomputable def m7295 : CheckedMaskMove where
  level := 5
  source := 663787
  destination := 43878
  witness := ⟨#[2, 3, 0, 4, 5, 6, 1], #[2, 6, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7296 in the degree row witness data. -/
noncomputable def m7296 : CheckedMaskMove where
  level := 5
  source := 721643
  destination := 44467
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7297 in the degree row witness data. -/
noncomputable def m7297 : CheckedMaskMove where
  level := 5
  source := 722635
  destination := 44343
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7298 in the degree row witness data. -/
noncomputable def m7298 : CheckedMaskMove where
  level := 5
  source := 729323
  destination := 48756
  witness := ⟨#[2, 5, 1, 0, 4, 6, 3], #[3, 2, 0, 6, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7299 in the degree row witness data. -/
noncomputable def m7299 : CheckedMaskMove where
  level := 5
  source := 788171
  destination := 2942
  witness := ⟨#[2, 0, 3, 6, 1, 4, 5], #[1, 4, 0, 2, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7300 in the degree row witness data. -/
noncomputable def m7300 : CheckedMaskMove where
  level := 5
  source := 794859
  destination := 43878
  witness := ⟨#[2, 0, 3, 6, 1, 4, 5], #[1, 4, 0, 2, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7301 in the degree row witness data. -/
noncomputable def m7301 : CheckedMaskMove where
  level := 5
  source := 853707
  destination := 42238
  witness := ⟨#[2, 0, 5, 4, 1, 3, 6], #[1, 4, 0, 5, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7302 in the degree row witness data. -/
noncomputable def m7302 : CheckedMaskMove where
  level := 5
  source := 853707
  destination := 42238
  witness := ⟨#[3, 0, 4, 5, 1, 2, 6], #[1, 4, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7303 in the degree row witness data. -/
noncomputable def m7303 : CheckedMaskMove where
  level := 5
  source := 860395
  destination := 48756
  witness := ⟨#[2, 1, 5, 6, 3, 0, 4], #[5, 1, 0, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7304 in the degree row witness data. -/
noncomputable def m7304 : CheckedMaskMove where
  level := 5
  source := 919243
  destination := 42238
  witness := ⟨#[2, 0, 5, 4, 1, 6, 3], #[1, 4, 0, 6, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7305 in the degree row witness data. -/
noncomputable def m7305 : CheckedMaskMove where
  level := 5
  source := 919243
  destination := 42238
  witness := ⟨#[3, 0, 4, 5, 1, 6, 2], #[1, 4, 6, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7306 in the degree row witness data. -/
noncomputable def m7306 : CheckedMaskMove where
  level := 5
  source := 925931
  destination := 111980
  witness := ⟨#[4, 0, 3, 6, 2, 5, 1], #[1, 6, 4, 2, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7307 in the degree row witness data. -/
noncomputable def m7307 : CheckedMaskMove where
  level := 5
  source := 925931
  destination := 111980
  witness := ⟨#[4, 1, 2, 6, 3, 5, 0], #[6, 1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7308 in the degree row witness data. -/
noncomputable def m7308 : CheckedMaskMove where
  level := 5
  source := 925931
  destination := 111980
  witness := ⟨#[4, 3, 0, 5, 1, 6, 2], #[2, 4, 6, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7309 in the degree row witness data. -/
noncomputable def m7309 : CheckedMaskMove where
  level := 5
  source := 983787
  destination := 111989
  witness := ⟨#[1, 0, 6, 5, 4, 3, 2], #[1, 0, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7310 in the degree row witness data. -/
noncomputable def m7310 : CheckedMaskMove where
  level := 5
  source := 984779
  destination := 59070
  witness := ⟨#[3, 0, 4, 2, 1, 5, 6], #[1, 4, 3, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7311 in the degree row witness data. -/
noncomputable def m7311 : CheckedMaskMove where
  level := 5
  source := 991467
  destination := 120568
  witness := ⟨#[1, 2, 6, 4, 5, 0, 3], #[5, 0, 1, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7312 in the degree row witness data. -/
noncomputable def m7312 : CheckedMaskMove where
  level := 5
  source := 991467
  destination := 120568
  witness := ⟨#[1, 3, 5, 4, 6, 0, 2], #[5, 0, 6, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7313 in the degree row witness data. -/
noncomputable def m7313 : CheckedMaskMove where
  level := 5
  source := 991467
  destination := 120568
  witness := ⟨#[1, 5, 3, 0, 2, 4, 6], #[3, 0, 4, 2, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7314 in the degree row witness data. -/
noncomputable def m7314 : CheckedMaskMove where
  level := 5
  source := 991467
  destination := 120568
  witness := ⟨#[1, 6, 2, 0, 3, 4, 5], #[3, 0, 2, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7315 in the degree row witness data. -/
noncomputable def m7315 : CheckedMaskMove where
  level := 4
  source := 483
  destination := 63
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7316 in the degree row witness data. -/
noncomputable def m7316 : CheckedMaskMove where
  level := 4
  source := 2275
  destination := 123
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7317 in the degree row witness data. -/
noncomputable def m7317 : CheckedMaskMove where
  level := 4
  source := 8675
  destination := 671
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7318 in the degree row witness data. -/
noncomputable def m7318 : CheckedMaskMove where
  level := 4
  source := 8675
  destination := 671
  witness := ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7319 in the degree row witness data. -/
noncomputable def m7319 : CheckedMaskMove where
  level := 4
  source := 10467
  destination := 701
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7320 in the degree row witness data. -/
noncomputable def m7320 : CheckedMaskMove where
  level := 4
  source := 16627
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7321 in the degree row witness data. -/
noncomputable def m7321 : CheckedMaskMove where
  level := 4
  source := 16867
  destination := 671
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7322 in the degree row witness data. -/
noncomputable def m7322 : CheckedMaskMove where
  level := 4
  source := 16867
  destination := 671
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7323 in the degree row witness data. -/
noncomputable def m7323 : CheckedMaskMove where
  level := 4
  source := 16867
  destination := 671
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7324 in the degree row witness data. -/
noncomputable def m7324 : CheckedMaskMove where
  level := 4
  source := 16867
  destination := 671
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7325 in the degree row witness data. -/
noncomputable def m7325 : CheckedMaskMove where
  level := 4
  source := 18659
  destination := 701
  witness := ⟨#[4, 0, 1, 5, 3, 2], #[1, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7326 in the degree row witness data. -/
noncomputable def m7326 : CheckedMaskMove where
  level := 4
  source := 24819
  destination := 958
  witness := ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7327 in the degree row witness data. -/
noncomputable def m7327 : CheckedMaskMove where
  level := 4
  source := 25059
  destination := 927
  witness := ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7328 in the degree row witness data. -/
noncomputable def m7328 : CheckedMaskMove where
  level := 4
  source := 25059
  destination := 927
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7329 in the degree row witness data. -/
noncomputable def m7329 : CheckedMaskMove where
  level := 4
  source := 26851
  destination := 958
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7330 in the degree row witness data. -/
noncomputable def m7330 : CheckedMaskMove where
  level := 5
  source := 1987
  destination := 127
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7331 in the degree row witness data. -/
noncomputable def m7331 : CheckedMaskMove where
  level := 5
  source := 1987
  destination := 127
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7332 in the degree row witness data. -/
noncomputable def m7332 : CheckedMaskMove where
  level := 5
  source := 1987
  destination := 127
  witness := ⟨#[2, 0, 1, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7333 in the degree row witness data. -/
noncomputable def m7333 : CheckedMaskMove where
  level := 5
  source := 8675
  destination := 2419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7334 in the degree row witness data. -/
noncomputable def m7334 : CheckedMaskMove where
  level := 5
  source := 8675
  destination := 2419
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7335 in the degree row witness data. -/
noncomputable def m7335 : CheckedMaskMove where
  level := 5
  source := 67523
  destination := 2367
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7336 in the degree row witness data. -/
noncomputable def m7336 : CheckedMaskMove where
  level := 5
  source := 67523
  destination := 2367
  witness := ⟨#[1, 0, 4, 3, 5, 2, 6], #[1, 0, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7337 in the degree row witness data. -/
noncomputable def m7337 : CheckedMaskMove where
  level := 5
  source := 67523
  destination := 2367
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7338 in the degree row witness data. -/
noncomputable def m7338 : CheckedMaskMove where
  level := 5
  source := 67523
  destination := 2367
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7339 in the degree row witness data. -/
noncomputable def m7339 : CheckedMaskMove where
  level := 5
  source := 74211
  destination := 6829
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7340 in the degree row witness data. -/
noncomputable def m7340 : CheckedMaskMove where
  level := 5
  source := 133059
  destination := 2367
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7341 in the degree row witness data. -/
noncomputable def m7341 : CheckedMaskMove where
  level := 5
  source := 133059
  destination := 2367
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7342 in the degree row witness data. -/
noncomputable def m7342 : CheckedMaskMove where
  level := 5
  source := 133059
  destination := 2367
  witness := ⟨#[4, 0, 1, 2, 5, 6, 3], #[1, 2, 3, 6, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7343 in the degree row witness data. -/
noncomputable def m7343 : CheckedMaskMove where
  level := 5
  source := 139747
  destination := 6829
  witness := ⟨#[3, 0, 1, 4, 6, 5, 2], #[1, 2, 6, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7344 in the degree row witness data. -/
noncomputable def m7344 : CheckedMaskMove where
  level := 5
  source := 198595
  destination := 2879
  witness := ⟨#[2, 0, 3, 1, 6, 4, 5], #[1, 3, 0, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7345 in the degree row witness data. -/
noncomputable def m7345 : CheckedMaskMove where
  level := 5
  source := 198595
  destination := 2879
  witness := ⟨#[3, 0, 2, 1, 6, 4, 5], #[1, 3, 2, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7346 in the degree row witness data. -/
noncomputable def m7346 : CheckedMaskMove where
  level := 5
  source := 205283
  destination := 43815
  witness := ⟨#[2, 0, 3, 1, 6, 4, 5], #[1, 3, 0, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7347 in the degree row witness data. -/
noncomputable def m7347 : CheckedMaskMove where
  level := 5
  source := 205283
  destination := 43815
  witness := ⟨#[3, 0, 2, 1, 6, 5, 4], #[1, 3, 2, 0, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7348 in the degree row witness data. -/
noncomputable def m7348 : CheckedMaskMove where
  level := 5
  source := 264131
  destination := 2367
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7349 in the degree row witness data. -/
noncomputable def m7349 : CheckedMaskMove where
  level := 5
  source := 264131
  destination := 2367
  witness := ⟨#[1, 0, 4, 5, 3, 2, 6], #[1, 0, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7350 in the degree row witness data. -/
noncomputable def m7350 : CheckedMaskMove where
  level := 5
  source := 264131
  destination := 2367
  witness := ⟨#[2, 0, 3, 5, 4, 1, 6], #[1, 5, 0, 2, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7351 in the degree row witness data. -/
noncomputable def m7351 : CheckedMaskMove where
  level := 5
  source := 264131
  destination := 2367
  witness := ⟨#[4, 0, 1, 5, 2, 3, 6], #[1, 2, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7352 in the degree row witness data. -/
noncomputable def m7352 : CheckedMaskMove where
  level := 5
  source := 270819
  destination := 6829
  witness := ⟨#[1, 0, 3, 6, 4, 2, 5], #[1, 0, 5, 2, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7353 in the degree row witness data. -/
noncomputable def m7353 : CheckedMaskMove where
  level := 5
  source := 329667
  destination := 2879
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7354 in the degree row witness data. -/
noncomputable def m7354 : CheckedMaskMove where
  level := 5
  source := 329667
  destination := 2879
  witness := ⟨#[3, 0, 2, 4, 5, 1, 6], #[1, 5, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7355 in the degree row witness data. -/
noncomputable def m7355 : CheckedMaskMove where
  level := 5
  source := 336355
  destination := 7862
  witness := ⟨#[2, 0, 3, 5, 6, 1, 4], #[1, 5, 0, 2, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7356 in the degree row witness data. -/
noncomputable def m7356 : CheckedMaskMove where
  level := 5
  source := 395203
  destination := 42047
  witness := ⟨#[1, 0, 6, 2, 3, 4, 5], #[1, 0, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7357 in the degree row witness data. -/
noncomputable def m7357 : CheckedMaskMove where
  level := 5
  source := 395203
  destination := 42047
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7358 in the degree row witness data. -/
noncomputable def m7358 : CheckedMaskMove where
  level := 5
  source := 395203
  destination := 42047
  witness := ⟨#[5, 0, 2, 3, 6, 1, 4], #[1, 5, 2, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7359 in the degree row witness data. -/
noncomputable def m7359 : CheckedMaskMove where
  level := 5
  source := 395203
  destination := 42047
  witness := ⟨#[6, 0, 1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7360 in the degree row witness data. -/
noncomputable def m7360 : CheckedMaskMove where
  level := 5
  source := 401891
  destination := 44348
  witness := ⟨#[3, 0, 4, 5, 6, 1, 2], #[1, 5, 6, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7361 in the degree row witness data. -/
noncomputable def m7361 : CheckedMaskMove where
  level := 5
  source := 401891
  destination := 44348
  witness := ⟨#[4, 0, 3, 6, 5, 2, 1], #[1, 6, 5, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7362 in the degree row witness data. -/
noncomputable def m7362 : CheckedMaskMove where
  level := 5
  source := 460739
  destination := 42111
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7363 in the degree row witness data. -/
noncomputable def m7363 : CheckedMaskMove where
  level := 5
  source := 460739
  destination := 42111
  witness := ⟨#[4, 0, 3, 2, 6, 1, 5], #[1, 5, 3, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7364 in the degree row witness data. -/
noncomputable def m7364 : CheckedMaskMove where
  level := 5
  source := 467427
  destination := 44858
  witness := ⟨#[2, 0, 5, 4, 6, 1, 3], #[1, 5, 0, 6, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7365 in the degree row witness data. -/
noncomputable def m7365 : CheckedMaskMove where
  level := 5
  source := 526275
  destination := 2367
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7366 in the degree row witness data. -/
noncomputable def m7366 : CheckedMaskMove where
  level := 5
  source := 526275
  destination := 2367
  witness := ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7367 in the degree row witness data. -/
noncomputable def m7367 : CheckedMaskMove where
  level := 5
  source := 526275
  destination := 2367
  witness := ⟨#[4, 0, 1, 5, 2, 6, 3], #[1, 2, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7368 in the degree row witness data. -/
noncomputable def m7368 : CheckedMaskMove where
  level := 5
  source := 532963
  destination := 6829
  witness := ⟨#[3, 0, 1, 6, 4, 5, 2], #[1, 2, 6, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7369 in the degree row witness data. -/
noncomputable def m7369 : CheckedMaskMove where
  level := 5
  source := 591811
  destination := 42047
  witness := ⟨#[1, 0, 6, 3, 2, 4, 5], #[1, 0, 4, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7370 in the degree row witness data. -/
noncomputable def m7370 : CheckedMaskMove where
  level := 5
  source := 591811
  destination := 42047
  witness := ⟨#[1, 0, 6, 5, 3, 2, 4], #[1, 0, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7371 in the degree row witness data. -/
noncomputable def m7371 : CheckedMaskMove where
  level := 5
  source := 591811
  destination := 42047
  witness := ⟨#[5, 0, 2, 6, 3, 1, 4], #[1, 5, 2, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7372 in the degree row witness data. -/
noncomputable def m7372 : CheckedMaskMove where
  level := 5
  source := 591811
  destination := 42047
  witness := ⟨#[6, 0, 1, 3, 2, 4, 5], #[1, 2, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7373 in the degree row witness data. -/
noncomputable def m7373 : CheckedMaskMove where
  level := 5
  source := 598499
  destination := 44348
  witness := ⟨#[3, 0, 4, 6, 5, 1, 2], #[1, 5, 6, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7374 in the degree row witness data. -/
noncomputable def m7374 : CheckedMaskMove where
  level := 5
  source := 598499
  destination := 44348
  witness := ⟨#[4, 0, 3, 5, 6, 2, 1], #[1, 6, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7375 in the degree row witness data. -/
noncomputable def m7375 : CheckedMaskMove where
  level := 5
  source := 657347
  destination := 2879
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7376 in the degree row witness data. -/
noncomputable def m7376 : CheckedMaskMove where
  level := 5
  source := 657347
  destination := 2879
  witness := ⟨#[3, 0, 2, 4, 5, 6, 1], #[1, 6, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7377 in the degree row witness data. -/
noncomputable def m7377 : CheckedMaskMove where
  level := 5
  source := 664035
  destination := 7862
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7378 in the degree row witness data. -/
noncomputable def m7378 : CheckedMaskMove where
  level := 5
  source := 722883
  destination := 42111
  witness := ⟨#[3, 0, 4, 1, 5, 6, 2], #[1, 3, 6, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7379 in the degree row witness data. -/
noncomputable def m7379 : CheckedMaskMove where
  level := 5
  source := 722883
  destination := 42111
  witness := ⟨#[3, 0, 4, 2, 6, 5, 1], #[1, 6, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7380 in the degree row witness data. -/
noncomputable def m7380 : CheckedMaskMove where
  level := 5
  source := 722883
  destination := 42111
  witness := ⟨#[4, 0, 3, 1, 5, 6, 2], #[1, 3, 6, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7381 in the degree row witness data. -/
noncomputable def m7381 : CheckedMaskMove where
  level := 5
  source := 729571
  destination := 44858
  witness := ⟨#[5, 0, 2, 4, 6, 3, 1], #[1, 6, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7382 in the degree row witness data. -/
noncomputable def m7382 : CheckedMaskMove where
  level := 5
  source := 788419
  destination := 2879
  witness := ⟨#[2, 0, 3, 6, 1, 4, 5], #[1, 4, 0, 2, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7383 in the degree row witness data. -/
noncomputable def m7383 : CheckedMaskMove where
  level := 5
  source := 788419
  destination := 2879
  witness := ⟨#[3, 0, 2, 6, 1, 4, 5], #[1, 4, 2, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7384 in the degree row witness data. -/
noncomputable def m7384 : CheckedMaskMove where
  level := 5
  source := 795107
  destination := 43815
  witness := ⟨#[2, 0, 3, 6, 1, 4, 5], #[1, 4, 0, 2, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7385 in the degree row witness data. -/
noncomputable def m7385 : CheckedMaskMove where
  level := 5
  source := 795107
  destination := 43815
  witness := ⟨#[3, 0, 2, 6, 1, 5, 4], #[1, 4, 2, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7386 in the degree row witness data. -/
noncomputable def m7386 : CheckedMaskMove where
  level := 5
  source := 853955
  destination := 42111
  witness := ⟨#[3, 0, 4, 6, 2, 1, 5], #[1, 5, 4, 0, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7387 in the degree row witness data. -/
noncomputable def m7387 : CheckedMaskMove where
  level := 5
  source := 853955
  destination := 42111
  witness := ⟨#[4, 0, 3, 6, 2, 1, 5], #[1, 5, 4, 2, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7388 in the degree row witness data. -/
noncomputable def m7388 : CheckedMaskMove where
  level := 5
  source := 860643
  destination := 44858
  witness := ⟨#[2, 0, 5, 6, 4, 1, 3], #[1, 5, 0, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7389 in the degree row witness data. -/
noncomputable def m7389 : CheckedMaskMove where
  level := 5
  source := 919491
  destination := 42111
  witness := ⟨#[3, 0, 4, 5, 1, 6, 2], #[1, 4, 6, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7390 in the degree row witness data. -/
noncomputable def m7390 : CheckedMaskMove where
  level := 5
  source := 919491
  destination := 42111
  witness := ⟨#[3, 0, 4, 6, 2, 5, 1], #[1, 6, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7391 in the degree row witness data. -/
noncomputable def m7391 : CheckedMaskMove where
  level := 5
  source := 919491
  destination := 42111
  witness := ⟨#[4, 0, 3, 5, 1, 6, 2], #[1, 4, 6, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7392 in the degree row witness data. -/
noncomputable def m7392 : CheckedMaskMove where
  level := 5
  source := 926179
  destination := 44858
  witness := ⟨#[5, 0, 2, 6, 4, 3, 1], #[1, 6, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7393 in the degree row witness data. -/
noncomputable def m7393 : CheckedMaskMove where
  level := 5
  source := 985027
  destination := 58943
  witness := ⟨#[3, 0, 4, 1, 2, 5, 6], #[1, 3, 4, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7394 in the degree row witness data. -/
noncomputable def m7394 : CheckedMaskMove where
  level := 5
  source := 985027
  destination := 58943
  witness := ⟨#[3, 0, 4, 5, 6, 1, 2], #[1, 5, 6, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7395 in the degree row witness data. -/
noncomputable def m7395 : CheckedMaskMove where
  level := 5
  source := 985027
  destination := 58943
  witness := ⟨#[4, 0, 3, 1, 2, 5, 6], #[1, 3, 4, 2, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7396 in the degree row witness data. -/
noncomputable def m7396 : CheckedMaskMove where
  level := 5
  source := 991715
  destination := 61244
  witness := ⟨#[3, 0, 4, 5, 6, 1, 2], #[1, 5, 6, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7397 in the degree row witness data. -/
noncomputable def m7397 : CheckedMaskMove where
  level := 5
  source := 991715
  destination := 61244
  witness := ⟨#[4, 0, 3, 5, 6, 2, 1], #[1, 6, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7398 in the degree row witness data. -/
noncomputable def m7398 : CheckedMaskMove where
  level := 4
  source := 483
  destination := 63
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7399 in the degree row witness data. -/
noncomputable def m7399 : CheckedMaskMove where
  level := 4
  source := 571
  destination := 123
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7400 in the degree row witness data. -/
noncomputable def m7400 : CheckedMaskMove where
  level := 4
  source := 2603
  destination := 123
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7401 in the degree row witness data. -/
noncomputable def m7401 : CheckedMaskMove where
  level := 4
  source := 8675
  destination := 671
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7402 in the degree row witness data. -/
noncomputable def m7402 : CheckedMaskMove where
  level := 4
  source := 10795
  destination := 761
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7403 in the degree row witness data. -/
noncomputable def m7403 : CheckedMaskMove where
  level := 4
  source := 16867
  destination := 671
  witness := ⟨#[4, 0, 1, 5, 3, 2], #[1, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7404 in the degree row witness data. -/
noncomputable def m7404 : CheckedMaskMove where
  level := 4
  source := 16955
  destination := 761
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7405 in the degree row witness data. -/
noncomputable def m7405 : CheckedMaskMove where
  level := 4
  source := 16955
  destination := 761
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7406 in the degree row witness data. -/
noncomputable def m7406 : CheckedMaskMove where
  level := 4
  source := 18987
  destination := 701
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7407 in the degree row witness data. -/
noncomputable def m7407 : CheckedMaskMove where
  level := 4
  source := 25147
  destination := 1883
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7408 in the degree row witness data. -/
noncomputable def m7408 : CheckedMaskMove where
  level := 4
  source := 25147
  destination := 1883
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7409 in the degree row witness data. -/
noncomputable def m7409 : CheckedMaskMove where
  level := 4
  source := 27179
  destination := 1883
  witness := ⟨#[1, 5, 0, 4, 3, 2], #[2, 0, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7410 in the degree row witness data. -/
noncomputable def m7410 : CheckedMaskMove where
  level := 5
  source := 1987
  destination := 127
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7411 in the degree row witness data. -/
noncomputable def m7411 : CheckedMaskMove where
  level := 5
  source := 1987
  destination := 127
  witness := ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7412 in the degree row witness data. -/
noncomputable def m7412 : CheckedMaskMove where
  level := 5
  source := 10347
  destination := 499
  witness := ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7413 in the degree row witness data. -/
noncomputable def m7413 : CheckedMaskMove where
  level := 5
  source := 10347
  destination := 499
  witness := ⟨#[0, 2, 1, 4, 6, 3, 5], #[0, 2, 1, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7414 in the degree row witness data. -/
noncomputable def m7414 : CheckedMaskMove where
  level := 5
  source := 67523
  destination := 2367
  witness := ⟨#[2, 0, 3, 1, 5, 4, 6], #[1, 3, 0, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7415 in the degree row witness data. -/
noncomputable def m7415 : CheckedMaskMove where
  level := 5
  source := 67523
  destination := 2367
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7416 in the degree row witness data. -/
noncomputable def m7416 : CheckedMaskMove where
  level := 5
  source := 75883
  destination := 2553
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7417 in the degree row witness data. -/
noncomputable def m7417 : CheckedMaskMove where
  level := 5
  source := 75883
  destination := 2553
  witness := ⟨#[0, 4, 1, 2, 6, 3, 5], #[0, 2, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7418 in the degree row witness data. -/
noncomputable def m7418 : CheckedMaskMove where
  level := 5
  source := 133059
  destination := 2367
  witness := ⟨#[2, 0, 3, 1, 6, 5, 4], #[1, 3, 0, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7419 in the degree row witness data. -/
noncomputable def m7419 : CheckedMaskMove where
  level := 5
  source := 133059
  destination := 2367
  witness := ⟨#[4, 0, 1, 2, 6, 5, 3], #[1, 2, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7420 in the degree row witness data. -/
noncomputable def m7420 : CheckedMaskMove where
  level := 5
  source := 141419
  destination := 2925
  witness := ⟨#[0, 4, 1, 2, 6, 5, 3], #[0, 2, 3, 6, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7421 in the degree row witness data. -/
noncomputable def m7421 : CheckedMaskMove where
  level := 5
  source := 206955
  destination := 6905
  witness := ⟨#[0, 5, 1, 2, 6, 3, 4], #[0, 2, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7422 in the degree row witness data. -/
noncomputable def m7422 : CheckedMaskMove where
  level := 5
  source := 264131
  destination := 2367
  witness := ⟨#[4, 0, 1, 5, 3, 2, 6], #[1, 2, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7423 in the degree row witness data. -/
noncomputable def m7423 : CheckedMaskMove where
  level := 5
  source := 272491
  destination := 2925
  witness := ⟨#[0, 4, 1, 5, 3, 2, 6], #[0, 2, 5, 4, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7424 in the degree row witness data. -/
noncomputable def m7424 : CheckedMaskMove where
  level := 5
  source := 338027
  destination := 6905
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7425 in the degree row witness data. -/
noncomputable def m7425 : CheckedMaskMove where
  level := 5
  source := 395203
  destination := 42047
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7426 in the degree row witness data. -/
noncomputable def m7426 : CheckedMaskMove where
  level := 5
  source := 395203
  destination := 42047
  witness := ⟨#[6, 0, 1, 3, 5, 2, 4], #[1, 2, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7427 in the degree row witness data. -/
noncomputable def m7427 : CheckedMaskMove where
  level := 5
  source := 403563
  destination := 42233
  witness := ⟨#[0, 6, 1, 2, 4, 3, 5], #[0, 2, 3, 5, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7428 in the degree row witness data. -/
noncomputable def m7428 : CheckedMaskMove where
  level := 5
  source := 403563
  destination := 42233
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7429 in the degree row witness data. -/
noncomputable def m7429 : CheckedMaskMove where
  level := 5
  source := 469099
  destination := 44281
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7430 in the degree row witness data. -/
noncomputable def m7430 : CheckedMaskMove where
  level := 5
  source := 526275
  destination := 2367
  witness := ⟨#[2, 0, 3, 5, 1, 6, 4], #[1, 4, 0, 2, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7431 in the degree row witness data. -/
noncomputable def m7431 : CheckedMaskMove where
  level := 5
  source := 526275
  destination := 2367
  witness := ⟨#[4, 0, 1, 6, 2, 5, 3], #[1, 2, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7432 in the degree row witness data. -/
noncomputable def m7432 : CheckedMaskMove where
  level := 5
  source := 534635
  destination := 2553
  witness := ⟨#[1, 4, 0, 5, 2, 6, 3], #[2, 0, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7433 in the degree row witness data. -/
noncomputable def m7433 : CheckedMaskMove where
  level := 5
  source := 534635
  destination := 2553
  witness := ⟨#[1, 4, 0, 5, 3, 6, 2], #[2, 0, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7434 in the degree row witness data. -/
noncomputable def m7434 : CheckedMaskMove where
  level := 5
  source := 591811
  destination := 42047
  witness := ⟨#[3, 0, 4, 1, 2, 6, 5], #[1, 3, 4, 0, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7435 in the degree row witness data. -/
noncomputable def m7435 : CheckedMaskMove where
  level := 5
  source := 591811
  destination := 42047
  witness := ⟨#[6, 0, 1, 5, 3, 2, 4], #[1, 2, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7436 in the degree row witness data. -/
noncomputable def m7436 : CheckedMaskMove where
  level := 5
  source := 600171
  destination := 42419
  witness := ⟨#[0, 6, 1, 3, 2, 4, 5], #[0, 2, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7437 in the degree row witness data. -/
noncomputable def m7437 : CheckedMaskMove where
  level := 5
  source := 600171
  destination := 42419
  witness := ⟨#[0, 6, 1, 3, 5, 4, 2], #[0, 2, 6, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7438 in the degree row witness data. -/
noncomputable def m7438 : CheckedMaskMove where
  level := 5
  source := 665707
  destination := 6905
  witness := ⟨#[1, 5, 0, 4, 3, 6, 2], #[2, 0, 6, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7439 in the degree row witness data. -/
noncomputable def m7439 : CheckedMaskMove where
  level := 5
  source := 722883
  destination := 42111
  witness := ⟨#[4, 0, 3, 2, 6, 5, 1], #[1, 6, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7440 in the degree row witness data. -/
noncomputable def m7440 : CheckedMaskMove where
  level := 5
  source := 731243
  destination := 44467
  witness := ⟨#[0, 6, 1, 3, 5, 4, 2], #[0, 2, 6, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7441 in the degree row witness data. -/
noncomputable def m7441 : CheckedMaskMove where
  level := 5
  source := 796779
  destination := 6905
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7442 in the degree row witness data. -/
noncomputable def m7442 : CheckedMaskMove where
  level := 5
  source := 862315
  destination := 44467
  witness := ⟨#[0, 6, 1, 4, 2, 3, 5], #[0, 2, 4, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7443 in the degree row witness data. -/
noncomputable def m7443 : CheckedMaskMove where
  level := 5
  source := 919491
  destination := 42111
  witness := ⟨#[4, 0, 3, 6, 2, 5, 1], #[1, 6, 4, 2, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7444 in the degree row witness data. -/
noncomputable def m7444 : CheckedMaskMove where
  level := 5
  source := 927851
  destination := 44281
  witness := ⟨#[1, 6, 0, 4, 2, 5, 3], #[2, 0, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7445 in the degree row witness data. -/
noncomputable def m7445 : CheckedMaskMove where
  level := 5
  source := 927851
  destination := 44281
  witness := ⟨#[1, 6, 0, 5, 3, 4, 2], #[2, 0, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7446 in the degree row witness data. -/
noncomputable def m7446 : CheckedMaskMove where
  level := 5
  source := 985027
  destination := 58943
  witness := ⟨#[4, 0, 3, 5, 6, 1, 2], #[1, 5, 6, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7447 in the degree row witness data. -/
noncomputable def m7447 : CheckedMaskMove where
  level := 5
  source := 993387
  destination := 111989
  witness := ⟨#[0, 6, 1, 2, 3, 4, 5], #[0, 2, 3, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7448 in the degree row witness data. -/
noncomputable def m7448 : CheckedMaskMove where
  level := 5
  source := 993387
  destination := 111989
  witness := ⟨#[0, 6, 1, 4, 5, 2, 3], #[0, 2, 5, 6, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7449 in the degree row witness data. -/
noncomputable def m7449 : CheckedMaskMove where
  level := 5
  source := 10347
  destination := 499
  witness := ⟨#[1, 2, 0, 5, 3, 6, 4], #[2, 0, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7450 in the degree row witness data. -/
noncomputable def m7450 : CheckedMaskMove where
  level := 5
  source := 141419
  destination := 2925
  witness := ⟨#[1, 4, 0, 3, 5, 6, 2], #[2, 0, 6, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7451 in the degree row witness data. -/
noncomputable def m7451 : CheckedMaskMove where
  level := 5
  source := 272491
  destination := 2925
  witness := ⟨#[1, 4, 0, 6, 2, 3, 5], #[2, 0, 4, 5, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7452 in the degree row witness data. -/
noncomputable def m7452 : CheckedMaskMove where
  level := 5
  source := 403563
  destination := 42233
  witness := ⟨#[1, 6, 0, 4, 2, 5, 3], #[2, 0, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7453 in the degree row witness data. -/
noncomputable def m7453 : CheckedMaskMove where
  level := 5
  source := 862315
  destination := 44467
  witness := ⟨#[1, 6, 0, 5, 3, 2, 4], #[2, 0, 5, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7454 in the degree row witness data. -/
noncomputable def m7454 : CheckedMaskMove where
  level := 5
  source := 993387
  destination := 111989
  witness := ⟨#[1, 6, 0, 3, 2, 5, 4], #[2, 0, 4, 3, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7455 in the degree row witness data. -/
noncomputable def m7455 : CheckedMaskMove where
  level := 4
  source := 1319
  destination := 691
  witness := ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7456 in the degree row witness data. -/
noncomputable def m7456 : CheckedMaskMove where
  level := 4
  source := 1319
  destination := 691
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7457 in the degree row witness data. -/
noncomputable def m7457 : CheckedMaskMove where
  level := 4
  source := 1319
  destination := 691
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7458 in the degree row witness data. -/
noncomputable def m7458 : CheckedMaskMove where
  level := 4
  source := 1319
  destination := 691
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7459 in the degree row witness data. -/
noncomputable def m7459 : CheckedMaskMove where
  level := 4
  source := 1319
  destination := 691
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7460 in the degree row witness data. -/
noncomputable def m7460 : CheckedMaskMove where
  level := 4
  source := 5415
  destination := 1749
  witness := ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7461 in the degree row witness data. -/
noncomputable def m7461 : CheckedMaskMove where
  level := 4
  source := 5415
  destination := 1749
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7462 in the degree row witness data. -/
noncomputable def m7462 : CheckedMaskMove where
  level := 4
  source := 9511
  destination := 1749
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7463 in the degree row witness data. -/
noncomputable def m7463 : CheckedMaskMove where
  level := 4
  source := 9511
  destination := 1749
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7464 in the degree row witness data. -/
noncomputable def m7464 : CheckedMaskMove where
  level := 4
  source := 13607
  destination := 1916
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7465 in the degree row witness data. -/
noncomputable def m7465 : CheckedMaskMove where
  level := 4
  source := 13607
  destination := 1916
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7466 in the degree row witness data. -/
noncomputable def m7466 : CheckedMaskMove where
  level := 4
  source := 1319
  destination := 691
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7467 in the degree row witness data. -/
noncomputable def m7467 : CheckedMaskMove where
  level := 4
  source := 1379
  destination := 123
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7468 in the degree row witness data. -/
noncomputable def m7468 : CheckedMaskMove where
  level := 4
  source := 1379
  destination := 123
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7469 in the degree row witness data. -/
noncomputable def m7469 : CheckedMaskMove where
  level := 4
  source := 5475
  destination := 701
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7470 in the degree row witness data. -/
noncomputable def m7470 : CheckedMaskMove where
  level := 4
  source := 9571
  destination := 761
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7471 in the degree row witness data. -/
noncomputable def m7471 : CheckedMaskMove where
  level := 4
  source := 9571
  destination := 761
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7472 in the degree row witness data. -/
noncomputable def m7472 : CheckedMaskMove where
  level := 4
  source := 13667
  destination := 1883
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7473 in the degree row witness data. -/
noncomputable def m7473 : CheckedMaskMove where
  level := 4
  source := 13667
  destination := 1883
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7474 in the degree row witness data. -/
noncomputable def m7474 : CheckedMaskMove where
  level := 3
  source := 915
  destination := 207
  witness := ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7475 in the degree row witness data. -/
noncomputable def m7475 : CheckedMaskMove where
  level := 4
  source := 1383
  destination := 695
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7476 in the degree row witness data. -/
noncomputable def m7476 : CheckedMaskMove where
  level := 4
  source := 1587
  destination := 123
  witness := ⟨#[1, 2, 0, 5, 4, 3], #[2, 0, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7477 in the degree row witness data. -/
noncomputable def m7477 : CheckedMaskMove where
  level := 4
  source := 1827
  destination := 123
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7478 in the degree row witness data. -/
noncomputable def m7478 : CheckedMaskMove where
  level := 4
  source := 1827
  destination := 123
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7479 in the degree row witness data. -/
noncomputable def m7479 : CheckedMaskMove where
  level := 4
  source := 5479
  destination := 1751
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7480 in the degree row witness data. -/
noncomputable def m7480 : CheckedMaskMove where
  level := 4
  source := 5479
  destination := 1751
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7481 in the degree row witness data. -/
noncomputable def m7481 : CheckedMaskMove where
  level := 4
  source := 5683
  destination := 761
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7482 in the degree row witness data. -/
noncomputable def m7482 : CheckedMaskMove where
  level := 4
  source := 5923
  destination := 761
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7483 in the degree row witness data. -/
noncomputable def m7483 : CheckedMaskMove where
  level := 4
  source := 5923
  destination := 761
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7484 in the degree row witness data. -/
noncomputable def m7484 : CheckedMaskMove where
  level := 4
  source := 9575
  destination := 1781
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7485 in the degree row witness data. -/
noncomputable def m7485 : CheckedMaskMove where
  level := 4
  source := 10019
  destination := 701
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7486 in the degree row witness data. -/
noncomputable def m7486 : CheckedMaskMove where
  level := 4
  source := 13671
  destination := 1917
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7487 in the degree row witness data. -/
noncomputable def m7487 : CheckedMaskMove where
  level := 4
  source := 14115
  destination := 1883
  witness := ⟨#[4, 2, 0, 1, 5, 3], #[2, 3, 1, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7488 in the degree row witness data. -/
noncomputable def m7488 : CheckedMaskMove where
  level := 4
  source := 14115
  destination := 1883
  witness := ⟨#[5, 1, 0, 2, 4, 3], #[2, 1, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7489 in the degree row witness data. -/
noncomputable def m7489 : CheckedMaskMove where
  level := 4
  source := 1831
  destination := 695
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7490 in the degree row witness data. -/
noncomputable def m7490 : CheckedMaskMove where
  level := 4
  source := 5927
  destination := 1781
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7491 in the degree row witness data. -/
noncomputable def m7491 : CheckedMaskMove where
  level := 4
  source := 10023
  destination := 1751
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7492 in the degree row witness data. -/
noncomputable def m7492 : CheckedMaskMove where
  level := 4
  source := 10023
  destination := 1751
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7493 in the degree row witness data. -/
noncomputable def m7493 : CheckedMaskMove where
  level := 4
  source := 13879
  destination := 1915
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7494 in the degree row witness data. -/
noncomputable def m7494 : CheckedMaskMove where
  level := 4
  source := 14119
  destination := 1917
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7495 in the degree row witness data. -/
noncomputable def m7495 : CheckedMaskMove where
  level := 4
  source := 1891
  destination := 247
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7496 in the degree row witness data. -/
noncomputable def m7496 : CheckedMaskMove where
  level := 4
  source := 1891
  destination := 247
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7497 in the degree row witness data. -/
noncomputable def m7497 : CheckedMaskMove where
  level := 4
  source := 1891
  destination := 247
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7498 in the degree row witness data. -/
noncomputable def m7498 : CheckedMaskMove where
  level := 4
  source := 1891
  destination := 247
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7499 in the degree row witness data. -/
noncomputable def m7499 : CheckedMaskMove where
  level := 4
  source := 1895
  destination := 759
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7500 in the degree row witness data. -/
noncomputable def m7500 : CheckedMaskMove where
  level := 4
  source := 1895
  destination := 759
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7501 in the degree row witness data. -/
noncomputable def m7501 : CheckedMaskMove where
  level := 4
  source := 5987
  destination := 763
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7502 in the degree row witness data. -/
noncomputable def m7502 : CheckedMaskMove where
  level := 4
  source := 5991
  destination := 1783
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7503 in the degree row witness data. -/
noncomputable def m7503 : CheckedMaskMove where
  level := 4
  source := 10083
  destination := 763
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7504 in the degree row witness data. -/
noncomputable def m7504 : CheckedMaskMove where
  level := 4
  source := 10087
  destination := 1783
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7505 in the degree row witness data. -/
noncomputable def m7505 : CheckedMaskMove where
  level := 4
  source := 14179
  destination := 1915
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7506 in the degree row witness data. -/
noncomputable def m7506 : CheckedMaskMove where
  level := 4
  source := 14179
  destination := 1915
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7507 in the degree row witness data. -/
noncomputable def m7507 : CheckedMaskMove where
  level := 4
  source := 14179
  destination := 1915
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7508 in the degree row witness data. -/
noncomputable def m7508 : CheckedMaskMove where
  level := 4
  source := 14179
  destination := 1915
  witness := ⟨#[4, 2, 0, 1, 5, 3], #[2, 3, 1, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7509 in the degree row witness data. -/
noncomputable def m7509 : CheckedMaskMove where
  level := 4
  source := 14179
  destination := 1915
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7510 in the degree row witness data. -/
noncomputable def m7510 : CheckedMaskMove where
  level := 4
  source := 14179
  destination := 1915
  witness := ⟨#[5, 1, 0, 2, 4, 3], #[2, 1, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7511 in the degree row witness data. -/
noncomputable def m7511 : CheckedMaskMove where
  level := 4
  source := 14183
  destination := 1919
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7512 in the degree row witness data. -/
noncomputable def m7512 : CheckedMaskMove where
  level := 4
  source := 14183
  destination := 1919
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7513 in the degree row witness data. -/
noncomputable def m7513 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7514 in the degree row witness data. -/
noncomputable def m7514 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7515 in the degree row witness data. -/
noncomputable def m7515 : CheckedMaskMove where
  level := 4
  source := 1895
  destination := 759
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7516 in the degree row witness data. -/
noncomputable def m7516 : CheckedMaskMove where
  level := 4
  source := 1895
  destination := 759
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7517 in the degree row witness data. -/
noncomputable def m7517 : CheckedMaskMove where
  level := 4
  source := 5991
  destination := 1783
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7518 in the degree row witness data. -/
noncomputable def m7518 : CheckedMaskMove where
  level := 4
  source := 10087
  destination := 1783
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7519 in the degree row witness data. -/
noncomputable def m7519 : CheckedMaskMove where
  level := 4
  source := 811
  destination := 691
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7520 in the degree row witness data. -/
noncomputable def m7520 : CheckedMaskMove where
  level := 4
  source := 811
  destination := 691
  witness := ⟨#[1, 2, 0, 5, 4, 3], #[2, 0, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7521 in the degree row witness data. -/
noncomputable def m7521 : CheckedMaskMove where
  level := 4
  source := 811
  destination := 691
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7522 in the degree row witness data. -/
noncomputable def m7522 : CheckedMaskMove where
  level := 4
  source := 811
  destination := 691
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7523 in the degree row witness data. -/
noncomputable def m7523 : CheckedMaskMove where
  level := 4
  source := 931
  destination := 123
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7524 in the degree row witness data. -/
noncomputable def m7524 : CheckedMaskMove where
  level := 4
  source := 2603
  destination := 123
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7525 in the degree row witness data. -/
noncomputable def m7525 : CheckedMaskMove where
  level := 4
  source := 2723
  destination := 123
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7526 in the degree row witness data. -/
noncomputable def m7526 : CheckedMaskMove where
  level := 4
  source := 2723
  destination := 123
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7527 in the degree row witness data. -/
noncomputable def m7527 : CheckedMaskMove where
  level := 4
  source := 9003
  destination := 1749
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7528 in the degree row witness data. -/
noncomputable def m7528 : CheckedMaskMove where
  level := 4
  source := 9003
  destination := 1749
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7529 in the degree row witness data. -/
noncomputable def m7529 : CheckedMaskMove where
  level := 4
  source := 10795
  destination := 761
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7530 in the degree row witness data. -/
noncomputable def m7530 : CheckedMaskMove where
  level := 4
  source := 10915
  destination := 761
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7531 in the degree row witness data. -/
noncomputable def m7531 : CheckedMaskMove where
  level := 4
  source := 10915
  destination := 761
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7532 in the degree row witness data. -/
noncomputable def m7532 : CheckedMaskMove where
  level := 4
  source := 17195
  destination := 1749
  witness := ⟨#[1, 3, 0, 5, 4, 2], #[2, 0, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7533 in the degree row witness data. -/
noncomputable def m7533 : CheckedMaskMove where
  level := 4
  source := 17195
  destination := 1749
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7534 in the degree row witness data. -/
noncomputable def m7534 : CheckedMaskMove where
  level := 4
  source := 17315
  destination := 761
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7535 in the degree row witness data. -/
noncomputable def m7535 : CheckedMaskMove where
  level := 4
  source := 17315
  destination := 761
  witness := ⟨#[4, 1, 0, 5, 3, 2], #[2, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7536 in the degree row witness data. -/
noncomputable def m7536 : CheckedMaskMove where
  level := 4
  source := 19107
  destination := 701
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7537 in the degree row witness data. -/
noncomputable def m7537 : CheckedMaskMove where
  level := 4
  source := 25387
  destination := 1916
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7538 in the degree row witness data. -/
noncomputable def m7538 : CheckedMaskMove where
  level := 4
  source := 25387
  destination := 1916
  witness := ⟨#[2, 3, 1, 5, 4, 0], #[5, 2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7539 in the degree row witness data. -/
noncomputable def m7539 : CheckedMaskMove where
  level := 4
  source := 25507
  destination := 1883
  witness := ⟨#[4, 0, 2, 3, 5, 1], #[1, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7540 in the degree row witness data. -/
noncomputable def m7540 : CheckedMaskMove where
  level := 4
  source := 25507
  destination := 1883
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7541 in the degree row witness data. -/
noncomputable def m7541 : CheckedMaskMove where
  level := 4
  source := 27179
  destination := 1883
  witness := ⟨#[2, 4, 0, 5, 3, 1], #[2, 5, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7542 in the degree row witness data. -/
noncomputable def m7542 : CheckedMaskMove where
  level := 4
  source := 27299
  destination := 1883
  witness := ⟨#[4, 2, 0, 5, 3, 1], #[2, 5, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7543 in the degree row witness data. -/
noncomputable def m7543 : CheckedMaskMove where
  level := 4
  source := 27299
  destination := 1883
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7544 in the degree row witness data. -/
noncomputable def m7544 : CheckedMaskMove where
  level := 5
  source := 10347
  destination := 499
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7545 in the degree row witness data. -/
noncomputable def m7545 : CheckedMaskMove where
  level := 5
  source := 11339
  destination := 2419
  witness := ⟨#[1, 2, 0, 5, 4, 6, 3], #[2, 0, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7546 in the degree row witness data. -/
noncomputable def m7546 : CheckedMaskMove where
  level := 5
  source := 11339
  destination := 2419
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7547 in the degree row witness data. -/
noncomputable def m7547 : CheckedMaskMove where
  level := 5
  source := 11339
  destination := 2419
  witness := ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7548 in the degree row witness data. -/
noncomputable def m7548 : CheckedMaskMove where
  level := 5
  source := 11587
  destination := 499
  witness := ⟨#[2, 0, 1, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7549 in the degree row witness data. -/
noncomputable def m7549 : CheckedMaskMove where
  level := 5
  source := 11587
  destination := 499
  witness := ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7550 in the degree row witness data. -/
noncomputable def m7550 : CheckedMaskMove where
  level := 5
  source := 11587
  destination := 499
  witness := ⟨#[2, 0, 1, 4, 6, 3, 5], #[1, 2, 0, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7551 in the degree row witness data. -/
noncomputable def m7551 : CheckedMaskMove where
  level := 5
  source := 11587
  destination := 499
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7552 in the degree row witness data. -/
noncomputable def m7552 : CheckedMaskMove where
  level := 5
  source := 75883
  destination := 2553
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7553 in the degree row witness data. -/
noncomputable def m7553 : CheckedMaskMove where
  level := 5
  source := 76875
  destination := 39523
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7554 in the degree row witness data. -/
noncomputable def m7554 : CheckedMaskMove where
  level := 5
  source := 76875
  destination := 39523
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7555 in the degree row witness data. -/
noncomputable def m7555 : CheckedMaskMove where
  level := 5
  source := 76875
  destination := 39523
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7556 in the degree row witness data. -/
noncomputable def m7556 : CheckedMaskMove where
  level := 5
  source := 77123
  destination := 2553
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7557 in the degree row witness data. -/
noncomputable def m7557 : CheckedMaskMove where
  level := 5
  source := 77123
  destination := 2553
  witness := ⟨#[4, 0, 1, 2, 6, 3, 5], #[1, 2, 3, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7558 in the degree row witness data. -/
noncomputable def m7558 : CheckedMaskMove where
  level := 5
  source := 77123
  destination := 2553
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7559 in the degree row witness data. -/
noncomputable def m7559 : CheckedMaskMove where
  level := 5
  source := 142411
  destination := 6829
  witness := ⟨#[1, 3, 0, 4, 5, 6, 2], #[2, 0, 6, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7560 in the degree row witness data. -/
noncomputable def m7560 : CheckedMaskMove where
  level := 5
  source := 142659
  destination := 2925
  witness := ⟨#[4, 0, 1, 2, 6, 5, 3], #[1, 2, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7561 in the degree row witness data. -/
noncomputable def m7561 : CheckedMaskMove where
  level := 5
  source := 142659
  destination := 2925
  witness := ⟨#[4, 1, 0, 3, 5, 6, 2], #[2, 1, 6, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7562 in the degree row witness data. -/
noncomputable def m7562 : CheckedMaskMove where
  level := 5
  source := 207947
  destination := 43878
  witness := ⟨#[0, 3, 2, 1, 6, 5, 4], #[0, 3, 2, 1, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7563 in the degree row witness data. -/
noncomputable def m7563 : CheckedMaskMove where
  level := 5
  source := 208195
  destination := 6905
  witness := ⟨#[5, 0, 1, 2, 6, 3, 4], #[1, 2, 3, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7564 in the degree row witness data. -/
noncomputable def m7564 : CheckedMaskMove where
  level := 5
  source := 273483
  destination := 6829
  witness := ⟨#[3, 1, 0, 6, 2, 4, 5], #[2, 1, 4, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7565 in the degree row witness data. -/
noncomputable def m7565 : CheckedMaskMove where
  level := 5
  source := 273731
  destination := 2925
  witness := ⟨#[4, 0, 1, 5, 3, 2, 6], #[1, 2, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7566 in the degree row witness data. -/
noncomputable def m7566 : CheckedMaskMove where
  level := 5
  source := 273731
  destination := 2925
  witness := ⟨#[4, 1, 0, 6, 2, 3, 5], #[2, 1, 4, 5, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7567 in the degree row witness data. -/
noncomputable def m7567 : CheckedMaskMove where
  level := 5
  source := 339019
  destination := 43878
  witness := ⟨#[3, 0, 2, 5, 4, 1, 6], #[1, 5, 2, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7568 in the degree row witness data. -/
noncomputable def m7568 : CheckedMaskMove where
  level := 5
  source := 339267
  destination := 6905
  witness := ⟨#[5, 0, 1, 3, 4, 2, 6], #[1, 2, 5, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7569 in the degree row witness data. -/
noncomputable def m7569 : CheckedMaskMove where
  level := 5
  source := 403563
  destination := 42233
  witness := ⟨#[1, 6, 0, 5, 3, 4, 2], #[2, 0, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7570 in the degree row witness data. -/
noncomputable def m7570 : CheckedMaskMove where
  level := 5
  source := 404555
  destination := 44348
  witness := ⟨#[3, 4, 0, 6, 2, 5, 1], #[2, 6, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7571 in the degree row witness data. -/
noncomputable def m7571 : CheckedMaskMove where
  level := 5
  source := 404555
  destination := 44348
  witness := ⟨#[4, 3, 0, 5, 1, 6, 2], #[2, 4, 6, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7572 in the degree row witness data. -/
noncomputable def m7572 : CheckedMaskMove where
  level := 5
  source := 404803
  destination := 42233
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7573 in the degree row witness data. -/
noncomputable def m7573 : CheckedMaskMove where
  level := 5
  source := 404803
  destination := 42233
  witness := ⟨#[6, 0, 1, 3, 5, 2, 4], #[1, 2, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7574 in the degree row witness data. -/
noncomputable def m7574 : CheckedMaskMove where
  level := 5
  source := 404803
  destination := 42233
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7575 in the degree row witness data. -/
noncomputable def m7575 : CheckedMaskMove where
  level := 5
  source := 404803
  destination := 42233
  witness := ⟨#[6, 1, 0, 5, 3, 4, 2], #[2, 1, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7576 in the degree row witness data. -/
noncomputable def m7576 : CheckedMaskMove where
  level := 5
  source := 470091
  destination := 111980
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7577 in the degree row witness data. -/
noncomputable def m7577 : CheckedMaskMove where
  level := 5
  source := 470091
  destination := 111980
  witness := ⟨#[1, 2, 4, 3, 6, 0, 5], #[5, 0, 1, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7578 in the degree row witness data. -/
noncomputable def m7578 : CheckedMaskMove where
  level := 5
  source := 470091
  destination := 111980
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7579 in the degree row witness data. -/
noncomputable def m7579 : CheckedMaskMove where
  level := 5
  source := 470091
  destination := 111980
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7580 in the degree row witness data. -/
noncomputable def m7580 : CheckedMaskMove where
  level := 5
  source := 470339
  destination := 44281
  witness := ⟨#[6, 0, 1, 3, 5, 2, 4], #[1, 2, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7581 in the degree row witness data. -/
noncomputable def m7581 : CheckedMaskMove where
  level := 5
  source := 534635
  destination := 2553
  witness := ⟨#[1, 4, 0, 6, 2, 5, 3], #[2, 0, 4, 6, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7582 in the degree row witness data. -/
noncomputable def m7582 : CheckedMaskMove where
  level := 5
  source := 535627
  destination := 6581
  witness := ⟨#[1, 3, 0, 5, 4, 6, 2], #[2, 0, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7583 in the degree row witness data. -/
noncomputable def m7583 : CheckedMaskMove where
  level := 5
  source := 535627
  destination := 6581
  witness := ⟨#[3, 1, 0, 5, 2, 6, 4], #[2, 1, 4, 0, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7584 in the degree row witness data. -/
noncomputable def m7584 : CheckedMaskMove where
  level := 5
  source := 535627
  destination := 6581
  witness := ⟨#[3, 1, 0, 6, 2, 5, 4], #[2, 1, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7585 in the degree row witness data. -/
noncomputable def m7585 : CheckedMaskMove where
  level := 5
  source := 535875
  destination := 2553
  witness := ⟨#[4, 1, 0, 5, 2, 6, 3], #[2, 1, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7586 in the degree row witness data. -/
noncomputable def m7586 : CheckedMaskMove where
  level := 5
  source := 535875
  destination := 2553
  witness := ⟨#[4, 1, 0, 5, 3, 6, 2], #[2, 1, 6, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7587 in the degree row witness data. -/
noncomputable def m7587 : CheckedMaskMove where
  level := 5
  source := 535875
  destination := 2553
  witness := ⟨#[4, 1, 0, 6, 2, 5, 3], #[2, 1, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7588 in the degree row witness data. -/
noncomputable def m7588 : CheckedMaskMove where
  level := 5
  source := 600171
  destination := 42419
  witness := ⟨#[1, 6, 0, 2, 3, 5, 4], #[2, 0, 3, 4, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7589 in the degree row witness data. -/
noncomputable def m7589 : CheckedMaskMove where
  level := 5
  source := 600171
  destination := 42419
  witness := ⟨#[1, 6, 0, 5, 3, 2, 4], #[2, 0, 5, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7590 in the degree row witness data. -/
noncomputable def m7590 : CheckedMaskMove where
  level := 5
  source := 601163
  destination := 48690
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7591 in the degree row witness data. -/
noncomputable def m7591 : CheckedMaskMove where
  level := 5
  source := 601163
  destination := 48690
  witness := ⟨#[5, 0, 2, 3, 1, 4, 6], #[1, 4, 2, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7592 in the degree row witness data. -/
noncomputable def m7592 : CheckedMaskMove where
  level := 5
  source := 601163
  destination := 48690
  witness := ⟨#[5, 0, 2, 4, 1, 3, 6], #[1, 4, 2, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7593 in the degree row witness data. -/
noncomputable def m7593 : CheckedMaskMove where
  level := 5
  source := 601411
  destination := 42419
  witness := ⟨#[6, 0, 1, 3, 2, 4, 5], #[1, 2, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7594 in the degree row witness data. -/
noncomputable def m7594 : CheckedMaskMove where
  level := 5
  source := 601411
  destination := 42419
  witness := ⟨#[6, 0, 1, 3, 5, 4, 2], #[1, 2, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7595 in the degree row witness data. -/
noncomputable def m7595 : CheckedMaskMove where
  level := 5
  source := 601411
  destination := 42419
  witness := ⟨#[6, 1, 0, 5, 3, 2, 4], #[2, 1, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7596 in the degree row witness data. -/
noncomputable def m7596 : CheckedMaskMove where
  level := 5
  source := 666699
  destination := 7094
  witness := ⟨#[2, 3, 0, 5, 4, 6, 1], #[2, 6, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7597 in the degree row witness data. -/
noncomputable def m7597 : CheckedMaskMove where
  level := 5
  source := 666947
  destination := 6905
  witness := ⟨#[5, 1, 0, 4, 3, 6, 2], #[2, 1, 6, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7598 in the degree row witness data. -/
noncomputable def m7598 : CheckedMaskMove where
  level := 5
  source := 731243
  destination := 44467
  witness := ⟨#[1, 6, 0, 2, 4, 5, 3], #[2, 0, 3, 6, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7599 in the degree row witness data. -/
noncomputable def m7599 : CheckedMaskMove where
  level := 5
  source := 732235
  destination := 48756
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P019 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 7600 in the degree row witness data. -/
noncomputable def m7600 : CheckedMaskMove where
  level := 5
  source := 732483
  destination := 44467
  witness := ⟨#[6, 0, 1, 3, 5, 4, 2], #[1, 2, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7601 in the degree row witness data. -/
noncomputable def m7601 : CheckedMaskMove where
  level := 5
  source := 732483
  destination := 44467
  witness := ⟨#[6, 1, 0, 2, 4, 5, 3], #[2, 1, 3, 6, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7602 in the degree row witness data. -/
noncomputable def m7602 : CheckedMaskMove where
  level := 5
  source := 797771
  destination := 7094
  witness := ⟨#[3, 2, 0, 6, 1, 5, 4], #[2, 4, 1, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7603 in the degree row witness data. -/
noncomputable def m7603 : CheckedMaskMove where
  level := 5
  source := 798019
  destination := 6905
  witness := ⟨#[5, 1, 0, 6, 2, 4, 3], #[2, 1, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7604 in the degree row witness data. -/
noncomputable def m7604 : CheckedMaskMove where
  level := 5
  source := 863307
  destination := 48756
  witness := ⟨#[5, 1, 2, 4, 0, 3, 6], #[4, 1, 2, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7605 in the degree row witness data. -/
noncomputable def m7605 : CheckedMaskMove where
  level := 5
  source := 863555
  destination := 44467
  witness := ⟨#[6, 0, 1, 4, 2, 3, 5], #[1, 2, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7606 in the degree row witness data. -/
noncomputable def m7606 : CheckedMaskMove where
  level := 5
  source := 863555
  destination := 44467
  witness := ⟨#[6, 1, 0, 5, 3, 2, 4], #[2, 1, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7607 in the degree row witness data. -/
noncomputable def m7607 : CheckedMaskMove where
  level := 5
  source := 928843
  destination := 44412
  witness := ⟨#[3, 4, 0, 6, 2, 5, 1], #[2, 6, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7608 in the degree row witness data. -/
noncomputable def m7608 : CheckedMaskMove where
  level := 5
  source := 928843
  destination := 44412
  witness := ⟨#[4, 3, 0, 5, 1, 6, 2], #[2, 4, 6, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7609 in the degree row witness data. -/
noncomputable def m7609 : CheckedMaskMove where
  level := 5
  source := 929091
  destination := 44281
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7610 in the degree row witness data. -/
noncomputable def m7610 : CheckedMaskMove where
  level := 5
  source := 929091
  destination := 44281
  witness := ⟨#[6, 1, 0, 5, 3, 4, 2], #[2, 1, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7611 in the degree row witness data. -/
noncomputable def m7611 : CheckedMaskMove where
  level := 5
  source := 993387
  destination := 111989
  witness := ⟨#[1, 6, 0, 5, 4, 3, 2], #[2, 0, 6, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7612 in the degree row witness data. -/
noncomputable def m7612 : CheckedMaskMove where
  level := 5
  source := 994379
  destination := 120568
  witness := ⟨#[2, 6, 1, 5, 4, 3, 0], #[6, 2, 0, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7613 in the degree row witness data. -/
noncomputable def m7613 : CheckedMaskMove where
  level := 5
  source := 994379
  destination := 120568
  witness := ⟨#[3, 5, 1, 6, 4, 2, 0], #[6, 2, 5, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7614 in the degree row witness data. -/
noncomputable def m7614 : CheckedMaskMove where
  level := 5
  source := 994379
  destination := 120568
  witness := ⟨#[5, 3, 1, 2, 0, 6, 4], #[4, 2, 3, 1, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7615 in the degree row witness data. -/
noncomputable def m7615 : CheckedMaskMove where
  level := 5
  source := 994379
  destination := 120568
  witness := ⟨#[6, 2, 1, 3, 0, 5, 4], #[4, 2, 1, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7616 in the degree row witness data. -/
noncomputable def m7616 : CheckedMaskMove where
  level := 5
  source := 994627
  destination := 111989
  witness := ⟨#[6, 0, 1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7617 in the degree row witness data. -/
noncomputable def m7617 : CheckedMaskMove where
  level := 5
  source := 994627
  destination := 111989
  witness := ⟨#[6, 0, 1, 4, 5, 2, 3], #[1, 2, 5, 6, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7618 in the degree row witness data. -/
noncomputable def m7618 : CheckedMaskMove where
  level := 5
  source := 994627
  destination := 111989
  witness := ⟨#[6, 1, 0, 3, 2, 5, 4], #[2, 1, 4, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7619 in the degree row witness data. -/
noncomputable def m7619 : CheckedMaskMove where
  level := 5
  source := 994627
  destination := 111989
  witness := ⟨#[6, 1, 0, 5, 4, 3, 2], #[2, 1, 6, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7620 in the degree row witness data. -/
noncomputable def m7620 : CheckedMaskMove where
  level := 5
  source := 11587
  destination := 499
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7621 in the degree row witness data. -/
noncomputable def m7621 : CheckedMaskMove where
  level := 5
  source := 11587
  destination := 499
  witness := ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7622 in the degree row witness data. -/
noncomputable def m7622 : CheckedMaskMove where
  level := 5
  source := 601411
  destination := 42419
  witness := ⟨#[6, 1, 0, 2, 3, 5, 4], #[2, 1, 3, 4, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7623 in the degree row witness data. -/
noncomputable def m7623 : CheckedMaskMove where
  level := 5
  source := 470339
  destination := 44281
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7624 in the degree row witness data. -/
noncomputable def m7624 : CheckedMaskMove where
  level := 5
  source := 601411
  destination := 42419
  witness := ⟨#[6, 0, 1, 4, 2, 3, 5], #[1, 2, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7625 in the degree row witness data. -/
noncomputable def m7625 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7626 in the degree row witness data. -/
noncomputable def m7626 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7627 in the degree row witness data. -/
noncomputable def m7627 : CheckedMaskMove where
  level := 3
  source := 563
  destination := 185
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7628 in the degree row witness data. -/
noncomputable def m7628 : CheckedMaskMove where
  level := 4
  source := 3111
  destination := 123
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7629 in the degree row witness data. -/
noncomputable def m7629 : CheckedMaskMove where
  level := 4
  source := 7207
  destination := 701
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7630 in the degree row witness data. -/
noncomputable def m7630 : CheckedMaskMove where
  level := 4
  source := 11303
  destination := 701
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7631 in the degree row witness data. -/
noncomputable def m7631 : CheckedMaskMove where
  level := 4
  source := 15399
  destination := 958
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7632 in the degree row witness data. -/
noncomputable def m7632 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7633 in the degree row witness data. -/
noncomputable def m7633 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 3, 2, 5, 1, 4], #[0, 4, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7634 in the degree row witness data. -/
noncomputable def m7634 : CheckedMaskMove where
  level := 4
  source := 16551
  destination := 694
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7635 in the degree row witness data. -/
noncomputable def m7635 : CheckedMaskMove where
  level := 4
  source := 20527
  destination := 761
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7636 in the degree row witness data. -/
noncomputable def m7636 : CheckedMaskMove where
  level := 4
  source := 20527
  destination := 761
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7637 in the degree row witness data. -/
noncomputable def m7637 : CheckedMaskMove where
  level := 4
  source := 20647
  destination := 762
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7638 in the degree row witness data. -/
noncomputable def m7638 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7639 in the degree row witness data. -/
noncomputable def m7639 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7640 in the degree row witness data. -/
noncomputable def m7640 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7641 in the degree row witness data. -/
noncomputable def m7641 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7642 in the degree row witness data. -/
noncomputable def m7642 : CheckedMaskMove where
  level := 4
  source := 24743
  destination := 1881
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7643 in the degree row witness data. -/
noncomputable def m7643 : CheckedMaskMove where
  level := 4
  source := 28719
  destination := 5911
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7644 in the degree row witness data. -/
noncomputable def m7644 : CheckedMaskMove where
  level := 4
  source := 28719
  destination := 5911
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7645 in the degree row witness data. -/
noncomputable def m7645 : CheckedMaskMove where
  level := 4
  source := 28719
  destination := 5911
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7646 in the degree row witness data. -/
noncomputable def m7646 : CheckedMaskMove where
  level := 4
  source := 28719
  destination := 5911
  witness := ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7647 in the degree row witness data. -/
noncomputable def m7647 : CheckedMaskMove where
  level := 4
  source := 28839
  destination := 5941
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7648 in the degree row witness data. -/
noncomputable def m7648 : CheckedMaskMove where
  level := 3
  source := 563
  destination := 185
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7649 in the degree row witness data. -/
noncomputable def m7649 : CheckedMaskMove where
  level := 4
  source := 3171
  destination := 123
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7650 in the degree row witness data. -/
noncomputable def m7650 : CheckedMaskMove where
  level := 4
  source := 7267
  destination := 701
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7651 in the degree row witness data. -/
noncomputable def m7651 : CheckedMaskMove where
  level := 4
  source := 11363
  destination := 701
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7652 in the degree row witness data. -/
noncomputable def m7652 : CheckedMaskMove where
  level := 4
  source := 15459
  destination := 958
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7653 in the degree row witness data. -/
noncomputable def m7653 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7654 in the degree row witness data. -/
noncomputable def m7654 : CheckedMaskMove where
  level := 4
  source := 16611
  destination := 663
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7655 in the degree row witness data. -/
noncomputable def m7655 : CheckedMaskMove where
  level := 4
  source := 20587
  destination := 762
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7656 in the degree row witness data. -/
noncomputable def m7656 : CheckedMaskMove where
  level := 4
  source := 20707
  destination := 761
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7657 in the degree row witness data. -/
noncomputable def m7657 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7658 in the degree row witness data. -/
noncomputable def m7658 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7659 in the degree row witness data. -/
noncomputable def m7659 : CheckedMaskMove where
  level := 4
  source := 24743
  destination := 1881
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7660 in the degree row witness data. -/
noncomputable def m7660 : CheckedMaskMove where
  level := 4
  source := 24803
  destination := 926
  witness := ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7661 in the degree row witness data. -/
noncomputable def m7661 : CheckedMaskMove where
  level := 4
  source := 28779
  destination := 5941
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7662 in the degree row witness data. -/
noncomputable def m7662 : CheckedMaskMove where
  level := 4
  source := 28779
  destination := 5941
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7663 in the degree row witness data. -/
noncomputable def m7663 : CheckedMaskMove where
  level := 4
  source := 28839
  destination := 5941
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7664 in the degree row witness data. -/
noncomputable def m7664 : CheckedMaskMove where
  level := 4
  source := 28899
  destination := 5911
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7665 in the degree row witness data. -/
noncomputable def m7665 : CheckedMaskMove where
  level := 4
  source := 3175
  destination := 635
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7666 in the degree row witness data. -/
noncomputable def m7666 : CheckedMaskMove where
  level := 4
  source := 3175
  destination := 635
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7667 in the degree row witness data. -/
noncomputable def m7667 : CheckedMaskMove where
  level := 4
  source := 3619
  destination := 63
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7668 in the degree row witness data. -/
noncomputable def m7668 : CheckedMaskMove where
  level := 4
  source := 3619
  destination := 63
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7669 in the degree row witness data. -/
noncomputable def m7669 : CheckedMaskMove where
  level := 4
  source := 3619
  destination := 63
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7670 in the degree row witness data. -/
noncomputable def m7670 : CheckedMaskMove where
  level := 4
  source := 7271
  destination := 766
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7671 in the degree row witness data. -/
noncomputable def m7671 : CheckedMaskMove where
  level := 4
  source := 7271
  destination := 766
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7672 in the degree row witness data. -/
noncomputable def m7672 : CheckedMaskMove where
  level := 4
  source := 7715
  destination := 671
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7673 in the degree row witness data. -/
noncomputable def m7673 : CheckedMaskMove where
  level := 4
  source := 7715
  destination := 671
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7674 in the degree row witness data. -/
noncomputable def m7674 : CheckedMaskMove where
  level := 4
  source := 7715
  destination := 671
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7675 in the degree row witness data. -/
noncomputable def m7675 : CheckedMaskMove where
  level := 4
  source := 11367
  destination := 766
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7676 in the degree row witness data. -/
noncomputable def m7676 : CheckedMaskMove where
  level := 4
  source := 11367
  destination := 766
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7677 in the degree row witness data. -/
noncomputable def m7677 : CheckedMaskMove where
  level := 4
  source := 11811
  destination := 671
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7678 in the degree row witness data. -/
noncomputable def m7678 : CheckedMaskMove where
  level := 4
  source := 11811
  destination := 671
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7679 in the degree row witness data. -/
noncomputable def m7679 : CheckedMaskMove where
  level := 4
  source := 15463
  destination := 1022
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7680 in the degree row witness data. -/
noncomputable def m7680 : CheckedMaskMove where
  level := 4
  source := 15463
  destination := 1022
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7681 in the degree row witness data. -/
noncomputable def m7681 : CheckedMaskMove where
  level := 4
  source := 15463
  destination := 1022
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7682 in the degree row witness data. -/
noncomputable def m7682 : CheckedMaskMove where
  level := 4
  source := 15463
  destination := 1022
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7683 in the degree row witness data. -/
noncomputable def m7683 : CheckedMaskMove where
  level := 4
  source := 15907
  destination := 927
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7684 in the degree row witness data. -/
noncomputable def m7684 : CheckedMaskMove where
  level := 4
  source := 15907
  destination := 927
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7685 in the degree row witness data. -/
noncomputable def m7685 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7686 in the degree row witness data. -/
noncomputable def m7686 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7687 in the degree row witness data. -/
noncomputable def m7687 : CheckedMaskMove where
  level := 4
  source := 16615
  destination := 923
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7688 in the degree row witness data. -/
noncomputable def m7688 : CheckedMaskMove where
  level := 4
  source := 16615
  destination := 923
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7689 in the degree row witness data. -/
noncomputable def m7689 : CheckedMaskMove where
  level := 4
  source := 16939
  destination := 694
  witness := ⟨#[2, 3, 0, 5, 1, 4], #[2, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7690 in the degree row witness data. -/
noncomputable def m7690 : CheckedMaskMove where
  level := 4
  source := 17059
  destination := 694
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7691 in the degree row witness data. -/
noncomputable def m7691 : CheckedMaskMove where
  level := 4
  source := 20591
  destination := 1781
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7692 in the degree row witness data. -/
noncomputable def m7692 : CheckedMaskMove where
  level := 4
  source := 20711
  destination := 1781
  witness := ⟨#[2, 1, 4, 3, 0, 5], #[4, 1, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7693 in the degree row witness data. -/
noncomputable def m7693 : CheckedMaskMove where
  level := 4
  source := 21035
  destination := 762
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7694 in the degree row witness data. -/
noncomputable def m7694 : CheckedMaskMove where
  level := 4
  source := 21155
  destination := 762
  witness := ⟨#[3, 2, 1, 4, 0, 5], #[4, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7695 in the degree row witness data. -/
noncomputable def m7695 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7696 in the degree row witness data. -/
noncomputable def m7696 : CheckedMaskMove where
  level := 4
  source := 24807
  destination := 1885
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7697 in the degree row witness data. -/
noncomputable def m7697 : CheckedMaskMove where
  level := 4
  source := 25131
  destination := 1881
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7698 in the degree row witness data. -/
noncomputable def m7698 : CheckedMaskMove where
  level := 4
  source := 25131
  destination := 1881
  witness := ⟨#[1, 5, 0, 4, 3, 2], #[2, 0, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7699 in the degree row witness data. -/
noncomputable def m7699 : CheckedMaskMove where
  level := 4
  source := 25251
  destination := 1881
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7700 in the degree row witness data. -/
noncomputable def m7700 : CheckedMaskMove where
  level := 4
  source := 28779
  destination := 5941
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7701 in the degree row witness data. -/
noncomputable def m7701 : CheckedMaskMove where
  level := 4
  source := 28783
  destination := 5943
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7702 in the degree row witness data. -/
noncomputable def m7702 : CheckedMaskMove where
  level := 4
  source := 28783
  destination := 5943
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7703 in the degree row witness data. -/
noncomputable def m7703 : CheckedMaskMove where
  level := 4
  source := 28903
  destination := 5943
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7704 in the degree row witness data. -/
noncomputable def m7704 : CheckedMaskMove where
  level := 4
  source := 29227
  destination := 5941
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7705 in the degree row witness data. -/
noncomputable def m7705 : CheckedMaskMove where
  level := 4
  source := 29227
  destination := 5941
  witness := ⟨#[1, 5, 0, 3, 2, 4], #[2, 0, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7706 in the degree row witness data. -/
noncomputable def m7706 : CheckedMaskMove where
  level := 4
  source := 29347
  destination := 5941
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7707 in the degree row witness data. -/
noncomputable def m7707 : CheckedMaskMove where
  level := 4
  source := 3619
  destination := 63
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7708 in the degree row witness data. -/
noncomputable def m7708 : CheckedMaskMove where
  level := 4
  source := 3623
  destination := 127
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7709 in the degree row witness data. -/
noncomputable def m7709 : CheckedMaskMove where
  level := 4
  source := 3623
  destination := 127
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7710 in the degree row witness data. -/
noncomputable def m7710 : CheckedMaskMove where
  level := 4
  source := 7715
  destination := 671
  witness := ⟨#[1, 4, 0, 3, 2, 5], #[2, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7711 in the degree row witness data. -/
noncomputable def m7711 : CheckedMaskMove where
  level := 4
  source := 7715
  destination := 671
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7712 in the degree row witness data. -/
noncomputable def m7712 : CheckedMaskMove where
  level := 4
  source := 7715
  destination := 671
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7713 in the degree row witness data. -/
noncomputable def m7713 : CheckedMaskMove where
  level := 4
  source := 7715
  destination := 671
  witness := ⟨#[4, 1, 0, 3, 2, 5], #[2, 1, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7714 in the degree row witness data. -/
noncomputable def m7714 : CheckedMaskMove where
  level := 4
  source := 7719
  destination := 703
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7715 in the degree row witness data. -/
noncomputable def m7715 : CheckedMaskMove where
  level := 4
  source := 7719
  destination := 703
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7716 in the degree row witness data. -/
noncomputable def m7716 : CheckedMaskMove where
  level := 4
  source := 11811
  destination := 671
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7717 in the degree row witness data. -/
noncomputable def m7717 : CheckedMaskMove where
  level := 4
  source := 11811
  destination := 671
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7718 in the degree row witness data. -/
noncomputable def m7718 : CheckedMaskMove where
  level := 4
  source := 11815
  destination := 703
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7719 in the degree row witness data. -/
noncomputable def m7719 : CheckedMaskMove where
  level := 4
  source := 11815
  destination := 703
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7720 in the degree row witness data. -/
noncomputable def m7720 : CheckedMaskMove where
  level := 4
  source := 15911
  destination := 959
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7721 in the degree row witness data. -/
noncomputable def m7721 : CheckedMaskMove where
  level := 4
  source := 16943
  destination := 923
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7722 in the degree row witness data. -/
noncomputable def m7722 : CheckedMaskMove where
  level := 4
  source := 16943
  destination := 923
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7723 in the degree row witness data. -/
noncomputable def m7723 : CheckedMaskMove where
  level := 4
  source := 17063
  destination := 1780
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7724 in the degree row witness data. -/
noncomputable def m7724 : CheckedMaskMove where
  level := 4
  source := 21039
  destination := 1781
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7725 in the degree row witness data. -/
noncomputable def m7725 : CheckedMaskMove where
  level := 4
  source := 21159
  destination := 1788
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7726 in the degree row witness data. -/
noncomputable def m7726 : CheckedMaskMove where
  level := 4
  source := 25135
  destination := 1885
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7727 in the degree row witness data. -/
noncomputable def m7727 : CheckedMaskMove where
  level := 4
  source := 25251
  destination := 1881
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7728 in the degree row witness data. -/
noncomputable def m7728 : CheckedMaskMove where
  level := 4
  source := 25255
  destination := 5948
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7729 in the degree row witness data. -/
noncomputable def m7729 : CheckedMaskMove where
  level := 4
  source := 25255
  destination := 5948
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7730 in the degree row witness data. -/
noncomputable def m7730 : CheckedMaskMove where
  level := 4
  source := 29227
  destination := 5941
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7731 in the degree row witness data. -/
noncomputable def m7731 : CheckedMaskMove where
  level := 4
  source := 29231
  destination := 5943
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7732 in the degree row witness data. -/
noncomputable def m7732 : CheckedMaskMove where
  level := 4
  source := 29231
  destination := 5943
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7733 in the degree row witness data. -/
noncomputable def m7733 : CheckedMaskMove where
  level := 4
  source := 29347
  destination := 5941
  witness := ⟨#[5, 1, 0, 3, 2, 4], #[2, 1, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7734 in the degree row witness data. -/
noncomputable def m7734 : CheckedMaskMove where
  level := 4
  source := 29351
  destination := 5949
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7735 in the degree row witness data. -/
noncomputable def m7735 : CheckedMaskMove where
  level := 4
  source := 3683
  destination := 127
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7736 in the degree row witness data. -/
noncomputable def m7736 : CheckedMaskMove where
  level := 4
  source := 3683
  destination := 127
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7737 in the degree row witness data. -/
noncomputable def m7737 : CheckedMaskMove where
  level := 4
  source := 3687
  destination := 639
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7738 in the degree row witness data. -/
noncomputable def m7738 : CheckedMaskMove where
  level := 4
  source := 3687
  destination := 639
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7739 in the degree row witness data. -/
noncomputable def m7739 : CheckedMaskMove where
  level := 4
  source := 7779
  destination := 703
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7740 in the degree row witness data. -/
noncomputable def m7740 : CheckedMaskMove where
  level := 4
  source := 7779
  destination := 703
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7741 in the degree row witness data. -/
noncomputable def m7741 : CheckedMaskMove where
  level := 4
  source := 7783
  destination := 767
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7742 in the degree row witness data. -/
noncomputable def m7742 : CheckedMaskMove where
  level := 4
  source := 7783
  destination := 767
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7743 in the degree row witness data. -/
noncomputable def m7743 : CheckedMaskMove where
  level := 4
  source := 11875
  destination := 703
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7744 in the degree row witness data. -/
noncomputable def m7744 : CheckedMaskMove where
  level := 4
  source := 11875
  destination := 703
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7745 in the degree row witness data. -/
noncomputable def m7745 : CheckedMaskMove where
  level := 4
  source := 11879
  destination := 767
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7746 in the degree row witness data. -/
noncomputable def m7746 : CheckedMaskMove where
  level := 4
  source := 11879
  destination := 767
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7747 in the degree row witness data. -/
noncomputable def m7747 : CheckedMaskMove where
  level := 4
  source := 15971
  destination := 959
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7748 in the degree row witness data. -/
noncomputable def m7748 : CheckedMaskMove where
  level := 4
  source := 15975
  destination := 1023
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7749 in the degree row witness data. -/
noncomputable def m7749 : CheckedMaskMove where
  level := 4
  source := 15975
  destination := 1023
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7750 in the degree row witness data. -/
noncomputable def m7750 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7751 in the degree row witness data. -/
noncomputable def m7751 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 2, 1, 4, 0, 5], #[4, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7752 in the degree row witness data. -/
noncomputable def m7752 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7753 in the degree row witness data. -/
noncomputable def m7753 : CheckedMaskMove where
  level := 4
  source := 17123
  destination := 923
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7754 in the degree row witness data. -/
noncomputable def m7754 : CheckedMaskMove where
  level := 4
  source := 17127
  destination := 5873
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7755 in the degree row witness data. -/
noncomputable def m7755 : CheckedMaskMove where
  level := 4
  source := 21099
  destination := 1788
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7756 in the degree row witness data. -/
noncomputable def m7756 : CheckedMaskMove where
  level := 4
  source := 21099
  destination := 1788
  witness := ⟨#[3, 2, 1, 4, 0, 5], #[4, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7757 in the degree row witness data. -/
noncomputable def m7757 : CheckedMaskMove where
  level := 4
  source := 21099
  destination := 1788
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7758 in the degree row witness data. -/
noncomputable def m7758 : CheckedMaskMove where
  level := 4
  source := 21099
  destination := 1788
  witness := ⟨#[4, 2, 1, 3, 0, 5], #[4, 2, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7759 in the degree row witness data. -/
noncomputable def m7759 : CheckedMaskMove where
  level := 4
  source := 21103
  destination := 5875
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7760 in the degree row witness data. -/
noncomputable def m7760 : CheckedMaskMove where
  level := 4
  source := 21219
  destination := 1781
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7761 in the degree row witness data. -/
noncomputable def m7761 : CheckedMaskMove where
  level := 4
  source := 21223
  destination := 5875
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7762 in the degree row witness data. -/
noncomputable def m7762 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7763 in the degree row witness data. -/
noncomputable def m7763 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7764 in the degree row witness data. -/
noncomputable def m7764 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7765 in the degree row witness data. -/
noncomputable def m7765 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7766 in the degree row witness data. -/
noncomputable def m7766 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7767 in the degree row witness data. -/
noncomputable def m7767 : CheckedMaskMove where
  level := 4
  source := 25255
  destination := 5948
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7768 in the degree row witness data. -/
noncomputable def m7768 : CheckedMaskMove where
  level := 4
  source := 25315
  destination := 1885
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7769 in the degree row witness data. -/
noncomputable def m7769 : CheckedMaskMove where
  level := 4
  source := 25319
  destination := 5950
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7770 in the degree row witness data. -/
noncomputable def m7770 : CheckedMaskMove where
  level := 4
  source := 29291
  destination := 5949
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7771 in the degree row witness data. -/
noncomputable def m7771 : CheckedMaskMove where
  level := 4
  source := 29291
  destination := 5949
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7772 in the degree row witness data. -/
noncomputable def m7772 : CheckedMaskMove where
  level := 4
  source := 29295
  destination := 5951
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7773 in the degree row witness data. -/
noncomputable def m7773 : CheckedMaskMove where
  level := 4
  source := 29351
  destination := 5949
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7774 in the degree row witness data. -/
noncomputable def m7774 : CheckedMaskMove where
  level := 4
  source := 29411
  destination := 5943
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7775 in the degree row witness data. -/
noncomputable def m7775 : CheckedMaskMove where
  level := 4
  source := 29411
  destination := 5943
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7776 in the degree row witness data. -/
noncomputable def m7776 : CheckedMaskMove where
  level := 4
  source := 29415
  destination := 5951
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7777 in the degree row witness data. -/
noncomputable def m7777 : CheckedMaskMove where
  level := 4
  source := 3619
  destination := 63
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7778 in the degree row witness data. -/
noncomputable def m7778 : CheckedMaskMove where
  level := 4
  source := 3687
  destination := 639
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7779 in the degree row witness data. -/
noncomputable def m7779 : CheckedMaskMove where
  level := 4
  source := 3687
  destination := 639
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7780 in the degree row witness data. -/
noncomputable def m7780 : CheckedMaskMove where
  level := 4
  source := 3687
  destination := 639
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7781 in the degree row witness data. -/
noncomputable def m7781 : CheckedMaskMove where
  level := 4
  source := 3687
  destination := 639
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7782 in the degree row witness data. -/
noncomputable def m7782 : CheckedMaskMove where
  level := 4
  source := 11811
  destination := 671
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7783 in the degree row witness data. -/
noncomputable def m7783 : CheckedMaskMove where
  level := 4
  source := 15975
  destination := 1023
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7784 in the degree row witness data. -/
noncomputable def m7784 : CheckedMaskMove where
  level := 4
  source := 15975
  destination := 1023
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7785 in the degree row witness data. -/
noncomputable def m7785 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7786 in the degree row witness data. -/
noncomputable def m7786 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7787 in the degree row witness data. -/
noncomputable def m7787 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7788 in the degree row witness data. -/
noncomputable def m7788 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7789 in the degree row witness data. -/
noncomputable def m7789 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7790 in the degree row witness data. -/
noncomputable def m7790 : CheckedMaskMove where
  level := 4
  source := 17127
  destination := 5873
  witness := ⟨#[2, 1, 4, 3, 0, 5], #[4, 1, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7791 in the degree row witness data. -/
noncomputable def m7791 : CheckedMaskMove where
  level := 4
  source := 17971
  destination := 701
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7792 in the degree row witness data. -/
noncomputable def m7792 : CheckedMaskMove where
  level := 4
  source := 18211
  destination := 701
  witness := ⟨#[4, 1, 0, 5, 3, 2], #[2, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7793 in the degree row witness data. -/
noncomputable def m7793 : CheckedMaskMove where
  level := 4
  source := 20003
  destination := 671
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7794 in the degree row witness data. -/
noncomputable def m7794 : CheckedMaskMove where
  level := 4
  source := 20003
  destination := 671
  witness := ⟨#[2, 3, 0, 5, 4, 1], #[2, 5, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7795 in the degree row witness data. -/
noncomputable def m7795 : CheckedMaskMove where
  level := 4
  source := 20003
  destination := 671
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7796 in the degree row witness data. -/
noncomputable def m7796 : CheckedMaskMove where
  level := 4
  source := 21103
  destination := 5875
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7797 in the degree row witness data. -/
noncomputable def m7797 : CheckedMaskMove where
  level := 4
  source := 21103
  destination := 5875
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7798 in the degree row witness data. -/
noncomputable def m7798 : CheckedMaskMove where
  level := 4
  source := 21103
  destination := 5875
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7799 in the degree row witness data. -/
noncomputable def m7799 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7800 in the degree row witness data. -/
noncomputable def m7800 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7801 in the degree row witness data. -/
noncomputable def m7801 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7802 in the degree row witness data. -/
noncomputable def m7802 : CheckedMaskMove where
  level := 4
  source := 25319
  destination := 5950
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7803 in the degree row witness data. -/
noncomputable def m7803 : CheckedMaskMove where
  level := 4
  source := 25319
  destination := 5950
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7804 in the degree row witness data. -/
noncomputable def m7804 : CheckedMaskMove where
  level := 4
  source := 26163
  destination := 958
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7805 in the degree row witness data. -/
noncomputable def m7805 : CheckedMaskMove where
  level := 4
  source := 26403
  destination := 958
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7806 in the degree row witness data. -/
noncomputable def m7806 : CheckedMaskMove where
  level := 4
  source := 28195
  destination := 927
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7807 in the degree row witness data. -/
noncomputable def m7807 : CheckedMaskMove where
  level := 4
  source := 28195
  destination := 927
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7808 in the degree row witness data. -/
noncomputable def m7808 : CheckedMaskMove where
  level := 4
  source := 29295
  destination := 5951
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7809 in the degree row witness data. -/
noncomputable def m7809 : CheckedMaskMove where
  level := 4
  source := 29415
  destination := 5951
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7810 in the degree row witness data. -/
noncomputable def m7810 : CheckedMaskMove where
  level := 5
  source := 30787
  destination := 127
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7811 in the degree row witness data. -/
noncomputable def m7811 : CheckedMaskMove where
  level := 5
  source := 30787
  destination := 127
  witness := ⟨#[1, 2, 0, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7812 in the degree row witness data. -/
noncomputable def m7812 : CheckedMaskMove where
  level := 5
  source := 30787
  destination := 127
  witness := ⟨#[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7813 in the degree row witness data. -/
noncomputable def m7813 : CheckedMaskMove where
  level := 5
  source := 96323
  destination := 2367
  witness := ⟨#[1, 4, 0, 2, 5, 3, 6], #[2, 0, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7814 in the degree row witness data. -/
noncomputable def m7814 : CheckedMaskMove where
  level := 5
  source := 96323
  destination := 2367
  witness := ⟨#[2, 3, 0, 4, 5, 1, 6], #[2, 5, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7815 in the degree row witness data. -/
noncomputable def m7815 : CheckedMaskMove where
  level := 5
  source := 96323
  destination := 2367
  witness := ⟨#[4, 1, 0, 2, 5, 3, 6], #[2, 1, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7816 in the degree row witness data. -/
noncomputable def m7816 : CheckedMaskMove where
  level := 5
  source := 161859
  destination := 2367
  witness := ⟨#[1, 4, 0, 2, 5, 6, 3], #[2, 0, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7817 in the degree row witness data. -/
noncomputable def m7817 : CheckedMaskMove where
  level := 5
  source := 161859
  destination := 2367
  witness := ⟨#[1, 4, 0, 2, 6, 5, 3], #[2, 0, 3, 6, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7818 in the degree row witness data. -/
noncomputable def m7818 : CheckedMaskMove where
  level := 5
  source := 161859
  destination := 2367
  witness := ⟨#[4, 1, 0, 2, 5, 6, 3], #[2, 1, 3, 6, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7819 in the degree row witness data. -/
noncomputable def m7819 : CheckedMaskMove where
  level := 5
  source := 227395
  destination := 2879
  witness := ⟨#[2, 3, 0, 1, 6, 4, 5], #[2, 3, 0, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7820 in the degree row witness data. -/
noncomputable def m7820 : CheckedMaskMove where
  level := 5
  source := 227395
  destination := 2879
  witness := ⟨#[3, 2, 0, 1, 6, 4, 5], #[2, 3, 1, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7821 in the degree row witness data. -/
noncomputable def m7821 : CheckedMaskMove where
  level := 5
  source := 292931
  destination := 2367
  witness := ⟨#[1, 4, 0, 5, 2, 3, 6], #[2, 0, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7822 in the degree row witness data. -/
noncomputable def m7822 : CheckedMaskMove where
  level := 5
  source := 292931
  destination := 2367
  witness := ⟨#[2, 3, 0, 5, 4, 1, 6], #[2, 5, 0, 1, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7823 in the degree row witness data. -/
noncomputable def m7823 : CheckedMaskMove where
  level := 5
  source := 292931
  destination := 2367
  witness := ⟨#[4, 1, 0, 5, 2, 3, 6], #[2, 1, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7824 in the degree row witness data. -/
noncomputable def m7824 : CheckedMaskMove where
  level := 5
  source := 358467
  destination := 2879
  witness := ⟨#[2, 3, 0, 4, 5, 1, 6], #[2, 5, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7825 in the degree row witness data. -/
noncomputable def m7825 : CheckedMaskMove where
  level := 5
  source := 358467
  destination := 2879
  witness := ⟨#[3, 2, 0, 4, 5, 1, 6], #[2, 5, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7826 in the degree row witness data. -/
noncomputable def m7826 : CheckedMaskMove where
  level := 5
  source := 424003
  destination := 42047
  witness := ⟨#[1, 6, 0, 2, 3, 4, 5], #[2, 0, 3, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7827 in the degree row witness data. -/
noncomputable def m7827 : CheckedMaskMove where
  level := 5
  source := 424003
  destination := 42047
  witness := ⟨#[5, 2, 0, 3, 6, 1, 4], #[2, 5, 1, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7828 in the degree row witness data. -/
noncomputable def m7828 : CheckedMaskMove where
  level := 5
  source := 424003
  destination := 42047
  witness := ⟨#[6, 1, 0, 2, 3, 4, 5], #[2, 1, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7829 in the degree row witness data. -/
noncomputable def m7829 : CheckedMaskMove where
  level := 5
  source := 489539
  destination := 42111
  witness := ⟨#[3, 4, 0, 2, 6, 1, 5], #[2, 5, 3, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7830 in the degree row witness data. -/
noncomputable def m7830 : CheckedMaskMove where
  level := 5
  source := 489539
  destination := 42111
  witness := ⟨#[4, 3, 0, 2, 6, 1, 5], #[2, 5, 3, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7831 in the degree row witness data. -/
noncomputable def m7831 : CheckedMaskMove where
  level := 5
  source := 555075
  destination := 2367
  witness := ⟨#[1, 4, 0, 5, 2, 6, 3], #[2, 0, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7832 in the degree row witness data. -/
noncomputable def m7832 : CheckedMaskMove where
  level := 5
  source := 555075
  destination := 2367
  witness := ⟨#[1, 4, 0, 6, 2, 5, 3], #[2, 0, 4, 6, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7833 in the degree row witness data. -/
noncomputable def m7833 : CheckedMaskMove where
  level := 5
  source := 555075
  destination := 2367
  witness := ⟨#[4, 1, 0, 5, 2, 6, 3], #[2, 1, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7834 in the degree row witness data. -/
noncomputable def m7834 : CheckedMaskMove where
  level := 5
  source := 620611
  destination := 42047
  witness := ⟨#[1, 6, 0, 3, 2, 4, 5], #[2, 0, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7835 in the degree row witness data. -/
noncomputable def m7835 : CheckedMaskMove where
  level := 5
  source := 620611
  destination := 42047
  witness := ⟨#[5, 2, 0, 6, 3, 1, 4], #[2, 5, 1, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7836 in the degree row witness data. -/
noncomputable def m7836 : CheckedMaskMove where
  level := 5
  source := 620611
  destination := 42047
  witness := ⟨#[6, 1, 0, 3, 2, 4, 5], #[2, 1, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7837 in the degree row witness data. -/
noncomputable def m7837 : CheckedMaskMove where
  level := 5
  source := 686147
  destination := 2879
  witness := ⟨#[2, 3, 0, 4, 5, 6, 1], #[2, 6, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7838 in the degree row witness data. -/
noncomputable def m7838 : CheckedMaskMove where
  level := 5
  source := 686147
  destination := 2879
  witness := ⟨#[3, 2, 0, 4, 5, 6, 1], #[2, 6, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7839 in the degree row witness data. -/
noncomputable def m7839 : CheckedMaskMove where
  level := 5
  source := 751683
  destination := 42111
  witness := ⟨#[3, 4, 0, 1, 5, 6, 2], #[2, 3, 6, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7840 in the degree row witness data. -/
noncomputable def m7840 : CheckedMaskMove where
  level := 5
  source := 751683
  destination := 42111
  witness := ⟨#[3, 4, 0, 2, 6, 5, 1], #[2, 6, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7841 in the degree row witness data. -/
noncomputable def m7841 : CheckedMaskMove where
  level := 5
  source := 751683
  destination := 42111
  witness := ⟨#[4, 3, 0, 1, 5, 6, 2], #[2, 3, 6, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7842 in the degree row witness data. -/
noncomputable def m7842 : CheckedMaskMove where
  level := 5
  source := 817219
  destination := 2879
  witness := ⟨#[2, 3, 0, 6, 1, 4, 5], #[2, 4, 0, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7843 in the degree row witness data. -/
noncomputable def m7843 : CheckedMaskMove where
  level := 5
  source := 817219
  destination := 2879
  witness := ⟨#[3, 2, 0, 6, 1, 4, 5], #[2, 4, 1, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7844 in the degree row witness data. -/
noncomputable def m7844 : CheckedMaskMove where
  level := 5
  source := 882755
  destination := 42111
  witness := ⟨#[3, 4, 0, 6, 2, 1, 5], #[2, 5, 4, 0, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7845 in the degree row witness data. -/
noncomputable def m7845 : CheckedMaskMove where
  level := 5
  source := 882755
  destination := 42111
  witness := ⟨#[4, 3, 0, 6, 2, 1, 5], #[2, 5, 4, 1, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7846 in the degree row witness data. -/
noncomputable def m7846 : CheckedMaskMove where
  level := 5
  source := 948291
  destination := 42111
  witness := ⟨#[3, 4, 0, 5, 1, 6, 2], #[2, 4, 6, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7847 in the degree row witness data. -/
noncomputable def m7847 : CheckedMaskMove where
  level := 5
  source := 948291
  destination := 42111
  witness := ⟨#[3, 4, 0, 6, 2, 5, 1], #[2, 6, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7848 in the degree row witness data. -/
noncomputable def m7848 : CheckedMaskMove where
  level := 5
  source := 948291
  destination := 42111
  witness := ⟨#[4, 3, 0, 5, 1, 6, 2], #[2, 4, 6, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7849 in the degree row witness data. -/
noncomputable def m7849 : CheckedMaskMove where
  level := 5
  source := 1013827
  destination := 58943
  witness := ⟨#[3, 4, 0, 1, 2, 5, 6], #[2, 3, 4, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7850 in the degree row witness data. -/
noncomputable def m7850 : CheckedMaskMove where
  level := 5
  source := 1013827
  destination := 58943
  witness := ⟨#[3, 4, 0, 5, 6, 1, 2], #[2, 5, 6, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7851 in the degree row witness data. -/
noncomputable def m7851 : CheckedMaskMove where
  level := 5
  source := 1013827
  destination := 58943
  witness := ⟨#[4, 3, 0, 1, 2, 5, 6], #[2, 3, 4, 1, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7852 in the degree row witness data. -/
noncomputable def m7852 : CheckedMaskMove where
  level := 5
  source := 1054803
  destination := 2422
  witness := ⟨#[2, 3, 0, 5, 6, 1, 4], #[2, 5, 0, 1, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7853 in the degree row witness data. -/
noncomputable def m7853 : CheckedMaskMove where
  level := 5
  source := 1055299
  destination := 2422
  witness := ⟨#[3, 2, 0, 5, 6, 1, 4], #[2, 5, 1, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7854 in the degree row witness data. -/
noncomputable def m7854 : CheckedMaskMove where
  level := 5
  source := 1120339
  destination := 2926
  witness := ⟨#[2, 3, 0, 4, 6, 1, 5], #[2, 5, 0, 1, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7855 in the degree row witness data. -/
noncomputable def m7855 : CheckedMaskMove where
  level := 5
  source := 1120835
  destination := 2926
  witness := ⟨#[3, 2, 0, 4, 6, 1, 5], #[2, 5, 1, 0, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7856 in the degree row witness data. -/
noncomputable def m7856 : CheckedMaskMove where
  level := 5
  source := 1185875
  destination := 6841
  witness := ⟨#[1, 5, 0, 4, 6, 3, 2], #[2, 0, 6, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7857 in the degree row witness data. -/
noncomputable def m7857 : CheckedMaskMove where
  level := 5
  source := 1186371
  destination := 6841
  witness := ⟨#[5, 1, 0, 4, 6, 3, 2], #[2, 1, 6, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7858 in the degree row witness data. -/
noncomputable def m7858 : CheckedMaskMove where
  level := 5
  source := 1251411
  destination := 39541
  witness := ⟨#[1, 5, 0, 3, 6, 2, 4], #[2, 0, 5, 3, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7859 in the degree row witness data. -/
noncomputable def m7859 : CheckedMaskMove where
  level := 5
  source := 1251907
  destination := 39541
  witness := ⟨#[5, 1, 0, 3, 6, 2, 4], #[2, 1, 5, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7860 in the degree row witness data. -/
noncomputable def m7860 : CheckedMaskMove where
  level := 5
  source := 1316947
  destination := 2926
  witness := ⟨#[2, 3, 0, 6, 4, 1, 5], #[2, 5, 0, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7861 in the degree row witness data. -/
noncomputable def m7861 : CheckedMaskMove where
  level := 5
  source := 1317443
  destination := 2926
  witness := ⟨#[3, 2, 0, 6, 4, 1, 5], #[2, 5, 1, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7862 in the degree row witness data. -/
noncomputable def m7862 : CheckedMaskMove where
  level := 5
  source := 1382483
  destination := 3066
  witness := ⟨#[2, 3, 1, 4, 5, 0, 6], #[5, 2, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7863 in the degree row witness data. -/
noncomputable def m7863 : CheckedMaskMove where
  level := 5
  source := 1382979
  destination := 3066
  witness := ⟨#[3, 2, 1, 4, 5, 0, 6], #[5, 2, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7864 in the degree row witness data. -/
noncomputable def m7864 : CheckedMaskMove where
  level := 5
  source := 1448019
  destination := 42234
  witness := ⟨#[2, 5, 0, 4, 6, 1, 3], #[2, 5, 0, 6, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7865 in the degree row witness data. -/
noncomputable def m7865 : CheckedMaskMove where
  level := 5
  source := 1448515
  destination := 42234
  witness := ⟨#[5, 2, 0, 4, 6, 1, 3], #[2, 5, 1, 6, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7866 in the degree row witness data. -/
noncomputable def m7866 : CheckedMaskMove where
  level := 5
  source := 1513555
  destination := 42486
  witness := ⟨#[2, 5, 0, 3, 6, 1, 4], #[2, 5, 0, 3, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7867 in the degree row witness data. -/
noncomputable def m7867 : CheckedMaskMove where
  level := 5
  source := 1513555
  destination := 42486
  witness := ⟨#[3, 4, 1, 2, 6, 0, 5], #[5, 2, 3, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7868 in the degree row witness data. -/
noncomputable def m7868 : CheckedMaskMove where
  level := 5
  source := 1514051
  destination := 42486
  witness := ⟨#[5, 2, 0, 3, 6, 1, 4], #[2, 5, 1, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7869 in the degree row witness data. -/
noncomputable def m7869 : CheckedMaskMove where
  level := 5
  source := 1579091
  destination := 6841
  witness := ⟨#[1, 5, 0, 6, 4, 3, 2], #[2, 0, 6, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7870 in the degree row witness data. -/
noncomputable def m7870 : CheckedMaskMove where
  level := 5
  source := 1579587
  destination := 6841
  witness := ⟨#[5, 1, 0, 6, 4, 3, 2], #[2, 1, 6, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7871 in the degree row witness data. -/
noncomputable def m7871 : CheckedMaskMove where
  level := 5
  source := 1644627
  destination := 42234
  witness := ⟨#[2, 5, 0, 6, 4, 1, 3], #[2, 5, 0, 6, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7872 in the degree row witness data. -/
noncomputable def m7872 : CheckedMaskMove where
  level := 5
  source := 1645123
  destination := 42234
  witness := ⟨#[5, 2, 0, 6, 4, 1, 3], #[2, 5, 1, 6, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7873 in the degree row witness data. -/
noncomputable def m7873 : CheckedMaskMove where
  level := 5
  source := 1710163
  destination := 7866
  witness := ⟨#[2, 4, 0, 5, 6, 3, 1], #[2, 6, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7874 in the degree row witness data. -/
noncomputable def m7874 : CheckedMaskMove where
  level := 5
  source := 1710659
  destination := 7866
  witness := ⟨#[4, 2, 0, 5, 6, 3, 1], #[2, 6, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7875 in the degree row witness data. -/
noncomputable def m7875 : CheckedMaskMove where
  level := 5
  source := 1775699
  destination := 44474
  witness := ⟨#[2, 5, 0, 4, 6, 3, 1], #[2, 6, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7876 in the degree row witness data. -/
noncomputable def m7876 : CheckedMaskMove where
  level := 5
  source := 1776195
  destination := 44474
  witness := ⟨#[5, 2, 0, 4, 6, 3, 1], #[2, 6, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7877 in the degree row witness data. -/
noncomputable def m7877 : CheckedMaskMove where
  level := 5
  source := 1841235
  destination := 39541
  witness := ⟨#[1, 5, 0, 6, 3, 2, 4], #[2, 0, 5, 4, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7878 in the degree row witness data. -/
noncomputable def m7878 : CheckedMaskMove where
  level := 5
  source := 1841731
  destination := 39541
  witness := ⟨#[5, 1, 0, 6, 3, 2, 4], #[2, 1, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7879 in the degree row witness data. -/
noncomputable def m7879 : CheckedMaskMove where
  level := 5
  source := 1906771
  destination := 42486
  witness := ⟨#[2, 5, 0, 6, 3, 1, 4], #[2, 5, 0, 4, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7880 in the degree row witness data. -/
noncomputable def m7880 : CheckedMaskMove where
  level := 5
  source := 1906771
  destination := 42486
  witness := ⟨#[3, 4, 1, 6, 2, 0, 5], #[5, 2, 4, 0, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7881 in the degree row witness data. -/
noncomputable def m7881 : CheckedMaskMove where
  level := 5
  source := 1907267
  destination := 42486
  witness := ⟨#[5, 2, 0, 6, 3, 1, 4], #[2, 5, 1, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7882 in the degree row witness data. -/
noncomputable def m7882 : CheckedMaskMove where
  level := 5
  source := 1972307
  destination := 44474
  witness := ⟨#[2, 5, 0, 6, 4, 3, 1], #[2, 6, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7883 in the degree row witness data. -/
noncomputable def m7883 : CheckedMaskMove where
  level := 5
  source := 1972803
  destination := 44474
  witness := ⟨#[5, 2, 0, 6, 4, 3, 1], #[2, 6, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7884 in the degree row witness data. -/
noncomputable def m7884 : CheckedMaskMove where
  level := 5
  source := 2037843
  destination := 59132
  witness := ⟨#[3, 4, 0, 5, 6, 1, 2], #[2, 5, 6, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7885 in the degree row witness data. -/
noncomputable def m7885 : CheckedMaskMove where
  level := 5
  source := 2038339
  destination := 59132
  witness := ⟨#[4, 3, 0, 5, 6, 1, 2], #[2, 5, 6, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7886 in the degree row witness data. -/
noncomputable def m7886 : CheckedMaskMove where
  level := 4
  source := 3619
  destination := 63
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7887 in the degree row witness data. -/
noncomputable def m7887 : CheckedMaskMove where
  level := 4
  source := 11811
  destination := 671
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7888 in the degree row witness data. -/
noncomputable def m7888 : CheckedMaskMove where
  level := 4
  source := 11811
  destination := 671
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7889 in the degree row witness data. -/
noncomputable def m7889 : CheckedMaskMove where
  level := 4
  source := 20003
  destination := 671
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7890 in the degree row witness data. -/
noncomputable def m7890 : CheckedMaskMove where
  level := 4
  source := 20003
  destination := 671
  witness := ⟨#[4, 1, 0, 5, 3, 2], #[2, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7891 in the degree row witness data. -/
noncomputable def m7891 : CheckedMaskMove where
  level := 4
  source := 29227
  destination := 5941
  witness := ⟨#[3, 4, 2, 1, 0, 5], #[4, 3, 2, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7892 in the degree row witness data. -/
noncomputable def m7892 : CheckedMaskMove where
  level := 5
  source := 30787
  destination := 127
  witness := ⟨#[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7893 in the degree row witness data. -/
noncomputable def m7893 : CheckedMaskMove where
  level := 5
  source := 30787
  destination := 127
  witness := ⟨#[2, 1, 0, 4, 5, 3, 6], #[2, 1, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7894 in the degree row witness data. -/
noncomputable def m7894 : CheckedMaskMove where
  level := 5
  source := 96323
  destination := 2367
  witness := ⟨#[1, 4, 0, 3, 5, 2, 6], #[2, 0, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7895 in the degree row witness data. -/
noncomputable def m7895 : CheckedMaskMove where
  level := 5
  source := 96323
  destination := 2367
  witness := ⟨#[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7896 in the degree row witness data. -/
noncomputable def m7896 : CheckedMaskMove where
  level := 5
  source := 96323
  destination := 2367
  witness := ⟨#[4, 1, 0, 3, 5, 2, 6], #[2, 1, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7897 in the degree row witness data. -/
noncomputable def m7897 : CheckedMaskMove where
  level := 5
  source := 161859
  destination := 2367
  witness := ⟨#[2, 3, 0, 1, 6, 5, 4], #[2, 3, 0, 1, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7898 in the degree row witness data. -/
noncomputable def m7898 : CheckedMaskMove where
  level := 5
  source := 161859
  destination := 2367
  witness := ⟨#[4, 1, 0, 2, 6, 5, 3], #[2, 1, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7899 in the degree row witness data. -/
noncomputable def m7899 : CheckedMaskMove where
  level := 5
  source := 292931
  destination := 2367
  witness := ⟨#[1, 4, 0, 5, 3, 2, 6], #[2, 0, 5, 4, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7900 in the degree row witness data. -/
noncomputable def m7900 : CheckedMaskMove where
  level := 5
  source := 292931
  destination := 2367
  witness := ⟨#[4, 1, 0, 5, 3, 2, 6], #[2, 1, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7901 in the degree row witness data. -/
noncomputable def m7901 : CheckedMaskMove where
  level := 5
  source := 424003
  destination := 42047
  witness := ⟨#[1, 6, 0, 3, 5, 2, 4], #[2, 0, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7902 in the degree row witness data. -/
noncomputable def m7902 : CheckedMaskMove where
  level := 5
  source := 424003
  destination := 42047
  witness := ⟨#[3, 4, 0, 1, 5, 2, 6], #[2, 3, 5, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7903 in the degree row witness data. -/
noncomputable def m7903 : CheckedMaskMove where
  level := 5
  source := 424003
  destination := 42047
  witness := ⟨#[6, 1, 0, 3, 5, 2, 4], #[2, 1, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7904 in the degree row witness data. -/
noncomputable def m7904 : CheckedMaskMove where
  level := 5
  source := 555075
  destination := 2367
  witness := ⟨#[2, 3, 0, 5, 1, 6, 4], #[2, 4, 0, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7905 in the degree row witness data. -/
noncomputable def m7905 : CheckedMaskMove where
  level := 5
  source := 555075
  destination := 2367
  witness := ⟨#[4, 1, 0, 6, 2, 5, 3], #[2, 1, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7906 in the degree row witness data. -/
noncomputable def m7906 : CheckedMaskMove where
  level := 5
  source := 620611
  destination := 42047
  witness := ⟨#[1, 6, 0, 5, 3, 2, 4], #[2, 0, 5, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7907 in the degree row witness data. -/
noncomputable def m7907 : CheckedMaskMove where
  level := 5
  source := 620611
  destination := 42047
  witness := ⟨#[3, 4, 0, 1, 2, 6, 5], #[2, 3, 4, 0, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7908 in the degree row witness data. -/
noncomputable def m7908 : CheckedMaskMove where
  level := 5
  source := 620611
  destination := 42047
  witness := ⟨#[6, 1, 0, 5, 3, 2, 4], #[2, 1, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7909 in the degree row witness data. -/
noncomputable def m7909 : CheckedMaskMove where
  level := 5
  source := 751683
  destination := 42111
  witness := ⟨#[4, 3, 0, 2, 6, 5, 1], #[2, 6, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7910 in the degree row witness data. -/
noncomputable def m7910 : CheckedMaskMove where
  level := 5
  source := 948291
  destination := 42111
  witness := ⟨#[4, 3, 0, 6, 2, 5, 1], #[2, 6, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7911 in the degree row witness data. -/
noncomputable def m7911 : CheckedMaskMove where
  level := 5
  source := 1013827
  destination := 58943
  witness := ⟨#[4, 3, 0, 5, 6, 1, 2], #[2, 5, 6, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7912 in the degree row witness data. -/
noncomputable def m7912 : CheckedMaskMove where
  level := 4
  source := 4151
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7913 in the degree row witness data. -/
noncomputable def m7913 : CheckedMaskMove where
  level := 4
  source := 4151
  destination := 663
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7914 in the degree row witness data. -/
noncomputable def m7914 : CheckedMaskMove where
  level := 4
  source := 4391
  destination := 694
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7915 in the degree row witness data. -/
noncomputable def m7915 : CheckedMaskMove where
  level := 4
  source := 12343
  destination := 761
  witness := ⟨#[1, 2, 3, 0, 5, 4], #[3, 0, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7916 in the degree row witness data. -/
noncomputable def m7916 : CheckedMaskMove where
  level := 4
  source := 12343
  destination := 761
  witness := ⟨#[1, 3, 2, 0, 5, 4], #[3, 0, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7917 in the degree row witness data. -/
noncomputable def m7917 : CheckedMaskMove where
  level := 4
  source := 12583
  destination := 762
  witness := ⟨#[2, 1, 3, 0, 5, 4], #[3, 1, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7918 in the degree row witness data. -/
noncomputable def m7918 : CheckedMaskMove where
  level := 4
  source := 20535
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7919 in the degree row witness data. -/
noncomputable def m7919 : CheckedMaskMove where
  level := 4
  source := 20535
  destination := 926
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7920 in the degree row witness data. -/
noncomputable def m7920 : CheckedMaskMove where
  level := 4
  source := 20535
  destination := 926
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7921 in the degree row witness data. -/
noncomputable def m7921 : CheckedMaskMove where
  level := 4
  source := 20535
  destination := 926
  witness := ⟨#[0, 3, 2, 5, 1, 4], #[0, 4, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7922 in the degree row witness data. -/
noncomputable def m7922 : CheckedMaskMove where
  level := 4
  source := 20775
  destination := 1881
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7923 in the degree row witness data. -/
noncomputable def m7923 : CheckedMaskMove where
  level := 4
  source := 20775
  destination := 1881
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7924 in the degree row witness data. -/
noncomputable def m7924 : CheckedMaskMove where
  level := 4
  source := 28727
  destination := 5911
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7925 in the degree row witness data. -/
noncomputable def m7925 : CheckedMaskMove where
  level := 4
  source := 28727
  destination := 5911
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7926 in the degree row witness data. -/
noncomputable def m7926 : CheckedMaskMove where
  level := 4
  source := 28727
  destination := 5911
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7927 in the degree row witness data. -/
noncomputable def m7927 : CheckedMaskMove where
  level := 4
  source := 28727
  destination := 5911
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7928 in the degree row witness data. -/
noncomputable def m7928 : CheckedMaskMove where
  level := 4
  source := 28967
  destination := 5941
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7929 in the degree row witness data. -/
noncomputable def m7929 : CheckedMaskMove where
  level := 4
  source := 28967
  destination := 5941
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7930 in the degree row witness data. -/
noncomputable def m7930 : CheckedMaskMove where
  level := 5
  source := 1081431
  destination := 39522
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7931 in the degree row witness data. -/
noncomputable def m7931 : CheckedMaskMove where
  level := 5
  source := 1081431
  destination := 39522
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7932 in the degree row witness data. -/
noncomputable def m7932 : CheckedMaskMove where
  level := 5
  source := 1081431
  destination := 39522
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7933 in the degree row witness data. -/
noncomputable def m7933 : CheckedMaskMove where
  level := 5
  source := 1081431
  destination := 39522
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7934 in the degree row witness data. -/
noncomputable def m7934 : CheckedMaskMove where
  level := 5
  source := 1081927
  destination := 39524
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7935 in the degree row witness data. -/
noncomputable def m7935 : CheckedMaskMove where
  level := 5
  source := 1081927
  destination := 39524
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7936 in the degree row witness data. -/
noncomputable def m7936 : CheckedMaskMove where
  level := 5
  source := 1146967
  destination := 39523
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7937 in the degree row witness data. -/
noncomputable def m7937 : CheckedMaskMove where
  level := 5
  source := 1146967
  destination := 39523
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7938 in the degree row witness data. -/
noncomputable def m7938 : CheckedMaskMove where
  level := 5
  source := 1146967
  destination := 39523
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7939 in the degree row witness data. -/
noncomputable def m7939 : CheckedMaskMove where
  level := 5
  source := 1146967
  destination := 39523
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7940 in the degree row witness data. -/
noncomputable def m7940 : CheckedMaskMove where
  level := 5
  source := 1147463
  destination := 39525
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7941 in the degree row witness data. -/
noncomputable def m7941 : CheckedMaskMove where
  level := 5
  source := 1147463
  destination := 39525
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7942 in the degree row witness data. -/
noncomputable def m7942 : CheckedMaskMove where
  level := 5
  source := 1212503
  destination := 39538
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7943 in the degree row witness data. -/
noncomputable def m7943 : CheckedMaskMove where
  level := 5
  source := 1212503
  destination := 39538
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7944 in the degree row witness data. -/
noncomputable def m7944 : CheckedMaskMove where
  level := 5
  source := 1212999
  destination := 39540
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7945 in the degree row witness data. -/
noncomputable def m7945 : CheckedMaskMove where
  level := 5
  source := 1278039
  destination := 39539
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7946 in the degree row witness data. -/
noncomputable def m7946 : CheckedMaskMove where
  level := 5
  source := 1278039
  destination := 39539
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7947 in the degree row witness data. -/
noncomputable def m7947 : CheckedMaskMove where
  level := 5
  source := 1278535
  destination := 39541
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7948 in the degree row witness data. -/
noncomputable def m7948 : CheckedMaskMove where
  level := 5
  source := 1343575
  destination := 39538
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7949 in the degree row witness data. -/
noncomputable def m7949 : CheckedMaskMove where
  level := 5
  source := 1343575
  destination := 39538
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7950 in the degree row witness data. -/
noncomputable def m7950 : CheckedMaskMove where
  level := 5
  source := 1344071
  destination := 39540
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7951 in the degree row witness data. -/
noncomputable def m7951 : CheckedMaskMove where
  level := 5
  source := 1409111
  destination := 39539
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7952 in the degree row witness data. -/
noncomputable def m7952 : CheckedMaskMove where
  level := 5
  source := 1409111
  destination := 39539
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7953 in the degree row witness data. -/
noncomputable def m7953 : CheckedMaskMove where
  level := 5
  source := 1409607
  destination := 39541
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7954 in the degree row witness data. -/
noncomputable def m7954 : CheckedMaskMove where
  level := 5
  source := 1474647
  destination := 40562
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7955 in the degree row witness data. -/
noncomputable def m7955 : CheckedMaskMove where
  level := 5
  source := 1474647
  destination := 40562
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7956 in the degree row witness data. -/
noncomputable def m7956 : CheckedMaskMove where
  level := 5
  source := 1474647
  destination := 40562
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7957 in the degree row witness data. -/
noncomputable def m7957 : CheckedMaskMove where
  level := 5
  source := 1474647
  destination := 40562
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7958 in the degree row witness data. -/
noncomputable def m7958 : CheckedMaskMove where
  level := 5
  source := 1474647
  destination := 40562
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7959 in the degree row witness data. -/
noncomputable def m7959 : CheckedMaskMove where
  level := 5
  source := 1474647
  destination := 40562
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7960 in the degree row witness data. -/
noncomputable def m7960 : CheckedMaskMove where
  level := 5
  source := 1474647
  destination := 40562
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7961 in the degree row witness data. -/
noncomputable def m7961 : CheckedMaskMove where
  level := 5
  source := 1475143
  destination := 40564
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7962 in the degree row witness data. -/
noncomputable def m7962 : CheckedMaskMove where
  level := 5
  source := 1475143
  destination := 40564
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7963 in the degree row witness data. -/
noncomputable def m7963 : CheckedMaskMove where
  level := 5
  source := 1540183
  destination := 40563
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7964 in the degree row witness data. -/
noncomputable def m7964 : CheckedMaskMove where
  level := 5
  source := 1540183
  destination := 40563
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7965 in the degree row witness data. -/
noncomputable def m7965 : CheckedMaskMove where
  level := 5
  source := 1540183
  destination := 40563
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7966 in the degree row witness data. -/
noncomputable def m7966 : CheckedMaskMove where
  level := 5
  source := 1540183
  destination := 40563
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7967 in the degree row witness data. -/
noncomputable def m7967 : CheckedMaskMove where
  level := 5
  source := 1540183
  destination := 40563
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7968 in the degree row witness data. -/
noncomputable def m7968 : CheckedMaskMove where
  level := 5
  source := 1540183
  destination := 40563
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7969 in the degree row witness data. -/
noncomputable def m7969 : CheckedMaskMove where
  level := 5
  source := 1540183
  destination := 40563
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7970 in the degree row witness data. -/
noncomputable def m7970 : CheckedMaskMove where
  level := 5
  source := 1540679
  destination := 40565
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7971 in the degree row witness data. -/
noncomputable def m7971 : CheckedMaskMove where
  level := 5
  source := 1540679
  destination := 40565
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7972 in the degree row witness data. -/
noncomputable def m7972 : CheckedMaskMove where
  level := 5
  source := 1605719
  destination := 42108
  witness := ⟨#[0, 3, 4, 5, 2, 6, 1], #[0, 6, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7973 in the degree row witness data. -/
noncomputable def m7973 : CheckedMaskMove where
  level := 5
  source := 1605719
  destination := 42108
  witness := ⟨#[0, 3, 4, 6, 1, 5, 2], #[0, 4, 6, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7974 in the degree row witness data. -/
noncomputable def m7974 : CheckedMaskMove where
  level := 5
  source := 1605719
  destination := 42108
  witness := ⟨#[0, 4, 3, 5, 2, 6, 1], #[0, 6, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7975 in the degree row witness data. -/
noncomputable def m7975 : CheckedMaskMove where
  level := 5
  source := 1605719
  destination := 42108
  witness := ⟨#[0, 4, 3, 6, 1, 5, 2], #[0, 4, 6, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7976 in the degree row witness data. -/
noncomputable def m7976 : CheckedMaskMove where
  level := 5
  source := 1606215
  destination := 44337
  witness := ⟨#[0, 1, 6, 5, 2, 4, 3], #[0, 1, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7977 in the degree row witness data. -/
noncomputable def m7977 : CheckedMaskMove where
  level := 5
  source := 1606215
  destination := 44337
  witness := ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7978 in the degree row witness data. -/
noncomputable def m7978 : CheckedMaskMove where
  level := 5
  source := 1671255
  destination := 48690
  witness := ⟨#[2, 3, 4, 0, 6, 5, 1], #[3, 6, 0, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7979 in the degree row witness data. -/
noncomputable def m7979 : CheckedMaskMove where
  level := 5
  source := 1671255
  destination := 48690
  witness := ⟨#[2, 3, 4, 5, 1, 0, 6], #[5, 4, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7980 in the degree row witness data. -/
noncomputable def m7980 : CheckedMaskMove where
  level := 5
  source := 1671255
  destination := 48690
  witness := ⟨#[2, 4, 3, 5, 1, 0, 6], #[5, 4, 0, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7981 in the degree row witness data. -/
noncomputable def m7981 : CheckedMaskMove where
  level := 5
  source := 1671751
  destination := 48692
  witness := ⟨#[2, 3, 4, 5, 1, 0, 6], #[5, 4, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7982 in the degree row witness data. -/
noncomputable def m7982 : CheckedMaskMove where
  level := 5
  source := 1671751
  destination := 48692
  witness := ⟨#[3, 2, 4, 0, 6, 5, 1], #[3, 6, 1, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7983 in the degree row witness data. -/
noncomputable def m7983 : CheckedMaskMove where
  level := 5
  source := 1736791
  destination := 42422
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7984 in the degree row witness data. -/
noncomputable def m7984 : CheckedMaskMove where
  level := 5
  source := 1736791
  destination := 42422
  witness := ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7985 in the degree row witness data. -/
noncomputable def m7985 : CheckedMaskMove where
  level := 5
  source := 1737287
  destination := 44466
  witness := ⟨#[2, 0, 5, 3, 4, 6, 1], #[1, 6, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7986 in the degree row witness data. -/
noncomputable def m7986 : CheckedMaskMove where
  level := 5
  source := 1802327
  destination := 48691
  witness := ⟨#[2, 3, 4, 0, 6, 5, 1], #[3, 6, 0, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7987 in the degree row witness data. -/
noncomputable def m7987 : CheckedMaskMove where
  level := 5
  source := 1802327
  destination := 48691
  witness := ⟨#[2, 4, 3, 0, 6, 5, 1], #[3, 6, 0, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7988 in the degree row witness data. -/
noncomputable def m7988 : CheckedMaskMove where
  level := 5
  source := 1802823
  destination := 48693
  witness := ⟨#[3, 2, 4, 0, 6, 5, 1], #[3, 6, 1, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7989 in the degree row witness data. -/
noncomputable def m7989 : CheckedMaskMove where
  level := 5
  source := 1867863
  destination := 42422
  witness := ⟨#[0, 2, 5, 6, 1, 3, 4], #[0, 4, 1, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7990 in the degree row witness data. -/
noncomputable def m7990 : CheckedMaskMove where
  level := 5
  source := 1867863
  destination := 42422
  witness := ⟨#[0, 5, 2, 6, 1, 3, 4], #[0, 4, 2, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7991 in the degree row witness data. -/
noncomputable def m7991 : CheckedMaskMove where
  level := 5
  source := 1868359
  destination := 44466
  witness := ⟨#[0, 2, 5, 6, 1, 3, 4], #[0, 4, 1, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7992 in the degree row witness data. -/
noncomputable def m7992 : CheckedMaskMove where
  level := 5
  source := 1933399
  destination := 48691
  witness := ⟨#[2, 3, 4, 5, 1, 0, 6], #[5, 4, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7993 in the degree row witness data. -/
noncomputable def m7993 : CheckedMaskMove where
  level := 5
  source := 1933399
  destination := 48691
  witness := ⟨#[2, 4, 3, 5, 1, 0, 6], #[5, 4, 0, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7994 in the degree row witness data. -/
noncomputable def m7994 : CheckedMaskMove where
  level := 5
  source := 1933895
  destination := 48693
  witness := ⟨#[2, 3, 4, 5, 1, 0, 6], #[5, 4, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7995 in the degree row witness data. -/
noncomputable def m7995 : CheckedMaskMove where
  level := 5
  source := 1998935
  destination := 59004
  witness := ⟨#[0, 3, 4, 5, 1, 6, 2], #[0, 4, 6, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7996 in the degree row witness data. -/
noncomputable def m7996 : CheckedMaskMove where
  level := 5
  source := 1998935
  destination := 59004
  witness := ⟨#[0, 3, 4, 5, 2, 6, 1], #[0, 6, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7997 in the degree row witness data. -/
noncomputable def m7997 : CheckedMaskMove where
  level := 5
  source := 1998935
  destination := 59004
  witness := ⟨#[0, 3, 4, 6, 1, 5, 2], #[0, 4, 6, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7998 in the degree row witness data. -/
noncomputable def m7998 : CheckedMaskMove where
  level := 5
  source := 1998935
  destination := 59004
  witness := ⟨#[0, 3, 4, 6, 2, 5, 1], #[0, 6, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7999 in the degree row witness data. -/
noncomputable def m7999 : CheckedMaskMove where
  level := 5
  source := 1998935
  destination := 59004
  witness := ⟨#[0, 4, 3, 5, 1, 6, 2], #[0, 4, 6, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
