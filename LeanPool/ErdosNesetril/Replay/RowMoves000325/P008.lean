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

/- ENReplay.RowMoves000325.P008 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 3200 in the degree row witness data. -/
noncomputable def m3200 : CheckedMaskMove where
  level := 4
  source := 21067
  destination := 954
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3201 in the degree row witness data. -/
noncomputable def m3201 : CheckedMaskMove where
  level := 4
  source := 21071
  destination := 955
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3202 in the degree row witness data. -/
noncomputable def m3202 : CheckedMaskMove where
  level := 4
  source := 21071
  destination := 955
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3203 in the degree row witness data. -/
noncomputable def m3203 : CheckedMaskMove where
  level := 4
  source := 21083
  destination := 958
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3204 in the degree row witness data. -/
noncomputable def m3204 : CheckedMaskMove where
  level := 4
  source := 21083
  destination := 958
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3205 in the degree row witness data. -/
noncomputable def m3205 : CheckedMaskMove where
  level := 4
  source := 21087
  destination := 959
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3206 in the degree row witness data. -/
noncomputable def m3206 : CheckedMaskMove where
  level := 4
  source := 21087
  destination := 959
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3207 in the degree row witness data. -/
noncomputable def m3207 : CheckedMaskMove where
  level := 4
  source := 25163
  destination := 956
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3208 in the degree row witness data. -/
noncomputable def m3208 : CheckedMaskMove where
  level := 4
  source := 25163
  destination := 956
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3209 in the degree row witness data. -/
noncomputable def m3209 : CheckedMaskMove where
  level := 4
  source := 25163
  destination := 956
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3210 in the degree row witness data. -/
noncomputable def m3210 : CheckedMaskMove where
  level := 4
  source := 25163
  destination := 956
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3211 in the degree row witness data. -/
noncomputable def m3211 : CheckedMaskMove where
  level := 4
  source := 25167
  destination := 957
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3212 in the degree row witness data. -/
noncomputable def m3212 : CheckedMaskMove where
  level := 4
  source := 25167
  destination := 957
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3213 in the degree row witness data. -/
noncomputable def m3213 : CheckedMaskMove where
  level := 4
  source := 25179
  destination := 958
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3214 in the degree row witness data. -/
noncomputable def m3214 : CheckedMaskMove where
  level := 4
  source := 25179
  destination := 958
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3215 in the degree row witness data. -/
noncomputable def m3215 : CheckedMaskMove where
  level := 4
  source := 25183
  destination := 959
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3216 in the degree row witness data. -/
noncomputable def m3216 : CheckedMaskMove where
  level := 4
  source := 25183
  destination := 959
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3217 in the degree row witness data. -/
noncomputable def m3217 : CheckedMaskMove where
  level := 4
  source := 29259
  destination := 958
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3218 in the degree row witness data. -/
noncomputable def m3218 : CheckedMaskMove where
  level := 4
  source := 29259
  destination := 958
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3219 in the degree row witness data. -/
noncomputable def m3219 : CheckedMaskMove where
  level := 4
  source := 29263
  destination := 959
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3220 in the degree row witness data. -/
noncomputable def m3220 : CheckedMaskMove where
  level := 4
  source := 29263
  destination := 959
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3221 in the degree row witness data. -/
noncomputable def m3221 : CheckedMaskMove where
  level := 4
  source := 29275
  destination := 1022
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3222 in the degree row witness data. -/
noncomputable def m3222 : CheckedMaskMove where
  level := 4
  source := 29275
  destination := 1022
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3223 in the degree row witness data. -/
noncomputable def m3223 : CheckedMaskMove where
  level := 4
  source := 29279
  destination := 1023
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3224 in the degree row witness data. -/
noncomputable def m3224 : CheckedMaskMove where
  level := 4
  source := 29279
  destination := 1023
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3225 in the degree row witness data. -/
noncomputable def m3225 : CheckedMaskMove where
  level := 4
  source := 4039
  destination := 1022
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3226 in the degree row witness data. -/
noncomputable def m3226 : CheckedMaskMove where
  level := 4
  source := 4039
  destination := 1022
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3227 in the degree row witness data. -/
noncomputable def m3227 : CheckedMaskMove where
  level := 4
  source := 11991
  destination := 6014
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3228 in the degree row witness data. -/
noncomputable def m3228 : CheckedMaskMove where
  level := 4
  source := 16327
  destination := 4063
  witness := ⟨#[4, 2, 1, 0, 3, 5], #[3, 2, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3229 in the degree row witness data. -/
noncomputable def m3229 : CheckedMaskMove where
  level := 4
  source := 18003
  destination := 1884
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3230 in the degree row witness data. -/
noncomputable def m3230 : CheckedMaskMove where
  level := 4
  source := 18003
  destination := 1884
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3231 in the degree row witness data. -/
noncomputable def m3231 : CheckedMaskMove where
  level := 4
  source := 18003
  destination := 1884
  witness := ⟨#[3, 1, 0, 5, 4, 2], #[2, 1, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3232 in the degree row witness data. -/
noncomputable def m3232 : CheckedMaskMove where
  level := 4
  source := 18003
  destination := 1884
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3233 in the degree row witness data. -/
noncomputable def m3233 : CheckedMaskMove where
  level := 4
  source := 18011
  destination := 1885
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3234 in the degree row witness data. -/
noncomputable def m3234 : CheckedMaskMove where
  level := 4
  source := 21071
  destination := 955
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3235 in the degree row witness data. -/
noncomputable def m3235 : CheckedMaskMove where
  level := 4
  source := 21071
  destination := 955
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3236 in the degree row witness data. -/
noncomputable def m3236 : CheckedMaskMove where
  level := 4
  source := 25167
  destination := 957
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3237 in the degree row witness data. -/
noncomputable def m3237 : CheckedMaskMove where
  level := 4
  source := 25167
  destination := 957
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3238 in the degree row witness data. -/
noncomputable def m3238 : CheckedMaskMove where
  level := 4
  source := 26195
  destination := 2012
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3239 in the degree row witness data. -/
noncomputable def m3239 : CheckedMaskMove where
  level := 4
  source := 26195
  destination := 2012
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3240 in the degree row witness data. -/
noncomputable def m3240 : CheckedMaskMove where
  level := 4
  source := 26195
  destination := 2012
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3241 in the degree row witness data. -/
noncomputable def m3241 : CheckedMaskMove where
  level := 4
  source := 26195
  destination := 2012
  witness := ⟨#[3, 2, 1, 4, 5, 0], #[5, 2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3242 in the degree row witness data. -/
noncomputable def m3242 : CheckedMaskMove where
  level := 4
  source := 26203
  destination := 2014
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3243 in the degree row witness data. -/
noncomputable def m3243 : CheckedMaskMove where
  level := 4
  source := 26203
  destination := 2014
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3244 in the degree row witness data. -/
noncomputable def m3244 : CheckedMaskMove where
  level := 5
  source := 31363
  destination := 510
  witness := ⟨#[3, 1, 0, 2, 6, 4, 5], #[2, 1, 3, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3245 in the degree row witness data. -/
noncomputable def m3245 : CheckedMaskMove where
  level := 5
  source := 31363
  destination := 510
  witness := ⟨#[4, 1, 0, 3, 5, 2, 6], #[2, 1, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3246 in the degree row witness data. -/
noncomputable def m3246 : CheckedMaskMove where
  level := 5
  source := 31395
  destination := 2942
  witness := ⟨#[2, 1, 0, 4, 6, 5, 3], #[2, 1, 0, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3247 in the degree row witness data. -/
noncomputable def m3247 : CheckedMaskMove where
  level := 5
  source := 31395
  destination := 2942
  witness := ⟨#[2, 1, 0, 5, 6, 4, 3], #[2, 1, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3248 in the degree row witness data. -/
noncomputable def m3248 : CheckedMaskMove where
  level := 5
  source := 31403
  destination := 7805
  witness := ⟨#[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3249 in the degree row witness data. -/
noncomputable def m3249 : CheckedMaskMove where
  level := 5
  source := 31403
  destination := 7805
  witness := ⟨#[1, 2, 0, 3, 6, 4, 5], #[2, 0, 1, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3250 in the degree row witness data. -/
noncomputable def m3250 : CheckedMaskMove where
  level := 5
  source := 31403
  destination := 7805
  witness := ⟨#[1, 2, 0, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3251 in the degree row witness data. -/
noncomputable def m3251 : CheckedMaskMove where
  level := 5
  source := 32387
  destination := 1022
  witness := ⟨#[2, 1, 0, 3, 6, 4, 5], #[2, 1, 0, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3252 in the degree row witness data. -/
noncomputable def m3252 : CheckedMaskMove where
  level := 5
  source := 32387
  destination := 1022
  witness := ⟨#[3, 1, 0, 2, 6, 4, 5], #[2, 1, 3, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3253 in the degree row witness data. -/
noncomputable def m3253 : CheckedMaskMove where
  level := 5
  source := 32387
  destination := 1022
  witness := ⟨#[3, 1, 0, 4, 6, 2, 5], #[2, 1, 5, 0, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3254 in the degree row witness data. -/
noncomputable def m3254 : CheckedMaskMove where
  level := 5
  source := 32387
  destination := 1022
  witness := ⟨#[4, 1, 0, 2, 6, 3, 5], #[2, 1, 3, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3255 in the degree row witness data. -/
noncomputable def m3255 : CheckedMaskMove where
  level := 5
  source := 32387
  destination := 1022
  witness := ⟨#[4, 1, 0, 3, 6, 2, 5], #[2, 1, 5, 3, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3256 in the degree row witness data. -/
noncomputable def m3256 : CheckedMaskMove where
  level := 5
  source := 32395
  destination := 3966
  witness := ⟨#[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3257 in the degree row witness data. -/
noncomputable def m3257 : CheckedMaskMove where
  level := 5
  source := 32395
  destination := 3966
  witness := ⟨#[2, 1, 0, 5, 3, 4, 6], #[2, 1, 0, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3258 in the degree row witness data. -/
noncomputable def m3258 : CheckedMaskMove where
  level := 5
  source := 96899
  destination := 2558
  witness := ⟨#[4, 1, 0, 2, 6, 3, 5], #[2, 1, 3, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3259 in the degree row witness data. -/
noncomputable def m3259 : CheckedMaskMove where
  level := 5
  source := 96931
  destination := 39549
  witness := ⟨#[1, 2, 0, 3, 6, 4, 5], #[2, 0, 1, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3260 in the degree row witness data. -/
noncomputable def m3260 : CheckedMaskMove where
  level := 5
  source := 96931
  destination := 39549
  witness := ⟨#[1, 2, 0, 4, 6, 3, 5], #[2, 0, 1, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3261 in the degree row witness data. -/
noncomputable def m3261 : CheckedMaskMove where
  level := 5
  source := 96939
  destination := 40573
  witness := ⟨#[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3262 in the degree row witness data. -/
noncomputable def m3262 : CheckedMaskMove where
  level := 5
  source := 96939
  destination := 40573
  witness := ⟨#[1, 2, 0, 3, 6, 4, 5], #[2, 0, 1, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3263 in the degree row witness data. -/
noncomputable def m3263 : CheckedMaskMove where
  level := 5
  source := 96939
  destination := 40573
  witness := ⟨#[1, 2, 0, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3264 in the degree row witness data. -/
noncomputable def m3264 : CheckedMaskMove where
  level := 5
  source := 97923
  destination := 3070
  witness := ⟨#[4, 1, 0, 2, 6, 3, 5], #[2, 1, 3, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3265 in the degree row witness data. -/
noncomputable def m3265 : CheckedMaskMove where
  level := 5
  source := 97923
  destination := 3070
  witness := ⟨#[4, 1, 0, 3, 6, 2, 5], #[2, 1, 5, 3, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3266 in the degree row witness data. -/
noncomputable def m3266 : CheckedMaskMove where
  level := 5
  source := 97931
  destination := 42494
  witness := ⟨#[2, 1, 0, 3, 5, 4, 6], #[2, 1, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3267 in the degree row witness data. -/
noncomputable def m3267 : CheckedMaskMove where
  level := 5
  source := 97931
  destination := 42494
  witness := ⟨#[2, 1, 0, 4, 5, 3, 6], #[2, 1, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3268 in the degree row witness data. -/
noncomputable def m3268 : CheckedMaskMove where
  level := 5
  source := 162435
  destination := 2942
  witness := ⟨#[5, 1, 0, 2, 6, 4, 3], #[2, 1, 3, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3269 in the degree row witness data. -/
noncomputable def m3269 : CheckedMaskMove where
  level := 5
  source := 162467
  destination := 7102
  witness := ⟨#[3, 1, 0, 4, 6, 5, 2], #[2, 1, 6, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3270 in the degree row witness data. -/
noncomputable def m3270 : CheckedMaskMove where
  level := 5
  source := 162467
  destination := 7102
  witness := ⟨#[4, 1, 0, 3, 6, 5, 2], #[2, 1, 6, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3271 in the degree row witness data. -/
noncomputable def m3271 : CheckedMaskMove where
  level := 5
  source := 162475
  destination := 44413
  witness := ⟨#[1, 2, 0, 3, 6, 5, 4], #[2, 0, 1, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3272 in the degree row witness data. -/
noncomputable def m3272 : CheckedMaskMove where
  level := 5
  source := 163459
  destination := 3070
  witness := ⟨#[4, 1, 0, 2, 6, 5, 3], #[2, 1, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3273 in the degree row witness data. -/
noncomputable def m3273 : CheckedMaskMove where
  level := 5
  source := 163459
  destination := 3070
  witness := ⟨#[5, 1, 0, 2, 6, 4, 3], #[2, 1, 3, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3274 in the degree row witness data. -/
noncomputable def m3274 : CheckedMaskMove where
  level := 5
  source := 163467
  destination := 42494
  witness := ⟨#[2, 1, 0, 3, 5, 6, 4], #[2, 1, 0, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3275 in the degree row witness data. -/
noncomputable def m3275 : CheckedMaskMove where
  level := 5
  source := 228003
  destination := 43901
  witness := ⟨#[3, 2, 0, 1, 6, 5, 4], #[2, 3, 1, 0, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3276 in the degree row witness data. -/
noncomputable def m3276 : CheckedMaskMove where
  level := 5
  source := 228011
  destination := 48827
  witness := ⟨#[1, 3, 0, 2, 6, 4, 5], #[2, 0, 3, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3277 in the degree row witness data. -/
noncomputable def m3277 : CheckedMaskMove where
  level := 5
  source := 228995
  destination := 7166
  witness := ⟨#[5, 1, 0, 2, 6, 3, 4], #[2, 1, 3, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3278 in the degree row witness data. -/
noncomputable def m3278 : CheckedMaskMove where
  level := 5
  source := 229003
  destination := 59134
  witness := ⟨#[3, 1, 0, 2, 4, 5, 6], #[2, 1, 3, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3279 in the degree row witness data. -/
noncomputable def m3279 : CheckedMaskMove where
  level := 5
  source := 293507
  destination := 2942
  witness := ⟨#[5, 1, 0, 4, 3, 2, 6], #[2, 1, 5, 4, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3280 in the degree row witness data. -/
noncomputable def m3280 : CheckedMaskMove where
  level := 5
  source := 293539
  destination := 42238
  witness := ⟨#[2, 1, 0, 6, 4, 3, 5], #[2, 1, 0, 5, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3281 in the degree row witness data. -/
noncomputable def m3281 : CheckedMaskMove where
  level := 5
  source := 293539
  destination := 42238
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3282 in the degree row witness data. -/
noncomputable def m3282 : CheckedMaskMove where
  level := 5
  source := 293547
  destination := 44413
  witness := ⟨#[1, 2, 0, 5, 4, 3, 6], #[2, 0, 1, 5, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3283 in the degree row witness data. -/
noncomputable def m3283 : CheckedMaskMove where
  level := 5
  source := 294531
  destination := 3966
  witness := ⟨#[4, 1, 0, 5, 3, 2, 6], #[2, 1, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3284 in the degree row witness data. -/
noncomputable def m3284 : CheckedMaskMove where
  level := 5
  source := 294531
  destination := 3966
  witness := ⟨#[5, 1, 0, 4, 3, 2, 6], #[2, 1, 5, 4, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3285 in the degree row witness data. -/
noncomputable def m3285 : CheckedMaskMove where
  level := 5
  source := 294539
  destination := 8126
  witness := ⟨#[3, 1, 0, 5, 2, 4, 6], #[2, 1, 4, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3286 in the degree row witness data. -/
noncomputable def m3286 : CheckedMaskMove where
  level := 5
  source := 294539
  destination := 8126
  witness := ⟨#[4, 1, 0, 5, 2, 3, 6], #[2, 1, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3287 in the degree row witness data. -/
noncomputable def m3287 : CheckedMaskMove where
  level := 5
  source := 359075
  destination := 44475
  witness := ⟨#[2, 3, 0, 4, 6, 1, 5], #[2, 5, 0, 1, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3288 in the degree row witness data. -/
noncomputable def m3288 : CheckedMaskMove where
  level := 5
  source := 359083
  destination := 48827
  witness := ⟨#[1, 3, 0, 4, 5, 2, 6], #[2, 0, 5, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3289 in the degree row witness data. -/
noncomputable def m3289 : CheckedMaskMove where
  level := 5
  source := 360067
  destination := 7934
  witness := ⟨#[5, 1, 0, 3, 4, 2, 6], #[2, 1, 5, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3290 in the degree row witness data. -/
noncomputable def m3290 : CheckedMaskMove where
  level := 5
  source := 360075
  destination := 44926
  witness := ⟨#[4, 1, 0, 5, 3, 2, 6], #[2, 1, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3291 in the degree row witness data. -/
noncomputable def m3291 : CheckedMaskMove where
  level := 5
  source := 424579
  destination := 42238
  witness := ⟨#[6, 1, 0, 2, 4, 3, 5], #[2, 1, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3292 in the degree row witness data. -/
noncomputable def m3292 : CheckedMaskMove where
  level := 5
  source := 424611
  destination := 59070
  witness := ⟨#[5, 1, 0, 6, 4, 3, 2], #[2, 1, 6, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3293 in the degree row witness data. -/
noncomputable def m3293 : CheckedMaskMove where
  level := 5
  source := 424611
  destination := 59070
  witness := ⟨#[6, 1, 0, 5, 4, 3, 2], #[2, 1, 6, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3294 in the degree row witness data. -/
noncomputable def m3294 : CheckedMaskMove where
  level := 5
  source := 424619
  destination := 120569
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3295 in the degree row witness data. -/
noncomputable def m3295 : CheckedMaskMove where
  level := 5
  source := 424619
  destination := 120569
  witness := ⟨#[0, 4, 1, 3, 6, 2, 5], #[0, 2, 5, 3, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3296 in the degree row witness data. -/
noncomputable def m3296 : CheckedMaskMove where
  level := 5
  source := 425603
  destination := 42494
  witness := ⟨#[6, 1, 0, 3, 5, 2, 4], #[2, 1, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3297 in the degree row witness data. -/
noncomputable def m3297 : CheckedMaskMove where
  level := 5
  source := 425611
  destination := 59326
  witness := ⟨#[5, 1, 0, 3, 2, 6, 4], #[2, 1, 4, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3298 in the degree row witness data. -/
noncomputable def m3298 : CheckedMaskMove where
  level := 5
  source := 425611
  destination := 59326
  witness := ⟨#[6, 1, 0, 3, 2, 5, 4], #[2, 1, 4, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3299 in the degree row witness data. -/
noncomputable def m3299 : CheckedMaskMove where
  level := 5
  source := 490115
  destination := 44283
  witness := ⟨#[4, 3, 0, 1, 5, 2, 6], #[2, 3, 5, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3300 in the degree row witness data. -/
noncomputable def m3300 : CheckedMaskMove where
  level := 5
  source := 490147
  destination := 111991
  witness := ⟨#[3, 4, 0, 2, 6, 1, 5], #[2, 5, 3, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3301 in the degree row witness data. -/
noncomputable def m3301 : CheckedMaskMove where
  level := 5
  source := 490155
  destination := 122617
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3302 in the degree row witness data. -/
noncomputable def m3302 : CheckedMaskMove where
  level := 5
  source := 490155
  destination := 122617
  witness := ⟨#[0, 4, 1, 3, 6, 2, 5], #[0, 2, 5, 3, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3303 in the degree row witness data. -/
noncomputable def m3303 : CheckedMaskMove where
  level := 5
  source := 491139
  destination := 44542
  witness := ⟨#[6, 1, 0, 3, 5, 2, 4], #[2, 1, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3304 in the degree row witness data. -/
noncomputable def m3304 : CheckedMaskMove where
  level := 5
  source := 491147
  destination := 120702
  witness := ⟨#[5, 1, 0, 2, 3, 4, 6], #[2, 1, 3, 4, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3305 in the degree row witness data. -/
noncomputable def m3305 : CheckedMaskMove where
  level := 5
  source := 555651
  destination := 3902
  witness := ⟨#[5, 1, 0, 4, 3, 6, 2], #[2, 1, 6, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3306 in the degree row witness data. -/
noncomputable def m3306 : CheckedMaskMove where
  level := 5
  source := 555651
  destination := 3902
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3307 in the degree row witness data. -/
noncomputable def m3307 : CheckedMaskMove where
  level := 5
  source := 555683
  destination := 7870
  witness := ⟨#[3, 1, 0, 5, 4, 6, 2], #[2, 1, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3308 in the degree row witness data. -/
noncomputable def m3308 : CheckedMaskMove where
  level := 5
  source := 555683
  destination := 7870
  witness := ⟨#[3, 1, 0, 6, 4, 5, 2], #[2, 1, 6, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3309 in the degree row witness data. -/
noncomputable def m3309 : CheckedMaskMove where
  level := 5
  source := 555691
  destination := 40574
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3310 in the degree row witness data. -/
noncomputable def m3310 : CheckedMaskMove where
  level := 5
  source := 555691
  destination := 40574
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3311 in the degree row witness data. -/
noncomputable def m3311 : CheckedMaskMove where
  level := 5
  source := 555691
  destination := 40574
  witness := ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3312 in the degree row witness data. -/
noncomputable def m3312 : CheckedMaskMove where
  level := 5
  source := 556675
  destination := 3966
  witness := ⟨#[4, 1, 0, 5, 3, 6, 2], #[2, 1, 6, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3313 in the degree row witness data. -/
noncomputable def m3313 : CheckedMaskMove where
  level := 5
  source := 556675
  destination := 3966
  witness := ⟨#[5, 1, 0, 4, 3, 6, 2], #[2, 1, 6, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3314 in the degree row witness data. -/
noncomputable def m3314 : CheckedMaskMove where
  level := 5
  source := 556675
  destination := 3966
  witness := ⟨#[5, 1, 0, 6, 3, 4, 2], #[2, 1, 6, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3315 in the degree row witness data. -/
noncomputable def m3315 : CheckedMaskMove where
  level := 5
  source := 556675
  destination := 3966
  witness := ⟨#[6, 1, 0, 4, 3, 5, 2], #[2, 1, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3316 in the degree row witness data. -/
noncomputable def m3316 : CheckedMaskMove where
  level := 5
  source := 556675
  destination := 3966
  witness := ⟨#[6, 1, 0, 5, 3, 4, 2], #[2, 1, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3317 in the degree row witness data. -/
noncomputable def m3317 : CheckedMaskMove where
  level := 5
  source := 556683
  destination := 8126
  witness := ⟨#[3, 1, 0, 5, 2, 6, 4], #[2, 1, 4, 0, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3318 in the degree row witness data. -/
noncomputable def m3318 : CheckedMaskMove where
  level := 5
  source := 556683
  destination := 8126
  witness := ⟨#[3, 1, 0, 6, 2, 5, 4], #[2, 1, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3319 in the degree row witness data. -/
noncomputable def m3319 : CheckedMaskMove where
  level := 5
  source := 621187
  destination := 42430
  witness := ⟨#[6, 1, 0, 3, 5, 4, 2], #[2, 1, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3320 in the degree row witness data. -/
noncomputable def m3320 : CheckedMaskMove where
  level := 5
  source := 621219
  destination := 48701
  witness := ⟨#[5, 2, 0, 3, 6, 4, 1], #[2, 6, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3321 in the degree row witness data. -/
noncomputable def m3321 : CheckedMaskMove where
  level := 5
  source := 621219
  destination := 48701
  witness := ⟨#[5, 2, 0, 4, 6, 3, 1], #[2, 6, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3322 in the degree row witness data. -/
noncomputable def m3322 : CheckedMaskMove where
  level := 5
  source := 621227
  destination := 378107
  witness := ⟨#[1, 3, 0, 4, 2, 5, 6], #[2, 0, 4, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3323 in the degree row witness data. -/
noncomputable def m3323 : CheckedMaskMove where
  level := 5
  source := 621227
  destination := 378107
  witness := ⟨#[1, 3, 0, 4, 6, 5, 2], #[2, 0, 6, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3324 in the degree row witness data. -/
noncomputable def m3324 : CheckedMaskMove where
  level := 5
  source := 621227
  destination := 378107
  witness := ⟨#[1, 3, 0, 5, 2, 4, 6], #[2, 0, 4, 1, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3325 in the degree row witness data. -/
noncomputable def m3325 : CheckedMaskMove where
  level := 5
  source := 622211
  destination := 42494
  witness := ⟨#[6, 1, 0, 3, 5, 4, 2], #[2, 1, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3326 in the degree row witness data. -/
noncomputable def m3326 : CheckedMaskMove where
  level := 5
  source := 622211
  destination := 42494
  witness := ⟨#[6, 1, 0, 4, 5, 3, 2], #[2, 1, 6, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3327 in the degree row witness data. -/
noncomputable def m3327 : CheckedMaskMove where
  level := 5
  source := 622219
  destination := 59326
  witness := ⟨#[5, 1, 0, 3, 2, 4, 6], #[2, 1, 4, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3328 in the degree row witness data. -/
noncomputable def m3328 : CheckedMaskMove where
  level := 5
  source := 622219
  destination := 59326
  witness := ⟨#[5, 1, 0, 4, 2, 3, 6], #[2, 1, 4, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3329 in the degree row witness data. -/
noncomputable def m3329 : CheckedMaskMove where
  level := 5
  source := 686723
  destination := 7870
  witness := ⟨#[6, 1, 0, 3, 4, 5, 2], #[2, 1, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3330 in the degree row witness data. -/
noncomputable def m3330 : CheckedMaskMove where
  level := 5
  source := 686755
  destination := 15805
  witness := ⟨#[3, 2, 0, 4, 6, 5, 1], #[2, 6, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3331 in the degree row witness data. -/
noncomputable def m3331 : CheckedMaskMove where
  level := 5
  source := 686755
  destination := 15805
  witness := ⟨#[4, 2, 0, 3, 6, 5, 1], #[2, 6, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3332 in the degree row witness data. -/
noncomputable def m3332 : CheckedMaskMove where
  level := 5
  source := 686763
  destination := 48830
  witness := ⟨#[3, 1, 0, 5, 4, 6, 2], #[2, 1, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3333 in the degree row witness data. -/
noncomputable def m3333 : CheckedMaskMove where
  level := 5
  source := 687747
  destination := 7934
  witness := ⟨#[5, 1, 0, 3, 4, 6, 2], #[2, 1, 6, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3334 in the degree row witness data. -/
noncomputable def m3334 : CheckedMaskMove where
  level := 5
  source := 687747
  destination := 7934
  witness := ⟨#[6, 1, 0, 3, 4, 5, 2], #[2, 1, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3335 in the degree row witness data. -/
noncomputable def m3335 : CheckedMaskMove where
  level := 5
  source := 687755
  destination := 44926
  witness := ⟨#[4, 1, 0, 5, 3, 6, 2], #[2, 1, 6, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3336 in the degree row witness data. -/
noncomputable def m3336 : CheckedMaskMove where
  level := 5
  source := 752291
  destination := 48829
  witness := ⟨#[5, 2, 0, 3, 6, 4, 1], #[2, 6, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3337 in the degree row witness data. -/
noncomputable def m3337 : CheckedMaskMove where
  level := 5
  source := 752299
  destination := 380279
  witness := ⟨#[1, 4, 0, 3, 6, 5, 2], #[2, 0, 6, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3338 in the degree row witness data. -/
noncomputable def m3338 : CheckedMaskMove where
  level := 5
  source := 753283
  destination := 44542
  witness := ⟨#[6, 1, 0, 3, 5, 4, 2], #[2, 1, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3339 in the degree row witness data. -/
noncomputable def m3339 : CheckedMaskMove where
  level := 5
  source := 753291
  destination := 120702
  witness := ⟨#[5, 1, 0, 2, 3, 6, 4], #[2, 1, 3, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3340 in the degree row witness data. -/
noncomputable def m3340 : CheckedMaskMove where
  level := 5
  source := 817795
  destination := 7870
  witness := ⟨#[6, 1, 0, 5, 2, 3, 4], #[2, 1, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3341 in the degree row witness data. -/
noncomputable def m3341 : CheckedMaskMove where
  level := 5
  source := 817827
  destination := 44862
  witness := ⟨#[4, 1, 0, 6, 2, 5, 3], #[2, 1, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3342 in the degree row witness data. -/
noncomputable def m3342 : CheckedMaskMove where
  level := 5
  source := 817827
  destination := 44862
  witness := ⟨#[5, 1, 0, 6, 3, 4, 2], #[2, 1, 6, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3343 in the degree row witness data. -/
noncomputable def m3343 : CheckedMaskMove where
  level := 5
  source := 817835
  destination := 48830
  witness := ⟨#[3, 1, 0, 6, 2, 5, 4], #[2, 1, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3344 in the degree row witness data. -/
noncomputable def m3344 : CheckedMaskMove where
  level := 5
  source := 818819
  destination := 8126
  witness := ⟨#[5, 1, 0, 6, 2, 3, 4], #[2, 1, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3345 in the degree row witness data. -/
noncomputable def m3345 : CheckedMaskMove where
  level := 5
  source := 818819
  destination := 8126
  witness := ⟨#[6, 1, 0, 5, 2, 3, 4], #[2, 1, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3346 in the degree row witness data. -/
noncomputable def m3346 : CheckedMaskMove where
  level := 5
  source := 818827
  destination := 16318
  witness := ⟨#[3, 1, 0, 6, 2, 4, 5], #[2, 1, 4, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3347 in the degree row witness data. -/
noncomputable def m3347 : CheckedMaskMove where
  level := 5
  source := 818827
  destination := 16318
  witness := ⟨#[4, 1, 0, 6, 2, 3, 5], #[2, 1, 4, 5, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3348 in the degree row witness data. -/
noncomputable def m3348 : CheckedMaskMove where
  level := 5
  source := 883363
  destination := 120445
  witness := ⟨#[4, 2, 0, 6, 5, 1, 3], #[2, 5, 1, 6, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3349 in the degree row witness data. -/
noncomputable def m3349 : CheckedMaskMove where
  level := 5
  source := 883371
  destination := 380279
  witness := ⟨#[1, 4, 0, 5, 2, 3, 6], #[2, 0, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3350 in the degree row witness data. -/
noncomputable def m3350 : CheckedMaskMove where
  level := 5
  source := 884355
  destination := 44926
  witness := ⟨#[6, 1, 0, 5, 3, 2, 4], #[2, 1, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3351 in the degree row witness data. -/
noncomputable def m3351 : CheckedMaskMove where
  level := 5
  source := 884363
  destination := 61374
  witness := ⟨#[5, 1, 0, 4, 2, 3, 6], #[2, 1, 4, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3352 in the degree row witness data. -/
noncomputable def m3352 : CheckedMaskMove where
  level := 5
  source := 948899
  destination := 61245
  witness := ⟨#[5, 2, 0, 6, 4, 3, 1], #[2, 6, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3353 in the degree row witness data. -/
noncomputable def m3353 : CheckedMaskMove where
  level := 5
  source := 948899
  destination := 61245
  witness := ⟨#[6, 2, 0, 5, 4, 3, 1], #[2, 6, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3354 in the degree row witness data. -/
noncomputable def m3354 : CheckedMaskMove where
  level := 5
  source := 948907
  destination := 122686
  witness := ⟨#[4, 1, 0, 5, 2, 6, 3], #[2, 1, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3355 in the degree row witness data. -/
noncomputable def m3355 : CheckedMaskMove where
  level := 5
  source := 948907
  destination := 122686
  witness := ⟨#[4, 1, 0, 6, 3, 5, 2], #[2, 1, 6, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3356 in the degree row witness data. -/
noncomputable def m3356 : CheckedMaskMove where
  level := 5
  source := 949891
  destination := 44926
  witness := ⟨#[6, 1, 0, 5, 3, 4, 2], #[2, 1, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3357 in the degree row witness data. -/
noncomputable def m3357 : CheckedMaskMove where
  level := 5
  source := 949899
  destination := 61374
  witness := ⟨#[5, 1, 0, 4, 2, 6, 3], #[2, 1, 4, 6, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3358 in the degree row witness data. -/
noncomputable def m3358 : CheckedMaskMove where
  level := 5
  source := 949899
  destination := 61374
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3359 in the degree row witness data. -/
noncomputable def m3359 : CheckedMaskMove where
  level := 5
  source := 1014403
  destination := 111998
  witness := ⟨#[6, 1, 0, 2, 3, 4, 5], #[2, 1, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3360 in the degree row witness data. -/
noncomputable def m3360 : CheckedMaskMove where
  level := 5
  source := 1014435
  destination := 122683
  witness := ⟨#[5, 3, 0, 4, 6, 2, 1], #[2, 6, 5, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3361 in the degree row witness data. -/
noncomputable def m3361 : CheckedMaskMove where
  level := 5
  source := 1014443
  destination := 384764
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3362 in the degree row witness data. -/
noncomputable def m3362 : CheckedMaskMove where
  level := 5
  source := 1014443
  destination := 384764
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3363 in the degree row witness data. -/
noncomputable def m3363 : CheckedMaskMove where
  level := 5
  source := 1015427
  destination := 112126
  witness := ⟨#[6, 1, 0, 4, 5, 2, 3], #[2, 1, 5, 6, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3364 in the degree row witness data. -/
noncomputable def m3364 : CheckedMaskMove where
  level := 5
  source := 1015435
  destination := 128958
  witness := ⟨#[6, 1, 0, 3, 2, 4, 5], #[2, 1, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3365 in the degree row witness data. -/
noncomputable def m3365 : CheckedMaskMove where
  level := 5
  source := 1054867
  destination := 6828
  witness := ⟨#[3, 2, 0, 4, 6, 1, 5], #[2, 5, 1, 0, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3366 in the degree row witness data. -/
noncomputable def m3366 : CheckedMaskMove where
  level := 5
  source := 1054875
  destination := 42101
  witness := ⟨#[0, 5, 1, 2, 6, 3, 4], #[0, 2, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3367 in the degree row witness data. -/
noncomputable def m3367 : CheckedMaskMove where
  level := 5
  source := 1054899
  destination := 39538
  witness := ⟨#[2, 1, 0, 5, 6, 3, 4], #[2, 1, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3368 in the degree row witness data. -/
noncomputable def m3368 : CheckedMaskMove where
  level := 5
  source := 1054907
  destination := 42109
  witness := ⟨#[0, 5, 1, 2, 6, 3, 4], #[0, 2, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3369 in the degree row witness data. -/
noncomputable def m3369 : CheckedMaskMove where
  level := 5
  source := 1120403
  destination := 7084
  witness := ⟨#[3, 2, 0, 4, 6, 1, 5], #[2, 5, 1, 0, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3370 in the degree row witness data. -/
noncomputable def m3370 : CheckedMaskMove where
  level := 5
  source := 1120403
  destination := 7084
  witness := ⟨#[3, 2, 1, 4, 5, 0, 6], #[5, 2, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3371 in the degree row witness data. -/
noncomputable def m3371 : CheckedMaskMove where
  level := 5
  source := 1120403
  destination := 7084
  witness := ⟨#[4, 2, 0, 3, 6, 1, 5], #[2, 5, 1, 3, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3372 in the degree row witness data. -/
noncomputable def m3372 : CheckedMaskMove where
  level := 5
  source := 1120411
  destination := 42222
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3373 in the degree row witness data. -/
noncomputable def m3373 : CheckedMaskMove where
  level := 5
  source := 1120435
  destination := 42222
  witness := ⟨#[0, 6, 2, 1, 5, 3, 4], #[0, 3, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3374 in the degree row witness data. -/
noncomputable def m3374 : CheckedMaskMove where
  level := 5
  source := 1120443
  destination := 42238
  witness := ⟨#[0, 6, 2, 1, 5, 3, 4], #[0, 3, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3375 in the degree row witness data. -/
noncomputable def m3375 : CheckedMaskMove where
  level := 5
  source := 1120443
  destination := 42238
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3376 in the degree row witness data. -/
noncomputable def m3376 : CheckedMaskMove where
  level := 5
  source := 1185939
  destination := 42218
  witness := ⟨#[0, 6, 2, 1, 5, 4, 3], #[0, 3, 2, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3377 in the degree row witness data. -/
noncomputable def m3377 : CheckedMaskMove where
  level := 5
  source := 1185939
  destination := 42218
  witness := ⟨#[1, 6, 2, 0, 5, 3, 4], #[3, 0, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3378 in the degree row witness data. -/
noncomputable def m3378 : CheckedMaskMove where
  level := 5
  source := 1185947
  destination := 42234
  witness := ⟨#[0, 6, 2, 1, 5, 4, 3], #[0, 3, 2, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3379 in the degree row witness data. -/
noncomputable def m3379 : CheckedMaskMove where
  level := 5
  source := 1185971
  destination := 42222
  witness := ⟨#[0, 6, 2, 1, 5, 4, 3], #[0, 3, 2, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3380 in the degree row witness data. -/
noncomputable def m3380 : CheckedMaskMove where
  level := 5
  source := 1185979
  destination := 42238
  witness := ⟨#[0, 6, 2, 1, 5, 4, 3], #[0, 3, 2, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3381 in the degree row witness data. -/
noncomputable def m3381 : CheckedMaskMove where
  level := 5
  source := 1185979
  destination := 42238
  witness := ⟨#[0, 6, 3, 1, 4, 5, 2], #[0, 3, 6, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3382 in the degree row witness data. -/
noncomputable def m3382 : CheckedMaskMove where
  level := 5
  source := 1251475
  destination := 42222
  witness := ⟨#[1, 6, 2, 0, 5, 3, 4], #[3, 0, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3383 in the degree row witness data. -/
noncomputable def m3383 : CheckedMaskMove where
  level := 5
  source := 1251483
  destination := 42486
  witness := ⟨#[0, 6, 2, 1, 5, 3, 4], #[0, 3, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3384 in the degree row witness data. -/
noncomputable def m3384 : CheckedMaskMove where
  level := 5
  source := 1251507
  destination := 42478
  witness := ⟨#[0, 6, 2, 1, 5, 3, 4], #[0, 3, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3385 in the degree row witness data. -/
noncomputable def m3385 : CheckedMaskMove where
  level := 5
  source := 1251507
  destination := 42478
  witness := ⟨#[1, 6, 2, 0, 5, 3, 4], #[3, 0, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3386 in the degree row witness data. -/
noncomputable def m3386 : CheckedMaskMove where
  level := 5
  source := 1251515
  destination := 42494
  witness := ⟨#[0, 6, 2, 1, 5, 3, 4], #[0, 3, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3387 in the degree row witness data. -/
noncomputable def m3387 : CheckedMaskMove where
  level := 5
  source := 1317011
  destination := 7092
  witness := ⟨#[3, 2, 1, 4, 5, 0, 6], #[5, 2, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3388 in the degree row witness data. -/
noncomputable def m3388 : CheckedMaskMove where
  level := 5
  source := 1317019
  destination := 43889
  witness := ⟨#[1, 4, 2, 3, 5, 0, 6], #[5, 0, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3389 in the degree row witness data. -/
noncomputable def m3389 : CheckedMaskMove where
  level := 5
  source := 1317043
  destination := 44341
  witness := ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3390 in the degree row witness data. -/
noncomputable def m3390 : CheckedMaskMove where
  level := 5
  source := 1317051
  destination := 44349
  witness := ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3391 in the degree row witness data. -/
noncomputable def m3391 : CheckedMaskMove where
  level := 5
  source := 1382547
  destination := 7100
  witness := ⟨#[3, 2, 1, 4, 5, 0, 6], #[5, 2, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3392 in the degree row witness data. -/
noncomputable def m3392 : CheckedMaskMove where
  level := 5
  source := 1382547
  destination := 7100
  witness := ⟨#[4, 2, 1, 3, 5, 0, 6], #[5, 2, 1, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3393 in the degree row witness data. -/
noncomputable def m3393 : CheckedMaskMove where
  level := 5
  source := 1382555
  destination := 43893
  witness := ⟨#[1, 4, 2, 3, 5, 0, 6], #[5, 0, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3394 in the degree row witness data. -/
noncomputable def m3394 : CheckedMaskMove where
  level := 5
  source := 1382579
  destination := 44405
  witness := ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3395 in the degree row witness data. -/
noncomputable def m3395 : CheckedMaskMove where
  level := 5
  source := 1382587
  destination := 44413
  witness := ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3396 in the degree row witness data. -/
noncomputable def m3396 : CheckedMaskMove where
  level := 5
  source := 1448083
  destination := 44404
  witness := ⟨#[2, 5, 3, 0, 4, 1, 6], #[3, 5, 0, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3397 in the degree row witness data. -/
noncomputable def m3397 : CheckedMaskMove where
  level := 5
  source := 1448083
  destination := 44404
  witness := ⟨#[3, 4, 2, 1, 5, 0, 6], #[5, 3, 2, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3398 in the degree row witness data. -/
noncomputable def m3398 : CheckedMaskMove where
  level := 5
  source := 1448091
  destination := 44536
  witness := ⟨#[1, 6, 4, 0, 3, 2, 5], #[3, 0, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3399 in the degree row witness data. -/
noncomputable def m3399 : CheckedMaskMove where
  level := 5
  source := 1448115
  destination := 44858
  witness := ⟨#[0, 6, 4, 1, 3, 2, 5], #[0, 3, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3400 in the degree row witness data. -/
noncomputable def m3400 : CheckedMaskMove where
  level := 5
  source := 1448123
  destination := 44862
  witness := ⟨#[0, 6, 4, 1, 3, 2, 5], #[0, 3, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3401 in the degree row witness data. -/
noncomputable def m3401 : CheckedMaskMove where
  level := 5
  source := 1448123
  destination := 44862
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3402 in the degree row witness data. -/
noncomputable def m3402 : CheckedMaskMove where
  level := 5
  source := 1513619
  destination := 44405
  witness := ⟨#[2, 5, 3, 0, 4, 1, 6], #[3, 5, 0, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3403 in the degree row witness data. -/
noncomputable def m3403 : CheckedMaskMove where
  level := 5
  source := 1513619
  destination := 44405
  witness := ⟨#[3, 4, 2, 1, 5, 0, 6], #[5, 3, 2, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3404 in the degree row witness data. -/
noncomputable def m3404 : CheckedMaskMove where
  level := 5
  source := 1513627
  destination := 44538
  witness := ⟨#[1, 6, 4, 0, 3, 2, 5], #[3, 0, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3405 in the degree row witness data. -/
noncomputable def m3405 : CheckedMaskMove where
  level := 5
  source := 1513651
  destination := 44922
  witness := ⟨#[0, 6, 4, 1, 3, 2, 5], #[0, 3, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3406 in the degree row witness data. -/
noncomputable def m3406 : CheckedMaskMove where
  level := 5
  source := 1513651
  destination := 44922
  witness := ⟨#[1, 6, 4, 0, 3, 2, 5], #[3, 0, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3407 in the degree row witness data. -/
noncomputable def m3407 : CheckedMaskMove where
  level := 5
  source := 1513659
  destination := 44926
  witness := ⟨#[0, 6, 4, 1, 3, 2, 5], #[0, 3, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3408 in the degree row witness data. -/
noncomputable def m3408 : CheckedMaskMove where
  level := 5
  source := 1579155
  destination := 44340
  witness := ⟨#[0, 5, 3, 2, 4, 6, 1], #[0, 6, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3409 in the degree row witness data. -/
noncomputable def m3409 : CheckedMaskMove where
  level := 5
  source := 1579155
  destination := 44340
  witness := ⟨#[3, 2, 0, 5, 6, 4, 1], #[2, 6, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3410 in the degree row witness data. -/
noncomputable def m3410 : CheckedMaskMove where
  level := 5
  source := 1579163
  destination := 44348
  witness := ⟨#[0, 5, 3, 2, 4, 6, 1], #[0, 6, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3411 in the degree row witness data. -/
noncomputable def m3411 : CheckedMaskMove where
  level := 5
  source := 1579163
  destination := 44348
  witness := ⟨#[0, 6, 4, 1, 3, 5, 2], #[0, 3, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3412 in the degree row witness data. -/
noncomputable def m3412 : CheckedMaskMove where
  level := 5
  source := 1579187
  destination := 44341
  witness := ⟨#[0, 5, 3, 2, 4, 6, 1], #[0, 6, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3413 in the degree row witness data. -/
noncomputable def m3413 : CheckedMaskMove where
  level := 5
  source := 1579195
  destination := 44349
  witness := ⟨#[0, 5, 3, 2, 4, 6, 1], #[0, 6, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3414 in the degree row witness data. -/
noncomputable def m3414 : CheckedMaskMove where
  level := 5
  source := 1644691
  destination := 44856
  witness := ⟨#[0, 6, 4, 1, 3, 5, 2], #[0, 3, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3415 in the degree row witness data. -/
noncomputable def m3415 : CheckedMaskMove where
  level := 5
  source := 1644691
  destination := 44856
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3416 in the degree row witness data. -/
noncomputable def m3416 : CheckedMaskMove where
  level := 5
  source := 1644691
  destination := 44856
  witness := ⟨#[1, 6, 4, 0, 3, 5, 2], #[3, 0, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3417 in the degree row witness data. -/
noncomputable def m3417 : CheckedMaskMove where
  level := 5
  source := 1644699
  destination := 44858
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3418 in the degree row witness data. -/
noncomputable def m3418 : CheckedMaskMove where
  level := 5
  source := 1644723
  destination := 44858
  witness := ⟨#[0, 6, 4, 1, 3, 5, 2], #[0, 3, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3419 in the degree row witness data. -/
noncomputable def m3419 : CheckedMaskMove where
  level := 5
  source := 1644731
  destination := 44862
  witness := ⟨#[0, 6, 4, 1, 3, 5, 2], #[0, 3, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3420 in the degree row witness data. -/
noncomputable def m3420 : CheckedMaskMove where
  level := 5
  source := 1644731
  destination := 44862
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3421 in the degree row witness data. -/
noncomputable def m3421 : CheckedMaskMove where
  level := 5
  source := 1710227
  destination := 44404
  witness := ⟨#[0, 5, 3, 2, 4, 6, 1], #[0, 6, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3422 in the degree row witness data. -/
noncomputable def m3422 : CheckedMaskMove where
  level := 5
  source := 1710227
  destination := 44404
  witness := ⟨#[1, 4, 2, 3, 5, 6, 0], #[6, 0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3423 in the degree row witness data. -/
noncomputable def m3423 : CheckedMaskMove where
  level := 5
  source := 1710235
  destination := 44412
  witness := ⟨#[0, 5, 3, 2, 4, 6, 1], #[0, 6, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3424 in the degree row witness data. -/
noncomputable def m3424 : CheckedMaskMove where
  level := 5
  source := 1710235
  destination := 44412
  witness := ⟨#[0, 6, 4, 1, 3, 5, 2], #[0, 3, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3425 in the degree row witness data. -/
noncomputable def m3425 : CheckedMaskMove where
  level := 5
  source := 1710259
  destination := 44405
  witness := ⟨#[0, 5, 3, 2, 4, 6, 1], #[0, 6, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3426 in the degree row witness data. -/
noncomputable def m3426 : CheckedMaskMove where
  level := 5
  source := 1710267
  destination := 44413
  witness := ⟨#[0, 5, 3, 2, 4, 6, 1], #[0, 6, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3427 in the degree row witness data. -/
noncomputable def m3427 : CheckedMaskMove where
  level := 5
  source := 1775763
  destination := 44858
  witness := ⟨#[1, 6, 4, 0, 3, 5, 2], #[3, 0, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3428 in the degree row witness data. -/
noncomputable def m3428 : CheckedMaskMove where
  level := 5
  source := 1775771
  destination := 44924
  witness := ⟨#[0, 6, 4, 1, 3, 5, 2], #[0, 3, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3429 in the degree row witness data. -/
noncomputable def m3429 : CheckedMaskMove where
  level := 5
  source := 1775795
  destination := 44922
  witness := ⟨#[0, 6, 4, 1, 3, 5, 2], #[0, 3, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3430 in the degree row witness data. -/
noncomputable def m3430 : CheckedMaskMove where
  level := 5
  source := 1775795
  destination := 44922
  witness := ⟨#[1, 6, 4, 0, 3, 5, 2], #[3, 0, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3431 in the degree row witness data. -/
noncomputable def m3431 : CheckedMaskMove where
  level := 5
  source := 1775803
  destination := 44926
  witness := ⟨#[0, 6, 4, 1, 3, 5, 2], #[0, 3, 6, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3432 in the degree row witness data. -/
noncomputable def m3432 : CheckedMaskMove where
  level := 5
  source := 1841299
  destination := 48692
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3433 in the degree row witness data. -/
noncomputable def m3433 : CheckedMaskMove where
  level := 5
  source := 1841299
  destination := 48692
  witness := ⟨#[5, 1, 0, 6, 3, 2, 4], #[2, 1, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3434 in the degree row witness data. -/
noncomputable def m3434 : CheckedMaskMove where
  level := 5
  source := 1841307
  destination := 48694
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3435 in the degree row witness data. -/
noncomputable def m3435 : CheckedMaskMove where
  level := 5
  source := 1841331
  destination := 48700
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3436 in the degree row witness data. -/
noncomputable def m3436 : CheckedMaskMove where
  level := 5
  source := 1841339
  destination := 48702
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3437 in the degree row witness data. -/
noncomputable def m3437 : CheckedMaskMove where
  level := 5
  source := 1906835
  destination := 48820
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3438 in the degree row witness data. -/
noncomputable def m3438 : CheckedMaskMove where
  level := 5
  source := 1906835
  destination := 48820
  witness := ⟨#[1, 6, 5, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3439 in the degree row witness data. -/
noncomputable def m3439 : CheckedMaskMove where
  level := 5
  source := 1906843
  destination := 48822
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3440 in the degree row witness data. -/
noncomputable def m3440 : CheckedMaskMove where
  level := 5
  source := 1906867
  destination := 48828
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3441 in the degree row witness data. -/
noncomputable def m3441 : CheckedMaskMove where
  level := 5
  source := 1906875
  destination := 48830
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3442 in the degree row witness data. -/
noncomputable def m3442 : CheckedMaskMove where
  level := 5
  source := 1972371
  destination := 48824
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3443 in the degree row witness data. -/
noncomputable def m3443 : CheckedMaskMove where
  level := 5
  source := 1972371
  destination := 48824
  witness := ⟨#[1, 6, 5, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3444 in the degree row witness data. -/
noncomputable def m3444 : CheckedMaskMove where
  level := 5
  source := 1972379
  destination := 48826
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3445 in the degree row witness data. -/
noncomputable def m3445 : CheckedMaskMove where
  level := 5
  source := 1972403
  destination := 48828
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3446 in the degree row witness data. -/
noncomputable def m3446 : CheckedMaskMove where
  level := 5
  source := 1972411
  destination := 48830
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3447 in the degree row witness data. -/
noncomputable def m3447 : CheckedMaskMove where
  level := 5
  source := 2037907
  destination := 48828
  witness := ⟨#[1, 6, 5, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3448 in the degree row witness data. -/
noncomputable def m3448 : CheckedMaskMove where
  level := 5
  source := 2037915
  destination := 48892
  witness := ⟨#[1, 6, 5, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3449 in the degree row witness data. -/
noncomputable def m3449 : CheckedMaskMove where
  level := 5
  source := 2037939
  destination := 49084
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3450 in the degree row witness data. -/
noncomputable def m3450 : CheckedMaskMove where
  level := 5
  source := 2037939
  destination := 49084
  witness := ⟨#[1, 6, 5, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3451 in the degree row witness data. -/
noncomputable def m3451 : CheckedMaskMove where
  level := 5
  source := 2037947
  destination := 49086
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3452 in the degree row witness data. -/
noncomputable def m3452 : CheckedMaskMove where
  level := 4
  source := 18131
  destination := 2012
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3453 in the degree row witness data. -/
noncomputable def m3453 : CheckedMaskMove where
  level := 4
  source := 18131
  destination := 2012
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3454 in the degree row witness data. -/
noncomputable def m3454 : CheckedMaskMove where
  level := 4
  source := 18131
  destination := 2012
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3455 in the degree row witness data. -/
noncomputable def m3455 : CheckedMaskMove where
  level := 4
  source := 18131
  destination := 2012
  witness := ⟨#[3, 1, 0, 5, 4, 2], #[2, 1, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3456 in the degree row witness data. -/
noncomputable def m3456 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3457 in the degree row witness data. -/
noncomputable def m3457 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3458 in the degree row witness data. -/
noncomputable def m3458 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3459 in the degree row witness data. -/
noncomputable def m3459 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3460 in the degree row witness data. -/
noncomputable def m3460 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3461 in the degree row witness data. -/
noncomputable def m3461 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3462 in the degree row witness data. -/
noncomputable def m3462 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3463 in the degree row witness data. -/
noncomputable def m3463 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3464 in the degree row witness data. -/
noncomputable def m3464 : CheckedMaskMove where
  level := 5
  source := 32643
  destination := 2046
  witness := ⟨#[2, 0, 1, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3465 in the degree row witness data. -/
noncomputable def m3465 : CheckedMaskMove where
  level := 5
  source := 32643
  destination := 2046
  witness := ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3466 in the degree row witness data. -/
noncomputable def m3466 : CheckedMaskMove where
  level := 5
  source := 32643
  destination := 2046
  witness := ⟨#[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3467 in the degree row witness data. -/
noncomputable def m3467 : CheckedMaskMove where
  level := 5
  source := 32643
  destination := 2046
  witness := ⟨#[2, 1, 0, 4, 5, 3, 6], #[2, 1, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3468 in the degree row witness data. -/
noncomputable def m3468 : CheckedMaskMove where
  level := 5
  source := 32643
  destination := 2046
  witness := ⟨#[3, 0, 1, 4, 5, 2, 6], #[1, 2, 5, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3469 in the degree row witness data. -/
noncomputable def m3469 : CheckedMaskMove where
  level := 5
  source := 32643
  destination := 2046
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3470 in the degree row witness data. -/
noncomputable def m3470 : CheckedMaskMove where
  level := 5
  source := 32643
  destination := 2046
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3471 in the degree row witness data. -/
noncomputable def m3471 : CheckedMaskMove where
  level := 5
  source := 32643
  destination := 2046
  witness := ⟨#[4, 1, 0, 3, 5, 2, 6], #[2, 1, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3472 in the degree row witness data. -/
noncomputable def m3472 : CheckedMaskMove where
  level := 5
  source := 98179
  destination := 4094
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3473 in the degree row witness data. -/
noncomputable def m3473 : CheckedMaskMove where
  level := 5
  source := 98179
  destination := 4094
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3474 in the degree row witness data. -/
noncomputable def m3474 : CheckedMaskMove where
  level := 5
  source := 98179
  destination := 4094
  witness := ⟨#[4, 1, 0, 2, 5, 3, 6], #[2, 1, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3475 in the degree row witness data. -/
noncomputable def m3475 : CheckedMaskMove where
  level := 5
  source := 98179
  destination := 4094
  witness := ⟨#[4, 1, 0, 3, 5, 2, 6], #[2, 1, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3476 in the degree row witness data. -/
noncomputable def m3476 : CheckedMaskMove where
  level := 5
  source := 163715
  destination := 4094
  witness := ⟨#[4, 0, 1, 2, 5, 6, 3], #[1, 2, 3, 6, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3477 in the degree row witness data. -/
noncomputable def m3477 : CheckedMaskMove where
  level := 5
  source := 163715
  destination := 4094
  witness := ⟨#[4, 0, 1, 2, 6, 5, 3], #[1, 2, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3478 in the degree row witness data. -/
noncomputable def m3478 : CheckedMaskMove where
  level := 5
  source := 163715
  destination := 4094
  witness := ⟨#[4, 1, 0, 2, 5, 6, 3], #[2, 1, 3, 6, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3479 in the degree row witness data. -/
noncomputable def m3479 : CheckedMaskMove where
  level := 5
  source := 163715
  destination := 4094
  witness := ⟨#[4, 1, 0, 2, 6, 5, 3], #[2, 1, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3480 in the degree row witness data. -/
noncomputable def m3480 : CheckedMaskMove where
  level := 5
  source := 163715
  destination := 4094
  witness := ⟨#[5, 0, 1, 2, 6, 4, 3], #[1, 2, 3, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3481 in the degree row witness data. -/
noncomputable def m3481 : CheckedMaskMove where
  level := 5
  source := 163715
  destination := 4094
  witness := ⟨#[5, 1, 0, 2, 6, 4, 3], #[2, 1, 3, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3482 in the degree row witness data. -/
noncomputable def m3482 : CheckedMaskMove where
  level := 5
  source := 229251
  destination := 8190
  witness := ⟨#[5, 0, 1, 2, 6, 3, 4], #[1, 2, 3, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3483 in the degree row witness data. -/
noncomputable def m3483 : CheckedMaskMove where
  level := 5
  source := 229251
  destination := 8190
  witness := ⟨#[5, 1, 0, 2, 6, 3, 4], #[2, 1, 3, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3484 in the degree row witness data. -/
noncomputable def m3484 : CheckedMaskMove where
  level := 5
  source := 294787
  destination := 4094
  witness := ⟨#[4, 0, 1, 5, 2, 3, 6], #[1, 2, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3485 in the degree row witness data. -/
noncomputable def m3485 : CheckedMaskMove where
  level := 5
  source := 294787
  destination := 4094
  witness := ⟨#[4, 0, 1, 5, 3, 2, 6], #[1, 2, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3486 in the degree row witness data. -/
noncomputable def m3486 : CheckedMaskMove where
  level := 5
  source := 294787
  destination := 4094
  witness := ⟨#[4, 1, 0, 5, 2, 3, 6], #[2, 1, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3487 in the degree row witness data. -/
noncomputable def m3487 : CheckedMaskMove where
  level := 5
  source := 294787
  destination := 4094
  witness := ⟨#[4, 1, 0, 5, 3, 2, 6], #[2, 1, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3488 in the degree row witness data. -/
noncomputable def m3488 : CheckedMaskMove where
  level := 5
  source := 294787
  destination := 4094
  witness := ⟨#[5, 0, 1, 4, 3, 2, 6], #[1, 2, 5, 4, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3489 in the degree row witness data. -/
noncomputable def m3489 : CheckedMaskMove where
  level := 5
  source := 294787
  destination := 4094
  witness := ⟨#[5, 1, 0, 4, 3, 2, 6], #[2, 1, 5, 4, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3490 in the degree row witness data. -/
noncomputable def m3490 : CheckedMaskMove where
  level := 5
  source := 360323
  destination := 8190
  witness := ⟨#[5, 0, 1, 3, 4, 2, 6], #[1, 2, 5, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3491 in the degree row witness data. -/
noncomputable def m3491 : CheckedMaskMove where
  level := 5
  source := 360323
  destination := 8190
  witness := ⟨#[5, 1, 0, 3, 4, 2, 6], #[2, 1, 5, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3492 in the degree row witness data. -/
noncomputable def m3492 : CheckedMaskMove where
  level := 5
  source := 425859
  destination := 43006
  witness := ⟨#[6, 0, 1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3493 in the degree row witness data. -/
noncomputable def m3493 : CheckedMaskMove where
  level := 5
  source := 425859
  destination := 43006
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3494 in the degree row witness data. -/
noncomputable def m3494 : CheckedMaskMove where
  level := 5
  source := 425859
  destination := 43006
  witness := ⟨#[6, 0, 1, 3, 5, 2, 4], #[1, 2, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3495 in the degree row witness data. -/
noncomputable def m3495 : CheckedMaskMove where
  level := 5
  source := 425859
  destination := 43006
  witness := ⟨#[6, 1, 0, 2, 3, 4, 5], #[2, 1, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3496 in the degree row witness data. -/
noncomputable def m3496 : CheckedMaskMove where
  level := 5
  source := 425859
  destination := 43006
  witness := ⟨#[6, 1, 0, 2, 4, 3, 5], #[2, 1, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3497 in the degree row witness data. -/
noncomputable def m3497 : CheckedMaskMove where
  level := 5
  source := 425859
  destination := 43006
  witness := ⟨#[6, 1, 0, 3, 5, 2, 4], #[2, 1, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3498 in the degree row witness data. -/
noncomputable def m3498 : CheckedMaskMove where
  level := 5
  source := 491395
  destination := 45054
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3499 in the degree row witness data. -/
noncomputable def m3499 : CheckedMaskMove where
  level := 5
  source := 491395
  destination := 45054
  witness := ⟨#[6, 0, 1, 3, 5, 2, 4], #[1, 2, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3500 in the degree row witness data. -/
noncomputable def m3500 : CheckedMaskMove where
  level := 5
  source := 491395
  destination := 45054
  witness := ⟨#[6, 1, 0, 3, 5, 2, 4], #[2, 1, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3501 in the degree row witness data. -/
noncomputable def m3501 : CheckedMaskMove where
  level := 5
  source := 556931
  destination := 4094
  witness := ⟨#[4, 0, 1, 5, 2, 6, 3], #[1, 2, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3502 in the degree row witness data. -/
noncomputable def m3502 : CheckedMaskMove where
  level := 5
  source := 556931
  destination := 4094
  witness := ⟨#[4, 0, 1, 6, 2, 5, 3], #[1, 2, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3503 in the degree row witness data. -/
noncomputable def m3503 : CheckedMaskMove where
  level := 5
  source := 556931
  destination := 4094
  witness := ⟨#[4, 1, 0, 5, 2, 6, 3], #[2, 1, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3504 in the degree row witness data. -/
noncomputable def m3504 : CheckedMaskMove where
  level := 5
  source := 556931
  destination := 4094
  witness := ⟨#[4, 1, 0, 6, 2, 5, 3], #[2, 1, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3505 in the degree row witness data. -/
noncomputable def m3505 : CheckedMaskMove where
  level := 5
  source := 556931
  destination := 4094
  witness := ⟨#[5, 0, 1, 6, 2, 4, 3], #[1, 2, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3506 in the degree row witness data. -/
noncomputable def m3506 : CheckedMaskMove where
  level := 5
  source := 556931
  destination := 4094
  witness := ⟨#[6, 0, 1, 4, 2, 5, 3], #[1, 2, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3507 in the degree row witness data. -/
noncomputable def m3507 : CheckedMaskMove where
  level := 5
  source := 556931
  destination := 4094
  witness := ⟨#[6, 0, 1, 5, 2, 4, 3], #[1, 2, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3508 in the degree row witness data. -/
noncomputable def m3508 : CheckedMaskMove where
  level := 5
  source := 556931
  destination := 4094
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3509 in the degree row witness data. -/
noncomputable def m3509 : CheckedMaskMove where
  level := 5
  source := 622467
  destination := 43006
  witness := ⟨#[6, 0, 1, 2, 3, 5, 4], #[1, 2, 3, 4, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3510 in the degree row witness data. -/
noncomputable def m3510 : CheckedMaskMove where
  level := 5
  source := 622467
  destination := 43006
  witness := ⟨#[6, 0, 1, 3, 2, 4, 5], #[1, 2, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3511 in the degree row witness data. -/
noncomputable def m3511 : CheckedMaskMove where
  level := 5
  source := 622467
  destination := 43006
  witness := ⟨#[6, 0, 1, 5, 3, 2, 4], #[1, 2, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3512 in the degree row witness data. -/
noncomputable def m3512 : CheckedMaskMove where
  level := 5
  source := 622467
  destination := 43006
  witness := ⟨#[6, 1, 0, 2, 3, 5, 4], #[2, 1, 3, 4, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3513 in the degree row witness data. -/
noncomputable def m3513 : CheckedMaskMove where
  level := 5
  source := 622467
  destination := 43006
  witness := ⟨#[6, 1, 0, 3, 2, 4, 5], #[2, 1, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3514 in the degree row witness data. -/
noncomputable def m3514 : CheckedMaskMove where
  level := 5
  source := 622467
  destination := 43006
  witness := ⟨#[6, 1, 0, 5, 3, 2, 4], #[2, 1, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3515 in the degree row witness data. -/
noncomputable def m3515 : CheckedMaskMove where
  level := 5
  source := 688003
  destination := 8190
  witness := ⟨#[5, 0, 1, 3, 4, 6, 2], #[1, 2, 6, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3516 in the degree row witness data. -/
noncomputable def m3516 : CheckedMaskMove where
  level := 5
  source := 688003
  destination := 8190
  witness := ⟨#[5, 1, 0, 3, 4, 6, 2], #[2, 1, 6, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3517 in the degree row witness data. -/
noncomputable def m3517 : CheckedMaskMove where
  level := 5
  source := 688003
  destination := 8190
  witness := ⟨#[6, 0, 1, 3, 4, 5, 2], #[1, 2, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3518 in the degree row witness data. -/
noncomputable def m3518 : CheckedMaskMove where
  level := 5
  source := 688003
  destination := 8190
  witness := ⟨#[6, 1, 0, 3, 4, 5, 2], #[2, 1, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3519 in the degree row witness data. -/
noncomputable def m3519 : CheckedMaskMove where
  level := 5
  source := 753539
  destination := 45054
  witness := ⟨#[6, 0, 1, 2, 4, 5, 3], #[1, 2, 3, 6, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3520 in the degree row witness data. -/
noncomputable def m3520 : CheckedMaskMove where
  level := 5
  source := 753539
  destination := 45054
  witness := ⟨#[6, 0, 1, 3, 5, 4, 2], #[1, 2, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3521 in the degree row witness data. -/
noncomputable def m3521 : CheckedMaskMove where
  level := 5
  source := 753539
  destination := 45054
  witness := ⟨#[6, 1, 0, 2, 4, 5, 3], #[2, 1, 3, 6, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3522 in the degree row witness data. -/
noncomputable def m3522 : CheckedMaskMove where
  level := 5
  source := 753539
  destination := 45054
  witness := ⟨#[6, 1, 0, 3, 5, 4, 2], #[2, 1, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3523 in the degree row witness data. -/
noncomputable def m3523 : CheckedMaskMove where
  level := 5
  source := 819075
  destination := 8190
  witness := ⟨#[5, 0, 1, 6, 2, 3, 4], #[1, 2, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3524 in the degree row witness data. -/
noncomputable def m3524 : CheckedMaskMove where
  level := 5
  source := 819075
  destination := 8190
  witness := ⟨#[5, 1, 0, 6, 2, 3, 4], #[2, 1, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3525 in the degree row witness data. -/
noncomputable def m3525 : CheckedMaskMove where
  level := 5
  source := 819075
  destination := 8190
  witness := ⟨#[6, 0, 1, 5, 2, 3, 4], #[1, 2, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3526 in the degree row witness data. -/
noncomputable def m3526 : CheckedMaskMove where
  level := 5
  source := 819075
  destination := 8190
  witness := ⟨#[6, 1, 0, 5, 2, 3, 4], #[2, 1, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3527 in the degree row witness data. -/
noncomputable def m3527 : CheckedMaskMove where
  level := 5
  source := 884611
  destination := 45054
  witness := ⟨#[6, 0, 1, 5, 3, 2, 4], #[1, 2, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3528 in the degree row witness data. -/
noncomputable def m3528 : CheckedMaskMove where
  level := 5
  source := 884611
  destination := 45054
  witness := ⟨#[6, 1, 0, 5, 3, 2, 4], #[2, 1, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3529 in the degree row witness data. -/
noncomputable def m3529 : CheckedMaskMove where
  level := 5
  source := 950147
  destination := 45054
  witness := ⟨#[6, 0, 1, 4, 2, 5, 3], #[1, 2, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3530 in the degree row witness data. -/
noncomputable def m3530 : CheckedMaskMove where
  level := 5
  source := 950147
  destination := 45054
  witness := ⟨#[6, 0, 1, 5, 3, 4, 2], #[1, 2, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3531 in the degree row witness data. -/
noncomputable def m3531 : CheckedMaskMove where
  level := 5
  source := 950147
  destination := 45054
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3532 in the degree row witness data. -/
noncomputable def m3532 : CheckedMaskMove where
  level := 5
  source := 950147
  destination := 45054
  witness := ⟨#[6, 1, 0, 5, 3, 4, 2], #[2, 1, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3533 in the degree row witness data. -/
noncomputable def m3533 : CheckedMaskMove where
  level := 5
  source := 1015683
  destination := 112638
  witness := ⟨#[6, 0, 1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3534 in the degree row witness data. -/
noncomputable def m3534 : CheckedMaskMove where
  level := 5
  source := 1015683
  destination := 112638
  witness := ⟨#[6, 0, 1, 4, 5, 2, 3], #[1, 2, 5, 6, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3535 in the degree row witness data. -/
noncomputable def m3535 : CheckedMaskMove where
  level := 5
  source := 1015683
  destination := 112638
  witness := ⟨#[6, 1, 0, 2, 3, 4, 5], #[2, 1, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3536 in the degree row witness data. -/
noncomputable def m3536 : CheckedMaskMove where
  level := 5
  source := 1015683
  destination := 112638
  witness := ⟨#[6, 1, 0, 4, 5, 2, 3], #[2, 1, 5, 6, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3537 in the degree row witness data. -/
noncomputable def m3537 : CheckedMaskMove where
  level := 5
  source := 1055123
  destination := 7860
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3538 in the degree row witness data. -/
noncomputable def m3538 : CheckedMaskMove where
  level := 5
  source := 1055123
  destination := 7860
  witness := ⟨#[3, 1, 0, 5, 6, 2, 4], #[2, 1, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3539 in the degree row witness data. -/
noncomputable def m3539 : CheckedMaskMove where
  level := 5
  source := 1055155
  destination := 40562
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3540 in the degree row witness data. -/
noncomputable def m3540 : CheckedMaskMove where
  level := 5
  source := 1055155
  destination := 40562
  witness := ⟨#[2, 1, 0, 5, 6, 3, 4], #[2, 1, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3541 in the degree row witness data. -/
noncomputable def m3541 : CheckedMaskMove where
  level := 5
  source := 1120659
  destination := 15276
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3542 in the degree row witness data. -/
noncomputable def m3542 : CheckedMaskMove where
  level := 5
  source := 1120659
  destination := 15276
  witness := ⟨#[3, 2, 1, 4, 5, 0, 6], #[5, 2, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3543 in the degree row witness data. -/
noncomputable def m3543 : CheckedMaskMove where
  level := 5
  source := 1120659
  destination := 15276
  witness := ⟨#[4, 1, 2, 3, 5, 0, 6], #[5, 1, 2, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3544 in the degree row witness data. -/
noncomputable def m3544 : CheckedMaskMove where
  level := 5
  source := 1120659
  destination := 15276
  witness := ⟨#[4, 2, 1, 3, 5, 0, 6], #[5, 2, 1, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3545 in the degree row witness data. -/
noncomputable def m3545 : CheckedMaskMove where
  level := 5
  source := 1120691
  destination := 48820
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3546 in the degree row witness data. -/
noncomputable def m3546 : CheckedMaskMove where
  level := 5
  source := 1120691
  destination := 48820
  witness := ⟨#[3, 1, 0, 5, 6, 2, 4], #[2, 1, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3547 in the degree row witness data. -/
noncomputable def m3547 : CheckedMaskMove where
  level := 5
  source := 1186195
  destination := 44856
  witness := ⟨#[4, 0, 1, 5, 6, 3, 2], #[1, 2, 6, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3548 in the degree row witness data. -/
noncomputable def m3548 : CheckedMaskMove where
  level := 5
  source := 1186195
  destination := 44856
  witness := ⟨#[4, 1, 0, 5, 6, 3, 2], #[2, 1, 6, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3549 in the degree row witness data. -/
noncomputable def m3549 : CheckedMaskMove where
  level := 5
  source := 1186195
  destination := 44856
  witness := ⟨#[5, 0, 1, 4, 6, 2, 3], #[1, 2, 5, 6, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3550 in the degree row witness data. -/
noncomputable def m3550 : CheckedMaskMove where
  level := 5
  source := 1186195
  destination := 44856
  witness := ⟨#[5, 1, 0, 4, 6, 2, 3], #[2, 1, 5, 6, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3551 in the degree row witness data. -/
noncomputable def m3551 : CheckedMaskMove where
  level := 5
  source := 1186227
  destination := 48820
  witness := ⟨#[3, 0, 1, 5, 6, 4, 2], #[1, 2, 6, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3552 in the degree row witness data. -/
noncomputable def m3552 : CheckedMaskMove where
  level := 5
  source := 1186227
  destination := 48820
  witness := ⟨#[3, 1, 0, 5, 6, 4, 2], #[2, 1, 6, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3553 in the degree row witness data. -/
noncomputable def m3553 : CheckedMaskMove where
  level := 5
  source := 1251483
  destination := 42486
  witness := ⟨#[1, 6, 3, 0, 4, 2, 5], #[3, 0, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3554 in the degree row witness data. -/
noncomputable def m3554 : CheckedMaskMove where
  level := 5
  source := 1251731
  destination := 48820
  witness := ⟨#[5, 0, 1, 3, 6, 2, 4], #[1, 2, 5, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3555 in the degree row witness data. -/
noncomputable def m3555 : CheckedMaskMove where
  level := 5
  source := 1251731
  destination := 48820
  witness := ⟨#[5, 1, 0, 3, 6, 2, 4], #[2, 1, 5, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3556 in the degree row witness data. -/
noncomputable def m3556 : CheckedMaskMove where
  level := 5
  source := 1251763
  destination := 59324
  witness := ⟨#[0, 5, 6, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3557 in the degree row witness data. -/
noncomputable def m3557 : CheckedMaskMove where
  level := 5
  source := 1251763
  destination := 59324
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3558 in the degree row witness data. -/
noncomputable def m3558 : CheckedMaskMove where
  level := 5
  source := 1317267
  destination := 15276
  witness := ⟨#[3, 1, 2, 5, 4, 0, 6], #[5, 1, 2, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3559 in the degree row witness data. -/
noncomputable def m3559 : CheckedMaskMove where
  level := 5
  source := 1317267
  destination := 15276
  witness := ⟨#[3, 2, 1, 5, 4, 0, 6], #[5, 2, 1, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3560 in the degree row witness data. -/
noncomputable def m3560 : CheckedMaskMove where
  level := 5
  source := 1317299
  destination := 48820
  witness := ⟨#[3, 0, 1, 6, 5, 2, 4], #[1, 2, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3561 in the degree row witness data. -/
noncomputable def m3561 : CheckedMaskMove where
  level := 5
  source := 1317299
  destination := 48820
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3562 in the degree row witness data. -/
noncomputable def m3562 : CheckedMaskMove where
  level := 5
  source := 1382803
  destination := 15292
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3563 in the degree row witness data. -/
noncomputable def m3563 : CheckedMaskMove where
  level := 5
  source := 1382803
  destination := 15292
  witness := ⟨#[3, 2, 1, 4, 5, 0, 6], #[5, 2, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3564 in the degree row witness data. -/
noncomputable def m3564 : CheckedMaskMove where
  level := 5
  source := 1382803
  destination := 15292
  witness := ⟨#[4, 1, 2, 3, 5, 0, 6], #[5, 1, 2, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3565 in the degree row witness data. -/
noncomputable def m3565 : CheckedMaskMove where
  level := 5
  source := 1382803
  destination := 15292
  witness := ⟨#[4, 2, 1, 3, 5, 0, 6], #[5, 2, 1, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3566 in the degree row witness data. -/
noncomputable def m3566 : CheckedMaskMove where
  level := 5
  source := 1382835
  destination := 61116
  witness := ⟨#[0, 5, 6, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3567 in the degree row witness data. -/
noncomputable def m3567 : CheckedMaskMove where
  level := 5
  source := 1382835
  destination := 61116
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3568 in the degree row witness data. -/
noncomputable def m3568 : CheckedMaskMove where
  level := 5
  source := 1448339
  destination := 61112
  witness := ⟨#[1, 5, 6, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3569 in the degree row witness data. -/
noncomputable def m3569 : CheckedMaskMove where
  level := 5
  source := 1448339
  destination := 61112
  witness := ⟨#[1, 6, 5, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3570 in the degree row witness data. -/
noncomputable def m3570 : CheckedMaskMove where
  level := 5
  source := 1448339
  destination := 61112
  witness := ⟨#[5, 1, 2, 3, 6, 0, 4], #[5, 1, 2, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3571 in the degree row witness data. -/
noncomputable def m3571 : CheckedMaskMove where
  level := 5
  source := 1448339
  destination := 61112
  witness := ⟨#[5, 2, 1, 3, 6, 0, 4], #[5, 2, 1, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3572 in the degree row witness data. -/
noncomputable def m3572 : CheckedMaskMove where
  level := 5
  source := 1448371
  destination := 61244
  witness := ⟨#[0, 5, 6, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3573 in the degree row witness data. -/
noncomputable def m3573 : CheckedMaskMove where
  level := 5
  source := 1448371
  destination := 61244
  witness := ⟨#[0, 5, 6, 2, 1, 4, 3], #[0, 4, 3, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3574 in the degree row witness data. -/
noncomputable def m3574 : CheckedMaskMove where
  level := 5
  source := 1448371
  destination := 61244
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3575 in the degree row witness data. -/
noncomputable def m3575 : CheckedMaskMove where
  level := 5
  source := 1448371
  destination := 61244
  witness := ⟨#[0, 6, 5, 2, 1, 4, 3], #[0, 4, 3, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3576 in the degree row witness data. -/
noncomputable def m3576 : CheckedMaskMove where
  level := 5
  source := 1513875
  destination := 61116
  witness := ⟨#[1, 5, 6, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3577 in the degree row witness data. -/
noncomputable def m3577 : CheckedMaskMove where
  level := 5
  source := 1513875
  destination := 61116
  witness := ⟨#[1, 6, 5, 0, 2, 3, 4], #[3, 0, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3578 in the degree row witness data. -/
noncomputable def m3578 : CheckedMaskMove where
  level := 5
  source := 1513875
  destination := 61116
  witness := ⟨#[5, 1, 2, 3, 6, 0, 4], #[5, 1, 2, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3579 in the degree row witness data. -/
noncomputable def m3579 : CheckedMaskMove where
  level := 5
  source := 1513875
  destination := 61116
  witness := ⟨#[5, 2, 1, 3, 6, 0, 4], #[5, 2, 1, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3580 in the degree row witness data. -/
noncomputable def m3580 : CheckedMaskMove where
  level := 5
  source := 1513907
  destination := 61372
  witness := ⟨#[0, 5, 6, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3581 in the degree row witness data. -/
noncomputable def m3581 : CheckedMaskMove where
  level := 5
  source := 1513907
  destination := 61372
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3582 in the degree row witness data. -/
noncomputable def m3582 : CheckedMaskMove where
  level := 5
  source := 1579411
  destination := 44856
  witness := ⟨#[4, 0, 1, 6, 5, 3, 2], #[1, 2, 6, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3583 in the degree row witness data. -/
noncomputable def m3583 : CheckedMaskMove where
  level := 5
  source := 1579411
  destination := 44856
  witness := ⟨#[4, 1, 0, 6, 5, 3, 2], #[2, 1, 6, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3584 in the degree row witness data. -/
noncomputable def m3584 : CheckedMaskMove where
  level := 5
  source := 1579411
  destination := 44856
  witness := ⟨#[5, 0, 1, 6, 4, 2, 3], #[1, 2, 5, 6, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3585 in the degree row witness data. -/
noncomputable def m3585 : CheckedMaskMove where
  level := 5
  source := 1579411
  destination := 44856
  witness := ⟨#[5, 1, 0, 6, 4, 2, 3], #[2, 1, 5, 6, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3586 in the degree row witness data. -/
noncomputable def m3586 : CheckedMaskMove where
  level := 5
  source := 1579443
  destination := 48820
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3587 in the degree row witness data. -/
noncomputable def m3587 : CheckedMaskMove where
  level := 5
  source := 1579443
  destination := 48820
  witness := ⟨#[3, 1, 0, 6, 5, 4, 2], #[2, 1, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3588 in the degree row witness data. -/
noncomputable def m3588 : CheckedMaskMove where
  level := 5
  source := 1644947
  destination := 61112
  witness := ⟨#[1, 5, 6, 2, 0, 3, 4], #[4, 0, 3, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3589 in the degree row witness data. -/
noncomputable def m3589 : CheckedMaskMove where
  level := 5
  source := 1644947
  destination := 61112
  witness := ⟨#[5, 1, 2, 6, 3, 0, 4], #[5, 1, 2, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3590 in the degree row witness data. -/
noncomputable def m3590 : CheckedMaskMove where
  level := 5
  source := 1644947
  destination := 61112
  witness := ⟨#[5, 2, 1, 6, 3, 0, 4], #[5, 2, 1, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3591 in the degree row witness data. -/
noncomputable def m3591 : CheckedMaskMove where
  level := 5
  source := 1644947
  destination := 61112
  witness := ⟨#[6, 1, 2, 5, 3, 0, 4], #[5, 1, 2, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3592 in the degree row witness data. -/
noncomputable def m3592 : CheckedMaskMove where
  level := 5
  source := 1644947
  destination := 61112
  witness := ⟨#[6, 2, 1, 5, 3, 0, 4], #[5, 2, 1, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3593 in the degree row witness data. -/
noncomputable def m3593 : CheckedMaskMove where
  level := 5
  source := 1644979
  destination := 61244
  witness := ⟨#[0, 5, 6, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3594 in the degree row witness data. -/
noncomputable def m3594 : CheckedMaskMove where
  level := 5
  source := 1644979
  destination := 61244
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3595 in the degree row witness data. -/
noncomputable def m3595 : CheckedMaskMove where
  level := 5
  source := 1710483
  destination := 61112
  witness := ⟨#[0, 5, 6, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3596 in the degree row witness data. -/
noncomputable def m3596 : CheckedMaskMove where
  level := 5
  source := 1710483
  destination := 61112
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3597 in the degree row witness data. -/
noncomputable def m3597 : CheckedMaskMove where
  level := 5
  source := 1710483
  destination := 61112
  witness := ⟨#[0, 6, 5, 2, 1, 4, 3], #[0, 4, 3, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3598 in the degree row witness data. -/
noncomputable def m3598 : CheckedMaskMove where
  level := 5
  source := 1710483
  destination := 61112
  witness := ⟨#[3, 1, 2, 5, 6, 4, 0], #[6, 1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3599 in the degree row witness data. -/
noncomputable def m3599 : CheckedMaskMove where
  level := 5
  source := 1710483
  destination := 61112
  witness := ⟨#[3, 2, 1, 5, 6, 4, 0], #[6, 2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P009 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 3600 in the degree row witness data. -/
noncomputable def m3600 : CheckedMaskMove where
  level := 5
  source := 1710515
  destination := 61116
  witness := ⟨#[0, 5, 6, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3601 in the degree row witness data. -/
noncomputable def m3601 : CheckedMaskMove where
  level := 5
  source := 1710515
  destination := 61116
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3602 in the degree row witness data. -/
noncomputable def m3602 : CheckedMaskMove where
  level := 5
  source := 1710515
  destination := 61116
  witness := ⟨#[0, 6, 5, 2, 1, 4, 3], #[0, 4, 3, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3603 in the degree row witness data. -/
noncomputable def m3603 : CheckedMaskMove where
  level := 5
  source := 1775771
  destination := 44924
  witness := ⟨#[1, 6, 5, 0, 2, 4, 3], #[3, 0, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3604 in the degree row witness data. -/
noncomputable def m3604 : CheckedMaskMove where
  level := 5
  source := 1776019
  destination := 61244
  witness := ⟨#[1, 5, 6, 0, 2, 4, 3], #[3, 0, 4, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3605 in the degree row witness data. -/
noncomputable def m3605 : CheckedMaskMove where
  level := 5
  source := 1776019
  destination := 61244
  witness := ⟨#[1, 6, 5, 0, 2, 4, 3], #[3, 0, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3606 in the degree row witness data. -/
noncomputable def m3606 : CheckedMaskMove where
  level := 5
  source := 1776051
  destination := 61372
  witness := ⟨#[0, 5, 6, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3607 in the degree row witness data. -/
noncomputable def m3607 : CheckedMaskMove where
  level := 5
  source := 1776051
  destination := 61372
  witness := ⟨#[0, 6, 5, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3608 in the degree row witness data. -/
noncomputable def m3608 : CheckedMaskMove where
  level := 5
  source := 1841555
  destination := 48820
  witness := ⟨#[5, 0, 1, 6, 3, 2, 4], #[1, 2, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3609 in the degree row witness data. -/
noncomputable def m3609 : CheckedMaskMove where
  level := 5
  source := 1841555
  destination := 48820
  witness := ⟨#[5, 1, 0, 6, 3, 2, 4], #[2, 1, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3610 in the degree row witness data. -/
noncomputable def m3610 : CheckedMaskMove where
  level := 5
  source := 1841587
  destination := 59324
  witness := ⟨#[0, 5, 6, 2, 1, 3, 4], #[0, 4, 3, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3611 in the degree row witness data. -/
noncomputable def m3611 : CheckedMaskMove where
  level := 5
  source := 1841587
  destination := 59324
  witness := ⟨#[0, 6, 5, 2, 1, 3, 4], #[0, 4, 3, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3612 in the degree row witness data. -/
noncomputable def m3612 : CheckedMaskMove where
  level := 5
  source := 1907091
  destination := 61116
  witness := ⟨#[1, 5, 6, 2, 0, 3, 4], #[4, 0, 3, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3613 in the degree row witness data. -/
noncomputable def m3613 : CheckedMaskMove where
  level := 5
  source := 1907091
  destination := 61116
  witness := ⟨#[1, 6, 5, 2, 0, 3, 4], #[4, 0, 3, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3614 in the degree row witness data. -/
noncomputable def m3614 : CheckedMaskMove where
  level := 5
  source := 1907091
  destination := 61116
  witness := ⟨#[5, 1, 2, 6, 3, 0, 4], #[5, 1, 2, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3615 in the degree row witness data. -/
noncomputable def m3615 : CheckedMaskMove where
  level := 5
  source := 1907091
  destination := 61116
  witness := ⟨#[5, 2, 1, 6, 3, 0, 4], #[5, 2, 1, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3616 in the degree row witness data. -/
noncomputable def m3616 : CheckedMaskMove where
  level := 5
  source := 1907091
  destination := 61116
  witness := ⟨#[6, 1, 2, 5, 3, 0, 4], #[5, 1, 2, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3617 in the degree row witness data. -/
noncomputable def m3617 : CheckedMaskMove where
  level := 5
  source := 1907091
  destination := 61116
  witness := ⟨#[6, 2, 1, 5, 3, 0, 4], #[5, 2, 1, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3618 in the degree row witness data. -/
noncomputable def m3618 : CheckedMaskMove where
  level := 5
  source := 1907123
  destination := 61372
  witness := ⟨#[0, 5, 6, 2, 1, 3, 4], #[0, 4, 3, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3619 in the degree row witness data. -/
noncomputable def m3619 : CheckedMaskMove where
  level := 5
  source := 1907123
  destination := 61372
  witness := ⟨#[0, 6, 5, 2, 1, 3, 4], #[0, 4, 3, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3620 in the degree row witness data. -/
noncomputable def m3620 : CheckedMaskMove where
  level := 5
  source := 1972627
  destination := 61244
  witness := ⟨#[1, 5, 6, 2, 0, 4, 3], #[4, 0, 3, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3621 in the degree row witness data. -/
noncomputable def m3621 : CheckedMaskMove where
  level := 5
  source := 1972627
  destination := 61244
  witness := ⟨#[1, 6, 5, 2, 0, 4, 3], #[4, 0, 3, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3622 in the degree row witness data. -/
noncomputable def m3622 : CheckedMaskMove where
  level := 5
  source := 1972627
  destination := 61244
  witness := ⟨#[2, 5, 6, 1, 0, 3, 4], #[4, 3, 0, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3623 in the degree row witness data. -/
noncomputable def m3623 : CheckedMaskMove where
  level := 5
  source := 1972627
  destination := 61244
  witness := ⟨#[2, 6, 5, 1, 0, 3, 4], #[4, 3, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3624 in the degree row witness data. -/
noncomputable def m3624 : CheckedMaskMove where
  level := 5
  source := 1972659
  destination := 61372
  witness := ⟨#[0, 5, 6, 2, 1, 4, 3], #[0, 4, 3, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3625 in the degree row witness data. -/
noncomputable def m3625 : CheckedMaskMove where
  level := 5
  source := 1972659
  destination := 61372
  witness := ⟨#[0, 6, 5, 2, 1, 4, 3], #[0, 4, 3, 6, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3626 in the degree row witness data. -/
noncomputable def m3626 : CheckedMaskMove where
  level := 5
  source := 2038163
  destination := 61372
  witness := ⟨#[2, 5, 6, 0, 1, 3, 4], #[3, 4, 0, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3627 in the degree row witness data. -/
noncomputable def m3627 : CheckedMaskMove where
  level := 5
  source := 2038163
  destination := 61372
  witness := ⟨#[2, 6, 5, 0, 1, 3, 4], #[3, 4, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3628 in the degree row witness data. -/
noncomputable def m3628 : CheckedMaskMove where
  level := 5
  source := 2038195
  destination := 65468
  witness := ⟨#[0, 5, 6, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3629 in the degree row witness data. -/
noncomputable def m3629 : CheckedMaskMove where
  level := 5
  source := 2038195
  destination := 65468
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3630 in the degree row witness data. -/
noncomputable def m3630 : CheckedMaskMove where
  level := 4
  source := 4119
  destination := 61
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3631 in the degree row witness data. -/
noncomputable def m3631 : CheckedMaskMove where
  level := 4
  source := 4119
  destination := 61
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3632 in the degree row witness data. -/
noncomputable def m3632 : CheckedMaskMove where
  level := 4
  source := 4119
  destination := 61
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3633 in the degree row witness data. -/
noncomputable def m3633 : CheckedMaskMove where
  level := 4
  source := 12311
  destination := 123
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3634 in the degree row witness data. -/
noncomputable def m3634 : CheckedMaskMove where
  level := 4
  source := 12311
  destination := 123
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3635 in the degree row witness data. -/
noncomputable def m3635 : CheckedMaskMove where
  level := 4
  source := 20503
  destination := 126
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3636 in the degree row witness data. -/
noncomputable def m3636 : CheckedMaskMove where
  level := 4
  source := 20503
  destination := 126
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3637 in the degree row witness data. -/
noncomputable def m3637 : CheckedMaskMove where
  level := 4
  source := 20503
  destination := 126
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3638 in the degree row witness data. -/
noncomputable def m3638 : CheckedMaskMove where
  level := 4
  source := 20511
  destination := 127
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3639 in the degree row witness data. -/
noncomputable def m3639 : CheckedMaskMove where
  level := 4
  source := 20511
  destination := 127
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3640 in the degree row witness data. -/
noncomputable def m3640 : CheckedMaskMove where
  level := 4
  source := 24607
  destination := 127
  witness := ⟨#[0, 4, 5, 3, 2, 1], #[0, 5, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3641 in the degree row witness data. -/
noncomputable def m3641 : CheckedMaskMove where
  level := 4
  source := 24607
  destination := 127
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3642 in the degree row witness data. -/
noncomputable def m3642 : CheckedMaskMove where
  level := 4
  source := 28695
  destination := 635
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3643 in the degree row witness data. -/
noncomputable def m3643 : CheckedMaskMove where
  level := 4
  source := 28695
  destination := 635
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3644 in the degree row witness data. -/
noncomputable def m3644 : CheckedMaskMove where
  level := 4
  source := 28695
  destination := 635
  witness := ⟨#[0, 5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3645 in the degree row witness data. -/
noncomputable def m3645 : CheckedMaskMove where
  level := 4
  source := 28703
  destination := 639
  witness := ⟨#[0, 4, 5, 3, 2, 1], #[0, 5, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3646 in the degree row witness data. -/
noncomputable def m3646 : CheckedMaskMove where
  level := 4
  source := 28703
  destination := 639
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3647 in the degree row witness data. -/
noncomputable def m3647 : CheckedMaskMove where
  level := 5
  source := 1081367
  destination := 2355
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3648 in the degree row witness data. -/
noncomputable def m3648 : CheckedMaskMove where
  level := 5
  source := 1081367
  destination := 2355
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3649 in the degree row witness data. -/
noncomputable def m3649 : CheckedMaskMove where
  level := 5
  source := 1081367
  destination := 2355
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3650 in the degree row witness data. -/
noncomputable def m3650 : CheckedMaskMove where
  level := 5
  source := 1081367
  destination := 2355
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3651 in the degree row witness data. -/
noncomputable def m3651 : CheckedMaskMove where
  level := 5
  source := 1081399
  destination := 2359
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3652 in the degree row witness data. -/
noncomputable def m3652 : CheckedMaskMove where
  level := 5
  source := 1081399
  destination := 2359
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3653 in the degree row witness data. -/
noncomputable def m3653 : CheckedMaskMove where
  level := 5
  source := 1146903
  destination := 2419
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3654 in the degree row witness data. -/
noncomputable def m3654 : CheckedMaskMove where
  level := 5
  source := 1146903
  destination := 2419
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3655 in the degree row witness data. -/
noncomputable def m3655 : CheckedMaskMove where
  level := 5
  source := 1146903
  destination := 2419
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3656 in the degree row witness data. -/
noncomputable def m3656 : CheckedMaskMove where
  level := 5
  source := 1146903
  destination := 2419
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3657 in the degree row witness data. -/
noncomputable def m3657 : CheckedMaskMove where
  level := 5
  source := 1146935
  destination := 2423
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3658 in the degree row witness data. -/
noncomputable def m3658 : CheckedMaskMove where
  level := 5
  source := 1146935
  destination := 2423
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3659 in the degree row witness data. -/
noncomputable def m3659 : CheckedMaskMove where
  level := 5
  source := 1212439
  destination := 2421
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3660 in the degree row witness data. -/
noncomputable def m3660 : CheckedMaskMove where
  level := 5
  source := 1212439
  destination := 2421
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3661 in the degree row witness data. -/
noncomputable def m3661 : CheckedMaskMove where
  level := 5
  source := 1212471
  destination := 2423
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3662 in the degree row witness data. -/
noncomputable def m3662 : CheckedMaskMove where
  level := 5
  source := 1212471
  destination := 2423
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3663 in the degree row witness data. -/
noncomputable def m3663 : CheckedMaskMove where
  level := 5
  source := 1277975
  destination := 2547
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3664 in the degree row witness data. -/
noncomputable def m3664 : CheckedMaskMove where
  level := 5
  source := 1277975
  destination := 2547
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3665 in the degree row witness data. -/
noncomputable def m3665 : CheckedMaskMove where
  level := 5
  source := 1278007
  destination := 2551
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3666 in the degree row witness data. -/
noncomputable def m3666 : CheckedMaskMove where
  level := 5
  source := 1278007
  destination := 2551
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3667 in the degree row witness data. -/
noncomputable def m3667 : CheckedMaskMove where
  level := 5
  source := 1343511
  destination := 2421
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3668 in the degree row witness data. -/
noncomputable def m3668 : CheckedMaskMove where
  level := 5
  source := 1343511
  destination := 2421
  witness := ⟨#[0, 6, 5, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3669 in the degree row witness data. -/
noncomputable def m3669 : CheckedMaskMove where
  level := 5
  source := 1343543
  destination := 2429
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3670 in the degree row witness data. -/
noncomputable def m3670 : CheckedMaskMove where
  level := 5
  source := 1343543
  destination := 2429
  witness := ⟨#[0, 6, 5, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3671 in the degree row witness data. -/
noncomputable def m3671 : CheckedMaskMove where
  level := 5
  source := 1409047
  destination := 2547
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3672 in the degree row witness data. -/
noncomputable def m3672 : CheckedMaskMove where
  level := 5
  source := 1409047
  destination := 2547
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3673 in the degree row witness data. -/
noncomputable def m3673 : CheckedMaskMove where
  level := 5
  source := 1409079
  destination := 2555
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3674 in the degree row witness data. -/
noncomputable def m3674 : CheckedMaskMove where
  level := 5
  source := 1409079
  destination := 2555
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3675 in the degree row witness data. -/
noncomputable def m3675 : CheckedMaskMove where
  level := 5
  source := 1474583
  destination := 6579
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3676 in the degree row witness data. -/
noncomputable def m3676 : CheckedMaskMove where
  level := 5
  source := 1474583
  destination := 6579
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3677 in the degree row witness data. -/
noncomputable def m3677 : CheckedMaskMove where
  level := 5
  source := 1474583
  destination := 6579
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3678 in the degree row witness data. -/
noncomputable def m3678 : CheckedMaskMove where
  level := 5
  source := 1474583
  destination := 6579
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3679 in the degree row witness data. -/
noncomputable def m3679 : CheckedMaskMove where
  level := 5
  source := 1474583
  destination := 6579
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3680 in the degree row witness data. -/
noncomputable def m3680 : CheckedMaskMove where
  level := 5
  source := 1474583
  destination := 6579
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3681 in the degree row witness data. -/
noncomputable def m3681 : CheckedMaskMove where
  level := 5
  source := 1474583
  destination := 6579
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3682 in the degree row witness data. -/
noncomputable def m3682 : CheckedMaskMove where
  level := 5
  source := 1474615
  destination := 6583
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3683 in the degree row witness data. -/
noncomputable def m3683 : CheckedMaskMove where
  level := 5
  source := 1474615
  destination := 6583
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3684 in the degree row witness data. -/
noncomputable def m3684 : CheckedMaskMove where
  level := 5
  source := 1540119
  destination := 6643
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3685 in the degree row witness data. -/
noncomputable def m3685 : CheckedMaskMove where
  level := 5
  source := 1540119
  destination := 6643
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3686 in the degree row witness data. -/
noncomputable def m3686 : CheckedMaskMove where
  level := 5
  source := 1540119
  destination := 6643
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3687 in the degree row witness data. -/
noncomputable def m3687 : CheckedMaskMove where
  level := 5
  source := 1540119
  destination := 6643
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3688 in the degree row witness data. -/
noncomputable def m3688 : CheckedMaskMove where
  level := 5
  source := 1540119
  destination := 6643
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3689 in the degree row witness data. -/
noncomputable def m3689 : CheckedMaskMove where
  level := 5
  source := 1540119
  destination := 6643
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3690 in the degree row witness data. -/
noncomputable def m3690 : CheckedMaskMove where
  level := 5
  source := 1540119
  destination := 6643
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3691 in the degree row witness data. -/
noncomputable def m3691 : CheckedMaskMove where
  level := 5
  source := 1540151
  destination := 6647
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3692 in the degree row witness data. -/
noncomputable def m3692 : CheckedMaskMove where
  level := 5
  source := 1540151
  destination := 6647
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3693 in the degree row witness data. -/
noncomputable def m3693 : CheckedMaskMove where
  level := 5
  source := 1605655
  destination := 2428
  witness := ⟨#[0, 5, 6, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3694 in the degree row witness data. -/
noncomputable def m3694 : CheckedMaskMove where
  level := 5
  source := 1605655
  destination := 2428
  witness := ⟨#[0, 5, 6, 4, 1, 3, 2], #[0, 4, 6, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3695 in the degree row witness data. -/
noncomputable def m3695 : CheckedMaskMove where
  level := 5
  source := 1605655
  destination := 2428
  witness := ⟨#[0, 6, 5, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3696 in the degree row witness data. -/
noncomputable def m3696 : CheckedMaskMove where
  level := 5
  source := 1605655
  destination := 2428
  witness := ⟨#[0, 6, 5, 4, 1, 3, 2], #[0, 4, 6, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3697 in the degree row witness data. -/
noncomputable def m3697 : CheckedMaskMove where
  level := 5
  source := 1605687
  destination := 2429
  witness := ⟨#[0, 5, 6, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3698 in the degree row witness data. -/
noncomputable def m3698 : CheckedMaskMove where
  level := 5
  source := 1605687
  destination := 2429
  witness := ⟨#[0, 6, 5, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3699 in the degree row witness data. -/
noncomputable def m3699 : CheckedMaskMove where
  level := 5
  source := 1671191
  destination := 6581
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3700 in the degree row witness data. -/
noncomputable def m3700 : CheckedMaskMove where
  level := 5
  source := 1671191
  destination := 6581
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3701 in the degree row witness data. -/
noncomputable def m3701 : CheckedMaskMove where
  level := 5
  source := 1671191
  destination := 6581
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3702 in the degree row witness data. -/
noncomputable def m3702 : CheckedMaskMove where
  level := 5
  source := 1671191
  destination := 6581
  witness := ⟨#[0, 6, 5, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3703 in the degree row witness data. -/
noncomputable def m3703 : CheckedMaskMove where
  level := 5
  source := 1671223
  destination := 6583
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3704 in the degree row witness data. -/
noncomputable def m3704 : CheckedMaskMove where
  level := 5
  source := 1671223
  destination := 6583
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3705 in the degree row witness data. -/
noncomputable def m3705 : CheckedMaskMove where
  level := 5
  source := 1736727
  destination := 2554
  witness := ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3706 in the degree row witness data. -/
noncomputable def m3706 : CheckedMaskMove where
  level := 5
  source := 1736727
  destination := 2554
  witness := ⟨#[0, 6, 5, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3707 in the degree row witness data. -/
noncomputable def m3707 : CheckedMaskMove where
  level := 5
  source := 1736759
  destination := 2555
  witness := ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3708 in the degree row witness data. -/
noncomputable def m3708 : CheckedMaskMove where
  level := 5
  source := 1736759
  destination := 2555
  witness := ⟨#[0, 6, 5, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3709 in the degree row witness data. -/
noncomputable def m3709 : CheckedMaskMove where
  level := 5
  source := 1802263
  destination := 6645
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3710 in the degree row witness data. -/
noncomputable def m3710 : CheckedMaskMove where
  level := 5
  source := 1802263
  destination := 6645
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3711 in the degree row witness data. -/
noncomputable def m3711 : CheckedMaskMove where
  level := 5
  source := 1802295
  destination := 6647
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3712 in the degree row witness data. -/
noncomputable def m3712 : CheckedMaskMove where
  level := 5
  source := 1802295
  destination := 6647
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3713 in the degree row witness data. -/
noncomputable def m3713 : CheckedMaskMove where
  level := 5
  source := 1867799
  destination := 2554
  witness := ⟨#[0, 5, 6, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3714 in the degree row witness data. -/
noncomputable def m3714 : CheckedMaskMove where
  level := 5
  source := 1867799
  destination := 2554
  witness := ⟨#[0, 6, 5, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3715 in the degree row witness data. -/
noncomputable def m3715 : CheckedMaskMove where
  level := 5
  source := 1867831
  destination := 2558
  witness := ⟨#[0, 5, 6, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3716 in the degree row witness data. -/
noncomputable def m3716 : CheckedMaskMove where
  level := 5
  source := 1867831
  destination := 2558
  witness := ⟨#[0, 6, 5, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3717 in the degree row witness data. -/
noncomputable def m3717 : CheckedMaskMove where
  level := 5
  source := 1933335
  destination := 6645
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3718 in the degree row witness data. -/
noncomputable def m3718 : CheckedMaskMove where
  level := 5
  source := 1933335
  destination := 6645
  witness := ⟨#[0, 6, 5, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3719 in the degree row witness data. -/
noncomputable def m3719 : CheckedMaskMove where
  level := 5
  source := 1933367
  destination := 6653
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3720 in the degree row witness data. -/
noncomputable def m3720 : CheckedMaskMove where
  level := 5
  source := 1933367
  destination := 6653
  witness := ⟨#[0, 6, 5, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3721 in the degree row witness data. -/
noncomputable def m3721 : CheckedMaskMove where
  level := 5
  source := 1998871
  destination := 6652
  witness := ⟨#[0, 5, 6, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3722 in the degree row witness data. -/
noncomputable def m3722 : CheckedMaskMove where
  level := 5
  source := 1998871
  destination := 6652
  witness := ⟨#[0, 5, 6, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3723 in the degree row witness data. -/
noncomputable def m3723 : CheckedMaskMove where
  level := 5
  source := 1998871
  destination := 6652
  witness := ⟨#[0, 5, 6, 4, 1, 3, 2], #[0, 4, 6, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3724 in the degree row witness data. -/
noncomputable def m3724 : CheckedMaskMove where
  level := 5
  source := 1998871
  destination := 6652
  witness := ⟨#[0, 5, 6, 4, 2, 3, 1], #[0, 6, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3725 in the degree row witness data. -/
noncomputable def m3725 : CheckedMaskMove where
  level := 5
  source := 1998871
  destination := 6652
  witness := ⟨#[0, 6, 5, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3726 in the degree row witness data. -/
noncomputable def m3726 : CheckedMaskMove where
  level := 5
  source := 1998871
  destination := 6652
  witness := ⟨#[0, 6, 5, 4, 1, 3, 2], #[0, 4, 6, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3727 in the degree row witness data. -/
noncomputable def m3727 : CheckedMaskMove where
  level := 5
  source := 1998871
  destination := 6652
  witness := ⟨#[0, 6, 5, 4, 2, 3, 1], #[0, 6, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3728 in the degree row witness data. -/
noncomputable def m3728 : CheckedMaskMove where
  level := 5
  source := 1998903
  destination := 6653
  witness := ⟨#[0, 5, 6, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3729 in the degree row witness data. -/
noncomputable def m3729 : CheckedMaskMove where
  level := 5
  source := 1998903
  destination := 6653
  witness := ⟨#[0, 6, 5, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3730 in the degree row witness data. -/
noncomputable def m3730 : CheckedMaskMove where
  level := 5
  source := 2064407
  destination := 39411
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3731 in the degree row witness data. -/
noncomputable def m3731 : CheckedMaskMove where
  level := 5
  source := 2064407
  destination := 39411
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3732 in the degree row witness data. -/
noncomputable def m3732 : CheckedMaskMove where
  level := 5
  source := 2064407
  destination := 39411
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3733 in the degree row witness data. -/
noncomputable def m3733 : CheckedMaskMove where
  level := 5
  source := 2064407
  destination := 39411
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3734 in the degree row witness data. -/
noncomputable def m3734 : CheckedMaskMove where
  level := 5
  source := 2064407
  destination := 39411
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3735 in the degree row witness data. -/
noncomputable def m3735 : CheckedMaskMove where
  level := 5
  source := 2064407
  destination := 39411
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3736 in the degree row witness data. -/
noncomputable def m3736 : CheckedMaskMove where
  level := 5
  source := 2064407
  destination := 39411
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3737 in the degree row witness data. -/
noncomputable def m3737 : CheckedMaskMove where
  level := 5
  source := 2064439
  destination := 39415
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3738 in the degree row witness data. -/
noncomputable def m3738 : CheckedMaskMove where
  level := 5
  source := 2064439
  destination := 39415
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3739 in the degree row witness data. -/
noncomputable def m3739 : CheckedMaskMove where
  level := 5
  source := 1081407
  destination := 2367
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3740 in the degree row witness data. -/
noncomputable def m3740 : CheckedMaskMove where
  level := 5
  source := 1081407
  destination := 2367
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3741 in the degree row witness data. -/
noncomputable def m3741 : CheckedMaskMove where
  level := 5
  source := 1146943
  destination := 2431
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3742 in the degree row witness data. -/
noncomputable def m3742 : CheckedMaskMove where
  level := 5
  source := 1146943
  destination := 2431
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3743 in the degree row witness data. -/
noncomputable def m3743 : CheckedMaskMove where
  level := 5
  source := 1212479
  destination := 2431
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3744 in the degree row witness data. -/
noncomputable def m3744 : CheckedMaskMove where
  level := 5
  source := 1212479
  destination := 2431
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3745 in the degree row witness data. -/
noncomputable def m3745 : CheckedMaskMove where
  level := 5
  source := 1278015
  destination := 2559
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3746 in the degree row witness data. -/
noncomputable def m3746 : CheckedMaskMove where
  level := 5
  source := 1278015
  destination := 2559
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3747 in the degree row witness data. -/
noncomputable def m3747 : CheckedMaskMove where
  level := 5
  source := 1343551
  destination := 2431
  witness := ⟨#[0, 5, 6, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3748 in the degree row witness data. -/
noncomputable def m3748 : CheckedMaskMove where
  level := 5
  source := 1343551
  destination := 2431
  witness := ⟨#[0, 6, 5, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3749 in the degree row witness data. -/
noncomputable def m3749 : CheckedMaskMove where
  level := 5
  source := 1409087
  destination := 2559
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3750 in the degree row witness data. -/
noncomputable def m3750 : CheckedMaskMove where
  level := 5
  source := 1409087
  destination := 2559
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3751 in the degree row witness data. -/
noncomputable def m3751 : CheckedMaskMove where
  level := 5
  source := 1474623
  destination := 6591
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3752 in the degree row witness data. -/
noncomputable def m3752 : CheckedMaskMove where
  level := 5
  source := 1474623
  destination := 6591
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3753 in the degree row witness data. -/
noncomputable def m3753 : CheckedMaskMove where
  level := 5
  source := 1540159
  destination := 6655
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3754 in the degree row witness data. -/
noncomputable def m3754 : CheckedMaskMove where
  level := 5
  source := 1540159
  destination := 6655
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3755 in the degree row witness data. -/
noncomputable def m3755 : CheckedMaskMove where
  level := 5
  source := 1605695
  destination := 2431
  witness := ⟨#[0, 5, 6, 4, 1, 3, 2], #[0, 4, 6, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3756 in the degree row witness data. -/
noncomputable def m3756 : CheckedMaskMove where
  level := 5
  source := 1605695
  destination := 2431
  witness := ⟨#[0, 6, 5, 4, 1, 3, 2], #[0, 4, 6, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3757 in the degree row witness data. -/
noncomputable def m3757 : CheckedMaskMove where
  level := 5
  source := 1671231
  destination := 6591
  witness := ⟨#[0, 5, 6, 3, 1, 2, 4], #[0, 4, 5, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3758 in the degree row witness data. -/
noncomputable def m3758 : CheckedMaskMove where
  level := 5
  source := 1671231
  destination := 6591
  witness := ⟨#[0, 6, 5, 3, 1, 2, 4], #[0, 4, 5, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3759 in the degree row witness data. -/
noncomputable def m3759 : CheckedMaskMove where
  level := 5
  source := 1736767
  destination := 2559
  witness := ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3760 in the degree row witness data. -/
noncomputable def m3760 : CheckedMaskMove where
  level := 5
  source := 1736767
  destination := 2559
  witness := ⟨#[0, 6, 5, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3761 in the degree row witness data. -/
noncomputable def m3761 : CheckedMaskMove where
  level := 5
  source := 1802303
  destination := 6655
  witness := ⟨#[0, 5, 6, 1, 3, 4, 2], #[0, 3, 6, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3762 in the degree row witness data. -/
noncomputable def m3762 : CheckedMaskMove where
  level := 5
  source := 1802303
  destination := 6655
  witness := ⟨#[0, 6, 5, 1, 3, 4, 2], #[0, 3, 6, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3763 in the degree row witness data. -/
noncomputable def m3763 : CheckedMaskMove where
  level := 5
  source := 1867839
  destination := 2559
  witness := ⟨#[0, 5, 6, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3764 in the degree row witness data. -/
noncomputable def m3764 : CheckedMaskMove where
  level := 5
  source := 1867839
  destination := 2559
  witness := ⟨#[0, 6, 5, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3765 in the degree row witness data. -/
noncomputable def m3765 : CheckedMaskMove where
  level := 5
  source := 1933375
  destination := 6655
  witness := ⟨#[0, 5, 6, 3, 1, 2, 4], #[0, 4, 5, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3766 in the degree row witness data. -/
noncomputable def m3766 : CheckedMaskMove where
  level := 5
  source := 1933375
  destination := 6655
  witness := ⟨#[0, 6, 5, 3, 1, 2, 4], #[0, 4, 5, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3767 in the degree row witness data. -/
noncomputable def m3767 : CheckedMaskMove where
  level := 5
  source := 1998911
  destination := 6655
  witness := ⟨#[0, 5, 6, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3768 in the degree row witness data. -/
noncomputable def m3768 : CheckedMaskMove where
  level := 5
  source := 1998911
  destination := 6655
  witness := ⟨#[0, 6, 5, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3769 in the degree row witness data. -/
noncomputable def m3769 : CheckedMaskMove where
  level := 5
  source := 2064447
  destination := 39423
  witness := ⟨#[0, 5, 6, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3770 in the degree row witness data. -/
noncomputable def m3770 : CheckedMaskMove where
  level := 5
  source := 2064447
  destination := 39423
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3771 in the degree row witness data. -/
noncomputable def m3771 : CheckedMaskMove where
  level := 3
  source := 547
  destination := 58
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3772 in the degree row witness data. -/
noncomputable def m3772 : CheckedMaskMove where
  level := 3
  source := 547
  destination := 58
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3773 in the degree row witness data. -/
noncomputable def m3773 : CheckedMaskMove where
  level := 3
  source := 551
  destination := 59
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3774 in the degree row witness data. -/
noncomputable def m3774 : CheckedMaskMove where
  level := 3
  source := 551
  destination := 59
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3775 in the degree row witness data. -/
noncomputable def m3775 : CheckedMaskMove where
  level := 4
  source := 16519
  destination := 122
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3776 in the degree row witness data. -/
noncomputable def m3776 : CheckedMaskMove where
  level := 4
  source := 16519
  destination := 122
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3777 in the degree row witness data. -/
noncomputable def m3777 : CheckedMaskMove where
  level := 4
  source := 16527
  destination := 123
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3778 in the degree row witness data. -/
noncomputable def m3778 : CheckedMaskMove where
  level := 4
  source := 16527
  destination := 123
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3779 in the degree row witness data. -/
noncomputable def m3779 : CheckedMaskMove where
  level := 4
  source := 16535
  destination := 126
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3780 in the degree row witness data. -/
noncomputable def m3780 : CheckedMaskMove where
  level := 4
  source := 16535
  destination := 126
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3781 in the degree row witness data. -/
noncomputable def m3781 : CheckedMaskMove where
  level := 4
  source := 16535
  destination := 126
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3782 in the degree row witness data. -/
noncomputable def m3782 : CheckedMaskMove where
  level := 4
  source := 16535
  destination := 126
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3783 in the degree row witness data. -/
noncomputable def m3783 : CheckedMaskMove where
  level := 4
  source := 20615
  destination := 246
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3784 in the degree row witness data. -/
noncomputable def m3784 : CheckedMaskMove where
  level := 4
  source := 20615
  destination := 246
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3785 in the degree row witness data. -/
noncomputable def m3785 : CheckedMaskMove where
  level := 4
  source := 20615
  destination := 246
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3786 in the degree row witness data. -/
noncomputable def m3786 : CheckedMaskMove where
  level := 4
  source := 20623
  destination := 247
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3787 in the degree row witness data. -/
noncomputable def m3787 : CheckedMaskMove where
  level := 4
  source := 20623
  destination := 247
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3788 in the degree row witness data. -/
noncomputable def m3788 : CheckedMaskMove where
  level := 4
  source := 20623
  destination := 247
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3789 in the degree row witness data. -/
noncomputable def m3789 : CheckedMaskMove where
  level := 4
  source := 20631
  destination := 254
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3790 in the degree row witness data. -/
noncomputable def m3790 : CheckedMaskMove where
  level := 4
  source := 20631
  destination := 254
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3791 in the degree row witness data. -/
noncomputable def m3791 : CheckedMaskMove where
  level := 4
  source := 20631
  destination := 254
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3792 in the degree row witness data. -/
noncomputable def m3792 : CheckedMaskMove where
  level := 4
  source := 20631
  destination := 254
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3793 in the degree row witness data. -/
noncomputable def m3793 : CheckedMaskMove where
  level := 4
  source := 20631
  destination := 254
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3794 in the degree row witness data. -/
noncomputable def m3794 : CheckedMaskMove where
  level := 4
  source := 24711
  destination := 700
  witness := ⟨#[0, 3, 5, 4, 2, 1], #[0, 5, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3795 in the degree row witness data. -/
noncomputable def m3795 : CheckedMaskMove where
  level := 4
  source := 24711
  destination := 700
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3796 in the degree row witness data. -/
noncomputable def m3796 : CheckedMaskMove where
  level := 4
  source := 24719
  destination := 701
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3797 in the degree row witness data. -/
noncomputable def m3797 : CheckedMaskMove where
  level := 4
  source := 24727
  destination := 701
  witness := ⟨#[0, 3, 5, 4, 2, 1], #[0, 5, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3798 in the degree row witness data. -/
noncomputable def m3798 : CheckedMaskMove where
  level := 4
  source := 28703
  destination := 639
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3799 in the degree row witness data. -/
noncomputable def m3799 : CheckedMaskMove where
  level := 4
  source := 28703
  destination := 639
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3800 in the degree row witness data. -/
noncomputable def m3800 : CheckedMaskMove where
  level := 4
  source := 28807
  destination := 762
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3801 in the degree row witness data. -/
noncomputable def m3801 : CheckedMaskMove where
  level := 4
  source := 28815
  destination := 763
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3802 in the degree row witness data. -/
noncomputable def m3802 : CheckedMaskMove where
  level := 4
  source := 28823
  destination := 766
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3803 in the degree row witness data. -/
noncomputable def m3803 : CheckedMaskMove where
  level := 4
  source := 28823
  destination := 766
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3804 in the degree row witness data. -/
noncomputable def m3804 : CheckedMaskMove where
  level := 4
  source := 16479
  destination := 671
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3805 in the degree row witness data. -/
noncomputable def m3805 : CheckedMaskMove where
  level := 4
  source := 16579
  destination := 659
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3806 in the degree row witness data. -/
noncomputable def m3806 : CheckedMaskMove where
  level := 4
  source := 16579
  destination := 659
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3807 in the degree row witness data. -/
noncomputable def m3807 : CheckedMaskMove where
  level := 4
  source := 16583
  destination := 694
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3808 in the degree row witness data. -/
noncomputable def m3808 : CheckedMaskMove where
  level := 4
  source := 16587
  destination := 691
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3809 in the degree row witness data. -/
noncomputable def m3809 : CheckedMaskMove where
  level := 4
  source := 16587
  destination := 691
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3810 in the degree row witness data. -/
noncomputable def m3810 : CheckedMaskMove where
  level := 4
  source := 16587
  destination := 691
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3811 in the degree row witness data. -/
noncomputable def m3811 : CheckedMaskMove where
  level := 4
  source := 16587
  destination := 691
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3812 in the degree row witness data. -/
noncomputable def m3812 : CheckedMaskMove where
  level := 4
  source := 16587
  destination := 691
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3813 in the degree row witness data. -/
noncomputable def m3813 : CheckedMaskMove where
  level := 4
  source := 16591
  destination := 695
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3814 in the degree row witness data. -/
noncomputable def m3814 : CheckedMaskMove where
  level := 4
  source := 16595
  destination := 693
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3815 in the degree row witness data. -/
noncomputable def m3815 : CheckedMaskMove where
  level := 4
  source := 16595
  destination := 693
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3816 in the degree row witness data. -/
noncomputable def m3816 : CheckedMaskMove where
  level := 4
  source := 16599
  destination := 701
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3817 in the degree row witness data. -/
noncomputable def m3817 : CheckedMaskMove where
  level := 4
  source := 20675
  destination := 694
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3818 in the degree row witness data. -/
noncomputable def m3818 : CheckedMaskMove where
  level := 4
  source := 20679
  destination := 758
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3819 in the degree row witness data. -/
noncomputable def m3819 : CheckedMaskMove where
  level := 4
  source := 20679
  destination := 758
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3820 in the degree row witness data. -/
noncomputable def m3820 : CheckedMaskMove where
  level := 4
  source := 20679
  destination := 758
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3821 in the degree row witness data. -/
noncomputable def m3821 : CheckedMaskMove where
  level := 4
  source := 20683
  destination := 695
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3822 in the degree row witness data. -/
noncomputable def m3822 : CheckedMaskMove where
  level := 4
  source := 20687
  destination := 759
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3823 in the degree row witness data. -/
noncomputable def m3823 : CheckedMaskMove where
  level := 4
  source := 20687
  destination := 759
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3824 in the degree row witness data. -/
noncomputable def m3824 : CheckedMaskMove where
  level := 4
  source := 20687
  destination := 759
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3825 in the degree row witness data. -/
noncomputable def m3825 : CheckedMaskMove where
  level := 4
  source := 20691
  destination := 762
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3826 in the degree row witness data. -/
noncomputable def m3826 : CheckedMaskMove where
  level := 4
  source := 20695
  destination := 766
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3827 in the degree row witness data. -/
noncomputable def m3827 : CheckedMaskMove where
  level := 4
  source := 20695
  destination := 766
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3828 in the degree row witness data. -/
noncomputable def m3828 : CheckedMaskMove where
  level := 4
  source := 24771
  destination := 922
  witness := ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3829 in the degree row witness data. -/
noncomputable def m3829 : CheckedMaskMove where
  level := 4
  source := 24771
  destination := 922
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3830 in the degree row witness data. -/
noncomputable def m3830 : CheckedMaskMove where
  level := 4
  source := 24775
  destination := 1749
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3831 in the degree row witness data. -/
noncomputable def m3831 : CheckedMaskMove where
  level := 4
  source := 24775
  destination := 1749
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3832 in the degree row witness data. -/
noncomputable def m3832 : CheckedMaskMove where
  level := 4
  source := 24779
  destination := 1749
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3833 in the degree row witness data. -/
noncomputable def m3833 : CheckedMaskMove where
  level := 4
  source := 24779
  destination := 1749
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3834 in the degree row witness data. -/
noncomputable def m3834 : CheckedMaskMove where
  level := 4
  source := 24783
  destination := 1751
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3835 in the degree row witness data. -/
noncomputable def m3835 : CheckedMaskMove where
  level := 4
  source := 24783
  destination := 1751
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3836 in the degree row witness data. -/
noncomputable def m3836 : CheckedMaskMove where
  level := 4
  source := 24787
  destination := 954
  witness := ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3837 in the degree row witness data. -/
noncomputable def m3837 : CheckedMaskMove where
  level := 4
  source := 24787
  destination := 954
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3838 in the degree row witness data. -/
noncomputable def m3838 : CheckedMaskMove where
  level := 4
  source := 24787
  destination := 954
  witness := ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3839 in the degree row witness data. -/
noncomputable def m3839 : CheckedMaskMove where
  level := 4
  source := 24791
  destination := 1751
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3840 in the degree row witness data. -/
noncomputable def m3840 : CheckedMaskMove where
  level := 4
  source := 24791
  destination := 1751
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3841 in the degree row witness data. -/
noncomputable def m3841 : CheckedMaskMove where
  level := 4
  source := 28867
  destination := 1780
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3842 in the degree row witness data. -/
noncomputable def m3842 : CheckedMaskMove where
  level := 4
  source := 28867
  destination := 1780
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3843 in the degree row witness data. -/
noncomputable def m3843 : CheckedMaskMove where
  level := 4
  source := 28871
  destination := 1781
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3844 in the degree row witness data. -/
noncomputable def m3844 : CheckedMaskMove where
  level := 4
  source := 28875
  destination := 1781
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3845 in the degree row witness data. -/
noncomputable def m3845 : CheckedMaskMove where
  level := 4
  source := 28879
  destination := 1783
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3846 in the degree row witness data. -/
noncomputable def m3846 : CheckedMaskMove where
  level := 4
  source := 28879
  destination := 1783
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3847 in the degree row witness data. -/
noncomputable def m3847 : CheckedMaskMove where
  level := 4
  source := 28883
  destination := 1788
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3848 in the degree row witness data. -/
noncomputable def m3848 : CheckedMaskMove where
  level := 4
  source := 28883
  destination := 1788
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3849 in the degree row witness data. -/
noncomputable def m3849 : CheckedMaskMove where
  level := 4
  source := 28883
  destination := 1788
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3850 in the degree row witness data. -/
noncomputable def m3850 : CheckedMaskMove where
  level := 4
  source := 28887
  destination := 1789
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3851 in the degree row witness data. -/
noncomputable def m3851 : CheckedMaskMove where
  level := 4
  source := 28887
  destination := 1789
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3852 in the degree row witness data. -/
noncomputable def m3852 : CheckedMaskMove where
  level := 4
  source := 16927
  destination := 671
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3853 in the degree row witness data. -/
noncomputable def m3853 : CheckedMaskMove where
  level := 4
  source := 17027
  destination := 692
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3854 in the degree row witness data. -/
noncomputable def m3854 : CheckedMaskMove where
  level := 4
  source := 17027
  destination := 692
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3855 in the degree row witness data. -/
noncomputable def m3855 : CheckedMaskMove where
  level := 4
  source := 17031
  destination := 760
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3856 in the degree row witness data. -/
noncomputable def m3856 : CheckedMaskMove where
  level := 4
  source := 17031
  destination := 760
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3857 in the degree row witness data. -/
noncomputable def m3857 : CheckedMaskMove where
  level := 4
  source := 17035
  destination := 694
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3858 in the degree row witness data. -/
noncomputable def m3858 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3859 in the degree row witness data. -/
noncomputable def m3859 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3860 in the degree row witness data. -/
noncomputable def m3860 : CheckedMaskMove where
  level := 4
  source := 17043
  destination := 922
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3861 in the degree row witness data. -/
noncomputable def m3861 : CheckedMaskMove where
  level := 4
  source := 17043
  destination := 922
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3862 in the degree row witness data. -/
noncomputable def m3862 : CheckedMaskMove where
  level := 4
  source := 17047
  destination := 926
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3863 in the degree row witness data. -/
noncomputable def m3863 : CheckedMaskMove where
  level := 4
  source := 17047
  destination := 926
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3864 in the degree row witness data. -/
noncomputable def m3864 : CheckedMaskMove where
  level := 4
  source := 17047
  destination := 926
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3865 in the degree row witness data. -/
noncomputable def m3865 : CheckedMaskMove where
  level := 4
  source := 17047
  destination := 926
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3866 in the degree row witness data. -/
noncomputable def m3866 : CheckedMaskMove where
  level := 4
  source := 21123
  destination := 700
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3867 in the degree row witness data. -/
noncomputable def m3867 : CheckedMaskMove where
  level := 4
  source := 21123
  destination := 700
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3868 in the degree row witness data. -/
noncomputable def m3868 : CheckedMaskMove where
  level := 4
  source := 21127
  destination := 762
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3869 in the degree row witness data. -/
noncomputable def m3869 : CheckedMaskMove where
  level := 4
  source := 21131
  destination := 701
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3870 in the degree row witness data. -/
noncomputable def m3870 : CheckedMaskMove where
  level := 4
  source := 21135
  destination := 763
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3871 in the degree row witness data. -/
noncomputable def m3871 : CheckedMaskMove where
  level := 4
  source := 21139
  destination := 956
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3872 in the degree row witness data. -/
noncomputable def m3872 : CheckedMaskMove where
  level := 4
  source := 21139
  destination := 956
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3873 in the degree row witness data. -/
noncomputable def m3873 : CheckedMaskMove where
  level := 4
  source := 21139
  destination := 956
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3874 in the degree row witness data. -/
noncomputable def m3874 : CheckedMaskMove where
  level := 4
  source := 21143
  destination := 958
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3875 in the degree row witness data. -/
noncomputable def m3875 : CheckedMaskMove where
  level := 4
  source := 21143
  destination := 958
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3876 in the degree row witness data. -/
noncomputable def m3876 : CheckedMaskMove where
  level := 4
  source := 25219
  destination := 1880
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3877 in the degree row witness data. -/
noncomputable def m3877 : CheckedMaskMove where
  level := 4
  source := 25219
  destination := 1880
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3878 in the degree row witness data. -/
noncomputable def m3878 : CheckedMaskMove where
  level := 4
  source := 25219
  destination := 1880
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3879 in the degree row witness data. -/
noncomputable def m3879 : CheckedMaskMove where
  level := 4
  source := 25219
  destination := 1880
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3880 in the degree row witness data. -/
noncomputable def m3880 : CheckedMaskMove where
  level := 4
  source := 25219
  destination := 1880
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3881 in the degree row witness data. -/
noncomputable def m3881 : CheckedMaskMove where
  level := 4
  source := 25219
  destination := 1880
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3882 in the degree row witness data. -/
noncomputable def m3882 : CheckedMaskMove where
  level := 4
  source := 25219
  destination := 1880
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3883 in the degree row witness data. -/
noncomputable def m3883 : CheckedMaskMove where
  level := 4
  source := 25223
  destination := 1881
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3884 in the degree row witness data. -/
noncomputable def m3884 : CheckedMaskMove where
  level := 4
  source := 25223
  destination := 1881
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3885 in the degree row witness data. -/
noncomputable def m3885 : CheckedMaskMove where
  level := 4
  source := 25227
  destination := 1881
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3886 in the degree row witness data. -/
noncomputable def m3886 : CheckedMaskMove where
  level := 4
  source := 25227
  destination := 1881
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3887 in the degree row witness data. -/
noncomputable def m3887 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3888 in the degree row witness data. -/
noncomputable def m3888 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3889 in the degree row witness data. -/
noncomputable def m3889 : CheckedMaskMove where
  level := 4
  source := 25235
  destination := 1884
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3890 in the degree row witness data. -/
noncomputable def m3890 : CheckedMaskMove where
  level := 4
  source := 25235
  destination := 1884
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3891 in the degree row witness data. -/
noncomputable def m3891 : CheckedMaskMove where
  level := 4
  source := 25235
  destination := 1884
  witness := ⟨#[3, 2, 1, 5, 4, 0], #[5, 2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3892 in the degree row witness data. -/
noncomputable def m3892 : CheckedMaskMove where
  level := 4
  source := 25239
  destination := 1885
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3893 in the degree row witness data. -/
noncomputable def m3893 : CheckedMaskMove where
  level := 4
  source := 29315
  destination := 1881
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3894 in the degree row witness data. -/
noncomputable def m3894 : CheckedMaskMove where
  level := 4
  source := 29315
  destination := 1881
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3895 in the degree row witness data. -/
noncomputable def m3895 : CheckedMaskMove where
  level := 4
  source := 29319
  destination := 1883
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3896 in the degree row witness data. -/
noncomputable def m3896 : CheckedMaskMove where
  level := 4
  source := 29319
  destination := 1883
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3897 in the degree row witness data. -/
noncomputable def m3897 : CheckedMaskMove where
  level := 4
  source := 29323
  destination := 1883
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3898 in the degree row witness data. -/
noncomputable def m3898 : CheckedMaskMove where
  level := 4
  source := 29323
  destination := 1883
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3899 in the degree row witness data. -/
noncomputable def m3899 : CheckedMaskMove where
  level := 4
  source := 29327
  destination := 1915
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3900 in the degree row witness data. -/
noncomputable def m3900 : CheckedMaskMove where
  level := 4
  source := 29327
  destination := 1915
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3901 in the degree row witness data. -/
noncomputable def m3901 : CheckedMaskMove where
  level := 4
  source := 29327
  destination := 1915
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3902 in the degree row witness data. -/
noncomputable def m3902 : CheckedMaskMove where
  level := 4
  source := 29327
  destination := 1915
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3903 in the degree row witness data. -/
noncomputable def m3903 : CheckedMaskMove where
  level := 4
  source := 29331
  destination := 1916
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3904 in the degree row witness data. -/
noncomputable def m3904 : CheckedMaskMove where
  level := 4
  source := 29331
  destination := 1916
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3905 in the degree row witness data. -/
noncomputable def m3905 : CheckedMaskMove where
  level := 4
  source := 29335
  destination := 1917
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3906 in the degree row witness data. -/
noncomputable def m3906 : CheckedMaskMove where
  level := 4
  source := 17091
  destination := 922
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3907 in the degree row witness data. -/
noncomputable def m3907 : CheckedMaskMove where
  level := 4
  source := 17091
  destination := 922
  witness := ⟨#[5, 0, 1, 4, 2, 3], #[1, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3908 in the degree row witness data. -/
noncomputable def m3908 : CheckedMaskMove where
  level := 4
  source := 17095
  destination := 1780
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3909 in the degree row witness data. -/
noncomputable def m3909 : CheckedMaskMove where
  level := 4
  source := 17099
  destination := 1749
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3910 in the degree row witness data. -/
noncomputable def m3910 : CheckedMaskMove where
  level := 4
  source := 17099
  destination := 1749
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3911 in the degree row witness data. -/
noncomputable def m3911 : CheckedMaskMove where
  level := 4
  source := 17103
  destination := 1781
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3912 in the degree row witness data. -/
noncomputable def m3912 : CheckedMaskMove where
  level := 4
  source := 17107
  destination := 1884
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3913 in the degree row witness data. -/
noncomputable def m3913 : CheckedMaskMove where
  level := 4
  source := 17107
  destination := 1884
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3914 in the degree row witness data. -/
noncomputable def m3914 : CheckedMaskMove where
  level := 4
  source := 17107
  destination := 1884
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3915 in the degree row witness data. -/
noncomputable def m3915 : CheckedMaskMove where
  level := 4
  source := 17107
  destination := 1884
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3916 in the degree row witness data. -/
noncomputable def m3916 : CheckedMaskMove where
  level := 4
  source := 17111
  destination := 1885
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3917 in the degree row witness data. -/
noncomputable def m3917 : CheckedMaskMove where
  level := 4
  source := 21187
  destination := 1749
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3918 in the degree row witness data. -/
noncomputable def m3918 : CheckedMaskMove where
  level := 4
  source := 21187
  destination := 1749
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3919 in the degree row witness data. -/
noncomputable def m3919 : CheckedMaskMove where
  level := 4
  source := 21191
  destination := 1781
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3920 in the degree row witness data. -/
noncomputable def m3920 : CheckedMaskMove where
  level := 4
  source := 21195
  destination := 1751
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3921 in the degree row witness data. -/
noncomputable def m3921 : CheckedMaskMove where
  level := 4
  source := 21195
  destination := 1751
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3922 in the degree row witness data. -/
noncomputable def m3922 : CheckedMaskMove where
  level := 4
  source := 21199
  destination := 1783
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3923 in the degree row witness data. -/
noncomputable def m3923 : CheckedMaskMove where
  level := 4
  source := 21203
  destination := 1916
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3924 in the degree row witness data. -/
noncomputable def m3924 : CheckedMaskMove where
  level := 4
  source := 21203
  destination := 1916
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3925 in the degree row witness data. -/
noncomputable def m3925 : CheckedMaskMove where
  level := 4
  source := 21207
  destination := 1917
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3926 in the degree row witness data. -/
noncomputable def m3926 : CheckedMaskMove where
  level := 4
  source := 25283
  destination := 1884
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3927 in the degree row witness data. -/
noncomputable def m3927 : CheckedMaskMove where
  level := 4
  source := 25283
  destination := 1884
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3928 in the degree row witness data. -/
noncomputable def m3928 : CheckedMaskMove where
  level := 4
  source := 25283
  destination := 1884
  witness := ⟨#[4, 0, 2, 3, 5, 1], #[1, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3929 in the degree row witness data. -/
noncomputable def m3929 : CheckedMaskMove where
  level := 4
  source := 25283
  destination := 1884
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3930 in the degree row witness data. -/
noncomputable def m3930 : CheckedMaskMove where
  level := 4
  source := 25287
  destination := 1885
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3931 in the degree row witness data. -/
noncomputable def m3931 : CheckedMaskMove where
  level := 4
  source := 25291
  destination := 1916
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3932 in the degree row witness data. -/
noncomputable def m3932 : CheckedMaskMove where
  level := 4
  source := 25291
  destination := 1916
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3933 in the degree row witness data. -/
noncomputable def m3933 : CheckedMaskMove where
  level := 4
  source := 25295
  destination := 1917
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3934 in the degree row witness data. -/
noncomputable def m3934 : CheckedMaskMove where
  level := 4
  source := 25299
  destination := 2012
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3935 in the degree row witness data. -/
noncomputable def m3935 : CheckedMaskMove where
  level := 4
  source := 25299
  destination := 2012
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3936 in the degree row witness data. -/
noncomputable def m3936 : CheckedMaskMove where
  level := 4
  source := 25299
  destination := 2012
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3937 in the degree row witness data. -/
noncomputable def m3937 : CheckedMaskMove where
  level := 4
  source := 25299
  destination := 2012
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3938 in the degree row witness data. -/
noncomputable def m3938 : CheckedMaskMove where
  level := 4
  source := 25299
  destination := 2012
  witness := ⟨#[4, 0, 2, 3, 5, 1], #[1, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3939 in the degree row witness data. -/
noncomputable def m3939 : CheckedMaskMove where
  level := 4
  source := 25303
  destination := 2013
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3940 in the degree row witness data. -/
noncomputable def m3940 : CheckedMaskMove where
  level := 4
  source := 25303
  destination := 2013
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3941 in the degree row witness data. -/
noncomputable def m3941 : CheckedMaskMove where
  level := 4
  source := 29275
  destination := 1022
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3942 in the degree row witness data. -/
noncomputable def m3942 : CheckedMaskMove where
  level := 4
  source := 29275
  destination := 1022
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3943 in the degree row witness data. -/
noncomputable def m3943 : CheckedMaskMove where
  level := 4
  source := 29327
  destination := 1915
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3944 in the degree row witness data. -/
noncomputable def m3944 : CheckedMaskMove where
  level := 4
  source := 29327
  destination := 1915
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3945 in the degree row witness data. -/
noncomputable def m3945 : CheckedMaskMove where
  level := 4
  source := 29379
  destination := 1885
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3946 in the degree row witness data. -/
noncomputable def m3946 : CheckedMaskMove where
  level := 4
  source := 29383
  destination := 1887
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3947 in the degree row witness data. -/
noncomputable def m3947 : CheckedMaskMove where
  level := 4
  source := 29383
  destination := 1887
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3948 in the degree row witness data. -/
noncomputable def m3948 : CheckedMaskMove where
  level := 4
  source := 29387
  destination := 1917
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3949 in the degree row witness data. -/
noncomputable def m3949 : CheckedMaskMove where
  level := 4
  source := 29391
  destination := 1919
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3950 in the degree row witness data. -/
noncomputable def m3950 : CheckedMaskMove where
  level := 4
  source := 29391
  destination := 1919
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3951 in the degree row witness data. -/
noncomputable def m3951 : CheckedMaskMove where
  level := 4
  source := 29395
  destination := 2014
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3952 in the degree row witness data. -/
noncomputable def m3952 : CheckedMaskMove where
  level := 4
  source := 29395
  destination := 2014
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3953 in the degree row witness data. -/
noncomputable def m3953 : CheckedMaskMove where
  level := 4
  source := 29399
  destination := 2015
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3954 in the degree row witness data. -/
noncomputable def m3954 : CheckedMaskMove where
  level := 4
  source := 29399
  destination := 2015
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3955 in the degree row witness data. -/
noncomputable def m3955 : CheckedMaskMove where
  level := 4
  source := 4367
  destination := 663
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3956 in the degree row witness data. -/
noncomputable def m3956 : CheckedMaskMove where
  level := 4
  source := 4383
  destination := 671
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3957 in the degree row witness data. -/
noncomputable def m3957 : CheckedMaskMove where
  level := 4
  source := 4383
  destination := 671
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3958 in the degree row witness data. -/
noncomputable def m3958 : CheckedMaskMove where
  level := 4
  source := 4383
  destination := 671
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3959 in the degree row witness data. -/
noncomputable def m3959 : CheckedMaskMove where
  level := 4
  source := 4383
  destination := 671
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3960 in the degree row witness data. -/
noncomputable def m3960 : CheckedMaskMove where
  level := 4
  source := 4419
  destination := 659
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3961 in the degree row witness data. -/
noncomputable def m3961 : CheckedMaskMove where
  level := 4
  source := 4435
  destination := 694
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3962 in the degree row witness data. -/
noncomputable def m3962 : CheckedMaskMove where
  level := 4
  source := 12559
  destination := 701
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3963 in the degree row witness data. -/
noncomputable def m3963 : CheckedMaskMove where
  level := 4
  source := 12575
  destination := 703
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3964 in the degree row witness data. -/
noncomputable def m3964 : CheckedMaskMove where
  level := 4
  source := 12575
  destination := 703
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3965 in the degree row witness data. -/
noncomputable def m3965 : CheckedMaskMove where
  level := 4
  source := 12611
  destination := 694
  witness := ⟨#[1, 2, 4, 0, 5, 3], #[3, 0, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3966 in the degree row witness data. -/
noncomputable def m3966 : CheckedMaskMove where
  level := 4
  source := 12627
  destination := 758
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3967 in the degree row witness data. -/
noncomputable def m3967 : CheckedMaskMove where
  level := 4
  source := 17095
  destination := 1780
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3968 in the degree row witness data. -/
noncomputable def m3968 : CheckedMaskMove where
  level := 4
  source := 20751
  destination := 701
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3969 in the degree row witness data. -/
noncomputable def m3969 : CheckedMaskMove where
  level := 4
  source := 20767
  destination := 703
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3970 in the degree row witness data. -/
noncomputable def m3970 : CheckedMaskMove where
  level := 4
  source := 20767
  destination := 703
  witness := ⟨#[0, 4, 5, 3, 2, 1], #[0, 5, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3971 in the degree row witness data. -/
noncomputable def m3971 : CheckedMaskMove where
  level := 4
  source := 20803
  destination := 922
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3972 in the degree row witness data. -/
noncomputable def m3972 : CheckedMaskMove where
  level := 4
  source := 20803
  destination := 922
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3973 in the degree row witness data. -/
noncomputable def m3973 : CheckedMaskMove where
  level := 4
  source := 20819
  destination := 1749
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3974 in the degree row witness data. -/
noncomputable def m3974 : CheckedMaskMove where
  level := 4
  source := 21199
  destination := 1783
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3975 in the degree row witness data. -/
noncomputable def m3975 : CheckedMaskMove where
  level := 4
  source := 25303
  destination := 2013
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3976 in the degree row witness data. -/
noncomputable def m3976 : CheckedMaskMove where
  level := 4
  source := 28943
  destination := 766
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3977 in the degree row witness data. -/
noncomputable def m3977 : CheckedMaskMove where
  level := 4
  source := 28959
  destination := 767
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3978 in the degree row witness data. -/
noncomputable def m3978 : CheckedMaskMove where
  level := 4
  source := 28995
  destination := 1780
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3979 in the degree row witness data. -/
noncomputable def m3979 : CheckedMaskMove where
  level := 4
  source := 28995
  destination := 1780
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3980 in the degree row witness data. -/
noncomputable def m3980 : CheckedMaskMove where
  level := 4
  source := 29011
  destination := 1781
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3981 in the degree row witness data. -/
noncomputable def m3981 : CheckedMaskMove where
  level := 4
  source := 29279
  destination := 1023
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3982 in the degree row witness data. -/
noncomputable def m3982 : CheckedMaskMove where
  level := 4
  source := 29279
  destination := 1023
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3983 in the degree row witness data. -/
noncomputable def m3983 : CheckedMaskMove where
  level := 5
  source := 1081407
  destination := 2367
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3984 in the degree row witness data. -/
noncomputable def m3984 : CheckedMaskMove where
  level := 5
  source := 1081871
  destination := 2862
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3985 in the degree row witness data. -/
noncomputable def m3985 : CheckedMaskMove where
  level := 5
  source := 1081887
  destination := 2863
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3986 in the degree row witness data. -/
noncomputable def m3986 : CheckedMaskMove where
  level := 5
  source := 1081903
  destination := 2878
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3987 in the degree row witness data. -/
noncomputable def m3987 : CheckedMaskMove where
  level := 5
  source := 1081903
  destination := 2878
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3988 in the degree row witness data. -/
noncomputable def m3988 : CheckedMaskMove where
  level := 5
  source := 1081987
  destination := 6820
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3989 in the degree row witness data. -/
noncomputable def m3989 : CheckedMaskMove where
  level := 5
  source := 1081987
  destination := 6820
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3990 in the degree row witness data. -/
noncomputable def m3990 : CheckedMaskMove where
  level := 5
  source := 1082003
  destination := 6821
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3991 in the degree row witness data. -/
noncomputable def m3991 : CheckedMaskMove where
  level := 5
  source := 1082019
  destination := 6828
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3992 in the degree row witness data. -/
noncomputable def m3992 : CheckedMaskMove where
  level := 5
  source := 1147407
  destination := 2926
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3993 in the degree row witness data. -/
noncomputable def m3993 : CheckedMaskMove where
  level := 5
  source := 1147423
  destination := 2927
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3994 in the degree row witness data. -/
noncomputable def m3994 : CheckedMaskMove where
  level := 5
  source := 1147439
  destination := 2942
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3995 in the degree row witness data. -/
noncomputable def m3995 : CheckedMaskMove where
  level := 5
  source := 1147439
  destination := 2942
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3996 in the degree row witness data. -/
noncomputable def m3996 : CheckedMaskMove where
  level := 5
  source := 1147523
  destination := 6821
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3997 in the degree row witness data. -/
noncomputable def m3997 : CheckedMaskMove where
  level := 5
  source := 1147523
  destination := 6821
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3998 in the degree row witness data. -/
noncomputable def m3998 : CheckedMaskMove where
  level := 5
  source := 1147539
  destination := 6823
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3999 in the degree row witness data. -/
noncomputable def m3999 : CheckedMaskMove where
  level := 5
  source := 1147555
  destination := 6892
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
