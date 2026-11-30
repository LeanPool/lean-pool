/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0722

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_256 : kallFrom (boundedSieve 434 1000 14 10) 256 1 = true :=
  kallFrom_single class_10_256

private theorem singleton_257 : kallFrom (boundedSieve 434 1000 14 10) 257 1 = true :=
  kallFrom_single class_10_257

private theorem range_256_258 : kallFrom (boundedSieve 434 1000 14 10) 256 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_256 singleton_257

private theorem singleton_258 : kallFrom (boundedSieve 434 1000 14 10) 258 1 = true :=
  kallFrom_single class_10_258

private theorem singleton_259 : kallFrom (boundedSieve 434 1000 14 10) 259 1 = true :=
  kallFrom_single class_10_259

private theorem range_258_260 : kallFrom (boundedSieve 434 1000 14 10) 258 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_258 singleton_259

private theorem range_256_260 : kallFrom (boundedSieve 434 1000 14 10) 256 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_256_258 range_258_260

private theorem singleton_260 : kallFrom (boundedSieve 434 1000 14 10) 260 1 = true :=
  kallFrom_single class_10_260

private theorem singleton_261 : kallFrom (boundedSieve 434 1000 14 10) 261 1 = true :=
  kallFrom_single class_10_261

private theorem range_260_262 : kallFrom (boundedSieve 434 1000 14 10) 260 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_260 singleton_261

private theorem singleton_262 : kallFrom (boundedSieve 434 1000 14 10) 262 1 = true :=
  kallFrom_single class_10_262

private theorem singleton_263 : kallFrom (boundedSieve 434 1000 14 10) 263 1 = true :=
  kallFrom_single class_10_263

private theorem range_262_264 : kallFrom (boundedSieve 434 1000 14 10) 262 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_262 singleton_263

private theorem range_260_264 : kallFrom (boundedSieve 434 1000 14 10) 260 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_260_262 range_262_264

private theorem range_256_264 : kallFrom (boundedSieve 434 1000 14 10) 256 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_256_260 range_260_264

private theorem singleton_264 : kallFrom (boundedSieve 434 1000 14 10) 264 1 = true :=
  kallFrom_single class_10_264

private theorem singleton_265 : kallFrom (boundedSieve 434 1000 14 10) 265 1 = true :=
  kallFrom_single class_10_265

private theorem range_264_266 : kallFrom (boundedSieve 434 1000 14 10) 264 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_264 singleton_265

private theorem singleton_266 : kallFrom (boundedSieve 434 1000 14 10) 266 1 = true :=
  kallFrom_single class_10_266

private theorem singleton_267 : kallFrom (boundedSieve 434 1000 14 10) 267 1 = true :=
  kallFrom_single class_10_267

private theorem range_266_268 : kallFrom (boundedSieve 434 1000 14 10) 266 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_266 singleton_267

private theorem range_264_268 : kallFrom (boundedSieve 434 1000 14 10) 264 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_264_266 range_266_268

private theorem singleton_268 : kallFrom (boundedSieve 434 1000 14 10) 268 1 = true :=
  kallFrom_single class_10_268

private theorem singleton_269 : kallFrom (boundedSieve 434 1000 14 10) 269 1 = true :=
  kallFrom_single class_10_269

private theorem range_268_270 : kallFrom (boundedSieve 434 1000 14 10) 268 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_268 singleton_269

private theorem singleton_270 : kallFrom (boundedSieve 434 1000 14 10) 270 1 = true :=
  kallFrom_single class_10_270

private theorem singleton_271 : kallFrom (boundedSieve 434 1000 14 10) 271 1 = true :=
  kallFrom_single class_10_271

private theorem range_270_272 : kallFrom (boundedSieve 434 1000 14 10) 270 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_270 singleton_271

private theorem range_268_272 : kallFrom (boundedSieve 434 1000 14 10) 268 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_268_270 range_270_272

private theorem range_264_272 : kallFrom (boundedSieve 434 1000 14 10) 264 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_264_268 range_268_272

private theorem range_256_272 : kallFrom (boundedSieve 434 1000 14 10) 256 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_256_264 range_264_272

theorem block_256_272 : kallFrom (boundedSieve 434 1000 14 10) 256 16 = true := range_256_272

end Collatz.Certificate
