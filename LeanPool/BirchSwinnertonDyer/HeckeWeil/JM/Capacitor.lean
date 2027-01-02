/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Interp.Cut
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.JM.Layer
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Height
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ScoreProof

/-!
# Capacity API for JM and I
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.JM

open AR Interp

/-- Uses AR: support, cap, local charge formula. -/
structure Capacity {K : Type} [Field K] [NumberField K] (A : Geo K) : Prop where
  supports (s : Finset (PrimeOne K)) (w : PrimeOne K → ℝ) (hw : 0 ≤ w) (hw' : w ≤ ponWt K)
      (z : ∀ v, A.Y v) (f : A.X) :
    let g := aug w A.R A.h s z f
    Supports (fun x => g (ind x)) (hn g)
  cap (s : Finset (PrimeOne K)) (w : PrimeOne K → ℝ) (hw : 0 ≤ w) (hw' : w ≤ ponWt K)
      (z : ∀ v, A.Y v) (f : A.X)
      (c : PrimeOne K → ℝ) (d : ℝ) (hc : ∀ v ∈ s, 0 ≤ c v ∧ InCap 0 (c v) (z v))
      (hd : 0 ≤ d) (hf : InCap 0 d f) :
    InCap 0 (d + ∑ v ∈ s, w v * c v) (hn (aug w A.R A.h s z f))
  charge_eq (v) (x : A.L) (z : A.Y v) {c : ℝ} (hc : 0 ≤ c) (hz : InCap 0 c z) :
    charge (A.R v) (ind x) z = len (A.spec v x c ⊓ z)

/-- Capacity properties; see `Bank`. -/
class Capacitor : Prop where
  bank {K : Type} [Field K] [NumberField K] (A : Geo K) : Capacity A

export Capacitor (bank)

variable {K : Type} [Field K] [NumberField K]

end OAI.NumberTheory.HeckeWeil.JM
