/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Gauge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.GroupSpace
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.BandAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.BandProof

/-! # Consequences of `BandAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

lemma Curve.bandBound_good (E : Curve) (n : ℕ) {p : Nat.Primes}
    (hp : E.Good p) (v : Abs (some p)) :
    E.BandBound n v 1 := by
  obtain ⟨_,_,h⟩ := BandAPI.bound E
  simpa only [E.clip_good hp] using h n _ v

end OAI.NumberTheory.BSD.RADCOM
