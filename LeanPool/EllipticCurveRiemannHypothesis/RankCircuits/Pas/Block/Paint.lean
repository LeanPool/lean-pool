/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Cockpit.Tint
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Block.Interpolate

/-! # Integrality and residue clipping of block matrices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {K : Type*} [Field K] {p : Nat.Primes}
variable {S I : Type*}

lemma tinMat_bundle {w : FinEmb K p} {A : S → Matrix I I K}
    (h : ∀ s, TinMat w (A s)) : TinMat w (bundle A) := by
  classical
  intro i j
  rw [bundle_apply]
  split
  · exact h ..
  · exact zero_mem _

lemma clipMat_bundle (w : FinEmb K p) (e : ℕ) (A : S → Matrix I I K) :
    clipMat w e (bundle A) = bundle (fun s => clipMat w e (A s)) :=
  (bundle_map A (clip w e) (clip_zero ..)).symm

/-- Spectator-integer matrix insertion. -/
def strandZ (I R : Type*) [Ring R] (A : Matrix S S ℤ) : Matrix (S × I) (S × I) R :=
  strand I (icast R A)

lemma tinMat_strandZ (w : FinEmb K p) (I : Type*) (A : Matrix S S ℤ) :
    TinMat w (strandZ I K A) := by
  classical
  intro i j
  rw [strandZ,strand_apply,icast_apply]; split
  · exact intCast_mem ..
  · exact zero_mem _

lemma clipMat_strandZ (w : FinEmb K p) (e : ℕ) (I : Type*) (A : Matrix S S ℤ) :
    clipMat w e (strandZ I K A) = strandZ I (Tint w e) A := by
  classical
  ext; simp [clipMat_apply,strandZ,strand_apply,icast_apply]
  split <;> simp [clip_zero,clip_intCast]

end OAI.NumberTheory.RankCircuits.Pas
