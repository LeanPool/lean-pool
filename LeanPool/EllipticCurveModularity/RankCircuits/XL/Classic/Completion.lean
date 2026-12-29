/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Stages
public import LeanPool.EllipticCurveModularity.RankCircuits.Arithmetic
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Prime
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Cadence

/-! Completion for EC with strongly modular Euler data. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Cadence
open UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)

theorem Atlas.Strong.complete {A : Atlas} (ha : A.Strong) (E : WeierstrassCurve ℚ)
    (h : ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) =
      A.poly q) :
    ∃ L Λ, HW.IsCompletion E L Λ := by
  obtain ⟨N, hn⟩ := ha
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, he⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw, he'⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases he with he | he
    · exact ⟨-1, Or.inr rfl, by simpa using he⟩
    · exact ⟨1, Or.inl rfl, by simpa using he⟩
  obtain ⟨hd, hf⟩ := fe (by rcases hw with rfl | rfl <;> simp) he'
  refine ⟨plain f, completed f, ⟨plain_diff hd, ?_⟩, hd, ⟨N, hn.pos, ?_⟩, w, hw, hf⟩
  · intro s hσ
    rw [plain_eq hs hσ]
    unfold HW.localFactor
    simp_rw [h]
    exact A.euler hσ
  · intro s hσ
    rw [← scale_eq]
    exact plain_complete hσ

end OAI.NumberTheory.RankCircuits.XL.Classic
