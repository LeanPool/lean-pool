/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieve

/-! # Composition of checked Möbius sieve windows -/

public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- A checked Möbius sum and uniform bound on the intervening integers. -/
@[expose] def RangeCertificate (start : ℕ) (initial : ℤ) (finish : ℕ) (final : ℤ) : Prop :=
  Mz start = initial → Mz finish = final ∧
    ∀ u, start < u → u ≤ finish → 10 ^ 6 * (Mz u * Mz u) ≤ 326041 * (u : ℤ)

theorem rangeCertificate_of_walk {windows : List (ℕ × ℕ)}
    {start finish : ℕ} {initial final : ℤ}
    (hw : walkM windows start initial = some (finish, final)) :
    RangeCertificate start initial finish final := by
  intro h
  obtain ⟨hs, -, hb⟩ := walkM_spec windows start initial finish final h hw
  exact ⟨hs, hb⟩

/-- Join two bounds with the same Möbius sum at the common endpoint. -/
theorem RangeCertificate.append {start middle finish : ℕ} {initial intermediate final : ℤ}
    (h₁ : RangeCertificate start initial middle intermediate)
    (h₂ : RangeCertificate middle intermediate finish final) :
    RangeCertificate start initial finish final := by
  intro h
  obtain ⟨hm, hb₁⟩ := h₁ h
  obtain ⟨hf, hb₂⟩ := h₂ hm
  refine ⟨hf, fun u hstart hfinish => ?_⟩
  rcases le_or_gt u middle with hmiddle | hmiddle
  · exact hb₁ u hstart hmiddle
  · exact hb₂ u hmiddle hfinish

end TernaryGoldbach.Prelim.MuSieve
