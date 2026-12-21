/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Source
public import LeanPool.OrdinaryChowla.Waves.Analytic

/-! # From native sources to all ordinary shift correlations

The sources at the input order are fixed after choosing a correlation
threshold. In contrast the inverse theorem for the sparse witnesses
is used at the higher orders and with varying accuracy.
-/

@[expose] public section
namespace Chowla.Minimax
open Direct Wave Real

/-- The terminal marked estimate for every source coming from the native model. -/
def TerminalBound : Prop :=
  ∀ (s : ℕ) (q : ℝ) (A : Source),
    1 ≤ s → 0 ≤ q → NativeSource s q A → Ladder.Marked A.system

/-- The two inverse inputs have exactly the signatures of
'Direct.exists_source' and 'Direct.exists_native_inverse'. -/
theorem ordinary_of_native (hθ : Ladder.Theta) (hm : TerminalBound)
    (hc : ∀ s : ℕ, ∀ q : ℝ, 0 ≤ q → Comparisons s q)
    (hsrc : ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
      ∃ (A : Source) (κ : ℝ), 0 < κ ∧
        (∀ M : ℕ, 0 < M → Sieve.InverseOn (s + 1) M δ κ (fun u => u ∈ A.tests)) ∧
        SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A)
    (hi : ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C) ^ C))) (NativeWord s ((p + C) ^ C))) :
    ShiftChowla := by
  have hI : InverseFamily NativeWord := ⟨fun _ _ _ h => h.bound, hi⟩
  refine Wave.ordinary hθ hI ?_ ?_
  · intro _ _ _ _ h _ ht
    exact ht.mono h
  intro s hs δ hδ
  obtain ⟨A, κ, hκ, hinv, hA, q, hq, hN⟩ := hsrc s hs δ hδ
  obtain ⟨hS, hL⟩ := lifts_of_native_source hN (hc s q hq)
  exact ⟨A, κ, hκ, hinv, hA, hS, hL, hm s q A hs hq hN⟩

end Chowla.Minimax
