/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.AtMostOneCNF.Defs
public import LeanPool.AtMostOneCNF.AMOReg
public import LeanPool.AtMostOneCNF.AMOAnalysis
public import LeanPool.AtMostOneCNF.AMOLemma2
public import LeanPool.AtMostOneCNF.AMOLemma4

/-! # The asymptotic 2-CNF clause lower bound -/

@[expose] public section

namespace KPS2603

/-- The conjecture of Krapivin, Przybocki and Subercaseaux (`arXiv:2603.28954v2`, Section 6,
PDF p. 15): *"every 2-CNF encoding for AtMostOne has at least `2n + 4√n − o(√n)` clauses"*, i.e.
Chen's product encoding is essentially optimal among 2-CNF encodings.

The `o(√n)` term is spelled out: for every `ε > 0` there is `N` such that for all `n ≥ N`, every
2-CNF encoding of `AtMostOne(x_1, …, x_n)`, with any number `m` of auxiliary variables, has at least
`2n + (4 − ε)√n` clauses. -/
def TwoCNFAtMostOneLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (m : ℕ) (φ : Formula n m),
    IsTwoCNF φ → EncodesAMO φ →
      2 * (n : ℝ) + (4 - ε) * Real.sqrt (n : ℝ) ≤ (φ.card : ℝ)

/-- Every 2-CNF encoding of `AtMostOne(x_1, …, x_n)` needs at least `2n + 4√n − o(√n)` clauses.
Le's three-step proof combines the deletion reduction and the least-forced-literal argument
in the recurrence `Step.step`. The recurrence uses `pos_two` and `few_neg_smaller`, and
`numeric_bound` gives the asymptotic estimate by induction. -/
theorem atMostOne_lower_bound : TwoCNFAtMostOneLowerBound := by
  intro ε hε
  obtain ⟨N, hN⟩ := numeric_bound ε hε
  refine ⟨N, fun n hn m φ h2 henc => ?_⟩
  exact hN (Step.R n m)
    (fun k s hk hR => Step.step n m
      (fun φ S h2 hone htwo => pos_two φ S h2 hone htwo)
      (fun φ h2 y b hocc hN => few_neg_smaller φ h2 y b hocc hN) k s hk hR)
    n φ.card hn
    ⟨φ, Finset.univ, h2, Step.enc_of_encodes henc, by simp, rfl⟩

end KPS2603

end
