/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteStagePairEstimate
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteStagePrefixEstimate

/-!
# Finite stage painting

The selected-block assignment is converted into a finite stage word whose pair
law is close to the prescribed joining and whose every within-stage prefix has
the required Bernoulli word-count estimate.  This is the wrapper for the finite
stage-painting lemma in Kamae (1973), Theorem 3, p. 139, Section 3.4.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- A valid finite stage admits one word realizing both the pair-law estimate
and the uniform prefix estimates.  This assembles finite painting lemmas 12,
15, and 16 in the proof of Kamae (1973), Theorem 3, p. 139. -/
theorem exists_finiteStagePainting {b : ℕ}
    (P : LetterDistribution b) (t : ℕ → Bool)
    (μ : BlockFamily Bool) (ν : BlockFamily (Fin b × Bool))
    (a T R : ℕ) {β : ℝ} (hβ : 0 < β)
    (param : PaintingParameters P R β)
    (hT : 0 < T)
    (hmacroblocks :
      param.minMacroblocks ≤ T / param.macroLength)
    (hmacro : (param.macroLength : ℝ) / (T : ℝ) ≤ β)
    (ht :
      finiteLOne
        (intervalEmpiricalLaw t a T param.blockLength)
        (μ.law param.blockLength) ≤ β)
    (hfst : ∀ n : ℕ,
      ν.fst n = fun w : Fin n → Fin b => ∏ i, P.prob (w i))
    (hsnd : ∀ n : ℕ, ν.snd n = μ.law n) :
    ∃ u : Fin T → Fin b,
      (∀ x : ℕ → Fin b, ExtendsInterval a u x →
        ∀ r : ℕ, 1 ≤ r → r ≤ R →
          finiteLOne
            (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
            (ν.law r) ≤ 15 * β) ∧
      (∀ x : ℕ → Fin b, ExtendsInterval a u x →
        ∀ s : ℕ, s ≤ T →
          ∀ r : ℕ, 1 ≤ r → r ≤ R →
            ∀ w : Fin r → Fin b,
              |(intervalWordCount x a s (List.ofFn w) : ℝ) -
                  (s : ℝ) * P.wordMass (List.ofFn w)| ≤
                4 * β * (s : ℝ) + param.macroLength) := by
  let data : StageAssignmentData P t μ ν a T R β param :=
    Classical.choice
      (exists_stageAssignmentData P t μ ν a T R hβ param hT
        hmacroblocks hmacro ht hfst hsnd)
  let filler : Fin b := P.positiveLetter
  refine ⟨data.stageWord filler, ?_, ?_⟩
  · intro x hx r hr hrR
    exact data.pair_lOne_le hT hmacro filler x hx r hr hrR
  · intro x hx s hs r hr hrR w
    exact data.prefix_count_le filler x hx s hs r hr hrR w

end

end Agafonov.Kamae1973
