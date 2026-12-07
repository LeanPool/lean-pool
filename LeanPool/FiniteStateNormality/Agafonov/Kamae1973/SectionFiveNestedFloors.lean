/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveAffineComplexity
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveComposition

/-!
# Complete determinism for nested affine-floor selectors

A finite composition of selectors k ↦ ⌊b * k + c⌋, with b ≥ 1
and c ≥ 0 at every stage, has a completely deterministic range
indicator. The proof iterates the forward implication of Kamae (1973),
Theorem 5, pp. 148–149, starting from Example 2, p. 149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

/-- Apply affine-floor selectors from left to right. For a list
[p₁, …, pᵣ], the resulting selector is τᵣ ∘ ⋯ ∘ τ₁.
Kamae (1973), Example 2, p. 149. -/
noncomputable def nestedAffineFloorSelector :
    List (ℝ × ℝ) → ℕ → ℕ
  | [], k => k
  | p :: ps, k =>
      nestedAffineFloorSelector ps
        (affineFloorSelector p.1 p.2 k)

/-- Every admissible finite nested affine-floor selector is strictly
increasing, by composition of the strict monotonicity of its factors.
Kamae (1973), Example 2, p. 149. -/
private theorem nestedAffineFloorSelector_strictMono
    (params : List (ℝ × ℝ)) :
    (∀ q ∈ params, 1 ≤ q.1 ∧ 0 ≤ q.2) →
      StrictMono (nestedAffineFloorSelector params) := by
  induction params with
  | nil =>
      intro hparams
      change StrictMono (fun n : ℕ => n)
      exact strictMono_nat_of_lt_succ fun n => Nat.lt_succ_self n
  | cons p ps ih =>
      intro hparams
      have hp : 1 ≤ p.1 ∧ 0 ≤ p.2 :=
        hparams p (by simp)
      have htail : ∀ q ∈ ps, 1 ≤ q.1 ∧ 0 ≤ q.2 := by
        intro q hq
        exact hparams q (by simp [hq])
      change StrictMono
        (nestedAffineFloorSelector ps ∘ affineFloorSelector p.1 p.2)
      exact (ih htail).comp
        (affineFloorSelector_strictMono p.1 p.2 hp.1 hp.2)

/-- Every admissible finite nested affine-floor selector has eventual
linear growth. This follows by composing the eventual linear bounds for
its factors. Kamae (1973), Theorem 5, pp. 148–149. -/
private theorem nestedAffineFloorSelector_hasLinearGrowth
    (params : List (ℝ × ℝ)) :
    (∀ q ∈ params, 1 ≤ q.1 ∧ 0 ≤ q.2) →
      HasLinearGrowth (nestedAffineFloorSelector params) := by
  induction params with
  | nil =>
      intro hparams
      refine ⟨1, Filter.eventually_atTop.2 ⟨0, ?_⟩⟩
      intro n hn
      simp [nestedAffineFloorSelector]
  | cons p ps ih =>
      intro hparams
      have hp : 1 ≤ p.1 ∧ 0 ≤ p.2 :=
        hparams p (by simp)
      have htail : ∀ q ∈ ps, 1 ≤ q.1 ∧ 0 ≤ q.2 := by
        intro q hq
        exact hparams q (by simp [hq])
      change HasLinearGrowth
        (nestedAffineFloorSelector ps ∘ affineFloorSelector p.1 p.2)
      exact hasLinearGrowth_comp
        (nestedAffineFloorSelector ps)
        (affineFloorSelector p.1 p.2)
        (nestedAffineFloorSelector_strictMono ps htail)
        (affineFloorSelector_strictMono p.1 p.2 hp.1 hp.2)
        (ih htail)
        (affineFloorSelector_hasLinearGrowth p.1 p.2 hp.1 hp.2)

/-- Every nonempty finite nested affine-floor selector has a completely
deterministic range indicator. The induction uses the forward implication
of Kamae's Theorem 5, with the tail selector as the outer map and the head
affine-floor selector as the inner map. Kamae (1973), Example 2, p. 149. -/
theorem nestedAffineFloor_conditionFour
    (p : ℝ × ℝ) (ps : List (ℝ × ℝ))
    (hp : 1 ≤ p.1 ∧ 0 ≤ p.2)
    (hps : ∀ q ∈ ps, 1 ≤ q.1 ∧ 0 ≤ q.2) :
    ConditionFour (nestedAffineFloorSelector (p :: ps)) := by
  revert p hp hps
  induction ps with
  | nil =>
      intro p hp hps
      change ConditionFour (affineFloorSelector p.1 p.2)
      exact affineFloor_conditionFour p.1 p.2 hp.1 hp.2
  | cons q qs ih =>
      intro p hp hps
      have hq : 1 ≤ q.1 ∧ 0 ≤ q.2 :=
        hps q (by simp)
      have hqs : ∀ r ∈ qs, 1 ≤ r.1 ∧ 0 ≤ r.2 := by
        intro r hr
        exact hps r (by simp [hr])
      have houterCD :
          ConditionFour (nestedAffineFloorSelector (q :: qs)) :=
        ih q hq hqs
      have houterMono :
          StrictMono (nestedAffineFloorSelector (q :: qs)) :=
        nestedAffineFloorSelector_strictMono (q :: qs) hps
      have houterGrowth :
          HasLinearGrowth (nestedAffineFloorSelector (q :: qs)) :=
        nestedAffineFloorSelector_hasLinearGrowth (q :: qs) hps
      have hinnerMono :
          StrictMono (affineFloorSelector p.1 p.2) :=
        affineFloorSelector_strictMono p.1 p.2 hp.1 hp.2
      have hinnerGrowth :
          HasLinearGrowth (affineFloorSelector p.1 p.2) :=
        affineFloorSelector_hasLinearGrowth p.1 p.2 hp.1 hp.2
      have hinnerCD :
          ConditionFour (affineFloorSelector p.1 p.2) :=
        affineFloor_conditionFour p.1 p.2 hp.1 hp.2
      change ConditionFour
        (nestedAffineFloorSelector (q :: qs) ∘ affineFloorSelector p.1 p.2)
      exact
        (conditionFour_comp_iff
          (nestedAffineFloorSelector (q :: qs))
          (affineFloorSelector p.1 p.2)
          houterMono hinnerMono houterGrowth hinnerGrowth houterCD).2
          hinnerCD

end Kamae1973
end Agafonov
