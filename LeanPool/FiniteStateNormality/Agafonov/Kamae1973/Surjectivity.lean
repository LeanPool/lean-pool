/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFill
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Preservation

/-!
# Surjectivity of selector images

A weighted-normal selected stream is extended to a weighted-normal ambient
stream by independent random filling.  The reverse inclusion is this preimage
construction, while preservation of weighted normality supplies the forward
inclusion.  Together they prove Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

noncomputable section

/-- Every weighted-normal selected stream has a weighted-normal ambient
preimage whose restriction along the selector is the original stream.  This is
the reverse-inclusion construction in Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem normal_preimage
    {b : ℕ} (P : LetterDistribution b) (τ : ℕ → ℕ)
    (hτ : StrictMono τ) (hgrowth : HasLinearGrowth τ)
    (hcd : ConditionFour τ)
    (y : ℕ → Fin b) (hy : IsWeightedNormal P y) :
    ∃ x : ℕ → Fin b,
      IsWeightedNormal P x ∧ y = fun n => x (τ n) := by
  obtain ⟨z, hz⟩ :=
    exists_normal_randomFill P τ hτ hgrowth hcd y hy
  refine ⟨randomFill τ y z, hz, ?_⟩
  exact (randomFill_comp τ hτ y z).symm

/-- Under strict increase, linear growth, and complete determinism of the range
indicator, selector images of weighted-normal streams are exactly all
weighted-normal streams.  This is Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem surjectivity : SurjectivityStatement := by
  intro b P τ hτ hgrowth hcd
  unfold ConditionThree
  apply Set.ext
  intro y
  change
    (∃ x : ℕ → Fin b,
      IsWeightedNormal P x ∧ y = fun n => x (τ n)) ↔
      IsWeightedNormal P y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpres : ConditionTwo P τ :=
      preservation P τ hτ hgrowth hcd
    exact hpres x hx
  · intro hy
    exact normal_preimage P τ hτ hgrowth hcd y hy

end

end Agafonov.Kamae1973
