/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumPurificationComplementarityDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumEntropySubadditivityTypedPinchingPilot

/-!
Focused compilation and ordinary axiom audit passed, 2026-10-22.
Canonical adoption is pending a joined saved-source cold build and final review.
The imported purification and ordinary subadditivity are current canonical
focused-pass sources. The current66 zero-reuse cold build passed.

Only the two actual density premises are used. Target A is first; B is the
entire conditioning system. No Araki--Lieb, lower range, SSA, purity/spectrum
certificate, faithfulness, commutation, or nonempty premise is introduced.
The equality-instance convention matches the accepted imported endpoints.
-/

@[expose] public section

noncomputable section
namespace C126QuantumEntropy.ConditionalRangeDraft

open Matrix C126TypedCyclicDraft
open scoped ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable

variable {A B : Type} [Fintype A] [Fintype B]

private lemma entropy_decidableEq_irrel {I : Type} [Fintype I]
    (d₁ d₂ : DecidableEq I) (Y : Matrix I I ℂ) :
    @entropy I _ d₁ Y = @entropy I _ d₂ Y := by
  have hd : d₁ = d₂ := by
    funext i j
    exact Subsingleton.elim _ _
  cases hd
  rfl

/-- Ordinary subadditivity on the actual A-first rho_AE, E = A x B. -/
theorem neg_target_entropy_le_conditionalEntropy
    (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    -entropy (Matrix.of (rightTrace X)) ≤ conditionalEntropy X := by
  have hAE := C126QuantumPurification.purificationAE_density X hX htX
  have hsub := SubadditivityDraft.entropy_subadditive_density
    (C126QuantumPurification.purificationAE X) hAE.1 hAE.2
  have hsub' : entropy (Matrix.of (leftTrace X)) ≤
      entropy (Matrix.of (rightTrace X)) + entropy X := by
    convert hsub using 1
    · symm
      convert C126QuantumPurification.entropy_purificationAE X hX using 1
      apply entropy_decidableEq_irrel
    · congr 1
      · convert (congrArg entropy
          (C126QuantumPurification.purificationAE_A_marginal X hX)).symm using 1
      · convert (C126QuantumPurification.entropy_purificationAE_E X hX).symm using 1
        apply entropy_decidableEq_irrel
  -- The derived inequality is S(rho_B) <= S(rho_A) + S(rho_AB).
  unfold conditionalEntropy
  linarith only [hsub']

/-- The derived actual target density supplies the single-system bound. -/
theorem neg_log_target_card_le_conditionalEntropy
    (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    -Real.log (Fintype.card A) ≤ conditionalEntropy X := by
  have hA := SubadditivityDraft.rightTrace_posSemidef X hX
  have htA : Matrix.trace (Matrix.of (rightTrace X)) = 1 :=
    (SubadditivityDraft.trace_rightTrace X).trans htX
  have hbound := entropy_density_le_log_card
    (Matrix.of (rightTrace X)) hA htA
  exact (neg_le_neg hbound).trans
    (neg_target_entropy_le_conditionalEntropy X hX htX)

/-- The lower and accepted upper bounds concern the same actual entropy. -/
theorem conditionalEntropy_target_entropy_bounds
    (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    -entropy (Matrix.of (rightTrace X)) ≤ conditionalEntropy X ∧
      conditionalEntropy X ≤ entropy (Matrix.of (rightTrace X)) :=
  ⟨neg_target_entropy_le_conditionalEntropy X hX htX,
    SubadditivityDraft.conditionalEntropy_le_target_entropy X hX htX⟩

/-- Target-only range, retaining singular states and arbitrary finite types.
Trace one excludes truly empty systems; dimension-one targets are retained. -/
theorem conditionalEntropy_target_card_bounds
    (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    -Real.log (Fintype.card A) ≤ conditionalEntropy X ∧
      conditionalEntropy X ≤ Real.log (Fintype.card A) :=
  ⟨neg_log_target_card_le_conditionalEntropy X hX htX,
    SubadditivityDraft.conditionalEntropy_le_log_target_card X hX htX⟩

end C126QuantumEntropy.ConditionalRangeDraft

-- Ordinary audits passed privately; repeat in the joined saved-source cold build.
