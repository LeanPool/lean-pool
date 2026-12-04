/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.PauliAuxEstimates
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.HidingBaseOperators

/-! # The actual Pauli-X/first-hiding test

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the agreement estimate takes
a model `Ψ` with `‖Ψ.ψ‖ = 1` and measurements `POVMIn _ 𝒜`, `POVMIn _ ℬ`, and is the model
instance of `pauli_aux_agreement_estimate`. The two acceptance statements concern answers only
and are unchanged.
-/

@[expose] public section

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

omit [Algebra (ZMod 2) F] [DecidableEq F] [Fintype A] [Fintype F] [Fintype PauliAnswer] in
theorem hidingCoarse_zero_hide (P : CL.CLFun F ι ℓ) (y yp x : ι → F) :
    hidingCoarse (A := A) (PauliAnswer := PauliAnswer) P 0 (.hide y yp x) =
      some (0, CL.proj (P.factorOfPrefix 0 0) yp, CL.proj (P.factorOfPrefix 0 0)ᶜ x) := by
  have hr : CLChecks.prefixRegister P 1 y = P.factorOfPrefix 0 0 := by
    cases P <;> simp [CLChecks.prefixRegister]
  simp only [hidingCoarse, CL.CLFun.outputPrefix_zero, hr]

omit [DecidableEq F] [DecidableEq PauliType] [Fintype A] in
omit [Fintype F] [Fintype PauliAnswer] [Fintype PauliType] in
omit [Algebra (ZMod 2) F] in
/-- This implication is over the complete parsed alphabet; acceptance excludes
every malformed constructor before the Pauli-X comparison is used. -/
theorem hiding_first_accepts [Finite A] [Finite F] [Finite PauliAnswer]
    (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (a b : ParsedAnswer (ι → F) A PauliAnswer)
    (hab : TypedPredicate.check L X Z projectPauli D DP (.inl X)
      (.inr (.hide k, w)) a b = true) :
    Option.map (Honest.firstHideAnswer (L w)) (pauliProjection projectPauli a) =
      hidingCoarse (L w) 0 b := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype F := Fintype.ofFinite F
  let : Fintype PauliAnswer := Fintype.ofFinite PauliAnswer
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP hab
  cases a <;> cases b <;> simp only [TypedPredicate.fits, Bool.false_eq_true, and_false,
    false_and] at hf
  rename_i a y yp x
  have hc := TypedPredicate.check_hiding_pauli L X Z projectPauli D DP w k hk hab
  rw [pauliProjection, Option.map_some, hidingCoarse_zero_hide]
  exact congrArg some (Prod.ext rfl (Prod.ext hc.1.symm hc.2))

omit [Algebra (ZMod 2) F] in
/-- Actual game failure controls the first hiding coarse family against the
tested coarse Pauli-X family, on either player's full local carrier. -/
theorem hiding_first_agreement_estimate
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (qX : κ → ZMod 2) (hqX : ∀ z, (P X).eval z = qX) :
    (∑ z, Ψ.xSqNorm
      (((MA (.inl X, qX)).map (fun a =>
        Option.map (Honest.firstHideAnswer (L w)) (pauliProjection projectPauli a))).op z)
      (((MB (QuestionType.hide w k, 0)).map (hidingCoarse (L w) 0)).op z)) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hℓ : 0 < ℓ := by simpa only [hk] using k.isLt
  have heq : k = ⟨0, hℓ⟩ := Fin.ext hk
  have hedge : TypeGraph.Adj E X Z (.inl X) (.inr (.hide k, w)) := by
    subst k
    exact TypeGraph.adj_pauliX_hide_first E X Z hℓ w
  exact pauli_aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail X qX hqX (.hide k) w hedge
    (fun a => Option.map (Honest.firstHideAnswer (L w)) (pauliProjection projectPauli a))
    (hidingCoarse (L w) 0)
    (hiding_first_accepts L X Z projectPauli D (fun p r => DP p r qX 0) w k hk)

end MIPRE.Introspection.TypedEstimates

end
