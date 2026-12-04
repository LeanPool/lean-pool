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
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.TypedQuotientPredicate
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.TypedEstimates
public import LeanPool.AldousLyons.MIPRE.Foundations.GameTransportByQuestion
public import LeanPool.AldousLyons.MIPRE.Foundations.GameDouble

/-! # Finite-game transport for quotient hiding checks

The question law is unchanged. Decoding dual answer coordinates gives a
legacy strategy with at least the original value, on the same registers and
state and with every Pauli-question effect unchanged. In the other direction,
copying a legacy strategy preserves perfect PCC completeness and its dimension.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): decoding is question-dependent
answer merging of a projective strategy in any model (`ProjStrat.mergeAnswersByQuestion`), so the
decoded strategy lives in the same model by its type, and the statements about its state and
dimensions have no counterpart. The value comparison `quantumValue_eq` is the tensor-product
instance.
-/

@[expose] public section

noncomputable section
namespace MIPRE.Introspection.AuxiliaryQuotient

open scoped MatrixOrder

variable {PauliType PauliAnswer F κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Fintype κ] [DecidableEq κ] [Fintype A]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
  (E : PauliType → PauliType → Bool) (X Z : PauliType)
  (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F (ι) ℓ)
  (project : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
    PauliAnswer → PauliAnswer → Bool)

/-- The complete quotient predicate at actual raw typed questions. -/
def questionCheck (q r : CL.Detyping.Question (QuestionType PauliType ℓ) κ) :
    ParsedAnswer (ι → F) A PauliAnswer → ParsedAnswer (ι → F) A PauliAnswer → Bool :=
  check L X Z project D (fun p s => DP p s q.2 r.2) q.1 r.1

/-- The quotient game retains the full legacy question-pair law. -/
def game : Game (CL.Detyping.Question (QuestionType PauliType ℓ) κ)
    (CL.Detyping.Question (QuestionType PauliType ℓ) κ)
    (ParsedAnswer (ι → F) A PauliAnswer) (ParsedAnswer (ι → F) A PauliAnswer) :=
  TypedPresentation.game E X Z ℓ P (questionCheck X Z L project D DP)

omit [DecidableEq F] in
/-- Legacy acceptance implies quotient acceptance on every raw tuple. -/
theorem game_accepts_of_legacy (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (q r : CL.Detyping.Question (QuestionType PauliType ℓ) κ)
    (a b : ParsedAnswer (ι → F) A PauliAnswer)
    (h : (TypedEstimates.parsedGame E X Z P L project D DP).D q r a b = true) :
    (game E X Z P L project D DP).D q r a b = true :=
  check_of_legacy L X Z project D hL _ q.1 r.1 a b h

section Model

variable [DecidableEq A] [DecidableEq PauliAnswer]

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {Ψ : BipartiteModel 𝒞 𝒜 ℬ}

/-- Decode auxiliary answers according to their question's side. -/
abbrev decodedStrategy (S : Ψ.ProjStrat (game E X Z P L project D DP)) :
    Ψ.ProjStrat (TypedEstimates.parsedGame E X Z P L project D DP) :=
  S.mergeAnswersByQuestion _ (fun q => decodeAnswer L q.1) (fun q => decodeAnswer L q.1)

/-- Deterministic answer decoding does not decrease the winning probability. -/
theorem value_le_decodedStrategy (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (S : Ψ.ProjStrat (game E X Z P L project D DP)) :
    S.value ≤ (decodedStrategy E X Z P L project D DP S).value := by
  apply S.value_le_mergeAnswersByQuestion
    (TypedEstimates.parsedGame E X Z P L project D DP)
    (fun q => decodeAnswer L q.1) (fun q => decodeAnswer L q.1) (fun _ _ => rfl)
  intro q r a b h
  exact check_sound L X Z project D hL _ q.1 r.1 a b h

/-- Any failure bound for the quotient strategy also bounds its legacy decoding. -/
theorem decodedStrategy_failure_le (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (S : Ψ.ProjStrat (game E X Z P L project D DP))
    {ε : ℝ} (hS : 1 - S.value ≤ ε) :
    1 - (decodedStrategy E X Z P L project D DP S).value ≤ ε := by
  exact (sub_le_sub_left (value_le_decodedStrategy E X Z P L project D DP hL S) 1).trans hS

/-- Every Alice effect at every Pauli question is unchanged. -/
theorem decodedStrategy_pauli_A (S : Ψ.ProjStrat (game E X Z P L project D DP))
    (p : PauliType) (x : κ → ZMod 2) (a : ParsedAnswer (ι → F) A PauliAnswer) :
    ((decodedStrategy E X Z P L project D DP S).PA (.inl p, x)).op a =
      (S.PA (.inl p, x)).op a := by
  exact S.mergeByQuestionPAEq_op _ _ _ _ _ (fun _ => rfl)

/-- Every Bob effect at every Pauli question is unchanged. -/
theorem decodedStrategy_pauli_B (S : Ψ.ProjStrat (game E X Z P L project D DP))
    (p : PauliType) (x : κ → ZMod 2) (a : ParsedAnswer (ι → F) A PauliAnswer) :
    ((decodedStrategy E X Z P L project D DP S).PB (.inl p, x)).op a =
      (S.PB (.inl p, x)).op a := by
  exact S.mergeByQuestionPBEq_op _ _ _ _ _ (fun _ => rfl)

end Model

variable [DecidableEq A] [DecidableEq PauliAnswer]

/-- Copy the honest synchronous data to the doubled quotient game. -/
abbrev copiedPCC (S : SyncStrategy (TypedEstimates.parsedGame E X Z P L project D DP).doubled) :
    SyncStrategy (game E X Z P L project D DP).doubled := S.copy _

/-- Copying an honest strategy keeps its PCC property. -/
theorem copiedPCC_isPCC
    (S : SyncStrategy (TypedEstimates.parsedGame E X Z P L project D DP).doubled)
    (hS : S.IsPCC) : (copiedPCC E X Z P L project D DP S).IsPCC :=
  SyncStrategy.isPCC_copy hS _ (fun _ _ => rfl)

/-- Every perfect legacy PCC strategy remains perfect in the quotient game. -/
theorem copiedPCC_value_eq_one (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (S : SyncStrategy (TypedEstimates.parsedGame E X Z P L project D DP).doubled)
    (hS : S.value = 1) : (copiedPCC E X Z P L project D DP S).value = 1 := by
  apply S.copy_value_eq_one (game E X Z P L project D DP).doubled (fun _ _ => rfl) _ hS
  intro q r a b h
  simp only [Game.doubled_D] at h ⊢
  split_ifs at h ⊢ with ht
  · exact game_accepts_of_legacy E X Z P L project D DP hL q.2 r.2 a b h

end MIPRE.Introspection.AuxiliaryQuotient

end
