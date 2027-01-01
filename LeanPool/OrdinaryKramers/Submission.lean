/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import LeanPool.OrdinaryKramers.NativeJoint
meta import LeanPoolLinters.Challenge

/-! # Ordinary Kramers ground-space identification:
finite native measurements and a matching width-five obstruction. -/
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate ComplexOrder
open C110.SingleStrength C110.SingleStrength.PrivatePreflight

challenge_pair

public theorem problem_uniform_ordinary :
  ∀ (k : ℕ),
  ∃ select : Selector k, ∃ decode : Decoder k,
    ∀ (p : Type*) [Fintype p] [DecidableEq p] [Nonempty p] (S : NativeMenu k p)
      (δ : ℝ) (_ : 0<δ) (_ : 0<EdgeCount k) (η β : ℝ) (_ : 0≤η) (_ : 0≤β)
      (_ : η≤S.Δ*(S.ordinaryResourceTarget δ)^2/18) (_ : β≤S.ordinaryResourceTarget δ/3),
      ∃ T : NativeMenu k p, T.H=S.H ∧ T.Q=S.Q ∧ T.U=S.U ∧ T.r=S.r ∧
        T.rho=S.rho ∧ T.Δ=S.Δ ∧
        T.h=C110.Resources.ordinaryStrength S.Δ (S.ordinaryResourceTarget δ) ∧
        T.η=η ∧ T.β=β ∧ 0<T.h ∧ T.h≤T.Δ/4 ∧ Nonempty T.BaseTranscript ∧
        (∀ R : T.BaseTranscript, ObservedGuarantee select decode R δ) :=
  C110.SingleStrength.PrivatePreflight.uniform_ordinary_raw_protocol

public theorem problem_two_setting :
  ∀ {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    (H : Pair → Matrix p p ℂ) (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hHherm : ∀ i, (H i).IsHermitian)
    (_ : ∀ i, (Q i)ᴴ * Q i = 1) (_ : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (_ : Uᴴ * U = 1) (_ : U * Uᴴ = 1)
    (ρ r Δ δ η β y : ℝ) (_ : 0 < ρ) (_ : ρ ≤ r ∧ r ≤ 1)
    (_ : (Q 0)ᴴ * Q 1 = (r : ℂ) • U)
    (_ : 0 < Δ) (_ : 0 < δ)
    (_ : ∀ i, (H i - Δ • (1-Q i * (Q i)ᴴ)).PosSemidef)
    (_ : 0 ≤ η ∧ η ≤ Δ * (pairTarget δ)^2/18)
    (_ : 0 ≤ β ∧ β ≤ pairTarget δ/3)
    (_ : |y - minimum (physicalOperator H pairController (pairStrength Δ δ))
      (physicalOperator_hermitian H pairController (pairStrength Δ δ)
        hHherm pairController_symmetric)| ≤ η + pairStrength Δ δ * β),
  let rhat := decodedRadius ρ (pairStrength Δ δ) y;
    (∀ i, (pairProjector rhat i).IsHermitian ∧ IsIdempotentElem (pairProjector rhat i) ∧
      (pairProjector rhat i).rank = 2) ∧
    ∃ J : Matrix PairAmbient p ℂ,
      (∀ x : EuclideanSpace ℂ p, x ∈ (pairBundle Q).toEuclideanLin.range →
        ‖J.toEuclideanLin x‖ = ‖x‖) ∧
      ∀ i, ‖pairProjector rhat i - J * (Q i * (Q i)ᴴ) * Jᴴ‖ ≤ δ :=
  C110.SingleStrength.two_label_achieves_requested_accuracy

public theorem problem_static_width_five :
  ∀ {n : ℕ} (_ : n ≤ 5)
    (ℓ : Fin n → C110.MatchingFixture.Label) (K : Matrix (Fin n) (Fin n) ℂ)
    (h : ℝ) (offset : Fin n → ℝ),
  (C110.MatchingFixture.actualMeasurement true ℓ
    ((h : ℂ) • K + Matrix.diagonal (fun i => (offset i : ℂ)))).charpoly =
    (C110.MatchingFixture.actualMeasurement false ℓ
      ((h : ℂ) • K + Matrix.diagonal (fun i => (offset i : ℂ)))).charpoly :=
  C110.MatchingFixture.actual_width_five_static_spectra

public theorem problem_adaptive_width_five :
  ∀ (next : List (Polynomial ℂ) → C110.MatchingFixture.Query5) (n : ℕ),
  C110.MatchingFixture.adaptiveTranscript next true n =
    C110.MatchingFixture.adaptiveTranscript next false n :=
  C110.MatchingFixture.adaptive_transcript_unchanged

public theorem problem_error_floor :
  ∀ {e dp dm : Type*}
    [Fintype e] [DecidableEq e] [Fintype dp] [DecidableEq dp] [Fintype dm] [DecidableEq dm]
    (next : List (Polynomial ℂ) → C110.MatchingFixture.Query5) (count : ℕ)
    (estimate : List (Polynomial ℂ) → C110.MatchingFixture.Label →
      Matrix e C110.MatchingFixture.Spin ℂ)
    (_ : ∀ t i, (estimate t i)ᴴ * estimate t i = 1)
    (P₁ : Matrix dp C110.MatchingFixture.Ambient ℂ) (P₂ : Matrix dm C110.MatchingFixture.Ambient ℂ)
    (J₁ : Matrix dp e ℂ) (J₂ : Matrix dm e ℂ)
    (_ : P₁ᴴ * P₁ = 1) (_ : P₂ᴴ * P₂ = 1)
    (_ : J₁ᴴ * J₁ = 1) (_ : J₂ᴴ * J₂ = 1)
    (ε : ℝ) (_ : 0 ≤ ε)
    (_ : ∀ i, ‖C110.MatchingFixture.frameProjector (P₁ * C110.MatchingFixture.frame true i) -
      C110.MatchingFixture.frameProjector
        (J₁ * estimate (C110.MatchingFixture.adaptiveTranscript next true count) i)‖ ≤ ε)
    (_ : ∀ i, ‖C110.MatchingFixture.frameProjector (P₂ * C110.MatchingFixture.frame false i) -
      C110.MatchingFixture.frameProjector
        (J₂ * estimate (C110.MatchingFixture.adaptiveTranscript next false count) i)‖ ≤ ε),
  (1 / 1572864 : ℝ) ≤ ε :=
  C110.MatchingFixture.no_adaptive_width_five_uniform_accuracy
