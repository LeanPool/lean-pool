/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices
meta import LeanPoolLinters.Challenge

/-! # Shortest two-edge switches, prescribed lengths and greedy scheduling of minimum signed sums -/

open TraceCounter

challenge_pair

public theorem sharp :
    (¬ GainClaim 4) ∧ (∀ n, n < 4 → GainClaim n) ∧
    (¬ MinimumClaim 5) ∧ (∀ n, n < 5 → MinimumClaim n) :=
  TraceCounter.sharp

public theorem correctedGain :
    ∀ {n : Nat} {G G' H : Graph n} {P : List (Walk n)}
      {a b c d : Fin n} {p : Nat}
      (_h : Instance G G' H a b c d) (_col : RedWhite G H a b c d)
      (_m : Maximum G H p) (_hp : Partition G' H P)
      (_t : Together P (edge a c) (edge b d)),
    P.length ≤ p :=
  TraceCounter.correctedGain

public theorem lemmaEightSharp : (¬ ExactLengthClaim 5) ∧ ∀ n, n < 5 → ExactLengthClaim n :=
  TraceCounter.lemmaEightSharp

public theorem partitionRounded :
    ∀ {n : Nat} {G H : Graph n} {p : Nat} {P : List (Walk n)}
      (_sg : Simple G) (_sh : Simple H) (_hd : SameDegrees G H)
      (_hp : Partition G H P) (_m : Maximum G H p),
    ∃ k, Reaches G H k ∧ k + P.length + (p - P.length) % 2 = half G H :=
  TraceCounter.partitionRounded

public theorem liftOptimum :
    ∀ {n : Nat} {G X H : Graph n} {a b c d : Fin n}
      {P : List (Walk n)}
      (_h : Instance G X H a b c d) (_first : FirstStep G X H)
      (_m : Maximum X H P.length) (_t : Partition X H P),
    ∃ R Q, P.Perm (R ++ Q) ∧ Replacement G X H R Q :=
  TraceCounter.liftOptimum

public theorem replacementIff :
    ∀ {n : Nat} {G X H : Graph n} {a b c d : Fin n}
      (_h : Instance G X H a b c d),
    FirstStep G X H ↔ ∃ R Q, Replacement G X H R Q :=
  TraceCounter.replacementIff

public theorem shortestChoices :
    ∀ {n : Nat} {G H : Graph n} {L : List (Move n)} {p : Nat}
      (_sg : Simple G) (_sh : Simple H) (_hd : SameDegrees G H)
      (_m : Maximum G H p) (_s : Represents G H L) (_u : SignedMinimum G H L.length),
    Greedy H G L ∧ p ≤ ready G L ∧ 4 * ready G L ≤ 3 * L.length + p ∧
    ∀ K, Representatives G L K → ready G L ≤ K.length + (L.length - p) / 4 :=
  TraceCounter.shortestChoices

public theorem minSupport :
    ∀ {n : Nat} {G H E : Graph n} {L : List (Move n)} {p : Nat}
      (_sg : Simple G) (_sh : Simple H) (_hd : SameDegrees G H)
      (_m : Maximum G H p) (_s : Represents G H L) (_u : SignedMinimum G H L.length)
      (_c : Covers G L E),
    5*p ≤ E.length + L.length :=
  TraceCounter.minSupport

public theorem supportShape :
    ∀ {n : Nat} {G E : Graph n} {L : List (Move n)}
      (_h : ExactCover G L E) (_pos : 0 < ready G L),
    4 ≤ E.length ∧ E.length ≠ 5 :=
  TraceCounter.ExactCover.shape
