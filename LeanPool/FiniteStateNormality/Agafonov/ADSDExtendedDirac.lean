/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDExtendedExponentSets

/-!
# The constant stream of a point-mass law

For a point-mass letter distribution and the constant stream supported by
its atom, fairness forces every gambler's payoff factor on the observed
letter to be one. Thus every prefix has word mass and capital equal to one,
and every extended-real gale value is one at every exponent. Neither success
notion can hold. The exponent sets are empty and their ENNReal infima are
top.

The empty-set statement is specific to the constant stream at the atom.
It is not asserted for arbitrary streams under a point-mass law: a stream
that visits a null letter has the distinct boundary behavior treated by the
null-letter construction.

Reference: Huang, Lutz, Mayordomo and Stull, *Asymptotic Divergences and
Strong Dichotomy*, IEEE Transactions on Information Theory (2021),
Section IV and the extended-real boundary convention.
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators ENNReal

noncomputable section

/-- Under a point-mass law, fairness forces the multiplier on the atom
to equal one at every state. The other coordinates contribute zero to the
fairness sum. This is the key observation for the constant-stream case
in Section IV of Huang–Lutz–Mayordomo–Stull, *Asymptotic Divergences and
Strong Dichotomy*. -/
private theorem factor_eq_one_of_dirac
    {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (a : Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c, c ≠ a → α.prob c = 0)
    (q : Q) :
    G.factor q a = 1 := by
  classical
  have hsum :
      (∑ c : Fin b, α.prob c * G.factor q c) =
        α.prob a * G.factor q a := by
    calc
      _ = ∑ c : Fin b,
          if c = a then α.prob c * G.factor q c else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hca : c = a
        · simp [hca]
        · simp [hca, hzero c hca]
      _ = α.prob a * G.factor q a := by simp
  calc
    G.factor q a = α.prob a * G.factor q a := by rw [ha]; simp
    _ = ∑ c : Fin b, α.prob c * G.factor q c := hsum.symm
    _ = 1 := G.fair q

/-- A word consisting entirely of the atom has capital one, regardless
of the gambler's state. -/
private theorem capital_eq_one_of_letters_eq
    {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (a : Fin b)
    (hfactor : ∀ q, G.factor q a = 1) :
    ∀ q (w : List (Fin b)), (∀ c ∈ w, c = a) →
      G.capital q w = 1 := by
  intro q w
  induction w generalizing q with
  | nil =>
      intro _
      simp [WeightedGambler.capital]
  | cons c w ih =>
      intro hw
      have hc : c = a := hw c (by simp)
      have htail : ∀ d ∈ w, d = a := by
        intro d hd
        exact hw d (by simp [hd])
      subst c
      change G.factor q a * G.capital (G.step q a) w = 1
      rw [hfactor q]
      rw [one_mul]
      exact ih (G.step q a) htail

/-- A word consisting entirely of the atom has reference mass one. -/
private theorem wordMass_eq_one_of_letters_eq
    {b : ℕ} (α : LetterDistribution b) (a : Fin b)
    (ha : α.prob a = 1) :
    ∀ w : List (Fin b), (∀ c ∈ w, c = a) →
      α.wordMass w = 1 := by
  intro w
  induction w with
  | nil =>
      intro _
      simp
  | cons c w ih =>
      intro hw
      have hc : c = a := hw c (by simp)
      have htail : ∀ d ∈ w, d = a := by
        intro d hd
        exact hw d (by simp [hd])
      subst c
      rw [LetterDistribution.wordMass_cons, ha, ih htail]
      norm_num

/-- Every letter in a constant prefix is the constant letter. -/
private theorem prefix_letters_eq (a : Fin b) (n : ℕ) :
    ∀ c ∈ prefixList (fun _ : ℕ => a) n, c = a := by
  intro c hc
  change c ∈ List.ofFn (fun _ : Fin n => a) at hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  rfl

/-- For a point-mass law, every gambler's extended gale on the constant
stream at the atom is identically one, at every exponent and prefix. -/
private theorem extendedGaleValue_eq_one_of_dirac_constant
    {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (a : Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c, c ≠ a → α.prob c = 0)
    (s : ℝ) (n : ℕ) :
    G.extendedGaleValue s G.start (prefixList (fun _ : ℕ => a) n) = 1 := by
  have hfactor : ∀ q, G.factor q a = 1 := by
    intro q
    exact factor_eq_one_of_dirac G a ha hzero q
  have hletters : ∀ c ∈ prefixList (fun _ : ℕ => a) n, c = a :=
    prefix_letters_eq a n
  have hcapital :
      G.capital G.start (prefixList (fun _ : ℕ => a) n) = 1 :=
    capital_eq_one_of_letters_eq G a hfactor G.start
      (prefixList (fun _ : ℕ => a) n) hletters
  have hmass :
      α.wordMass (prefixList (fun _ : ℕ => a) n) = 1 :=
    wordMass_eq_one_of_letters_eq α a ha
      (prefixList (fun _ : ℕ => a) n) hletters
  simp [WeightedGambler.extendedGaleValue, hmass, hcapital]

/-- No gambler can succeed on the constant stream at the atom: the
extended gale is identically one, so the threshold one is never exceeded. -/
private theorem not_extended_success_of_dirac_constant
    {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (a : Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c, c ≠ a → α.prob c = 0)
    (s : ℝ) :
    ¬ G.ExtendedGaleSucceeds s (fun _ : ℕ => a) := by
  intro h
  obtain ⟨n, _, hvalue⟩ := h (1 : NNReal) 0
  rw [extendedGaleValue_eq_one_of_dirac_constant G a ha hzero s n] at hvalue
  simp at hvalue

/-- Strong success is also impossible on the constant stream at the
atom, since strong extended-real success implies ordinary success. -/
private theorem not_extended_strong_success_of_dirac_constant
    {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (a : Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c, c ≠ a → α.prob c = 0)
    (s : ℝ) :
    ¬ G.ExtendedGaleSucceedsStrongly s (fun _ : ℕ => a) := by
  intro h
  exact not_extended_success_of_dirac_constant G a ha hzero s
    (WeightedGambler.ExtendedGaleSucceedsStrongly.succeeds h)

/-- For a point-mass law, the two extended finite-state exponent sets
are empty on the constant stream at its atom. The hypotheses are stated
in the precise form of the point-mass design: the atom has probability
one and every other letter has probability zero. This conclusion is
only for the constant supported stream, not for arbitrary streams under
the same law. Huang–Lutz–Mayordomo–Stull, Section IV. -/
theorem extendedFiniteStateSuccessExponents_eq_empty_of_dirac_constant
    {b : ℕ} (α : LetterDistribution b) (a : Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c, c ≠ a → α.prob c = 0) :
    extendedFiniteStateSuccessExponents α (fun _ : ℕ => a) = ∅ ∧
    extendedFiniteStateStrongSuccessExponents α (fun _ : ℕ => a) = ∅ := by
  constructor
  · ext s
    constructor
    · rintro ⟨_, _, _, G, _, hsuccess⟩
      exact (not_extended_success_of_dirac_constant G a ha hzero s) hsuccess
    · intro hs
      cases hs
  · ext s
    constructor
    · rintro ⟨_, _, _, G, _, hsuccess⟩
      exact (not_extended_strong_success_of_dirac_constant G a ha hzero s)
        hsuccess
    · intro hs
      cases hs

/-- The two extended finite-state dimensions of the constant stream at
the atom of a point-mass law are both top. This follows from the empty
exponent sets and the complete-lattice convention that the infimum of
the empty set is top in ENNReal. Huang–Lutz–Mayordomo–Stull, Section IV
and the extended-real boundary convention.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (corrected). -/
theorem extendedFiniteStateDimensions_eq_top_of_dirac_constant
    {b : ℕ} (α : LetterDistribution b) (a : Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c, c ≠ a → α.prob c = 0) :
    extendedFiniteStateDimension α (fun _ : ℕ => a) = ⊤ ∧
    extendedFiniteStateStrongDimension α (fun _ : ℕ => a) = ⊤ := by
  obtain ⟨hordinary, hstrong⟩ :=
    extendedFiniteStateSuccessExponents_eq_empty_of_dirac_constant
      α a ha hzero
  constructor
  · simp [extendedFiniteStateDimension, hordinary]
  · simp [extendedFiniteStateStrongDimension, hstrong]

end
end Agafonov
