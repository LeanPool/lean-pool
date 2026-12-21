/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.TypicalMassTransfer
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.OffsetBlockConcentration
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ConditionalBlockRounding
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockLabelRealization
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.PaintingParameters

/-!
# Selected-block assignment data

This module combines typical-support transfer, concentrated macroblock offsets,
support-preserving conditional rounding, and finite fiber realization.  It is
the selected-block assignment step in Kamae (1973), Theorem 3, p. 139, finite
painting lemmas 6–12.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- The offsets and typical first-coordinate labels chosen for one finite
painting stage, together with the resulting selected pair-law estimate.  This
packages Kamae (1973), Theorem 3, p. 139, finite painting lemmas 6–12. -/
structure StageAssignmentData {b : ℕ}
    (P : LetterDistribution b) (t : ℕ → Bool)
    (μ : BlockFamily Bool) (ν : BlockFamily (Fin b × Bool))
    (a T R : ℕ) (β : ℝ) (param : PaintingParameters P R β) where
  /-- Number of complete macroblocks in the finite stage. -/
  macroblocks : ℕ
  macroblocks_eq : macroblocks = T / param.macroLength
  /-- Alignment offset chosen in each macroblock. -/
  offsets : Fin macroblocks → Fin param.blockLength
  /-- Letters assigned to each cell of each selected block. -/
  labels :
    SelectedBlock macroblocks param.blocksPerMacro →
      Fin param.blockLength → Fin b
  labels_typical :
    ∀ j, IsTypicalWord P param.blockLength R β (labels j)
  selected_pair_close :
    finiteLOne
        (selectedPairLaw t a param.blockLength param.blocksPerMacro
          macroblocks offsets labels)
        (ν.law param.blockLength) ≤
      9 * β

/-- Internal block frequencies are nonnegative.  This elementary bound is used
when choosing the correction word in the typical-support step of Kamae (1973),
Theorem 3, p. 139, finite painting lemma 6. -/
private theorem internalFrequency_nonneg {b L r : ℕ}
    (u : Fin L → Fin b) (w : Fin r → Fin b) :
    0 ≤ internalFrequency u w := by
  unfold internalFrequency
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A positive-length internal frequency is at most one.  This is the trivial
large-tolerance bound used in Kamae (1973), Theorem 3, p. 139, finite painting
lemma 6. -/
private theorem internalFrequency_le_one {b L r : ℕ}
    (u : Fin L → Fin b) (w : Fin r → Fin b)
    (hL : 0 < L) (hr : 1 ≤ r) :
    internalFrequency u w ≤ 1 := by
  have hcountNat : internalOccurrenceCount u w ≤ L := by
    exact (internalOccurrenceCount_le u w).trans (by omega)
  have hcountReal :
      (internalOccurrenceCount u w : ℝ) ≤ (L : ℝ) :=
    Nat.cast_le.mpr hcountNat
  unfold internalFrequency
  apply (div_le_iff₀ (Nat.cast_pos.mpr hL)).2
  simpa using hcountReal

/-- Every positive tolerance admits a correction word satisfying all selected
typicality constraints.  For tolerances below one this follows from positive
typical mass; for larger tolerances the elementary unit bounds suffice.  This
is the correction-word choice in Kamae (1973), Theorem 3, p. 139, finite
painting lemma 6. -/
private theorem exists_typicalCorrectionWord {b R : ℕ}
    (P : LetterDistribution b) {β : ℝ} (_hβ : 0 < β)
    (param : PaintingParameters P R β) :
    ∃ u : Fin param.blockLength → Fin b,
      IsTypicalWord P param.blockLength R β u := by
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  by_cases hβone : β < 1
  · have hmass :
        0 < typicalWordMass P param.blockLength R β :=
      lt_of_lt_of_le (sub_pos.mpr hβone) param.typical_mass
    exact exists_typicalWord P β hmass
  · have hlarge : (1 : ℝ) ≤ β := le_of_not_gt hβone
    let u : Fin param.blockLength → Fin b :=
      fun _ => P.positiveLetter
    refine ⟨u, ?_⟩
    intro r hr _hrR w
    have hfreqNonneg : 0 ≤ internalFrequency u w :=
      internalFrequency_nonneg u w
    have hfreqLe : internalFrequency u w ≤ 1 :=
      internalFrequency_le_one u w hL hr
    have hmassNonneg : 0 ≤ P.wordMass (List.ofFn w) :=
      P.wordMass_nonneg _
    have hmassLe : P.wordMass (List.ofFn w) ≤ 1 :=
      P.wordMass_le_one _
    have habs :
        |internalFrequency u w - P.wordMass (List.ofFn w)| ≤ (1 : ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith
    exact habs.trans hlarge

/-- The mass of an event and its complement partition a normalized finite
array.  This is the finite partition identity behind the support transfer in
Kamae (1973), Theorem 3, p. 139, finite painting lemma 6. -/
private theorem complementMass_add_eventMass {Ω : Type*}
    [Fintype Ω] (p : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    (∑ ω ∈ (Finset.univ.filter fun ω => ¬ E ω), p ω) +
        finiteEventMass p E =
      ∑ ω, p ω := by
  classical
  have hfilter :
      (∑ ω ∈ (Finset.univ.filter fun ω => ¬ E ω), p ω) =
        ∑ ω, if ¬ E ω then p ω else 0 := by
    simpa only using
      (Finset.sum_filter
        (s := (Finset.univ : Finset Ω))
        (p := fun ω => ¬ E ω)
        (f := p))
  unfold finiteEventMass
  rw [hfilter]
  calc
    (∑ ω, if ¬ E ω then p ω else 0) +
        (∑ ω, if E ω then p ω else 0) =
      ∑ ω, ((if ¬ E ω then p ω else 0) +
        if E ω then p ω else 0) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ ω, p ω := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : E ω <;> simp [hω]

/-- The first marginal of a joining block law is the Bernoulli word law under
the stated joining hypothesis.  This is the first-marginal identity used in
Kamae (1973), Theorem 3, p. 139, finite painting lemma 6. -/
private theorem pairLaw_fst_eq_bernoulli {b L : ℕ}
    (P : LetterDistribution b)
    (ν : BlockFamily (Fin b × Bool))
    (hfst : ∀ n : ℕ,
      ν.fst n = fun w : Fin n → Fin b => ∏ i, P.prob (w i)) :
    finiteFstMarginal (ν.pairLaw L) = bernoulliWordLaw P L := by
  funext u
  calc
    finiteFstMarginal (ν.pairLaw L) u = ν.fst L u := rfl
    _ = ∏ i, P.prob (u i) := congrFun (hfst L) u
    _ = P.wordMass (List.ofFn u) := (P.wordMass_ofFn u).symm
    _ = bernoulliWordLaw P L u :=
      (bernoulliWordLaw_eq_wordMass P u).symm

/-- The second marginal of a joining block law is the prescribed binary block
law under the stated joining hypothesis.  This is the second-marginal identity
used in Kamae (1973), Theorem 3, p. 139, finite painting lemmas 6–11. -/
private theorem pairLaw_snd_eq {b L : ℕ}
    (μ : BlockFamily Bool) (ν : BlockFamily (Fin b × Bool))
    (hsnd : ∀ n : ℕ, ν.snd n = μ.law n) :
    finiteSndMarginal (ν.pairLaw L) = μ.law L := by
  funext v
  calc
    finiteSndMarginal (ν.pairLaw L) v = ν.snd L v := rfl
    _ = μ.law L v := congrFun (hsnd L) v

open Classical in
/-- The joining mass on atypical first-coordinate words is at most the
complement of their Bernoulli typical mass.  This is the quantitative input to
the transfer in Kamae (1973), Theorem 3, p. 139, finite painting lemma 6. -/
private theorem badFirstMass_pairLaw_le {b L R : ℕ}
    (P : LetterDistribution b)
    (ν : BlockFamily (Fin b × Bool))
    {β : ℝ}
    (hfst : ∀ n : ℕ,
      ν.fst n = fun w : Fin n → Fin b => ∏ i, P.prob (w i))
    (hmass : 1 - β ≤ typicalWordMass P L R β) :
    badFirstMass (ν.pairLaw L) (IsTypicalWord P L R β) ≤ β := by
  classical
  have hfirst :
      finiteFstMarginal (ν.pairLaw L) = bernoulliWordLaw P L :=
    pairLaw_fst_eq_bernoulli P ν hfst
  have hpartition :
      badFirstMass (ν.pairLaw L) (IsTypicalWord P L R β) +
          typicalWordMass P L R β = 1 := by
    unfold badFirstMass typicalWordMass
    rw [hfirst]
    calc
      (∑ u ∈ (Finset.univ.filter fun u : Fin L → Fin b =>
          ¬ IsTypicalWord P L R β u), bernoulliWordLaw P L u) +
          finiteEventMass (bernoulliWordLaw P L)
            (IsTypicalWord P L R β) =
        ∑ u, bernoulliWordLaw P L u :=
      complementMass_add_eventMass
        (bernoulliWordLaw P L) (IsTypicalWord P L R β)
      _ = 1 := bernoulliWordLaw_sum P L
  linarith

/-- The minimum number of macroblocks in valid painting parameters is positive.
This follows from the strict concentration budget in Kamae (1973), Theorem 3,
p. 139, finite painting lemma 9. -/
private theorem minMacroblocks_pos {b R : ℕ}
    {P : LetterDistribution b} {β : ℝ}
    (param : PaintingParameters P R β) :
    0 < param.minMacroblocks := by
  by_contra hpos
  have hzero : param.minMacroblocks = 0 :=
    Nat.eq_zero_of_not_pos hpos
  have hleft :
      0 < (2 : ℝ) ^ (3 * param.blockLength) :=
    pow_pos (by norm_num) _
  exact (not_lt_of_ge hleft.le)
    (by simpa [hzero] using param.concentration_budget)

/-- A finite subtype has the same cardinality as the corresponding filtered
universal finset.  This is the counting bridge used in Kamae (1973), Theorem 3,
p. 139, finite painting lemmas 11–12. -/
private theorem card_subtype_eq_filter {I : Type*}
    [Fintype I] (p : I → Prop) [DecidablePred p] :
    Fintype.card {i : I // p i} =
      ((Finset.univ : Finset I).filter p).card := by
  simpa only using (Fintype.card_subtype p)

/-- The cardinalities of all fibers of a map sum to the cardinality of its
finite domain.  This is the fiber-count conservation used in Kamae (1973),
Theorem 3, p. 139, finite painting lemmas 11–12. -/
private theorem sum_fiber_card {I V : Type*}
    [Fintype I] [Fintype V] [DecidableEq V]
    (f : I → V) :
    ∑ v : V, Fintype.card {i : I // f i = v} = Fintype.card I := by
  classical
  let e : (Σ v : V, {i : I // f i = v}) ≃ I := {
    toFun := fun z => z.2.val
    invFun := fun i => ⟨f i, ⟨i, rfl⟩⟩
    left_inv := by
      intro z
      rcases z with ⟨v, ⟨i, hi⟩⟩
      subst v
      rfl
    right_inv := by
      intro i
      rfl }
  calc
    (∑ v : V, Fintype.card {i : I // f i = v}) =
        Fintype.card (Σ v : V, {i : I // f i = v}) := by
      rw [Fintype.card_sigma]
    _ = Fintype.card I := Fintype.card_congr e

/-- The selected-block carrier has one slot among `Q - 1` for each of `H`
macroblocks.  This is the selected-block count in Kamae (1973), Theorem 3,
p. 139, finite painting lemma 8. -/
private theorem selectedBlock_card (H Q : ℕ) :
    Fintype.card (SelectedBlock H Q) = H * (Q - 1) := by
  let e : SelectedBlock H Q ≃ Fin H × Fin (Q - 1) := {
    toFun := fun j => (j.macroIdx, j.slot)
    invFun := fun z => ⟨z.1, z.2⟩
    left_inv := by
      intro j
      cases j
      rfl
    right_inv := by
      intro z
      cases z
      rfl }
  calc
    Fintype.card (SelectedBlock H Q) =
        Fintype.card (Fin H × Fin (Q - 1)) :=
      Fintype.card_congr e
    _ = H * (Q - 1) := by simp

/-- Every coordinate of the selected empirical second law is nonnegative.  This
is the positivity input to conditional mixing in Kamae (1973), Theorem 3,
p. 139, finite painting lemma 11. -/
private theorem selectedSecondLaw_nonneg {B : Type*}
 [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L)
    (v : Fin L → B) :
    0 ≤ selectedSecondLaw t a L Q H offset v := by
  unfold selectedSecondLaw
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The selected empirical mass of a word is its exact fiber cardinality divided
by the selected-block cardinality.  This is the counting identity in Kamae
(1973), Theorem 3, p. 139, finite painting lemmas 8 and 12. -/
private theorem selectedSecondLaw_eq_fiberRatio {B : Type*}
 [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L)
    (v : Fin L → B) :
    selectedSecondLaw t a L Q H offset v =
      (Fintype.card {j : SelectedBlock H Q //
        blockAt t (selectedBlockStart a L Q offset j) L = v} : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ) := by
  classical
  unfold selectedSecondLaw
  rw [card_subtype_eq_filter]

/-- The parameter concentration budget remains valid after increasing the
number of macroblocks.  This is the monotonicity used in Kamae (1973),
Theorem 3, p. 139, finite painting lemmas 9–10. -/
private theorem concentrationBudgetForMacroblocks {b R : ℕ}
    {P : LetterDistribution b} {β : ℝ}
    (param : PaintingParameters P R β) {H : ℕ}
    (hmacroblocks : param.minMacroblocks ≤ H) :
    (Fintype.card Bool : ℝ) ^ param.blockLength *
        (Fintype.card Bool : ℝ) ^ (2 * param.blockLength) <
      4 * (H : ℝ) * β ^ 2 := by
  have hcast :
      (param.minMacroblocks : ℝ) ≤ (H : ℝ) :=
    Nat.cast_le.mpr hmacroblocks
  have hscale :
      4 * (param.minMacroblocks : ℝ) * β ^ 2 ≤
        4 * (H : ℝ) * β ^ 2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcast (by norm_num))
      (sq_nonneg β)
  calc
    (Fintype.card Bool : ℝ) ^ param.blockLength *
          (Fintype.card Bool : ℝ) ^ (2 * param.blockLength) =
        (2 : ℝ) ^ param.blockLength *
          (2 : ℝ) ^ (2 * param.blockLength) := by simp
    _ = (2 : ℝ) ^ (3 * param.blockLength) := by
      have hexp :
          param.blockLength + 2 * param.blockLength =
            3 * param.blockLength := by
        omega
      rw [← pow_add, hexp]
    _ < 4 * (param.minMacroblocks : ℝ) * β ^ 2 :=
      param.concentration_budget
    _ ≤ 4 * (H : ℝ) * β ^ 2 := hscale

/-- The normalized aggregate conditional-rounding error is bounded by the stage
tolerance once the actual macroblock count exceeds the prescribed minimum.
This is the rounding budget in Kamae (1973), Theorem 3, p. 139, finite painting
lemma 11. -/
private theorem roundingBudgetRatio {b R : ℕ}
    {P : LetterDistribution b} {β : ℝ}
    (param : PaintingParameters P R β) {H : ℕ}
    (hβ : 0 < β) (hmacroblocks : param.minMacroblocks ≤ H) :
    2 * (Fintype.card (Fin param.blockLength → Bool) : ℝ) *
        (Fintype.card (Fin param.blockLength → Fin b) : ℝ) /
        (Fintype.card
          (SelectedBlock H param.blocksPerMacro) : ℝ) ≤
      β := by
  have hH : 0 < H :=
    lt_of_lt_of_le (minMacroblocks_pos param) hmacroblocks
  have hslots : 0 < param.blocksPerMacro - 1 := by
    have h2 := param.two_le_blocksPerMacro
    omega
  have hboolCard :
      (Fintype.card (Fin param.blockLength → Bool) : ℝ) =
        (2 : ℝ) ^ param.blockLength := by
    simp
  have hwordCard :
      (Fintype.card (Fin param.blockLength → Fin b) : ℝ) =
        (b : ℝ) ^ param.blockLength := by
    simp
  have hselectedCard :
      (Fintype.card
        (SelectedBlock H param.blocksPerMacro) : ℝ) =
        (H : ℝ) * ((param.blocksPerMacro - 1 : ℕ) : ℝ) := by
    rw [selectedBlock_card, Nat.cast_mul]
  have hden :
      0 < (Fintype.card
        (SelectedBlock H param.blocksPerMacro) : ℝ) := by
    rw [hselectedCard]
    exact mul_pos (Nat.cast_pos.mpr hH) (Nat.cast_pos.mpr hslots)
  apply (div_le_iff₀ hden).2
  rw [hboolCard, hwordCard, hselectedCard]
  have hcast :
      (param.minMacroblocks : ℝ) ≤ (H : ℝ) :=
    Nat.cast_le.mpr hmacroblocks
  have hscale :
      β * (param.minMacroblocks : ℝ) *
          ((param.blocksPerMacro - 1 : ℕ) : ℝ) ≤
        β * (H : ℝ) *
          ((param.blocksPerMacro - 1 : ℕ) : ℝ) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcast hβ.le)
      (Nat.cast_nonneg _)
  calc
    2 * (2 : ℝ) ^ param.blockLength *
          (b : ℝ) ^ param.blockLength ≤
        β * (param.minMacroblocks : ℝ) *
          ((param.blocksPerMacro - 1 : ℕ) : ℝ) :=
      param.rounding_budget
    _ ≤ β * (H : ℝ) *
          ((param.blocksPerMacro - 1 : ℕ) : ℝ) := hscale
    _ = β * ((H : ℝ) *
          ((param.blocksPerMacro - 1 : ℕ) : ℝ)) := by
      ring

/-- Conditional rounding preserves the designated good support in every
observed second-coordinate fiber.  This is the support-preserving rounding
step in Kamae (1973), Theorem 3, p. 139, finite painting lemma 11. -/
private theorem conditionalRoundedCount_support {U V : Type*}
    [Fintype U] [DecidableEq U]
    (pi : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (good : U → Prop)
    (huZero : good uZero)
    (hsupport : ∀ u v, pi (u, v) ≠ 0 → good u)
    (observedCount : V → ℕ) :
    ∀ v u, ¬ good u →
      conditionalRoundedCount pi second uZero observedCount u v = 0 := by
  classical
  intro v u hu
  unfold conditionalRoundedCount
  exact roundedCount_support uZero (observedCount v)
    (conditionalFirstLaw pi second uZero v) good huZero
    (conditionalFirstLaw_support pi second uZero good huZero hsupport v)
    u hu

private theorem exists_stageLabels_close {b : ℕ}
    (t : ℕ → Bool) (a L Q H : ℕ) {β : ℝ}
    (μ : BlockFamily Bool) (ν : BlockFamily (Fin b × Bool))
    (offset : Fin H → Fin L)
    (good : (Fin L → Fin b) → Prop) (uZero : Fin L → Fin b) (huZeroGood : good uZero)
    (pi : ((Fin L → Fin b) × (Fin L → Bool)) → ℝ)
    (hpiNonneg : ∀ z, 0 ≤ pi z) (hpiSnd : finiteSndMarginal pi = μ.law L)
    (hpiSupport : ∀ u v, pi (u, v) ≠ 0 → good u)
    (htransfer : finiteLOne pi (ν.pairLaw L) ≤ 2 * β)
    (hselectedTarget : finiteLOne (selectedSecondLaw t a L Q H offset) (μ.law L) ≤ 6 * β)
    (hJ : 0 < Fintype.card (SelectedBlock H Q))
    (hroundBudget :
      2 * (Fintype.card (Fin L → Bool) : ℝ) * (Fintype.card (Fin L → Fin b) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ) ≤ β) :
    ∃ label : SelectedBlock H Q → Fin L → Fin b,
      (∀ j, good (label j)) ∧ finiteLOne (selectedPairLaw t a L Q H offset label) (ν.law L) ≤
        9 * β := by
  classical
  let J := Fintype.card (SelectedBlock H Q)
  let observed : SelectedBlock H Q → Fin L → Bool :=
    fun j => blockAt t (selectedBlockStart a L Q offset j) L
  let observedCount : (Fin L → Bool) → ℕ :=
    fun v => Fintype.card {j : SelectedBlock H Q // observed j = v}
  let count : (Fin L → Fin b) → (Fin L → Bool) → ℕ :=
    conditionalRoundedCount pi (μ.law L) uZero observedCount
  have hcountFiber (v : Fin L → Bool) :
      ∑ u, count u v =
        Fintype.card {j : SelectedBlock H Q // observed j = v} := by
    calc
      (∑ u, count u v) = observedCount v := by
        dsimp only [count]
        exact conditionalRoundedCount_sum
          pi (μ.law L) uZero observedCount hpiNonneg hpiSnd v
      _ = Fintype.card
          {j : SelectedBlock H Q // observed j = v} := rfl
  obtain ⟨label, hlabelCount⟩ :=
    exists_labeling_with_counts observed count hcountFiber
  have hcountTotal : ∑ v, observedCount v = J := by
    dsimp only [observedCount, J]
    exact sum_fiber_card observed
  have hselectedRatio (v : Fin L → Bool) :
      (observedCount v : ℝ) / (J : ℝ) =
        selectedSecondLaw t a L Q H offset v := by
    symm
    simpa only [observedCount, observed, J] using
      (selectedSecondLaw_eq_fiberRatio t a L Q H offset v)
  let roundedLaw :
      ((Fin L → Fin b) × (Fin L → Bool)) → ℝ :=
    conditionalRoundedLaw pi (μ.law L) uZero observedCount J
  let mixture :
      ((Fin L → Fin b) × (Fin L → Bool)) → ℝ :=
    fun z =>
      selectedSecondLaw t a L Q H offset z.2 *
        conditionalFirstLaw pi (μ.law L) uZero z.2 z.1
  have hroundRaw :
      finiteLOne roundedLaw
          (fun z : (Fin L → Fin b) × (Fin L → Bool) =>
            (observedCount z.2 : ℝ) / (J : ℝ) *
              conditionalFirstLaw pi (μ.law L) uZero z.2 z.1) <
        2 * (Fintype.card (Fin L → Bool) : ℝ) *
          (Fintype.card (Fin L → Fin b) : ℝ) / (J : ℝ) := by
    dsimp only [roundedLaw]
    exact conditionalRoundedLaw_lOne
      pi (μ.law L) uZero observedCount hJ hcountTotal
      hpiNonneg hpiSnd
  have hratioFunction :
      (fun z : (Fin L → Fin b) × (Fin L → Bool) =>
        (observedCount z.2 : ℝ) / (J : ℝ) *
          conditionalFirstLaw pi (μ.law L) uZero z.2 z.1) =
        mixture := by
    funext z
    dsimp only [mixture]
    rw [hselectedRatio z.2]
  have hroundMixture :
      finiteLOne roundedLaw mixture <
        2 * (Fintype.card (Fin L → Bool) : ℝ) *
          (Fintype.card (Fin L → Fin b) : ℝ) / (J : ℝ) := by
    rw [← hratioFunction]
    exact hroundRaw
  have hround : finiteLOne roundedLaw mixture ≤ β :=
    (le_of_lt hroundMixture).trans hroundBudget
  have hselectedNonneg :
      ∀ v : Fin L → Bool,
        0 ≤ selectedSecondLaw t a L Q H offset v := by
    intro v
    exact selectedSecondLaw_nonneg t a L Q H offset v
  have hmixtureIdentity :
      finiteLOne mixture pi =
        finiteLOne (selectedSecondLaw t a L Q H offset) (μ.law L) := by
    simpa only [mixture] using
      (conditionalMixture_lOne_eq
        pi (μ.law L) (selectedSecondLaw t a L Q H offset) uZero
        hpiNonneg hselectedNonneg hpiSnd)
  have hmixture : finiteLOne mixture pi ≤ 6 * β := by
    rw [hmixtureIdentity]
    exact hselectedTarget
  have hroundedPi : finiteLOne roundedLaw pi ≤ 7 * β := by
    calc
      finiteLOne roundedLaw pi ≤
          finiteLOne roundedLaw mixture + finiteLOne mixture pi :=
        finiteLOne_triangle _ _ _
      _ ≤ β + 6 * β := add_le_add hround hmixture
      _ = 7 * β := by ring
  have hroundedPair :
      finiteLOne roundedLaw (ν.pairLaw L) ≤ 9 * β := by
    calc
      finiteLOne roundedLaw (ν.pairLaw L) ≤
          finiteLOne roundedLaw pi + finiteLOne pi (ν.pairLaw L) :=
        finiteLOne_triangle _ _ _
      _ ≤ 7 * β + 2 * β := add_le_add hroundedPi htransfer
      _ = 9 * β := by ring
  have hcountSupport :
      ∀ v u, ¬ good u → count u v = 0 := by
    intro v u hu
    dsimp only [count]
    exact conditionalRoundedCount_support
      pi (μ.law L) uZero good huZeroGood hpiSupport observedCount
      v u hu
  have hlabelGood : ∀ j, good (label j) := by
    intro j
    by_contra hnotGood
    have hzero : count (label j) (observed j) = 0 :=
      hcountSupport (observed j) (label j) hnotGood
    let : Nonempty {i : SelectedBlock H Q //
        label i = label j ∧ observed i = observed j} :=
      ⟨⟨j, ⟨rfl, rfl⟩⟩⟩
    have hcard :
        Fintype.card {i : SelectedBlock H Q //
          label i = label j ∧ observed i = observed j} ≠ 0 :=
      Fintype.card_ne_zero
    apply hcard
    calc
      Fintype.card {i : SelectedBlock H Q //
          label i = label j ∧ observed i = observed j} =
        count (label j) (observed j) :=
      hlabelCount (label j) (observed j)
      _ = 0 := hzero
  have hfilterCount (u : Fin L → Fin b) (v : Fin L → Bool) :
      ((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
        label j = u ∧ observed j = v).card = count u v := by
    calc
      ((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
          label j = u ∧ observed j = v).card =
        Fintype.card {j : SelectedBlock H Q //
          label j = u ∧ observed j = v} :=
        (card_subtype_eq_filter
          (fun j : SelectedBlock H Q =>
            label j = u ∧ observed j = v)).symm
      _ = count u v := hlabelCount u v
  have hcoordinate :
      selectedCoordinateLaw t a L Q H offset label = roundedLaw := by
    funext z
    change
      ((((Finset.univ : Finset (SelectedBlock H Q)).filter
          (fun j => label j = z.1 ∧ observed j = z.2)).card : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) =
      ((count z.1 z.2 : ℝ) / (J : ℝ))
    rw [hfilterCount z.1 z.2]
  have hcoordinateClose :
      finiteLOne
          (selectedCoordinateLaw t a L Q H offset label)
          (ν.pairLaw L) ≤
        9 * β := by
    rw [hcoordinate]
    exact hroundedPair
  have hpairClose :
      finiteLOne
          (selectedPairLaw t a L Q H offset label)
          (ν.law L) ≤
        9 * β := by
    calc
      finiteLOne
          (selectedPairLaw t a L Q H offset label)
          (ν.law L) =
        finiteLOne
          (reindexLaw (wordPairEquiv L)
            (selectedCoordinateLaw t a L Q H offset label))
          (reindexLaw (wordPairEquiv L) (ν.pairLaw L)) := by
        unfold selectedPairLaw
        rw [reindex_pairLaw_eq_law]
      _ = finiteLOne
          (selectedCoordinateLaw t a L Q H offset label)
          (ν.pairLaw L) :=
        finiteLOne_reindex (wordPairEquiv L)
          (selectedCoordinateLaw t a L Q H offset label)
          (ν.pairLaw L)
      _ ≤ 9 * β := hcoordinateClose
  exact ⟨label, hlabelGood, hpairClose⟩

/-- For every admissible finite stage, there are macroblock offsets and typical
first-coordinate labels whose selected pair law is within `9β` of the target
joining block law.  This combines finite painting lemmas 6–12 in Kamae (1973),
Theorem 3, p. 139. -/
theorem exists_stageAssignmentData {b : ℕ}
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
    Nonempty (StageAssignmentData P t μ ν a T R β param) := by
  classical
  let L : ℕ := param.blockLength
  let Q : ℕ := param.blocksPerMacro
  let H : ℕ := T / param.macroLength
  let J : ℕ := Fintype.card (SelectedBlock H Q)
  have hL : 0 < L := by
    dsimp only [L]
    exact lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hQ : 2 ≤ Q := by
    simpa only [Q] using param.two_le_blocksPerMacro
  have hHbound : param.minMacroblocks ≤ H := by
    simpa only [H] using hmacroblocks
  have hH : 0 < H :=
    lt_of_lt_of_le (minMacroblocks_pos param) hHbound
  have hfloor : H = T / (Q * L) := by
    dsimp only [H, Q, L]
    rw [param.macro_eq]
  have hmacroRatio :
      ((Q * L : ℕ) : ℝ) / (T : ℝ) ≤ β := by
    dsimp only [Q, L]
    rw [← param.macro_eq]
    exact hmacro
  have hreciprocal : 1 / (Q : ℝ) ≤ β := by
    simpa only [Q] using param.reciprocal_blocks_le
  have hJ : 0 < J := by
    dsimp only [J]
    rw [selectedBlock_card]
    exact Nat.mul_pos hH (by omega)
  let good : (Fin L → Fin b) → Prop :=
    IsTypicalWord P L R β
  obtain ⟨uZero, huZero⟩ :=
    exists_typicalCorrectionWord P hβ param
  have huZeroGood : good uZero := by
    simpa only [good, L] using huZero
  have hpairNonneg :
      ∀ z : (Fin L → Fin b) × (Fin L → Bool),
        0 ≤ ν.pairLaw L z := by
    intro z
    exact ν.nonneg L (fun i => (z.1 i, z.2 i))
  have hpairSnd :
      finiteSndMarginal (ν.pairLaw L) = μ.law L :=
    pairLaw_snd_eq μ ν hsnd
  have hbad :
      badFirstMass (ν.pairLaw L) good ≤ β := by
    simpa only [good, L] using
      (badFirstMass_pairLaw_le P ν hfst param.typical_mass)
  let pi : ((Fin L → Fin b) × (Fin L → Bool)) → ℝ :=
    moveMassToGood (ν.pairLaw L) good uZero
  have hpiNonneg : ∀ z, 0 ≤ pi z := by
    dsimp only [pi]
    exact moveMassToGood_nonneg
      (ν.pairLaw L) good uZero hpairNonneg
  have hpiSnd : finiteSndMarginal pi = μ.law L := by
    calc
      finiteSndMarginal pi =
          finiteSndMarginal (ν.pairLaw L) := by
        dsimp only [pi]
        exact moveMassToGood_snd
          (ν.pairLaw L) good uZero huZeroGood
      _ = μ.law L := hpairSnd
  have hpiSupport :
      ∀ u v, pi (u, v) ≠ 0 → good u := by
    intro u v hne
    exact moveMassToGood_support
      (ν.pairLaw L) good uZero huZeroGood u v
      (by simpa only [pi] using hne)
  have htransfer :
      finiteLOne pi (ν.pairLaw L) ≤ 2 * β := by
    dsimp only [pi]
    exact moveMassToGood_lOne_le
      (ν.pairLaw L) good uZero huZeroGood hpairNonneg hbad
  have hconcentration :
      (Fintype.card Bool : ℝ) ^ L *
          (Fintype.card Bool : ℝ) ^ (2 * L) <
        4 * (H : ℝ) * β ^ 2 := by
    simpa only [L] using
      (concentrationBudgetForMacroblocks param hHbound)
  obtain ⟨offset, hoffset⟩ :=
    randomOffsets_exist_lOne t a L Q H hL hH hQ hβ hconcentration
  have hcoreInterval :
      finiteLOne (macroCoreLaw t a L Q H)
          (intervalEmpiricalLaw t a T L) ≤
        4 * β := by
    calc
      finiteLOne (macroCoreLaw t a L Q H)
          (intervalEmpiricalLaw t a T L) ≤
        2 * (1 / (Q : ℝ) +
          ((Q * L : ℕ) : ℝ) / (T : ℝ)) :=
        macroCoreLaw_lOne_le_interval
          t a L Q H T hL hQ hH hT hfloor
      _ ≤ 2 * (β + β) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hreciprocal hmacroRatio) (by norm_num)
      _ = 4 * β := by ring
  have hintervalTarget :
      finiteLOne (intervalEmpiricalLaw t a T L) (μ.law L) ≤ β := by
    simpa only [L] using ht
  have hcoreTarget :
      finiteLOne (macroCoreLaw t a L Q H) (μ.law L) ≤ 5 * β := by
    calc
      finiteLOne (macroCoreLaw t a L Q H) (μ.law L) ≤
          finiteLOne (macroCoreLaw t a L Q H)
              (intervalEmpiricalLaw t a T L) +
            finiteLOne (intervalEmpiricalLaw t a T L) (μ.law L) :=
        finiteLOne_triangle _ _ _
      _ ≤ 4 * β + β :=
        add_le_add hcoreInterval hintervalTarget
      _ = 5 * β := by ring
  have hselectedTarget :
      finiteLOne (selectedSecondLaw t a L Q H offset) (μ.law L) ≤
        6 * β := by
    calc
      finiteLOne (selectedSecondLaw t a L Q H offset) (μ.law L) ≤
          finiteLOne (selectedSecondLaw t a L Q H offset)
              (macroCoreLaw t a L Q H) +
            finiteLOne (macroCoreLaw t a L Q H) (μ.law L) :=
        finiteLOne_triangle _ _ _
      _ ≤ β + 5 * β := add_le_add hoffset hcoreTarget
      _ = 6 * β := by ring
  have hroundBudget :
      2 * (Fintype.card (Fin L → Bool) : ℝ) *
          (Fintype.card (Fin L → Fin b) : ℝ) / (J : ℝ) ≤ β := by
    simpa only [L, Q, J] using
      (roundingBudgetRatio (P := P) (H := H) param hβ hHbound)
  obtain ⟨label, hlabelGood, hpairClose⟩ :=
    exists_stageLabels_close t a L Q H μ ν offset good uZero huZeroGood pi
      hpiNonneg hpiSnd hpiSupport htransfer hselectedTarget hJ hroundBudget
  refine ⟨{
    macroblocks := H
    macroblocks_eq := by rfl
    offsets := offset
    labels := label
    labels_typical := ?_
    selected_pair_close := ?_ }⟩
  · intro j
    simpa only [good, L] using hlabelGood j
  · simpa only [L, Q] using hpairClose

end

end Agafonov.Kamae1973
