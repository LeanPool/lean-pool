/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LocalWindowGeometry
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles

/-!
# Mean-zero local corrections

Local correction terms compare the conditional finite-window fill weight with
the Bernoulli baseline.  Positive coordinates in an actual capped-gap profile
make the encoded selected offsets distinct, so the Bernoulli expectation
factors over selected and unselected positions and the correction has mean
zero.  This is the local-correction step in Kamae (1973), statement (4.9),
pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Membership among the finitely many encoded local offsets is decidable. -/
instance localSelectedOffsetDecidable {q : ℕ}
    (a : Fin q) (γ : Fin q → Fin (q + 1)) (ell : Fin q) :
    Decidable (isLocalSelectedOffset a γ ell) := by
  unfold isLocalSelectedOffset
  infer_instance

/-- The conditional fill weight of one finite input window, expressed from its
selected letters and capped-gap code.  This is the local fill factor in Kamae
(1973), statement (4.9), pp. 142–147. -/
noncomputable def localFillWeight {b q : ℕ}
    (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (z : Fin q → Fin b × Fin (q + 1)) : ℝ :=
  let γ : Fin q → Fin (q + 1) := fun r => (z r).2
  (∏ r : Fin q,
      if h : localSelectedOffset a γ r < q then
        if (z r).1 = w ⟨localSelectedOffset a γ r, h⟩ then 1 else 0
      else 1) *
    ∏ ell : Fin q,
      if isLocalSelectedOffset a γ ell then 1 else P.prob (w ell)

/-- The centered local fill weight at an anchored selected position.  This is
the finite correction observable in Kamae (1973), statement (4.9),
pp. 142–147. -/
noncomputable def localCorrection {b q : ℕ}
    (P : LetterDistribution b) (hq : 0 < q)
    (w : Fin q → Fin b) (a : Fin q)
    (z : Fin q → Fin b × Fin (q + 1)) : ℝ :=
  if a.val < ((z ⟨0, hq⟩).2).val then
    localFillWeight P w a z - P.wordMass (List.ofFn w)
  else 0

/-- The coordinatewise matching factor appearing in the local fill weight.
This is the selected-letter indicator in the local-correction calculation for
Kamae (1973), statement (4.9), pp. 142–147. -/
private def localMatchFactor {b q : ℕ}
    (w : Fin q → Fin b) (a : Fin q)
    (γ : Fin q → Fin (q + 1)) (r : Fin q) (c : Fin b) : ℝ :=
  if h : localSelectedOffset a γ r < q then
    if c = w ⟨localSelectedOffset a γ r, h⟩ then 1 else 0
  else 1

/-- The Bernoulli factor attached to an unselected physical offset.  This is the
unselected-letter contribution in Kamae (1973), statement (4.9),
pp. 142–147. -/
private noncomputable def localFreeFactor {b q : ℕ}
    (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1)) (ell : Fin q) : ℝ := by
  classical
  exact if isLocalSelectedOffset a γ ell then 1 else P.prob (w ell)

/-- The probability contributed by one visible selected offset.  This is the
one-coordinate Bernoulli expectation in Kamae (1973), statement (4.9),
pp. 142–147. -/
private def localVisibleProbability {b q : ℕ}
    (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1)) (r : Fin q) : ℝ :=
  if h : localSelectedOffset a γ r < q then
    P.prob (w ⟨localSelectedOffset a γ r, h⟩)
  else 1

/-- Pairing separate letter and gap words recovers the two products in the
local fill weight.  This is a definitional separation used in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem localFillWeight_pair_eq
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (x : Fin q → Fin b)
    (γ : Fin q → Fin (q + 1)) :
    localFillWeight P w a (fun r => (x r, γ r)) =
      (∏ r : Fin q, localMatchFactor w a γ r (x r)) *
        ∏ ell : Fin q, localFreeFactor P w a γ ell := by
  classical
  simp only [localFillWeight]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro r _
    by_cases hvis : localSelectedOffset a γ r < q
    · simp [localMatchFactor, hvis]
    · simp [localMatchFactor, hvis]
  · apply Finset.prod_congr rfl
    intro ell _
    by_cases hsel : isLocalSelectedOffset a γ ell
    · simp [localFreeFactor, hsel]
    · simp [localFreeFactor, hsel]

/-- A finite product of numbers in the unit interval remains in the unit
interval.  This elementary estimate is used for the bounded correction in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem finsetProduct_mem_Icc
    {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    (∏ i ∈ s, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert i s hi ih =>
      intro hf
      rw [Finset.prod_insert hi]
      have hiI : f i ∈ Set.Icc (0 : ℝ) 1 :=
        hf i (Finset.mem_insert_self i s)
      have hsI : (∏ j ∈ s, f j) ∈ Set.Icc (0 : ℝ) 1 :=
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      constructor
      · exact mul_nonneg hiI.1 hsI.1
      · calc
          f i * ∏ j ∈ s, f j ≤ (1 : ℝ) * 1 :=
            mul_le_mul hiI.2 hsI.2 hsI.1 zero_le_one
          _ = 1 := one_mul 1

/-- Every selected-letter indicator factor belongs to the unit interval.  This
is the pointwise boundedness used in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem localMatchFactor_mem_Icc
    {b q : ℕ} (w : Fin q → Fin b) (a : Fin q)
    (γ : Fin q → Fin (q + 1)) (r : Fin q) (c : Fin b) :
    localMatchFactor w a γ r c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold localMatchFactor
  split_ifs <;> simp

/-- Every unselected-letter Bernoulli factor belongs to the unit interval.  This
is the second pointwise boundedness fact used in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem localFreeFactor_mem_Icc
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1)) (ell : Fin q) :
    localFreeFactor P w a γ ell ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold localFreeFactor
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨P.nonneg _, P.prob_le_one _⟩

/-- The local fill weight lies in the unit interval.  This is the boundedness
input for the local correction in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem localFillWeight_mem_Icc
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (z : Fin q → Fin b × Fin (q + 1)) :
    localFillWeight P w a z ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let x : Fin q → Fin b := fun r => (z r).1
  let γ : Fin q → Fin (q + 1) := fun r => (z r).2
  have hz : z = fun r => (x r, γ r) := by
    funext r
    simp [x, γ]
  rw [hz, localFillWeight_pair_eq]
  have hmatch :
      (∏ r : Fin q, localMatchFactor w a γ r (x r)) ∈
        Set.Icc (0 : ℝ) 1 := by
    apply finsetProduct_mem_Icc
    intro r _
    exact localMatchFactor_mem_Icc w a γ r (x r)
  have hfree :
      (∏ ell : Fin q, localFreeFactor P w a γ ell) ∈
        Set.Icc (0 : ℝ) 1 := by
    apply finsetProduct_mem_Icc
    intro ell _
    exact localFreeFactor_mem_Icc P w a γ ell
  constructor
  · exact mul_nonneg hmatch.1 hfree.1
  · calc
      (∏ r : Fin q, localMatchFactor w a γ r (x r)) *
          ∏ ell : Fin q, localFreeFactor P w a γ ell ≤
        (1 : ℝ) * 1 :=
      mul_le_mul hmatch.2 hfree.2 hfree.1 zero_le_one
    _ = 1 := one_mul 1

/-- Every local correction has absolute value at most one.  This is the bounded
observable estimate used in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem abs_localCorrection_le_one
    {b q : ℕ} (P : LetterDistribution b) (hq : 0 < q)
    (w : Fin q → Fin b) (a : Fin q)
    (z : Fin q → Fin b × Fin (q + 1)) :
    |localCorrection P hq w a z| ≤ 1 := by
  have hweight := localFillWeight_mem_Icc P w a z
  have hweightNonneg : 0 ≤ localFillWeight P w a z := hweight.1
  have hweightLe : localFillWeight P w a z ≤ 1 := hweight.2
  have hmassNonneg := P.wordMass_nonneg (List.ofFn w)
  have hmassLe := P.wordMass_le_one (List.ofFn w)
  by_cases hfirst : a.val < ((z ⟨0, hq⟩).2).val
  · rw [localCorrection, ite_eq_left hfirst, abs_le]
    constructor <;> linarith
  · simp [localCorrection, hfirst]

/-- A capped-gap word with a zero coordinate never occurs under a strictly
increasing selector with positive cap.  This is the finite support fact behind
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem cappedGap_wordCount_eq_zero_of_zero_coordinate
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {L : ℕ} (hL : 0 < L)
    {n : ℕ} (γ : Fin n → Fin (L + 1)) (r : Fin n)
    (hzero : (γ r).val = 0) (N : ℕ) :
    wordCount (cappedGap τ L) (List.ofFn γ) N = 0 := by
  unfold wordCount
  rw [List.countP_eq_zero]
  intro i _
  have hne :
      prefixList (fun j => cappedGap τ L (i + j)) n ≠
        List.ofFn γ := by
    intro hword
    have hfun :
        (fun s : Fin n => cappedGap τ L (i + s.val)) = γ := by
      apply List.ofFn_injective
      simpa [prefixList] using hword
    have hcoord := congrArg Fin.val (congrFun hfun r)
    have hpos := (cappedGap_mem_Icc τ hτ hL (i + r.val)).1
    omega
  simpa using hne

/-- A zero coordinate forces the corresponding capped-gap empirical word mass
to vanish at every cutoff.  This is the empirical support form used in Kamae
(1973), statement (4.9), pp. 142–147. -/
private theorem cappedGap_empiricalLaw_eq_zero_of_zero_coordinate
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {L : ℕ} (hL : 0 < L)
    {n : ℕ} (γ : Fin n → Fin (L + 1)) (r : Fin n)
    (hzero : (γ r).val = 0) (N : ℕ) :
    empiricalLaw (cappedGap τ L) N n γ = 0 := by
  unfold empiricalLaw
  rw [cappedGap_wordCount_eq_zero_of_zero_coordinate
    τ hτ hL γ r hzero N]
  simp

/-- Every positive-mass word of an actual capped-gap limit profile has strictly
positive coordinates.  This is the support repair required for the local mean
calculation in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem cappedGap_profile_support_pos
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {L : ℕ} (hL : 0 < L)
    {S : Set ℕ} {μ : BlockFamily (Fin (L + 1))}
    (hμ : IsLimitProfile (cappedGap τ L) S μ)
    {n : ℕ} (γ : Fin n → Fin (L + 1))
    (hγ : 0 < μ.law n γ) (r : Fin n) :
    0 < (γ r).val := by
  by_contra hnot
  have hzero : (γ r).val = 0 := Nat.eq_zero_of_not_pos hnot
  have hzeroLimit :
      Filter.Tendsto
        (fun N => empiricalLaw (cappedGap τ L) N n γ)
        (Filter.atTop ⊓ Filter.principal S) (𝓝 0) := by
    have heq :
        (fun N => empiricalLaw (cappedGap τ L) N n γ) =
          fun _ : ℕ => (0 : ℝ) := by
      funext N
      exact cappedGap_empiricalLaw_eq_zero_of_zero_coordinate
        τ hτ hL γ r hzero N
    rw [heq]
    exact tendsto_const_nhds
  have hfilter :
      (Filter.atTop ⊓ Filter.principal S).NeBot := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  let : NeBot (Filter.atTop ⊓ Filter.principal S) := hfilter
  have hlimEq : μ.law n γ = 0 :=
    tendsto_nhds_unique (hμ.2 n γ) hzeroLimit
  rw [hlimEq] at hγ
  exact (not_lt_of_ge le_rfl) hγ

/-- Visible selected indices are in bijection with selected physical offsets
when all encoded gaps are positive.  This reindexes the selected probability
product in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem localVisibleProduct_eq_selectedProduct
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1))
    (hγ : ∀ r, 0 < (γ r).val) :
    (∏ r : Fin q, localVisibleProbability P w a γ r) =
      ∏ ell ∈ (Finset.univ.filter fun ell : Fin q =>
        isLocalSelectedOffset a γ ell), P.prob (w ell) := by
  let visible : Finset (Fin q) :=
    Finset.univ.filter fun r => localSelectedOffset a γ r < q
  let selected : Finset (Fin q) :=
    Finset.univ.filter fun ell => isLocalSelectedOffset a γ ell
  have hrestrict :
      (∏ r ∈ visible, localVisibleProbability P w a γ r) =
        ∏ r : Fin q, localVisibleProbability P w a γ r := by
    apply Finset.prod_subset
    · simp [visible]
    · intro r _ hr
      have hnot : ¬ localSelectedOffset a γ r < q := by
        intro hvis
        apply hr
        simpa [visible] using hvis
      simp [localVisibleProbability, hnot]
  have hmono : StrictMono (localSelectedOffset a γ) :=
    localSelectedOffset_strictMono a γ hγ
  have hbij :
      (∏ r ∈ visible, localVisibleProbability P w a γ r) =
        ∏ ell ∈ selected, P.prob (w ell) := by
    refine Finset.prod_bij
      (s := visible) (t := selected)
      (f := fun r => localVisibleProbability P w a γ r)
      (g := fun ell => P.prob (w ell))
      (fun r hr =>
        ⟨localSelectedOffset a γ r, by simpa [visible] using hr⟩)
      ?_ ?_ ?_ ?_
    · intro r hr
      have hsel :
          isLocalSelectedOffset a γ
            ⟨localSelectedOffset a γ r, by simpa [visible] using hr⟩ :=
        ⟨r, rfl⟩
      simpa [selected] using hsel
    · intro r₁ hr₁ r₂ hr₂ heq
      apply hmono.injective
      exact congrArg Fin.val heq
    · intro ell hell
      have hsel : isLocalSelectedOffset a γ ell := by
        simpa [selected] using hell
      rcases hsel with ⟨r, hr⟩
      have hvis : localSelectedOffset a γ r < q := by
        rw [hr]
        exact ell.isLt
      have hrmem : r ∈ visible := by
        simpa [visible] using hvis
      refine ⟨r, hrmem, ?_⟩
      apply Fin.ext
      exact hr
    · intro r hr
      have hvis : localSelectedOffset a γ r < q := by
        simpa [visible] using hr
      simp [localVisibleProbability, hvis]
  calc
    (∏ r : Fin q, localVisibleProbability P w a γ r) =
        ∏ r ∈ visible, localVisibleProbability P w a γ r :=
      hrestrict.symm
    _ = ∏ ell ∈ selected, P.prob (w ell) := hbij
    _ = ∏ ell ∈ (Finset.univ.filter fun ell : Fin q =>
          isLocalSelectedOffset a γ ell), P.prob (w ell) := by
      rfl

/-- The free-position product is the product over exactly the unselected
physical offsets.  This is the complementary product in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem localFreeProduct_eq_unselectedProduct
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1)) :
    (∏ ell : Fin q, localFreeFactor P w a γ ell) =
      ∏ ell ∈ (Finset.univ.filter fun ell : Fin q =>
        ¬ isLocalSelectedOffset a γ ell), P.prob (w ell) := by
  let unselected : Finset (Fin q) :=
    Finset.univ.filter fun ell => ¬ isLocalSelectedOffset a γ ell
  have hrestrict :
      (∏ ell ∈ unselected, localFreeFactor P w a γ ell) =
        ∏ ell : Fin q, localFreeFactor P w a γ ell := by
    apply Finset.prod_subset
    · simp [unselected]
    · intro ell _ hell
      have hsel : isLocalSelectedOffset a γ ell := by
        by_contra hnot
        apply hell
        simp [unselected, hnot]
      simp [localFreeFactor, hsel]
  calc
    (∏ ell : Fin q, localFreeFactor P w a γ ell) =
        ∏ ell ∈ unselected, localFreeFactor P w a γ ell :=
      hrestrict.symm
    _ = ∏ ell ∈ unselected, P.prob (w ell) := by
      apply Finset.prod_congr rfl
      intro ell hell
      have hnot : ¬ isLocalSelectedOffset a γ ell := by
        simpa [unselected] using hell
      simp [localFreeFactor, hnot]
    _ = ∏ ell ∈ (Finset.univ.filter fun ell : Fin q =>
          ¬ isLocalSelectedOffset a γ ell), P.prob (w ell) := by
      rfl

/-- The selected and unselected probability products multiply to the Bernoulli
word mass.  This is the finite factorization in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem localProbabilityProducts_eq_wordMass
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1))
    (hγ : ∀ r, 0 < (γ r).val) :
    (∏ r : Fin q, localVisibleProbability P w a γ r) *
        (∏ ell : Fin q, localFreeFactor P w a γ ell) =
      P.wordMass (List.ofFn w) := by
  rw [localVisibleProduct_eq_selectedProduct P w a γ hγ,
    localFreeProduct_eq_unselectedProduct P w a γ]
  calc
    (∏ ell ∈ (Finset.univ.filter fun ell : Fin q =>
          isLocalSelectedOffset a γ ell), P.prob (w ell)) *
        ∏ ell ∈ (Finset.univ.filter fun ell : Fin q =>
          ¬ isLocalSelectedOffset a γ ell), P.prob (w ell) =
      ∏ ell : Fin q, P.prob (w ell) := by
        exact
          Finset.prod_filter_mul_prod_filter_not
            (Finset.univ : Finset (Fin q))
            (fun ell : Fin q => isLocalSelectedOffset a γ ell)
            (fun ell : Fin q => P.prob (w ell))
    _ = P.wordMass (List.ofFn w) :=
      (P.wordMass_ofFn w).symm

/-- Summing one coordinate's Bernoulli mass times its matching indicator gives
the probability of the required letter.  This is the one-coordinate
calculation in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem localMatchFactor_sum
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1)) (r : Fin q) :
    (∑ c : Fin b, P.prob c * localMatchFactor w a γ r c) =
      localVisibleProbability P w a γ r := by
  classical
  by_cases hvis : localSelectedOffset a γ r < q
  · simp [localMatchFactor, localVisibleProbability, hvis]
  · simp [localMatchFactor, localVisibleProbability, hvis, P.sum_eq_one]

/-- The Bernoulli expectation of all selected-letter matching indicators is the
product of their required letter probabilities.  This is the coordinate
factorization in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem bernoulli_match_expectation
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1)) :
    (∑ x : Fin q → Fin b,
      (∏ r : Fin q, P.prob (x r)) *
        ∏ r : Fin q, localMatchFactor w a γ r (x r)) =
      ∏ r : Fin q, localVisibleProbability P w a γ r := by
  classical
  have hfactor :
      (∑ x : Fin q → Fin b,
        ∏ r : Fin q,
          P.prob (x r) * localMatchFactor w a γ r (x r)) =
        ∏ r : Fin q,
          ∑ c : Fin b, P.prob c * localMatchFactor w a γ r c := by
    have h :=
      Finset.prod_univ_sum
        (fun _ : Fin q => (Finset.univ : Finset (Fin b)))
        (fun r c => P.prob c * localMatchFactor w a γ r c)
    simpa using h.symm
  calc
    (∑ x : Fin q → Fin b,
        (∏ r : Fin q, P.prob (x r)) *
          ∏ r : Fin q, localMatchFactor w a γ r (x r)) =
      ∑ x : Fin q → Fin b,
        ∏ r : Fin q,
          P.prob (x r) * localMatchFactor w a γ r (x r) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.prod_mul_distrib]
    _ = ∏ r : Fin q,
        ∑ c : Fin b, P.prob c * localMatchFactor w a γ r c := hfactor
    _ = ∏ r : Fin q, localVisibleProbability P w a γ r := by
      apply Finset.prod_congr rfl
      intro r _
      exact localMatchFactor_sum P w a γ r

/-- The Bernoulli law on a finite word space is normalized.  This is the finite
product-law normalization used in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem bernoulliFunctionMass_sum_eq_one
    {b q : ℕ} (P : LetterDistribution b) :
    (∑ x : Fin q → Fin b, ∏ r : Fin q, P.prob (x r)) = 1 := by
  simpa only [LetterDistribution.wordMass_ofFn] using P.sum_wordMass q

/-- The Bernoulli expectation of the local fill weight is the baseline word
mass whenever the encoded gap coordinates are positive.  This is the finite
mean computation in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem bernoulli_localFillWeight_mean
    {b q : ℕ} (P : LetterDistribution b) (w : Fin q → Fin b)
    (a : Fin q) (γ : Fin q → Fin (q + 1))
    (hγ : ∀ r, 0 < (γ r).val) :
    (∑ x : Fin q → Fin b,
      (∏ r : Fin q, P.prob (x r)) *
        localFillWeight P w a (fun r => (x r, γ r))) =
      P.wordMass (List.ofFn w) := by
  classical
  simp_rw [localFillWeight_pair_eq, ← mul_assoc]
  rw [← Finset.sum_mul]
  rw [bernoulli_match_expectation P w a γ]
  exact localProbabilityProducts_eq_wordMass P w a γ hγ

/-- Under positive encoded gaps, the Bernoulli conditional mean of one local
correction is zero.  This is the conditional calculation in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem bernoulli_localCorrection_mean_zero
    {b q : ℕ} (P : LetterDistribution b) (hq : 0 < q)
    (w : Fin q → Fin b) (a : Fin q)
    (γ : Fin q → Fin (q + 1))
    (hγ : ∀ r, 0 < (γ r).val) :
    (∑ x : Fin q → Fin b,
      (∏ r : Fin q, P.prob (x r)) *
        localCorrection P hq w a (fun r => (x r, γ r))) = 0 := by
  classical
  by_cases hfirst : a.val < (γ ⟨0, hq⟩).val
  · have hcorrection (x : Fin q → Fin b) :
        localCorrection P hq w a (fun r => (x r, γ r)) =
          localFillWeight P w a (fun r => (x r, γ r)) -
            P.wordMass (List.ofFn w) := by
      simp [localCorrection, hfirst]
    simp_rw [hcorrection, mul_sub]
    rw [Finset.sum_sub_distrib]
    rw [bernoulli_localFillWeight_mean P w a γ hγ]
    rw [← Finset.sum_mul]
    rw [bernoulliFunctionMass_sum_eq_one P]
    simp
  · simp [localCorrection, hfirst]

/-- A function into a product is equivalent to its two coordinate functions.
This finite reindexing is used to separate letter and gap words in Kamae
(1973), statement (4.9), pp. 142–147. -/
private def splitPairFunctionEquiv {ι A B : Type*} :
    (ι → A × B) ≃ (ι → A) × (ι → B) where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun p := fun i => (p.1 i, p.2 i)
  left_inv z := by
    funext i
    exact Prod.eta (z i)
  right_inv p := by
    rcases p with ⟨x, y⟩
    rfl

/-- The local correction has mean zero under the product of the Bernoulli
letter law and every actual capped-gap limit profile.  This is the corrected
local mean identity in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem localCorrection_product_mean_zero
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {S : Set ℕ} (μ : BlockFamily (Fin (q + 1)))
    (hμ : IsLimitProfile (cappedGap τ q) S μ)
    (hq : 0 < q) (w : Fin q → Fin b) (a : Fin q) :
    ∑ z : Fin q → Fin b × Fin (q + 1),
      BlockFamily.prod P μ q z * localCorrection P hq w a z = 0 := by
  classical
  calc
    (∑ z : Fin q → Fin b × Fin (q + 1),
        BlockFamily.prod P μ q z * localCorrection P hq w a z) =
      ∑ p : (Fin q → Fin b) × (Fin q → Fin (q + 1)),
        BlockFamily.prod P μ q (fun r => (p.1 r, p.2 r)) *
          localCorrection P hq w a (fun r => (p.1 r, p.2 r)) := by
        refine Fintype.sum_equiv
          (splitPairFunctionEquiv
            (ι := Fin q) (A := Fin b) (B := Fin (q + 1))) _ _ ?_
        intro z
        have hz : z = fun r => ((z r).1, (z r).2) := by
          funext r
          exact (Prod.eta (z r)).symm
        exact congrArg
          (fun z' => BlockFamily.prod P μ q z' *
            localCorrection P hq w a z') hz
    _ = ∑ x : Fin q → Fin b, ∑ γ : Fin q → Fin (q + 1),
        BlockFamily.prod P μ q (fun r => (x r, γ r)) *
          localCorrection P hq w a (fun r => (x r, γ r)) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ γ : Fin q → Fin (q + 1), ∑ x : Fin q → Fin b,
        BlockFamily.prod P μ q (fun r => (x r, γ r)) *
          localCorrection P hq w a (fun r => (x r, γ r)) :=
      Finset.sum_comm
    _ = ∑ γ : Fin q → Fin (q + 1),
        μ.law q γ *
          (∑ x : Fin q → Fin b,
            (∏ r : Fin q, P.prob (x r)) *
              localCorrection P hq w a (fun r => (x r, γ r))) := by
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      change
        ((∏ r : Fin q, P.prob (x r)) * μ.law q γ) *
            localCorrection P hq w a (fun r => (x r, γ r)) =
          μ.law q γ *
            ((∏ r : Fin q, P.prob (x r)) *
              localCorrection P hq w a (fun r => (x r, γ r)))
      ac_rfl
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro γ _
      by_cases hzero : μ.law q γ = 0
      · simp [hzero]
      · have hpositive : 0 < μ.law q γ :=
          lt_of_le_of_ne (μ.nonneg q γ) (Ne.symm hzero)
        have hγpositive : ∀ r : Fin q, 0 < (γ r).val :=
          fun r => cappedGap_profile_support_pos
            τ hτ hq hμ γ hpositive r
        rw [bernoulli_localCorrection_mean_zero
          P hq w a γ hγpositive]
        simp

end

end Agafonov.Kamae1973
