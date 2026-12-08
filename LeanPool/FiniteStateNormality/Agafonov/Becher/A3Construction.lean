/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Statements
public import Mathlib.Computability.Partrec
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Rational cylinder construction and effective statement contracts

Álvarez, Becher and Carton, *Finite-state independence and normal sequences*,
J. Comput. System Sci. 103 (2019), 1–17, Theorem 2, Definitions 15 and 20,
Lemmas 16 and 21, Propositions 17–19 and 23, Algorithm 5.22.

The finite recursion below is specified by executable definitions. In
particular no classical choice of a machine enumeration or maximizing
child is used. Its computability, measure budget, and normality
conclusions are contract propositions, not assumed theorems.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

/-- Radix digits, least-significant digit numbered zero. -/
def digit (a : ℕ) (ha : 0 < a) (c i : ℕ) : Fin a :=
  ⟨(c / a^i) % a, Nat.mod_lt _ ha⟩

/-- Enumeration group q has q+1 states. Each code specifies start,
one side bit per state, and one target per state/letter pair. -/
def codeGroupSize (a q : ℕ) : ℕ :=
  (q + 1) * 2^(q + 1) * (q + 1)^((q + 1) * a)

/-- Find the group of a zero-based code index. Fuel i+1 suffices because
every group has at least one code. Only needed groups are visited. -/
def locateCode (a : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, q, i => (q, i)
  | f + 1, q, i =>
      if i < codeGroupSize a q then (q, i)
      else locateCode a f (q + 1) (i - codeGroupSize a q)

/-- Lexicographic decoding: start is the most significant field, then
side vector, then transition table in state/letter order. -/
def decodeDriver (a q c : ℕ) : CompleteDriver a a (Fin (q + 1)) where
  start := digit (q + 1) (Nat.succ_pos q)
    (c / (2^(q + 1) * (q + 1)^((q + 1) * a))) 0
  table p :=
    let f := fun z : Fin a =>
      digit (q + 1) (Nat.succ_pos q) c
        ((q + 1) * a - 1 - (p.val * a + z.val))
    if (c / (q + 1)^((q + 1) * a) / 2^(q - p.val)) % 2 = 0 then
      .inl f else .inr f

/-- Effective enumeration of all complete common-alphabet schedules,
up to the canonical state set Fin (q+1). -/
def enumerateDriver (a i : ℕ) : Σ q : ℕ, CompleteDriver a a (Fin (q + 1)) :=
  let p := locateCode a (i + 1) 0 i
  ⟨p.1, decodeDriver a p.1 p.2⟩

/-- Enumeration coverage is a proof obligation, not a premise of Theorem 2. -/
def enumerationStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin (q + 1)),
    ∃ i, enumerateDriver a i = ⟨q, M⟩

/-- Exact finite word encoded by its radix digits. -/
def codedWord (a : ℕ) (ha : 0 < a) (n c : ℕ) : List (Fin a) :=
  prefixList (digit a ha c) n

@[simp] theorem codedWord_length (a : ℕ) (ha : 0 < a) (n c : ℕ) :
    (codedWord a ha n c).length = n :=
  prefix_length _ _

/-- Pairs of infinite streams over a common finite alphabet. -/
abbrev StreamPair (a : ℕ) := (ℕ → Fin a) × (ℕ → Fin a)

/-- Product law of two independent uniform streams. -/
noncomputable def pairMeasure (a : ℕ) (ha : 0 < a) : Measure (StreamPair a) :=
  (unifMeasure a ha).prod (unifMeasure a ha)

/-- Definition 15(1): total copying emission, not accepted shuffling.
The strict good test uses a finite contained pattern count.
A permanent left reader accepts no input pair but its total emission
is defined, so an accepting-domain event would give the wrong mass. -/
def goodEvent {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (ε : ℝ) (u : List (Fin a)) (n : ℕ) : Set (StreamPair a) :=
  {p | |(containedCount u (M.emissionPrefix p.1 p.2 n) : ℝ) -
      (n : ℝ) / (a : ℝ)^u.length| < ε * (n : ℝ)}

/-- Definition 15(2): first t complete machines, patterns of lengths
1 through l. The zero-based machine index ranges from 0 to t-1. -/
def goodSet (a : ℕ) (ε : ℝ) (t l n : ℕ) : Set (StreamPair a) :=
  {p | ∀ i, i < t → ∀ u : List (Fin a), 0 < u.length → u.length ≤ l →
    p ∈ goodEvent (enumerateDriver a i).2 ε u n}

theorem goodSet_no_patterns (a : ℕ) (ε : ℝ) (t n : ℕ) :
    goodSet a ε t 0 n = Set.univ := by
  ext p
  constructor
  · intro _
    trivial
  · intro _
    change ∀ i, i < t → ∀ u : List (Fin a), 0 < u.length → u.length ≤ 0 →
      p ∈ goodEvent (enumerateDriver a i).2 ε u n
    intro i _hi u hu hu'
    omega

/-- Lemma 16: the fixed-pattern bad count, with the two tails combined
as the complement of the strict deviation test. -/
noncomputable def badWordCount {a : ℕ} (u : List (Fin a)) (n : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin n → Fin a =>
    ε * (n : ℝ) ≤ |(containedCount u (List.ofFn v) : ℝ) -
      (n : ℝ) / (a : ℝ)^u.length|)).card

/-- Common hypotheses of the concentration statements. Division n/r is
natural floor division before coercion; all analytic divisions are real. -/
def ConcentrationRange (a r n : ℕ) (ε : ℝ) : Prop :=
  2 ≤ a ∧ 0 < r ∧ 0 < n ∧ 0 < n / r ∧
    (6 : ℝ) / ((n / r : ℕ) : ℝ) ≤ ε ∧ ε ≤ ((a : ℝ)^r)⁻¹

/-- Exponential term in the concentration estimate for a fixed block pattern. -/
noncomputable def patternTailFactor (a r n : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (-((a : ℝ)^r * ε^2 * (n : ℝ) / (6 * (r : ℝ))))

/-- Lemma 16, fixed pattern, both integer tails; includes the sharper
bound justified in the audit. No union-over-patterns factor. -/
def fixedPatternConcentrationStatement : Prop :=
  ∀ a n : ℕ, ∀ u : List (Fin a), ∀ ε : ℝ,
    ConcentrationRange a u.length n ε →
      (badWordCount u n ε : ℝ) <
        2 * (u.length : ℝ) * (a : ℝ)^(n + 2*u.length - 2) *
          patternTailFactor a u.length n ε ∧
      (badWordCount u n ε : ℝ) <
        2 * (u.length : ℝ) * (a : ℝ)^n * patternTailFactor a u.length n ε

/-- Proposition 17, corrected total-emission cylinder measure.
Taking the accepting-only preimage would fail for permanent-left. -/
def singleMachineGoodMassStatement : Prop :=
  ∀ a n : ℕ, ∀ ha : 0 < a, ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin q),
    ∀ u : List (Fin a), ∀ ε : ℝ, ConcentrationRange a u.length n ε →
      1 - 2 * (u.length : ℝ) * (a : ℝ)^(2*u.length - 2) *
        patternTailFactor a u.length n ε <
          (pairMeasure a ha (goodEvent M ε u n)).toReal

/-- Proposition 18: the sharp fixed-pattern estimate and geometric sum
repair the missing factor in the printed union-bound argument. -/
def finiteGoodMassStatement : Prop :=
  ∀ a t l n : ℕ, ∀ ha : 0 < a, ∀ ε : ℝ,
    0 < t → ConcentrationRange a l n ε →
      1 - 2 * (t : ℝ) * (a : ℝ)^(3*l - 1) *
        Real.exp (-(ε^2 * (n : ℝ) / (3 * (l : ℝ)))) <
          (pairMeasure a ha (goodSet a ε t l n)).toReal

/-- Block length in the analytic normality test for a horizon. -/
noncomputable def analyticLength (a n : ℕ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / Real.log (a : ℝ) / 3)

/-- Tolerance in the analytic normality test for a horizon. -/
noncomputable def analyticEpsilon (a n : ℕ) : ℝ :=
  2 * Real.sqrt (Real.log (n : ℝ) *
    (Real.log (n : ℝ) / Real.log (a : ℝ)) / (n : ℝ))

/-- Stream pairs passing the analytic block-frequency test at a horizon. -/
noncomputable def analyticGood (a n : ℕ) : Set (StreamPair a) :=
  if analyticLength a n = 0 then Set.univ
  else goodSet a (analyticEpsilon a n) n (analyticLength a n) n

/-- Proposition 19: floor the length; use n ≥ a^96, which ensures BOTH
inequalities of Proposition 18. First satisfaction of just the lower
inequality does not suffice. No exact real decision is used by the algorithm. -/
def analyticThresholdStatement : Prop :=
  ∀ a n : ℕ, ∀ ha : 0 < a, 2 ≤ a → a^96 ≤ n →
    ConcentrationRange a (analyticLength a n) n (analyticEpsilon a n) ∧
    1 - ((n : ℝ)^2)⁻¹ ≤ (pairMeasure a ha (analyticGood a n)).toReal

/-- Definition 20: G_0 is all pairs; the first constraint is H_1.
The printed intersection from index 0 conflicts with that initialization. -/
noncomputable def analyticIntersection (a h : ℕ) : ℕ → Set (StreamPair a)
  | 0 => Set.univ
  | j + 1 => analyticIntersection a h j ∩ analyticGood a (a^(h + j + 1))

/-- Lemma 21, generalized corrected horizon version. Geometric horizons
need bounded-domination, not interpolation with vanishing relative gap. -/
def goodHorizonNormalStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ H t l : ℕ → ℕ, ∀ ε : ℕ → ℝ,
    StrictMono H → (∃ C : ℝ, 0 < C ∧ ∀ j, (H (j+1) : ℝ) ≤ C * (H j : ℝ)) →
    Tendsto t atTop atTop → Tendsto l atTop atTop → Tendsto ε atTop (𝓝 0) →
    ∀ x y : ℕ → Fin a, (∀ j, (x,y) ∈ goodSet a (ε j) (t j) (l j) (H j)) →
      AllTotalEmissionsNormal x y ∧ IsNormal x ∧ IsNormal y ∧ FSIndependent x y

/-! ## Executable version of Definition 20 and Algorithm 5.22 -/

/-- Exact rational test with ε = a^(-l). The two strict Nat inequalities
are equivalent to |a^r O - H| a^l < H a^r, without truncated subtraction. -/
def rationalTest (a H l r O : ℕ) : Bool :=
  decide (a^(r+l) * O < H * a^l + H * a^r ∧
    H * a^l < a^(r+l) * O + H * a^r)

/-- At exponent s use H = a^s, l = s/4, t = H. No real log/sqrt
comparison appears in this executable Boolean test. -/
def rationalGood (a : ℕ) (ha : 0 < a) (s : ℕ) (x y : ℕ → Fin a) : Bool :=
  let H := a^s
  let l := s / 4
  (List.range H).all fun i =>
    let w := (enumerateDriver a i).2.emissionPrefix x y H
    (List.range l).all fun j =>
      let r := j + 1
      (List.range (a^r)).all fun c =>
        rationalTest a H l r (containedCount (codedWord a ha r c) w)

/-- This adapter connects the exact finite rational tests to Definition 15.
It is a contract, including coverage by the radix-word enumeration. -/
def rationalGoodSpecStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 0 < a, 2 ≤ a → ∀ s : ℕ, ∀ x y : ℕ → Fin a,
    rationalGood a ha s x y = true ↔
      (x,y) ∈ goodSet a (((a : ℝ)^(s/4))⁻¹) (a^s) (s/4) (a^s)

/-- Rational counterpart of Proposition 19 at the explicit power horizons. -/
def rationalThresholdStatement : Prop :=
  ∀ a s : ℕ, ∀ ha : 0 < a, 2 ≤ a → 96 ≤ s →
    ConcentrationRange a (s/4) (a^s) (((a : ℝ)^(s/4))⁻¹) ∧
    1 - (((a^s : ℕ) : ℝ)^2)⁻¹ ≤
      (pairMeasure a ha (goodSet a (((a : ℝ)^(s/4))⁻¹) (a^s) (s/4) (a^s))).toReal

/-- Number of emissions inspected by the finite test at stage `j`. -/
def horizon (a j : ℕ) : ℕ := a^(96+j)

/-- Finite test for all the first j good cylinders, starting at H_1. -/
def allRationalGood (a : ℕ) (ha : 0 < a) (j : ℕ) (x y : ℕ → Fin a) : Bool :=
  (List.range j).all (fun i => rationalGood a ha (96+i+1) x y)

theorem allRationalGood_zero (a : ℕ) (ha : 0 < a) (x y : ℕ → Fin a) :
    allRationalGood a ha 0 x y = true := rfl

/-- Stream pairs meeting all rational frequency tests at one stage. -/
def rationalIntersection (a : ℕ) (ha : 0 < a) (j : ℕ) : Set (StreamPair a) :=
  {p | allRationalGood a ha j p.1 p.2 = true}

/-- Finite prefixes of the left and right input streams. -/
def PrefixPair (a : ℕ) := List (Fin a) × List (Fin a)

/-- Append a letter to one prefix, alternating tapes by stage parity. -/
def child {a : ℕ} (j : ℕ) (p : PrefixPair a) (c : Fin a) : PrefixPair a :=
  if j % 2 = 0 then (p.1 ++ [c], p.2) else (p.1, p.2 ++ [c])

/-- Count the depth-H cylinder pairs satisfying G_{j+1} and the given
child prefix. All a^(2H) pairs are visited by the two folds, regardless
of how many tests fail. For prefixes of the actual construction at a≥2,
digits after depth H are not read by any test. -/
def cylinderCount (a : ℕ) (ha : 0 < a) (j : ℕ) (p : PrefixPair a) : ℕ :=
  let H := horizon a (j+1)
  (List.range (a^H)).foldl (fun count i =>
    (List.range (a^H)).foldl (fun acc k =>
      let x := digit a ha i
      let y := digit a ha k
      if (prefixList x p.1.length == p.1) &&
          (prefixList y p.2.length == p.2) && allRationalGood a ha (j+1) x y
      then acc + 1 else acc) count) 0

/-- Algorithm 5.22, repaired greedy step. Enumerate letters in ascending
order and replace the incumbent only on a strict increase. This is the
least maximizing child; no classical argmax or real comparison.
The printed binary threshold is impossible at stage zero (it is 2). -/
def bestLetter (a : ℕ) (ha : 0 < a) (j : ℕ) (p : PrefixPair a) : Fin a :=
  let zero : Fin a := ⟨0, ha⟩
  ((List.ofFn (fun i : Fin a => i)).foldl (fun best c =>
    let score := cylinderCount a ha j (child j p c)
    if best.2 < score then (c, score) else best)
    (zero, cylinderCount a ha j (child j p zero))).1

/-- Explicit structural recursion, one letter per stage, alternating sides. -/
def prefixes (a : ℕ) (ha : 0 < a) : ℕ → PrefixPair a
  | 0 => ([], [])
  | j + 1 =>
      let p := prefixes a ha j
      child j p (bestLetter a ha j p)

theorem prefixes_lengths (a : ℕ) (ha : 0 < a) (j : ℕ) :
    (prefixes a ha j).1.length = (j+1)/2 ∧
      (prefixes a ha j).2.length = j/2 := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
      obtain ⟨hx, hy⟩ := ih
      change (child j (prefixes a ha j) (bestLetter a ha j (prefixes a ha j))).1.length =
          (j+1+1)/2 ∧
        (child j (prefixes a ha j) (bestLetter a ha j (prefixes a ha j))).2.length =
          (j+1)/2
      let p := prefixes a ha j
      let c := bestLetter a ha j p
      change (child j p c).1.length = (j+1+1)/2 ∧
        (child j p c).2.length = (j+1)/2
      change p.1.length = (j+1)/2 at hx
      change p.2.length = j/2 at hy
      by_cases h : j % 2 = 0
      · have he : child j p c = (p.1 ++ [c], p.2) := ite_eq_left h
        rw [he]
        change (p.1 ++ [c]).length = (j+1+1)/2 ∧ p.2.length = (j+1)/2
        simp only [List.length_append, List.length_singleton, hx, hy]
        omega
      · have he : child j p c = (p.1, p.2 ++ [c]) := ite_eq_right h
        rw [he]
        change p.1.length = (j+1+1)/2 ∧ (p.2 ++ [c]).length = (j+1)/2
        simp only [List.length_append, List.length_singleton, hx, hy]
        omega

/-- No default/padding is used: 2i+2 stages have produced at least i+1
letters on each coordinate. -/
def constructedLeft (a : ℕ) (ha : 0 < a) (i : ℕ) : Fin a :=
  (prefixes a ha (2*i+2)).1[i]'(by
    have h := (prefixes_lengths a ha (2*i+2)).1
    omega)

/-- Read the right-hand letter fixed by the greedy prefix construction. -/
def constructedRight (a : ℕ) (ha : 0 < a) (i : ℕ) : Fin a :=
  (prefixes a ha (2*i+2)).2[i]'(by
    have h := (prefixes_lengths a ha (2*i+2)).2
    omega)

/-- The finite-count mass of the chosen cylinder intersected with G_j.
At j=0 both constraints are the entire space. -/
noncomputable def chosenMass (a : ℕ) (ha : 0 < a) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (cylinderCount a ha j (prefixes a ha (j+1)) : ℝ) /
      (a : ℝ)^(2 * horizon a (j+1))

/-- Algorithm 5.22: exact maximum-child rule, nested prefix consistency
and membership in all rational good sets. The mass budget concerns
G_j intersected with the chosen cylinder, not G_j alone (audit M7).
No positive measure of the singleton intersection is claimed. -/
def greedyConstructionStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 0 < a, 2 ≤ a →
    (∀ j, let p := prefixes a ha j
      let c := bestLetter a ha j p
      (∀ d : Fin a, cylinderCount a ha j (child j p d) ≤
        cylinderCount a ha j (child j p c)) ∧
      (∀ d : Fin a, cylinderCount a ha j (child j p d) =
        cylinderCount a ha j (child j p c) → c.val ≤ d.val)) ∧
    (∀ j, (1 : ℝ)/2 < (a : ℝ)^j * chosenMass a ha j) ∧
    (∀ j, prefixList (constructedLeft a ha) (prefixes a ha j).1.length =
        (prefixes a ha j).1 ∧
      prefixList (constructedRight a ha) (prefixes a ha j).2.length =
        (prefixes a ha j).2) ∧
    (∀ j, allRationalGood a ha j (constructedLeft a ha) (constructedRight a ha) = true)

/-- Theorem 2: computability of the two specified streams, not an
existential pair obtained by classical choice or an almost-sure argument.
Use the Nat-valued digits for Mathlib's exact Computable predicate. -/
def theoremTwoStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 0 < a, 2 ≤ a →
    Computable (fun i : ℕ => (constructedLeft a ha i).val) ∧
    Computable (fun i : ℕ => (constructedRight a ha i).val) ∧
    IsNormal (constructedLeft a ha) ∧ IsNormal (constructedRight a ha) ∧
    FSIndependent (constructedLeft a ha) (constructedRight a ha)

/-! ## Proposition 23: explicit exhaustive-loop cost contract -/

/-- The a candidates plus the initial incumbent are scored separately.
Each score visits every one of the a^(2H) pairs at depth H_{j+1}.
This is a count of pair inspections of the specified algorithm, not
a lower bound on any other implementation or construction. -/
def stagePairVisits (a j : ℕ) : ℕ :=
  (a+1) * a^(2 * horizon a (j+1))

/-- Explicit polynomial-padded work model: one stage setup is charged
(H+1)^k and each pair inspection the same (H+1)^k units.
The degree k is fixed, independent of j; it represents the polynomial
overhead for table generation, finite comparisons and integer arithmetic
in the audit's exhaustive implementation. This formalizes the growth
bound for this charged-work model, not Lean compiler timing.
Relating a concrete bit-machine implementation to such a charge is a
separate cost-realization obligation. -/
def exhaustiveChargedWork (a k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n,
    ((stagePairVisits a j + 1) * (horizon a (j+1) + 1)^k)

/-- Proposition 23, explicit cost-model version. The last stage uses
H=a^(96+n), where n counts TOTAL emitted letters. For every fixed
polynomial charge the work is bounded above by a^(C*a^n), and the
exhaustive pair visits force the matching lower scale. No optimality
claim, arbitrary-real unit-cost step, or implementation-independent
runtime lower bound is frozen. -/
def propositionTwentyThreeStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n →
      a^(a^n) ≤ exhaustiveChargedWork a k n ∧
        exhaustiveChargedWork a k n ≤ a^(C * a^n)

end Agafonov.Becher.A3
