/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformIndexEncoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Finite-state dimension in binary Cantor space

Definitions and propositions from Dai, Lathrop, Lutz and Mayordomo (2004),
Sections 3–7. A machine fixes its state set, accounts and rational bets before
it sees the input. A successful gale has unbounded capital along a subsequence.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology
open scoped BigOperators
noncomputable section

open Classical in
/-- Finite word over the binary alphabet. -/
abbrev Word := List Bool
open Classical in
/-- Infinite sequence of binary letters. -/
abbrev Sequence := ℕ → Bool

open Classical in
/-- The first n letters, in reading order (DLLM, Section 2). -/
def pref (S : Sequence) (n : ℕ) : Word := List.ofFn (fun i : Fin n => S i)

open Classical in
/-- Identify the paper's two bits with the letters of the uniform binary law. -/
def encodeBit (b : Bool) : Fin 2 := if b then 1 else 0

open Classical in
/-- Binary s-gales include a nonnegative capital at every word (DLLM, Section 3). -/
def IsGale (s : ℝ) (d : Word → ℝ) : Prop :=
  0 ≤ s ∧ (∀ w, 0 ≤ d w) ∧
    ∀ w, d w = (2 : ℝ) ^ (-s) * (d (w ++ [false]) + d (w ++ [true]))

open Classical in
/-- Ordinary success along arbitrarily late prefixes (DLLM, Section 3). -/
def Succeeds (d : Word → ℝ) (S : Sequence) : Prop :=
  ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M < d (pref S n)

open Classical in
/-- All weights of a prefix family are tested by their finite subsums (DLLM 3.1). -/
def prefixKraftStatement : Prop :=
  ∀ (s : ℝ) (d : Word → ℝ), IsGale s d → ∀ (B : Finset Word),
    (∀ u ∈ B, ∀ v ∈ B, (∃ t, v = u ++ t) → u = v) → ∀ w,
      ∑ u ∈ B, ((2 : ℝ) ^ (-s * u.length) * d (w ++ u)) ≤ d w

open Classical in
/-- Few extensions exceed a multiple of their mean capital (DLLM 3.2). -/
def expensiveExtensionsStatement : Prop :=
  ∀ (s : ℝ) (d : Word → ℝ), IsGale s d → ∀ (w : Word) (l : ℕ) (a : ℝ), 0 < a →
    ((Finset.univ.filter (fun u : Fin l → Bool =>
      a * (2 : ℝ) ^ ((s - 1) * l) * d w < d (w ++ List.ofFn u))).card : ℝ) < 2 ^ l / a

open Classical in
/-- An extension of length l can increase capital by at most 2^(sl) (DLLM 3.3). -/
def extensionBoundStatement : Prop :=
  ∀ (s : ℝ) (d : Word → ℝ), IsGale s d → ∀ w u,
    d (w ++ u) ≤ (2 : ℝ) ^ (s * (u : Word).length) * d w

open Classical in
/-- Rescaling changes the parameter and preserves success when the parameter grows (DLLM 3.4). -/
def rescaleGaleStatement : Prop :=
  ∀ (s t : ℝ) (d : Word → ℝ), IsGale s d → 0 ≤ t →
    let e := fun w : Word => (2 : ℝ) ^ ((t - s) * w.length) * d w
    IsGale t e ∧ (s ≤ t → ∀ S, Succeeds d S → Succeeds e S)

open Classical in
/-- A finite automaton with rational binary bets and separately funded accounts (DLLM, Section 3).
-/
structure Gambler where
  /-- Number of control states in the finite-state gambler. -/
  states : ℕ
  /-- Number of accounts updated on each read. -/
  accounts : ℕ
  positive : 0 < accounts
  /-- Initial control state of the gambler. -/
  start : Fin states
  /-- Control transition on the next input bit. -/
  step : Fin states → Bool → Fin states
  /-- Fraction of each account wagered on one in the current state. -/
  bet : Fin states → Fin accounts → ℚ
  bet_mem : ∀ q j, 0 ≤ bet q j ∧ bet q j ≤ 1
  /-- Initial capital assigned to each account. -/
  seed : Fin accounts → ℚ
  seed_nonneg : ∀ j, 0 ≤ seed j

open Classical in
/-- State after reading a word from q (DLLM, Section 3). -/
def Gambler.runFrom (G : Gambler) (q : Fin G.states) (w : Word) :=
  w.foldl G.step q

open Classical in
/-- The fair capital multiplier for a single account over an entire word (DLLM, Section 3). -/
def Gambler.multiplier (G : Gambler) (j : Fin G.accounts) (q : Fin G.states) : Word → ℚ
  | [] => 1
  | b :: w => 2 * (if b then G.bet q j else 1 - G.bet q j) *
      G.multiplier j (G.step q b) w

open Classical in
/-- Sum of individually compounded account balances (DLLM, Section 3). -/
def Gambler.capital (G : Gambler) (w : Word) : ℚ :=
  ∑ j, (G.seed j * G.multiplier j G.start w)

open Classical in
/-- Parameter-s capital for a finite-state bettor (DLLM, Section 3). -/
def Gambler.gale (G : Gambler) (s : ℝ) (w : Word) : ℝ :=
  (2 : ℝ) ^ ((s - 1) * w.length) * G.capital w

open Classical in
/-- Every state assigns positive mass to both outcomes (DLLM 3.11). -/
def Gambler.nonvanishing (G : Gambler) : Prop :=
  ∀ q j, 0 < G.bet q j ∧ G.bet q j < 1

open Classical in
/-- The two-state machine remembers the last bit (DLLM 3.5). -/
def lastBitGambler : Gambler where
  states := 2
  accounts := 1
  positive := by decide
  start := 0
  step _ := encodeBit
  bet q _ := if q = 0 then 2 / 3 else 1 / 3
  bet_mem := by intro q j; split <;> norm_num
  seed _ := 1
  seed_nonneg := by intro j; norm_num

open Classical in
/-- The one-state machine splits its capital between opposite biases (DLLM 3.6). -/
def oppositeBets : Gambler where
  states := 1
  accounts := 2
  positive := by decide
  start := 0
  step _ _ := 0
  bet _ j := if j = 0 then 1 / 3 else 2 / 3
  bet_mem := by intro q j; split <;> norm_num
  seed _ := 1 / 2
  seed_nonneg := by intro j; norm_num

open Classical in
/-- Four capital values of the last-bit machine (DLLM 3.5). -/
def lastBitExampleStatement : Prop :=
  lastBitGambler.capital [] = 1 ∧ lastBitGambler.capital [true] = 4/3 ∧
  lastBitGambler.capital [true,true] = 8/9 ∧ lastBitGambler.capital [true,true,false] = 32/27

open Classical in
/-- Opposite bets increase total wealth on equal successive bits (DLLM 3.6). -/
def oppositeBetsExampleStatement : Prop :=
  oppositeBets.capital [false,false] = 10/9 ∧ oppositeBets.capital [true,true] = 10/9 ∧
  oppositeBets.capital [false] = 1 ∧ oppositeBets.capital [true] = 1

open Classical in
/-- The product of the state spaces realizes the sum of the capitals (DLLM 3.7). -/
def addAccountsStatement : Prop :=
  ∀ G H : Gambler, ∃ K : Gambler, K.states = G.states * H.states ∧
    K.accounts = G.accounts + H.accounts ∧ ∀ w, K.capital w = G.capital w + H.capital w

open Classical in
/-- Exponents for a single machine succeeding on every member of X (DLLM 3.8). -/
def exponents (X : Set Sequence) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ G : Gambler, ∀ S ∈ X, Succeeds (G.gale s) S}

open Classical in
/-- The classical exponents allow every s-gale (DLLM, Section 3). -/
def galeExponents (X : Set Sequence) : Set ℝ :=
  {s | ∃ d, IsGale s d ∧ ∀ S ∈ X, Succeeds d S}

open Classical in
/-- The finite-state dimension of a class (DLLM 3.9). -/
def paperDim (X : Set Sequence) : ℝ := sInf (exponents X)

open Classical in
/-- Monotonicities, admissible range and inclusion in classical exponents (DLLM 3.8).
The exclusion of exponent zero requires X to contain a sequence. -/
def exponentOrderStatement : Prop :=
  ∀ X Y : Set Sequence,
    (∀ s ∈ exponents X, ∀ t ≥ s, t ∈ exponents X) ∧
    Set.Ioi 1 ⊆ exponents X ∧ (X.Nonempty → exponents X ⊆ Set.Ioi 0) ∧
    exponents X ⊆ galeExponents X ∧ (X ⊆ Y → exponents Y ⊆ exponents X)

open Classical in
/-- Hausdorff's gale dimension is bounded above by finite-state dimension (DLLM 3.9). -/
def dimensionOrderStatement : Prop :=
  ∀ X Y : Set Sequence, 0 ≤ sInf (galeExponents X) ∧ sInf (galeExponents X) ≤ paperDim X ∧
    paperDim X ≤ 1 ∧ (X ⊆ Y → paperDim X ≤ paperDim Y)

open Classical in
/-- Finite unions take the maximum (DLLM 3.10). -/
def unionDimensionStatement : Prop :=
  ∀ X Y : Set Sequence, paperDim (X ∪ Y) = max (paperDim X) (paperDim Y)

open Classical in
/-- Positive rational bets lose at most ε bits per input symbol (DLLM 3.11). -/
def positiveApproximationStatement : Prop :=
  ∀ (G : Gambler), G.accounts = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ H : Gambler, H.accounts = 1 ∧ H.nonvanishing ∧ ∀ w,
      (2 : ℝ) ^ (-ε * w.length) * G.capital w ≤ H.capital w

open Classical in
/-- Finite-state gales are closed under nonnegative rational combinations (DLLM 4.1). -/
def linearCombinationStatement : Prop :=
  ∀ (s : ℝ), 0 ≤ s → ∀ (n : ℕ) (G : Fin n → Gambler) (c : Fin n → ℚ),
    (∀ i, 0 ≤ c i) → ∃ H : Gambler, ∀ w, H.gale s w = ∑ i, ((c i : ℝ) * (G i).gale s w)

open Classical in
/-- A single account realizes finitely many positive-parent right-child ratios (DLLM 4.2). -/
def finiteRatiosStatement : Prop :=
  ∀ G : Gambler, G.accounts = 1 →
    {r : ℚ | ∃ w, 0 < G.capital w ∧ r = G.capital (w ++ [true]) / G.capital w}.Finite

open Classical in
/-- The opposite-bet capital cannot be realized by a single account (DLLM 4.3). -/
def oppositeBetsSeparationStatement : Prop :=
  ¬ ∃ G : Gambler, G.accounts = 1 ∧ G.capital = oppositeBets.capital

open Classical in
/-- A sum of two one-account gales can require more than one account (DLLM 4.4). -/
def sumSeparationStatement : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ G H : Gambler, G.accounts = 1 ∧ H.accounts = 1 ∧
    ¬ ∃ K : Gambler, K.accounts = 1 ∧ ∀ w, K.gale s w = G.gale s w + H.gale s w

open Classical in
/-- A single account simulates success with ε slack (DLLM 4.5).
Block length one covers the one-account boundary. -/
def accountSimulationStatement : Prop :=
  ∀ (G : Gambler) (ε : ℝ), 0 < ε → ε < 1 →
    let m := max 1 ⌈Real.logb 2 G.accounts / ε⌉₊
    ∃ H : Gambler, H.states = G.states * (2 ^ m - 1) ∧ H.accounts = 1 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ S, Succeeds (G.gale s) S → Succeeds (H.gale (s + ε)) S

open Classical in
/-- Restricting to one account preserves the dimension of each class (DLLM 4.6). -/
def oneAccountDimensionStatement : Prop :=
  ∀ X : Set Sequence, sInf {s : ℝ | 0 ≤ s ∧ ∃ G : Gambler,
    G.accounts = 1 ∧ ∀ S ∈ X, Succeeds (G.gale s) S} = paperDim X

open Classical in
/-- With the binary uniform law the rational-wager dimension agrees with DLLM's (Sections 3–4). -/
def uniformDimensionStatement : Prop :=
  ∀ S : Sequence, paperDim {S} =
    finiteStateDimension (LetterDistribution.uniform 2 (by decide)) (encodeBit ∘ S)


open Classical in
/-- The sequences whose tails repeat with the indicated positive period
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
def PeriodicTail (n : ℕ) : Set Sequence :=
  {S | 0 < n ∧ ∃ m : ℕ, ∀ j : ℕ, m ≤ j → S (j + n) = S j}

open Classical in
/-- Binary sequences with some positive eventual period
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
def RationalSequences : Set Sequence :=
  {S | ∃ n : ℕ, S ∈ PeriodicTail n}

open Classical in
/-- The sequences with some positive eventual period at most `n`
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
def BoundedPeriods (n : ℕ) : Set Sequence :=
  {S | ∃ k ≤ n, S ∈ PeriodicTail k}

open Classical in
/-- Dimension relative to the binary sequences with eventual periods
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
noncomputable def rationalDimension (X : Set Sequence) : ℝ :=
  paperDim (X ∩ RationalSequences)

open Classical in
/-- Frequency of one in a finite prefix, with value zero at the empty prefix
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
noncomputable def oneFrequency (S : Sequence) (n : ℕ) : ℝ :=
  ((pref S n).count true : ℝ) / n

open Classical in
/-- The sequences whose bit-one frequencies converge to the parameter
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
def ExactFrequency (a : ℝ) : Set Sequence :=
  {S | Filter.Tendsto (oneFrequency S) Filter.atTop (nhds a)}

open Classical in
/-- The sequences whose upper bit-one frequency is bounded by the parameter
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
def UpperFrequency (a : ℝ) : Set Sequence :=
  {S | Filter.limsup (oneFrequency S) Filter.atTop ≤ a}

open Classical in
/-- Binary cross entropy in bits, used for a strictly positive binary law
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
noncomputable def binaryCrossEntropy (a p : ℝ) : ℝ :=
  -(a * Real.log p + (1 - a) * Real.log (1 - p)) / Real.log 2

open Classical in
/-- Binary Shannon entropy in bits, including both endpoint values
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 5). -/
noncomputable def binaryEntropy (a : ℝ) : ℝ := binaryCrossEntropy a a

open Classical in
/-- Bounds, monotonicity, and the finite union law for relative dimension
(Dai–Lathrop–Lutz–Mayordomo, 2004, Observation 5.1). -/
def rationalDimensionLawsStatement : Prop :=
  (∀ X : Set Sequence, 0 ≤ rationalDimension X ∧
    rationalDimension X ≤ paperDim X ∧ paperDim X ≤ 1) ∧
  (∀ X Y : Set Sequence, X ∩ RationalSequences ⊆ Y ∩ RationalSequences →
    rationalDimension X ≤ rationalDimension Y) ∧
  (∀ X Y : Set Sequence,
    rationalDimension (X ∪ Y) = max (rationalDimension X) (rationalDimension Y))

open Classical in
/-- A fixed eventual period gives dimension zero
(Dai–Lathrop–Lutz–Mayordomo, 2004, Lemma 5.2). -/
def fixedPeriodDimensionStatement : Prop :=
  ∀ n : ℕ, 0 < n → rationalDimension (PeriodicTail n) = paperDim (PeriodicTail n) ∧
    paperDim (PeriodicTail n) = 0

open Classical in
/-- Bounded eventual periods give dimension zero
(Dai–Lathrop–Lutz–Mayordomo, 2004, Corollary 5.3). -/
def boundedPeriodDimensionStatement : Prop :=
  ∀ n : ℕ, 0 < n → rationalDimension (BoundedPeriods n) = paperDim (BoundedPeriods n) ∧
    paperDim (BoundedPeriods n) = 0

open Classical in
/-- A finite intersection with the rational sequences gives relative dimension zero
(Dai–Lathrop–Lutz–Mayordomo, 2004, Corollary 5.4). -/
def finiteRationalPartDimensionStatement : Prop :=
  ∀ X : Set Sequence, (X ∩ RationalSequences).Finite → rationalDimension X = 0

open Classical in
/-- At a rational frequency, both dimensions of the frequency class are its binary entropy
(Dai–Lathrop–Lutz–Mayordomo, 2004, Theorem 5.5). -/
def rationalFrequencyDimensionStatement : Prop :=
  ∀ a : ℚ, 0 ≤ a → a ≤ 1 →
    rationalDimension (ExactFrequency (a : ℝ)) = binaryEntropy (a : ℝ) ∧
    paperDim (ExactFrequency (a : ℝ)) = binaryEntropy (a : ℝ)

open Classical in
/-- At a frequency bound at most one half, both dimensions are its binary entropy
(Dai–Lathrop–Lutz–Mayordomo, 2004, Corollary 5.6). -/
def upperFrequencyDimensionStatement : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 →
    rationalDimension (UpperFrequency a) = binaryEntropy a ∧
    paperDim (UpperFrequency a) = binaryEntropy a

open Classical in
/-- The set of all rational binary sequences has dimension one
(Dai–Lathrop–Lutz–Mayordomo, 2004, Corollary 5.7). -/
def rationalSequencesDimensionStatement : Prop :=
  rationalDimension RationalSequences = paperDim RationalSequences ∧
  paperDim RationalSequences = 1

open Classical in
/-- The dimension of an individual sequence is the dimension of its singleton
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 6). -/
noncomputable def sequenceDimension (S : Sequence) : ℝ := paperDim {S}

open Classical in
/-- The normal-input capital dichotomy
(Schnorr–Stimm, 1972, as stated by Dai–Lathrop–Lutz–Mayordomo, 2004, Theorem 6.1). -/
def normalCapitalDichotomyStatement : Prop :=
  ∀ (G : Gambler) (S : Sequence), G.accounts = 1 →
    IsNormal (fun n => encodeBit (S n)) →
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → G.capital (pref S (n + 1)) = G.capital (pref S n)) ∨
      (∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (G.capital (pref S n) : ℝ) < a ^ n)

open Classical in
/-- The most significant bit of a finite word comes first
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def binaryWordValue : Word → ℕ
  | [] => 0
  | b :: w => (if b then 2 ^ w.length else 0) + binaryWordValue w

open Classical in
/-- The zero-based position of a word in the length-lexicographic enumeration
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def lengthLexIndex (w : Word) : ℕ :=
  2 ^ w.length - 1 + binaryWordValue w

open Classical in
/-- The characteristic language of a binary sequence on length-lexicographic indices
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def sequenceLanguage (S : Sequence) : Set Word :=
  {w | S (lengthLexIndex w) = true}

/-- Input literals, unbounded-fan-in conjunctions, and unbounded-fan-in disjunctions
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
inductive BooleanGate (n : ℕ)
  | literal (input : Fin n) (negated : Bool)
  | conjunction
  | disjunction

open Classical in
/-- A Boolean circuit with one output and a level increasing on every wire
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
structure BooleanCircuit (n : ℕ) where
  /-- Number of gates in the Boolean circuit. -/
  size : ℕ
  /-- Distinguished output gate. -/
  output : Fin size
  /-- Boolean gate operation at each vertex. -/
  gate : Fin size → BooleanGate n
  /-- Whether a wire carries the first gate's value to the second. -/
  wire : Fin size → Fin size → Bool
  /-- Acyclic level assignment that increases along each wire. -/
  level : Fin size → ℕ
  wire_increases : ∀ i j, wire i j = true → level i < level j
  literal_no_wires : ∀ i j a b, gate j = .literal a b → wire i j = false

open Classical in
/-- The Boolean values of all gates on an input. Empty conjunctions and
disjunctions give the Boolean constants
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def BooleanCircuit.Evaluation {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool)
    (value : Fin C.size → Bool) : Prop :=
  ∀ g, match C.gate g with
  | .literal a negated => value g = (if negated then !(x a) else x a)
  | .conjunction => value g = true ↔ ∀ i, C.wire i g = true → value i = true
  | .disjunction => value g = true ↔ ∃ i, C.wire i g = true ∧ value i = true

open Classical in
/-- Finite gates, a common depth bound, and a common polynomial size bound
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def ACZeroBounds (F : (n : ℕ) → BooleanCircuit n) : Prop :=
  ∃ d c e : ℕ, 0 < c ∧ ∀ n,
    (F n).size ≤ c * (n + 1) ^ e ∧ ∀ g, (F n).level g ≤ d

open Classical in
/-- A family gives the characteristic function at every input length
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def ACCircuitsRecognize (F : (n : ℕ) → BooleanCircuit n) (L : Set Word) : Prop :=
  ∀ n (x : Fin n → Bool), ∃ value : Fin (F n).size → Bool,
    (F n).Evaluation x value ∧ (List.ofFn x ∈ L ↔ value (F n).output = true)

/-- The gate data and connections that can be queried from a circuit family
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
inductive CircuitFact
  | size (count : ℕ)
  | output (gate : ℕ)
  | wire (source target : ℕ)
  | literal (gate input : ℕ) (negated : Bool)
  | conjunction (gate : ℕ)
  | disjunction (gate : ℕ)

open Classical in
/-- Numeric tags followed by the arguments of a circuit query
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def CircuitFact.fields : CircuitFact → List ℕ
  | .size k => [0, k]
  | .output g => [1, g]
  | .wire i j => [2, i, j]
  | .literal g i b => [3, g, i, if b then 1 else 0]
  | .conjunction g => [4, g]
  | .disjunction g => [5, g]

open Classical in
/-- The true queries for a circuit, with invalid indices rejected
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def CircuitFact.Holds {n : ℕ} (C : BooleanCircuit n) : CircuitFact → Prop
  | .size k => k = C.size
  | .output g => g = C.output.val
  | .wire i j =>
      ∃ (u v : Fin C.size), u.val = i ∧ v.val = j ∧ C.wire u v = true
  | .literal g i b =>
      ∃ (u : Fin C.size) (a : Fin n), u.val = g ∧ a.val = i ∧ C.gate u = .literal a b
  | .conjunction g => ∃ u : Fin C.size, u.val = g ∧ C.gate u = .conjunction
  | .disjunction g => ∃ u : Fin C.size, u.val = g ∧ C.gate u = .disjunction

open Classical in
/-- The language of true direct connection queries, in terminated unary tuple coding
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def directConnections (F : (n : ℕ) → BooleanCircuit n) : Set Word :=
  {w | ∃ (n : ℕ) (q : CircuitFact),
    w = Holzer.holzerTupleCode (n :: q.fields) ∧ q.Holds (F n)}

open Classical in
/-- Nonuniform bounded-depth polynomial-size Boolean circuit recognition. -/
def NonuniformACZero (L : Set Word) : Prop :=
  ∃ F : (n : ℕ) → BooleanCircuit n, ACZeroBounds F ∧ ACCircuitsRecognize F L

open Classical in
/-- Logspace-uniform bounded-depth polynomial-size circuit recognition
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 2). -/
def LogspaceUniformACZero (L : Set Word) : Prop :=
  ∃ F : (n : ℕ) → BooleanCircuit n, ACZeroBounds F ∧ ACCircuitsRecognize F L ∧
    directConnections F ∈ Holzer.Logspace.LogspaceL

open Classical in
/-- The rational dimension spectrum of logspace-uniform AC0 sequences
(Dai–Lathrop–Lutz–Mayordomo, 2004, Theorem 6.2). -/
def rationalDimensionACZeroStatement : Prop :=
  ∀ r : ℚ, 0 ≤ r → r ≤ 1 → ∃ S : Sequence,
    LogspaceUniformACZero (sequenceLanguage S) ∧ sequenceDimension S = (r : ℝ)

open Classical in
/-- A normal binary sequence in logspace-uniform AC0
(Strauss, 1997, cited by Dai–Lathrop–Lutz–Mayordomo, 2004, Theorem 6.3). -/
def normalACZeroStatement : Prop :=
  ∃ S : Sequence, IsNormal (fun n => encodeBit (S n)) ∧
    LogspaceUniformACZero (sequenceLanguage S)

open Classical in
/-- Replace each block of `a` bits by that block followed by `b-a` zero bits
(Dai–Lathrop–Lutz–Mayordomo, 2004, Construction 6.4). -/
def diluteBlocks (a b : ℕ) (S : Sequence) : Sequence :=
  fun j => if j % b < a then S (a * (j / b) + j % b) else false

open Classical in
/-- Dilution at a rational in the unit interval, using its reduced fraction
(Dai–Lathrop–Lutz–Mayordomo, 2004, Construction 6.4). -/
def dilute (r : ℚ) (S : Sequence) : Sequence :=
  diluteBlocks r.num.natAbs r.den S

open Classical in
/-- The input and zero portions of each output block under dilution
(Dai–Lathrop–Lutz–Mayordomo, 2004, Construction 6.4). -/
def dilutionSlotsStatement : Prop :=
  ∀ (r : ℚ) (S : Sequence) (q i : ℕ), 0 ≤ r → r ≤ 1 → i < r.den →
    dilute r S (r.den * q + i) =
      if i < r.num.natAbs then S (r.num.natAbs * q + i) else false

open Classical in
/-- Dilution scales finite-state dimension by its rational rate
(Dai–Lathrop–Lutz–Mayordomo, 2004, Lemma 6.5). -/
def dilutionDimensionStatement : Prop :=
  ∀ (r : ℚ) (S : Sequence), 0 ≤ r → r ≤ 1 →
    sequenceDimension (dilute r S) = (r : ℝ) * sequenceDimension S

open Classical in
/-- The printed closure claim for arbitrary rational dilution
(Dai–Lathrop–Lutz–Mayordomo, 2004, Lemma 6.6). -/
def dilutionACZeroStatement : Prop :=
  ∀ (r : ℚ) (S : Sequence), 0 ≤ r → r ≤ 1 →
    LogspaceUniformACZero (sequenceLanguage S) →
    LogspaceUniformACZero (sequenceLanguage (dilute r S))

open Classical in
/-- An AC0 stream whose one-third dilution computes modular counting
(Dai–Lathrop–Lutz–Mayordomo, 2004, Lemma 6.6). -/
def dilutionACZeroCounterexampleStatement : Prop :=
  LogspaceUniformACZero (sequenceLanguage (fun _ => true)) ∧
    ¬ NonuniformACZero (sequenceLanguage (dilute (1 / 3) (fun _ => true)))

open Classical in
/-- The language that tests if the number of ones is divisible by three. -/
def modThreeLanguage : Set Word := {w | w.count true % 3 = 0}

open Classical in
/-- The constant-depth circuit lower bound for modular counting. -/
def modThreeLowerBoundStatement : Prop := ¬ NonuniformACZero modThreeLanguage

open Classical in
/-- Dyadic dilution preserves logspace-uniform AC0
(Dai–Lathrop–Lutz–Mayordomo, 2004, Lemma 6.6, restricted to dyadic rates). -/
def dyadicDilutionACZeroStatement : Prop :=
  ∀ (r : ℚ) (S : Sequence), 0 ≤ r → r ≤ 1 → (∃ k : ℕ, r.den = 2 ^ k) →
    LogspaceUniformACZero (sequenceLanguage S) →
    LogspaceUniformACZero (sequenceLanguage (dilute r S))

open Classical in
/-- The data and zero block width in the circuit witness for the dimension spectrum
(Dai–Lathrop–Lutz–Mayordomo, 2004, Theorems 6.2 and 6.3). -/
def spectrumWidth (m : ℕ) : ℕ := 2 ^ (Nat.log 2 (m + 1) / 2)

open Classical in
/-- An explicit binary sequence for a rational rate, indexed by the length-lexicographic
enumeration. At each length, low input bits choose a lane within a row, and a data
lane reports its corresponding bit of the row index
(Dai–Lathrop–Lutz–Mayordomo, 2004, Theorems 6.2 and 6.3). -/
def rationalSpectrumSequence (r : ℚ) (n : ℕ) : Bool :=
  let m := Nat.log 2 (n + 1)
  let j := n + 1 - 2 ^ m
  let b := spectrumWidth m
  let a := r.num.natAbs * b / r.den
  let i := j % b
  if i < a then Nat.testBit (j / b) i else false

open Classical in
/-- The rational spectrum witness is recognized by a logspace-uniform circuit family
(Dai–Lathrop–Lutz–Mayordomo, 2004, Theorems 6.2 and 6.3). -/
def spectrumCircuitStatement : Prop :=
  ∀ r : ℚ, 0 ≤ r → r ≤ 1 →
    LogspaceUniformACZero (sequenceLanguage (rationalSpectrumSequence r))

open Classical in
/-- The explicit rate-one circuit witness is Borel normal
(Strauss, 1997, and Dai–Lathrop–Lutz–Mayordomo, 2004, Theorem 6.3). -/
def spectrumNormalStatement : Prop :=
  IsNormal (fun n => encodeBit (rationalSpectrumSequence 1 n))

open Classical in
/-- The dimension of the explicit rational spectrum witness
(Dai–Lathrop–Lutz–Mayordomo, 2004, Theorem 6.2). -/
def spectrumDimensionStatement : Prop :=
  ∀ r : ℚ, 0 ≤ r → r ≤ 1 → sequenceDimension (rationalSpectrumSequence r) = (r : ℝ)

/-! ## Finite-state compression (Dai, Lathrop, Lutz and Mayordomo, 2004, §7) -/

open Classical in
/-- A total binary finite-state compressor (Dai et al., 2004, §7). Each input
bit advances the state and emits a finite, possibly empty, binary word. -/
structure Compressor where
  /-- Number of control states in the binary compressor. -/
  states : ℕ
  /-- State before any symbols are compressed. -/
  start : Fin states
  /-- State transition on the next binary input symbol. -/
  step : Fin states → Bool → Fin states
  /-- Finite word emitted by reading a bit in a given state. -/
  out : Fin states → Bool → Word

namespace Compressor

open Classical in
/-- The output and final state of an input word, starting at the specified state. -/
def runFrom (C : Compressor) (q : Fin C.states) : Word → Word × Fin C.states
  | [] => ([], q)
  | b :: w =>
    let r := C.runFrom (C.step q b) w
    (C.out q b ++ r.1, r.2)

open Classical in
/-- The output from an arbitrary state. -/
def outputFrom (C : Compressor) (q : Fin C.states) (w : Word) : Word :=
  (C.runFrom q w).1

open Classical in
/-- The end state from an arbitrary state. -/
def endStateFrom (C : Compressor) (q : Fin C.states) (w : Word) : Fin C.states :=
  (C.runFrom q w).2

open Classical in
/-- The output from the initial state. -/
def encode (C : Compressor) (w : Word) : Word :=
  C.outputFrom C.start w

open Classical in
/-- The end state from the initial state. -/
def endState (C : Compressor) (w : Word) : Fin C.states :=
  C.endStateFrom C.start w

open Classical in
/-- Information losslessness on all finite inputs, via output and final state
(Dai et al., 2004, §7). -/
def IL (C : Compressor) : Prop := Function.Injective (C.runFrom C.start)

open Classical in
/-- The finite-prefix compression ratio in bits per input bit. -/
noncomputable def prefixRatio (C : Compressor) (S : Sequence) (n : ℕ) : ℝ :=
  ((C.encode (pref S n)).length : ℝ) / (n : ℝ)

open Classical in
/-- The compression ratio on a sequence (Dai et al., 2004, §7). -/
noncomputable def ratio (C : Compressor) (S : Sequence) : ℝ :=
  Filter.liminf (C.prefixRatio S) Filter.atTop

open Classical in
/-- A one-state copy compressor. -/
def copy : Compressor where
  states := 1
  start := 0
  step := fun _ _ => 0
  out := fun _ b => [b]

open Classical in
/-- The four-state encoder of Dai et al. (2004), Example 7.1. -/
def zeroRun : Compressor where
  states := 4
  start := 0
  step := fun q b => if b then 0 else ⟨(q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  out := fun q b =>
    if b then true :: List.replicate q.val false ++ [true]
    else if q.val = 3 then [false] else []

open Classical in
/-- A block of exactly `k` binary digits. -/
abbrev Block (k : ℕ) := Fin k → Bool

open Classical in
/-- The finite set of buffers containing fewer than `k` binary digits. -/
abbrev Buffer (k : ℕ) := Σ n : Fin k, Block n.val

open Classical in
/-- The empty buffer at a positive block length. -/
def emptyBuffer {k : ℕ} (hk : 0 < k) : Buffer k :=
  ⟨⟨0, hk⟩, fun i => Fin.elim0 i⟩

open Classical in
/-- The sum of reciprocal output powers for blocks of a fixed length, as
used by Dai et al. (2004), Construction 7.3. -/
def blockWeight (C : Compressor) (q : Fin C.states) (k : ℕ) : ℚ :=
  ∑ u : Block k, ((1 : ℚ) / 2) ^ (C.outputFrom q (List.ofFn u)).length

open Classical in
/-- The part of the block-weight sum with a specified first bit and `j` bits
remaining. -/
def blockWeightAfter (C : Compressor) (q : Fin C.states) (b : Bool) (j : ℕ) : ℚ :=
  ((1 : ℚ) / 2) ^ (C.out q b).length * C.blockWeight (C.step q b) j

open Classical in
/-- The maximum output length on a single input letter at any state. -/
def maxOutputLength (C : Compressor) : ℕ :=
  Finset.univ.sup fun qb : Fin C.states × Bool => (C.out qb.1 qb.2).length

open Classical in
/-- The log weight bound of Dai et al. (2004), Lemma 7.6. -/
noncomputable def blockPenalty (C : Compressor) (k : ℕ) : ℝ :=
  (⌈Real.logb 2 (C.states : ℝ)⌉₊ : ℝ) +
    Real.logb 2 (C.maxOutputLength : ℝ) + Real.logb 2 (k : ℝ) + 1

end Compressor

open Classical in
/-- The finite-state compression ratio (Dai et al., 2004, §7). -/
noncomputable def fsCompressionRatio (S : Sequence) : ℝ :=
  sInf {r : ℝ | ∃ C : Compressor, C.IL ∧ C.ratio S = r}

open Classical in
/-- The four-state encoder is information-lossless and has the finite record
specified in Dai et al. (2004), Example 7.1. -/
def zeroRunExampleStatement : Prop :=
  Compressor.zeroRun.IL ∧
    Compressor.zeroRun.encode
      (List.replicate 9 false ++ [true] ++ List.replicate 3 false) =
      [false, false, true, false, true] ∧
    (Compressor.zeroRun.endState
      (List.replicate 9 false ++ [true] ++ List.replicate 3 false)).val = 3

open Classical in
/-- Finite-state dimension equals finite-state compression ratio
(Dai et al., 2004, Theorem 7.2). -/
def compressionCharacterizationStatement : Prop :=
  ∀ S : Sequence, paperDim ({S} : Set Sequence) = fsCompressionRatio S

open Classical in
/-- The clock, transitions and rational wager of the gambler in Dai et al.
(2004), Construction 7.3. The single account starts with unit capital. -/
def CompressorGamblerSpec (C : Compressor) (k : ℕ) (hk : 0 < k) (G : Gambler) : Prop :=
  G.accounts = 1 ∧ (∀ j, G.seed j = 1) ∧
    ∃ e : Fin G.states ≃ Fin C.states × Fin k,
      e G.start = (C.start, ⟨0, hk⟩) ∧
      (∀ (q : Fin C.states) (i : Fin k) (b : Bool),
        G.step (e.symm (q, i)) b =
          e.symm (C.step q b, ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)) ∧
      ∀ (q : Fin C.states) (i : Fin k) (j : Fin G.accounts),
        G.bet (e.symm (q, i)) j =
          C.blockWeightAfter q true (k - i.val - 1) / C.blockWeight q (k - i.val)

open Classical in
/-- The gambler of Construction 7.3 exists for every compressor and positive
block length (Dai et al., 2004). -/
def compressorGamblerConstructionStatement : Prop :=
  ∀ (C : Compressor) (k : ℕ) (hk : 0 < k), ∃ G : Gambler, CompressorGamblerSpec C k hk G

open Classical in
/-- On a partial block, the compressor-induced capital is its previous capital
multiplied by the normalized continuation weight (Dai et al., 2004, Lemma 7.4). -/
def compressorGamblerPartialBlockStatement : Prop :=
  ∀ (C : Compressor) (k : ℕ) (hk : 0 < k) (G : Gambler),
    CompressorGamblerSpec C k hk G → ∀ w u : Word, k ∣ w.length → u.length ≤ k →
      (G.capital (w ++ u) : ℝ) =
        (2 : ℝ) ^ ((u.length : ℝ) - (C.outputFrom (C.endState w) u).length) *
        (C.blockWeight (C.endState (w ++ u)) (k - u.length) : ℝ) /
        (C.blockWeight (C.endState w) k : ℝ) * (G.capital w : ℝ)

open Classical in
/-- On complete blocks, the compressor-induced capital uses the product of
block-weight normalizers (Dai et al., 2004, Lemma 7.5). -/
def compressorGamblerBlocksStatement : Prop :=
  ∀ (C : Compressor) (k : ℕ) (hk : 0 < k) (G : Gambler),
    CompressorGamblerSpec C k hk G → ∀ bs : List (Compressor.Block k),
      let w := bs.flatMap List.ofFn
      (G.capital w : ℝ) =
        (2 : ℝ) ^ ((w.length : ℝ) - (C.encode w).length) /
        (∏ i ∈ Finset.range bs.length,
          (C.blockWeight (C.endState ((bs.take i).flatMap List.ofFn)) k : ℝ))

open Classical in
/-- The block-weight sum at any reachable state is bounded by counting
output records of each length (Dai et al., 2004, proof of Lemma 7.6). -/
def compressorBlockWeightBoundStatement : Prop :=
  ∀ (C : Compressor), C.IL → ∀ (z : Word) (k : ℕ),
    (C.blockWeight (C.endState z) k : ℝ) ≤
      (C.states : ℝ) * ((k : ℝ) * (C.maxOutputLength : ℝ) + 1)

open Classical in
/-- The aligned capital lower bound with the stated logarithmic penalty
(Dai et al., 2004, Lemma 7.6). -/
def compressorGamblerAlignedStatement : Prop :=
  ∀ (C : Compressor) (k : ℕ) (hk : 0 < k) (G : Gambler),
    CompressorGamblerSpec C k hk G → C.IL → ∀ w : Word, k ∣ w.length →
      (2 : ℝ) ^ ((w.length : ℝ) - (C.encode w).length -
        (w.length : ℝ) / (k : ℝ) * C.blockPenalty k) ≤ (G.capital w : ℝ)

open Classical in
/-- The corrected capital lower bound in Dai et al. (2004), Lemma 7.7.
The proof derives the lower bound, with the logarithmic penalty and its additive constant.
The upstream erratum records the reversal in the printed statement.
<https://github.com/xiangyazi24/finite-state-randomness-public/blob/2613439/docs/ERRATA.md> -/
def compressorGamblerBoundStatement : Prop :=
  ∀ (C : Compressor) (k : ℕ) (hk : 0 < k) (G : Gambler),
    CompressorGamblerSpec C k hk G → C.IL → ∀ w : Word,
      (2 : ℝ) ^ ((w.length : ℝ) - (C.encode w).length -
        (w.length : ℝ) / (k : ℝ) * C.blockPenalty k -
        ((k : ℝ) * (C.maxOutputLength : ℝ) + C.blockPenalty k)) ≤ (G.capital w : ℝ)

open Classical in
/-- Aligned capital bound with a penalty depending only on the number of
states (Dai et al., Lemma 7.6, author manuscript p. 26). -/
def stateCountPenaltyAlignedStatement : Prop :=
  ∀ (C : Compressor) (k : ℕ) (hk : 0 < k) (G : Gambler),
    CompressorGamblerSpec C k hk G → C.IL → ∀ w : Word, k ∣ w.length →
      let h : ℝ := 2 * (⌈Real.logb 2 (C.states : ℝ)⌉₊ : ℝ) + 1
      (2 : ℝ) ^ ((w.length : ℝ) - (C.encode w).length - w.length / (k : ℝ) * h)
        ≤ (G.capital w : ℝ)

open Classical in
/-- Capital bound using the state count and the largest output on a zero
transition (Dai et al., Lemma 7.7, author manuscript p. 26). -/
def stateCountPenaltyBoundStatement : Prop :=
  ∀ (C : Compressor) (k : ℕ) (hk : 0 < k) (G : Gambler),
    CompressorGamblerSpec C k hk G → C.IL → ∀ w : Word,
      let h : ℝ := 2 * (⌈Real.logb 2 (C.states : ℝ)⌉₊ : ℝ) + 1
      let m := Finset.univ.sup fun q => (C.out q false).length
      (2 : ℝ) ^ ((w.length : ℝ) - (C.encode w).length - w.length / (k : ℝ) * h -
        ((k : ℝ) * m + h)) ≤ (G.capital w : ℝ)

open Classical in
/-- The block law of the gambler when it starts at `q` with unit capital
(Dai et al., 2004, Construction 7.8). -/
noncomputable def gamblerBlockProbability (G : Gambler) (q : Fin G.states)
    {k : ℕ} (u : Compressor.Block k) : ℚ :=
  ({ G with start := q }).capital (List.ofFn u) / (2 : ℚ) ^ k

open Classical in
/-- A code is prefix free if a prefix relation between codewords forces the
same input. -/
def CompressionPrefixFree {ι : Type*} (code : ι → Word) : Prop :=
  ∀ i j, (code i).IsPrefix (code j) → i = j

open Classical in
/-- The prefix-code existence and exact lengths used in Dai et al. (2004),
Construction 7.8, with a positive, normalized finite block law. -/
def compressionPrefixCodeStatement : Prop :=
  ∀ (k : ℕ) (p : Compressor.Block k → ℝ),
    (∀ u, 0 < p u) → (∑ u, p u) = 1 → ∃ code : Compressor.Block k → Word,
      CompressionPrefixFree code ∧ ∀ u, (code u).length = 1 + ⌈Real.logb 2 ((p u)⁻¹)⌉₊

open Classical in
/-- The block buffer, transition, and state-dependent code of Dai et al.
(2004), Construction 7.8. -/
def GamblerCompressorSpec (G : Gambler) (k : ℕ) (hk : 0 < k) (C : Compressor) : Prop :=
  ∃ (e : Fin C.states ≃ Fin G.states × Compressor.Buffer k)
    (code : Fin G.states → Compressor.Block k → Word),
    e C.start = (G.start, Compressor.emptyBuffer hk) ∧
    (∀ q, CompressionPrefixFree (code q)) ∧
    (∀ q u,
      (code q u).length = 1 + ⌈Real.logb 2 ((gamblerBlockProbability G q u : ℝ)⁻¹)⌉₊) ∧
    ∀ (q : Fin G.states) (r : Compressor.Buffer k) (b : Bool),
      let v := List.ofFn r.2 ++ [b]
      let p := e.symm (q, r)
      let t := e (C.step p b)
      if v.length < k then
        t.1 = q ∧ List.ofFn t.2.2 = v ∧ C.out p b = []
      else
        t = (G.runFrom q v, Compressor.emptyBuffer hk) ∧
        ∃ u : Compressor.Block k, List.ofFn u = v ∧ C.out p b = code q u

open Classical in
/-- The block-code compressor exists and is information-lossless
(Dai et al., 2004, Construction 7.8). -/
def gamblerCompressorConstructionStatement : Prop :=
  ∀ (G : Gambler) (k : ℕ) (hk : 0 < k),
    G.accounts = 1 → G.nonvanishing → G.capital [] = 1 →
    ∃ C : Compressor, GamblerCompressorSpec G k hk C ∧ C.IL

open Classical in
/-- The length bound for complete blocks of the gambler-induced compressor
(Dai et al., 2004, Lemma 7.9). -/
def gamblerCompressorAlignedStatement : Prop :=
  ∀ (G : Gambler) (k : ℕ) (hk : 0 < k) (C : Compressor),
    G.accounts = 1 → G.nonvanishing → G.capital [] = 1 → GamblerCompressorSpec G k hk C →
    ∀ w : Word, k ∣ w.length →
      ((C.encode w).length : ℝ) ≤
        (1 + 2 / (k : ℝ)) * (w.length : ℝ) - Real.logb 2 (G.capital w : ℝ)

open Classical in
/-- The length bound for any input to the gambler-induced compressor
(Dai et al., 2004, Lemma 7.10). -/
def gamblerCompressorBoundStatement : Prop :=
  ∀ (G : Gambler) (k : ℕ) (hk : 0 < k) (C : Compressor),
    G.accounts = 1 → G.nonvanishing → G.capital [] = 1 → GamblerCompressorSpec G k hk C →
    ∀ w : Word, ((C.encode w).length : ℝ) ≤
      (1 + 2 / (k : ℝ)) * (w.length : ℝ) - Real.logb 2 (G.capital w : ℝ)

end
end Agafonov.FSD
