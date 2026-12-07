/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A2Compression
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33PrefixCodes
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33BlockMachine
public import LeanPool.FiniteStateNormality.Agafonov.BlockEntropy
public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import Mathlib.Data.Fintype.EquivFin

/-!
# Grouping, coding and the compression characterization

Becher and Heiber, *Normal numbers and finite automata*,
Theoret. Comput. Sci. 477 (2013), 109–116, Sections 2–3:
D1, D5, U1–U4, Lemma 1 and the Characterization Theorem.
These propositions specify later proof obligations.
-/

@[expose] public section



namespace Agafonov.Becher.A2

open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- The aligned form of D1. The underlying normality predicate remains
Agafonov.IsNormal, whose convention counts sliding starts. -/
def alignedNormalityStatement : Prop :=
  ∀ (a : ℕ), 2 ≤ a → ∀ x : ℕ → Fin a,
    IsNormal x ↔ ∀ (r : ℕ), 0 < r → ∀ u : Fin r → Fin a,
      Tendsto (fun N : ℕ =>
        (stepBlockCount x (List.ofFn u) r 0 N : ℝ) / (N : ℝ))
        atTop (𝓝 (((a : ℝ) ^ r)⁻¹))

/-- D3 local record injection is required from reachable states only. -/
def reachableRecordStatement : Prop :=
  ∀ (a b d q : ℕ), 2 ≤ a → 2 ≤ b → 0 < d →
    ∀ C : SequentialTable a b d q, C.FiniteLossless →
      ∀ p, C.Reachable p → Function.Injective (C.runFrom p)

/-- U1: fixed-width offline final-state framing, not a prefix code on
all input words. A one-state copier has prefix-related encodings of the
empty word and a one-letter word. Width zero is allowed for q=1. -/
def finalStateTagStatement : Prop :=
  ∀ (a b q : ℕ), 2 ≤ a → 2 ≤ b → ∀ C : SequentialTable a b 1 q,
    C.FiniteLossless →
    ∃ tag : Fin q → List (Fin b),
      Function.Injective tag ∧
      (∀ p, (tag p).length = ⌈Real.logb (b : ℝ) (q : ℝ)⌉₊) ∧
      Function.Injective (fun u : List (Fin a) => tag (C.endState u) ++ C.output u 0) ∧
      (∀ u : List (Fin a), (tag (C.endState u) ++ C.output u 0).length =
        (C.output u 0).length + ⌈Real.logb (b : ℝ) (q : ℝ)⌉₊)

/-- U2: bounded total emission per consumed letter bounds finite length
and the individual normalized rate. Applies to all total tables. -/
def boundedEmissionStatement : Prop :=
  ∀ (a b d q : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b), 0 < d →
    ∀ C : SequentialTable a b d q, ∃ M : ℕ,
      (∀ p x, (∑ i : Fin d, ((C.step p x).2 i).length) ≤ M) ∧
      (∀ u : List (Fin a), C.totalLength u ≤ M * u.length) ∧
      (∀ (x : ℕ → Fin a) (n : ℕ),
        C.totalLength (prefixList x n) ≤ C.totalLength (prefixList x (n+1)) ∧
        C.totalLength (prefixList x (n+1)) ≤ C.totalLength (prefixList x n) + M) ∧
      (∀ x : ℕ → Fin a,
        C.streamRate ha hb x ≤ (M : ℝ≥0∞) / ENNReal.ofReal (informationUnit a b))

/-- U2: finite IL guarantees sum-length productivity on every stream,
even if an individual output tape never emits a letter. -/
def losslessProductiveStatement : Prop :=
  ∀ (a b d q : ℕ), 2 ≤ a → 2 ≤ b → 0 < d →
    ∀ C : SequentialTable a b d q, C.FiniteLossless →
      ∀ x : ℕ → Fin a, C.Productive x

/-- U2: sampling at ALL positive-stride multiples preserves the rate.
An arbitrary cofinal subsequence need not preserve a liminf. -/
def multiplesRateStatement : Prop :=
  ∀ (a b d q : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b), 0 < d →
    ∀ (C : SequentialTable a b d q) (x : ℕ → Fin a) (r : ℕ), 0 < r →
      C.streamRate ha hb x =
        liminf (fun n : ℕ => C.prefixRatio ha hb x (r*n)) atTop

/-- U2: the lossless class is nonempty for every pair of valid alphabets;
block coding makes the auxiliary plain infimum at most one, without
claiming that its infimum is attained. A constant stream has rate infimum
zero, not necessarily an individual zero-rate machine. -/
def ilRateBoundsStatement : Prop :=
  ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b),
    (∃ (q : ℕ) (C : SequentialTable a b 1 q), C.FiniteLossless) ∧
    (∀ x : ℕ → Fin a, 0 ≤ ilRatio b 1 ha hb Nat.one_pos x ∧
      ilRatio b 1 ha hb Nat.one_pos x ≤ 1) ∧
    (∀ z : Fin a, ilRatio b 1 ha hb Nat.one_pos (fun _ => z) = 0)

/-- D5: strict gain is equivalent to infimum below one; incompressibility
is equivalent to infimum one. No minimizing table is assumed. -/
def compressibilityInfimumStatement : Prop :=
  ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a),
    (Compressible b ha hb x ↔ ilRatio b 1 ha hb Nat.one_pos x < 1) ∧
    (Incompressible b ha hb x ↔ ilRatio b 1 ha hb Nat.one_pos x = 1)

/-- The macro alphabet is the existing finite enumeration of aligned
blocks (not a literal inclusion of lists over different alphabets). -/
abbrev groupedCard (a r : ℕ) : ℕ := Fintype.card (Fin r → Fin a)

/-- Lemma 1: reuse the same aligned block and word enumeration
as the committed coding and divergence modules. -/
def groupedStream {a : ℕ} (r : ℕ) (x : ℕ → Fin a) :
    ℕ → Fin (groupedCard a r) :=
  fun j => (blockWordEquiv a r).symm (blockAt r x j)

theorem groupedCard_ge_two (a r : ℕ) (ha : 2 ≤ a) (hr : 0 < r) :
    2 ≤ groupedCard a r := by
  have hi : Function.Injective (fun x : Fin a => fun _ : Fin r => x) := by
    intro x y h
    exact congrFun h ⟨0, hr⟩
  have hc := Fintype.card_le_of_injective _ hi
  exact ha.trans (by simpa only [Fintype.card_fin] using hc)

theorem groupedStream_decode {a : ℕ} (r : ℕ) (x : ℕ → Fin a) (j : ℕ) :
    blockWordEquiv a r (groupedStream r x j) = blockAt r x j :=
  (blockWordEquiv a r).apply_symm_apply _

/-- Flatten a finite macro word using the existing block enumeration. -/
def flattenGrouped {a r : ℕ} (u : List (Fin (groupedCard a r))) :
    List (Fin a) := u.flatMap (fun v => List.ofFn (blockWordEquiv a r v))

@[simp] theorem flattenGrouped_nil (a r : ℕ) :
    flattenGrouped (a := a) (r := r) [] = [] := rfl

/-- D1: grouping preserves normality (with the proper macro alphabet). -/
def groupedNormalityStatement : Prop :=
  ∀ (a r : ℕ), 2 ≤ a → 0 < r → ∀ x : ℕ → Fin a,
    IsNormal x ↔ IsNormal (groupedStream r x)

/-- Lemma 1, audit E1/E3: require positive block length. At r=0 the
macro alphabet is a singleton, even distinct constant streams have the
same grouped stream, and its logarithmic normalization vanishes.
In the reverse compiler an incomplete residual must be represented in
the finite record; exact inverse per-letter output timing is not claimed. -/
def alphabetPowerStatement : Prop :=
  ∀ (a b r : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : 0 < r)
    (x : ℕ → Fin a),
    ilRatio b 1 ha hb Nat.one_pos x =
      ilRatio b 1 (groupedCard_ge_two a r ha hr) hb Nat.one_pos (groupedStream r x)

/-- The two compiler contracts behind Lemma 1: both preserve individual
normalized stream rates, finite IL, and the appropriate block outputs.
The reverse compiler may buffer an incomplete final input block. -/
def alphabetPowerCompilersStatement : Prop :=
  ∀ (a b r : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : 0 < r),
    (∀ (q : ℕ) (C : SequentialTable a b 1 q), C.FiniteLossless →
      ∃ (q' : ℕ) (D : SequentialTable (groupedCard a r) b 1 q'),
        D.FiniteLossless ∧
        (∀ u : List (Fin (groupedCard a r)), D.output u 0 = C.output (flattenGrouped u) 0) ∧
        (∀ x : ℕ → Fin a,
          D.streamRate (groupedCard_ge_two a r ha hr) hb (groupedStream r x) =
            C.streamRate ha hb x)) ∧
    (∀ (q : ℕ) (D : SequentialTable (groupedCard a r) b 1 q), D.FiniteLossless →
      ∃ (q' : ℕ) (C : SequentialTable a b 1 q'), C.FiniteLossless ∧
        (∀ (x : ℕ → Fin a) (n : ℕ), C.output (prefixList x n) 0 =
          D.output (prefixList (groupedStream r x) (n/r)) 0) ∧
        (∀ x : ℕ → Fin a, C.streamRate ha hb x =
          D.streamRate (groupedCard_ge_two a r ha hr) hb (groupedStream r x)))

/-- U3: cheap blocks, with a reachable witnessing start. Several
states may realize the same minimum; no uniqueness is required. -/
def CheapBlock {a b q r : ℕ} (C : SequentialTable a b 1 q)
    (ε : ℝ) (u : Fin r → Fin a) : Prop :=
  ∃ p : Fin q, C.Reachable p ∧
    (((C.runFrom p (List.ofFn u)).2 0).length : ℝ) ≤
      (1-ε) * (r : ℝ) * informationUnit a b

/-- The actual finite set, not a type indexed by a real threshold. -/
def cheapBlocks {a b q : ℕ} (C : SequentialTable a b 1 q) (r : ℕ) (ε : ℝ) :
    Finset (Fin r → Fin a) := by
  classical
  exact Finset.univ.filter (CheapBlock C ε)

theorem mem_cheapBlocks {a b q r : ℕ} (C : SequentialTable a b 1 q)
    (ε : ℝ) (u : Fin r → Fin a) :
    u ∈ cheapBlocks C r ε ↔ CheapBlock C ε u := by
  classical
  simp [cheapBlocks]

/-- U3, audit E4: count the finite records (start,end,output) after
choosing a reachable start witness. Integer lengths use the floor of
the real threshold. No strict inequality is inferred merely from an
eventual strict lower bound on individual ratios. -/
def cheapBlockCountingStatement : Prop :=
  ∀ (a b q r : ℕ), 2 ≤ a → 2 ≤ b → 0 < r →
    ∀ (C : SequentialTable a b 1 q), C.FiniteLossless →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ((cheapBlocks C r ε).card : ℝ) <
          (q : ℝ)^2 * (b : ℝ) * Real.rpow (a : ℝ) ((1-ε)*(r : ℝ))

/-! ## U4: entropy and prefix codes with positive probabilities -/

/-- Convert the repository's Shannon entropy in bits to b-ary symbols. -/
def entropyIn {d : ℕ} (b : ℕ) (_hb : 2 ≤ b) (p : LetterDistribution d) : ℝ :=
  p.entropyBits * Real.log 2 / Real.log (b : ℝ)

/-- Cross-entropy requires a strictly positive coding law on the entire
alphabet, including symbols of empirical probability zero. -/
def crossEntropyIn {d : ℕ} (b : ℕ) (_hb : 2 ≤ b)
    (p r : LetterDistribution d) (_hr : ∀ i, 0 < r.prob i) : ℝ :=
  ∑ i : Fin d, (p.prob i * (-Real.logb (b : ℝ) (r.prob i)))

/-- U4: entropy is maximized exactly by the uniform law. The probability
type supplies nonnegativity and normalization; zeros are allowed here. -/
def entropyMaximumStatement : Prop :=
  ∀ (b d : ℕ) (hb : 2 ≤ b), 2 ≤ d → ∀ p : LetterDistribution d,
    entropyIn b hb p ≤ Real.logb (b : ℝ) (d : ℝ) ∧
      (entropyIn b hb p = Real.logb (b : ℝ) (d : ℝ) ↔
        ∀ i : Fin d, p.prob i = (d : ℝ)⁻¹)

/-- U4, audit E6/E20: smooth a nonuniform law BEFORE coding.
For (1,0), using log zero is invalid and the probability-one symbol
would receive the empty codeword, which cannot coexist with other
prefix codewords. Positive smoothing retains a strict cross-entropy gap. -/
def positiveSmoothingStatement : Prop :=
  ∀ (b d : ℕ) (hb : 2 ≤ b), 2 ≤ d → ∀ p : LetterDistribution d,
    (∃ i : Fin d, p.prob i ≠ (d : ℝ)⁻¹) →
      ∃ (r : LetterDistribution d) (hr : ∀ i, 0 < r.prob i),
        crossEntropyIn b hb p r hr < Real.logb (b : ℝ) (d : ℝ)

/-- U4: Kraft sufficiency with positive integer lengths; reuse the
existing prefix-free predicate and kraft_exists_prefix_free interface. -/
def kraftStatement : Prop :=
  ∀ (b d : ℕ), 2 ≤ b → 2 ≤ d → ∀ l : Fin d → ℕ,
    (∀ i, 1 ≤ l i) → (∑ i, ((b : ℝ)⁻¹)^l i) ≤ 1 →
      ∃ code : Fin d → List (Fin b),
        PrefixFree code ∧ ∀ i, (code i).length = l i

/-- U4: the exact ceiling-length version, not just an upper bound.
The Kraft sum is ≤1, not necessarily equal to one: three equiprobable
symbols encoded in binary give lengths 2,2,2 and Kraft sum 3/4. -/
def positivePrefixCodeStatement : Prop :=
  ∀ (b d : ℕ), 2 ≤ b → 2 ≤ d → ∀ r : LetterDistribution d,
    (∀ i, 0 < r.prob i) →
      ∃ code : Fin d → List (Fin b), PrefixFree code ∧
        (∀ i, code i ≠ []) ∧
        (∀ i, (code i).length = ⌈-Real.logb (b : ℝ) (r.prob i)⌉₊) ∧
        (∑ i, ((b : ℝ)⁻¹)^((code i).length)) ≤ 1

/-- U4 product code: positive group length, actual product probabilities,
all words coded. The comparison unit is m log_b d, not m unless b=d.
The mean-length bound uses no assertion that the actual rate converges
along an empirical-law subsequence (audit E7). -/
def productPrefixCodeStatement : Prop :=
  ∀ (b d m : ℕ), 2 ≤ b → 2 ≤ d → 0 < m →
    ∀ r : LetterDistribution d, (∀ i, 0 < r.prob i) →
      ∃ code : (Fin m → Fin d) → List (Fin b),
        PrefixFree code ∧ (∀ u, code u ≠ []) ∧
        (∀ u, (code u).length =
          ⌈-Real.logb (b : ℝ) (r.wordMass (List.ofFn u))⌉₊) ∧
        (∑ u : Fin m → Fin d, ((b : ℝ)⁻¹)^((code u).length)) ≤ 1

/-- The code cancellation fact shared with A1 (Bch33PrefixCodes). -/
def prefixDecodingStatement : Prop :=
  ∀ (b d : ℕ), 2 ≤ b → 2 ≤ d → ∀ code : Fin d → List (Fin b),
    PrefixFree code → (∀ i, code i ≠ []) →
    ∀ u v : List (Fin d),
      (u.flatMap code).IsPrefix (v.flatMap code) → u.IsPrefix v

/-! ## The Characterization Theorem: the two directions separately -/

/-- Normality implies no total finite IL compressor has strict gain,
for every prescribed finite output alphabet of size at least two. -/
def normalIncompressibleStatement : Prop :=
  ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a),
    IsNormal x → ∀ (q : ℕ) (C : SequentialTable a b 1 q),
      C.FiniteLossless → 1 ≤ C.streamRate ha hb x

/-- Nonnormality implies strict compression by a total finite IL table
for ANY prescribed b≥2. Positive smoothing and residual state storage
are essential; zero-support words cannot be excluded from the domain. -/
def nonnormalCompressibleStatement : Prop :=
  ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a),
    ¬ IsNormal x → Compressible b ha hb x

/-- Fixed-B finite-record characterization, not a duplicate of the
existing A1 normalIffIncompressibleStatement. D8 transports it. -/
def finiteRecordCharacterizationStatement : Prop :=
  ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a),
    (IsNormal x ↔ Incompressible b ha hb x) ∧
    (IsNormal x ↔ ilRatio b 1 ha hb Nat.one_pos x = 1)

end
end Agafonov.Becher.A2
