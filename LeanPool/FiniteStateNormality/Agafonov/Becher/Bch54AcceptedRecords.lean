/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.BernoulliFiniteLaw
public import LeanPool.FiniteStateNormality.Agafonov.WeightedOccupationAlmostSure
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Finite records and null limsup sets

Becher, Carton and Heiber, *Finite-state independence*,
Theory of Computing Systems 62 (2018), Theorem 5.4.

This module proves the finite-alphabet record count, transfers it to
uniform Bernoulli prefix cylinders, and supplies the first
Borel--Cantelli conclusion. The remaining accepting-extension argument
must construct an injective record assignment by splicing a common
accepting suffix.
-/

@[expose] public section



namespace Agafonov.Becher

open MeasureTheory Filter
open scoped BigOperators ENNReal

/-- Words of length strictly less than N, represented by their length
and their vector of letters. -/
abbrev ShortWords (b N : ℕ) := Σ k : Fin N, Fin k → Fin b

/-- A primary output word subject to a strict length bound. -/
abbrev ShortOutput (b N : ℕ) := {w : List (Fin b) // w.length < N}

/-- The finite record alphabet: state, oracle cursor, and short output. -/
abbrev PrefixRecord (b q m N : ℕ) :=
  Fin q × (Fin m × ShortWords b N)

/-- Encode a bounded output word without losing its length. -/
def encodeShortOutput {b N : ℕ} (w : ShortOutput b N) : ShortWords b N :=
  ⟨⟨w.1.length, w.2⟩, fun i => w.1.get i⟩

/-- Decode the finite-vector representation of an output word. -/
def decodeShortOutput {b N : ℕ} (w : ShortWords b N) : List (Fin b) :=
  List.ofFn w.2

/-- Encoding and decoding preserve every finite output word. -/
@[simp] theorem decodeShortOutput_encodeShortOutput {b N : ℕ}
    (w : ShortOutput b N) :
    decodeShortOutput (encodeShortOutput w) = w.1 := by
  simp [decodeShortOutput, encodeShortOutput]

/-- The finite-vector encoding is injective on bounded output words. -/
theorem encodeShortOutput_injective {b N : ℕ} :
    Function.Injective (encodeShortOutput (b := b) (N := N)) := by
  intro w w' h
  apply Subtype.ext
  have hdecode := congrArg decodeShortOutput h
  simpa only [decodeShortOutput_encodeShortOutput] using hdecode

/-- Package the three entries of a finite run record. -/
def recordOfComponents {b q m N : ℕ}
    (d : Fin q × (Fin m × ShortOutput b N)) : PrefixRecord b q m N :=
  (d.1, (d.2.1, encodeShortOutput d.2.2))

/-- Passing from an output list to its finite-vector code does not
identify distinct state/cursor/output records. -/
theorem recordOfComponents_injective {b q m N : ℕ} :
    Function.Injective (recordOfComponents (b := b) (q := q) (m := m) (N := N)) := by
  intro d d' h
  apply Prod.ext
  · exact congrArg (fun r : PrefixRecord b q m N => r.1) h
  · apply Prod.ext
    · exact congrArg (fun r : PrefixRecord b q m N => r.2.1) h
    · apply encodeShortOutput_injective
      exact congrArg (fun r : PrefixRecord b q m N => r.2.2) h

/-- The sum of the numbers of words of lengths below N is at most
the number of words of length N, for an alphabet with at least two letters. -/
theorem sum_pow_fin_le (b N : ℕ) (hb : 2 ≤ b) :
    (∑ i : Fin N, b ^ i.val) ≤ b ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc
        _ ≤ b ^ N + b ^ N := Nat.add_le_add_right ih _
        _ = 2 * b ^ N := by rw [two_mul]
        _ ≤ b * b ^ N := Nat.mul_le_mul_right (b ^ N) hb
        _ = b ^ N * b := Nat.mul_comm _ _
        _ = b ^ (N + 1) := by rw [pow_succ]

/-- There are at most b^N words of length strictly below N. -/
theorem shortWords_card_le (b N : ℕ) (hb : 2 ≤ b) :
    Fintype.card (ShortWords b N) ≤ b ^ N := by
  change Fintype.card (Σ k : Fin N, Fin k → Fin b) ≤ b ^ N
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact sum_pow_fin_le b N hb

/-- The number of possible finite records is bounded by the number of
states, oracle offsets, and short output words. -/
theorem prefixRecord_card_le (b q m N : ℕ) (hb : 2 ≤ b) :
    Fintype.card (PrefixRecord b q m N) ≤ q * m * b ^ N := by
  change Fintype.card (Fin q × (Fin m × ShortWords b N)) ≤ q * m * b ^ N
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    q * (m * Fintype.card (ShortWords b N)) ≤ q * (m * b ^ N) :=
      Nat.mul_le_mul_left q (Nat.mul_le_mul_left m (shortWords_card_le b N hb))
    _ = q * m * b ^ N := by rw [← Nat.mul_assoc]

/-- An injective finite-record assignment bounds the number of primary
prefixes in its domain. -/
theorem finitePrefix_card_le_of_record_injective {b n q m N : ℕ}
    (hb : 2 ≤ b) (A : Finset (Fin n → Fin b))
    (record : {u // u ∈ A} → PrefixRecord b q m N)
    (hinj : Function.Injective record) :
    A.card ≤ q * m * b ^ N := by
  have hcardA : Fintype.card {u // u ∈ A} = A.card := by
    exact Fintype.card_coe A
  calc
    A.card = Fintype.card {u // u ∈ A} := hcardA.symm
    _ ≤ Fintype.card (PrefixRecord b q m N) :=
      Fintype.card_le_of_injective record hinj
    _ ≤ q * m * b ^ N := prefixRecord_card_le b q m N hb

/-- The same count when the record is first assembled from its three
mathematical components: state, bounded oracle cursor, and short output. -/
theorem finitePrefix_card_le_of_components {b n q m N : ℕ}
    (hb : 2 ≤ b) (A : Finset (Fin n → Fin b))
    (components : {u // u ∈ A} → Fin q × (Fin m × ShortOutput b N))
    (hinj : Function.Injective components) :
    A.card ≤ q * m * b ^ N := by
  apply finitePrefix_card_le_of_record_injective hb A
    (recordOfComponents ∘ components)
  intro u v huv
  apply hinj
  exact recordOfComponents_injective huv

/-- The finite union of length-n prefix cylinders determined by A. -/
def prefixCylinderUnion {b n : ℕ}
    (A : Finset (Fin n → Fin b)) : Set (ℕ → Fin b) :=
  {x | (fun i : Fin n => x i) ∈ A}

/-- The uniform Bernoulli measure of a finite union of length-n
prefix cylinders is its cardinality times b^(-n). -/
theorem prefixCylinderUnion_measure {b n : ℕ} (hb : 0 < b)
    (A : Finset (Fin n → Fin b)) :
    unifMeasure b hb (prefixCylinderUnion A) =
      ENNReal.ofReal ((A.card : ℝ) * ((b : ℝ) ^ n)⁻¹) := by
  classical
  change (LetterDistribution.uniform b hb).bernoulli
    {x : ℕ → Fin b | (fun i : Fin n => x i) ∈ A} = _
  rw [LetterDistribution.bernoulli_prefix_predicate]
  have hfilter :
      Finset.univ.filter (fun w : Fin n → Fin b => w ∈ A) = A := by
    ext w
    simp
  rw [hfilter]
  simp only [LetterDistribution.uniform_wordMass, List.length_ofFn]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The Bernoulli measure of a prefix union is bounded by the number
of possible finite records times the mass of one length-n cylinder. -/
theorem prefixCylinderUnion_measure_le_of_components {b n q m N : ℕ}
    (hb : 2 ≤ b) (A : Finset (Fin n → Fin b))
    (components : {u // u ∈ A} → Fin q × (Fin m × ShortOutput b N))
    (hinj : Function.Injective components) :
    unifMeasure b (by omega) (prefixCylinderUnion A) ≤
      ENNReal.ofReal (((q * m * b ^ N : ℕ) : ℝ) * ((b : ℝ) ^ n)⁻¹) := by
  rw [prefixCylinderUnion_measure (by omega) A]
  apply ENNReal.ofReal_le_ofReal
  have hcard := finitePrefix_card_le_of_components hb A components hinj
  have hcardR : (A.card : ℝ) ≤ ((q * m * b ^ N : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  have hbR : (0 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 0 < b by omega)
  exact mul_le_mul_of_nonneg_right hcardR
    (inv_nonneg.mpr (pow_nonneg hbR.le n))

/-- The first Borel--Cantelli lemma for a sequence of prefix-cylinder
unions: summable cylinder measures force a null limsup. -/
theorem prefixCylinder_limsup_null_of_summable {b : ℕ} (hb : 0 < b)
    (A : ∀ n, Finset (Fin n → Fin b))
    (hsum : (∑' n, unifMeasure b hb (prefixCylinderUnion (A n))) ≠ ∞) :
    unifMeasure b hb
      (Filter.limsup (fun n => prefixCylinderUnion (A n)) atTop) = 0 := by
  exact MeasureTheory.measure_limsup_atTop_eq_zero hsum

end Agafonov.Becher
