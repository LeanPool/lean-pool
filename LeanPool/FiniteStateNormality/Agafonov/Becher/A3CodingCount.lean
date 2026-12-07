/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremOne
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33PrefixCodes
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54AcceptedRecords
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A2PrefixCodes
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite codebooks and record estimates

Álvarez, Becher and Carton (2019), Theorem 1. Both estimates
use the actual number of primary and oracle letters; an
unbounded number of oracle reads is never charged to a finite
primary buffer.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open scoped BigOperators

noncomputable section

/-- The finite record has the end state, the complete oracle word
of the prescribed length, and the short output word. Under the
accepting-splice injection there is no primary word in the record. -/
theorem coding_short_record_count {a d q L m N : ℕ} (hd : 2 ≤ d)
    (A : Finset (Fin L → Fin a))
    (record : {w // w ∈ A} → Fin q × ((Fin (L - m) → Fin a) × ShortWords d N))
    (hinj : Function.Injective record) :
    A.card ≤ q * a^(L-m) * d^N := by
  classical
  calc
    A.card = Fintype.card {w // w ∈ A} := (Fintype.card_coe A).symm
    _ ≤ Fintype.card (Fin q × ((Fin (L-m) → Fin a) × ShortWords d N)) :=
      Fintype.card_le_of_injective record hinj
    _ = q * (a^(L-m) * Fintype.card (ShortWords d N)) := by
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    _ ≤ q * (a^(L-m) * d^N) :=
      Nat.mul_le_mul_left q (Nat.mul_le_mul_left _ (shortWords_card_le d N hd))
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- Theorem 1: the average negative log probability of injective
records is at least the log cardinality of the uniform domain.
A subprobability record law is sufficient. -/
theorem coding_uniform_record_charge {I R : Type*} [Fintype I] [Nonempty I] [Fintype R]
    (f : I → R) (hf : Function.Injective f) (w : R → ℝ)
    (hw : ∀ r, 0 < w r) (hs : ∑ r, w r ≤ 1) :
    Real.log (Fintype.card I : ℝ) ≤
      (∑ i, -Real.log (w (f i)))/(Fintype.card I : ℝ) := by
  classical
  let n : ℝ := Fintype.card I
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ i, w (f i)) ≤ 1 := by
    calc
      _ = ∑ j ∈ (Finset.univ : Finset I).image f, w j := by
        symm
        exact Finset.sum_image (fun i _ j _ hij => hf hij)
      _ ≤ ∑ j : R, w j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hw j).le)
      _ ≤ _ := hs
  have hlog : (∑ i : I, Real.log (n*w (f i))) ≤
      ∑ i : I, (n*w (f i)-1) :=
    Finset.sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (mul_pos hn (hw (f i))))
  have hleft : (∑ i : I, Real.log (n*w (f i))) =
      n*Real.log n + ∑ i : I, Real.log (w (f i)) := by
    calc
      _ = ∑ i : I, (Real.log n + Real.log (w (f i))) :=
        Finset.sum_congr rfl (fun i _ => Real.log_mul hn.ne' (hw (f i)).ne')
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hright : (∑ i : I, (n*w (f i)-1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
    change n*(∑ i, w (f i))-n ≤ 0
    have hm := mul_le_mul_of_nonneg_left hsum hn.le
    rw [mul_one] at hm
    exact sub_nonpos.mpr hm
  rw [hleft] at hlog
  have hsumlog := hlog.trans hright
  change Real.log n ≤ (∑ i, -Real.log (w (f i)))/n
  apply (le_div_iff₀ hn).mpr
  rw [Finset.sum_neg_distrib,mul_comm (Real.log n) n]
  linarith

/-- A primary block has a subsequence selected at the marked state
and its complement. Only the two words and their lengths are
stored, not a mask of K bits. Causal replay with the oracle
recovers the interleaving. -/
abbrev SplitPrimaryBlock (a k : ℕ) :=
  Σ j : Fin (k+1), (Fin j.val → Fin a) × (Fin (k-j.val) → Fin a)

/-- Choose the selected length uniformly, the selected word
according to the positive row law, and the skipped word uniformly. -/
def splitPrimaryWeight {a k : ℕ} (r : LetterDistribution a)
    (e : SplitPrimaryBlock a k) : ℝ :=
  ((k+1 : ℕ) : ℝ)⁻¹ * r.wordMass (List.ofFn e.2.1) *
    ((a : ℝ)^(k-e.1.val))⁻¹

private theorem uniform_vector_mass_sum (a k : ℕ) (ha : 0 < a) :
    (∑ _u : Fin k → Fin a, ((a : ℝ)^k)⁻¹) = 1 := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have h : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  exact mul_inv_cancel₀ (pow_ne_zero _ h)

private theorem split_weight_pos {a k : ℕ} (ha : 0 < a)
    (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c)
    (e : SplitPrimaryBlock a k) :
    0 < splitPrimaryWeight r e := by
  unfold splitPrimaryWeight
  have hk : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hw : 0 < r.wordMass (List.ofFn e.2.1) := by
    rw [LetterDistribution.wordMass_ofFn]
    exact Finset.prod_pos (fun i _ => hr (e.2.1 i))
  exact mul_pos (mul_pos (inv_pos.mpr hk) hw) (inv_pos.mpr (pow_pos haR _))

private theorem split_weight_sum {a k : ℕ} (ha : 0 < a)
    (r : LetterDistribution a) :
    ∑ e : SplitPrimaryBlock a k, splitPrimaryWeight r e = 1 := by
  classical
  have hrow (j : Fin (k+1)) :
      (∑ z : (Fin j.val → Fin a) × (Fin (k-j.val) → Fin a),
        splitPrimaryWeight r ⟨j,z⟩) = (((k+1 : ℕ) : ℝ))⁻¹ := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ u : Fin j.val → Fin a,
          ((((k+1 : ℕ) : ℝ)⁻¹ * r.wordMass (List.ofFn u)) *
            (∑ _v : Fin (k-j.val) → Fin a, ((a : ℝ)^(k-j.val))⁻¹)) := by
        apply Finset.sum_congr rfl
        intro u _
        change (∑ v : Fin (k-j.val) → Fin a,
          (((k+1 : ℕ) : ℝ)⁻¹ * r.wordMass (List.ofFn u)) *
            ((a : ℝ)^(k-j.val))⁻¹) = _
        rw [Finset.mul_sum]
      _ = _ := by
        rw [uniform_vector_mass_sum a (k-j.val) ha]
        simp only [mul_one]
        rw [← Finset.mul_sum,r.sum_wordMass,mul_one]
  change (∑ e : Σ j : Fin (k+1), (Fin j.val → Fin a) × (Fin (k-j.val) → Fin a),
    splitPrimaryWeight r e) = 1
  rw [Fintype.sum_sigma]
  simp_rw [hrow]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))

/-- Theorem 1: a single nonempty prefix code covers every possible
pair of selected and skipped words in a K-primary-letter block.
It has only the length-header cost and one-letter rounding cost,
not one bit of ordering overhead per primary letter. -/
theorem coding_split_prefix_code {a k : ℕ} (ha : 2 ≤ a) (hk : 0 < k)
    (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c) :
    ∃ code : SplitPrimaryBlock a k → List (Fin a),
      PrefixFree code ∧ (∀ e, code e ≠ []) ∧
      ∀ e, ((code e).length : ℝ) < 1-Real.logb (a : ℝ) (splitPrimaryWeight r e) := by
  let f : Fin (k+1) → SplitPrimaryBlock a k :=
    fun j => ⟨j,(fun _ => ⟨0,by omega⟩,fun _ => ⟨0,by omega⟩)⟩
  have hf : Function.Injective f := by
    intro i j he
    exact congrArg Sigma.fst he
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  have hc : 2 ≤ Fintype.card (SplitPrimaryBlock a k) := by omega
  exact exists_prefix_code_of_weights a ha hc (splitPrimaryWeight r)
    (split_weight_pos (by omega) r hr) (split_weight_sum (by omega) r).le

end
end Agafonov.Becher.A3
